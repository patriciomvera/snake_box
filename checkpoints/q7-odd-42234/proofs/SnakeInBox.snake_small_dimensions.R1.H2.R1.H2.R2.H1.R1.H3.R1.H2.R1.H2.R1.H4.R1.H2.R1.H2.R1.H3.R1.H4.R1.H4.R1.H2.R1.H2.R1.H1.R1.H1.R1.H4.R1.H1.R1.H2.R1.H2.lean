import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2312411 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211583) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 139652607492186) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866527) (lf 15101305051)) (node (node (lf 253959) (lf 1089636) (lf 253959) (lf 253959)) (lf 129204227498147) (lf 127007083520195) (lf 6913040483)) (node (node (lf 118208171532435) (lf 13422960712) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 13758980293) (lf 13429788193594314162220)) (node (node (lf 12684861595) (lf 1015860) (lf 12684861595) (lf 12684861595)) (lf 279255615845777434) (lf 52232641372183) (lf 141304358772929))) (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 15436021862) (lf 1368103) (lf 1368103)) (lf 141300197728441) (lf 69825498701903)) (node (node (lf 1187857) (lf 1187975) (lf 1187857) (lf 1187857)) (lf 7315234853) (lf 3837319128084159971396) (lf 57181517660198)) (node (node (lf 3246879172297385738248) (lf 1187960) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1499191) (lf 14966989007) (lf 15772475599)) (node (node (lf 6375596055) (lf 109963645616186) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 53332287348761) (lf 3227913))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 6644342851) (lf 123710025162911)) (node (node (lf 5570224147) (lf 14362402902) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 8560262142083443769540) (lf 66527500754985)) (node (node (lf 1269787) (lf 15704719384) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 101553310987325458780586000) (lf 17248952557)) (node (node (lf 53330676293663) (lf 126456722931776) (lf 53330676293663) (lf 53330676293663)) (lf 105565801250972) (lf 14564270233) (lf 3227925))) (node (node (node (lf 630813) (lf 1089588) (lf 630813) (lf 630813)) (lf 3837174995301750308872) (lf 13490495683) (lf 53332690051105)) (node (node (lf 1237015) (lf 1106044) (lf 1237015) (lf 1237015)) (lf 62126769446957) (lf 129206509461699) (lf 131957033582760)) (node (node (lf 120409073868947) (lf 131952670539816) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 5839151123) (lf 68726792364093)) (node (node (lf 7084274890716363292816) (lf 119861129461846) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 96111964126363120197550110) (lf 122060556427466) (lf 3227943)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 131956428636256) (lf 55528894275619) (lf 55528894275619)) (lf 9371810785588483047582) (lf 14832853149)) (node (node (lf 647215) (lf 1917061) (lf 647215) (lf 647215)) (lf 129205167055019) (lf 118211393151171) (lf 6913024035)) (node (node (lf 7895918115861830975622) (lf 14630920282) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 15906513101) (lf 131957302050988)) (node (node (lf 14832378013) (lf 109963377180726) (lf 14832378013) (lf 14832378013)) (lf 104466222637226) (lf 423386749323493398) (lf 141303352131776))) (node (node (node (lf 303109) (lf 3342675) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 1917048) (lf 56628003282983) (lf 56628003282983)) (lf 141300197695649) (lf 52232909938719)) (node (node (lf 663569) (lf 11275395112) (lf 663569) (lf 663569)) (lf 12684992683) (lf 3837319128084159954952) (lf 15638257831)) (node (node (lf 101715094462613) (lf 17046839422) (lf 101715094462613) (lf 101715094462613)) (lf 34638307581975) (lf 1695947) (lf 17114652879)) (node (node (lf 12819112095) (lf 12483067962) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 66526963769417) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 1105925) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298467) (lf 5570650179) (lf 140202699612375)) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 8560262142083443769480) (lf 62129454227497)) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558569) (lf 123709085573321) (lf 17248952529)) (node (node (lf 53330676293657) (lf 12885917760) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956091) (lf 52233044189267) (lf 3195163))) (node (node (node (lf 1417361) (lf 12483338298) (lf 1417361) (lf 1417361)) (lf 128105521160357) (lf 1630279) (lf 436900847076180048)) (node (node (lf 47832447000599) (lf 10201735192) (lf 47832447000599) (lf 47832447000599)) (lf 91882494649641645491191824) (lf 1053955576194228418) (lf 130307900137643)) (node (node (lf 2214830107) (lf 12214255668) (lf 2214830107) (lf 2214830107)) (lf 106115288719529) (lf 1810649) (lf 68726725247036)) (node (node (lf 8265006124671490523280) (lf 15705227350) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405487) (lf 122060489179290) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 15435874404) (lf 55528894341157) (lf 55528894341157)) (lf 292768064666533936) (lf 1826911)) (node (node (lf 1695889) (lf 1089656) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 7896134315035445444742) (lf 486445941139456068)) (node (node (lf 1253401) (lf 1187940) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 8707854109071898132676) (lf 16175161551)) (node (node (lf 1302559) (lf 12214632502) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 122060287959238) (lf 3219847))) (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 16107143280) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595545760) (lf 69825364418591)) (node (node (lf 1712273) (lf 12214919222) (lf 1712273) (lf 1712273)) (lf 12684992677) (lf 128107668906183) (lf 62129454243941)) (node (node (lf 119307817394325) (lf 102264782405656) (lf 119307817394325) (lf 119307817394325)) (lf 105015777091735) (lf 1712209) (lf 1144046262184165550)) (node (node (lf 14966579355) (lf 12483231802) (lf 14966579355) (lf 14966579355)) (lf 95507501207548606221221916) (lf 15101272279) (lf 3162383))) (node (node (node (lf 110512261243017) (lf 1187845) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707295297670) (lf 13624729795) (lf 140202699579599)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 1433767) (lf 1486237360290627659) (lf 66528037642281)) (node (node (lf 102815008792731) (lf 105564391079976) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 132505178579145) (lf 132507057856721)) (node (node (lf 88521357631641) (lf 123158724870216) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956079) (lf 423388948615282762) (lf 3211553))) (node (node (node (lf 1679493) (lf 13422862408) (lf 1679493) (lf 1679493)) (lf 8560081976655523119240) (lf 56630151028807) (lf 436899747296051232)) (node (node (lf 47832447049751) (lf 1187892) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 7315497035) (lf 68727060930661)) (node (node (lf 2214830101) (lf 14362001460) (lf 2214830101) (lf 2214830101)) (lf 105565532897448) (lf 14832672917) (lf 1040446)) (node (node (lf 3422855203) (lf 139652339056726) (lf 3422855203) (lf 3422855203)) (lf 106115691372703) (lf 53332555816989) (lf 3244337)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 1015908) (lf 95119098552483) (lf 95119098552483)) (lf 106115691389089) (lf 53332690034719)) (node (node (lf 1433759) (lf 17046741118) (lf 1433759) (lf 1433759)) (lf 3288703013) (lf 44535120453701) (lf 1892455)) (node (node (lf 18143619768329) (lf 1917073) (lf 18143619768329) (lf 18143619768329)) (lf 270246767524986900) (lf 6376005711) (lf 16175128751)) (node (node (lf 2080595991) (lf 12214796342) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 122060220711062) (lf 3326211))) (node (node (node (lf 188423) (lf 3195245) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 17046683772) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 140202833862875)) (node (node (lf 3422724115) (lf 12886007872) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 128107668906181) (lf 66528037642343)) (node (node (lf 7969822190145161576596) (lf 119856968712216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167352037526) (lf 53331750395977) (lf 62129655578672)) (node (node (lf 8191210140627843104918) (lf 117660629778496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864795044787617948) (lf 123709622509721) (lf 3293455))) (node (node (node (lf 237585) (lf 10201636888) (lf 237585) (lf 237585)) (lf 57727649128487) (lf 55530505150531) (lf 9371954918370892693662)) (node (node (lf 10182728842672787832836) (lf 16107233392) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62125695688745) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 120409073885339) (lf 123156577386536) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 8855446076609906966672) (lf 811091)) (node (node (lf 123708011454623) (lf 131954818023496) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705583) (lf 423388398255423514) (lf 3195173))) (node (node (node (lf 918828892453732484) (lf 14630821978) (lf 918828892453732484) (lf 918828892453732484)) (lf 1342097980676988962) (lf 56630687948871) (lf 9445746397716005191840)) (node (node (lf 118207768879251) (lf 12483436602) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 6241755205) (lf 68727060930605)) (node (node (lf 6241361941) (lf 15435874356) (lf 6241361941) (lf 6241361941)) (lf 33539064487963) (lf 1761367) (lf 17114587327)) (node (node (lf 3615787041520735256611) (lf 15705260122) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 105015911309487) (lf 68725987057693) (lf 3178813))))) (node (node (node (node (node (lf 155655) (lf 3277119) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 15033204832) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 123709890977997)) (node (node (lf 647175) (lf 15435874309) (lf 647175) (lf 647175)) (lf 129205167038635) (lf 118211393167559) (lf 6778806339)) (node (node (lf 118209782145171) (lf 14362001425) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 14832738507) (lf 132507057873101)) (node (node (lf 14832345243) (lf 17046683700) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 423386749323591750) (lf 141303419248833))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 15436054630) (lf 30239321546787) (lf 30239321546787)) (lf 141300197728433) (lf 69825498701855)) (node (node (lf 139273) (lf 10200743943) (lf 139273) (lf 139273)) (lf 7315365933) (lf 3246987285079943315464) (lf 468430992672604198)) (node (node (lf 3246879176145877778440) (lf 1015825) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 34638441930791) (lf 1712335) (lf 15772475567)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 66526426882121) (lf 3260681))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 127005875314855) (lf 5033746499) (lf 140202833862863)) (node (node (lf 3422773267) (lf 14630469639) (lf 3422773267) (lf 3422773267)) (lf 11879702695) (lf 7969930299079227113608) (lf 57731273269289)) (node (node (lf 32437539397651) (lf 131951596797976) (lf 32437539397651) (lf 32437539397651)) (lf 31339772813353) (lf 101553901283135817486237712) (lf 16175177937)) (node (node (lf 35736342732825) (lf 15705047104) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 123709622395033) (lf 3277077))) (node (node (node (lf 630829) (lf 12214255621) (lf 630829) (lf 630829)) (lf 101716168335525) (lf 13758931139) (lf 53332689952801)) (node (node (lf 30238247673875) (lf 17046683655) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446953) (lf 129207314800843) (lf 128108541313192)) (node (node (lf 837756402579759250) (lf 11275272232) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 6107586627) (lf 8389492828)) (node (node (lf 8264866511433774596240) (lf 123159664394326) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 96114251527134608856825886) (lf 999920078253801626) (lf 3309863)))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 15033368672) (lf 29140078370853) (lf 29140078370853)) (lf 9371806279240076607646) (lf 15101305037)) (node (node (lf 9961593105864873607174) (lf 16107044869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 127007486173379) (lf 59930430972003)) (node (node (lf 7896026202252887867526) (lf 15033171985) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405331) (lf 14832738501) (lf 130307833036972)) (node (node (lf 12684861589) (lf 117659958689846) (lf 12684861589) (lf 12684861589)) (lf 104466222637210) (lf 423386199232135190) (lf 3162371))) (node (node (node (lf 565253) (lf 3178845) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 1917052) (lf 56628540153895) (lf 56628540153895)) (lf 141300197630113) (lf 69825364451407)) (node (node (lf 1187977) (lf 425991) (lf 1187977) (lf 1187977)) (lf 11879686309) (lf 114912455614661) (lf 15503777959)) (node (node (lf 101715631349911) (lf 92369177608216) (lf 101715631349911) (lf 101715631349911)) (lf 279253966913945638) (lf 14966972615) (lf 17114652847)) (node (node (lf 14966595743) (lf 126456320278586) (lf 14966595743) (lf 14966595743)) (lf 68723839311901) (lf 53332287234073) (lf 3260685))) (node (node (node (lf 79790579942186610048679940) (lf 1089543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875364007) (lf 3615931174303144902723) (lf 122610245099679)) (node (node (lf 10403094675) (lf 819207) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 10404224882845128286226) (lf 11274715176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558553) (lf 132505178595529) (lf 17248952497)) (node (node (lf 87045020344130017658339344) (lf 139650862661696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356211759) (lf 52233044189211) (lf 3244315))) (node (node (node (lf 1679505) (lf 12885426181) (lf 1679505) (lf 1679505)) (lf 128105521225897) (lf 47833655337027) (lf 436900847076180000)) (node (node (lf 30238650327059) (lf 11274616849) (lf 30238650327059) (lf 30238650327059)) (lf 97318524526761) (lf 1053962173398221003) (lf 15772246187)) (node (node (lf 1946378261) (lf 12482723892) (lf 1946378261) (lf 1946378261)) (lf 106115288719513) (lf 14832836757) (lf 68726725247036)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 1810525) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1917028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 292768064666533920) (lf 53332690034775)) (node (node (lf 1302663) (lf 1015813) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 8486430125394151096454) (lf 486445941139456036)) (node (node (lf 18143619768341) (lf 15435874321) (lf 18143619768341) (lf 18143619768341)) (lf 33538930286629) (lf 1695823) (lf 16175161519)) (node (node (lf 2214846487) (lf 126456051843126) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 122060287959190) (lf 3227907))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 139654083887216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602264933595480224) (lf 105784551419033653416149022)) (node (node (lf 1204243) (lf 12482723847) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 128106595147913) (lf 66527500755045)) (node (node (lf 101715094446217) (lf 105563317338136) (lf 101715094446217) (lf 101715094446217)) (lf 105015642742935) (lf 53331750412361) (lf 1144042963649282222)) (node (node (lf 12819095703) (lf 12483264570) (lf 12819095703) (lf 12819095703)) (lf 95509714830349899919622172) (lf 14564384969) (lf 3211535))) (node (node (node (lf 6198790635083801870468) (lf 1089553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 111063963566275) (lf 140202699579551)) (node (node (lf 29138736029715) (lf 1916935) (lf 29138736029715) (lf 29138736029715)) (lf 1564847) (lf 113813212455107) (lf 62129453998121)) (node (node (lf 120407194837147) (lf 109962437656616) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 132506252353741) (lf 141303419314385)) (node (node (lf 106113677910173) (lf 13422592072) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956063) (lf 423388948615282714) (lf 3244321))) (node (node (node (lf 1417373) (lf 14362001413) (lf 1417373) (lf 1417373)) (lf 8560118005452542083208) (lf 56630687899719) (lf 141302345490649)) (node (node (lf 84023517546408279781031942) (lf 12214255633) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751766697) (lf 5436448837) (lf 62129722662989)) (node (node (lf 4093911069) (lf 14630469684) (lf 4093911069) (lf 4093911069)) (lf 105565532897432) (lf 1810581) (lf 8523595838)) (node (node (lf 6644080675) (lf 123159932829786) (lf 6644080675) (lf 6644080675)) (lf 140200686117047) (lf 68725718605901) (lf 3309873)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 92370051022980) (lf 17046683748) (lf 92370051022980) (lf 92370051022980)) (lf 141300197744825) (lf 53332690001999)) (node (node (lf 1695903) (lf 139271) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 40136939708425) (lf 57731273482279)) (node (node (lf 18143619751945) (lf 16107044881) (lf 18143619751945) (lf 18143619751945)) (lf 252230719546621972) (lf 6375989319) (lf 17114734799)) (node (node (lf 4228112411) (lf 12214829110) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 1777753) (lf 3350935))) (node (node (node (lf 319495) (lf 3309933) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 4765294659) (lf 123710025195679)) (node (node (lf 5570207763) (lf 13422362631) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 128106595131529) (lf 62129454243913)) (node (node (lf 7969822186296669536392) (lf 123155503644696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552431766) (lf 62127843418185) (lf 62129655382064)) (node (node (lf 1318945) (lf 119859653066816) (lf 1318945) (lf 1318945)) (lf 105565801365676) (lf 119311441666201) (lf 3326223))) (node (node (node (lf 368657) (lf 11274616837) (lf 368657) (lf 368657)) (lf 3837174995301750325284) (lf 55530505183301) (lf 9371950412022486253726)) (node (node (lf 10268876947) (lf 983047) (lf 10268876947) (lf 10268876947)) (lf 62126769446959) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 102815008776339) (lf 11275108392) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 8855446076609772716176) (lf 811059)) (node (node (lf 106113677893785) (lf 13422755912) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 122610379350171) (lf 3227941))) (node (node (node (lf 253969) (lf 15033171973) (lf 253969) (lf 253969)) (lf 1342104577880981547) (lf 98530627489893313900199942) (lf 9445746397716005126304)) (node (node (lf 100615985504407) (lf 12885426193) (lf 100615985504407) (lf 100615985504407)) (lf 8855234388183685070992) (lf 7315497029) (lf 68726792429645)) (node (node (lf 6241624093) (lf 1916980) (lf 6241624093) (lf 6241624093)) (lf 279256166205636650) (lf 48934106488855) (lf 140754602934462)) (node (node (lf 11208532131) (lf 131956025983066) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 12839366271999406604316) (lf 3195197))))) (node (node (node (node (node (lf 286727) (lf 3309887) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 126458870415456) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833759) (lf 123709890977949)) (node (node (lf 385055) (lf 15436128358) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 127007486189767) (lf 6778806307)) (node (node (lf 118209782210711) (lf 14362484822) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 14027432133) (lf 132507057873069)) (node (node (lf 10805813397) (lf 102266795671606) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 423386749323591702) (lf 141304291786976))) (node (node (node (lf 73733) (lf 3162451) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 139653412798566) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728417) (lf 52232909938767)) (node (node (lf 270353) (lf 10201653272) (lf 270353) (lf 270353)) (lf 11879686315) (lf 3837319124235667931144) (lf 57181517430822)) (node (node (lf 3246879176145877762056) (lf 1187964) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34638441930775) (lf 13893198023) (lf 17114685647)) (node (node (lf 10805829787) (lf 119859250413626) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 48934106505241) (lf 3178765))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 100617059360931) (lf 5570617411) (lf 140202833862815)) (node (node (lf 5570256915) (lf 14630838362) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 8560226109437932765320) (lf 66528037642341)) (node (node (lf 50031738724379) (lf 10201530392) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813337) (lf 101553901350691461298487312) (lf 17248952553)) (node (node (lf 53328528777241) (lf 131954281152576) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244535) (lf 1008925627905540248) (lf 3277079))) (node (node (node (lf 9887797121271134814212) (lf 12214902838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128104984289447) (lf 13758963909) (lf 53332555800657)) (node (node (lf 30238650343447) (lf 17046757502) (lf 30238650343447) (lf 30238650343447)) (lf 91880723694654925561987088) (lf 129207314768067) (lf 131957033337000)) (node (node (lf 981871590655615122) (lf 11275305000) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 6107586579) (lf 8389492796)) (node (node (lf 8265006124671624773776) (lf 14362116182) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96114251527134608588390430) (lf 122060556427418) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 15033401440) (lf 55528357437477) (lf 55528357437477)) (lf 1581121) (lf 15101304989)) (node (node (lf 1302673) (lf 16107217008) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 127008023044291) (lf 59930162520101)) (node (node (lf 7896026205551489900678) (lf 15033573472) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959840787) (lf 15906480325) (lf 16175161575)) (node (node (lf 14832607389) (lf 119858981978166) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 122610110881943) (lf 3187075))) (node (node (node (lf 1122437) (lf 3195229) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 17047568510) (lf 56628003266595) (lf 56628003266595)) (lf 7121298999747529801888) (lf 69825364451359)) (node (node (lf 1319057) (lf 1105972) (lf 1319057) (lf 1319057)) (lf 12685025453) (lf 128106595147973) (lf 127558852591782)) (node (node (lf 119307817394327) (lf 10200973336) (lf 119307817394327) (lf 119307817394327)) (lf 279253966913945622) (lf 1695943) (lf 1080992568866095278)) (node (node (lf 10671579287) (lf 15704997946) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 66526963769369) (lf 3293453))) (node (node (node (lf 79791760533807327459983364) (lf 1106053) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486285992611741450374) (lf 13356277955) (lf 140202699612367)) (node (node (lf 10403111059) (lf 1106020) (lf 10403111059) (lf 10403111059)) (lf 1433771) (lf 50033081278531) (lf 66527500738601)) (node (node (lf 10404368998033204142098) (lf 100066832859176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023607) (lf 132506252353743) (lf 16174948529)) (node (node (lf 87046200935750735069642768) (lf 117661166649416) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356211743) (lf 51133398278171) (lf 3277083))) (node (node (node (lf 1286277) (lf 12885991488) (lf 1286277) (lf 1286277)) (lf 6789194545579406164104) (lf 56629748359235) (lf 436900847076114464)) (node (node (lf 47830836371475) (lf 11275477032) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783081) (lf 1679437) (lf 129758144315562)) (node (node (lf 4093878299) (lf 12885426228) (lf 4093878299) (lf 4093878299)) (lf 101717107875993) (lf 1777861) (lf 2089087)) (node (node (lf 2617548835) (lf 14362280022) (lf 2617548835) (lf 2617548835)) (lf 140200686117051) (lf 53332555817037) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 16107044964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 292768064398032928) (lf 53332690034767)) (node (node (lf 1433735) (lf 1089660) (lf 1433735) (lf 1433735)) (lf 3020251173) (lf 8486466157489704943750) (lf 468429893160960036)) (node (node (lf 13745439023113) (lf 15436226662) (lf 13745439023113) (lf 13745439023113)) (lf 33538661720085) (lf 5436465227) (lf 17114734823)) (node (node (lf 4228128799) (lf 15704965174) (lf 4228128799) (lf 4228128799)) (lf 35738222026805) (lf 118761685827734) (lf 3260675))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 1015928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933327044768) (lf 123710025195735)) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 128107132035269) (lf 57731273498697)) (node (node (lf 6789122479188201341064) (lf 109961363914776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954168998) (lf 62127843434569) (lf 1974385)) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 14564384921) (lf 3244303))) (node (node (node (lf 7379382255801213173892) (lf 1187973) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663461) (lf 1613893) (lf 8265145767599913156766)) (node (node (lf 29139004465171) (lf 1917063) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 102814874558611) (lf 117659019165736) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 132506252353737) (lf 141303419314353)) (node (node (lf 106113677910169) (lf 126457259802696) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148511) (lf 423388948615217178) (lf 3277089))) (node (node (node (lf 1679517) (lf 14362386518) (lf 1679517) (lf 1679517)) (lf 8560118009301034123400) (lf 56630151012419) (lf 9445746397716005191888)) (node (node (lf 87421443301523) (lf 12215001142) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 6241787981) (lf 62129722662957)) (node (node (lf 6241394717) (lf 15033172020) (lf 6241394717) (lf 6241394717)) (lf 105565532782744) (lf 1613973) (lf 8523595838)) (node (node (lf 2886000675) (lf 14630551642) (lf 2886000675) (lf 2886000675)) (lf 140200686117039) (lf 68725718605853) (lf 3309875)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 15705358438) (lf 94569074278532) (lf 94569074278532)) (lf 141300197744817) (lf 69825498701911)) (node (node (lf 1695919) (lf 1187847) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 44535120453641) (lf 56631493189671)) (node (node (lf 48932092846101) (lf 16107315312) (lf 48932092846101) (lf 48932092846101)) (lf 270245118056103956) (lf 14027448523) (lf 17114734767)) (node (node (lf 6375596059) (lf 139650191573046) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 53332287348809) (lf 3178761))) (node (node (node (lf 581639) (lf 3342701) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 5033730115) (lf 123710025162959)) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 128107668971721) (lf 62129454243881)) (node (node (lf 7969822190145161576584) (lf 10201366552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465886920854) (lf 62128917192781) (lf 62129386946608)) (node (node (lf 35736342749209) (lf 123158187999296) (lf 35736342749209) (lf 35736342749209)) (lf 105565801365660) (lf 15101272265) (lf 3178773))) (node (node (node (lf 630801) (lf 11275378728) (lf 630801) (lf 630801)) (lf 3837174991453258285064) (lf 11953832472922519257092) (lf 1843297)) (node (node (lf 10537345173) (lf 1106040) (lf 10537345173) (lf 10537345173)) (lf 35737416605737) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 120407194820755) (lf 126455112319016) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 6107619411) (lf 679987)) (node (node (lf 123708011454621) (lf 13422788680) (lf 123708011454621) (lf 123708011454621)) (lf 69823216672815) (lf 121510733373595) (lf 3309861))) (node (node (node (lf 385041) (lf 15033475168) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 113812943986883) (lf 9445746397715736690848)) (node (node (lf 118208171548823) (lf 12886089792) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497320592) (lf 7315628109) (lf 68726792429613)) (node (node (lf 10805813403) (lf 16107044916) (lf 10805813403) (lf 10805813403)) (lf 279256166205636634) (lf 52232641470535) (lf 141304358904033)) (node (node (lf 11476967587) (lf 14630715482) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 12839492372788972978204) (lf 3277117))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 15705309280) (lf 55528088969251) (lf 55528088969251)) (lf 9371810785588751483038) (lf 14832853197)) (node (node (lf 647199) (lf 1916933) (lf 647199) (lf 647199)) (lf 129204361715875) (lf 127008023060679) (lf 6913024067)) (node (node (lf 6715326495144419672198) (lf 14630469649) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 14832771277) (lf 131957302051020)) (node (node (lf 12684894365) (lf 105565330604086) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 396364601467912214) (lf 141304291786944))) (node (node (node (lf 172037) (lf 3277139) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 16108044400) (lf 30239724216359) (lf 30239724216359)) (lf 141300197695665) (lf 69825364451415)) (node (node (lf 401425) (lf 11274616839) (lf 401425) (lf 401425)) (lf 11611234469) (lf 3837319128084159971336) (lf 15638257863)) (node (node (lf 88520954929301) (lf 17046683665) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680295) (lf 14966972619) (lf 17114685615)) (node (node (lf 10805829783) (lf 123157785346106) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 66526426882073) (lf 3195149))) (node (node (node (lf 1122313) (lf 57349) (lf 1122313) (lf 1122313)) (lf 127005338427555) (lf 6644359235) (lf 122610245099727)) (node (node (lf 3025491222364862709779) (lf 15033171975) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450159) (lf 8560262138234951729288) (lf 62129454227529)) (node (node (lf 50031738740763) (lf 10201563160) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 114912858317001) (lf 16175145169)) (node (node (lf 53330676293661) (lf 12885884992) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244527) (lf 1794139) (lf 3162395))) (node (node (node (lf 1286289) (lf 12482723845) (lf 1286289) (lf 1286289)) (lf 128105521160359) (lf 918844288368394372) (lf 53332555735073)) (node (node (lf 47830836387863) (lf 10200743953) (lf 47830836387863) (lf 47830836387863)) (lf 91882494582086001678942224) (lf 981897982156300482) (lf 15906726091)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 94300641436780481776779288) (lf 12470404365078690807826) (lf 8389361724)) (node (node (lf 8265006124671624741008) (lf 126458199326806) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405495) (lf 120960977551514) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 139653010145376) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260897) (lf 1008927827197264028)) (node (node (lf 1433745) (lf 983045) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 127008023109831) (lf 59930162274341)) (node (node (lf 7896026205551422750854) (lf 819217) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 92484965266054652776169490) (lf 15906611405) (lf 17114734827)) (node (node (lf 8117414157133615939732) (lf 123157516910646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 122609976533143) (lf 3195139))) (node (node (node (lf 1220741) (lf 3277149) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 16107110512) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595545776) (lf 69825364418639)) (node (node (lf 1450129) (lf 12214255623) (lf 1450129) (lf 1450129)) (lf 15906250925) (lf 128107132035271) (lf 1908841)) (node (node (lf 101715631349909) (lf 100065759117336) (lf 101715631349909) (lf 101715631349909)) (lf 252231819058266134) (lf 1827023) (lf 1144046262452601006)) (node (node (lf 12819095707) (lf 131953878499386) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 66526426767385) (lf 3326221))) (node (node (node (lf 79791760605864921497911300) (lf 139269) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486322024707362447494) (lf 13624713411) (lf 140202699612319)) (node (node (lf 84672462880915) (lf 15435874311) (lf 84672462880915) (lf 84672462880915)) (lf 12819226791) (lf 1486230763086635074) (lf 66528037642313)) (node (node (lf 10404369013426501156891) (lf 102265856147496) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279136297) (lf 123709085556937) (lf 141303419347177)) (node (node (lf 87046201075363972919820304) (lf 119860189937736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823350956087) (lf 52232909905947) (lf 3178785))) (node (node (node (lf 1417349) (lf 13422362629) (lf 1417349) (lf 1417349)) (lf 8560118009301034123428) (lf 47834058006599) (lf 436900846807679008)) (node (node (lf 47832446984211) (lf 426001) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849705) (lf 5167996997) (lf 1941613)) (node (node (lf 6241361947) (lf 13422362676) (lf 6241361947) (lf 6241361947)) (lf 106115288604825) (lf 1810629) (lf 1040478)) (node (node (lf 2885984291) (lf 14362312790) (lf 2885984291) (lf 2885984291)) (lf 106115691372719) (lf 68725987057755) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 983140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 292766964886405152) (lf 69825498701915)) (node (node (lf 1695879) (lf 17046683653) (lf 1695879) (lf 1695879)) (lf 7315234859) (lf 1646665) (lf 486445941139210276)) (node (node (lf 31337759301653) (lf 1916945) (lf 31337759301653) (lf 31337759301653)) (lf 270246767524986916) (lf 5436465223) (lf 16175128783)) (node (node (lf 6375612447) (lf 131953610063926) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 999917878962077846) (lf 3293443))) (node (node (node (lf 73735) (lf 3178861) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 17046683768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602263833815416992) (lf 123710025195727)) (node (node (lf 1812111379) (lf 12885426183) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 114912455598217) (lf 57731273498665)) (node (node (lf 7969714099905612644488) (lf 117657945423896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954168982) (lf 62128917192783) (lf 62129655578704)) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 123709622509769) (lf 3260687))) (node (node (node (lf 7379454313395251101828) (lf 10200743941) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 55530236715075) (lf 9371954918371161129118)) (node (node (lf 29139004497941) (lf 16107044871) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 129206509478091) (lf 132506789404873)) (node (node (lf 120407060603027) (lf 119858042454056) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 8855378520966094717072) (lf 9445818463007429755056)) (node (node (lf 123705863954585) (lf 15705112648) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705591) (lf 414381199000682522) (lf 3178789))) (node (node (node (lf 1679533) (lf 14630469637) (lf 1679533) (lf 1679533)) (lf 8560118009301034107016) (lf 56630687883331) (lf 8302034753247350751392)) (node (node (lf 100615582834835) (lf 12482723857) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 7315529805) (lf 68727060930637)) (node (node (lf 4093878293) (lf 819252) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 120960776175764) (lf 17249067231)) (node (node (lf 3422871587) (lf 126458467762266) (lf 3422871587) (lf 3422871587)) (lf 140200686117023) (lf 68725987057741) (lf 3277113)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 94569275629700) (lf 131956831289446) (lf 94569275629700) (lf 94569275629700)) (lf 141300197744801) (lf 53332690001951)) (node (node (lf 927837191354318982) (lf 1105937) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009381) (lf 44535120437257) (lf 57181517660230)) (node (node (lf 3246879176145877778452) (lf 983057) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 270246767524872212) (lf 14027448519) (lf 17114685671)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 66526963769431) (lf 3211529))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 5570601027) (lf 140202833862871)) (node (node (lf 3422740499) (lf 14362001415) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 128107132035209) (lf 66527500755017)) (node (node (lf 7969822190145161560200) (lf 126454038577176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 62128917192777) (lf 508966138500743216)) (node (node (lf 53328528793625) (lf 12885721152) (lf 53328528793625) (lf 53328528793625)) (lf 103916332482716) (lf 15101272217) (lf 3195157))) (node (node (node (lf 368669) (lf 425989) (lf 368669) (lf 368669)) (lf 3837174995301750325256) (lf 11953940561512599404548) (lf 53332690051153)) (node (node (lf 702645114753925252) (lf 1015815) (lf 702645114753925252) (lf 702645114753925252)) (lf 62125695672361) (lf 120410416439491) (lf 131957033582792)) (node (node (lf 120409073901723) (lf 15704850472) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 5839151171) (lf 6577340466)) (node (node (lf 123708011454617) (lf 139651399532616) (lf 123708011454617) (lf 123708011454617)) (lf 69823216672799) (lf 122610245001371) (lf 3211559))) (node (node (node (lf 647185) (lf 819205) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 118210990497987) (lf 9445746396616225063072)) (node (node (lf 118209782161559) (lf 13422362641) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 14027432139) (lf 13429734148748914294828)) (node (node (lf 10537361557) (lf 983092) (lf 10537361557) (lf 10537361557)) (lf 270248416591036442) (lf 47834326425623) (lf 141304358904001)) (node (node (lf 11476983971) (lf 14630748250) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 12839492374438441746460) (lf 3309885))))))
set_option maxRecDepth 524288 in
private def p2312411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7c318877297af03a42d2858697ab1acc3514bd387e203ec19b4bd1935a0e5c4e142cf80860b3a5e7c30105fe26125e6c6530ef52f2e46e809e97931a0450e4bc790861ec25e2c44f09d12f0e180831697830ff419e4bbf85fe29ba5dec2210d452eee171873e97731ac43484b6996d224825dbc6810d6e2db25b4cb6912092ed62d98a52974f18044864b6996ee2da448a8ba70ad224445d9c59117631a045754baf8c0201aa5b4cb6917232e4448e4bab85fe0d1c1964ba78d6624425b4c56916ee2eac48a859108d22da45d34bad84422c7a5d5cb7700d616444928b69090e24043008911121a2ea63788b34974f1a7c3408910974b0dbc2164ba3819a0e2a5b4c6cf16d224025d0c4690b212e7e3588af496cf16745b3406b96ee02c42b480ad00ce01ac307867d124a24442f588f116f624743c1881711f92e06024825c96c32e045b088f496d302c405586af0d722da42644b9d8c4e1dba5cdc49f04c12e661e48770972f0ca43524b95865a29cc19547b58f6a022a5c9c4730b0d2e463868918971f110c2674b8d8e3e24625c5c01d02c22d225c2c6f10d212dde5c288fd16ee17ac49288f1170e23e41f680af015a1d9c1c9877708652e1e1ce8766970b17ac4928b87123a2e245c2876a97131bc44884b8796ba2dda5c2c3a711e12dde5bb8091011a1964300865a97070f0c1c9842c97030d1c4784b7f8dde1d8a5bbcb7716fb2b0c4944b7b8de21d8a5bcc3e711f12dde03580670c7e19243074b758a7e16a43344b7385fe0c5a5b8c0ff16212d562d68b5496df083c53c4b6d841e1a525b5c6ef0d212da6243891496cf14fc3344b65841e0c5a5b1c0ff06d604f25b0c0ad01560cfc1ae88e916bf03fc09e4b5d8e1e24625adc3930ecd2d66107831a96af083c18f4b55839219aa5a9c0e90b092d460708584969f0b8c39c4b4d837e19ba5a5c2490d592d2627485e8968f14fc39f4b4588e61a8a5a1c0af0156090c1364b4188b61a4259fc55f0f192cf611586a29677070c06b811e8f1f21143c747b38f66022a59cc0e90b0d2cde14f8299082d2cd629f87369667035c18c4b31872a104a597c2210d412cb61ab8301072a0c5a3d2c7a500c92cae1f98a6784862c7a3c6c78d14cd2ca61e1839308652c9e2398582964b0fcc21a4817874e1d9a1dec843102d0eee1de807307752c8e1b48b21848609d258fc36906692c761ac8b1b8092049258cc1a7036610ca58bc3f30ef52c561b781df02792c4e2e1867c962316d42ca4abb868e2aea587c4830b292c3631e84830b2d2c2e1eb8ad296130f3c3b84b0784420ce2557c3a715312a4e1e78772951f0b8c1304863911e218c1ae885e9517022c1f087b7107e200a431ca8b01d2218c44780e115262a3a3fdc8450ff52a3e435885f151e219c57883e706d20cf442d8221155e1b3443f4b0587861dc256dc4730d3d2a4e014802710be0c7c1d388929517038456d888f10e6217c5828863152621ac1ae8a8f10ce2bc41f38369067a216c1108a8b155d2a4e1ae8029004e009418f8125081e2a4a582c88f06ba2aea545c6c10daa2a2a551c5190edd2a2e5458882906b00ac01286cf15451eee41a879b81161e6c3dd4b03873a0df2580c53f0cdd2bfe2ae86130ba52bbe0b085e895b72bbc56d4afd82c20e42573c2cd07112b6e44780e110e62b6c44b859b10e603845734afb874e104a57cc4870b292bde340875e95eb1a0434f4af38d021a8a578c3e7066d2bbe2d3888e95db088419e45158a2a133a167c2cf013d2bae234869e95d318843b74ae79586164a572c6350b252b8e1a8812495c318fc3bd4adf890e165a56ec30706551f1e42187c695b716b4558887a95b3009c012812495af19242f247c9908a1f2256ac6f10d6229e2569c61d0ee52b4630e876e959f0f0c3b94acd85f210d2565c3970ecd2b2632384e30bd12b1e1218ac586d20cea561c6110edd2b06121833c957f090c19c4abd8c221dca55dc029004e2ae617f831a956f185c3b94ab58c22164a559c36907e60cea558c5b10c7e164a549c1c9152621ea557c029004a0972556c64b0b312a4e2d88a930b252aae3558598955313942f44aa78c021792549c63f15252a9643f8a9d11052a8e29f84a895432a3442f4a9d8d022a7254fc6dd11161bc443f4a9d805600a434a4a9b8c92166254cc5ef0ecd2a5e238869e952b1e343f2827895271dc444b4a9187860cf23f0c8410fc12a3e1808a8d8052009c18d4a8b90de2a262438a80950f190433e4a85890e1ab2409c841102518962ae862508f2160a541c4690d592a062d9859494ff1e042db863f0cf929f6180839d062d29ee17f8343063529e6340869294ef14b4169809e94eb08ac3504a7381e203bc5274a7182c21792537c0e9065929b6115832a94d70ffc1c84a69840608023d9c7b30f4f01943c8c7910f4d299e3c5800c94cb13943764a63801a01943c588430f492986362869294bf205c421881e94bb138c52dc64d0bc129661eb877094af1bc452ac3a70ec9294e243859094a311f426f8452949f08bc1188a4d801a022c3c788450f65292e3d9808a94930db409e4a4781fe1652522c2430d59290e1ab8986948329044f185a9139929062cf85a313a128fe51e898706ae25a251ec347069a25b251dca3b142e28843588a2e947728ec50886b9142928ee35986c5143d) (ReplayFast.packedGroup 6 0xb8c4564c99944e14fc4eb4c9785c60d4c2084c9587ae0cb2248c52d0921324e16c873c99231dbc51c4c8f87b60f643d9479581b21e543e14c8d81c20cda0a4c14914c5322e3e087a8991314fc2534c87815202943374c858d0226ac641c71f135924264848019002a005c4144c818e3e25ea63fc3010ebd31d663a814a82d3064c05e8169029531f60e58c7b8f321f5263cc9730c2625c263bcc6f0edd31d63e48a4a98e731cc1b08357129531ce4a8835b12d931c6638834f06b625a2638c94b068e2532458c395116131be6378c7113e6189c4f14c718c2e18744f04c6f941e27c43098a0098db282c2f789fc8a43148429584c898d714f429b87b298d325642d4895298cf0d94024826098cb286c366896698c70b34168820098c30114020859498bb14ac24a4be398ba1dcc62d8be298bf06c40b14c5d933e2a4c4c248e191c2289a62dc3d70ee5316629f8049094d2cf650d8967144a26743408b3c98af026432c4c55836a042246ac4650985230646a88c096cb1b243688a1691cb02ac02b48e18de2284a46eca030bde27d246ac8d513c6169c49d48d982060cda46ac59f0b5a24da468c8790b3e2292466c8290bde21e2464cb870ec6231637889769183282c4f685a1128922f601780330aed22e64ba89710b3e25fa2bfc57f065d22d61078a7c91630c041a98b64915b07241af841686930c1c1e2834914d922a61068a788043223401048a590ea22d2450c86d1161227e43288ac912b2254454487990fa229242ac8911141213644c889e90932224424484590e22112421c8611085210642c8840907f221441f4839910220e2419c85d106520b6434882c905321e4414409f90aa027a413c855104d20964298824807f00b401f4035909600d2403c023100d07f601881fc80af00b402b4053805a014a02ac02d00a90136051804c8097028c025404f8146013a026c0370099012e01b804a809f00dc027409f909a027a00cc019013d005e00b809e802b005404f402191b2008245ac8c1004122c645c8020915b22c401048a991c20082452c8c90041228646e8020913f2394010484991aa0082422c8bd0041210e456802090832294010483f91a2008241cc8cd004120ce4548020905b22d40104829918a0082413c8a10041209644f8020812b0254010409381260082022c0450041010e0218020807f00fc0104035806a0082403c8490041025e04b8020808301040104065900e0192006c8070019022e419808a8f2f20cc3cb47ab907e1eaa3ccc83f0f311e5641f8794901f20fc40747a3907e1e8a3c9c8410f251f6e42087da8f8321043e047a190821e8240cc84510711fd6422882c8fcf211440c47e5908a1f9a3ecc8450fb11efe42287be8f6f210c3db47b990861f922b3c8270acd1ede41285668f5f20a42b3430f8fea0c3a045c7b901151eae3db808a80cb1ebc03247a98f5201923ccc7ab00c900363cc800c8f2f1e5c00647958f2a00323c9c79300192f7e2d18bde94e700e45394a4f8076293a3c5c0290f152f563408bd496770d5459d4c538d622faa5e9c36b17a52dbe35b8b6e906b16a441a42e9814e0ba2173c0a705cd072e05281ca839f02940e741cd814a073206cc02701b10b9605382e4842f00a410b42138052084a10ac029042903ce01c80f2846b00ec11a4233807608ca11bc03b046d11ee01e847a88bb00ac22e445f8056117a2a0c0a90a810136012804c809700940254545815215122a1c0a90a85013e012804e83fb0a9c0fe4495808a1252248c0450921124e022849280af00fc02b455b8162156a2acc0b10ab1155e058855681bf00bc06f42fb815e0bea0f0c0ad03c1079e05681e680a700fc02941e9815a07a202ac03f00a9078e05681e294ef011453b41078082041a084c04102110436020810c82170104085424f8086093a087c041021d0bf605782fc843f00c410f41e5815a0792128c04304a10936021824c88cf00cc233421d8062087210dc03104352ffe0568bfe978b14045e2478b8d021a1c344800d042a1e2c42187d698a3169c5a94c4f83920d542094c4d80a204f2625c5230ead312627185e0988f0f743b84c4580a204fa541c2211505310e069811e98831c0c3828078987f05e43b34bc7978e022a61ec4730e1130ee29f873c8f63210c3d887710ede0f74310808a9873129c254843b08bd30de2fc8c35875e1d9a619c3df1863188c3b94c2f81ae0ebc18c4c2d85fe0d1c615c3af0ece30a60bc83188f5b019441987ac984f189c2ae8582984b11cc57a4c238de21cda610c4450d3d307e2348c030edd307631a85908f1f1e3c006479185ca01943c887ee98371a0434f875f088a11ea60cc5f7087e305e032845d0f522036420880c982b0af415d832a98270a241c4480b908a202a0fec1fd043930460ff8388981f08bc34486a0981b153c33b4c0b8c2e1dba604c28b0711301e22a8694980b0b541c9842e980718442c84c018bde2dea5ffc1a502fa078a384c7090d3d2ff629884c297f70e4c3b24bf98de21d925fbc6f10e712fd631e859097e717bc3b14bf189c2114a384c7590b0d1c1e38380770e112fbe0458bc70fd92fb634986970d0611725f5c6810d412fa6121833497cf1b245a74be5860e0f5c1be4be38792261a5f0c24906792f7e239858897bb03a42c44bdb8bf21d9c0b9866a97b3)) (q (ReplayFast.packedGroup 6 0x10c25bbcd8d015a02c45bb867e9b1f077c2dc8b629adf35bc653cd751462329c4e44d6f8ede28c451a8d6f01e5363605680b10cf9362e3ce804c9b1313cc6474d87809a36161308d8384ba0aec1744d818a8235f603288229ae703cc6b98d7d0f0d35fe2dc8cb2994f0f246534d7d91ca28d451889dd0ede35dc4a381df1af227bc2dc8b6314b2266a6bcc94703be184431389ff145616fc30085e10cee138c26e85569aef0d6c65086d11126248c46f80490b5e2ccc6bc8d769af71f540e74d799546146c2534d778ee2323c29d873709f6333a6b9c0f30ede35cc3c34d7586b60d4c4e34ca7872a329a6b9ca35146235be3b8861107ae266c6b789470b8635cc65989ee9ae70f5c4cd894706d6170c0ef83c30da20d6c308862713fe180433b8a190a62332439e839305aa10b26b7ccc30da20d6c449892311be0c045998d73144635bc28d8b9f143135ce1ad8b3319861b44449892311be0c046b98d6f9a26323c6b78a189ae7184431789ef1ae316dc5294d6f841e1bcc18d869301a6336a6b6ccbf12d935ae2ce84731ad31a7c3ac85829acf35646b187a51acb17dc37b87629ac717e46b0c3a10ecd357e40687a89abb0b7c39f4d5b97b614e43d24d59873e355e37c87649aab0a843b24d53873e1d926a8c689044a1a826a7c44f0a02119a106c80b0f4e08345f64d4d8f421ea26a5c1c901b1352629e84fb0e6d351e2358d409a8b1a045124d43857a097a674c4f9198d2b663d687eb073a0c0453e8ce915b135062af85829a7f0b7c37c87389a7b009c014831c9a7732d44814c6b815231aa69cc7ad041e34de41d86fe9a6b0e745c38c370eca17dc37e87a49a6704ec09e818503c9325e1ca8c969a63147c2ac4d2b9a561782697c7c101b114de29b84ce9a5b11a45b84c7b8cd619a40c981cb0a7a31ea5b3c59d0a7e2d9c0ba866e9a5706c42f34d2983961eac3ea4d278cde13d43354d2582fe032c06f4d238b66164a644c03d006e322445d4d2184562b7268fc0d9063534761808d1c95b32b641bf4d1b9a26346c27a87a69a3b0e6c6144d1b9a261cdc27e87a69a330e541be4b3386020e6c5994d17815202943384d15873e1d9414b837a9a270f6c1ec8a4a9a1b14cc23784a6992b19ac33481cb09ee31ea454c6fd1151306e1838c9481e703cc60d898312ea34343b789829a231dcc1ec83db0ece1d8c3348c91073e343e27b87b29a1b188c3108d0f0bee17e43b888ef1156217c1ec8d0d1495343e3b38763073e0e843b886210c4623bc455885f07b2292c3d386fb12ed34363d3839f0eca1bf44bb4d0b81c2164a683c8f1002a006400b8842995f32445e388630f9e13dc6574cf58b3e27c2079c0f31836341c67a835b183603cc6368b8699eb03cc60d8cf51a0f256467d895699eb306c6838cf49a130df42e587729a0f03cc60d8cfb073a33244fa4d05899e2074032889b001933ee2f78b8681e703cc4b38cfb1a070d6c51b4199833202f40a64cfb81e6306c67d89669a03067c0ca8122894714cc23784a299ff068c30d8a4a99fb1a0435b869499d3066c6744cfb873a332450d4cf9857e09e2079cc1b01e6256467a835b141533de2fd8799105d33d61ce8cc9140533ce27e85fb1062328403240f381e61dc2672c0171065322e00b88549887322c06c40f39836310c07989628a7317dc29c4cdf83de0a5413c40f387ae25341e185c701e60cfc1ae892b19be0f5c1e483d907b60e745c387650bee30dc4a6892b19e6229c42d88eb19ca1e9c37e895a99e7184430e8cb512a903ce1eb894d114e23ac1e483d907b60f0c1ce8cf30b5a2e1c61b87650bee03cc3b74cf392a2229c42d88eb12560dac6798cdf8b3e337a679c39d170e30dc3b28bc30bee0a844314ce3816a15842c248638f4e218c5254c439836338c1ac835b188533c600380d898870f5c4cc894518861dba677c5330cdd310e308861d196a27b256cc20504f1218e3108c91154617dc63e866e8f8b009c0128863024103ce1ec83d707b60c04310861d0cc21eac5258ad90f9a1f143d3829706fe05340798c4299db03fc09d4ce399c60e74664890e99c70c0454685c7170e17dc61b83d907b60c041ce8bc3194233a410287ad19c60dfa675cbc3194208145314ce98602328418c8799016e1f340a64ce7800e002c2b34ce58fa2292c55181cb0cdd338e3f5827899c318bc3b74cdf9946255266ec27906fd32463108c909837306c4c04cdb8d0a1a0c3c74c1b98362832079c0bd01e52ad60708ab499b30e546274cd781fe2be62dd8af899ab028c0538260888311043af4cd38bca05041be4c91954619a260dc30112ca28e451a835b173228641078cc907360e6464886110c46188430e8c1a99a3006400a804298371b344f788931246237c3b88a5907b2266c5258bc70f361e9c3f68815196a3334174894718ce277460d8bb51445333e02484a8999b1bcc665c53d0e6d33261078bc2998f083c34b4cc58d0e1a245264cc386b632861808ca08b5714fc2d58668998315943c94cbf87921dca65ec70100ca20f265dc913119e1eca65cc6d513a532de0e48122996b16d4659c0ff0b2532c62b1875e995f072c3384cad845208945264cab8bda14e629c866899532ed4544852f036a195a653c2e3082132961b58ca381fe0cda650c399193f082c18b4c9d84c2097c0f682369937) (ReplayFast.packedGroup 6 0xcc017887d0aee16cc56888749c4b00cc01685550b6e132a707ce1f088e22644328e25002600440078e0f0041389644080130022003c3b387631b820ebc37d8dbb9b762122711c6170ee6174c1e18141071538861d987990ff9387e0098011001e225270ec59b1c3700cc0178e198bd615da70bc4fd19ed36c6017802d1b613856223889910d229644324e13873a2fe2708c289013d106620c86789bcf03c42c24447888e21826efc7990ffa0ec2223c0130022003c6f383f7088e22946da86530ef61dfc44a802111121c7c6ef88cd1c1f2dec4404ddf802600440078ddf170e20b46f4c15f100617a26efc09b002617ac2f281ad117a16642d98492888f21946f38ddf088d325632785e096a7057c2f248038dd60e42223c57900260044007885507ee06442068b5310b2111c3bd86110c8a193c4688895001e004c008887d10a6008c4668bdb0ece1d8c1518c94888f07542bc834705fe0fdc3b6802f005a004c008800f0f021dfc3bb887d11a2225401088030b0a160c07080ef026a06e41b781411066111c416815f105223342e9444790a6212c011839d17861d7c6b38205088d200e0ea834705fe0644206802f005a004c008800f0c26186c414880301c204d40dc836f02be20cc43488b51101200e429884b00463634401832c96a7004c008800f10aa0d1c17f83f703221db420688531096008c2d380e91b1a0cb46f4877b0f021dfc43e889500422d4c30d88038f562f1c4018d6707c537a63088c509bbf21946f381911c1e0fdc0098011001e1dec3bf80211bbe20fc6f488809c1f004c008800f0c9e194c7074de98d621d7442580130022008c007878110fa225442a86f110860d1c5bd87370bf2370439c8c1518d5379e6f48de69c1f20a42ae88749c1b004c008800f0bd617844664c3187b630c2705c0130022003c34088490e3e2212704c72b013d381e1ce87649c0b14fc3384e03847e0fbc19d4e0184220e8c18b4dff988e292a6ddc85300260044011800f0e1a1dc43b7883f07ba36ec3598af49bfb077c21a4df3805a00c46f94dfb8aaa132a6fcc6cd041e1a4a6fbc0e1037604d26fac1bb082537ce17c82769be31a0c342878c9bdf20fc5db883299db00bc0168cec9bdb00846dc883e9bd704fc09d81a703c934c62638d31099537a639388889bcf027c39288889bcb1bc40104de38a4e179a6f0c02f005a075407d81349bbf1c7c4444ddd835607926edc22b0d0e0cbc07787928e1701d4039870a9bb311dc23c8a4c9baf0f0c1c54dd58aaa1322226c44d092916862d0861b17b90aa61c582a90721374e0d286769ba30b8c368873c841b150410688209b9f0eac0e184169b031d943b183ab075213d46c04dcd8d26372e3ad83169b930ff41c44dc789de11726e2c90d002e005443c4dc38bca17a40c6850300f137061d686fd0ec936fe34283030ebd36e634086b11b721a7a6ddc03d1b7d36e63b7851b1b7600f43b88db903461ac434086f11b2a1cdc5e3879b103e2054348851b087613cc23d861d0a8136fe3d38db29b7b16c42c84dbb8d621a04378873709321a426dcc2c118a536de3af832d06561a1c07180e5149d36d63c08ae0820f06b40834db38a3636b60d18a4a9b1b0cb4160832e88d7157c23585869a7b034c182831887330144263405787320e740798dad00ad33ce00b80190081015e65380f306ee0e6469e83bb0f060e741eb83c316ee33cc6648057133133ce65380f306ee0e6469e83bb0f062ddc1ce83d70786264402bccf300ae3632679c39919e603ca6d8c1df027d36be315876e9b5b33cc2df8d8d928a24f4664c35b199134f61cc839d079234f46ba8cc9137d34f61cc839d07920f5c1e18ca701e61e0c6c68cf3873a0c0432e8359116a34f46508a171196243c6794dab8f0615545c38da98bd6369e56186749b1b3634664833f06b610c40ef89449b1316bc2d289ec99e733cc3b74399994e1cd40798399146a330c1ad85bf128e2ccc449892311be166c1e483d907ae0f6c2de85b113ba27bc36a80491b1211cc23787b501161f843f982e91939362625384a51546362202bc1df06d610d415683bf031a062c33f813f0aaa015a6d2c5530cfd368e0ef836b027d36364df89911b1a24f21ccc3991469366606480de8733329c079876f06b63694308835b07920f5c1e1830107260e6c1cc88df1126286410786cd0636335406889c91b461e0c0698da71b3218ac6898c8f19b61a4c27d86949b4f19d42bb85310aaa11544ee8ccf8b5e333a6d2ccc91431368e4cd89c9128e1e0c6c64da183be10c26cfc23705d2096a6ccc60113fd329e6538ad91b31367666f837a9b371b144ad41f383e608526ccc961073a1d94378895a9ae71b2466ec6f10e7d2b66653876f1ae635dc1ce830106b61b445c387651ab20c5c6c986f7040a1dc468e8301073a34f46ca87a515b21ee42e58cdc99e72e1c1ce876509fa0d6c68e8c8f0c5633ca6bcc4fd1a6f1eb469b4d77873a2fe450b4d73873a28bc1ad8cc91429111e223878c9adf17cc2fa8c8e8f77077c33c46338f7618ca653c965194e35bc4728d73060203cc5188a3513ba1dbc1ad86111aee251c6bc81df13de16e46c786790cfa266c28383d7065a155c070851f0b2d365e01b803b1196083c12e4d958152029c39e4d9387b21dc26c8ccd5041e243a6c6c1df06d6))) (q (q (ReplayFast.packedGroup 6 0x1dcc5698617114a20a456488889a1b03fc2dc8594993f170c6d84bef89c61d9c2f58b318a5e1782432c195032e1dca17ec2c505f9203e3a2877a8f470dac299c0ff15e1128e168824c88df0dac0ef842c888f0384578440f849a0cf212cc5eb0ec50456160811484ab07dc0f68316822b0aec20840f190c20954432811510da03c444c83cf081d095612a8871022a21b443280f111320f3c12c4255888e170442c40f1801e004c0088255105a38cc2238859022a01bc036802f005a03c420783c308de2cc409b446f822a392c43a806f00da0f0471c440f90ca38cc223885905fe0454436834100da00bc016832d01c21e8c09b42238746327a0a7c3a3062e0a6420840f190ca04544368e4b10ea38cc43e80130022003c42a859f068203c4223885905fe214c42585c110e209641e58223029e001c2b080ef065e16142c3861b08e638fc3da414f8b3e214c4258bef0f3e33fc525804b0a6611bc0a78d0d094619a42c1840f0d9613e42af87c3101e117a5f7c85310961efc207814f17de343a207c1c7081e036418c4d0f8f7e004c008800f1bea036468783189beb017c1d28319082e05e470282e6844704544368865001e004c00882590796392c43a8e3310fa21542cf80f1088e2164429884b005e00b41298371044633fc525846f029e37dc2c44223822a094c1b8800f0026004412a882d04b20f0c719844710b201bc036802f005a088c0708135166307940d283b987820e2a111c00f0026004412c83c310ca392c43a8e3310fa21542cf811510da0d0417f884b00460cbc235822b044622143c785610b0a18443bd87150f1109664328e3310fa004c008800f10aa04544368341088e216417f806d005e00b419680e1077209641298371026a1e8e0dd81e50352069459843b9874a071c2094259822a21b40098011001e343c725887510ca0bfc08a886d068238cc43e859f065a03bc19580f1088e214c425831904b2104212ac8651c9621d4719887d088e216417f811510da0d04429884b078a0e541dc859b0b8221c420981c703822f0c18c8add065a104405a825504b3096460a80d90f7a1f0c5e387a3009634321dcc11500de01b41bb83b910da0e5443283c51c9621d42238df510b138de38787889663045443688650682004c008800f08262cc41c98e369bbb01b4017802d0b6a04dc6ee85929c97111c42c811510da00cc01780130022003c2da85771c9333bc44a4e4785120e42722cd4d0095390e3ed82149c83146c34f4e098e52382271fc7e1046929ae1448a6a9c7b17ac33c4df5868200bc0168e391bea04da078c2ff06820f34078832c84b30b54110802d00621abc12c827110b938ee317846f0b052cc61a083c5166138e6432857905fe045443683410026004400780e1021e06b419681b3078a38de1c5882c9c6b1a0c3c94dfb806600b436e8dfa9c67111c42c811510da004c008800f1c6316fc716c895117a33be2f58816888f004c008800f10aa111c43e8cef0bd6385443a85a710ca111c43e8cef0bd6003c0098011022a21b41a082ff10aa225470a887501d20e9c69e8317185e0cb46c6832f079a07b42f58e1510ea214c4258033005e008c2bb85bd110221c410886cb08d61e3c3c98a4b0f5211bc7164e15806600bc2d885769a1f0e9c44a4cef80260044007811510da314640b8894888f003c0088013088e225259bc61318a1111e0098011001e2154432811510da072432e82ff0682214c425806f00da008c1d38c2f07820c5c6278b3707860f141e583cd105a0e241c584470bee23343d3815f149638cc4244447839216b4429884b00462d543b586710a32343a0a7c61b19dd0456448886110ca111c44c8e150026004400781151066053c4404e2b87161794713c3931c3b17ac3b3414f9c3e083c366834705fe0ddc20688530046370418d8317075e383c3d387a50f521fbc3e3880d1c36053c069814b1c561d646fc86950de210fc22e8c67182a0ba270dc3df065a06843b94e0f8df6331c3dbc4f90ec5053e107814f0f6d36ee05b814a8f6f0d1c6e082ff062e0ebc3b186fb16f622340098011001e36ea0a7c859068e083c17f86cd062e0ebc1c9831b1b821034429884b005e00b400980110046003c70e87611bf2331c342868309f221243c687a7016a0cb46c683c310c6292c1c4838b10fa144c14481df0b7e027c0d68136822b21941a38e1506ee111c44c840d10a6212c019802f0046387c70785eb1c4e21c470d887d0bee17e42f785a90aee22043658dc118661e943e3814f022a216443185b507ba2b4c43a411590a621f42fc80230bee22046e080650f521e943d385eb006600bc2bb85ef10e204442e285791c560454003800b0f5d045617f88531096008c3db80bb0f2610fc22284a1094a14cc08a8e308f6f1d642f782ff06321d8434884570f6e038c08f86610edd38ae17f884b00461d7c6df86830f1a038c06980c69c37383c22388991c3e219470d8e2b110138ce2898e109c6336345254e2b9c4e21c4365834705fe00b40098011001e00c42d885bf10ea21040748e2b065e223411082f904e21b64612883e9c5f0eb46ab4e2b85fe0d1c61786f11b8238aa072c3df01ca0cb2716c45b09ea1282715c6cf10a6212c011876f0ee21cdc0d183dd0a6a14ec3d94e278bd6389c2de88bc9c530dbc6d84e278bd6) (ReplayFast.packedGroup 6 0x2176408845c84bb004c008800f1066387c096802f177a2204078825d0dae210c45a882d07ce128c19a425d8e6a387c096802f081a2ef407880130022003c434885504ba20b41f383351086088442e8c9f10f921a639a8e1f025a00bc2068bbd110203c40098011001e097441683e715e20cd411088550d9a210c107885d04b621f416a8e250f0604240ec843490bb220436688530046083c7078dc1186e096c3d687f305d2163615e877084bb387c4408bbd116a2182018c88101e200b40098011001e00c41398df3048608840108c53107d078e0b185e4825b04b40098011001e00bc078806d04ba31542d8887d03c60f0c1f383f107e6058c44c87730c22185c41485690bc9078e62a85b10026003c008853901e201b419b8335020a16340f18869112a004c008800f19da0e4c3b3885d119933b6218842d0eaa1e12434c0f110d20cd262ac011001e004c42180f1117a17ac44a8b87105a0f9c5788335020a003c0088013112a22f42f5806d0ece0e4c1c5838902ca176c16485910a5a027a29ccced01e1097601780f104ba347c29c80e11a1e0cda29cc02f04ba347c43e80f11bc2004c008800f10ea210c09688710a7222641f983351c1231544144d1f8b7e36c262ac0130022003c42a887118aa03c4308864d17be027c125888498ab03c41f988688a7311ac0888bbd1102214c42580130022008c0078c8d105222546e08c55117a16fc43e861d186e16146ad85390f321d742b0878d0f86082468f4c558c022b4443e485d801e0044009889507261d9c42485eb0bc2138c168809e84bb004c008800f10ea04b401780f11082097470580e10212315419981ad034e217444a886911323234715882890d31dec3bf86a90dbd2176008800f0026210c0178bbd110201bc0368869112a0efc45a842d04ca2172646c55d1919382e0098011001e210c5de8881005e03c4429802315e20cdc43483c307e62ccc44c8df715a622546e0839d0ece382c703425d81e2003c19a833907e20422096c89110e22204078802d0026004400780310d9604b442e8273048608845f5883e825b2184438812d177a00bc71f8881041e222400780130022220443886cb01e21c3441f8e4d066a08845ea849b04b9393607883ef07e2392e388809e99db16d46764e3f9102083c0098011001e33f44428e398e1a2122096c881002600440078021025a1bc444a4e3388ae1a0c34a4e2986061e32096c0130022003c44086cb177a210c1078253005e1a5c53c869308ae116c442875b0d0a0c5c18d889502ee0e4c008800f0026210c010888101e2214c425806f00460e746e08b7b105a1e942f583e715e21e3445e833501a6092c42c82fb025a10b2706c0f107f60fe404f4e0588d22f52646c6270b092ff63ce804a805f00440078013108621b45fe802f1c923852017cbfd0cba004c007801110aa00bc4208881108621b45de8853004621d444a83a7109232341e184130386381444c881714aa37dc6e08e0b8df633da702c0f1080a100c392809e991b004c008800f110221d4424884101e2323444c8337066a3154110877b0efa382c38f8a3b0d4220fa646c65d0022003c0098843110203c44298023102e29546e085eb0df622f42de88711c0a33dc6468b3a9c0b214c42580230aba37dc2fa8e3b07a20f4c3d94df78c4e1dca5fec013001e004442a802f108221b443e8bfd0022003c009884301e237dc19b4bfd90fa004c0078011005e2104421886d17fa37de1e18895074e313a5fec0f1001e004c008802f10fa2fbc45281051082225456bc011001e004c421886d00de01b41e08ad7119a205a56bc3a710fa004c008800f189e212456b882d07120a2404f84e30c8e383440b4ad780da003c1bb83c91596058c44c85eb15ad2fbe0708011001e004c421806f00da15e40848c55036606b47048829112a0f042f2838b0bd62e1c434402f8022003c009884310da03c4017802d17fa22146fb85bf0b6a21f443a8e05026a038407d8e09105222541d388491c520cd41258bef013d38a64408bbd01e200b40098011001e00c41e1833308220b541368833116220b456983fd113138262ae86130b093816078806d025a07940d483369bef00440078013108638b44364bfd8022003c009884310da38b444086810d6617042da887115b621d25dec0130022003c42a8843177a0d5c4364bbd802600440078855067e210c1ae885906b62174440802d0062382441f86b30d022ef4702826d04421a8c5fe85c10b6a21c4239887497fb22040098011001e2154704883f0d660cfc421835b10ba1a04016803106ba21645de8e0504da088435184691bee21f40788033005e04fc67688bd037621d42f584730ce22ff44224e05805e00b417c842b1c0a04fa704c33f00260044007885510860d6c42e835d10b237dc0788d0f17d12ef60098011001e215419f884306ba21641ad885d110200b401886b30d0238242e085b51c0a21c443a82f908e62ef41364e09801e004c0088855067e210c1ad885d06ba21646fb887d01e200bc016813f19da22f40dd88750bd619ac308861d162e2262702c0130022003c42a88810d021acc34c802d006217042da88710dbe21d42398bbd04e537de2df8e289a1f343c43e4df5802238242514d0f81e2378403680130022003c1e183f307ce0fbc44c8163013e)) (q (ReplayFast.packedGroup 6 0x330614482d30711327e3b187670dee0e843d24c758d1a1bfa287c50f031a01e2630c563198131462ec85d1033605bc63a4c418aaa16f433a4b418df62d0260cc3f70ef52fbe47a8017002a006444f4bbd8ece22f63308412913315543c1867e911b00ac014869691131a346e548859bc61792420c8e9002e006400a884091030bfc57b487d85c21eca43ac43b1a81003e0078dc290db003c6794861801e334204ac00f0129024e00780928083003c0204097801e025a021c00f008521660078c60808b003c0224853801e310203cc00f00f1212e3af8763186e3062286c50d08cd14e636d86ac89a3170409b43b9816a1e3212ec50109cd03c614882b6813f0d1c5b940718a3236b2037c63100db0f4c3ba40338c3a19a2018c4d1089500be2c3851b0b0900b611486a080470da41f38be88027003c021804105fe0c0444f8bc11059004610483030635003e430800f0022004c01188950b3622f42f58763004600b443a802f00da21b2017c03101e2004c008800f10aa169c42c836b1a3d00b600780130022008c2cd88bd10922254017889911021bc444686ef006218040788033005a01c442a806d1142363c42085af108a38946fd85550dae130c6d58483105a38342738c9f1c221bb2036c00f00260044011859b1c5900c607880130022003c43e885511a216b442c853901fe0dac6ee402f91021bc4387888c80472224007801300222204078802f00462164421836d1066083c1b5886d10aa2cb44168031110a01b43908e0c80db003c0098011110203c4017802310b2210c1b68833041e0dac4368855165a20b4018888500de01b412e87210e46027c0af83b884bb003c0098011110203c4017802310b2210c1b68833041e0dac4368855177a1b34596882d00622214036825d0716059407d833d0442096c171884a84bb03c4017802310b20dac037806d0781008e430825d001e004c008802310a6225256bc1ad0211298e3a1867a90a700c44428ad714a9212e386888c80472ef40098011001e00bc07888a111020da4419820f17de0c6c06b80d30026004400788a1112a004c008800f005e03c442a888106d220cc366820f00622214429884b00462b5c34986850d06383c5314ad7801e004c0088ad711012fbe0098011001e00bc07888a110aa22041b488330d9a083c01888850eb61a4c70f8ad78de238e444648718746084418f4031801e004c0088871105200c44368df510fa210c62880130022003c2f7889490e337d443e80130022003c078802f1bda210c1b68841006221b444a83a7189e0f0c4388ad710ea2fbc009800f002203c444088551c2b1acc3408e0b965e0cf256bc86d0022003c009884310fa22541d38c4f078603c456b85b3020a192c2c94871806221b4008800f002603c40178ded108637d443e836d108222541d38c4f07861a644388ad7013604143258aed89261662438c871006221b4008800f002603c40178ded108637d443e836d1082220442a8895074e313c1e1887517de11cc5768bd49beb22040098011001e21543598843006221b43408df51c2a22f443a85bd15b621c26fac0130022003c7244df381c20cf26f6c00f002600446f6887d106600c44368bbd1102214c01188951be60444421820f16de0e9c37d86fd063e0c5c61b8305188537ce1ba802e9bdb00c4436802f0026004400788431c620dd26f0c3ab1b6317d43b34c9f81e2004404c8105081d1aa631687728063387c0078013002200bc078884306d220cc44088550d0237e435488991b722234424871301e2003c0098011005e210c1b4883311022ef445a882d07ce00c44528699049a327c687c1050679327e078800f00260044017884306d220cc44088550d0237e442486a9113236e4725888c98ab188c3b746a99102004c008800f112a1bc4446870f109100c644080130022003c01780f110aa1a044218369106637e41b588410af200c444c8c550d5220a262ac0f107e622040098011001e3154327877b112a1dfc6f24c5581e20fcc00781091bea0cf2354c0f107e62204340855d1b7e1d7c1828c550b0a039c3544c5581e20fcc30886130ef61e0443e46a98d3203c4429884b0022008c2c2858301c2376419e82b9049900c644080130022003c01780f110aa1034421836b10820da4419820f0d022ef46fc8ce10d5233f427d8853004600c412e80e710ca2f7c2c4811f08ee117406b8d5e8d5300bc0788369081a18bc31880319102004c008800f10aa1a0441986b301e20c84429884b00621a843b882291515097644080130022003c6e08894825b0ebc06b831e80631db40098011001e20cc42180570ee100be01780f100260044007812d006222641f98337066a097442a86a918aa1dec0da8df498ab08844408033005a004c0088071001e1dfc3c08c9f107e09345ea809d08d2315264fc033005a01c4355872918ab156426246a9805e03c4018889907e60044096825d066a1aa444686d709451aa607883f3066a1cd435486e084bb2204009800f002200bc078803111320fcc5f4883f025a097401086b10d022cbc19a425d8dba37ca018c8811c3e04b401780130022003c12e80310dba1b6c6f648919b72008212ec8910026004400788331102097401086c91c3e1bc4096849710a6008c5bd876502f6210c434cdc11c1e37e466380650d06) (q (ReplayFast.packedGroup 6 0x23b6069831a913b163439e485187fa0cd2058c7a700e1019e03389108143167c7044091848603fc19c408f84760cd2046c5df071501a62098417057a0b9a033c069123a019c5ae892880d301a448a8681124a1bc4358869101622434047808d0122341c44e8d49016224344928069122a1ac461b8dc10d021bc434880a110a223a603288110d3e10ec22e489d8de202c448686b1166919ce07480af85fe0cba056c3a90ec902ae342867280d70fcc58f40699bc6019e48c8091011e0234683892100ce0284428806b11d20d7403488ed041e02ac3ac875d1bf21a5418b831b054613ec21f80d700ca1eb440887f3124a117437880491b06319a055c0ab122a0244047808d1a0e01a44768921124a02b43ad8b891bf102b642880a112420244047808d1a0e02c4486806b11d20d744928dc1186e01a44768e0f0f5236fc107889d06361d7c0698e34815724940558091011e0234683806911da2dbc1078cfd09f61a04058890d113a02844288c371b8236fc3af87a5060a1e3421d869e81570244047808d1a0e01a44768b6f041e248467e84fb00d623a41ae8681005a02c43b680f30eba10fc18b831b0546035c0698e1080d30244047808d1a0e02c4486889d014221440568c3111e201a44928d3516d22f1a034c0ad122a01a452c88f480d3019c47e80b1121a248405688f118620244047808d1a0e0c0403588e906ba227405780ab014201a4428836916462d0c36d8203043a240418d8e3303d6364c0698a4c91e302c4574890c815b02c448688f915d22484048808f011a341c058890d00d623a42d6835d124a370461b825300ce23f444e80a110a202b45b086fb00ca1eb43d388230fc6241447a836907ce23c45f48393122a22245b48a4b037e188c33787730a86340424f849d0d2a1a8c104823296d31dc41608bea920b0d7444e80a112092d86058890d186e0d7444e80a110a21d943b183930bee23c43d388f5120b0bfc48240ad92420244047808d1a0e02c4486835d124a370461b806711fa1db444e80af015a028442887350de22dec3c287650bee0e4c3d388f1086623d45bc890581ca37fa478c0af015a0da41f3842c904f038455f406b80d616d448280b11b5901ae03581110122023c0468d07124202c4486806711fa227405680ab014221446a0890516d22d8c5b088f505fe23c41b788ed041e027c18d80d102ee15dc09b845501c2249434b8d8d065a37043b083df195d01ae048808f011a341c490806711fa02c448680ad0156166c2cf806b120a2d8c5b088f505fe23c41b788ed041e0c6c068857708aa249434b8cfd0de2209a478c0af015a02ac09e813f01c223c45c1832c9c570a7415184169b9f13f427b8670975f0a6c1734b918c4601b248cc9210d661b14413cb911229019e058890d15a21dbc058890d0ee20f2447c83c316d21034047808d0122184430b89090bca1784033838912321394413406780d2019c1e04ba38492087c1004b898de22e425bec6f50f492dde34086b714e9209e0468067104e006c1458162904f023c034882702c20a323bbc451092519ce0f68692816319cc48085bd175e02b4058867716fa2ddc0568baf016219cc48085bd0eee19da339cb890ce623e45d18b99125133ce0ba841291e3034418c88f08ce719cc4948ba396ee1df4679467392422ebc05880ad0ce62e8a547c3a705fe0c62339cb770eda2e2420687870e6a24945d7865d113a0284047808d012235042d185bf0ce623a41b1876f0ee201bc317862707860f445478bc712121fd43f685e114e2393c715876709fa17ec02f8dcf02f205d458d82e69c9f2ebc5bb867314e21784492877107861d94715c393123238ac1c44d1b8aba189c5934cf3923a24945c4808f011a02446838a5712212e265bb8baf016202b447e878112522e242cd8cf297132ddc47e878112522ebc05880ad17122e8e48285b119e52e265bb88fd0f0224a43b8808d011e02445bb88fd0f0224a45d18627121218c431789211a8216fc47486730f0624743678baf113a02841e18d1b11f217842f28b8901d20d44623846b149624640b0889d011e0234428809109ca209c0f5828b0f1e0e241c98d3d1a0d2e265bb88fd0f0224a44928783123a393c2c68b890e71393e44e80a11515346e4928929123a2274050885107b235645e38c9f1a3605ec5c4876497472ddc47e87810ede24a25bbc0b1015a2ebc33d8b770c722df25c6cba302112dde5bb85b1016202b45d7867b0122023432d859b120a023c484855d0c2216f44808b27171a2452726c773033e1612725cc471c5e1eca724c3a90eca0a7420b487d85b621f2170c6f905c21ce26abc3a91aad38fe07386310b092a3e44e80a107a20f4c525435f80920d7c5474e2b89ca38aa71cc3970ec938c627285e09c5b013c0924e2b8516209a712c1bf0cd5387e14e8410974f05841c7406b80d62da42cf8ba69c23214405087a9113a38441128792987f0ebc61f831e9c23227405088510f521e943c987b90606383613d81f89afb35f42a14dfb9042150a6fac5a3164d37b60b085e696f30bfc1808b7911e9378e5c689289bbb0e9c18c40c9827e04f4064810e9b870d6c5ac4d419a8236b6568890c9b57150c3374d8f8d2a1d6c18d4d41975e02c40568cf29a3f132422684ca99e72b0c33b457f8eba15fa668c28b0dd9) (ReplayFast.packedGroup 6 0x2db63be8674918b0ff41c383c308aa2314100820316da1a5450b895b132231c47924f318d2a28625b6c95d16da2842797c76f14593ca651c89ef0c3a2832793cf2713c92f26502861d13cd107e5e48a1287073c8c00f88851e6213542ef851d08ce12e41c186750cee107c3c343839e4622141c383831e6214942ef801f09aa119c0ac80790972164427184551e5e1b6c7948a2a9e6727b430e8a0a9e530f0c79588e10d5e39ec51689e90c3a3ca44ac820f14053cc67918cd11e5a1782797c6e104320adc13282009e5b18441e18f2a99eb283c67a8a369e571dcc5164f29945a1a5c793c61d14053c9617f8a6c9e47193429485e09e431a445094f1f867e0d1c19c8bee9b6f13d467b4cc59b6e1d7c1ee8cc49123224441c4f1d836606b41c84f1b835a03340874f1980ea01dc1df4f178f0639d278ac6b317d53b8600b8ee09b4b1e0c6d24f138de21a4a788c2ed1e1f0fbc21a4f0d85f21b6413a4f0b910a2f142f34f098e221c4c6f14b138aaa2c4a783c55d0c26167c2c14e45838e07247224149828a0522782c6530ca2218262cc947146231645064f0392b21b445044e81802a092c7404f018de2284277fc3f31dfb1dfc3bd414b8f8e052a77dc0ff06d60cea69ac5b31a6901ae11f806a9df31fcc0344ef783920e9c52b80689deb0fcc74e4ef384862a12778c0fb06753bbe0828ec89ddb00644244d0f880a343a775cc670d593ba61b48abe9dcf0f9c1c54ee584860da436c8ee3995a299a770c0150032213276fc52f036e3b7616980169db71c8c3908de29db31c5c38c8de29daf1f6c3d44aab8ca604145554ed589ca0a32769c48d091e00540224ed18032005400b88a49d9f1c6c633486d8e3a1c6c4364ecd86ca01240904b8186ca2e02765c40306693b26394872b1bc53a0e472813c85f718ec74142c385860bea763c36b15e13b1638e871b1bc51d563aa874f056d3b0e2f285e102b2137403c4e3d874e104c40b81bb1c793b064a0836313853afe36887368c1b1834429449189221ab275ec39d060234245c34d6f93e21dc452c83c313162c7c4aa805712e1327e6c987711b5e0f6c6ac8d6f178e327a75dc5f50f652a561e28a949d730a1c00b4eb78ea619e275ac3b7076a01e2759c3e70669387e1518e1e9d631c4438980149d5f3abc4ad86c114213abe35986cd12b9143e50c86cd12c9019e033850e801f019c007486d80ce21b200bc067002d005603380148033019c00c485380ce214a029c06700a50156033805480f3019c03c4ead8546377a755c06707120e2c141815900f13aa6359821114f20a8c18b4ea78d021acc3484b5f86da2d7a752c0670c12181c03c4ea38aba184c5934b938b462e4a750c2b104393a7e558863f0b62040c08285910a5a378c57382cd072206040b24e9d86da328a74dc3551a793a663be8ae09917019c00c8c8a9797019c326864f17953a5e633833c9d2b3a1c3ad832e952b0d3454a4a7780ce18fc570840114ee1642749c7bf0fa1298e3a08a6299cb019c00c8ce4995b019c19c8cad0d59060e0c18e1095cf0ffc5734e9180ce182c30680789d1f16745934e8d8c0e179a146c6ed059a0a32745c067002e005400c882c9d130f145cac34d17293a1e11586c30d453a16292845109cd138600f84e1051d3a0e03384dd00f218140a985e4950b1b6c5424e8182060cf2708c1ad1c2139fe4b984e312f539f61e18abc9cf7231458289829cf31acc4bc4b0f81fe2c3a63dc6dd18f539de1a889689cb706dc0d785e496a32d4419c48c59cb60fcc4b683fd12d639c44c0897d118a38e272dce5b12d1397629d845b0941396e1698e5d1cb539d60ef867c9cb725fc7388981147a25b4169897d078623bc42f8a9512d6100472d4a95872e0c1c5658e391ab22b741be837b09fa05bc3d2811503ea2a526ddc5d70ba206746dd4e738dba1d5a738c70f12f539be08080929cdb06cc06740f581ea024a735c0f312d539a66dc897c9ccf06d40db83369ccb08fc58f40c38186052a731c10102ba033a730c52b059d162e3188773033e162a72fc4730d6a2bd272ec3f71cb7341c392897a9cb325ac18389689caf140c2744b8d935e26a44a78b8d135539564d4820f129d394e2f485e10306058a728c4c108a21252727c8c512f938d64d786f11351384606681629c07019c656877a9bff1bc44bb8817137d378e033801510d937663408dd897731a045dc4dd98d3e1adc35889609b8f147427f85589b6708fc19a41e783ca079c0c28051027536b60c583c09b070b4c3964d418ca234d624185909a531c945154d019162259265dc067002e006400a8894995f25d452a89bc995b06cc53b4ca780a209da63dc05104e9319e1688860977f04142c9486180ce21825c6c6f116dd2b661298ad897131db46534b83868a2efa5bcc06702fe01e2106c0a904192dce6438c7a80af094c02b4ad98eda2b625b0c6c114e92d7601e8dd896871db40794b23807632b256bc0a51a5124a64418cba84470d4c11149258daa319a454c6b7115101c60548070924300f46d9491d86d2380a48cc43d1b8d1dde2928776820f03340834915898e147c265491180ce005c00a8019107d24363788e38920b019c00b801500322282480c0cd15ad23f61fe838b067a06b45c642cf80ce0b3a430c01710c123e61eb8adc91eb0e9c478c34116e5))))) (q (q (q (ReplayFast.packedGroup 6 0x6c127828d0e5e3cac17581410f0a1b7c25d84550d5e0ca41018ea104d210bc7ca43299e5609f416882eb06520adc136836f07751c2604c873086531abc14981410dbe094c5d18f2b02c62f3c15c82eb04fa02cc15b82d107260eec7cf8765007638d454f8d6f06fe0df40fa82790fd61fa43cb87e1046608d419484770e113f3e0a0878502a606040ab817d17463cac04a8eb904720804163820308663e5451c8fcd9f5a1dc27cace8114363eac7ca4fb38ade3eca7e5c28104013f264d78b8712f93f1e0ae80929d031a5434b86811d013ece3978c5f03620a3436f872508ca12ec129824f0d5e17842f285750ef61c9c37587891e5606940d6815302ba134403c809305260bcc10c82b704020e4c110823b1f3e3ebe50b8beb14413e7e7d78beb1f3e288a7d7c8cb132228444bb893d013e1a841a38d3d0f153e7e5f589ab143e3e6e70989789e57106465d8e8d9a0e005c74588391c260082740c6f1143d06c636d87211a9e119c2858e8d00ea1c8c0d88f9c98bf1cbc14686e108aa1abc38f8f6701e626a47af8e350d2d1cbe146824f0ade1cbc7cf8fc70c22317c31d86370c6a2f142f38faf17472e8c7cd4c5f88aa3e7c7e3856f0d5e3c2c7d981b108ce1b7c516807518be3ec430886471d023caa7e3c4550d5e142c7d9c6db1f653e7e2b784550d5e3d347cf872b1f67107c7a9cedf14561a4479d4ba3847e0cd419e836d1ea51cbe14686e50dc2093c7e38f0b1e9a184479286371f5e1cbc7d98e11019a0b340398ba300813f1e7a68fc58e563e7a7e1cedf17a13f064c88db9132d3efe6dc89c49f7b3dc43b24fbb9c0e25d27ccc1d911312dde1ce837e94db0f5c536428d8ade0a32148c2810dd90a361488b771f161b7403a80770a02142c2f38c5f00360a325bbcf990522093c7dc86d716ee1d147dd86110c763ef27ddc4ad097216443aa8fba96ef1c4c758871118ce3c2400b8ce5122220e419e8b7717dd3ef6079876f13693eee07989a3134e2b444da4fb98e1a1b8a7ccc70f052139663c68d5a979f2f3c72c42919f320a447dbcac314593ed649b85a312693ece125833c9f6314bc32c4faf9e5628b27d3c9a10b52269a795cfa71e553eb64d983d713350a467cc82910a161b7479287830c021d527d3c99507ae26b23aac4b9096a19d2148cfa70c0217842f2850b178a140428e84b90dba026c04e8c410cee05f41dd807902c6006c10d82910ea92b962d88ae49f5726a41e489be9f53057400a4fa78a161b747cc8f248a17353c233850b0bc13e964d983c913913e8e4d683c913853e8610789809f3f19343278f509f3b00540b14d21936628d44b2899b13920d3c1e28d209f37319c6f1833c9f33093c4078f978c9a193c38e8f509f2b26a44df8d1912ed3e4e1e289be849f15bc1274f91802e21227c7c991068e25da7c6c2830dd92e1650d8a33170a28e27c5c6dd08cd3e2630e8a069f0f1bb42718f858ee23b827c1c9ef1302266c5c189469e433b7c7904f818c9216427bfc1b31bc53d8e7b189f09efb2b444d14f7b93622e1c4bf4f79869e29b2302c60500f13dde5158f7592f62e1c4d64f738402025273ac7811ce93dc61ce839712d934864d9899b144634844b24f6f93522b2c4df4f5180323d1600b8f4499a728342cf89ee97a31d94515440797a21d9a1c3c7631455093e7b88e5b080e334c16985271ea2093c1e1838708c23dba1c3cd4f070d3dc63bc8cd3880e3d441278e3114e220e46698b051099334e1278f51080e29c47188095012e396c65d86af1c62025472d80970e3e244434084550e1e2e1401043878dda0e1c2f3441998920052203c2d31ea2396c669856d080e3dc42978014880f102c20385e109c60b3c7458de31dc20ce41b4841916853dc6308824f1ea2396c66983c31ee211843b9884c9ee3353c2f3816300e60a32669c2d3049e3d4472d83c314ba3a2c00c8015197639ec009839d0ef2334a79fca17146e28d479f8a209edf2af44264527802a149c6f64f659eca26ca20cc41b08313db658189ac9ed726c451b8b8912fd3da64d8897f06020df27b3c9b314723d965c489809ec7268c5c489708f8b1f1442b4d19860234627b0c0f313693d467a884d49ebf39544b54f5d8ee228b27adc99d068e260a7acc34713293d5e00c801510b13d562c985911bc6040c24480449ea703340844f518ef23d327a7c97b135a28ac4708e069e9b17847a5c52917893d2610d82b69e8f00540104a43948626641a089c6948728f45214f45802a21227a1c20304d93ce60658f389e8323843b24f3f9b7228ba680c9811a02272276ec9bf074e25da127c24f1cb63b7279ec2e3137d3cee3b289a9073a25da796c28504013c8e1ff8401002d3b7e4708a2a849f093c7918f2d097212b425a8f3b09c63b7c2f04f3b813602742058407003622140b18f3902fa3cf432386371e753cf600d85910cee3cee5168f3b04760da4622810906713cee5a189ac97471b6c5d14f3982fe058a79bc0f313653cd652089db13da16745054f2d8136093c00f801b08ce01d40b18884968b27c45128b4513bd2c0e1808b029e4b03cc4d64a5b897212b42c848c59426107c1c1c69512f6083c4af424f918a149c6688383049e3cb2462c383049e178427184d5960a28b2127c885013a007c35783fd14b6297426a84670dae1b7420f824f1189) (ReplayFast.packedGroup 6 0xd6c6c8503190ca19ba5b5c6af08aa2dac046502f8a3615f4222847aa05b1e0c589c1df162507860d2817d03c140ae2aa85b70ce940a617f875ea04f28ac20f86e3092e1abc48b8a13143a25ec4af8df90df60e0c0168920a04b180462049218ede1a7c3b889210876202c22e502387ce0e22810c5b30b2132665138a0719321cda80fc63b0bc9407607b8040a0371a1c34f44b18b3212c42c94c3d85ca1cf25cbc5a308e62e5c61e501992de0d1c4c450138f36208c8094d7982f235e20cbc1a1032d405e1ce830106f5376e3448ddaa02b0d6c1b2892c9a8708a46a14197832e048a809c4a5094e13cc2a25011935a0e744bd500f9d6a3b9a806ceb50bce1ba41c74fb3867a0cd41b58fb28a4f149c51b500b9d4a1792804c9dd08e627ba803c47f08a53e2e0b08f8b14e140160af800f8552003c1c544bd8cf612f433c4a5194a2025a645c0151915400e00b8019002a3b442d18844a0030cf444f46058c0618127ffc5b91e2d3ade3bb859895db00646f18aec840b0fa475b41f9840a0c0c11281f89ffb137c00c4a6b83be29aa7fdc2b107813fe600c815f0bd13fde37d87629feb3fbc5154ff3938e0e9c4bf4fef92f6205c4e14fb9808a01042cb421b9d6a0a0c604821b1f270bdc75a82b6811b15bc04645db8bb63e2e1548ea49eb3284c7a6c97b198e257a75bc2f10865093e48b8cf6811b0234227824f0bc137b617c8369085929ae75b8676900713f43b247319f2626a2127c08d089e34ac127864d00321cc4230872b0dbd1cc6046844f049e34ac326871d0031149e4cc83cf138d142e7ac897a8a03083c4b14385854a0e22127c611011a113c79782479a562cc4212801883631a8c3ac8e8e811b142c12381b1049e1cc4401808d08aa0e142808f0b0a4e23147f5408d848e200c12781b10a161cc47858455011a37b47f5408d849e06c40468730900729ac12781b10a16200c3984f0b99a2177c7f84803870a177c4014a6b8a1606c41278c090e62142c0d8824f0e1e18447a685011d55149e1c285df1fe218441c88283051201e40c58f0b14d6149a7a6cded1e150e162f383850dd929ae0da80ce918b193c0b08a6b0a4d1cc628582470362093c22a85e10bca3b0c28084e3050623147c583890506057c53882b10e62057c3938def8976322a462c50b03623b0c14185e502be17842718247049e11541c48a71056223146318016918b210c6f788388a173d347db8fb9048e1154357850b0dba23127e1c23b066a09a41004f4d9f723e5c7a64fb9848e1abc20f8f2188aa3c8213fca2d1fde1dc2021c04100860cfc1a3833b113d091e0d8824f048e1c843918fb904fe0a2c00b815f07213ee636b86d91f7109fe123871f036209fc36d8d4f0a1637b43088f0a84ff091c38f81b10e461154357827f0c223c2c0b08527036a15d40674f0b8ede213213fca711086008441988391fe62252123c1b104fe1b5c6a78d2b0db237b4424846700ee087c38b8246850b28a4509897b12be2654107809e84ff06c41278f0b02be0584424827f0db6142c515852f002e0a141c483931e8109fe78581590dca119403c827f07120e4c7e142479e5a091c00b4fa19f4225927f9c6f1198d3fc614583909fdf26541e789c29fdb265454989c29fd7215404a8097012612ea7f4cb690f653cb6796801696db18e45b64fb39f66042262bc09d18ad3f9e04a8097012622427f2cdb913513f8e12583349fc3252c53a8968971b2e344b54d019a0228627efc7671ee225ac40b899e88533dc4214896a9fbb101c5154fdb81f6378a7ecc6350bc13f5e59186a29f6b0cd4094833c9b133ed46c485a713993f560ba84169ba70d744a047c58f8a374a7e9c9af171225f27e8c0cd00813ece0da8fb29f9f0f3c4cf4f339e6628da7d9c1ad0bc53e7e7be89a699db18ec2f281a50e8a1d1c33d426b99da09ac2194b3189c62cc2536c307069e29b275cceb904012b16020804315893dce4d3861d13453cf64c1835713953a0615683be9ba7347467b4cf989c618dc2f0473198ce3dcc3984c5f86f61cbe0cd814c86e701541b9826c89731cf414e8736896b0dfc67c837c8857054c03c4429874e267a194cc8712150a3676b821284fb3cf44ad41b1865218040d8863b0a16179425c84b51ba506c6146872f0652317c357827d0c2206c422a8fb2884b0b3437641b18e5e0ca462f827d0c6e0a340d88723002a005c7458ee11712210a13ec28d0e5e0ca462f8601049e1154357850b0eaa17842f284b9096a1e1c27184dd0cee05f42148425085601e47088f9d066e09f415b872304063a02497c34706ba24ba740cb850ee23eb474089a914b2264262fc6010c72297428585e5097212d433b81a502fa3e52194c28d0e5e317c0d883291f3e184422a86af1f671dbc5c24d45843209b2448c01511212e1650d8d451709224665d8911002e22447704f2b84fa3cac04a4f9f86520a343978c5f03621154392864f0e4e12ec5e54f958e4e3e72795c23904011c264c8870912ed35be4cb897d0e130d1c18c44bb802a32ec4888017107212b601086f11d4d0ca6146872f18be06c436f84ad097612e412784550d5e11947d98f3f0ade15d42c885e10bca138c3848fcf00f238441948a9f11812c2e10c82008653093c5d18329136627bc506899b161628e254fc4d102760dbc0f2432982c6)) (q (ReplayFast.packedGroup 6 0x107c5b586dd0d5e171c3a286dd0d5e245c4698887143a275c4d6897b0ea61d3c17c89c3153a40323a9c6fd1aa51d3e357891711a6221c50e89d7135a25ec3db8b690e9e2e1c2f58301073a1edc44388d3122e1abc32e88a5201a33dc3a989c31a3a05bc19f835d06fa25041e18dfc8e8b18442e3891711a6221c50e89d70f6e2da43a28ea5201617840ac807909fe25ec6e0874f114b221c46989170c22197480689c30f0619d42d8875195b627a23a2c293122e234c4438a1d13ae25ec3db8b690e8a1d3e50386210c4637a23a2c97b110e234c48b82f500e60a4c30885c70cba18048068a7113860ed43c1837301be15dc2d88c2513d11ba67ec87770b2109ae04b84e884d309a43a286ef04d63cec50c426b8e8a214c38287510e9e1bbc134861104361abc752900b0bc238c40c0815302ae05f427186e90cf609ac5118895197629e411c8a6884d71abc3b28763114a381c7b88e7b04d522964d3896b0c42188c2fb8dc11d611d1613486110e8a3b544528ea52016178426e807902a6055c2078838914b1d14134861104361b74357883f9daa3a9480585e109ba138c03c815302ae103c41f8845012a1a045768adb11493e1e6e087a4881f1c442074ed5803e3b523a2c2690c221cd4149874510fe243c50c89a919da280c6b18977170e381c2fb8d368e8b0234134861104361b743578ced0e8a288c794868111423e1c44a8fcd0206166438884929f0f0a043b883c31f863eb2450c4e515d6114a3a2c61104d2086c7c982678bca22842f28e3105ea01cc0b18f87035e069410c82811cda1d141dd843504ce08027c9c61104d233b414986af0bd61d9c3b186fb1f2618843118eb1170e0e844bc88ef10be22ac7f44eb190ce3ac27c9c9a7170e25d2758c96b116623dc19389aa99db01cc3008aa719da3ac40b14f878126078a736c21905020ada450c15d1d6121e602584a886e70dbc0ef843684d31844134870520a909a6308821b18ae09a450c905512ee0dcc2f58a710bca178443c883890871374668437380ee0a0c40b8767137e0e4c7c98ba7043220e2134c61118ae086c36e86af04d241541418373144625e442185eb14e217942f0883f10f3057c271840e908701dc40b876713820e4c7c98ba7043220fa1b9c61120aa0a0c1b988b116150dce308905505ea0a0c1498c57108605847c58ba70bd20ed415884e305a63ac473683fb01b609441b9484390f2210c01a8807104a225431086230f6e0c9e61b8fe884d3184462b86dd0d5e171c32e8601154e33e45388ec302be0a4c207883f006a201c4218845104a2254134900d114109a63008cf9081e025417a8283011a0c9c3c183b51f2609a421783c31f0d40363408a5506ae205c37d8cf72066068c1e8869f15b6146c3194f0b87860e42736cf8b1cda005262bc4e50e221c4c7fc48b184423c52207c713002d0c9e2a990348437086c19386ef12c6285c5108b6f12fd0c9e10d8a290436258c50b86e312fe083c193840f116226c481380f29163103c371821b12c6285c4bf820f064e413a207c6e30436258c50b897f041e28d44e38ff3116240344d89057209a414c62b87110cb206dc0da8f0b081d414e82987110e264014645505387f60fe43888c8aa09b414c32586472099415e300904919f218ec826c71319150c9e1f08a35011a184482480f31e6626c4388905320ae3ad41938c092099415e4bf8ff32019414e2588f09820a3c22826d00710aa41060b08f8b15920e4432582890029409e3b9902700ae26c2813c55520823ad48268772a01b271c4788998969b01943d388231496150c5a6485b90ea1172193c3e907d6322a10dc6e3204e0f84193821b0dde1c144298a191d4a25dc52a8e07137e40344d4421b8ede0c9c813885b01e626a437183e10c22414c3b883c3043641567528ec2a0a70c9c4ad897706b6216c5018a191196243c43f89bf0ee2295440b83d10cc217dc715903ca00f1394803500d82b24032827c7730786413a193c3270edd41463d1896aa09f0f84810ceb51d5537a661b87b2924305e418f485b8dc62b0c82443278dc6409c19386112092216c07989aa90b7184438887130ee224441e18de887c31c0c26e855108ca181c28843278dc6184482486af124225944ac885b0c46188447588a716d2022c3da880510260c9c079894e864f1034340849706ee2fac3b8869f07c240bc193875e90b723ac453885b12a22a763db80ad16d240f2490c6810dc6184482484970d5e171c54e86a32072248420687711aa21a7c53a8469209622a43db904f121618748108902a09f146c0d1808b0f6a201440983e1205e411c3af8633061a2d72490c6af20721a043518a9d0dc618448248921139226f447d88a90f6e18843118a4b0f4e30dc4b64d91814a029c20a49218d5e3644490504d87863aaa490c6af20721a043518a9d0dc6184482484970d3e11a482588a90f6e248481e8cfd041e25d2825c61120423ca2824c6010e8a3102672c01519c9145e28b869ea08f358c6474c139d6a304a822c1c90b5a373c33884f31d4d410e3b882bd0582096a713ce270cf54106381808d206902b637e80aca07f150c338503d8c42188c52587a7207717e41d58766a07308a45f5503789fa1a4281ac70309ba180c2885033875633cc3b347b78df61edc75346a3807a00ec3514d9191de) (q (ReplayFast.packedGroup 6 0x91a426c0f900810aee5f582bb0e71210e4ba85ad125917764b5835d126109b615882ad04d90b864e0835712f1086e2ac84c281bf401c426816120822b241f583e91dc102c605886af0436286c5198a39144a1a0406f8a0f0dbe260c3788897124e125c5c28ad5042205fa0c2c28b165e08020bfc7650622212a06fc0b11436289451c821b14662b543578b850cba1bc444b89270b8e260c10887650ec60ebc27c8cf6816302c40c280df1e4e1dba06fc0b1030a280c06f821b0dbe1b844bb8a19142a232c487887f081a094c3578e2f186e1dbc57487710c22188c1e184bf188e26441b4817f05c2284a25fc08b18d61fcc61e43e197921dba193cf290edd061610d80b11e7e061436f42eb941a16b44a341858d5e0bac3b781851b722e7c234904a85d728244be8a1f14621abc3b788d71116246c31086230f6e370419340cb9b722822058c76f0196086c37086df01be286450a88cb121e21fc357861105d618042de85e51a4a15dc04686ef01610bae3b883c306de170c02881df027e04f4308860105d6037403c82f3085a179475a81ad1e7105fe46c808f1fcd032e10d80cb0ede288c50f86f11106233c48986af01631d8c3b2817b0e721cdc3b8829b0b1a13d405840cb8ede086c0658a3101be1b7c370861105d616f4300868116d62e7c629857708d20884553859102fe2de469282f306de077c028826d027a07f41588f1b20463842065c0df04361b7c37080cb0edd0bae2de860108ca153c2bb8677154e077c69240cb8c2216f43008db90d02289c5b58cf91c6215dc55385e102fe032c69284dd1fce0dbc0ef805100f204f410c81ad0bb90b8652d9006825f0a2c10040df84363cfc36f86af01be04bc50a89bf0ede280c50c88cb121e21fc170877107a2359481e412f8d5e04bc50f876f030b281451186f10ec6197c39b412f825e28c45cf846920961dba097c6af1b72246c44588d7138a282454e876e81bf086c3c38f3f0dbe1b8456185bd0c021abc3aa84bd07c219d42bb8531095e152425f8aa701a2061406580df0b2206945bc8163025e210c175887f121e28644df897713ca0d5c1d3876f063218c43b8875b06060c1434f83d116b90bae4488a3119760bac78a873704423b7c13682b1198122466dc89c512fa0d5c1d3831905fe38f44cb83c31745210e50f8a11144625e452b89c08f730d5c4964703926224cc56589468bbb38c4795889087c3180c2a7867484cf27ac6dc89ee8437099c308821b143628943408a3711c6225c49386af0b8e28e41f086dd13be210c50785a90e0617744da8bdb13060c046e0875f1ab61f1c3dc8aef13e22d145ef8d470ac206643c681f516ed2bbe4c185c70c8e192c77082b915de0cfc7ad835d07de328c4a44aef86020e7453e83190412337c05d84b50e5e405a2eeca37143628943408a3913be283c2d4861111c6225c49389830bba27c45a28e8f17be351c2b0822101c237046ad878d045e26741b483e7067529ae3af8319114302ec06c47038d5e086c50d82670c220f8436e89df108628dc50785a91472289434089cb11c6225c49389831e7a0e9c6e085dd13e22d147478d4704aa158472c45dd945a191c32587131dc10f8610d826707c226d42ee80f287c31b8c24b821b12ce28e41338611143628943408a37112e249c35787031086260c516820f06b637e41f086ef0df61bf475a808d0d2a228453589f119ea21d461f8c1694d7191c3258ba69087086c2ee82668e071b8c24b821b12ce28e41338611143628943408a37112e249c39a86af13960d845b588a90bba283c38189490b82260c1d3820f063e034441fce19102d1c0e2d68b55039217dc2fc866f0f4e208428b85428bbb18dc31d8ee10e2628b2133c21b14361abc51c85dd136a1c0c36e89831c0e2e1c3778a2d0bd6099c41f470384361c0c2ee8f608e07086c2ee89b514722bbc50d8a370f06180481289df13061c0c53589488e070c041ce8601144a1a044718897124e1abc1ae875f16d62d047548d3d166629f418c87a5041203443c685770abe16c44f845dd84362bbc2ee8a2d14e23be47188eb5109a1c0c42145dd84362bbc7528a2d076a1c141418c570bba0e3a5a9c7a50f4e2f1c41081c1207d2bbe10d8aef07760e4c5168c5716a6387451c45dd8bba0584148884c96a729c44268b53081d2bbe10d8a391396286c51b8897124e2bbc79d89b5072e38e43778a2d0df61bf42f2814119da283c6b187a50f521e9c3dc87c10fde260c79e8cc906020c6477b8cf1096933b6357904919da20fa79dc21b15de28b477cca711c6221341458c09071e06bc2074aef9472272c2f58a2d159626d462b8ef9081e2e9c42684e315dd3be60af900b05060e3a5d3c40f1dc221341448ba685970b2c1c54a6b8b7e29aa6e2c0191b893b561b4808f11b22b12758c69509f61c026f4c17500d135b637e8693053e1d926a9cd6d12d51ba630086350b621ba23a7c0a90146240c23984a68e8b022c0ba8ef884d31d4c823421b8ede09a45148269146a184410d87450e9e3a948058e310bc2137403c815302ae103c42a474f8c220a4c6768a0b1362247c46d888f1ef617dc3a747458c22415438282f520a6315c3a283b50a4f149c3b84a698bee3fda452c2c10ee11d3e31090470ee11d161418ba71cda2152134c269142609a451582690436) (ReplayFast.packedGroup 6 0xbbe1778f43847e09d2165c2cb071d3cc60828de29e4716442c98f2309063cc2282c4c9098e14142ac4f3b865a306c7e74f31820e395e2f48e570bc936ce1fc8db29e4716442c98451020e17a261dc5910eee17825a2c727002e3c8c5a246bb8d7630ea5e0c8611bc62f045f74f2b85520a3a78fc47720353c4e07780ae9e23193c200877a99971bdc6654ef9838a19aa77bc40116890ffe1ff8b450e4e1d525a2c15f1fe23b321ffc3ff1e46100400c8b449d9b02643278c3d09ca3fe275bca1d0e4e2442133c26713c93a8e7e0899a9d3f3efc4df48f1935a1c9c7454845802a006400b884486830d04478831904121e5274ac5090ab1146628c873a9d1f1bd41088a7882ff00a40bf4b978d7e2e5a54fc051153d39666f18e589c8b02947224e8d8b5e3b325c0c6d517013a2632e8b429a23321c6884b4d990e2d3272ec3551ded0836446820c9b0302a46c044bb803212ea54fc5c1153d2fb64468bec843700fc10d4e5990c23c7a02bc76d00ad0aee35882ba9c8b00947224e3d84563a526f2c6b316d108b6344822c820300640804d838d6e40e26adc6c51e25351e3638e5c9a530ff474f41438c8a050a462c8c514e107e634481f896ef0c045bb4c1d8b623072587c3691e2116762ce8ea289c316ec587444f813a138212ec44f04b9019e15a8066994f0dbc6534d01814a029c20b422d845a1a82678c3d10ee9336605b84b4967f14942644a7b89262a6a36fc561167d140e4cd89651f4229ea1a5c3c5060e0d2c53741e3802a006472986df00ea140c0f140cb941a280c50280cb141d33064648fc8992b272466c8980869326bc1a48a1e990b25dc4a58be712d9315e3f782e4968b005441c4b2f9a0226ca58fc3431169296e7e98a328437011404b821a90ab005c7a3484b8e0e26d23aac015165d1c1e7f289ae8307164c2c8877703051bae1a1897e830717840c185e8811b023451487070162023439287271916285c1c186e1145e28d437886eb1c6217942f0815d02a61374373885500f20bcc5fd8e6c8dd7023450b83830dd51c1e04689c7142e0e0c4d88a2f121a28d2375ca2f146a1bc412c46df8a5213a21a4c9c5132e0d244b044bf93d229bc4a044bd9a0e24145968e8a896713e481b43d592ee1a044bc43b9920a0f145f742658136099217dc781162d050e3c08c1881ab181417d85e0811b0e0c36f808d01aa18045538755097a069466040d5828626cc1c18a31011a1b8412986df016234a425f899b144628643408a0d1246237c44984970d5e33345f5869f08d212cc4f7847908ee0ee4539823101aa0f545d5898081ab286449188df01aa2f1c37a880908ba3a9a25fc77b05a62d12259c5b31f01050e0588383011a1dec16984b308360fdc0d785e50bd6050a259c7250a523b7c12c85e087730c1c744438790fe243c50a89a9137e2a544c8426d835206cc09e41439ede1d8c3b38e350de20e5c4e24101802a005c6f28838811b0e1c1c186df02021c1c04681431982099604c872c8287040451583830f12040476f841f070e1b7c24b86e10d5e360c39682d1163e2f3c7a9884b12f504061c186df0dc202c408087810c0217847188aa70dce1bac0468cc105f6057404983bb043208041328e6c82030e1c1c186df092e1b8412980b10d5e1e24206810104da28c45118a1913660ee40a185e50bc213743938beb197608840c88153163e01e44cd829301a9050e1dc8a2314321abc08089b31462103424b82531d4a0a4c3938beb197608840c880d5163e266a06ac9ef141a2864340869f08ee11e46668beb1246237c4498307181e08c45398a4f097e2f1c2b081430fae2024063845d01aa084c79843b987ea0fdc65d426d81620e0c37083870f121abc13683b90963287c5088f9b13551076179842c87731abc393841b083a38c42f28c9502ba054c26e86e70dd6024c03c81eb04320bcc15b83930842023c5858221179e2fac350887f121e232c50a89a9140626444bb8f8f0e121a1c6b383b9015d1076393841b0bd62dfc2f5876707263a9417986af011a39b420e86eb056e080c7e48ad5119226a220ec5e902ba024c7e48453119211a44d48c850d3d106e00c80151d1909b63c483f507ee107420d8019002a24444308017107200fc01086811e863c4a080c5b30962296c7c0900709661c9c6f18101035a3ee42f285e920160a0410c85eb0dce0bcc15b8393084209b4110876714463c5450c43878706315c76f8529070e1782425c02b0eca381c1d688f71096269a676cedf070f17ac1c34cc18c022a9c2de8f390aed315e39280b0987b10047c58092984b179433d81a502fa3e725e4c5030bd12e9e00b8eec95df341c1ce8e8a91d3158430f8a4e87070e0c058880f8e1e28a21c1caef1456284c20f86af101e1b8c24b8a1d12be22a4443891712f60e0c1ad820f1bf230fc37d88e8901f02c45778a130d5e203c4f48a1d0dba30944eb474f92261d3c47f4b2f802e006441c480f8c92203c597428592f6270c1d38284901f12c438d880f0e3a3dfa5c2c71d1222005c00a80191da22114612883896933e7400c8b48965f192438d880f0e3a2cbc5764b6b9c06164a5a2c40519752cbe32481b3035e2cbc2f44197832e01241734b2f89623ada577c70f01612b2e0ee867a95930dbc21a4a9d9f7a25ac52a899e91230e74664424789ca)))) (q (q (ReplayFast.packedGroup 6 0x5fa26cc52508a2395a135c5df1e9d058e1b78c4c80eb294403a807904d6054c00c407580ea136404981628dd3006410d410d819a16cc2e0801b0219177e67685df0bc21794538815f1dbe14a4374872d15ce0e4c5e846e98e562e9a2efca290c9e19347a287790bbe176c7a745df859a1de42ef8afd1e9d177e3958a3b083e3c847a7872b1476177a324c09f1329177e166877907120e4c1c881590bbe1cac20f8edf0c9e1934633864912f63adc34f846908a6025463182031ff6027c3498fb3132113ce27c84f30cd112c62588a228b43120422944bf93221cc45c143e592fa1b144bb41838dc2014c262412981b617042bb40cd819a1c3c0948a2f030626c450b8a351c2625fa0c1c129019a1c9c3928ef7191504a6066870f0252060c066860114ba178426e8557154e12fc0d286770b363bb43748a3b0e9e16fc718815d012607ac77b8099184a1e0406a82930322050432e876d0b8e1684258883507ca393c7de43e59ee20c045c38e0716ee2c0c25a84fd057e1f943e28801147a0d5c1f24835972a26822d0d037144512fe0c18601019a297425f87270837106c65d44bf9dda060c37480cd0c02297439383ff12223f0c422418383061c3c066435181d20d446c68bc708bf11e42d04183897e04a40668eed14f6117c0c1872515da15a471885e5092606b454d445f94f63bb479a8b85206e117c4ec896f1342381c37889d288bf2db43a78b951932117c4f58e5f1429117e6b1853f106a232439b85f70de2117a64cc9e31cbe280a22fc9e512ee11cc78f845e972b268c72f89a8970b3bb44ea8a05143e288c367853f1e021cda55dc6df0ebd29ee09480cd20aa01dc53d83ed076a3aaa53dc0cd097e3bb45c28b6d0e4a2d1477b8ecd1bc600645e08015120a004c01a8a7b108a371479a874f1da22aec6b58f1f172e186c5ca4b85819a3bb43928ef712211cbe5e38d6688bf12846ac8e070f521bc4406845e897f1c9c06641e18e5e0dfa094c0cd02521c9c5e541298c9218e479a8eed019a193c32686490c221c9c81140cd970a3bb406686010bc21ddc60e8a29019a04a45c286010bc22a9c0f0871d097e2e8e38d81e307ee3bf23ddc5bf0f7512fe38e816102be3ff47c841e1819a2e1409482fb0cba171c0f084bf0b3616fc51589ad132a245c513897b068e0e7404f8e0705421bdc3e28f7496db1ae435f89d883c31e047b7412994522e1406686010bc22a9c094877d03c2154c2a684e90e3a3ff40d7877a82530334094865d0b8e12fc2cd85bf135a28ac48b8a2712f6270c7608d571c0e3f7437b87c4897f2e1430085e1154e3bb45d182651e7107863be8aa70c022db433d85bf03c104a65c280cd0c022a9c2f0815f025228fc5158eed132a28744f489d712f6270c1d382ff063203445d185bf172e12fa5d1c6011a9e15da094c3fd0a523d2c633833517460cf41ba81290b8b16fc2bb40cd819a28a2194c3fd0651033606685c50bd63dda2e2cb85019a1714676886d87da3bf22e2c0cd0bd63fd2194c32105521c7438d815f178103365c28eed0bc217943bb85c50652166406681ad10d90ca62e28c99204e0ca45c285e51dfa06bc38d81e286532e142f08d4f204e2e142f2814106520f0c68c43299dda1714813841f19322e142f2871b03c628740d690351c16287481a841f179e1d7c81b83290d3e15f44f4503793de277472f8a18a06b1acc35f89d29f231c6c7c8502799322e14424c5e10bca29c40af8ffd109214a400b4c998e3a17167768a3b19310ca620f8f35179e28fc54e875f1fbe2a8419484fd0ec2409c0688179017615dc2e2811101b21f0c3cc86fd1425409e51f831912f52e165c28a28a04724447688845201b11cc35f8d68970b19248068eed0c9a193c38e8b8520371d543598910878b26b44ca8a2b12f6270c1e28b029d0310c47408434a01b3bb451d863919313d167fc8f44a00f3ad41c54c95941a32544d94fe7943226046fc89649ddb1c7c7764fc58d9e274a363c6c7142d3eee51886c514313db6179842d04c60ada5a7ca3112ca2d3c4e4434b93de27241a5899a9a3339ec7b68d1899333b7c64c4eed8e2a3bb2597c407165d2c7e50b8a3512c626c44cc8b1f12fd3bb67768f4e9e233eec4d34d19936634644e44eed8e3e1c547e28eed0e56180455385e114e2057c7fe85291fce2122776cfc51e220fb47e2872903d21cac8028eec974b07545d24f118e5207a439587891e223bb67f38eec8e13286476e8708987b1b2c36689528ad73ad41c4410d803a058461e810d14e215ac067410b8802057c085444d889a14127fcc64d0c9e0062766cecd0e4e1c946834ff7802a006401f4ecd81363b321dcc3b91d153fa66568be89fcf1cac00b4fe58a0e15627ecc0991e553f4e38c80169f9f27241e7899a9e573cac1c84b8393ca26445c1893c9793083c4a94b8b82be395a0f4c16103d229c2245c48b08a507a65e48b8a8217042c0f481b89f9b006400b8f469f9325dc17f89909f87397c7684fc182be06cc0074ec39d8640827dfc52509813b0e03b86031d853ee67cd89469f3b26a44d589b5135e36e44d9426784ce279a7cdc93f128636e449e4e9f9d3e27027c9c86508253e2e4ce8f819d46264a7b7c3ed0ef539a64bc8983130239a44bb4f61910e234c48b87b29ea721fc465890f0f653d1e02280410b31) (ReplayFast.packedGroup 6 0x155436b84c894e316dc56f4a5d94e61a9207cc60b1819010607e80f91fa601022c7c58f036a3baa528c591149b14bc77581b50b2928fe57c80fd1db123b603a88c993f6231638789f890db241c03a892690ab1874309899d00ea2632307c0730c1d20064e48801133521264f189ef0bde2782400ca391e522a4a3bcc63f0ce91d2e1548dad07151d263798b7c8e8311b42388a4c8e1317c477c4703887611ea374ccb306720cdc320863d059d1b9e0da86548d8f09d413982f3043919ce028836f0c360be47868ca710c2075433982b3054e0ac47b685c104d919ce02882f906de3c34653823d0439196644a8839004223345bd41fb86de01440fd82748cab195403a86588c9f076c62240b180ea02c2326c2ed1e8518e624285230991186e12082ed04e9177e16882508adf099c4f845038aca1d7a26cc35d060a23b2262c523097f14bc33e44bb8b2603f41c144b7930a381c4b444b18aba2cda256c01910a9109e0a684b488330ff43bd44079b022eea1ffc2d315c10f160ea8ac887330be465343879556343a1c1c0151f990dc60a681ef06fd0d2e71b877a869308ac12f41fb994e07ec128432993160d1c4b842b5932e0d1c4be402f8f521e943c9802f01de3632142c23117d500be5e3878d01de00ba140c263145e0d2c50a426396ca366c4b141e983c628bc50a86cb13b1078e0f186c713b5078e3628fc4834b1acc5094183940a1ae4504415d8c3e379a0abc7d9042504ce38f8f50821b10bc21a8eb5056a061c1df40cda06a2754046c6cb142101d6066808d00ea18e43be902480eb023438780748217167c33740f18246239a03ac15700ea3d2c2b785e081ab0144268407582ae023409980d5174603c403a8ea50526181c30485eb01aa04cc0ab808d0e6a033424b810b0e2a1c6c5a4810d0b662efa086c8c11452043438184071126248c46f8a0d143226cc4f789811392288c5aa835d078e411430d8b3316a5043638184071929042e0ab818281e303342e080750c0e18242f580d50266055c04681a50e362cbc5a4826b00a2132c3a4877b1c0606a42b984d080eb035404683bb0266055c06681a50bc217940858d250aee16cc480810d0e36078c0ae81af0ef60cf419b87410e960dd411d826301e201d2086c1570bca03540a083c4821717042bb834901ba3ce470881af0b261dec3a487151ca103560ab808d10da04cc0ab80cd011a069406a82850c123a941948281021a1c6c0858ba6821b0234066810d03d10a160998157109103560ab80cd011a06942e081e901aa057c20085e90ef613643a484c083d307a40b083490bd103560ab808d019a069409985c107063a9419486090b8207945d3854b0996014406a8d3506e20344087813881ab28a406a82850a0626021c1c5e10bca29c40af8ffd0692005c27480451fee154446a43498a963efa0c1c183050303342d98f2283071c0c203818284d717041cc421b80a209c20d2c6d70705055e7cb808c82671c74046410186da014417740d59f921c22046c26b020218e43008aa714ba02340ab88c502ba3e52046c26b020218e455380cd0c02297471887270b7a023422a81331dee03540498e5b034a06b4140871f0cee19e45588a3b07fe14c425b87810aea134410d8375066e0d24690421b9616088411d84b117d61062099c0170e3e3faa046c26b020218e455380cd0c02297471887270b7a15dc0688d2504363bdc0eb8143035e06b433b871f156214c451d808d092a131c0288133066e348458f83498692308c1c3421b9a0e378c6458cbb002e3964009803f008a1c7c2638ddd0dc22c544824101820209ac10d84bb0ade1c9c52e8fa90bc90d2e3668960856f1bc44be421b819a0404232846108aa09ac1a585df14761c942b7856d0aea1c9c2f085e51bde064477b80930836396c0d281ad011a0ffc140877b0b261b9c3c4844d056e014c58582210476086a15bc13917a6058c19f8421084e0adc10184b108562e3453e83d51fc110ae50c8cfd12c90ffe5178a17146a1bc41ff441b8856402a20cc4bf12ed0d2e066810108c21154135871f0696106a1ffca2f142e2ee4510434b8c9e19343938b4507fe2f2c48884ad1975060e1a589b28253286457a8a22820309ac25d81010e3e181c06687790ad215cc094801d098a02343928559002a13047318494825304042b4826b09761c7c30387790252023406681830ab2130423485eb083113163928ef70029106651d84b10d3e1a0450a89a9119228621a8c9ef128e26044cd835d0ce5060e04d84e31ca504a613580cd0e4a2d1477b86e8820312ec2f2826b0e4e04040ae84188203033425d85e5025234942bb85b304d61c9c2f08dc709ba38c452e81010e3e023451d8495098a060c01f80170322054c03c821905020804110823b1f5e086e5e784b10d4a2fac01e8a19142a21fc4878a03135224f44c889e506a2359a080c4bb0bca09ac3938e3114ba057c5a28101191504a606685e50bc2371c13584dd1c6229742e081290aee086c06e8b451c221c7c2c9808d092a130220dc72708351f165218a3f12fd106e327864d083512ee25d864f0c9a106c3bcc72704d51cc64978e771259177e38f826a8977193c326826b0e4e2d145e58ff9002a04066e28021104a1c7c1358b451d9a09ac3938cbb1222033424b83ff020212ec3408ad51b82)) (q (ReplayFast.packedGroup 6 0x2ace1b48af093b30fe472346c985c61b2412d440993b227744e98db913a90e3e1e18be8835f0e3c1c481af08112aae7f28d1e8ca7194c009472f8c461cba54fc7b70eca1d9c6f286fd1d752a6e145838e95231e0c5654a818d0e32c201ac3f707ea00d2152c219054a2c2a53dc48114e7118426049119286169c4f54909891a24162c8863d11a316542c78590919b36244f689450b4a276a44fc52f1dd5025e04b89f4912b223443f48618e421c8c009484587d6004a420c62713dd20e651b89ed191a27f204bc6c513f5025636c82f904dd024e0498097012a004a0a9c1530bcd20ce52a8982905b3ad41f584329053077c2e18162904b1c6438b8012900f25a44a5822b17a91e2e03a89e08eab1dbc51b4659956a306a2d5c5c300a22a6a25ec209000e004418b8177188512c64e580751375079e39480128357014465980ff16be06ac0f343cb807200ec05788ae82630dbc56640218b3e19aa00cc7250025005e2028013802a3b840098832802b005c00c80151bc621842588f510ede18440988017002a00643b8890500421dbc30883c3173a20a4810807720a900860108ce50032005c00a882d0ee2015c683404586360c5c0bb82a31c41004e00c8017002a378c4308045113e2a440098f84870701248094045806a24140098b091dc100d600a8019002e22541e5803505fe341a01acc8b0042339436080131dc20f2c11585ab069e0e0c00c8017002a209440380350ebe3de470d86890d0e0f7425e87b5008a1e4a2d5c76f0a361a92022ced1004233946458019002a005c115834f065e01146f180e3155512f670d8ddb19c21ed21e6c75b060a2c8c35043cb8032005400b889f0706322c0108ce500263b8441288071bc62184683835b079a1d6c1e5882d15de3a2402b8ebd160632845c38e07063205ac70b43cd98fe20b41e5c3e706790ee63ac8b6087071d64645802119ca1b040098ee10032005c00a8825100e0e0c7688ce10ac2157c1dc86310afa3f5a1dcc0130ede3b821cbc5bd1ba90e0e0098ee1002e006400a8ac31e8d004e6f18019002e005403a8909002615747688ab111a21962009c019002e005441c86810ebe004c683413384560d3c36086a10eb60cbc195819f0d0e1a946a88b9701d203bc5ae878d1b16350a010c755026616ac7708075121200844828c8b0032005c00a8cbb1a0e2094403803506ae004c0a78817074e295481985f3062e22243d4833b841231843af4133991632ec2d58ee102663b4403a8021120a005c00c8015008a378c5588b111b8a23341c188410c222d52099ccbb0b563b8403a89090aba0f0c010890504a6322c00c8017002a00d46f18861079620b41dc83971c720cec683833f06da12f4009884105421d7c69e81330f1624421e5c021120a16ac7708bc107960f347a88021120a322c2d58ee117820d3401f80751212005c00c8015104a00d438f89110c4a2f1c42248598bae13c43b14845802a005c00c8021120a16ac77080751212341c4128807102e004c1d38a550bea17cc18b82a10f4916ae01089050032005c00a8de310c212c6258877089a315743138c51171e160a256c02109590a961528270895b12b44828019002e00546f1886115261dcc548889e89630f0c1e7900080430084770876f00423b842688dc5095b184430e813187063b42010cc8b004229ec2568715203500864198131004221146f1886115662fbc03a890909a237146458017003200540228a811bc617040b14131804221146f1886115662fbc03a890909a237141298c8b007e006400b8015104a201c01a84b11082341c00983470b560344098831b0632216414f8ed11e0e3824312847701de29cc3c586a08b5700842d5884489632fbc03a89091b8a322c00b8019002a01146f184b095032104258c4b115023b422d5cde309a2076c54f402180ea24242688dc5002e006400a80451bc616747688aab00ea24242688dc50b3a3b4400c8017002a0e0c30888d1004216ac466889491a31c3c7a844d191a23b442d888d109a23b4254dc5550dba1322468c8d11dc204cc48888d11dc2006400b80151a0e004c03a89090aba1d7c340883894f7322c00b8019002a011443086af0d721ab44884a5d8c4a1ae42ae847314ba2e4a468cf510032005c00a876f0ee2184431383c310522b145f78a591d8620b2419c1331221134600b8f56807f005c00a80190b3621646458833002e005400c859b007e378c768900311a2169c4208d0714f62b240ef8ce5027a13441b580d117de0bfc18d820f0ea929ee48280170032005453d80211072295c65d4833906624141ab8d069067166c00b8019002a01146f18a9b10661654564c59b0032005c00a803f1bc63b4446885a7162a210254dc33f0b36005c00c8015008a00fc6f18365108204f42ca81df11a129ee645859b002e006400a80451bc62a6c2ca8a7a95372a6c645859b0032005c00a8ac910b22342564c59b002e006400a8045007e2b2456f885920052b7e2aa84c29593166c00b8019002a2b2442085a710b23b42564c91108aa006400b80151a0e2b2480186dd10722edc6724ac9802e006400a80451bc62c4254dcc8b002e006400a80451bc62a6c42290030b5e2aae58888409537322c2cd801700320054022803f1bc613242aa8a8111a129ee00b8019002a011401f900311a2) (q (ReplayFast.packedGroup 6 0x26d447b88b3109637944d68acd0ede1dc434f81910a362a2a374c36b0dd123c647889af09c226ac47689b5158616dc2c98105159a26b2478cac9133d23b62d988f10c7e16442c98e030efa26bc4d9878111da267a478c5b31a8201d44d289a7136617bc4d48b7b0ece26bc214877f006a2f3447844e189c232842438a4d14a532862d984e0990726c41a3896a89c3320c27089a3179626d45ec89b3094626d471a876502f626c44d78c4713521b1443388f7116625ac6e0873709ea2a8c3d94c99935225ac6e089b1135e1b144a78f5f1c1e3262606c72b181913864c289b312d626a4650899f17961382650c9b3135225ac24b89b118f2253c7af86cd1c1e37044d6870d193326a443388f71c6a128c3b28bed02f6357a64ac6110cf9322e0cf877298f3090c53383691959318e3698bba989b07747084c43930a1ba410f469d8eb61a741974c2583be0dac21a4c0d8e52050c7454bf587e60da42174bef8b6219e25e8ce1f0ec91cee39c873b0d9e15025e5c70d13592f06360825312d623dc45989a91ebe1a046c18b6f0d2a2f1c27d882b10ce23dc45989b3074e205c54f831f02f217ea3a2c745176d2b860ba8ae0976f1edc6f287b2974f1bd41d182111b9629825a4c3d10ee12b264d988ed92d6295c4d4466b843e261438e86450ef6101438d8e8a89c3295c4d744a39c6a1d8a122cc01135d087e4d889b3134e261427085eb0bde17dc2fc89a500ea26d43358245043e3df2122c0751591087e10f82450e4626b2122c2450c8e192c74542458bc2179412285291d150916082859917c212347e3421f91ee219c4d4896b00ea269c6e087a70fde26d445989ab1bca23b42f0821f048a3a2c0c88ae91495091627189ac843f26a44b589a71b82027404c8245066a0cf410f825306d239744cf421f8bca384403980751e4a087c7188eb902050916122823f094523b603a8ac3136919ae4c289a7136613842f789a500ea26d44988bc10edd13864d4896b1366269c4c2886711ee22cc4768931169226d4270881716f6267c4d78ba713563b944a786cd0ece0eb41d78e0f0f4e1f445db866b1783184430e8cb513452ede43281ca974f205c3db8c371b8237944318ba38c46219433544e1934e167c4d18b7108d213845e98fde89c33e9c4d3859f1346335c4d589a909c200fc5ea8767044210a41698efa969326a44b5881716f6267c4d78bd306d60fcc767833491db26cc4d38763135a38d44768c0b0e1e26d2476c9b3134e25ac2d6876313521bc447b8dc10df6219c61b87a71c6a26b445988ed136a32445a48a4b1bca1c344d54b498c4638920d5c36d0b7606aa5a2cb4916892e5e322877a972b336c3498691041211622abc19d03463da228fc5570a3e2fd25c7ca0d0a7e28c252ec5a314b9037e03a80de971b1d6c6ed45178d02145a580c5a916012e1e0ad8fd88d631ac474742858d620a120b2c0751a5105560da8fc081270554049415b82b6024a081c1030125036e06d809282c3058404940b38166024a00ec01d02c9006e00d81648213006c084410f8036043a5c2c965170227721afca3112ca27241af89dc97071e043938642949301445244b7d94022b444f04187830e05f454d4b6d9f9e28e25b2c01f09292d4e0a88ff096931c9c2028018968b1dec3938644967f1dbc3108d930e5d236646c808f01252cde2c985990b6e124a597c1df0b8619da58fc17302f60082374c0ff0dd122064408a1e962f353c5e2851d00a22cfa248c4910d8d21564c7885513152c4607d8abe961729544e144018802004a542ce9f139119fe7dc8948897f1c943938012886f08f454243b7836a3b12067c0cf01250b261fb843282b323dc459808a826b077c3c1843681ef1c743214043826a252c021895701ee253c4ac8cfb12c903de09a895918e231cc1f3833f12960d744958ca312aa167c02189571d8e03847044043826a252c1ae892b18e631c419f807501e6253c1f380f7026a01d46388c73129603cc4a783e705920edc25f8ee702b219fc021895e8cff214c4af44bf876e04d403a8c7118e6252c079894f07ce0cfc1ae892b19463ad425f84dd12bd12fe03a85e11a563ec21dbc60718e631c409a807501e6253c1f3902112bd010e604824700850b2609a8959067e31c4639894b06ba24ac164807512ce12fc6518ad112a90b264a584bf194625644ab89550c26167c4a584bf0592259207bc0f7066d0b262f7866b0ece2e1c0dd8393070a253a09ac94b18e60cfc638835d026a1e0c3c089671712253c25f892b03be0e141da83b717a63b1c19a80f7059205944af860519f2319c19a42c9872207fc164824d1db63caa1c2c42d070a0b0e1618334826b24ac0ef894b026a12fc21a8431055a0b0c19a84bf87e60f9c4b38b89129d04d649581df05e204d42df8e9105ee10d41f880130a9a12fa09ac1df05e219fc00983f101f610c421a82ad1616170c472813503163b1c1df4b0b83be2264741467f83be15342df867e85e30bc47874643962e050c3214145828a0df2321c64300252bf64b88c790c3a01d44c146458c86191257cc52f0ca91916322801295df14ac0da801295db090c36c8fe895cf0db47784491803e1242570c7ed00d12b363888acb8e26004a0d4c1a9034e0cf228bc6b10a2e1cda22cc78f08b21e9a564c3c30ee226d2562cc0b1419) (ReplayFast.packedGroup 6 0x35c3b381751639161e37d8a128a4b14ac29285e0892318f43208012872f2384412839713d204142c38a070c8216644708715145a20941cb89e9020a12422c3c8e10e2a28b4412839713d2041460589f9155a12463558ac8872f238438a8a2d0af220941cb849715a21dc45ce876f140e0f0c4fc86110c0a26b42c38fa30db2090c573836900aa12422c3c95f00ae25ea1cbc9d70b0e238438a8a2d124227a41cb894115a2281c47086d70aaa170c53d439791c2120436b8715145a24844f488f10222014c5688397140d161e47089d70b0e20944bd8aed11e2172c4af8a13116a26b2576c8e10dae2d2c1fd8b8695d71c54516458793ae161c47087150d5628b4564cb050679161e49089e911c22b24234848509022bb44a08a2901c2169c2c3855d13f2162403a8611145a2bac7c44aed81f63f4c80e4aeb91c215542ae89f90b7a180433b81a71fa63f445534ac9924223c44708a8701f6014c38a89e911c21b5c1cb87b114592a1e41288e0924323845448105104923c64788ef313d123c64708715145a20940c88aed06d2270c514897b06da25042d3881709fa1dc43b783c307a218bc560874501c22cea302c15f055218142f248ed93f2302c2d88a06811b40d404648678c96191c009473398961cca41ac2f71d2102461b68090891f16542c880fd113d0106246848f00811ec67c4876e8e8b284c37e8f608e0f19ac50946e98b862262335c6fd122e2edc50e46438c6239322e5c95f12f60d6c51441ad87de0fc4009401d803a06b400d401d9fa206b400e45358f022c9228dc5b1091e1642164c1d90591138638e8644843f39043b741cf9bca1d120acc6db0161031e43281ce817305644d9896b017226ac063821f109626b42708167075e214c3b385eb0bea26941238b310926307441a44ed84121a52270c9a9017226ac34089b11366087c4da815913421b2c4b588b311ee219c6e08a97176e212c37089ac89470d1c17f8e1a843f031c05c89ab135225ac4d9821f130a19ac4d78a5715aa267c3218f5e843f01d44d280c7135202e44d58681136205644d086cb12d60bfc3af855d134616c431f8aeb0b21031e4d480b913561a044d8815913421b2c4b589b310ce23dc45989a7043e0d1c17f8b411d5230dc3d280c7136a01d44d28c01135a1c3c4d740c79bca386c27040b9817226cc5e584a2817326c44d4896b1366219c47b88b3018e269403a89b51b8202e432e8c370bee087c3d2834705fe386c3d844e195d22f1a05cc9b3135225ac4d680b914ae1c344d740b98bd6031c4d289a7136626a44d8896b02b2268436588f710ce26b467c8dc1133e138405c851b130a2f3c29a820309da33dc1d78c2889db26c42f58cf9133e138405c89a902b2268436584ed09fa13d42e58e8b1a5618ec20d84e50bca3f1c11e8fca8b971c6439b89ae8a6b027c0bd876119ee13e434b451b8a36299a05cc9b3135225ac6e089b102b22684365886711ee253c7af80b91c1e1e941d789208a370fbc1f88e8a89c325ac4d8833f06b617741a3894f130a2fa45e983ef1d15031e4d6870d018d02e62f589b102b226844d486cb12d626cc43388b3129e3d7c71984e10ec20c7c18b80b91c5113864d88867116637e4663875b1be2115418d84d901a2171449840c7936617bc4d385f50be617ac4d88159134226a4365896b10ce23dc45989af1c6a13844a7851b1c5e295c3b2820906260c4418a87a90f4a267c630875f1be230344da8535130a3ba453380e107861dcc2e580c68a6b25ac4d489b3136205644d086cb10ce23dc4598e1b0e6e14d4725451b936625ac4d489b102b2268436589af1c6a13844a7886711ee22cc71986970d2638bc52b84550eb61a143d4899f0f26303426c89b512620dbc2df857701a20c6c1a389851886299c4d183c31bed13864d8886711ee22cc1ad820f1bf21d6c3428683198e38bc18d84550f5203443c9857709b216fc4984159892e056427089ab0db61b5c64c89b289c325ac0ac84e1129e1b744d789a90d3202c44d2851b136a23b44d189b30aba2a1a28dc1590dba1c1c4d944e182b21a6405889a513620d6c2708321043e197428d866b136a36bc3748bc100db18b403646e9933e26cc4d8815906b6146c4d482531ebe1a6405889a509c20c8410f866b136a36bc43388f7116622a44d685bd173a268c3748931025a2edc370c1911599146e0ac82530d321b82270c9b1130a08ac78a89a882b325ac4d984e1135626c44d4851b11e21974564884b0e6a26d44d1886711ee22cc6708de5179a267c214835700de1d9c54f81590f362f043f988310f6e17ec6e08de8979b23c42de84e113562b244258555136a1e0c4d68acd0ede076464a4ac99352146c4d18075134a157447884e113561a044b59029136619ac4d78a879c6a294a321c78100d6190a529c6810ebe2b54526c3110ec919ae3be866a91e3146c4d184e11356087c19088f1136a01d44d2855d13521a045e7875e8a3713844d588ed136a146c478c9a91362269c10f886711ee22cc4d987b71bca30cc5748a4b11e21e9c61b896a91e326cc6e0896a8a3713844d588ed136a16dc28d8321190623c45f186110b2603845e78f3a8263077c3c1813091e326cc27089ab11da16dc42587830aaa26b456681d9150d146e4d984e1135626c44c289a90d661a04478840d11da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13520f6c087034a3abc0cb89d711c219245038555038a270c219841f07561d9c2f585f50b7a27e43b7869f0c2211a42f08f4b098106960f681a48c9307144e18b490b0e2ba45c8903b0e89069621981a504a625ec0e289c3010e107c219821f0d462d242c388e10e6a0e9c40b8d010ee20f4c3a28bc700be2b822e5d01d02750ffe23f8a7287bf18f469a42278c822efa0cbc227145a07144e1819707bb0f4c3b84197886607144e18a29044e28b45a48497010e023420f8a970d46172c2bc85870e8a01641d587670bea17e44fc8a070c6618d42d88fed19660f7c0cb8940844f125c0438a29011a10cc20f875111c2089c503877d092e021c514808d038a270c219841f0b0e0f741b18e9907fe1c6c1e1801320661a7c3508191080a11c43a2823113290f761138a070c7e23843be894107ba16e45b5422780ea27e40e282268c0b0f4c7c945cb892e021c514808d0866107c3a841cf956218fc3be81c39c0616420cbca290b5e07144e18761092e021c0468d01083e10cc351888711c21cd454b8a130ee61bf41e98197039e070c0bc8b1a87bf28a40f6c1c513860d5c4bd41978866125c0438a29011a107c0e289c306c62a5c35185af110e161c4708735122e284c3d38bb71bca1fbc1e981bd0ee6065c20a41c5945207b430881c5010e107c21983df206a275c56d869f13d211a41eec9410b6a16420f6c3dd08660f7c81a89d7010e107c54b843307be40d40f68a0713ae16a45ed8a2d1426021c20f86a3110e19ac0e2894108660f7c0f68a0713ae1dcc61983c3033e26545ef836b194627a20e2c3dd145a1dbc21983df206a07b450389d70b52284c1ee8a2d1bca172c48b8087083e1a8c20688870c4619ac2fc81c51ac61d9c33881770d461a7c3b8849d15c62a2a2e5c433010e107c54b43df886606941ef450381b604ea205c47f08c209aa080c5bb00a204045b181d51966148400943df8866021c20f86a3142607b450383dd145a10cc5748497110e161c47087350dfa245c20583df10ca2edc2fc81730ecd102e0f68a0707ba28b4574840b13d2021c44385ad128225ec61b866b186230cc4d687a313290f7e6f28ae907be188c5db8bc70bf2207c81f43df97b60f7a205c3dd145a07b43d843df9afa19ba0a5c6130bde052a1eec8e107ba1c6c470877f086600d43bd43dd8c2207b4503807513f217bc4708087083e221c2c3871d06f227a40a5c7670546052a1bcc6510ca5052e2cf855d0b0a2c7c0108d170ebe174c0c980bf0f4a0de40a541ed91c207b42708fb703db23843c18433010e107c0f6871d07ba275c81a83df0e36004c0ec82c907261d9c56d85eb17de27a21efc43307ba40d4205894113ae23840f6878305aa0be44af85cb0092097c11580f713290f760f688e10f0615541ee82f707bd0f7638e87830e36004c0ec8e270591093e3c182f907b907b64708783081a10cc043841f0dde28b4127895f1d5e1a8c10f81ed13ae155430282f70eae02c43b787710d4229d44fc85030452135402c85f51ac22a2a302c8e1049e07b44eb878307bd140e0d1877089ab021c20f84330d46221c38343df9d2231020f6c0871d5e172c20f8a2d0866087c351895f0816250432e840d110e161c24b80490dc60f7c16a892504be07b411582290ede1dc456d869f03461d1402c87410c662a2c186850287bf102c4a085af010e107c5168433043e23843c185870dde1ccc15c876f0ee2068c3a2860512f5093e26a824e87bb1554739424f849e076447082f9145a102c3c18433010e107c44383dd0aaa15344eb8055002625ec04686a3043e245c50983df07260ebc217866b06d2128c4ca43df810e107c5168433043e1a8c44388e10c9202c44fc8a9f07be1aa2324c2f905a209c413a820306d219221efca2d0866221c54f83df07b626544d683691b6511262fa8c348867021c50e43dd91c20be45168783010e161c377875701621dbc4fc862b173a18b43b889e911da19d42f58767072610bc1b4899512f60f741d78744849f238417c878309aa10cc21a8393067e0da44bd8995049e387433d424f87260bfc516865d110e161c47085531d6a26b41eb8ebd0ece027c18c82a102f2093a205c8e10f06077c2058b13065a1eec17b85eb08921c645ad83728e33021c47086ef0dc61d9c399839305a610ca224c8e10f06102c3dd85bf1e2e15342f5832d05ee1c740098b5b0591102e47084e11f6d0cb674887ba860f15743af427f8e36004a043c0871451089e4e181f58bde205c4bd4087872e021c470871504fd021e0438a0711c21c545168a87072e26540c885870ede1dc431083dd0e8a30dc4bd408791c21c545168a87010e0e5c4ca81d911c21e0c3778a590ede26b430881450cf6051e41a8756828b07643c1874d0aa620b2043c8e1104a051c3088397132a051403a8a2d010e1dc41eb90051359051e0a280751e5d05164708aeb0ede1c640a28013032227e44708397132a161c38a8a2d0c56311c3a28c2d12f5051638b88e0810f238404383eb1049021e1e188e10db2257c2e58719072e26544d68307010e2b741138f5d14261bf41e1858700ea0fdc4fc80130a263d841d08144810f284c37e8887135a0f0c4ca85870322102c03a89f9028e021c183837d07022b741968761074207d407581a10baa174c2248d048e331c644704605875e) (ReplayFast.packedGroup 6 0x1fac15f85cd0fba1bc4180875f03e62b6450d4745873a0cec3b38e0709fa38bc0858d770e8a00a43bc825306b603cc68e865d19ed1de66bb87451c0e1bc41ce87671c5e1de40b78b77057e07bc72187e88ef300a470386f1073a1d9c27e8e2f02160c043cc87ad0e9a1f343ee87eb0ebe085415f80c503de317a3a2c39d0ece381c27e8e2f02160c045e1831d06ba009c0bc86c78f321eb43e187eb098113561ce87670bea381c27e810b06021dec43443c799be405a19dc3010e8a1de4415885b09aa2a341ce87671a3a042c70384fd14fa0a84032883d0f52197467b83c711ae271419d86fe878f0e743bc882b0ece216c26a8d1d02160c045468e0709fa29f415087ad0fd60f1c15fc39d06020df45bb82bf19bd0f1e3bc882b1c0e1d1442d84d514fa0a841ce87671a3a0c0454684fd02161e643e187ad0fd60c64260865d19ee1f742e6875f03e61b1c1ce87791056216c26a8e0714fa0a843b38d1d06022a3427e810b0f321f0c3d687eb063213043ee81f30da21bc43d387df0d0e26fc54a82e3192e105c1e3811b19391356703835709aa2712434c74d0ebd216e3bc8e07145e1bc450b48338e4e216a415c745105620cc42dc7250286004a419c39d0ef23d02415c39d0ef21c9c7a0418d831a148c33d481f8e1e270a086c42f1e3204323d8c68113c91dee2e68c6103de2dda3a2c075073a1d9c46e80750e8a1de6703870f03490cee1ce830106ae2cb4444833a8e8b0e7470386f10e891dae6e086f914291d361508ed703e51c1e383875e8e8b282454c89fa8957337c042814c883708540f986f111ae2aec4f5410b8216247a0f5c7e90969042e05380a5073a042c47d8357082d042e02e805900fa01fc02d807b1ea60c0470386f112360e743b385eb032e1bbc44888eb03d6242c2f7890710da2b3448580a501520e7469584dd0836240c30e810a883702641bb88670836179403981411c222f9429288f283d717ac44d807f00fa01ec02e884f00b2016c1bb865d049e23fc3a286cb124e2b3438681d912521a043af874d120e17ec123863b095620ac55389031f8e07ac36f474d95b617344818be50b62089c479474582862b3238cc35b068e0d7447588f311ce0be41f98c2483e71a340f946c786b20e7469e88b51666232c675466780ea230a220c43f0881198e27d84f90ed1187e3008075005d10de1b68900830b340c4b340b18db202c20aec6db04863b8a06fc39b096900be5198a1b14721bc451b86c5005e1c644ef402f892e28cc3a68a1b14721bc451b86c5141e249c44b898302ba00bc67a86c710d2259a017ca3914661bc44c1815d092e28dc3628927112e06141078967145a037c01789f082bb0ebc2fc876a805f225c49386c50de2125c0c282111c0e26d45f98a01005e1a440ae876b062a0c4c666820304a6125c493889711c61ea439b87a1101a013c22e88750c22187c331905518d6049417982bb12921d14653415d8bee1ea439b880d0cbe216a017c20904221bc470389b5124e225c47187590eb61a043418b7b0eca28942fb8313004626740ae802e830b1a4c34b87630eca1a0c2fc85f7075a305a06fca3914661bc44c18e07136a2fcc5008a370d8a1b1c0c28949186e28b4333869714f21154512843701bd199e1298a391306125c493889706ba370437886c516f61d942fb83150f521cdc3d086671c59061651c8a330de2260c70389b517e628040c28a368d8f28e437889831c0e26d45f98a01146e16b44a4818580a20dbc299899d1eb61de407080af044228b40c28a250e422ed436d858e830b28dc362869915aa1a040588203030a1b1a3bcc6f11306125c4938a89144a2b54358868102fe2ee23a8cd2b0caa17823a6ca1b146628e44e586f110651d1636d8a2482a706340c5815309ca033a399cfe31fb60cda376c60102be407a294c17302ee0492273c01f09cd0ac6158818b00f114961b4891d066e219c0d685250b31139e376852909cd0fe61c483fb07f2004a38cca33166a283a383c55d13d106f61e981bd15f51b4e36982df0df22d1a255c6350b62180433b87070c6a2a9c30085b1183a2b9461d81071c2212ac06e85768e0f18d455386010b62089c2c88c3b1e721b8e25585768cd7027411c8f2c8ca70eb46aa8dca8ca32dc465a852b035a328a324c5bf058627aa314c6db16410b0e07f8227196a247431e8012855b0fcc1b581df184a10c415682c28b0f184c30e84b089ab1bc44df44c181b2001c66c443388e616945ee440188e626da169c645038907d62fa87a883db0b4c7bf41cf87ea0fdc13f41c588021dea0d2ca29032f07d40438a2d11c2065c2cd85ad0b4e281c0e789e8832f07d40d28087145a01d44fc819713ae10cc2c388e103da281c2aa877d0b7a07142f586750ef219144f482b90c4a039c3a241c5838a3fba073c55d0c52039c2c241f5832e275c4a085c1038a270c0438a2d032e275c47081f5140e15543be897b102e17ac270867483eb07144e18087145a01d40fa89f883db021c516807513f217bc0e289c316aa18640438a2d00ea27e42f781a5038a270c0cb88870b0e238439a836303922d5430a874500fa19c47158d7c834b021c516807513f207146f089c2810f07144e18433010e107c0d286af0162087c4fc806d1bc213520d2c1c5138610cc043841f034a3abc0f6821f07ba)) (q (ReplayFast.packedGroup 6 0xcec15f8003146628dc1ce83010ece358c0b78d1d141e0df41ae8f3d1eb60f0c14b894880070474041839d00061d9c6398b4303d61d1208ec083073a000c3b38e07022e0c041bb8253023a05bc68e837d16ee0cfc1ae8a4306ae0f0c0f78933116e328c4dc81411f5504760018e07073a1d9c27e8117054200a408583010f321d343e6875f010a0f6c1e488b703ea00140038370810b0e743b38117202e2c0c0f780848107000c703839d0ece13f408b82a100520afc0858301138e0f2480b8b0303de05bc3d6883b01061d7c042c5cd0009020e1508c74802b18043dd4003857e000c00a81170052042c1ce8e070ece0a8427e8083010a405c0f78d391c0e0e743b384fd022e0a84014810b0f52236c180874d09aa00143af4085822e00a4703839d0ece13f4150810b002a000c04187990fee1f0c088840d06020f5c02b874d06ce29aa041c2bf145e0e74180837702ce17e40b78d1d14160df419f878303be0f0c7404003802a103408b839d0602381c3b38083000617e40b78d1d03d60df45bb833f00860f0c0f782f9063a04744638ca313c6050450140039c0e0e743b384fd022e0a84014810b06021e643d687cd0fd6091c5a182530e9a1d7c00181f5000a001c0f7837b06fe0f6c0a64005822e381c150839d0ece13f408580290f5a1fac3cc87cd060212d4062814d010a066c1e340038006020400288c71532109a123c1eb07b1020e00a82bf11ae2b640fa8083057e282446b83770676296c703839d0ece13f408b82a10052042c1808cf702f205bc6b78b770c9207bc50a8141854200a434684b50ebe1fac2b0855f0f2d020e15f8ad911ae07d44fd83770676296c703839d0ece13f42f5811705420054088802902160c0461b87990f521eb43d287c30fb61fac50a8209083613046b780ff0a49005615f839d002a28bc46b894315b207d40a04015873a00540418b4304a6091c14a8a99118e07d214ac39d127205061ae8d3d0281091e00a8e070b8e020c5a18253073a1d9c27e8117054200a40858301048e24bc18c8d1d0f321eb43a687c30fd61d7c26080bb0281091e00a8e070dde0e743b385eb034a091c0418b430162171c17c84fd022e0a84014820302160c041b4826f047602cc0a088a3127624f461b82090d1a1ea43c9875f0abe24dc08185248283381c1ce876709fa045c1508029057e042c180835d185e1e643d68cf71a6e1f343f58209096a30c40a64083802a381c1ce876709fa17ac08b82a10dde00a4101810b060231b450585c70a0230dc3d687eb0d46258c3a682f90ebe020c4cc836904de08ec50b8a290412091c25a80b30959020e08b80291c0e0e743b384fd0542042c3cc87cd06ee2f94062814d0aae316a00ac1170d8e1a8c363894501060bbc1bb8963002a26641a28140802b1e0c1b4801482831b1c4a2839d060234f461788db01060bbc32e81170052042c4cc8be507ae405c0f782950ed61da40a087a919ee1f6c3c985cd042a1a0c3af4141873a0c04085811705de020c3638945185e34f44cc8be507ae405c0f782950ed61da40a085f313fa1e543e587e909551e5646d80290fb61e4c10a86830ebe2a9c2af863513d91dae4b182f911b6080c377824f00aa09c463381910ed61bec50b476b80521e643d4874d0f9a1e4c3af856302991b1e04182ef073a0ddc3b381eb0d8e1d1668e83d88d8f1e0c19f892f002a010a1ecc3010216045c014839d0ece381c27e874d0ebe0a843d687eb0cba33dc0fa85cd000a12d20f5c1171c0e0a841ce876709fa00a415f810b07b1020e32e811700520afc085839d03d6381c3b384fd0542020c1ecc89106b6347469b40838106228c49581f5016224e20fac1171c0e0a841ce876709fa00a408584d503e9020e08b8e0705420e743b384fd0052042c180835d185e0f6467b87a9010613520f5c6af022e00a4085839d0602236c28089fd0d8e258c36e86d9142e276c510821104122a04340875f168231840a481ea8d8f045c351c20f142d14060588501142d0f6608b8e0705420e743b384fd0d5e00a4085830106ba30bc67b8d0907b6015c64783d90e9a1a8c45386d912510bbe7038711034904360ef86c70269005617c81ad086a04340ec824f002a015417746c7989614bc0338a62863b0d6c0218347131e261c098892e852f0be408ec7831849045e180839d063a1d9c0bc8e0709fa1bbc3a2802717860cec08581a50d8e02ec14b80d906ba0d1408e8355022e0d6446d8a37142e26644e389631b8212b41be8c8f0ed6171c63688390ef716c43bcc22715991dae5748cf6895b1e643e685eb0282173467b814d13fa19740c882470bca22142078655095a040c48e4297873a1d9c70384fd0676042c18087bd0f861f1c3cc8dc1052e345450d837f07b617340a646c786020e7418e876702f2381c27e80271786042c3af86c706ba034c46d8a171be23e1a363c3010ebe381c0d2839d063a1d9c0bc84fd0e8a009c15f810b0d8e232c69b82970e1a0dfc50880b70d121a1c3ca46c7873a1d9c0bc8e0709fa009c08583011b821b1a3a2c301073a0c740138bc3057e042c5178e070ece0d7427e81790ed61b1a15fc10b073a0c0470387671c5e13f437887450bea0afc5e1831d004e1e643d687c30fd613041ae8a16857f1d141ce833b0e6a38bc3b38e0709fa042c2fa80290f5a) (q (ReplayFast.packedGroup 6 0xf457988ca8147279449e8b391321021e57e897480ff0a2c141815b02a2136c03c407d8132026c1fc81ae80f7075407a816280bb108c13a8277047a3a8202dcdff0ec5013e37889f4804b00540128d4d009d016600a8025006e1eca00ac91f00b6017403d807d00fe01647a980150d8a246c3598102802b016c02e807b00fa01fc02c8f6100b6017403d807d00fe01647a980150442078478a8928807f1d945948770802b243c07488ff0d96005403f807d00f6017402c805b03c23d8200ac087048e03a447f80a30b5e239c2cd807b00fa016c03f805900ba24a4086890b002a23ac1b781df02de246c17c8135014a3ad401f8922814b182c6d2408781d223fc05185af11ce01ec03e805b00fe016402e89290d7e0434485808711e6029c0548185078600544758131029a23ea051c07b00fa016c03f805900ba24a40fa891b01d223fc35f80a9014602c4253846903de240c086890b010e23cc00a88eb014a3d4c07886110c7e16c4493859501c22a4c3b9812311f60f0c09888e683eb03a447f86bf1b2907be07488ff0b4615e400a88eb014601fc03e807b00ba0164054805b1ea61b2c3a784a708d21ab436c81ef1235043608680e911fe16a46438611121e03c648180e911fe02c405180a501521b2c25384690b2216d40788598821b167c0fa40e981d204320f7c6c51b2903a602d807f00ba01f402c807b01d2040e489870d1ec1019e2aa871d0c8a093c17c871b0026076416480670cf503a607488fb010e23cc0818927079e0802081c10300fe01f403d805d00b2016c10b41a78efa1c7438d82d2829b0f0c1e789270efa1c745cb410382de246a074c0a7015203a40a6891a81d3248c00a88eb03d6239c08188f70d3202c405180a501d20384091859b03de242c3c1824f0aaa069c37789271b521d8a074c01511d607ac47380a50152097448581ef0cde03a43088d2312050976473801511d61b743c18555050e166c2d381a71206249c1ff8b0d04b90a1e47380e9120616dc5868a77124e0ffc12ec76f0c222cda0f5c2f903d5040e0818922848f080447d422580a20dbc0ef8829019206d40d9832d05e60f1210bc70f1ec108060588d9083df005447582f90b5216b447f88e703d70dbc63d416f814e02a40a6c6b90e79024e049807881d3021c47980b101460294074410b86de3682080c335086e0cf2043c08711f623bc05881eb124503c607080f0810f016c02e807b00fa01fc02c8f530216249c080890b160a016c02e807b00fa01fc02c8f53002a23ac1b4892302de021c3c1891a810f016c02e807b00fa01fc02c8f53002a23ac0b7891b05f210bc21a839303b21d94566808682170404485801511d623bc3c0806b0c8a3dbc47b800312450406491801511d60da447780b1014602940b7891b0202239c2d6810b11ee111c0914101814a02a4080814d124e07bc33741f5990e184c30e886c816302c447d835711dd02c6058810c82df1b140b740b1924623bc1a388f306ba239c058890b029a249c0f780b1121623bc1ae88e7068e23cc6438101802a23ac2d481010dba23fa080c01511d6167c2d48903020223fa0f7c6110c3a34ea0a6c01511d60be43b6877f17ea21b41c98a98816302c4479834711dd02c6058814d11cd02c6058810d92363654362890e81630cfc477835711f60054475807f00fa01ec02e805900b60be43c18131026a1c641e183e7035a0e4c49388f7021a0c0436c80b11ea624a4483868118fe0df42e78772829b0d74477412585e608ec6a24015923e00541ad88ee8207000c477403f91de000c47b401583de07d4491876f0c2200fc56886271216241c08188e7024a23ec3c18014824b07ac477410380f601f402d807f00b201740a68929123e1b040f781f5124600fc78f876f014e028c12f822519aa1cd444d80a5109e169c0928123016a16043c6869f0fae20dc34086ff042e0c543b2403f80f601f402d807f00b201740a68929014e028c48f86c103de097c11588f312061dbc3088771078608840528cb511ce00fc6f98122807f01ec03e805b00fe016402e814d1252029c051891f0d8207bc12f822b11e61dbc308822119aa080c2cd85af0b22164c47f847f09060414081803f122e0a1c10041f580f601f402d807f00b201740a68929123e1b046ca891a83df07bc49141a7923e16bc2d388ff12061554558863f1a6a29fc38e81a7007d07be47781f51236249c03d807d00b601fc02c805d029a24a448f86c1014e028c1ad800303de097c47b88f304420ff419e81eb11f61dfc1db8f6e83eb01ec03e805b00fe016402e814d1252247c3608d9483df01ec03e805b00fe016402e814d1252029c0518343069107ae1d38d00829b01fc03e807b00ba016402d814d1ec1049605180a506ca04920f0c0a701521c340c2c73d123505be05380a919b903a60748122829b248c053807f00fa01ec02e80590152016c386891b1ae63d4a08bc1051db502be76d8338810b1634172408383b22b32003c47301d20d140578bd708d610cc22f88e8800b147412e40038676000c51b8005073a0c040c28319022e259c661889100520afc0858e071af21d9a002c25301060f6404182530676000c08b802902160e741808a0f1532381c3b382a109fa1e643a687cd0ebe0214002800703de07820a0c4550aed04762de88988107) (ReplayFast.packedGroup 6 0x2f4c56642c5874e0c7c6e580d10d2a115441f40a7917227ac05389b913ca295c4f740a791722794460836b13c627ac0f280a712aa0d6c162866513d627bc42488b50de201d44d187650e7e1e141f38c04858b2dec4f741e594820b1436e81e513ca278c4f589e1180227ba092c36d027637ac092901c858b0b144608a410b360cd413a42c583ca2304520859b01ba196c0ed88b9137227bc424881684eb01441b68503002608fc13a82ed058a3ed46f5433591822904028836d0b3609b407d8ac115ce04ec4f382210476279406d84611c0a131a0f2c8c1148201441b6859b0c12056419a850303ca004c326c0fb1491140e028836d0c9a01e448a8461055608ec80e8502855709cc15582748c9b11942a384ca866b08fc13a82c50669079652081590b362304304805106da1954009864d03c91956460807513e2003c0ea89a3173226e2304c60901ba196c0be81d10bca221432a46498c3a21cc1ab86210c460e9c5de83d10c920a1a32dc36d188919261ab88170bee17e43308e4903c1139e03b82f70506139c7a4463d982a10da319c25f0fc208ca2c7cbb515121b5c38b858e8927026c04c8493003e09421afc35f128d183e03288108bb706dc73045d380ee183a201c70f1455005e20180168b9b354c4c145958382109a076c25d01da0a522c4c9ef0b6228322b4c96f1c0e2682285c93d0b4e27920aac17b0675054e2858a28801f01f400f815f013205540a983eb001e1624795415382aa01f400f815f02a606dc2f28aa90bd628ac1e0c1a50ec5054e0af809905520e2c7958153078101f6376815f00ea16542e685e5201617ac154828303660fec1f5807d072615a42c987671001173e51b8a1b1e2a28922e6c595036e06d42c4c5db0b1234aa2cac09b171601d47db458982be0e2c15484dd1fe2054c03c4587941627b4799861300ea27f22c0c5d90baa0df42f881ee8aaf31c44b186eb133114964b8855d12e514763d889e6802b09740cc4007802a001a28dc0150e99140600a8c7c89ab00546db4037806e005459f44d1802a00dc5ca44c1806e005454544bd802a00dc5db44b5802a1d2222cc015006e1162256c015097912ae01b80150e5d129601b80150e8111ae00a8a5c879b00541e6445f802a00dc2684045802a01121c1c037002a0e0a146c0150519111e01b86de868300dc1a04437802a1e42219c0151979109e01b801510f909a600a803704d1108e00a8dde82ff00540bf441b806e2d321ffc015006e18ca1edc015006e40f21ecc015006e404a0a4c037002a05221e5c0371be10f1e01b801519890ede00a8037193d0e5e00a8eac86ff00dc00a8c5086fb00dc6304071806e01c21bdc03717190dc600a8b5c86cf00dc66d4349806e00546894343802a00dc647433b802a33da192c037002a218a177c03715ad0b4e01b8d10859300dc00a8cfe801b00dc0064299806e1e3a14bc0370f250a5601b878c850f00dc00a8a4a84bf00dc00a87b484bb005401b8bc6848f00dc00a879a842f00dc00a87aa811700dc00a808a840300543cc41f5802a1eb2032c01500c907be00a87a883c300543d34199802a1e920cbc0151645057600a8a4e829b26f42c389b882731b0c56d41338a5e196a090cc3d1972256a081c015006e04ca074c1d501fa04e2058c71b032d029e4aa86d113d5020613c803d86f60e040b68198807732341928df68073077c374403780720cfc01b80e9116e236c05388cf11560d6c1a388a702ba22ba01cc0390242229a01cc03b115500de455803d006e235c07488b70072229c05388cf11b60d1c77288ae807b00e401d88a68073236c1ad88bb0daa365a01bc8bb115600f44538039006e228a01ec8db11be03a445b80a7119e00ec1a388af00460afc459403b91be03a445b80a703c2233a01bc8db11be02c446380e9116e077c367803b006e0d6c00188b304be0f2c16a836b1d8e14d408188e28073005446d86cf016203a401d8037010200e4423803d0b5e0d947468b8104be129c09182990a7605c40a641e1800622cc01183ca835f18f428d41978e3a004a0c2c19717e505be3678b3481d3236c07488af069a0f2c45540e981d2238c05388cf0e3e234a074c0e902de229a090c12111b505be46d83610243232c3668d97115503a646d88cb02de22ec36580a7119e03a4451836d02062afa074c8ab11b6232c0b788bb0d960d5c3b6840d014e233c01b8039007a03a42d788c7094a129c090812308aa14c406881bb030a22fc2c48c270c22230c300867b11be1e1c52a870d072d06162d8857719de237a081c8db006e00e401e80ff117e168c25284a70206162461384550a62231c30888c30b7e1804093c677024e15da0b7c0a7119e090c36d816f030a12140d781e111460db4656873283c322fc46d8039007a04441b180e90b4e24044638589184e184455388c2835f05bc45f80a7119e236c01b8039007a2b0455f83c3067e0db445180e90b4e37dc46388c30b7a18042c481210246184406881bb0dc619da0c2c0a7119e1b6c522416f814e3bcc467415197a620920a6c7991af502c646d86cf0161043636d84870b76123a081c039007a1624704861d0cce238a078c36b07e6328a074c037007216b465b40b1892e16a464440a791b6029c35988ca815300542f78bf30ece17442e982a309e205b469b40a78076)))) (q (q (ReplayFast.packedGroup 6 0x17bc5ba42b78be62162159c4570d210abe5ed86690ec61d9c16984f7072d0a9e2088195082d0a461d58fd4829f073420b40b5869a0bfc18c814f1756313c0f780b51a5d09fe1a683cf117a2a4a096ca2104a63abc148827f0e6a284451184fd06a6083c2f58883074e1bf418b8dcb063e1d7418183050d2a03440bc845508b207bc2bb87c1052e166c06c84570876275409685b3140a279c62788ad0b060b5c164429194220a4410783531b9637e45104291874e288a13fca11143e295c511427780ca20c42ff426b8e4e0de2010c6130041087617f8d8c8437022c3f942198aaa16f438e86450cfa076413f412d8b7a2844107849706ba220c6e08e0f058a04b426c8a1d03c201940cc89c107961f7c3f788110d2a1174005844105fe264c6cf8b83208628920f2c2f906e5076e0368daf04b9075e71983cc83a30a2478541c583ae03ec09e4187830e26fa0c7c71d0e360de40e241898e521cac1c38012830f2fcc3b38817056e3b720bec70d145505660ad838a825f08ec097414188ba1a5209dc54100ca208a09bc1b7059d043e0c0801c81db0fdc1e240db9d4e0aec279845d01da202206ac48917e101f606d884d0275007e06e801e801f2ed4243864b113d0016007859f1406003c2cf807d141200141298f031172166c10780d519a61bc45bd8dc30d2e17ac068814081ab003c2cf807d1412001412988b9041e3c0c3ad86930de2334a053c75b06060c1434a800d10b901f600288b9001e167c2cd8a411182280c10786cd0e6a0d6c43d8111092e334c1628dc11c1e30fc0fa81e10fe61e7c6c34005801e167c503800519a5007e1b7864e800b0014007859f0b3629044ac80a71182014445c807d0aee037403c80d5003e281436d84cb0a1213fc668812a803f280c028801f0a8e14b446a401f8d32007c028849504d6235436e8dc71d2a282466886f11e2103562bb80dd00f2280c10e80db09b6114c2d0846908fa28143a886b313e6157406a822115e503560688a03140a035402882730dba049450440d5867e0dbc1b689bd151e263a03ec005001e167c2cd8a4112b2029c45c88c108ca118403c80dd00fa0354028810f02b204da087c10f02b3061c095c003134d043e32d8c451e36043c1b7818f03662d4c1dd40d581ba059c501805110f6044410e80b301aa2184502868102b2263c17f817d1fa204ac622818f06de0e4c4de875f0abe0d02095c05103b604ac4de827314ae1b74504417d826e05f4067415986da407419c407d91820014520846500f20374230800f0b3e166c4ac8a0300a222e403e80d510c2177c1b685ca81ab03740e880f501a901f6110859f047a08ec502898f0d660bfc1a3832f0af62bca002c00f0b3e2564503800f0b3e01f44f9855d19a6290450188b9000a1b7436d8a09140a04963788a52800b01f403b88c1148201442cd81251d0a09ac00284c8824b003c2cf807d13e6157403b859b1482280c4608051117204942308d310b421c145028f8d0d0231fc05c41258b3629044608051001e167c0ac818901b604920c4c07300ee08641488853055e34c4282844d0d5609c2092c59b14822304007859f014e056403e807300a204942bb81890e3e31dc67a4189931e2304028859b089a0bd4389870f03f606244de4159813621843888725019501f603b80a711822904028859b02b2079403e8521189101f62cd8a411182029c03b815903ca01d467a8cd31172003c2cf875109ca086c06582f50e0a09dc06d82191cda103c653807d077509de17a815900e60144092898f0e2607ec58489bc8437218403e8003017107960f2875109d22f14228826a83cb014448a8521162e17820c4ccf518de2a4a053c8b9001e167c46080a706de26f42f5881719a5029e2f588c114820144007859f0b36029c0c4807919a6119428384cb0dba280c5bd8a08831307942cd8a411182029c1798189043609dc0ac85d284ef0144555809d0a0607ea10dc2f300ee014436d861b194e34c410c846100f618e4009418983ca230452080510b361b740c483350ce50626007859f1482230436e8a0300a2062415982a70406166c50286810d66174c603805104d6245424a8a65140d07962cd8a411182029c02885731bd5062636e82f504ed029e06e81891889003e4608a410b36029c45c89ef13160bfc1a3800f12aa27940f2839901a2086c1a589e8873327944f3822b1e290d2e38689ea854b07d43f9421b8d9a1bc466384551c322dea007c9e313160bfc1a389e500a2003c4f7821b01a203741a586db04d6132c240853101b608f415280790aa227ac3628c22869727bc6ee89b90636080c15f86dd07310afe4f789e513d615bc600878a843727bc4f189e50aee086c15f89eb04ce300430f89e0857f27944f7821b13ce1acc36e8bb104d5086e2bb805113c61b6c26589150a0e156433989b90e2a27c4324876e801f278c4f284550aea086c4f589e913de0afc3788c0113462ee44f089e7001e218210dc45513ca12144f3851d0d663a9c34a8203131627944f389ef034a22c44f786dd00a20d1c0f5821b13720b541d38b09082e10444f881bb07860d2c06a85210dcd121636e805113c6262c19a867313721c544f789f1079e19243b94335890a152c26441e596b22552053c8c10b36079445c80a712aa0d6c4f289ef0d9a083c4f482c51372) (ReplayFast.packedGroup 6 0x1dc514807507fa006c166801d021e21440398edf030a0db40d382650e5a042429781650f1210620d3c85106da3bbc5fd88fc830b0dd40c280fb1d9101de03a8009089a191417d40738036069c166871b002603ec08288c10995006e00d871500360ff419e824b17c23cac12180751dbe0a040ff84190d561ca4009815b00e61e045a78f4107263724147807709d6114c22a8f4d1db901ce76f807500e600220ffc01b07fa0cf41258edf00ea00243228073940e2fcc515401b87fa0cf41108075001201cc0ff823b003501ce16683fd067a08841268ab300e628ac7a08ff31dba3c5450e42cd813202741fe80751d2e0b3417a4185883e257c5098df912f50076795801d069901ce55981a707fa0cf41218075001201cc0d2844080e728642558a228037006c13281a71452107c75786a114460614502401d9e560a3c039801c899727a4070807500123824503401b8712006c1c844ab9c2a28d2242ca3513de0014794858289071884255447d80ea002222cc1c70b2911462c085ed0ba9113e29785230ced061e6008186821f07fc0878c10889b2fcc503444197e632ba1ffc70d03490f1e1ab8e008697083c6fc8dc3062e05dc25a401983c237ea004c019137625cc4ff8817003226ec4ff89f5069600244f988770bee1dc405683d107b61dba0f3c371060a079a1e2c4fb08650eee1e488bd197d0ed636882608733120c009434b869625ca006c00d0f5d0e1e279845c869727fc50089f9003226ec4fa8a570e1e27ea03fc305052d00664fc801913ee1c7c1a5807e86f3083c821434b93fe00244f98d65003227dc004837918de27cc500862313fe25cc4fe8e2f15d230dc00189a510ee07841438c47131a008c3d1895712720d2c4fa43798ede28021a7c72105cb06b4533417f8d421a94343847a803300644ff404f89720b9200cc973078a002400c89fd12e627cc43b804f02fe280461b8ae913ea29a46e084bd03c2188c619886510421dcc4c683c3033e0d3c337854317be27843d18939024612740248bd5175a255a1a7c00913e627f42d680050f4624e20bfc8c9009f05fc027876482ff013c4fa800902fd060607183c682ff05fc5dc40b181621c741bc40b18efe306405840eb84563a1c1a7846d052a0c2c075832e8037060400d434b9b82083c0cc84d90796356a15ec2211a1d00260048a0112e60d2c4d282bd034e27ea004c00913e90b9e670847315b61a943448632850709745fe83d8843316bc58d40978daa13dc27d8cce8013025c4dd89ff13f200244b98a5700ff1c344fd400993fe025c4dd89fd003200244e786cb015a197443b89f70d021edc54b8de51b7201fc1c9876704320cec1e98179050e09743fa87ed05ce2d5c4b9407f93fe27dc6dc89fb13fa00643db8097137602b41dd89a513f2197443b83870ece1d942f5821906761bbc1e1816718120e2c1c4828300fe01e42a9851108c6056c566430f85c6331c1078b9b18c508665e8903310060cea004c09700120af44fd821907fe280210cc21913fe1df462085eb012e26ec1c38766857b025c1da89ba80130e6400489f913fa27d44fb89fb0d72025c4dd832113fe1bc46dc82bb1402145c25f8be71e2a06440558632801327d410c89ff003227f404b873506420e644fb85bd092e26ec32e88770d661a0422687650ece1bf437d85eb06763104819817505221df415e8a01043e0f4c1e4825f011620343f98069089e0b1434a845d0012002c1878440889b025c4ff838713750e662268398889f083c4b94399812e26ec4fa89fb073227fa1ffc9bb16122632173c7670f6e02b42fd82e705210eee1a58972876b27fc1cc89f485eb0fe4087c10f072108665618a010c8a1c9c4fc41e78ac21d7a04bc09705ea280208ec36b0e65025e4ff8097023a013c4fd41339a16047a04bc11d13f625cc206865d0ec638bc3b283af012d047608e874313fe04cc2f582191522079a10cc6110ede1384500413396fe047608e85eb13fe0ffc4e7824f12e6000c4d28e91076a1d8c27381a4823b0ffc4e7878313fe25cc00189a50776086408e8c4103b204ca1ddc3ff139e15543c185b71b4e0eea1ffc9fd13ea19744628a010ede0ffc4fb844d8e1a27e21ffc77103461b2c3408e5f1bca087c1ff40939c1e055203fc289050601fc00984d7089e024a04bc9fd10ee1dbc3b8809703c2113441080890b1a1cea04bc9fd0e6a13d404b444d834606640f0825d0fde01c428c8ebf01090dce1f4884483cf214c4fc41438e56050c0f3427597fe37b200cc33f13fa25cc1ab835b068e0d744ab893906e600644b9406b8b82007c13a81d50c9900664f9898d1376000c4d2853316fa27e40358bd300310dce4fe835713760d1c4c6833f06b6255c1ae8939000626941f38be913ee04c44fd86b906e627d4208c6f106271a4c1898764881f16fc0ef80510db6007c07c82ab00f10b0e2df82c287ef12446bf43c58006269209ac2f902690eee500877d031d0e663788a5512e50e5e0558309065505fe0bf8387874e25ca0bfc9730d0227f435c869313fa1a044f983ad075e1ae443b82bb070e2d1c0bf43879bf210dc5a0817e86e71a044fa434d821e0e221a5c00313fd025e04b873686831fb417343358d120a5a199c3ad1aaa0c5a17ac075106627e216bc33319590b4e5d18c9109810b3e25c81e08593)) (q (ReplayFast.packedGroup 6 0x43411e848100f60322207c5c300a22c5475189930db6186c2648aef081d0fd639887c507ea191473a40358b860cfc2ab80510f8a077c58a81b3019204344c9803514fe143a01ac7c50a9200d2261c5c300a22cbc2b884c2806b00d4287cea30395142e39885570f8a140c81685ab0bb607aa284c6bd0d72258a1adc35b0085141e4f6835d126d14167f18f31066d033e3a580ce89ff057c26e84e489e7153426d867a868b0f0c0984095868a251202ac2f900aa0252238c617055d11660af838a880f13842568012880b0d644a241c186fa07ba00ac1c7038200521d4c93b014224da146c405128d07c664080be81d716a429f8b010b9219c205fc97712f61c3c4be89810de225fc275896d12f21acc1ea885f08fa2dec53085ef0be617d403982bb0d221d9428b8429075207840cc81ef050e101c22b81f106fa0a3414a875f01d602fc4b48b9302ca25c20f8c97f12f225dc359897b0e1e25f44c086f107aa298423e8b7b00e602ac0f88bd5060e11a44b8863f1b79101e0f7880d080e1174005828c839314fc2d48dd10e6e1cf416d84ff08e213cc30c825f0f42141422c81c91a9221e2282c6711b9e17c421344ff8a7e1cf416d84b91ba216a425384a11a92391458086710c3218542f8805889e714fc3378cab08b113ae27584f309fd140e39881310aad13fe738897c87eb155c3c083f505da0b3a279c97512ee11f4600898089d720cc4bd42cf867e37f439841a186ba0b3c0018946826f1ce427b873c815f25b400b87c518e60d7449984f3002e31cc057896d06ba24cc09b8579034226dc173c6dd00a216ac2e185550a5a347a0d0c01712da0d7449981370f8a35d405789c118e60b9c35f87350cba207c4e584eb034110063188c8b17bd06862d186bf164e2e4c71d81a10506229435242e788d234342d58401137104de4b6835d126602bc4e087c5002e04dc4db82e708d211cc68689b885cf25b41ae893318e61f1400b82e709e706744dc42e7867e25b400b87c5147a35d41ae80af138204dc4db84f30572271435c89c309d637d45c981a10e4e0b9c4e544f3938a1ae449983f7137213ac5c980e1160e1a92275c7590d3d04de0578137138226fc5cf89c4830b132c0ba41378f8a005c4b6835d1266170c19f8c7300a207140578469030a130c2a48013026e13aa0c2c0af138226fc22a89c517722714378818489d72a144e543858d6e3542003c5a5000d0006181800080ef1d7403b433187ce0e1216bc33105ad139e2e386568013179c00444e58bca00220b0c1610011137e26f800889c7181c004415f82be0022270c64b0011137631d800889b718dc00444d78c6a0022268c6030011132e30080088963138c00444ad8c8e0022255c4e50011108626e80088003000425642fd85d63162112c5c10449028e17e80a280bb108402e44a9911a13421c2c36b070909a65348268801f003c65444538b82140a220c377198106f61aa81bc8833147c2ad4405970a28d21fec357174d0fbe403897e86a30d4451a43659fce28d20d3c1a7167908661b2821887cb1acc53c438f8daa333a18ec35706390ab63c082ac86eb1b6c339428d80520a321a6c3ef1cc904760d6811c803f170400f43398db631e2194c0290a35019e3bf80668133026433540f78efe03da07cc5bd01f10bae1758a3485fb142c50b41f3854207ca046c49701190bee1f2897e8307060c50542f5865227b2170cfbb14690b3e2ee89b0859b210c4bf428fa032276a132cf8f142d072e7ad8a368363143c51a41a798ca28da0a6cc6912c5010e0218962826f1f14639823f067e3b2a057c33f0f8a31cc4b6835d12662c443e28c7313860cfc12180ae802f31cc3e2833f00ea0d5c1ae8933002e27044e18abf01f63b6a087c0510db6069a023ce9d026e043a00bc07506ae2724023801700ea0d5c3e28003133e0a3c04dc70f0035011e03a835706ba24cc3e28611196a053200bc07506ae005c4db835d12661f1404d80470c2232d20bac5e10011011e3e2807506ae0d744998017136e271404d89bd0a7e16a435f8c73160206ec0ba8469094e011c2da8b5e8357178c004417580ea0d5c00b89b7137a27142d486bf160231cc129835d10d62dd40ba81ab032a026c49987c5059a043a0d5c53f03961f443e987a1009612a427982ce813726f435f89b9029a35aa00bcc730f8a01d41ab835d126606ac00b80e1029a26e400289bd0ede3824258401780ea0d5c639835d1266014419f80170136099200bcc730f8a01d41ab835d126606ac0a6833f066e1f141e180170eea3cf203ac2e1010e0a3c17080750a4a1f144b881b1010e001419f8b5085c331cc3e2896d06c624b473d8e9c859b31cc3e2823f01fe166478288671e7a2adc00442718af231cc3e2833f04e2209c2c2427198e61f1419f852500ea3cf41c78772836325d42bc808718e61f14110824305c209c44b786bf08e606c2138c579010e09c4147c76f1e7909c62bc807500121f14639896d06c624b40288975000a0cfc70480e1066e1014132c5c11a6509362f4800884970fec19b41ff95a225c20d3c2430c520aac17e8be8833b35fc248823f021d06164c08a3506ae2722087c0ff06da0ce2084c6b90d410156138836f00a9030e48e80f280ef17442eb819d018501ce4c085ef12e90076607837c803728ac16680731dbe) (q (ReplayFast.packedGroup 6 0x4ea136c353041e36fc11b86c883ef07dc119425584ba0d2c31980ab04da09520ffc57d03fd0a3e181863284e71c8c390828f04e50ac64ec80128557109c25a8738851f1374009413b82761cf2139c7230e4209be009815f09c9038e06980e3023d01fe181807e8293001468d89e281bf0c041be81490fd2037c0f74159897e164423f815884db0e9425a4251838e17c401041ff9b7e079a0f6c20906f9023604682b283ab25c431385cc839725bc2d7892c838702bc1b187b8821f0db4087416386ae02ba0a9c0e1014104d65ce876f0c2e278a06ec4df01b904360e1859281fb34942bb40a583be16fc05240e987ce077c61285bf1b46029417b8b79201d00e601c8835184902563408a96807718641434035807603a401a858701fa11f4128403580761f1401a833f0aae025409a81df01fa04c451a897f02c61e0c2688f1909e60dca07ec0e9006a00ec40781cb173a27b2074c035063a04342ab87c5006a025419f81530e1a03a407e41639d6a0e72074c5b9026204d417c8acd0e2207b432083eb01d2165c7ff8f190562124c3a3826e81fb00ec3e28095006a054c0e580fd12fd04fe37e82110d2503f65058a35159a1c4400181d501fa26c41b9813f0372057c30b8754827f18443aa410d8aae1f1401a813f012901ee0ea8162806b00ec01a81ff146d01762e0801f021a1b6c02881df00ba20a201ac07b0bd61dbc308803b0eda02542ab80350f8a3cfc08689ed0b0e189c4148f1b09c901ee01d8a3500f628ba132c4b106e508f62108008806b00d40ffc03b146a28bc3e282650de2054c419837483fb1c7c51441b5981e06d43438296836b303c350869f046212920d9ca35073a25fa07cc5b90e46103a038c5b9081d00d60f481cb007628d4517803512fe09943788737146a1bc44ed888f0a7603e43b283af03c2311c3b780710ee103e67178a3481eb109400984dd02e9032661b81e0807700d41a381b312d61f1401d837301f21c844bd403b806a0d1c01d855703e203e417d8393012a1f1419f80c9085e2e944128784819303241478035068e00ec4ba85a90aae07c44c082fb07261f1419f82d505f20ad43c286cf0a7e10c439f81bb0ec219c201dc035068e06cc4b580f905f60e4c2ab81f1012a1f1419f81df0b7e03d421682ed00760aac17a403b867e1f142ab809505f60e4c0ef8035068e07c407c81b312d6032414780f5083a3a4421682ed1306168c01d8459002616fc22740f593060f0c1b981af12e21dcc3088627099639fc0ba40c9806a0d1c0d9896b0aae03e417d8393012a1f1419f80510db604340ff897503be170c41481b501923c6c1c681fd04e608f424080f508c2131a0ffc557012a03e401a8347021a07c40ff8982836b014408685c304da03220d9c035068e07c452c898281f300d41a381f1130625e40d982b504ca03e462941b3806a0d1c4bc80950aae1f140d986bf027e0a3a0d9c035068e25e41328035068e07c44c18beb01f30c8c3b8405d819206d40d980f900f2089402e841c881f124425d42fb806a0d1c207848f04ca0bec365850b051d123e2078035068e07c44c1876f0d5e00d41a380950c22021c2da826505f61acc0208978881f025420785bf0f8a077c01a834703e2260c4c0876f0ee2387430883c30cee140c29882b518460992207c035068e260401a83470aae07c44c1897514b225ac12987c5081a1d9c3b785eb00e6184432f821b09ca25f41678152809f14fc02786ba8083123c0208592812b00d4398809512fd0fd66008a2e82af0a6c21b80851682116c3f7868502ae1a5a1cec0031361058e07e85bb02c50dd651a847d17e6282a0e7c4b102e9062e25880dd89b605d201ac035051e266439887c5067e0994365818b039e0ad41ba81df01ba0f0c21682d517ee266a06ec0dd0ee2072a1bac999039e0ad401a828f04ca1b2c4c78ba91335086e31186210e7a12e42c6821b010903764cd847d1332073c15a818b04ca1cc44b487c5067e30044c781df0f0210c41f680dd073a261218ec70f02a5073e19f818b0f8a155c17c89691336000c4c2831d085a0fac0e7431d8f8a266439881d5039f2b340a9418b933225a439887c50726062c4cb8375131e0c740e781cb133638743c18acf0c221eea0e7c1cf0f890dd64cd839312d21f140a980030ece26142f585ef1d6a0b462108009059f057c56642ab892206bc25d418b8726099406ecbf9133500d60c580dd13321cc42ab8035021a3e2a01ac9990e6200d442a80dd04a31dbc0e5418b8f8a155c4cc8731027f07ac36e82f905a207ec38b837481bb266439885570f8a037417c81eb0efe03b476740dd93321cc423e8999006a263c15a899b0bde01ee5bd8264806b155c02889990f8a0cfc0ef85c30a160fd409f80350a9e01ec4ce8781059e10c4179818b1d6a0efa03dc76d00f62664285855701ba14e47c540dd8aae01442e1833f0f8a077c4cc83f50a9e04fc25782ab01ba01e203dc5570f8a0cfc4cc850b07ea152402885c3162a103c00980fd00f612045b2825080f7155c02887c50b8626641fa85490a16103c00984c30db608f4263846100f5130e4cc850b1f15103e1208f8a87eb1cc428585570f8a170c19f83f50396103c26182411f01130e02885c3162a077c26181b509220322261c5c300a2077c09f84c31f1612062e181df00a2) (ReplayFast.packedGroup 6 0x1b437d83d101f10c5638689d683631c3421a4071820200f403881b1062a302c504431583620c5218fc70d140d0c5638682b5834a11320d8cdc1062a1b2c0d881e9056a0c7a0d8c4491dca0ffc3b185eb0be6145c437898903c2311c0d843159b8211240018027062a26bc0118997188e128c1c787630be603e21c7c6fb01f3078407c431f973a27aa18ac2f90f060ffc3b187650be60e4c0f08315035e16c43b786110c5618b42c9828716320ae40094315973a088e38689e8828b2e744f740ad85f21b643c18757104a051452c89b280e300f40568a1914360e3c038821994aa26fa105c05f04160b74111831f082e0c140e68e9301b101c650a8a1900e2048410c825997e6280a10cc259143101c6206895b142a286443f80030ec626a42f585ef0be617d450187650a2e0e4c1d689d303ea07843f987d1018e2e744f281af00e224f40248219062a3612038c78303be08140384397973a27921c7ca1506f30ffc50c40ad815a09da174c94901a2171213bca2d0e1a28ca134ce0f1b82112410087cd03de000c1078e33009201fc0008dc3062e0df43b08dba815b00f4056810104d20a04366812104ee0964151ca5512a109de5f9895884b3096428b42698d3205e44b0825b8e1a257a0bcc7630bea22342f98dc103de20340fa87f30fc6078452a820f0016410c0d8405782ee224c0fa87ff0766015c3b840ad807a02b408081a502f21c3414041798df61bf434c8449004e07840bc877100da0f4407c41798dfa1bec22481ef101a07d43f987e312a2002c623820c828f018427d84fd09e21a546c787590d0a1a0c6dd85d70f9602dc14b41419126018c13b40ad807a1a642068179028e009c05681a506f20504106c6fd08921bec0fa87f303de20343f181e1001606c625180f99b5e0a1a056c0271f422b144cd8ab9013e05dc151896514621bbc056843313ba13ec27b8b9d14560e3c4f78947035e03e20bcc1b107fe0a020a3c321081a00f434c8027020211240d286fd0df607d40f787e30fe6203400581418e1a2582005c20f20860ba412d8237001600043428925028104060be8a3081af034406b89470b7e368a056c7830dae145c2aa814680c705e40bd831e807b1a644c0885f12ee260c080896900c6094c28d8b09041a2dec378876502f6311c362803d02de17dc61980ad0a1e0a7c4058bec841b2dec378876502f6311c36285f3041a0784056806d0a1d083637886c505361ce2056c1e108461f7c1eb88f9188e0e5c11a4063820225a44c1897710be26044a586cd0a361bc45bd820d0eca05ec03180ad17762a4c32f84d480c726045bd894b0de21d940bd885f1306083462386cd007a19742fb8ae9186603cc12f8423101a0a7c3698bec807b05ec37885190eb61a1470d850f0f921f943fd87f50bf6018c13c83b107ae00f460d4101930625dc4c0851b0de22dec2f58765072605ec24f82430a3a055c214897b1cf60e2c1c4810105120faa0abc9810de21d94362885f004625ac6c9815709062ba4134877282af008c4b58d9313020e7c206825302f61bc442f84d50e7e0ce40ab896e8a3b1b1442f8981076e17cc4b5802312da02b45a4806d03c2143a24fc98112ee146c3788c851302217c4bb89830a36252c10686f10eca0e4c24f8e6b1dce057c430897a893f260442f89771296083437887650d8a197469f8b7b02f60ed636282df89aa308a106cb7b0de21d940bd8daf076e30042f9820d084606645a4806d04b90836362829f05be1a5c39f83b5093e083228dc97d0e1a25ea178c78306d6077c2df82f109e60714009451982f61a4c259829f0675145e2de8f991049144617f8e1b188e143e1438aa31845142e35d817e8a0b370c26780b70c5a17620c6c18d0e5904de4198a2a811302242c681368a0700d419c835a84eb09d477344ed92761e8c4d343f78f06077c17883f689d30eb43b244a18d661d7c6df8305032d0e5622483af09ae1d9c1678394832f01940cc8823052a151422b846d0941012e3598de5043e370423984c30abe1584579875d080212f412e83d9032e30ac3ce835d009513462d38001088d110e6df8de51b821edc0018627089237dc0cc84bd06fe0a54221858a8993157c2b084c780ca0664408829508ba13b2261c6b31bca1d7c6df8643060a0dc457a44bb83e23f24180801b135112e63878a1c895f0b3c27244938d02087c25e448fa056121e389849083a71e0c17c8430807f1e0c12782f90dde214c56681d3007d12062938a3688c3000c4d64379988e0de44a6444f89ae35c221ac1a5161510c61b4842f959a0fc60ec83f10869109e20f84259bf2257a20ecce70c6510560d68504882706b4399439981fe24746058407196901ee07f841300f624741cc44138b76291a207cdd312f50fae203826e872b17ac272426f839e09ba1bac59106db1ddc0ba43638db6003a1abc3670d21010e80a804286a7265c440897c868f2b3c5334335845e383201dca81066a1d7a015c615007500a652f8542804f00ac01380291b1e217a191c301072a3674596431d867e070c6398abf01f6209217dce7912ed06ae27481aa833b271c1aa8d75128a06744b142f58386067463942ed89ae164208bc1170e46124216dc4d70b25045e08b8a70856b16dc3578a3b0567121c482413b882a2ebc209411585b604541d28137826e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec0a685ef0bea21ec4de8e2f1e2207840118511131d03ee1318daf029a112471780fb0de222346008141033204044ac41419802015a090c041158902ae0f087ef0241024e4d180231315010605580270e6a01040f4803d0126295c0a04093804e02ac0a6803d1c5e11246d7887f142606645ce89e50b62024c4c88fc9188e386c12e414d8dee17cc3b141419c5e11246d7865d0de22dec02b888d0be607840cc87ef02020486042873882030ef4446820f1bf2410c71987590eb60f2c282825c8157197401e8a2b015627245ce89ef0b1204041e78a93156a2eaa080c9ef0126266a055ca2b015619745ce89ef0b1206bc1a7899b020226cc083c1070e461a9c08bc4910b21041e48487230922004c2c98e6f05163c72080c3d70cb21dca055c04113ba2864013873503d236bc01e86990dca25947d08f65145602ac1af89c902220ff45a4806d061e1b243b8825f0de60f3c3f08001046d02ae32e8b9d13de16240d7890911a20dcc049899b013e0e4c1c583891812056c1448ed28127089c43040418cba009c01e84970b7a010436d809300ae0acc1cb40578d8a015a049c0410db616f45ce82b313dd010624b865d004e00f4131804100ae256c43f8e2f089236bc24b865d1426024c3b185f303c220842a08736812721fc37b819903c220842a08c9304ba01760c8886080af38bc2248daf0de22dec44685f303c220842a08c228083009c1318daf092e00f434c8893143225947d0804116920b8c036825f04c2097414387a10fc2013426c836706961d7417f826c808328640138263007a25945158fa10e6a2e242de804106ca331c6e687590eb611546e180d102ee15dc2f58e9105260ecc02b87f909de1f1c6dd40419126125c32e86f30dea01140a0875b0eba0bfc0538695133610f408b88410ba1009e13b8041004e017401e8093146227141d380ab14121d9c2f583bb04fe1d943b889af132e06941e182430e421c8c19e83eb0dce09ba055ca31007a009c4e283a700ba132c0018f4104e626ba049c027007a06c40be407182be041427083fb035206e202ac9c9173226ca020c027007a010450c8a15137e0de452a4041804e017401e8041050228c44458a5b12c2271410783a714aa1d9c0d286fd0df617ac0318723058a372c18b9043067607bc1f5859b0d2a01fc1ed887513d50106013805d007a01540be83ff00e2163c0908041029a1d8c3b285f70bf20e9c1d6888d12a2066410790431bf20f2c62a84d9064901c652a876310d626e44de85f7070d015632e803d02fa0ffc02086cd054501063b1888d14aa37043b2809312a1009e038802700ba00f40208101015602b402a80030ec626bc2f58a2701f31c8c1f540559412222c0d286fd0df60d3c4cb82ff185601540cc40ad94122b444f540ab80820c7c7728dc114d230dc05582ff1866311c55081dd033102ae386899480ab30cc62381dc8083010405584cb000608144d740418156132c36c8ee50f060ffc02a84d7035e16c4386890905b6010433a81070aa606aa02ac4cb0a2e015436589cd13120bfc3c187650ad20e4c0f2893514de0f0c22c882480ab132c28b86d90cba10343b18003111a37043b280f90a3205543ac84f90d2e080c02a82210482088c0568c470ede12dc4ca861104dd02b6446864319c21dc414384c11e260d5a055c4cb14621b647728517133602b43778c47094602ac26b85b10e1a242402085930e16143418a40ab93ba1b2c4cd82ff0db2224c129869913de168c12d82210156015411a82030fbe1f8c719831b0532022c3178ce284b7266c1a883450655009e0138070812f2b444f24027807a025c01382811462222c4b08a09041e37041c78c372086066462a81dd95d20972013c09701e6017401e81dd02fa0ffc013814d0d9a04844ac8a3f0b5a24aa0a6c763111a37043b2858f071e0ebc0a6833b03de083c2d4880d17d9009e2c7812107fe1d8c2f58765075e0eb42068027071e066419d825b0d261d6c1e58c550636034c19282b9208602e41f5895e84b7083c12d439f97922fb214ec71307d50126449840d05fe01fc4cd87f10f46251c0248925053a36120eec097081a017401e800503ba37041ff87630eca05ec14d86cb004e0e3c0aa81f5070e1fcc4aa820f1b0a410c62a804906490e3e5348e0f12b10e1e3b287631b822b440aa429b85361b341c38954853700143b2876302f63704013829b12aa083c707860f17d90a6e3b287631b820a6c663838795a2256214dc17b09f205540f7861d101a21d41c341dd864e025e02e803d09960a6c3c18517012e135c2d885910b2619d43dd8679091a154c0ee8467062b36642bb429b80ba132c52d820584e6289a06bc0630675025e26585170242025c1ff87631b82009c32e83150eca055422d870d1e99025e01384cb0a2e23944b28fa113de277471985a301ae08144a3828d124a136404b80ab198e373414b845b053607ba102c7830996077c17887bb09e6266c30884dd013e316c0098393040a26ca04bc925053a025c21940d781ae266c04f81771571035e26582f101ae251c5ab80490a51017602e807180e2285207dcc0b140501c63868a1280bb01c413b401f86de007c414805100ba186c07d8453002503e63c187630eca17ac1c9851703ca2332038c101007a01c40d88dc10892222c4e28a550ee2) (ReplayFast.packedGroup 6 0x168c02541039d5e2a9407c87b70d02087c20687350006083c5b7811b1346040c4e68e3301d2083c6e08449033207841de87ef099e09a46c24103841e33f43db8dc10006125c0818449092607bc316880d0ee60e1448c819b06fa176208dceaf154a000c07e84cb00f202e2081c053017103f6340855d0ebe0c1422140f9881a1cd4001895d1356083c821803901d3132c03cc4ff159900e61068178806301c400a800f1d5e39a41ea8979006200e403c897081cf132c26b8374810b076c6f08198810716c411383df159501e6007897907aa3abc3bd8fe0807325ac4c1821f1bca252c454885f007225b403784bd02ce0eac8198767078617ac2fa82cf05a20aa403c403992d6087c39a894b10be19743c1803911ca25bc08184730b4625a420080e9070624b201cc96b10be014c6fb855d0ebe00e44b483ef17b20c2c184837080730f0c3c1840d064200e4260892d0b4e039a029c783099613fc62084db159500c64c1800f12f2252c734807114da25a43bd8377002a003c4bc894b1d5e260c45487b707aa217c734865d12e200c44b68fdf085207541e48cf3067500c64a58a6d12d2087c6f287350cba00c467e845500a623944b784730b46346c20084cb07060bc449640538f06252c53689690b7a021449680530b4e2b7c2348c271ad2132c3088c40806329b44b4821f1bca22a439a865d040e00c44b784730b462f54200825707b100c63c18de50f6e217c041875f010a24b42d38e3f006212f434783a10ec902163c1902d1cfa00e2041c55d0abe1584265829918820d2455e40318eba0c343218371048e0a1c613881d00620a62038c015001e25ec0d2842680bb123c748860b05ee0126041882d159900f681680390a5e06b2019c68102723c7c0534015801e288c3408a391f4225944c088931d5e0d9467e8b69043e28ac00a8a3115b237643b88c5316c21dbc21d81a3079a09542604015944625947d08cfd09f61a0410f8b691302197439a8015136600cc4e4803d00de01b44f780418996135c257403d848e20f438083a305ba38ac438820b02360982019c98112ca288c7d08cfd09f61cd400a89b31126103402282ff13360f9c3bd875d14461a0410f896519fa224c4f78033201227742c581d6806727bc17f899b0f06115444984970b7a00e40538053128e10e421d8adf0b4e309c24a8c5d0996073a00ac893002a330c2194027936610344498049028e011200fc2ff157205dc18b400f801e1c7c509800f03e211f400f802714ae3004019871f140d00ce38f81431385009e007871f1455007e00787150e3e289a00ac39b1991003e01e8027001e28e450d86c50de22dec3b283af00e228e400189b51c5e225c3628735005e2dec2f58a5713961bc40cc801512ce008c4ce82ff0c7a1ce200ac897041e331c6fc84550eb60f2c6e184d905d1003e013803d0082005400f8253006603e40428a0300ba1abc0f1800f012d0176501887f1c5e30dc574812113a614fc44e805d0ec629545a385f7086d021601e80270082005400f825314ae1b143788b7b112a38bc3b283af01fa29a404240fd9c5e0ed207cca130e6a3b7c1298a570d8a2dec07c85f70bf22254717808583ea1fcc042873f0cbe1dba07dc4cb04e500ce01980fd0082132c00a803d000603ea019c0410cba0054013803d0d8a00ca07ec03d004e010400a865d142603e639a8edf0d8a2dec44a8e2f1e820554038c4f51845007e00a8027007a098c717801f01fa03e44ad8a03186e2ba409089d30a7e324c02e87630bee01c47a9405d8dee0172090c1210edd017602e8f52824318445da8f2681f303f400f803d004e00541318e2f0e6a2e2402086f116f60e3c44687650bd605541d781ef101a03e40b7839e81f30e3c24b8bed053603e472a40fd803e00f4013801504c638bc39a8edf140e0f0444a8c370bee07bc4068a1315d230dc717895f041e410c5f68f6100e314fc2d486232061007e00a8041004e00f432e84cb003e1cd45c4807101f709cc4d440718cba098c019ce2f0de22dec446876502aa13d439b401f84c638bc39a8edf1e820f0444a815509f23d6200ac041004e1cd401e8a1905c228ac00f8a0d15d2005401989dd171e2b444f780fb13922d245c8808b0fd604840388b6d0ee101c6121807110c103ee1298ae9069e266c17f8c471c36022c3f9816f081a1bd4042873c80670d8c1934015804e286400f8a0d15d2010439a82e1112600f407989651f423d9407d89dd0dca2e3c2d48c93006627bc07e85b514a211a46a384a7024e272417183fd1722005420b83a500b1049e6498893081a1e8c4cd82ff1c36027c55c828702ee07840228d5c81fb27744b2828d15060bf2019c5a915d2224c30e8b6700662c04432821704ba20bc25a8ce90bf903ee07d89ef15862ed207dc01f15a2283200fc027008228ac39a803d01f6007c24b80fd19c204d207ec4cb0cba27bc2c484d705b605d427284211a9e03f420c8126826b132c5158135099628ac0a0899b14b209cc4d94141869e28aa00fc0fb0082132c01e89dd089e27bc6708a2b003e04d64e48b4900de022c3f58273024327244d98fa50645007e36d844f09960ce400f8f8304e63eb207dc0410996009c39a8f6509fe21845154041804e00f4020812101f6050450185ef0c2e2dd44e983630269050652b86c50de2)) (q (ReplayFast.packedGroup 6 0x27044198a1c80231974007801504a600e40088a3b1cd22a9401880791466012402b8e9e80f31a046e086f116f6294c56a8765096608240bd81c102a9015e01880031f3a36e4513803f0996040c51d80031f3a19745528db9144e1a042b7804b075e30b461587670eca3e2c3ae80630dde130c101859b1222168c09781df0812292480e84ab01ba03d2025cdb90f6e1a046e08493033207bc02584d10ebe162c23b807e807f28ec6e080568063197451d8aa51b82287c3788b7b0eca05ec16f8a1f16f628ec378876502f6289452b8dc1154a094c0a680aa802300e400a800f002200c43598aa5007e260c4e58003145a205c4da85eb00f21acc52a86fb0d0235b422481ef00ee27c42d882c504120df43af82ff0ef2267203bc6b30d02157402ac75f00fe11dc34f403f8e6a094c01f84cb009225b4001899f138613fc16784e50c22136c3b981d1002501263598b690f6e1a046b6804910ca0f4c81982a5027501263598681043e2da4249808b07561fcc6f48766807f1acc340821f16d21edc6b6808512da112407189c28063004401c800f144a003c4bc89c10006205c4d58a1d0bd601e400789791382370452a86fb08920e9c3b8860507a236bc4944011801e01dc024803f0022132c01889df00aa397c4f84011807e260c0248077002a00e444b86810d660be400189b50106252406389f10b6201044ef8b410b5e034409f801081a3252461782ff03a62672008c6810e6a19740f780111b7e1d7c182807f032e115c23684cd089500463c18010818f1a0417c87830aba1d7c17f8431133900fe02486b300ee005439a80390cba003c01f8aa5018e132c02a80d1000601e434089a302362682068c03f12de397c4b840c78d661a046b6821f018e112407140c781a21acc340821f007e25bc4b580c7010625c40e5892d01ae038e37084bc81af16c42fa876702ee05cc243813281a303441d08db081a31d4c3598681043e1edc25e83430d51031e2d18d1a809301dc01c800f12f2000c02480e91355012601c800f144a25e403b8015009200fc0664049800626ac041893f08923704441840d0cba00fc4ea8b9d0b5e279c2d8804901a21d8c2f9820103321f541e580c701c6035a068c6fb0d1a066426c83ca8093000c4d58883168207bc44182f90f06039c3af801186fa0824008869501a211542bb860b0091039e17f80d783a6264a041c783010502962d8834d022d020e0f280a51d6901de01c81a5001e107c3c180150cba020c2d880770d661d8c2f58aa51d4e29e4259876508aa0a7c0aa839302f615dc0f28d25145a0e4c35984930c5a1dcc6eb9010810700e40d2800f083e197403b86b30ec62a9453c84b30eca0a7c0aa8a2d0d66087c4bd80fd13d101de0078a1c80ab132c26b836d00a901b634086b31126091c12f883d00fe1d7c754837d04123ac453c40558b620bb201cc00f14461a043598a391302224c00a825316d2087c515803913920154518877118a61dbc0d183cf051e095202ac9c91302224c39a807100ee27bc03684cb09ae12bc02a406d93921a04359821f16d22604449806d04be0df43af82ff060a266c57a84a50106277203bc6b316d201bc02940718d021acc4498303041200441e3831714f21a540bb83c480a71acc34081e715e900e65118a39145600e42d880531462307c5cf40538b6201044ee80e70e6a288c34086b3043e2da40298a790d2a38cc27d80710067224c123825f107a01fc01940538e6a288c34086b311260824038821704be014c3e6837d00c2116c259875f18fe01dc278869080e3128c0e9899a80a708441048a230d02224c123825f107a0df4380875f011a01fa020c783091e1834127403994461acc3408a3916d228ac44989ef007228c45cf87710ede068c0ff403994461acc0a284cb0062402409440339d521c02018c5bd1f322b3200ac03100e200540078eaf0cba2a946e08039144a259c340820f1c1e2b5401989cb074e205c162831700c6166c2d885bd0eba0cec4f889df0c4a1282019ca2512ce083c56a8a3319fa3abc7078003136a3704552840d0f0603a4224803303c227c43f785b100ba36144ef8acd0936089c0d34033841e1a04707855d00661d7a01cc0150062003c6e08eaf154a01c432e8039008236e45b487b712c2083c0298e9f102e021406b4053801e1974757801500e200c45528039008236e44b080031f3a014c2b781010996040e26b83eb02ea0a241f484210ad504066e08eaf00af2a9422484930c5a1dba029c20f0f6e1a0410f8db91b822a9432e80fd0996014c2cd8c3f0095014e1078cfd08aa2a942bb80d10066370a020cdc1143e25743788b7b041e383c031833b033236bc08080568073003c6e08eaf154a000c01c804100a6040c4a78951072a0e9c3028492820716c46e08003041e0b144cf839501f31b8424940538f6e1a0410f8b690e6a370432e80f9041e014c2cd85bf187e124c02589b9037a24da025c6810096132426140f99b8225544a8806f102e12f412e83410521014e001820f058a267c4dc80fd01d101064e0895d025a205a01cceaf154a1e0c02980390d02087c56685b11b8206440ec8641097a19e422484ca8073014c20687351d5e2a94001895d1356083c82180390081014e39a8eaf154a000c32e80f90d02087c081894f12aa03f402989530237) (q (ReplayFast.packedGroup 6 0x259c516802d0d661b84143847515e9006635980030d0235b40078aa500221edc10f8de5005230dc24981ef03ea019410081990c46219461987c10fc2204c3f5881d0ee609ec0cf819b003215e4022804b017202046738059046606945ea8ea7088a11ec24c85a90cdd02062b185ef099e175202cc773078601da025c75d1b860164450404580221acc0078aa50d0235b400187b7043e37940148c370926188c4328c330ee6067c00c8579078607bc40987e10ebe01fc605804504a607dc5ea846d0e063a9c0d28077017101163b983c3154a1cd4022804b00ef0b3c018900680970694212404583de01fc5e78e55194a38cc49885ad083500663b9840d0e6a0014169866f0bde00645ef89e91316268c167804480531acc3408d6d140e00a40258c2b01f1016610781f919fa136421f829480971acc00189a70d0235b417f898f00960ebc2248767059e17ac4ec83ea80971acc07c40298d021acc00289e30096130c3ae8c2a804b003400586b30d0200446b6800f154a103439a898312ea1edc10f8de5004a1d74036857900b2358c2fc896b07821d9c1c9816d02e600a41678ee7153625a470d8287042e01dc3ec880b19ce094c1098695087e11742b385a901660abc03ec4ab0c22093203bc9690eba252c1f7822b065e11140608566805317e430b85630baa2f6c33684cf0b5200a2036c6b30d02087c3db89751ada021c45c897117b6124c03288650802208c6d54025802225d44c1800b0d66003c552800d081a009402c8d630bf225ac1e087670726388c167838b05960dcc20380678962093202cc97513061acc3408d6d092630c44b5897b0f6e25d43598493084630cc3b389690bd601cc026c3eb059e2762012c9750d661a046b68087117225c45ed86430925002e006800f144a003c008897907c22814012800b019a16cc7578003135601343b78059188e264a02cc36907ce300c23f88d8809b003c00889791b8228145348c3718aa00ca005c88314d2370461b81ef101a1f040f087ef0fbe080400189ab0af2103439a800b12ba302c0268c4713260da41f387a311b224fc55984390b5a03842b380bb1a7a047c1c981bb1bd9013662a8dc114d230dc019cae91251002e3ae8759041e002c6c28df91b86027c8218c5500b21d8445085ad19210096007801112f20f840128a04804f07ec11c807c804b00947578883000629a461b8dc1135607bc013875f083e1a2c3b18bf30bd60a72012c883081a1cd40018a69186e37044d581ef004a257460580270ebe107c1678c550ede1844310824d12521084623900f1325009e44182ff00fe264c21c836907ce2362012ca691b8230dc0f7880d03c21fbc3ef879f0332083c0058d8520862ae462a82ff0ebe0f2c06983250b520132006c40d0e6a00440078981144628e43598681043e2da401380330af2014c3ae806d06ee0094033899b1c36085c51582cf001a3a9c21f85670176030418c8bab07260f0c54d838d01660a242558407049900363598681043e2da43ae8e1b048e20f410b8ce70ffa3aa4449870100c20ecc18c80bb001a111457a406786d20f9c6d98af111b2023c20381051eaa004c515856d01a90096359875d1d52094c5b48681043e283430b8ab700ce2194619819f13360da43d18eb3128e0bac11081230e12349c3378bd5093a0092036ca230d66014c3ae8ea916d21a0410f8a0d136630c410b808b0f9a1fac036899b1f5a23e460d8ab7045e0202036ca230d661a0410f8b69141a30c404587eb042e014c3ae8ea90af21cd40338ce715ea09e4234844516e2159c4a382eb017603140608d3d023e0e041c981bb078637b2033c56300d9014e511868118fe1d7c4d982ff13360da44588eb2806728e43598b690d02087c50688930e6a27bc0028ad3145600542ae855f0ac200cc4d982cf008a266c5ec815d0afe2f52022c40d06420b4c2f5823d201d00ce3598b690d02087c4498c3106920a6410483e50d2a13ec01940158d021d7c6df83050029009e51c800f14461acc0088b690d02087c50689811126103439a89651f420d940798f37085613ec022875d05fe0c0c182899b002a28ac0138039859e403c018c4e305a1009e449840d09f60114182875d0c2e2adc1bf843d004e029a00aca39112627bc00284850c860dc2008c00f0cba004423e81f1002a1acc0188039154a014c2248079010637044e28a550df607bc03b89eb0b62059416281ed00ad014e007801103e2005435980310072014c31f85b11765014e35989c914620ff4552868108fa19744f7855d145636fc25f8e5f021204a40c88479022a014a01cc031001e00440f880150cba1e0401c80670c7e3dbc041408d87862eaa041c6b300062a9404189ae80cf00e400887810062003c0f880150d6611f432e8aa5010627ac2ae8057168a019a041c6b300f1019e35986811dbe1a4c0f8875f06223d0202bc12506a500e609b80108063003c00881f1002a1c3c3be80390062069402b818f1539015e38781f108fa1a043598a79149a1c1a01cc011001e07c401880b10072019c38781a5002a1a04359847d00062a9453c8ea70e0e0824108870f034a11f417f830506221da433185f503320a5404689a10136262201cc70f034a0054340847d00062dbc4a780b1013625544a6855d205100c62018010802b288c25c8a1f14ae) (ReplayFast.packedGroup 6 0x4200aca11142a28ec50d800b14061dc450c876f0346184450983c3000626a471785b1002205342248daf1ea60b045d086a48023132c0c2826f0842304a005c77114321dbc0d18e2f10fe2ba45688c3719963d4c0f7858d0582204c2854007800225dc50c80070e1e069410c8001000e1c3c007841f0976002c23e830713c9003612c8a18801702c4003c001001a279400589bf000e197450c8a1b0e6a25dc40b8a5509fa000c3b88ce100de2d24143825d0fce1fd440c87cf0dfe017c71582a10bf6073426c85a708bd00360008a130002002c4df8a1b000e16c458487791321002e000800b001a27945ce8a1a801b00045098007001e0004508800d1d5e010481a400d8016001c3c180011432286c0078a1112ee21fc0018449135236bc02e89d30ede18b43bd89911f92311c143825f0fb206d42b2875f0ca63d4c2f982b70ec602dc05e831b0d3a38f40f9400b800e00044bb84cb1432000c4d48a1300130b3c03b82650011001e0008a1912ee280c00389bf155e000450c80071dba280c50d8097137e280c50c8a1b0ece284c2f583bb04fe26a40268990800f00045018a1914361cd44bb887f000e3c9c4f28a13000626a43b983c300ee157405440078002280c50d8c0b0002286c50c800f1422280c00386af1d5e40d40068ae912ee000c4d4893d0d8215e443f8a13001600e43ac875b0d3626440728181065d00362d982f900a20dbc0f5806b0816009a005c001140628644bb8003135200c416780391d6a26447e4875f0666286461b8ae9188e386c14382171ea61efc3ec8ce70bee08543b18ab9017603642d68dcf022602341c540078002286c6058001143628640078a1115d225dc00189a90af221fc5098031059e00e475a8a9b13223f240038c471c361a1c3448287053202cc03e876e800f000450c800f142225dc4c88fc9000e0eb43b282a1013d001e3af8ae9188e386c10b8ce7050e1f641dc8215157202ec61085668003003c008800708fa00045118a050bde2dec50f870f0781000600381f108fa004400786b30d02002c5528015141a28c43588a2b00021e244e481c913ba003415f82511e0e157423b875f060a3334263400d8b6609ac0864001801600545188011141a1acc0078aa50d02001c0f8847d00020afc00280a11e0e16742ae86250c26038423b875f1b7e036c18082ff0de626cc4cd80a715663e82000ca2b0d6628c4552800108fa17c403086b10d0200344cd82ff050a007c3af8a81041215941be8299103600ac00e831902da05cc22885150cd900762f8806102e205ac336853708a1000620686b314621ac4552868108fa28ac01283010ebe1594000853d0de60aec00e40018d660c0454086810ebe1ac40f781e101be2034104822d00021a5422e809501d606fc1434025881a1ac434086b308fa00344cd82ff050a1d7c2b280190a7a1bcc00ecdf90952315c39f401985fe1a040f781f506fa1fac1048334801b1acc00640158d66003c008800b154a001c0f8847d056a005403c8a08802b07c423e86b308921a046b68a6917e630040f7814b13d6003402b801d132d003625f82bd17d5002e003870f08fa004415a8a2a800f00440078007005e28ec0658e69154a002c5118a1f14d2000c6e08c370de22dec6008ae91f3a1d942f58393143a00341f58387057d003604e82b9051224a41fc84a31325002e0078007147600445528e69019600bc340821f16d2002c5428b9104ba097c3f0800d14621dbc666877102120aac3088f2916da0f3c12a83a5196a07dc64d867e801b370461b84bc80170044003802f001e28ec5b48681043e39a4065840d001628c43b787710252188c12e82470fda2054006837709820bfc5b0875f009e40ba006c011001e001c51d802f0d02087c5b480cb1cd2002c3b78623042e18746058a3102121dc479b8f9d04a6014c1eb841c801700bc51d8aa50196370461b800a800f00440078007001a25e45128a2313820e9c5028a690ece17e43b88dc117220f44019400d800e004400786b3154a003451c8983141e272c0018c3714d2205c51689b50bd617bc167800909ca12ac2588015080e004c37381b71fe2033a00aca39000626d41d389d9051226741c883c3016900363598681001a26044ba896d1ada2e4481d8492801b1acc5b48681043e1cd40068a0d13922e441438025003227bc00a855f0ac201c414c40258d662da4340821f172209743f682871032017c03083a5038e01a43808b6e80331acc5b48681043e2e4414387bf00320e8c1088ea910e237341828d4b1c5500663598b690d02087c5c8828703c212cc82289470d662c244cd8d2d15e9003639a800d186e0ebc4de87670092083c031400d8d661a046b68493001a0f744de400d8d661a046b6800b98aa124a003c011001e003400586b30d022a946b680250006006450789b5186e29a401489f1145a06640f786b30d0201542ae84c9088e0b3c0188001201e001c4ce40298d6629a461b8003136a1a046b68aa50052011481c8967009626740168a2c809708c42e740458d021acc6b68c3714d207d440287eb03de06640018a2d0d021acc3af87c1136a09ec0258967005a267402283c306562eac11780c118420a5a022c40d0dc20f8c195822f06fa01da016cf09156500a617f899d07ce1acc552868103de078403f84391daa)))) (q (q (ReplayFast.packedGroup 6 0xd200bc031000e1c3c00f80171451007e003870f1452001c01880350e1e39c41ae835b12820be43bf80f11dfe03b457c4007804228a40108007006200d400f897f146a000c02689b0804300c419f801f004e070c3c1803500860be41f88021159a25ea013c0211306001c4b88979003e197401887350222009c0578c7306c20b9c4b784730d7e168c200803b0c5e2d241414027803e1e0c003802112e2260c01386110c4e132c3dd4027804225e4018801f000e25c401a803b004e25ba01dc5a32019009e3c1803c8043007c018835b02c6008401a835d067e1e0c1ad82f907e200ea010c783006200d409881df035a16fc262401f803e28dc5058027128a25fc018803506aa271c51a80030041009e003801f13da288450b8681004e276c35a8ada804f285c2c38a0b146e25fc4478a35008a009c4e34045941628dc0188035008a03cc010c9b1004228a200fc007003e25e439a898312ee260442f806c8073000c4d5401f80620d6c1ae8007002e00d401c8045126e24ec4a48947127e24f430e86810d661dcc18983c30342007c0d24039808e28e45128a0f13be27c4001859d136a00e45164047819a01240238a13034a107c1894049800a3ca44f78a23201a2772023c003008e26ac4f38b9d0071011e0238039181605244e84047800a268c7b9900d1341011636e806a800f00c401a8007008a25fc0ce897f006200d419f83f7128a0d644b1804f145101160038031006a0cfc02283f70086011c027897a808f00c40038045006a0cfc1fb804300560682022c2f50069010601a835b0586058a003c007141625fc0188035067e011c022804900a60102022c97f006225141aa89c706b2258c51a8035000626c41f3800d008a3b5425684df1d6a138c0ba4047867e32d45b8852b008e399c2734047996a2dc4295840700aa35d4023896280ab03fc3d180c31361001e0188017081a0154003805710be260c4c0897500e60b3423840578062015401a833f06ba0684029803b959a2502003c031002e001c42f898312ee26041ea82fb12ea25e46b68057007625aa02bcd631862124a003c0550062005c1ae893d128e24fc34086b30626068400381a480ab00c400b8035067e1942029c105049501466618964809f1e0c17c842e8097000c4da4049946a17bc7bd404587ce1e8c13a403b800e25ea018c001101e0026000897f142e28d400489c70062000400489c7146e00ec0008a37146a25fc001804b008a27b44d8800b173a0122026c9ed009228dc31387548093132c024404b800228a2024c4ff059e062c15840458002002400585b10902089c020cacd145100ee5848998805702941f3800d09123b5200cc4ff047e08ec0098f2b01ba0582004c0011452000400c89ed146e002c0048f3f00562e7407d402b800228d450b897f146e0064004802b145d00ce265818b05c9002600089ed173a000451a800b12fe132c004839c80330004514800b000228dc50b80191e7e00cc0d785b1020d00ce517897f146a00ae70989b0803300cc005800112fe00ac3868a17007628d42748a210ef626643b18a35111e17cc2fa80188077381c51a40338002285c51a86f1145e1c340058001146a285c3788a2f00561bec37e897f006600ec3bd899906ee288450b8a35111e112400ccc4705fe1a0400c403b9ef628d2019ca1714421a0451a86f1145e1bec37e888f0bea000c3bd899905fe311c00cc0190ebd00ae3c185b10996135c003867909ca31342c9400b801611f40008a0b142e28d41fa8001101e002e000897f142e28d400589c7005600c652b8a2e8057002c000802b141500b63868a288057000450b81b3145225fc4e38a37146a223c01386110c2e0b3c67784e4804f2e445748cf1004e0a1a014c3f5142d009e6e08a690191002e000800b004b161c3aa402187ce007e60580768017000450b800b1e7e25fc5148a35145e1bc4505801f13621c8c3b18bf30bd60faa00fca351c2628ba006cab3069a3cc2005c001145206cc0038a0b181628da003c077059e0dcc25680668003003c000887f143225dc5088007142a28ec717800b08fa053422481ef04021f54006865d002a26fc76e8a55003e27942ae8f1f00fe1d7c18b803b06523a6c17182a7029d007e0078001142228640038a1512ee28ec005847d029a112400a89bf14aa003400189a90b622ac431f81650b2203844c88fc908d20cbc47a869f04560ca200ac00d0016000450c8977000626a400a801d9706006a00ac00b08fa000450c8977001e28440038a15000626a41f6800d1b6a27942ae878110fe38bc0a6844903de26447e4875f150200ec1bd846b01de256c4e9869d044a028a006c0011432001c50a800f1476002c23e814d10fe25dc5088e2f089208043e680031352280c00685ef034a061c3b383ed072600744e98015057e0284010816915fd007650c85ef0ece0e4c40b887f1c5e053422481ef101a0784164853f0b5218640158c390ce21aec0dd850102320b5416c842d043a256c1b48990802b30242d9826b02b1002e0008a1912ee003c5088007142a000c4d48e2f147621fc50d876f142618440058a03002a26fc02d8b4914aa17ac37b8085030a0cec13784e509560a44031816104fa080c04c40159422285451d8a1b0016280c50c876f0c22284c3b883c3000626a400a89e5173a) (ReplayFast.packedGroup 5 0x460028015006a0d6c0118007001a00bc0018f9e801b00340798015006a0d6c8288042801b001400a803501220d3c20740058022260400b80111302009c00880051302000402089ef001a00d41b7801d147228ac5ce8036801b00444d98011003227bc1b7800503be000401a801b0f0214d458782f30019006e5118a1913020c040038a3114722bdc51186b9025215f43b74019800a0b0c0104011800a001c000833f006a00444bc835b06ba24fc0ef8019144a1e045c183f30a6a00740858b0f05e619140c683be803300440028001006a25e41ad835d127e0b0c4f3833f00322e74265801b14390066008803912f1004600880bf000e39a2008c011000200d4002802d0032007450d86b90d02104200cc00106b60064016802b000e2e74133402b800200d40158004805b00040168035000a000c4da8b83135900b63b6802c80330014000803500620d6c1f3833f099600dc00c8eb2806f132c00dcdb3003500c623e802d800e000c425401b89fe004e0c580128023001c4be8001006a287c0028a150006289c4d78b8307ce28cc01f8ac300210036322832c800b00344c08005002f251c1ae8000801b0014006873100010036002802d002e13ac23e8005000e1034000835d128624ec42b85ef001a2304283861317b62fcc37c8b730751003627580050342006c392800c802f001c00b8e68805b010c0004017800e00bc002800106ba3e6a002c0051302005c013c35b0001001600b80050aae0002002c00509d6009c095800509d60fcc23e836b01e2000c4d18153066d001600b800701e600bc002835b12d61e8c0164005800e00bc00b80f306420444206800512ea21ec5028a09030613b44ac876f0ee2278c318862f0982324c1148d431c5e3c7c352849d079a30ac0444005800e00bc01887a3005a1e8c0028c370222103400b80371c5e00ec56889e680772ba4284876f15a2332c311887312aa0c940328c930452205429f817e806f001c0564031800e00bc00b877115a20f0c6528f62802f005c010c0350001005e00b847d09d63bd4010802780362f4c25f40218042288c4d989ef060215743af8681143100860038003135209144d34017800e00bc010801712ea009c016c0870edd009e003897d10be1e8c01b896a8043001c0178253081a00844ee807b064d0086511800714621ae4506802f171e086c3b74017800e00bc065801700063e743d18ad10add005e003802f01961dbc1cc8f28800f001c0168031002e00d418e8006803f4054202897e802f005c514870d000d005e0188007006a3b940a88042800f00c4003870f1ce2005c0b18a28802f005c003803101ee)) (q (ReplayFast.packedGroup 4 0x26001800b145220cc004400f800600360038f3e800b008c1ce4003800a000c0a1800c800700340028003130228e400a833f006a0d6c00789ef173a00cc5154003800a005401a800313060d6c011804a8007005401a8011000625c400b800d008616fc003897d03be001401a833f12ee1bc400c88e512de1b940e2813d0b46038416b8b7b0bd61d94646839308de25ec1638012803325dc006804303be001c42f8005006a0cfc00c896b15e23acc08e833104923ad480e846509a6168200cc005001a0cfc01a8019000e1d4c22085f50be6104c28983431bed0066265841309b615245974017800a008c4b5800712fa217c4bb83b702ae2dea001c015006a0044006800506b6008c00184610066189c1a34003800a0c8400180928023005419f8035001f001400681af08290036002800d006a003a006c00d130200444a3800506ba003a008c005000e00345188a0d1302224c2068111002227742d4801708fa0fcc0c489ef0c2638245808cab16ce03840c985011d8e26cc5638050802f00345068007146200444ee86cf171e0444002840d005e2ba444e801713de3ca45b38ad3160206541774017800e02443d18f66802300344c080050a060052006c00d006a0052006c00d09d60014595835b001d0036006801112e225d40038ad1005d) (q (ReplayFast.packedGroup 3 0x9c4308862712ee132c486896b12f636cc1374005801602fc0028007145e28d400189c7001b295c50b40058006002c00280be801700340038e690013000c002c1630001000e0038003001200d4005800f000a2cac4b182ad003d0016001800f001200d44bf8a350022007c00289628023001c0048035001e002c19f800303be00447b58331023a3acc5788eb50492407423184d3091500460018a35001e002401a800512fd003e0058009006a000c0078b831451002e001800b03fa000c01280030016002401a8011003e258c1a78a288023002c0038009006a000c04887a31ed5002e0018a0b146a003c23e80070051) (ReplayFast.packedGroup 1 0xe00045178a350006271c006897e800300140038003001226040f8896d12fa260c000833f006a01d463981c3021e02444b789710b46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312411 : (runProg 6 (evenMask 217) (s2312411,get4 s2312411 0) p2312411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h42 h53 h58 h59 h61 h64 h106 h119 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312411 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4139,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1576,(R u106 Z2356 106)⟩,⟨⟨(R u7 Z292 7),(R Z3926 u114 114),(R u7 Z292 7),(R u7 Z292 7)⟩,Z1037,Z1775,(R u57 Z2490 57)⟩,⟨⟨Z513,Z3992,Z513,Z513⟩,(R u57 Z1223 57),(R u70 Z1938 70),(R Z2777 u53 53)⟩,⟨⟨(R u70 Z667 70),(R (R Z4061 u90 90) u126 126),(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1454 u61 61) u157 157),Z2188,Z3300⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,(R Z4155 u124 124),Z898,Z898⟩,Z1626,Z2390⟩,⟨⟨Z315,Z3942,Z315,Z315⟩,(R u6 Z1076 6),(R Z1820 u164 164),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R Z551 u140 140),(R Z4010 u124 124),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1322,(R u71 Z1993 71),(R u119 Z2844 119)⟩,⟨⟨(R u7 Z704 7),Z4078,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,Z2230,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z931,(R u1 Z1650 1),Z2415⟩,⟨⟨(R u1 Z383 1),Z3960,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z1846,Z2656⟩,⟨⟨Z580,(R Z4027 u53 53),Z580,Z580⟩,Z1376,Z2033,(R u119 Z2887 119)⟩,⟨⟨Z749,Z4096,Z749,Z749⟩,(R (R Z1533 u90 90) u126 126),(R u106 Z2264 106),Z3415⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3908 u90 90),(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z977 u148 148),(R u106 Z1721 106),Z2439⟩,⟨⟨Z474,(R Z3976 u126 126),Z474,Z474⟩,Z1178,Z1890,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z625,Z4044,Z625,Z625⟩,Z1393,(R u57 Z2080 57),Z3178⟩,⟨⟨Z786,Z4123,Z786,Z786⟩,Z1555,(R (R Z2323 u105 105) u125 125),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z4143,Z854,Z854⟩,Z1585,(R u106 Z2362 106)⟩,⟨⟨(R u7 Z297 7),(R Z3930 u53 53),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1045,Z1783,(R u57 Z2503 57)⟩,⟨⟨Z522,Z3998,Z522,Z522⟩,(R u57 Z1231 57),(R u70 Z1947 70),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u70 Z674 70),Z4065,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2195 u59 59) u171 171),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3706,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,(R (R Z4159 u53 53) u124 124),Z905,Z905⟩,Z1632,Z2395⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3946,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1091 70),(R Z1825 u164 164),(R u119 Z2627 119)⟩,⟨⟨Z556,Z4014,Z556,Z556⟩,Z1339,(R u119 (R u71 Z2000 71) 119),(R u119 Z2849 119)⟩,⟨⟨(R u71 Z720 71),(R Z4083 u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1496,Z2240,Z3375⟩⟩,⟨⟨⟨Z161,Z3896,Z161,Z161⟩,Z939,(R u1 Z1658 1),Z2420⟩,⟨⟨(R u65 Z396 65),Z3964,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),Z1850,Z2660⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,Z1380,Z2042,(R u119 Z2893 119)⟩,⟨⟨Z758,(R Z4100 u126 126),Z758,Z758⟩,Z1538,Z2277,Z3443⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3912,(R u70 Z272 70),(R u70 Z272 70)⟩,Z992,Z1746,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z484,Z3980,Z484,Z484⟩,Z1187,(R Z1901 u69 69),Z2736⟩,⟨⟨(R u6 Z635 6),(R Z4048 u90 90),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1406,(R u122 (R u106 Z2155 106) 122),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨Z791,(R Z4127 u53 53),Z791,Z791⟩,Z1562,(R (R Z2328 u105 105) u125 125),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,(R Z4147 u114 114),Z863,Z863⟩,(R (R Z1609 u64 64) u160 160),Z2382⟩,⟨⟨(R u71 Z303 71),(R Z3934 u124 124),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1056 u69 69),Z1794,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z527,(R Z4002 u114 114),Z527,Z527⟩,Z1274,Z1952,(R u119 Z2835 119)⟩,⟨⟨Z686,(R Z4070 u114 114),Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3749,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,(R Z4163 u126 126),Z916,Z916⟩,Z1636,Z2401⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3950,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1100 70),Z1833,Z2648⟩,⟨⟨Z566,Z4018,Z566,Z566⟩,Z1354,Z2011,(R u119 Z2857 119)⟩,⟨⟨(R u71 Z727 71),(R Z4087 u124 124),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1502,(R u106 Z2250 106),Z3382⟩⟩,⟨⟨⟨Z187,Z3900,Z187,Z187⟩,Z950,(R u65 Z1679 65),Z2425⟩,⟨⟨Z421,Z3968,Z421,Z421⟩,(R u119 (R u71 Z1155 71) 119),(R (R Z1876 u5 5) u53 53),Z2665⟩,⟨⟨Z609,Z4035,Z609,Z609⟩,Z1385,Z2049,Z2897⟩,⟨⟨Z766,Z4105,Z766,Z766⟩,Z1543,(R (R Z2297 u61 61) u173 173),Z3470⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3916,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1000,Z1752,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z493,(R Z3984 u90 90),Z493,Z493⟩,Z1198,(R u6 Z1915 6),Z2764⟩,⟨⟨(R u6 Z644 6),(R Z4053 u90 90),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1423 u90 90) u124 124),(R u106 Z2161 106),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z800 1),Z4131,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1566,Z2333,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,(R (R Z4151 u114 114) u126 126),Z872,Z872⟩,Z1619,Z2386⟩,⟨⟨(R u71 Z311 71),Z3938,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1069 6),Z1800,Z2594⟩,⟨⟨Z532,(R Z4006 u53 53),Z532,Z532⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1967 7),(R u119 Z2839 119)⟩,⟨⟨(R u7 Z697 7),(R Z4074 u124 124),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,(R (R Z2222 u105 105) u123 123),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3811,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,(R Z4167 u126 126),Z925,Z925⟩,Z1640,Z2411⟩,⟨⟨(R u1 Z376 1),Z3954,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1110,Z1839,Z2652⟩,⟨⟨Z576,Z4023,Z576,Z576⟩,(R (R Z1372 u89 89) u123 123),Z2022,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨Z735,Z4092,Z735,Z735⟩,(R Z1528 u90 90),Z2256,Z3388⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3904,(R u6 Z255 6),(R u6 Z255 6)⟩,Z958,Z1699,Z2433⟩,⟨⟨(R Z443 u42 42),Z3972,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1170,Z1883,Z2680⟩,⟨⟨Z616,Z4040,Z616,Z616⟩,Z1389,Z2061,(R u57 Z2926 57)⟩,⟨⟨Z775,Z4109,Z775,Z775⟩,Z1549,(R (R Z2302 u61 61) u173 173),Z3489⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3922,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1027 u5 5) u53 53),Z1763,Z2484⟩,⟨⟨Z504,Z3988,Z504,Z504⟩,Z1207,(R u6 Z1923 6),Z2768⟩,⟨⟨(R u6 Z651 6),(R Z4057 u90 90),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1434,Z2170,(R u119 Z3257 119)⟩,⟨⟨(R Z814 u145 145),(R Z4135 u53 53),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1571,Z2345,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3610,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,(R Z4140 u114 114),Z845,Z845⟩,Z1578,Z2357⟩,⟨⟨(R u7 Z294 7),Z3927,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1039,Z1777,(R u57 Z2496 57)⟩,⟨⟨Z516,Z3995,Z516,Z516⟩,(R u57 Z1225 57),(R u70 Z1940 70),Z2782⟩,⟨⟨(R u70 Z668 70),(R Z4062 u90 90),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R (R Z2191 u59 59) u171 171),Z3310⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨Z900,(R Z4156 u126 126),Z900,Z900⟩,Z1628,Z2392⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3943,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1077 6),(R Z1821 u164 164),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z552 u140 140),(R Z4011 u126 126),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1327,(R u119 (R u71 Z1994 71) 119),(R u119 Z2845 119)⟩,⟨⟨(R u7 Z706 7),Z4080,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1492,Z2231,Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z933,(R u1 Z1653 1),Z2416⟩,⟨⟨(R u1 Z385 1),Z3961,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1142 71),Z1847,Z2657⟩,⟨⟨Z586,Z4028,Z586,Z586⟩,Z1377,Z2034,(R u119 Z2888 119)⟩,⟨⟨Z751,(R Z4097 u53 53),Z751,Z751⟩,Z1534,Z2267,Z3417⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3909,(R u6 Z263 6),(R u6 Z263 6)⟩,Z979,(R u106 Z1724 106),Z2444⟩,⟨⟨Z477,Z3977,Z477,Z477⟩,Z1181,Z1892,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R Z627 u69 69),(R Z4045 u124 124),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,(R u57 Z2081 57),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z787,Z4124,Z787,Z787⟩,Z1558,(R Z2324 u105 105),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,(R Z4144 u124 124),Z856,Z856⟩,Z1586,(R u106 Z2366 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3931,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1048,Z1784,Z2542⟩,⟨⟨Z524,Z3999,Z524,Z524⟩,(R u57 Z1232 57),(R u70 Z1949 70),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u70 Z676 70),Z4067,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2196 u59 59) u171 171),Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3742,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,(R (R Z4160 u53 53) u126 126),Z907,Z907⟩,Z1633,Z2396⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3947 u90 90),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1095 70),Z1826,(R u119 Z2639 119)⟩,⟨⟨Z559,Z4015,Z559,Z559⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2002 71),(R u119 Z2850 119)⟩,⟨⟨(R u71 Z721 71),Z4084,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1497,Z2241,Z3376⟩⟩,⟨⟨⟨Z162,Z3897,Z162,Z162⟩,Z942,(R Z1661 u161 161),Z2421⟩,⟨⟨(R u65 Z399 65),(R Z3965 u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),Z1851,Z2661⟩,⟨⟨(R Z601 u5 5),(R Z4032 u90 90),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1381,Z2043,(R u119 Z2894 119)⟩,⟨⟨Z760,Z4101,Z760,Z760⟩,Z1539,Z2280,Z3445⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3913,(R u70 Z273 70),(R u70 Z273 70)⟩,Z995,Z1748,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z486,Z3981,Z486,Z486⟩,Z1190,(R Z1902 u69 69),(R u119 Z2742 119)⟩,⟨⟨(R u6 Z638 6),(R Z4049 u90 90),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1407,(R u106 Z2156 106),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z792,Z4128,Z792,Z792⟩,Z1563,Z2329,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,(R (R Z4148 u53 53) u114 114),Z866,Z866⟩,(R (R Z1610 u64 64) u160 160),Z2383⟩,⟨⟨(R u71 Z308 71),(R Z3935 u126 126),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1057,Z1795,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1280,Z1958,(R u119 Z2836 119)⟩,⟨⟨(R u7 Z691 7),Z4071,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R (R Z2219 u105 105) u123 123),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3756,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4164,Z919,Z919⟩,Z1637,Z2404⟩,⟨⟨Z368,Z3951,Z368,Z368⟩,(R u70 Z1102 70),Z1835,Z2649⟩,⟨⟨Z567,Z4019,Z567,Z567⟩,Z1365,Z2016,(R u119 Z2858 119)⟩,⟨⟨(R u71 Z729 71),(R Z4088 u126 126),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1505,(R u106 Z2251 106),Z3384⟩⟩,⟨⟨⟨Z188,Z3901,Z188,Z188⟩,Z951,(R (R Z1687 u105 105) u113 113),Z2427⟩,⟨⟨Z424,(R Z3969 u53 53),Z424,Z424⟩,(R u119 (R u71 Z1156 71) 119),Z1879,Z2666⟩,⟨⟨Z610,Z4036,Z610,Z610⟩,Z1386,Z2051,Z2902⟩,⟨⟨Z768,(R Z4106 u114 114),Z768,Z768⟩,Z1544,(R (R Z2299 u61 61) u173 173),Z3471⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3919,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1001,Z1754,Z2467⟩,⟨⟨Z500,Z3985,Z500,Z500⟩,Z1200,(R u6 Z1918 6),Z2765⟩,⟨⟨(R u6 Z647 6),(R Z4054 u90 90),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1424 u90 90) u124 124),(R u122 (R u106 Z2162 106) 122),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z802 1),Z4132,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1567,Z2337,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z895 u90 90) u114 114),(R Z4152 u114 114),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1620,Z2387⟩,⟨⟨(R u71 Z312 71),Z3939,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),Z1803,Z2598⟩,⟨⟨Z538,Z4007,Z538,Z538⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1976 7),(R u119 Z2840 119)⟩,⟨⟨(R u7 Z700 7),(R Z4075 u126 126),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,Z2223,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3816,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,(R u1 Z1644 1),Z2412⟩,⟨⟨(R u1 Z377 1),Z3955,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1116 7),Z1841,Z2653⟩,⟨⟨Z577,Z4024,Z577,Z577⟩,(R Z1373 u123 123),Z2023,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z739,Z4093,Z739,Z739⟩,(R (R Z1529 u90 90) u126 126),Z2258,Z3390⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3905,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z973 u148 148),Z1705,Z2434⟩,⟨⟨(R u106 Z451 106),(R Z3973 u124 124),(R u106 Z451 106),(R u106 Z451 106)⟩,Z1172,Z1884,Z2683⟩,⟨⟨Z618,(R Z4041 u114 114),Z618,Z618⟩,Z1390,Z2063,(R u57 Z2927 57)⟩,⟨⟨Z777,(R Z4110 u124 124),Z777,Z777⟩,Z1550,Z2306,Z3491⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3923,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1028 u5 5) u53 53),Z1768,Z2485⟩,⟨⟨Z506,Z3989,Z506,Z506⟩,Z1212,(R u6 Z1924 6),Z2770⟩,⟨⟨(R u6 Z653 6),(R (R Z4058 u53 53) u90 90),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1450 u61 61) u157 157),Z2179,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4136,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,(R Z2351 u42 42),Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3611,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4141,Z847,Z847⟩,Z1579,Z2359⟩,⟨⟨(R u7 Z295 7),Z3928,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1041,Z1778,(R u57 Z2497 57)⟩,⟨⟨Z519,Z3996,Z519,Z519⟩,(R u57 Z1226 57),(R u70 Z1944 70),Z2783⟩,⟨⟨(R u70 Z670 70),Z4063,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,(R (R Z2193 u59 59) u171 171),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3697,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z4157,Z902,Z902⟩,Z1629,Z2393⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3944,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1086 70),(R Z1823 u164 164),(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨(R Z553 u140 140),(R Z4012 u126 126),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1328,(R u71 Z1997 71),(R u119 Z2846 119)⟩,⟨⟨(R u71 Z714 71),Z4081,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,Z2232,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z935,(R u1 Z1655 1),Z2418⟩,⟨⟨(R u1 Z386 1),Z3962,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),Z1848,Z2658⟩,⟨⟨Z590,(R Z4029 u124 124),Z590,Z590⟩,Z1378,Z2035,(R u119 Z2890 119)⟩,⟨⟨Z752,Z4098,Z752,Z752⟩,Z1535,(R Z2274 u124 124),Z3427⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3910,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z984,(R u106 Z1730 106),Z2446⟩,⟨⟨Z480,Z3978,Z480,Z480⟩,Z1184,Z1895,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R Z628 u69 69),(R Z4046 u126 126),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u57 Z2083 57),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z789,(R Z4125 u114 114),Z789,Z789⟩,Z1559,(R (R Z2325 u105 105) u125 125),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,(R Z4145 u126 126),Z858,Z858⟩,Z1587,(R u106 Z2368 106)⟩,⟨⟨(R u71 Z301 71),Z3932,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1051 u69 69),Z1786,Z2548⟩,⟨⟨Z525,Z4000,Z525,Z525⟩,(R u57 Z1235 57),(R u70 Z1950 70),(R u119 Z2833 119)⟩,⟨⟨(R u70 Z679 70),Z4068,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2203,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3743,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,(R Z4161 u53 53),Z911,Z911⟩,Z1634,Z2398⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3948 u90 90),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1097 70),Z1828,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z560,(R Z4016 u90 90),Z560,Z560⟩,(R (R Z1345 u59 59) u155 155),(R u119 (R u71 Z2003 71) 119),(R u119 Z2855 119)⟩,⟨⟨(R u71 Z723 71),(R Z4085 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,Z2242,Z3378⟩⟩,⟨⟨⟨Z163,Z3898,Z163,Z163⟩,Z947,(R u65 Z1670 65),Z2422⟩,⟨⟨(R u65 Z405 65),(R Z3966 u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u119 (R u71 Z1152 71) 119),Z1863,Z2662⟩,⟨⟨(R Z602 u5 5),Z4033,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1382,Z2045,(R u119 Z2895 119)⟩,⟨⟨Z761,Z4103,Z761,Z761⟩,Z1540,Z2283,Z3446⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3914,(R u70 Z274 70),(R u70 Z274 70)⟩,Z998,Z1749,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z487,Z3982,Z487,Z487⟩,Z1194,Z1905,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),(R Z4050 u90 90),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1409,(R u122 (R u106 Z2157 106) 122),Z3211⟩,⟨⟨(R u1 Z795 1),(R Z4129 u124 124),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1564,Z2331,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R Z4149 u114 114),Z868,Z868⟩,(R (R Z1612 u64 64) u160 160),Z2384⟩,⟨⟨(R u71 Z309 71),(R Z3936 u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1063 6),Z1798,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z529,Z4004,Z529,Z529⟩,Z1286,(R u7 Z1962 7),(R u119 Z2837 119)⟩,⟨⟨(R u7 Z694 7),(R Z4072 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1482,(R (R Z2220 u105 105) u123 123),Z3323⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨Z921,(R (R Z4165 u124 124) u126 126),Z921,Z921⟩,Z1638,Z2409⟩,⟨⟨(R u1 Z370 1),Z3952,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1103 70),Z1837,Z2650⟩,⟨⟨Z574,Z4020,Z574,Z574⟩,(R (R Z1370 u89 89) u123 123),Z2017,Z2859⟩,⟨⟨(R u71 Z730 71),Z4089,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1509,(R u106 Z2253 106),Z3385⟩⟩,⟨⟨⟨Z189,Z3902,Z189,Z189⟩,Z952,Z1693,Z2430⟩,⟨⟨Z427,(R Z3970 u53 53),Z427,Z427⟩,Z1163,Z1880,Z2667⟩,⟨⟨Z612,Z4038,Z612,Z612⟩,Z1387,Z2054,Z2903⟩,⟨⟨Z771,Z4107,Z771,Z771⟩,Z1546,(R (R Z2300 u61 61) u173 173),Z3472⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3920,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1002,Z1758,Z2482⟩,⟨⟨Z501,Z3986,Z501,Z501⟩,Z1202,(R u6 Z1920 6),Z2766⟩,⟨⟨(R u6 Z648 6),(R Z4055 u90 90),(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1427 u90 90) u124 124),(R u122 (R u106 Z2163 106) 122),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191)⟩,⟨⟨(R u1 Z804 1),(R Z4133 u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1569,Z2339,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z896 u90 90) u114 114),(R Z4153 u53 53),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1622,Z2388⟩,⟨⟨(R u71 Z313 71),Z3940,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),Z1806,Z2610⟩,⟨⟨Z543,Z4008,Z543,Z543⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1988 71),(R u119 Z2841 119)⟩,⟨⟨(R u7 Z701 7),Z4076,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2228,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3817,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z928,(R u1 Z1647 1),Z2413⟩,⟨⟨(R u1 Z379 1),Z3956,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),Z1842,Z2654⟩,⟨⟨Z578,(R Z4025 u114 114),Z578,Z578⟩,(R (R Z1374 u89 89) u123 123),Z2025,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z745,Z4094,Z745,Z745⟩,(R (R Z1530 u90 90) u126 126),(R u106 Z2260 106),Z3412⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3906,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z975 u148 148),(R Z1715 u42 42),Z2435⟩,⟨⟨(R u106 Z460 106),(R Z3974 u124 124),(R u106 Z460 106),(R u106 Z460 106)⟩,Z1174,Z1886,Z2692⟩,⟨⟨Z619,Z4042,Z619,Z619⟩,Z1391,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z781,(R Z4111 u126 126),Z781,Z781⟩,Z1552,Z2311,Z3495⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3924,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1034,Z1773,Z2486⟩,⟨⟨Z507,Z3990,Z507,Z507⟩,Z1213,(R u6 Z1925 6),Z2771⟩,⟨⟨(R u70 Z661 70),(R Z4059 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1451 u61 61) u157 157),Z2181,Z3298⟩,⟨⟨(R u65 Z824 65),(R Z4137 u124 124),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1573,(R Z2354 u42 42),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,(R Z4142 u53 53),Z849,Z849⟩,Z1584,(R u106 Z2360 106)⟩,⟨⟨(R u7 Z296 7),(R Z3929 u53 53),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1043,Z1780,(R u57 Z2502 57)⟩,⟨⟨Z521,Z3997,Z521,Z521⟩,(R u57 Z1229 57),(R u70 Z1946 70),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u70 Z673 70),Z4064,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,(R (R Z2194 u59 59) u171 171),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3703,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,(R Z4158 u53 53),Z903,Z903⟩,Z1631,Z2394⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3945,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1089 70),(R Z1824 u164 164),(R u119 Z2626 119)⟩,⟨⟨Z554,Z4013,Z554,Z554⟩,Z1333,(R u71 Z1999 71),(R u119 Z2847 119)⟩,⟨⟨(R u71 Z717 71),Z4082,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,Z2233,Z3373⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z937,(R u1 Z1656 1),Z2419⟩,⟨⟨(R Z391 u137 137),Z3963,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u119 (R u71 Z1146 71) 119),Z1849,Z2659⟩,⟨⟨Z596,(R Z4030 u126 126),Z596,Z596⟩,Z1379,Z2038,(R u119 Z2891 119)⟩,⟨⟨Z755,(R Z4099 u124 124),Z755,Z755⟩,Z1536,Z2276,Z3441⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3911,(R u70 Z271 70),(R u70 Z271 70)⟩,Z986,(R Z1742 u114 114),Z2450⟩,⟨⟨Z481,Z3979,Z481,Z481⟩,Z1186,(R Z1900 u69 69),(R u119 Z2729 119)⟩,⟨⟨Z633,Z4047,Z633,Z633⟩,Z1400,(R Z2086 u42 42),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z790,Z4126,Z790,Z790⟩,Z1561,(R (R Z2327 u105 105) u125 125),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z4146,Z860,Z860⟩,Z1590,(R Z2379 u126 126)⟩,⟨⟨(R u71 Z302 71),(R Z3933 u124 124),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1053 u69 69),Z1789,Z2560⟩,⟨⟨Z526,(R Z4001 u114 114),Z526,Z526⟩,Z1237,(R u70 Z1951 70),(R u119 Z2834 119)⟩,⟨⟨Z682,Z4069,Z682,Z682⟩,(R (R Z1479 u89 89) u125 125),Z2214,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3746,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,(R Z4162 u124 124),Z913,Z913⟩,Z1635,Z2399⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3949,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1099 70),Z1831,Z2647⟩,⟨⟨Z565,Z4017,Z565,Z565⟩,(R (R Z1346 u59 59) u155 155),(R u119 (R u71 Z2004 71) 119),(R u119 Z2856 119)⟩,⟨⟨(R u71 Z726 71),Z4086,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,Z2243,Z3380⟩⟩,⟨⟨⟨Z164,Z3899,Z164,Z164⟩,Z949,(R u65 Z1673 65),Z2424⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3967,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1153 71),(R (R Z1875 u5 5) u53 53),Z2664⟩,⟨⟨(R Z604 u5 5),Z4034,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1384,Z2048,Z2896⟩,⟨⟨Z763,Z4104,Z763,Z763⟩,Z1541,Z2289,Z3469⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3915,(R u70 Z275 70),(R u70 Z275 70)⟩,Z999,Z1751,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z490,(R Z3983 u90 90),Z490,Z490⟩,Z1196,(R u6 Z1912 6),Z2753⟩,⟨⟨(R u6 Z642 6),(R Z4051 u90 90),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1418,(R u122 (R u106 Z2160 106) 122),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z798 1),(R Z4130 u126 126),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1565,Z2332,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,(R (R Z4150 u114 114) u124 124),Z870,Z870⟩,(R (R Z1613 u64 64) u160 160),Z2385⟩,⟨⟨(R u71 Z310 71),Z3937,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1067 6),Z1799,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z530,(R Z4005 u53 53),Z530,Z530⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1965 7),(R u119 Z2838 119)⟩,⟨⟨(R u7 Z695 7),Z4073,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,(R Z2221 u123 123),Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3810,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R Z4166 u124 124),Z924,Z924⟩,Z1639,Z2410⟩,⟨⟨(R u1 Z373 1),Z3953,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1105,Z1838,Z2651⟩,⟨⟨Z575,Z4022,Z575,Z575⟩,(R (R Z1371 u89 89) u123 123),Z2019,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨(R u71 Z732 71),Z4090,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,Z2254,Z3386⟩⟩,⟨⟨⟨Z190,Z3903,Z190,Z190⟩,Z954,Z1696,Z2432⟩,⟨⟨Z433,Z3971,Z433,Z433⟩,Z1168,Z1881,Z2679⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,Z1388,Z2060,Z2911⟩,⟨⟨Z772,(R Z4108 u53 53),Z772,Z772⟩,Z1547,(R (R Z2301 u61 61) u173 173),Z3488⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3921,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1003,Z1760,Z2483⟩,⟨⟨Z503,Z3987,Z503,Z503⟩,Z1204,(R u6 Z1921 6),Z2767⟩,⟨⟨(R u6 Z650 6),(R (R Z4056 u90 90) u114 114),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R u106 (R Z2165 u105 105) 106),(R u119 Z3245 119)⟩,⟨⟨(R u1 Z806 1),Z4134,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1570,Z2343,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z897 u90 90) u114 114),Z4154,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1623,Z2389⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3941,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1074 6),Z1812,(R (R (R Z2615 u55 55) u59 59) u179 179)⟩,⟨⟨(R Z550 u140 140),(R Z4009 u124 124),(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1991 71),(R u119 Z2843 119)⟩,⟨⟨(R u7 Z703 7),Z4077,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2229,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z929,(R u1 Z1649 1),Z2414⟩,⟨⟨(R u1 Z382 1),Z3959,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1124 7),Z1844,Z2655⟩,⟨⟨Z579,Z4026,Z579,Z579⟩,Z1375,Z2028,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z746,(R Z4095 u114 114),Z746,Z746⟩,(R (R Z1532 u90 90) u126 126),(R u106 Z2262 106),Z3413⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3907 u90 90),(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z976 u148 148),(R Z1718 u42 42),Z2437⟩,⟨⟨(R Z468 u90 90),(R Z3975 u126 126),(R Z468 u90 90),(R Z468 u90 90)⟩,Z1176,Z1889,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z622,(R Z4043 u53 53),Z622,Z622⟩,Z1392,(R u57 Z2078 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z784,Z4112,Z784,Z784⟩,Z1553,Z2317,Z3500⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3925 u114 114),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1035,Z1774,Z2487⟩,⟨⟨Z510,Z3991,Z510,Z510⟩,(R u57 Z1220 57),(R u70 Z1935 70),(R Z2776 u53 53)⟩,⟨⟨(R u70 Z664 70),(R (R Z4060 u90 90) u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1453 u61 61) u157 157),Z2185,Z3299⟩,⟨⟨(R u65 Z830 65),(R Z4138 u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,(R Z2355 u42 42),Z3603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312411 ok2312411)
