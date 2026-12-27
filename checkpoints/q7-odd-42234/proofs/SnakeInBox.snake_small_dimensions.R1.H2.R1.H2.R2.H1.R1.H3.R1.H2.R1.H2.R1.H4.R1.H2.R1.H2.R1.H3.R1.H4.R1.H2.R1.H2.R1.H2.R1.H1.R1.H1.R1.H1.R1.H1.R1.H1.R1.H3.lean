import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3162439) (lf 17314627618) (lf 17314627618)) (lf 1482805) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 10805813403) (lf 3473785) (lf 10805813403) (lf 10805813403)) (lf 68723839311917) (lf 122610245066955) (lf 132507192107217)) (node (node (lf 1026919682362613922) (lf 125356808634426) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9445602264933595545760) (lf 53332690051153) (lf 1711436585126035516)) (node (node (lf 4094009381) (lf 136355146301546) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 9076870068535266394278) (lf 3482023))) (node (node (node (lf 13691617436) (lf 3539285) (lf 13691617436) (lf 13691617436)) (lf 1515577) (lf 132506252353741) (lf 9298240007368015970476)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 53332555767885) (lf 9445818464106941382832)) (node (node (lf 126455515504802) (lf 138551351017536) (lf 126455515504802) (lf 126455515504802)) (lf 1613893) (lf 8302034753247350751392) (lf 141304358953183)) (node (lf 3288719399) (lf 8560262142083443753096) (lf 132506789388489) (lf 3244303))) (node (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (lf 1116998273120764072) (lf 186922681532436) (lf 110621361574202983892762670)) (node (node (lf 2886000675) (lf 1474612) (lf 2886000675) (lf 2886000675)) (lf 140200686117039) (lf 139103322218709) (lf 25233924152)) (node (node (lf 101716705222821) (lf 128657088397396) (lf 101716705222821) (lf 101716705222821)) (lf 125908377215173) (lf 59930162274341) (lf 141304359002337)) (node (lf 16040583343) (lf 7315529805) (lf 13355938164705535279146) (lf 3227943))) (node (node (node (lf 120409073885339) (lf 3178861) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221098) (lf 123709622493385) (lf 140203773452463)) (node (node (lf 55528894308389) (lf 1638472) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421881) (lf 69825498701903) (lf 1121531562716496056)) (node (node (lf 129204361732267) (lf 131956428636256) (lf 129204361732267) (lf 129204361732267)) (lf 113812943986883) (lf 1062977070777794724) (lf 141303419248833)) (node (lf 132504104607919) (lf 5436465223) (lf 62129722712141) (lf 3506485)))) (node (node (node (node (lf 13020446866) (lf 3424585) (lf 13020446866) (lf 13020446866)) (lf 1387139475112755220) (lf 53331750395977) (lf 139104127639757)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 999920078253867210) (lf 132507191877809)) (node (node (lf 56627600613411) (lf 136351925076026) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 1585320401457348688) (lf 139104127525053)) (node (node (lf 11611234469) (lf 138554572243056) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 9076870067985174806694) (lf 3178761))) (node (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (lf 3825639465) (lf 1080987069898670284) (lf 62129856929895)) (node (node (lf 53330676293661) (lf 105564391079976) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 105181121531399715726917660) (lf 2023603)) (node (node (lf 10920724719606218145828) (lf 123158724870216) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042054213) (lf 9445746396616225063072) (lf 141304358756543)) (node (lf 4228243495) (lf 120410282221763) (lf 128108474212521) (lf 3424537))) (node (node (node (lf 116558702747794) (lf 3424613) (lf 116558702747794) (lf 116558702747794)) (lf 1531963) (lf 121510599237829) (lf 132507192090799)) (node (node (lf 15235063971) (lf 116560312827956) (lf 15235063971) (lf 15235063971)) (lf 864796144299262110) (lf 139103053717709) (lf 141303956300009)) (node (node (lf 128105521225897) (lf 139652204838996) (lf 128105521225897) (lf 128105521225897)) (lf 1026937276696404162) (lf 1603340847750348836) (lf 141304358969537)) (node (lf 62126769446959) (lf 14027432139) (lf 130307900137643) (lf 3522857))) (node (node (node (lf 120409073868947) (lf 3342703) (lf 120409073868947) (lf 120409073868947)) (lf 855786745484361882) (lf 123159866671304) (lf 9372026984762365821102)) (node (node (lf 95119098552483) (lf 1867876) (lf 95119098552483) (lf 95119098552483)) (lf 106115691389089) (lf 123710025195727) (lf 1024091)) (node (node (lf 102816082649251) (lf 126459138850916) (lf 102816082649251) (lf 102816082649251)) (lf 113263121064130) (lf 196819964190758) (lf 9482770506746634698944)) (node (lf 132504104607913) (lf 7449731143) (lf 59930565189677) (lf 3277119)))) (node (node (node (node (lf 1376393) (lf 3342667) (lf 1376393) (lf 1376393)) (lf 103916265447589) (lf 12396644407632502292552) (lf 132507057823917)) (node (node (lf 14832345237) (lf 3391869) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 999919527894007962) (lf 141303419347121)) (node (node (lf 1324114368627269666) (lf 116561118134336) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13624713411) (lf 141302345490653) (lf 1153060608667254972)) (node (node (lf 12685025453) (lf 139654889193596) (lf 12685025453) (lf 12685025453)) (lf 128106595131529) (lf 128108608659625) (lf 3178765))) (node (node (node (lf 12013756563) (lf 3195229) (lf 12013756563) (lf 12013756563)) (lf 66524816023593) (lf 14295916739) (lf 69826572574823)) (node (node (lf 105563922088092) (lf 123156577386536) (lf 105563922088092) (lf 105563922088092)) (lf 1564735) (lf 139103322218715) (lf 135255098540210)) (node (node (lf 97318121824421) (lf 131954818023496) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 15369789603) (lf 140203773386943)) (node (lf 11879702695) (lf 129207314800843) (lf 136904835670185) (lf 3277083))) (node (node (node (lf 270345) (lf 3359079) (lf 270345) (lf 270345)) (lf 105016045559979) (lf 990910679573217476) (lf 140203907735759)) (node (node (lf 15235113123) (lf 126455917625396) (lf 15235113123) (lf 15235113123)) (lf 1144019871287591070) (lf 9298167940976811344028) (lf 136905775325369)) (node (node (lf 8560081976655523119240) (lf 128657491050586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4899528771) (lf 130307497681093) (lf 141304224751857)) (node (lf 62126769446953) (lf 14027432133) (lf 1071986469458690250) (lf 3309867))) (node (node (node (lf 1286173) (lf 3457393) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 1794139) (lf 62129856946225)) (node (node (lf 125905692565667) (lf 2031736) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744801) (lf 140202833862815) (lf 1040443)) (node (node (lf 837765199746654370) (lf 138553766936676) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 135805726957799) (lf 3187075)) (node (lf 1080969475564880040) (lf 14966989007) (lf 68726792429645) (lf 3473729)))) (node (node (node (node (lf 147339658756124) (lf 3391829) (lf 147339658756124) (lf 147339658756124)) (lf 846777897163571348) (lf 132505178595529) (lf 139104127590573)) (node (node (lf 12819112095) (lf 3506557) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 68725987057755) (lf 9445818464107210014928)) (node (node (lf 127005338427555) (lf 126456722931776) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 123710025113761) (lf 8523735103)) (node (lf 15906349229) (lf 7969930299079227113608) (lf 136904835915977) (lf 3293453))) (node (node (node (lf 3557007381) (lf 3408225) (lf 3557007381) (lf 3557007381)) (lf 136902151184565) (lf 1744981) (lf 69826572574767)) (node (node (lf 123158188531868) (lf 131952670539816) (lf 123158188531868) (lf 123158188531868)) (lf 1432213954964701230) (lf 121510733455517) (lf 139654621749478)) (node (node (lf 101716705222823) (lf 119860995244116) (lf 101716705222823) (lf 101716705222823)) (lf 125907840311491) (lf 15772442819) (lf 1153061708313116862)) (node (lf 12819226795) (lf 1679437) (lf 9150634525732254580904) (lf 3309861))) (node (node (node (lf 87421711769747) (lf 3506535) (lf 87421711769747) (lf 87421711769747)) (lf 105015911276715) (lf 990909030104334484) (lf 131407411994799)) (node (node (lf 55528088969251) (lf 138550545711156) (lf 55528088969251) (lf 55528088969251)) (lf 11806208975238779568176) (lf 6510338139) (lf 136904835801273)) (node (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (lf 5302181955) (lf 1062977070778040516) (lf 141304224686273)) (node (lf 106114751783085) (lf 15906480325) (lf 1071985919098699946) (lf 3375413))) (node (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 122610379350171) (lf 1657386792662171696)) (node (node (lf 125906229469349) (lf 109963645616186) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728433) (lf 1008928926708908190) (lf 13946306041454304903226)) (node (node (lf 1053944579064422562) (lf 136354877866086) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477220814650114056) (lf 128108608413863) (lf 3326211)) (node (lf 12148170899) (lf 16040714443) (lf 110016824868412175078228012) (lf 3178821))))) (node (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (lf 33538661720085) (lf 1712209) (lf 139104127639781)) (node (node (lf 10537361557) (lf 3506553) (lf 10537361557) (lf 10537361557)) (lf 95509714830349899919622172) (lf 122610245066907) (lf 132507192107185)) (node (node (lf 1026919682631049378) (lf 126456320278586) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9445602264933595480224) (lf 53332690051105) (lf 141304224653533)) (node (node (lf 7315234853) (lf 138554169589866) (lf 7315234853) (lf 7315234853)) (lf 119311039013063) (lf 8781695141208057757862) (lf 3514795))) (node (node (node (lf 18120032302) (lf 3359063) (lf 18120032302) (lf 18120032302)) (lf 35737953542185) (lf 132506252353737) (lf 9298226494919463764140)) (node (node (lf 999903581619609754) (lf 98967321215016) (lf 999903581619609754) (lf 999903581619609754)) (lf 139100905971885) (lf 68725987057749) (lf 9445818463007429755056)) (node (node (lf 1384489) (lf 139650862661696) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 9445746397716005191840) (lf 141304358953151)) (node (lf 4228259887) (lf 1663051) (lf 132506789388457) (lf 3260687))) (node (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (lf 136352328261812) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 123709890928797) (lf 25233924152)) (node (node (lf 128104984289445) (lf 131955623329876) (lf 128104984289445) (lf 128104984289445)) (lf 125908377247941) (lf 195720318328900) (lf 141304359002305)) (node (lf 8781505959783715651750) (lf 6241755205) (lf 131407546245323) (lf 3309863))) (node (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844221082) (lf 136904298930389) (lf 9372026984762366017742)) (node (node (lf 55528894341157) (lf 1736788) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 6376087631) (lf 1153058409375531192)) (node (node (lf 102815948431523) (lf 136354475212896) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 1892455) (lf 9482770506747171700960)) (node (lf 106114751766697) (lf 6376005711) (lf 62129722712109) (lf 3522869)))) (node (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (lf 11363464596172608667668) (lf 62127843418185) (lf 139104127639725)) (node (node (lf 12684894365) (lf 3195259) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 999920078253867162) (lf 141303419347177)) (node (node (lf 56628003282983) (lf 138550948364346) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 1585320401457348640) (lf 140754468831452)) (node (node (lf 12684992683) (lf 139654083887216) (lf 12684992683) (lf 12684992683)) (lf 114912455598217) (lf 132506789404901) (lf 3211529))) (node (node (node (lf 13825851550) (lf 3490135) (lf 13825851550) (lf 13825851550)) (lf 66524279119913) (lf 1080987069898670280) (lf 69826572574827)) (node (node (lf 6510092321) (lf 109962437656616) (lf 6510092321) (lf 6510092321)) (lf 9298023808194401697948) (lf 105181121517887267174711324) (lf 1859795)) (node (node (lf 10920724715757726105608) (lf 125357748158536) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042086981) (lf 15504023779) (lf 140204310388959)) (node (lf 7449468967) (lf 129207314784459) (lf 136905372803273) (lf 3490073))) (node (node (node (lf 954862087519248530) (lf 3457381) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228341787) (lf 121510599237781) (lf 140203907735783)) (node (node (lf 11476983971) (lf 119858847760436) (lf 11476983971) (lf 11476983971)) (lf 1144019871287689390) (lf 139103053717661) (lf 141303956299961)) (node (node (lf 128105521160329) (lf 123159932829786) (lf 128105521160329) (lf 128105521160329)) (lf 1026937276964839618) (lf 1603340847750348836) (lf 141304358904033)) (node (lf 35737416605737) (lf 13758980293) (lf 131407411962059) (lf 3162411))) (node (node (node (lf 837756402579759250) (lf 3375473) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 136354476007636) (lf 9372026984762097385646)) (node (node (lf 99517145063587) (lf 1884262) (lf 99517145063587) (lf 99517145063587)) (lf 141300197744825) (lf 140202833862875) (lf 1024059)) (node (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 126457260597442) (lf 196819494158374) (lf 9482770504547611443392)) (node (lf 864788446912544936) (lf 7449862223) (lf 68727060930661) (lf 3350935)))) (node (node (node (node (lf 1638537) (lf 3178833) (lf 1638537) (lf 1638537)) (lf 103916265447573) (lf 12396716465226540220488) (lf 139104396091597)) (node (node (lf 14832607389) (lf 3416479) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 1810525) (lf 141303419314385)) (node (node (lf 96218610196643) (lf 119859653066816) (lf 96218610196643) (lf 96218610196643)) (lf 14161584323) (lf 123710025179345) (lf 139104060407996)) (node (lf 15906250925) (lf 128107668971721) (lf 136905372803303) (lf 3195149))) (node (node (node (lf 14161240211) (lf 3342685) (lf 14161240211) (lf 14161240211)) (lf 8120705081) (lf 14295916691) (lf 62129856897103)) (node (node (lf 123156108132508) (lf 125355600674856) (lf 123156108132508) (lf 123156108132508)) (lf 35738356244527) (lf 123709890977949) (lf 17114800375)) (node (node (lf 101716168335525) (lf 136352864600136) (lf 101716168335525) (lf 101716168335525)) (lf 117111478853827) (lf 15772475619) (lf 1153061708850118878)) (node (lf 12819243183) (lf 129207314768067) (lf 9150666052579048063176) (lf 3178789))) (node (node (node (lf 1261038684136964104) (lf 3408231) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 105016045559963) (lf 8117540287063797563540) (lf 140203907735727)) (node (node (lf 8338730055520019054755) (lf 128654940913716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1144019321196232862) (lf 9298167940976811278492) (lf 141303956185305)) (node (node (lf 8560118005452542083208) (lf 131956025983066) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5302198343) (lf 130307766132933) (lf 141304224751841)) (node (lf 11215908654132681343016) (lf 14832771277) (lf 1071986469458690218) (lf 3178801))) (node (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (lf 68723839311931) (lf 12765570287955624935450) (lf 62129856716849)) (node (node (lf 125906229436579) (lf 2064508) (lf 125906229436579) (lf 125906229436579)) (lf 106115557171377) (lf 140202699612367) (lf 876635)) (node (node (lf 1053937981860438178) (lf 139653278580836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453701) (lf 131407277777095) (lf 3195139)) (node (lf 1080969475564863656) (lf 16040730831) (lf 68726792429613) (lf 3506497)))) (node (node (node (node (lf 1417373) (lf 3424597) (lf 1417373) (lf 1417373)) (lf 828761849185206420) (lf 132506252353743) (lf 9298240007368016167116)) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 53332555816989) (lf 9445818464107210014896)) (node (node (lf 95668787273890) (lf 128655746220096) (lf 95668787273890) (lf 95668787273890)) (lf 14161633475) (lf 123709890961617) (lf 8523604031)) (node (lf 8707709976289488486564) (lf 8560226109437932765320) (lf 136904835915945) (lf 3326221))) (node (node (node (lf 5704687637) (lf 3440993) (lf 5704687637) (lf 5704687637)) (lf 136901614280873) (lf 51132995510293) (lf 69826438324327)) (node (node (lf 1335331) (lf 136350717116456) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 139103053766861) (lf 2039929)) (node (node (lf 128104984289447) (lf 123159530176596) (lf 128104984289447) (lf 128104984289447)) (lf 125908377182403) (lf 15772442787) (lf 1148553160883421374)) (node (lf 16040452267) (lf 5167996997) (lf 9150666052579047833768) (lf 3326245))) (node (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276699) (lf 990910679573102740) (lf 140203773485263)) (node (node (lf 55528894275619) (lf 139650057355316) (lf 55528894275619) (lf 55528894275619)) (lf 11806208975238779568160) (lf 69825498701915) (lf 1153058410315186392)) (node (node (lf 10994520702001000833058) (lf 125359358771296) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6912794691) (lf 1062977070778040484) (lf 141304224555201)) (node (lf 132503030849709) (lf 15906611405) (lf 1941613) (lf 3391797))) (node (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 35738221977645) (lf 121510733439179) (lf 1657386792661942320)) (node (node (lf 125906229502117) (lf 116560715481146) (lf 125906229502117) (lf 125906229502117)) (lf 141300197728417) (lf 1144037465621479582) (lf 2072701)) (node (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (lf 1477224663142154248) (lf 131407143526599) (lf 3350935)) (node (lf 12550824099) (lf 14966972615) (lf 132507057873125) (lf 3195205))))) (node (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (lf 1387141674337476644) (lf 53331750412361) (lf 130307900350669)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 95509714816837451367415836) (lf 122610245001371) (lf 141303419363561)) (node (node (lf 1026919682631073957) (lf 128655343566906) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9445602264933327044768) (lf 53332689952801) (lf 141304224653501)) (node (node (lf 7315365933) (lf 139653681234026) (lf 7315365933) (lf 7315365933)) (lf 128107668906183) (lf 9076843046387410583718) (lf 3547567))) (node (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (lf 4362543157) (lf 1008921229322191048) (lf 9298240007367613317292)) (node (node (lf 1318945) (lf 1376296) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 53332555767837) (lf 2023651)) (node (node (lf 26940786663461) (lf 116561655005256) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 9445746397716005126304) (lf 141304358887647)) (node (lf 7449485359) (lf 12175256455500821782594) (lf 136904835899593) (lf 3293455))) (node (node (node (lf 117110136348821) (lf 3375461) (lf 117110136348821) (lf 117110136348821)) (lf 136351858458792) (lf 119311307530389) (lf 140203907735787)) (node (node (lf 11476967587) (lf 105565196386356) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 139103322218701) (lf 25233924152)) (node (node (lf 101716168319113) (lf 136353669906516) (lf 101716168319113) (lf 101716168319113)) (lf 954875284611965122) (lf 195720318328868) (lf 141304358969585)) (node (lf 1450033) (lf 7315497029) (lf 131407546245291) (lf 3424553))) (node (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844155546) (lf 136903762026697) (lf 9372026984762366017710)) (node (node (lf 10773132750418941878306) (lf 1785946) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 141300197744829) (lf 8523604059) (lf 1040509)) (node (node (lf 129204227498147) (lf 138553498501216) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 61029808136231) (lf 9482770506747171700928)) (node (lf 132503030833321) (lf 6375989323) (lf 68726792478821) (lf 3391803)))) (node (node (node (node (lf 4899282953) (lf 3490121) (lf 4899282953) (lf 4899282953)) (lf 101716973740197) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 139101174472891) (lf 999920078253801626) (lf 132507057856721)) (node (node (lf 56628003266595) (lf 139650460008506) (lf 56628003266595) (lf 56628003266595)) (lf 5033730115) (lf 1585320401457250336) (lf 140754468831420)) (node (node (lf 15906218155) (lf 138555109113976) (lf 15906218155) (lf 15906218155)) (lf 128107668906181) (lf 136904835916005) (lf 3293449))) (node (node (node (lf 10403094675) (lf 3539287) (lf 10403094675) (lf 10403094675)) (lf 8120639541) (lf 1080987069898653896) (lf 62129856929871)) (node (node (lf 123708011454623) (lf 116559507521576) (lf 123708011454623) (lf 123708011454623)) (lf 9298010295745849426076) (lf 123709890978005) (lf 1859763)) (node (node (lf 10920724719606218145800) (lf 126457259802696) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11953868503918762827842) (lf 15772459235) (lf 140204310388927)) (node (lf 7449600047) (lf 120410416439491) (lf 136905372803241) (lf 3522841))) (node (node (node (lf 116560313417877) (lf 3506533) (lf 116560313417877) (lf 116560313417877)) (lf 11584834534455803985946) (lf 119311307415701) (lf 132507192058063)) (node (node (lf 12013854883) (lf 123157382692916) (lf 12013854883) (lf 12013854883)) (lf 1144019871287689374) (lf 9298167940976811344076) (lf 136905775456473)) (node (node (lf 6789194545579406164104) (lf 125358956118106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276964864197) (lf 130307766132963) (lf 141304358904001)) (node (lf 62125695672361) (lf 14832738507) (lf 131407411765419) (lf 3195179))) (node (node (node (lf 981871590655615122) (lf 3408241) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 136354006204616) (lf 1974385)) (node (node (lf 125905424130211) (lf 1917034) (lf 125905424130211) (lf 125905424130211)) (lf 106115691323553) (lf 123710025195679) (lf 1040491)) (node (node (lf 129205167055019) (lf 131956697071716) (lf 129205167055019) (lf 129205167055019)) (lf 126457663258823) (lf 1612349146650951718) (lf 9482761497348356702400)) (node (lf 1080961229026328744) (lf 14027448523) (lf 62129722662989) (lf 3408193)))) (node (node (node (node (lf 368669) (lf 3342673) (lf 368669) (lf 368669)) (lf 103915996881045) (lf 114912858317001) (lf 139104396091565)) (node (node (lf 8117414157133615939732) (lf 3441021) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 53332555817045) (lf 141303419314353)) (node (node (lf 127004935774371) (lf 123158187999296) (lf 127004935774371) (lf 127004935774371)) (lf 15235326147) (lf 141302345490649) (lf 2089087)) (node (lf 12684992677) (lf 119311039013001) (lf 132506789404873) (lf 3244301))) (node (node (node (lf 945853788618653843) (lf 3318163) (lf 945853788618653843) (lf 945853788618653843)) (lf 8120639529) (lf 14698569923) (lf 62129856897071)) (node (node (lf 1008911880453079196) (lf 126455112319016) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 69823350956091) (lf 121510733455565) (lf 16712130791)) (node (node (lf 92919941079177) (lf 138551887888456) (lf 92919941079177) (lf 92919941079177)) (lf 125907571876035) (lf 15504007363) (lf 1153061708850118846)) (node (lf 16040468655) (lf 981897982156300482) (lf 9150666052579048063144) (lf 3195173))) (node (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 103916399648923) (lf 990910679573217428) (lf 140203773485287)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 9298167940976408625308) (lf 141303956185273)) (node (node (lf 8560118009301034123400) (lf 136354072559706) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151028807) (lf 128108474179749) (lf 141304224751809)) (node (lf 11216124826914795126824) (lf 15906513101) (lf 1071986469458493610) (lf 3211569))) (node (node (node (lf 2214830101) (lf 3506545) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 122610379350227) (lf 62129722499121)) (node (node (lf 99517413531813) (lf 2080894) (lf 99517413531813) (lf 99517413531813)) (lf 106115557171361) (lf 140202699612319) (lf 876603)) (node (node (lf 1053944579064430763) (lf 128658296356966) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120437257) (lf 131407277777063) (lf 3219847)) (node (lf 12550840499) (lf 13893198023) (lf 110016382146554406048989228) (lf 3522881)))) (node (node (node (node (lf 1679517) (lf 3473749) (lf 1679517) (lf 1679517)) (lf 846776247694688404) (lf 123709085556937) (lf 9298240007368016167084)) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 68725718605909) (lf 8892402629997261095088)) (node (node (lf 126455112851618) (lf 131954281152576) (lf 126455112851618) (lf 126455112851618)) (lf 15235375299) (lf 141302345441489) (lf 1720444884026638398)) (node (lf 1433647) (lf 8560262138234951729288) (lf 128108608430249) (lf 3162383))) (node (node (node (lf 46732801187861) (lf 3473761) (lf 46732801187861) (lf 46732801187861)) (lf 136902151184553) (lf 186923151433796) (lf 69826438291535)) (node (node (lf 2617548835) (lf 138549740404776) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 139103053766813) (lf 3080313)) (node (node (lf 101716168335497) (lf 125358553464916) (lf 101716168335497) (lf 101716168335497)) (lf 117111747322053) (lf 8634112179769926238370) (lf 141304359002361)) (node (lf 12819226791) (lf 5436448837) (lf 9150666052578913616040) (lf 3162407))) (node (node (node (lf 120407194837147) (lf 3391851) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 778311) (lf 140203773485231)) (node (node (lf 29140078370853) (lf 1523770) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238511067168) (lf 6510338127) (lf 1153058410315186360)) (node (node (lf 10994736874783114616866) (lf 126458870415456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6912860231) (lf 1044961022799544484) (lf 141303956250817)) (node (lf 106114751783081) (lf 8707854109071898132676) (lf 62129722712165) (lf 3424565))) (node (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 35738221977629) (lf 121510733439131) (lf 1657386792527724592)) (node (node (lf 810742502202319010) (lf 119859250413626) (lf 810742502202319010) (lf 810742502202319010)) (lf 7121298999747529801888) (lf 1144037465621381278) (lf 8389501021)) (node (node (lf 3288703013) (lf 139653412798566) (lf 3288703013) (lf 3288703013)) (lf 1477224663142137864) (lf 135805726941383) (lf 3416479)) (node (lf 12550824083) (lf 16040714439) (lf 139104396091627) (lf 3293509))))) (node (node (node (node (node (lf 1597603) (lf 3408201) (lf 1597603) (lf 1597603)) (lf 1387141674337476628) (lf 62128917192783) (lf 130307900350637)) (node (node (lf 14832345243) (lf 3162491) (lf 14832345243) (lf 14832345243)) (lf 106115557187765) (lf 120410684874907) (lf 132507192074417)) (node (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (lf 9445602263833815416992) (lf 53332555735073) (lf 141304224522429)) (node (node (lf 11879686315) (lf 136355548954736) (lf 11879686315) (lf 11879686315)) (lf 119311039013061) (lf 9076870068535266164902) (lf 3383707))) (node (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (lf 66524816023605) (lf 1080978823360118984) (lf 1957999)) (node (node (lf 6509830173) (lf 102265856147496) (lf 6509830173) (lf 6509830173)) (lf 7084401006900703232156) (lf 68725718556701) (lf 2023635)) (node (node (lf 22542605918217) (lf 119860189937736) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 9445746397715736690848) (lf 141304358887615)) (node (lf 3154468903) (lf 120410416455883) (lf 136904835899561) (lf 3326223))) (node (node (node (lf 98966516703378) (lf 3391845) (lf 98966516703378) (lf 98966516703378)) (lf 136352328261800) (lf 121510330785941) (lf 132507192090831)) (node (node (lf 12013838499) (lf 109963242962996) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 139103322218653) (lf 25233924152)) (node (node (lf 128105521160357) (lf 138552693194836) (lf 128105521160357) (lf 128105521160357)) (lf 1026932878649893058) (lf 195719848296484) (lf 141304358969569)) (node (lf 62125695688745) (lf 7315628109) (lf 130307900334283) (lf 3457321))) (node (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (lf 846779546229620890) (lf 136904298930377) (lf 8855513644349823500462)) (node (node (lf 10773348923201055662114) (lf 1835104) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115691389105) (lf 8523604047) (lf 1024107)) (node (node (lf 129205167038635) (lf 139653010145376) (lf 129205167038635) (lf 129205167038635)) (lf 127007486173379) (lf 196819964190790) (lf 9482770506747171569856)) (node (lf 132504104607917) (lf 6375989319) (lf 59930565189709) (lf 3277117)))) (node (node (node (node (lf 145140367032329) (lf 3195211) (lf 145140367032329) (lf 145140367032329)) (lf 101716973740181) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 12684861589) (lf 3277179) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 990912328639266970) (lf 132507057856689)) (node (node (lf 1324083581899038754) (lf 109964048269376) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 13356277955) (lf 1585320401323032608) (lf 140754468700348)) (node (node (lf 11879686309) (lf 139654620758136) (lf 11879686309) (lf 11879686309)) (lf 119310502109321) (lf 128108608659657) (lf 3326217))) (node (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (lf 4362543145) (lf 14698586323) (lf 62129856929839)) (node (node (lf 123708011454621) (lf 119858042454056) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808193998979228) (lf 123709890977997) (lf 1728691)) (node (node (lf 10920724719606218129416) (lf 128656283091016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11953940561512800755778) (lf 15369789635) (lf 140204310257855)) (node (lf 11879702699) (lf 129206509461699) (lf 132506789159081) (lf 3244315))) (node (node (node (lf 270357) (lf 3539301) (lf 270357) (lf 270357)) (lf 105016045559987) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 15235080355) (lf 125356405981236) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751483038) (lf 8265136760400524181660) (lf 136905775456441)) (node (node (lf 8560118009301034123428) (lf 126458467762266) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 128108474425541) (lf 141304358772929)) (node (lf 62126769446957) (lf 15906480331) (lf 129207851638955) (lf 3244331))) (node (node (node (lf 981886983818403986) (lf 3441009) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026797) (lf 136354476007624) (lf 62129856946257)) (node (node (lf 99517413499043) (lf 1966192) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744817) (lf 140202833862863) (lf 1040475)) (node (node (lf 129205167022243) (lf 136354743648356) (lf 129205167022243) (lf 129205167022243)) (lf 126457663250626) (lf 128108608643239) (lf 3162371)) (node (lf 1080969475564880044) (lf 14027448519) (lf 62129722662957) (lf 3440961)))) (node (node (node (node (lf 630813) (lf 3375445) (lf 630813) (lf 630813)) (lf 846777897163571364) (lf 123709085573321) (lf 139104127590605)) (node (node (lf 10805829787) (lf 3473789) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 53332555817037) (lf 132506789224625)) (node (node (lf 127005338443943) (lf 125357211287616) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 123710025179297) (lf 8523735135)) (node (lf 15906218149) (lf 8560262142083443769540) (lf 132506789404841) (lf 3260685))) (node (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (lf 106115288703145) (lf 14698569875) (lf 69826572574799)) (node (node (lf 123158188531870) (lf 128654135607336) (lf 123158188531870) (lf 123158188531870)) (lf 69823350956079) (lf 139103053766869) (lf 17114783975)) (node (node (lf 128104447402149) (lf 139651399532616) (lf 128104447402149) (lf 128104447402149)) (lf 117111747289283) (lf 15504007331) (lf 1153061708849987774)) (node (lf 11745452199) (lf 1053955576194228418) (lf 8855486620552901755048) (lf 3227941))) (node (node (node (lf 155037179543579) (lf 3457383) (lf 155037179543579) (lf 155037179543579)) (lf 103916399583387) (lf 972894631594852500) (lf 131407411994831)) (node (node (lf 29139809902627) (lf 136351522422836) (lf 29139809902627) (lf 29139809902627)) (lf 35738356162593) (lf 1826911) (lf 141303956054201)) (node (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6912811079) (lf 130307497435301) (lf 141304224686305)) (node (lf 97318524526761) (lf 14832738501) (lf 1062978719843958954) (lf 3309873))) (node (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 122610379350219) (lf 1657386792662171728)) (node (node (lf 125905692598437) (lf 105565599039546) (lf 125905692598437) (lf 125905692598437)) (lf 141300197728441) (lf 1144037465621479630) (lf 745531)) (node (node (lf 1053944578930204834) (lf 131956831289446) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142154308) (lf 135805324288167) (lf 3227907)) (node (lf 12148170915) (lf 14966972619) (lf 110016824881924623630434348) (lf 3547567)))) (node (node (node (node (lf 1679533) (lf 3490133) (lf 1679533) (lf 1679533)) (lf 846777897163456660) (lf 132505178579145) (lf 8855504637150434525356)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 51133398294557) (lf 9445818464107209818288)) (node (node (lf 126455515512999) (lf 136352327729216) (lf 126455515512999) (lf 126455515512999)) (lf 8338874188302428700867) (lf 9445746397716005191888) (lf 141304358953199)) (node (lf 3288719403) (lf 8560262142083443769480) (lf 136905372803301) (lf 3211535))) (node (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (lf 105565532881064) (lf 186923151433748) (lf 69826438291503)) (node (node (lf 2885984291) (lf 139649252048936) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 123709890928845) (lf 25233924152)) (node (node (lf 128105521160359) (lf 126458065109076) (lf 128105521160359) (lf 128105521160359)) (lf 125907840344261) (lf 1876069) (lf 141304359002353)) (node (lf 16040452263) (lf 6241787981) (lf 1925227) (lf 3211559))) (node (node (node (lf 120407060603027) (lf 3441003) (lf 120407060603027) (lf 120407060603027)) (lf 102816351084699) (lf 22952001606) (lf 140203773452495)) (node (node (lf 55528357437477) (lf 1572928) (lf 55528357437477) (lf 55528357437477)) (lf 11806208974138999439392) (lf 8523620447) (lf 1153058410315055288)) (node (node (lf 102816082665643) (lf 128657893703776) (lf 102816082665643) (lf 102816082665643)) (lf 12027736546106405347394) (lf 1062975421309026468) (lf 141303956119745)) (node (lf 132503030849705) (lf 1695823) (lf 68727060930667) (lf 3473717))) (node (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 68723839311925) (lf 121510733373595) (lf 141303419363565)) (node (node (lf 1026915284316102818) (lf 123157785346106) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9445602264933595545776) (lf 1843297) (lf 8389500989)) (node (node (lf 7315267629) (lf 131957099724906) (lf 7315267629) (lf 7315267629)) (lf 119310502125765) (lf 9076870068535266394310) (lf 3449251)) (node (lf 837768498751226002) (lf 16040845519) (lf 132507057873101) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e428549fb86ae0ca422f89fb08792e0e119887d81561b04285877f8efe21f2573cae7087d2e06070854696ff07440964b7d8156142a5bdcae510f12a1621f8a8510312de60e8867896ef13ac2924b7589b214225b9c6270acd2dc625b848896df08ec36e47718ee21e740114b6d95ee15125b5c4b10e1d2da60558ada908f1b0443d877d108e15125b3c61f0e252d961db849096c71cfc3864b618e7e1c2a5afca5504151fd629e86b08f0b1e143fa4b5d876e123a44ec89d0f0e21142a249a9935221225adc40f0ced2d66207867c96af18ec2b44b55846a1b1a5a9c7570e152d461908458969f176c38945e78bce2d36195854296971d443854b498e7a1c2a3bac5dd0a851dce3ba83250ee52d1e054879f8f3e008a4e3c019138e1ef25a2c18102fa0b7a5a1cad906ed2d061ab840f0cee21ac4ddc89f13752cfe01c8206967b00ec2204b3b8156143259cc44b04392cde08787bf0eea1dca59ac227166709b41024b318b3a15fa3c8c79100312cbe01d843e965b0ca42a14b2b845a1b02594c03b164f29dc2a14b2586ae117a591c783087d26f64de887896430ca42a1884b08790aae18883cb06950aa6155801b05512c7e217848a951f1d6458e8a7d0c262a3a58ec70f0e1a132c5574a7d854229f258dc3d507a2156258cc64f0232160258bcb17098a185c3854b17952a1c2c38684c714f92c5651683b496271ccc39b82c31485188e1ed8021098e188a588c3d706892c3e1eb834a961b193c3504b079606185c30c8b06961714ac2ae4b09960618543098b0793e20084582c2a10e1d2c0e385870d053e27c2580c229001a014a4f8c4bd13e12bfe14e821895fb0d942bf4afb8b2a160257cc2270d852bde50e86bc95eb228455586bc901721cc4054af389b2142a578ca7110f52bbe0ca802095db18c45704aeb8f0e208c22f4ae98c8a28da413c87f104d2b9e4fd845e95cb227c4114ae383a204ba3f4ca5110891e8e3d188670fd12b861ab856695bf14b43584add896e1c4a544c23715111e9e0fa8287042d1dee011877b0f4d19ce16e86730a192b6e207850c95b3214444f880495af1ab42e94ad580d21242569c819112620e2568c06904d12b3e3078020959b0a7438747c98f0a1f223e2c87f0f892b2e53b8a4c9593138438e4ac786821562557c613155d2b16318856695870d5c2b54ac18c6215a255fc65f0e652af65358836957706f4015477f8efe20ea55cc5930db52ade1a78566956b1f6c3f64ab384721b7a3edc8930fb52ac64498846955f185401047ab90821eaa556c33d08a12aae3bf887c955321f443f87ee954f16c45374aa581420b42551c1f504c52a862f58544953f0ecc2474a9d8526098a54dc2150abd2a66328841b0d3d1f1e1a180208f031e043e34a978762124254ac61900412a4e2cd823d0db92a463258734951f1324385489191262242546c2390db92a2e15f89b4951307a41834a7f885e29fa543ca5504092a163be8a8390f61b02540c3b3092129fe256848a8fc71e143f14a7d853e008253dc6c310f6224c3ed82088f071e0c40f4a798eaa1b7a53bc4411097212c439881c94eb21043f04a73900e29c6449881894df08ec3704a6d941a1f7a535c89f113929a62b38a6794a221e2532c87d10fe21ba3e0c8770f81298e3a1870a94c3163436d4a5f91060de4406c78310192976301870c94b7119436d4a5986ba117c1f5856694af1e84401c8771005138e271835d08bd29563618a1b94361f6a529c743053a1c32528c89f10a1293e1eb8020949b0ca42a34a4b843a292614d8299004128b61e68a2c948f15742ad83d90c220082522c55d0ab60f641a24a4387fa28e2520c66107fa00aa51fc16f0bb128f608a859b0b0928ee35a86b0947307040154a378d661d143994a3594461cea514c52f145128ce4fa8a3182d209a2517c3cf091d28b61e7870a94571abc12a848a945314c40044a2780ce00aa512c15f04c9288e16382c50055288629886b0943f194439f8732943b211c50dc89310f528664398856935f26bc0004a1781aa157a50ac0b90145284e13180a109152846034848a941f0fdc0154a0d8f02212a505c329087927ee4fd88229393036c4e44a0987b61742503c70d0e3e1ac2502c5c50e4a1c32501c4f5140313cc01549ff8d6e14cc35849fd8d4a17423b9c773000127ee3c3881693f3157c2ac85a701f927de01d82069393000407189c893eb10dc4f9c435001127c625d802093df0a5c4dc49ed852e27ae14a802093d3099c4f3c1fb13cb07f400449e38ba617640cc89e1879e00824efc06113712776359873d0e6d276e1d5802093b3197432d802a8f3f1e7c4ebc0190f271dd43c949d5837e00aa4e9c6290ad11dbe3b8876f0001274629c83b30bad273e29c89cd8a7600224e5c001139300643b789c791121e42409c001102622243b749c5804610444dfc9bf0f39270e359873d0e692706411878710f21af24dfc889102526f63c38357137721442b349b98c16182401049b7876213cc24449b583ea0a1c13149b3865224a21b0c36113630eb418f49af80461dcc446879e935b1e7c01149ab806e00d24d4c77f1129269e18a83110ba1269608a85849347237c4d0c2330d8126764ce8994933f089c46f499d932e03e44cdc8df133308c445249978442085c4cac8df044e23024c9c0830041) (ReplayFast.packedGroup 6 0x334e6698231044e228a669c8a904562312668c6bf199f229411588c0911309b44444ccd8de21bbc47e4ccb9996137c272894a9997259c26c8958999305842ea4cc782de1872662c40d080e1e7a661c6e711d933061c3838d0d3932fe022829b043108d611a88a4997b23b42f288e89977026c0594cb98c22008465bc3430abd32d60dd81bf01a532ce08c8588996305bc61f85d2995f30fc2e84cad80520fdc655c5d910ee05c2654c5950afd329e3758ca58dce2412651c3fb07ee0c7a650c3f10855327e1fd836e993b1ba43738950992f325c4c285e512e5326e37688ec9933027c0354c978a8625ca64ac5e50a85320e641897f0bca25b2640c52d147a32025eec40f17b9324e1ff866b004a13f227dc53b03ee1ac227bc4fb004e13da648c6850d161742647c6eb0dca2432646c4310a721ac2645c3330731322629a857e990f086410f81f701fd321611788a49907177c2f5896a990310bc296833b076611642e88877091e18144c94c7f88ae02442284c7d83f210cc3584a3d896a28f263dc6e90dd623f263cc1870ba5224e00181f9112531de2c08589070a16f2636c01d00d52c5e2e888770c4921060628840947b11dc25c88770041224e021888f843608640ca80fe911b10bc1d983ab08ee0d1c228488b88ca1664370488984460384102488787660c7a43bc5d1031a1762433c0ab045e0b7a420c18901f920d606f854490631d6c58b482f8d6a28f23f5c1af18d900663f5801880031fac00047bb8fd61eea3c7c7eb0f1d008e41a80228f1b20d43c6477990ce1de23bbc8770eed1ede43b87b68f3722343cd482b911a20c2407c88d101d1f3644687cc8f6b22343da479791121e5a3e5c8890f951ef644487bc8fef224c41747e591261f923d6c7f70f591e96420882a8df3223c37c479b91161be23cbc8870df1008e3d2802280331e6c00c47958f2a00623bcc797003100063bc80008eef1ddc0004a3f8a7628fa019c03100652e261168b8896cb10dc5b24b098eb22c22621c52d188531d63148ae095231adc54842cd8b1e0b3254ec1f515392c6629b8b1895271ad45494a3d8a6e28f2616c189185931ce3aa8c3098e308e43d34c21846e30825f8c3cb17e131be07580f502e531b60c381ee98d702ac11282da98d3024c26a8c67803e0aba632c3b10911318e1d885d698c30a345b54c5f88da147a62ec3b10ba1316e1ff83f10d41316634d83f30d45315e1d885330cae174262ac3b10801314e09a839a98a3041c1a78584989f1724247487f840a1f7643f87dc989b07f4131485d91262172625c0810601312635b8734988f1acc39a4c4582be070a621c6050ba20f2c2ac4c41813e098a61fc5ff0c02008261ec16704c130ee0c6817298730f5c2af4799803220d43cc4c37893224e261ac69b07aa1a82619c89110491e8e3d180228ffb20d43fe479383a600643c987d495af2b5c13047fb911a1fea618c28d0e1930be2ee8940809700b4041804a985b03140814c2b819a032c1304c2983120982613c6550e7530961e78620937f104c4df8022984705bc1304c2181f21e9a60fc097010202ca5ccca670d7921ae2d386dc90a321ac4284acf867e156230ec26904c202144f146118c222b3a30dc61b003e1872019c03317311e760e980230f3a1f4a400c8891001307615a88de9837007400d861e983310bc25b870f163e305e2448199010a28b40104c1589b2232a166c52b06ca1612165c2cd004a0b2a609c36907de0ff434e4c11837605ca607c4cb09920082606c4c5098e00820a2c147028a0e82605c4dd0a1a30261f0845e980f007400f82a6980b103c31485df0ced300e35f8a670ad5300610d8217011e01225ffc3d508492ff62d68b6e97f7194c5fcc2c50e692fde0ef86530d412fd62cf856094db03845368b968637122c246831b076d2fce042848e8f3b22243ce4a6d94da08125f8c311076d2fbe2b387e90a852fb60478aae97d71cec39982bf0ed92fa621e884b0a8d20664498819165d2f9e194837714e610f2027c04f0a152f962858be3809e10fa5edc73d17b52f8635987450db52f7e0e8867c97bb00341bd4b23964622625edc6b30e65206e43f881a97b3097c3584bd78caa1cca424c87f10911ea643f87a897ab1d2436f4bd3847e1b822e7c5cf0921202643f880897a3173c1344bcf806201aa5e6c0ab0a1d2ed639f864b17692f2e0ff86b08fe321c43f84ab98d6a2ae25e4c0ab05b521ce05582dc90e321cc4384bc786ae2f16207837697870c845e0c6bd177f2bc421e4bbd83f21ac25ddc5a1158d29d629580f90b22157240fc81f14ea081a5dcc5dd0a891e863d0802294d30d5c53486bc976f162c2ac4bb58d6e1cca5d9c6d906092ec61ab885788be20a443988570acd2ebe3068b62957b2af42854bad8efe1b1a41fc841107d2d96002806916c92eae35783b313a2097c2484ba98bd6150a5d3c72b0ba1227e572883690d7227c4354ba58cd617425d1c6290acd2e86158873496e70d3c5b94b9b806e2e6a5cfc2b10cf2189c39a4b9d808608725cdc32108ad2e665c286b0972f03842a24b958bb6150a5c9ca51102d295e52b802297232e343bf86bc971f00ec1044b8d881e14225c5c8a110ab21fc42a4b8980762a125c3c5330ba1208e1ab8787881e117c4118787106e14225c2c003000a14f23bec8190efa)) (q (ReplayFast.packedGroup 6 0x7441368d5b19aa252445f87551b21335645f875512461d444c581d104da33546adc7db0fda219a66ac8bf0eaa248c3a8898b044609b41038205006e03546ad8dc9096e33526e4ccff0d56156c2af85a50b1a0c8449b897d081e0d5c22f8da19b920dda6adc6031a8533fe0e8845910ce1fbc4048da096a31bc445f898f04562d444a48cff10f61f6c6ad89731bbb03845c74d91924609b46e74c398a5a30e46c84d5b8de226445a88d5a9bb7124c5c44dd9881a0f1433b4da38c5e26b26adc6f11ab53646296855f0ab61a142d089a70689356e45f898f129233fc43d87db1b9e09ac5c484931b1a350e37a898496a31bc445f898f0456264467c8b510eb2248c1368d4312e61afc43d87db1ab6248c13688bf131e08ac10380370492373426b8ccb096e368c6c84d5b8de2259c45f898f132233e45a887591ab6248a1a8c35108bd3706054807d0a15356e115826d16562e0c055887b10f2220c44287db15ca20fc3c2850d05b60efc1598dc1181626b25a8c6f1117e263c11586bf10f61f6c55889911ab625cc0708209006e33542178b509ab71bc44b3898f117e08ac4c586bf1102202c43d87db132233e46d08d5b04d61c1c3828205040e035401b855f0d5611626adc6f1117e262c4c7822b0d7e2204405887b0fb609dc69c88710dee259c45f898f1b4226441158959085e12dc22884591b1a1c4c01b8d93130a176c30b8209163e123c06a83f7076e14bc2ae88bf12ce356c314897d0b1e11ba6ebc4b7199536ee29585ba9b430c841a08dbb126d2d4625b8b511b41368e6d184589bab364c2454dd3885e12dc22a4dd18ab6157c2d283449b9f08a44fb4dcd885e332a6e5c34108ad372657288049b8f08946b24dc5881e18c433b4dc38ba21c0c244488b8d6a222a6e0c22904ee09d44eb4d0f84da343a6dfc3ef085136f649a8dbb881e35226dccc99091d36de25b88f29b37366c2444db58bf615626d9c18b0ba536c62af8daf9082175a6d6c40d0a1136ae2c5852b0c1a156a6d4c40f171a01e42864da78c562582205c40b0bc219da6d2c53b0d61368e1a0846e9b4308ac6a18d3f169f09ac5a74d9f801a0de26cecd93091d366e04f848e9b3314341df850a9b2f0f0c2844d9594fa36326c9c083005a011a6c8c42f096e114422a8b1f091200dc041802d00d60c441e58207004e09ac1db8d8f93721c4a6c6c6030e25362e69d89ac9b13035c1044b3f8c06157a13bc277167d361e02080949b0b0f242124bc984e62f2261bc4a3186d360e2958ac69b0324fc31889429aff13744d64d7d94aa081a67cccf91af709246474d79875610926bbc3410ac135d61a0845099f333e446042a1896e1c2c387842f0542305a6b9c791064a1dba6b8c6b50b1135be195879e9adb235431888d09ad7234c31588d49a5f1c2c2018d2e9ad31c3c386861913e11dce4d68d3b0ee610f21f4c3e908bd33e667c86f112cd33e667c88f28fbf34ec597437d8fc21eac3c187df101600ec006832914162c04283837c9acf14b42ad4cfb819605c267cccf919b61bc437a88bf130a08a401d8d670fc21f6c3c187ed165e124c679870f0e16248c13585fd19f6219a6b3c207041209ac0708a5d12e535961368d589ac7207c21f4127824e15aa0d2c1a5035604a2191c6c110f629c43b887a1135a1e4469d8777064610f22a5c3290a95358631889189abf25b4315896a9abb12f45824d5b8cf219dc0e38cc49ab300ec6358ab5040d355e29d81650ba535562528d53807a10fa6a8c2771a9f00f41034cf999b6092437886f5117e26444a48985096e2fcc387870b19f2263c13586030446350c4b94d4d81360c0a6a5c52d0c0e157a6a4c00d06f9351e295858b0ab535162f6840d0ced350e0708a869a7f03842a542a1854229f451683d9091e34fc22c44ab803220cc2554c178e1e1c2c60b848a99e7339425d84bd19e530664dc870c97e712dc387870b033210bc60c8bf30c06185c0108085011e123c22c8d4187ee2fc25f9c4b70e1e1c2c0cc842f18322fcc0478021145a123c69fc02d19312fce0cc842f096e115422c846507b20d1c010831117e534f6321857e9a77129425089d69a7308ac13a4d2b894234aa69bcb8d115534d6386870f099626e2699c5f700322192698c5ab131534be249850886e70dcc2844b9b95621f6c2a38b9b04111fe63b887f89a5b125c695c4090a1134a62ae8559032e03f2693c60d0d31349658d842484eb09d406ec0dd04090446097812d017a0442691c8010ff134860e888669a33180c68c8d1f981e1c2a68ec1d10cf5346e4bf840f125d346630c852d0e1a06540c5855f0ba6175c19d83f91629345e57588789a2b0c8406a8b0a9a27024c2674d118076125421f4405880a1e7a687c1d104460b62686c58d0b4a24b2685c3fd06d13426295858d0d6a15fa683c43106760c7a682c5e313ad340e15a8d0184da31aa67fc22b0d7d286e4448a1b15f133f62c986dc99ef1ad467b4cfb83a2262a67cc98519ea248a67bc5990db533d667284cb099233ce4dc8a7d0e1933c60858109135d33be4ad84d9129933b626c88e499d70cbc000c0010ffd33a6359873699cf0c941af4cd58de23352672c70b0e1e0a844dc4ce38926176c3854ce1892a206266fc4a1065610f266ec8dd19b71bdc4724cd99276136449c4cd7999a243466ac6f712b1) (q (ReplayFast.packedGroup 6 0x3cd62518b209e670c541a34f31862a3ba2797cc2b0235139e57284e68b0f1a942c34f2d89be2e0a795c39f1c360e82794c36f06320c5c2e84f27852607d41304ebf8d6e3afa67fc9a719fd3c960b785d69e3f086c10b808f1e3d3c8e0fa82171e430a3c14880209e3f066401048698ef621a278ec2c502da197439d86a50ba53c6e050802a94df166c5374f198d52098c13480930316008278bc23b00213c562348f1380220e6a788cb2f118129960e886c514ca19e2787c5310abd3c3637288f49e170f6c04980209e133c142638c0d155e3c1e14a870c9e0b1c3c3858297155d3c0e4dc82a50e1d3c0621184610a3d2aa62cb8865822e160237ec7430cc20b0439a46c195521b022fac7db1122089c13f8ec90dce2a1c37e8d4f030627241e2801910ca17d277fc6bf143a1dd277ec043008a01b2719c42f1c662c7a77dc03d1df22b4c21f4ecd881a12847664ef9815212942854ef7811e011a77ac62911a53bce1c68b109de3073c3cf4eef8616117a3efc03b01563af402987df0f16003a776c093010e0992775c04708b138e671c843e9dd30f641a34de59bca2202773c62917613b961ab8b4317453b8e1e783b69dc31d5467a4edf87960ed276ec08500d53b6e0c481709db302241814ed7811a02ca76ac08700d9360e0e88d829da714cc35b85889da3086410e823b01fd3b3e2d884689d9b137c2844ecb8e821c2a764c27f0e01272619583251391339606f80d9034a339206cc545106a0362672ccf1135a04a40bf89d6834b042c0d2856893971d6c67240df81be036606c89ca9d8f03841044ec581b60822761c46719ed2bc6578844094ef00ec53b4ec18a66196472c4ebf8caa1cd273fc73f0e6929de1948a771cfd3af613d80e304153aee1ab87a389b2117a15cc7a30571072e0e580df02513ae64388b7894db09b45364eb7856231aa37ec6fd17813ad613d81c919893ace23187470dbd3ac639f87369d5f128c21e4ead8eaa1b72755c6470ba13aa62448ea787fe1742752c65b09e61cea751c73b0d0a1cda3dfc7bf021d2cde59b8ea183523a824e3c9c7021d3a860d082d8967f14b459f46758cea0b7a74fc74515713a76149821c9d37074474cc40f0cf5037613d80dc9d2f0b141304e9584f60814749c17d05b13a462cb85809d1f1cf41574e8d83820b42745c16d058a09a26a7c27d1a9d3a263618aa905b5139e273835308bd2dee5bd8b249d0f166c3704e8584fe00ec2518d629d0700ec6b1437d80760df2740c6a50db539fe0708a4c9cfb046c2c44e7b87ea162273cc4b71cef10bc22c4e7585061f9e3bc87e69ce7086c170821c861b0c341d2480390060d7a738c2e90a4539be35387329cdb13d42444e6b857e39a614682609ccf06d40f64def845a37ba732c74316252b2631b8ac89cc718dc273871c80ef0b7403b82d8877f0ef41df843c9cc301fc16d807900ea10fa03fc07f00f610fa72fc883107e2204438867b05ae143a72ec4eb0e6d396e3ad870e9cb305b42e94e57814e143a72ac22b1ca703844234e518142027c1324e4f89de287a726c75f1565392e40687f286fb03841be8208903f207c2214e4983a204a2701c0e103a2380c3f782d89c3b08941368e1c9b7f0e746df83a08efb02ac3be8b2e9c8f0ca4722c0e117d1390e2c085891c8316641b44e3f857e1d2439b4e3d813a124271dc5b10dc138e607180db1c6f00f46b9c32b1ae538d6052850a9c670fdc2474e31813a0b222f9c0b90162145c04c8736850317cc14087009c5f038c2a24e2d8c0e18140104e2b95b20dea714c35b06ba26ba713c2a3054a0082527c70d0e160a8c1528a4e9c4b1c34385855b01262bba711c295052e303c01083d90e1538865f984b70e1e1c2c14a829707b2008270fc061091d387601d881f0881386e187836e9c33108c2944e17810e099a70ac6a904c609a40c582ae9c27098c0c582689c2319dc0d3ca650d7d056e04b85208183069c060815a9c1f2a8c13381b91875383607c855a9c1703847014df58d5637d42a14e098c56150c703cb791c0b2ac44364e03909215126f6c4c10e161c3c0cc8ded00420f5428f852905ea380604d80b09bdb022c0478dec9bff023c0104d3d8a6634f21f3c9d707cd37f632f873a9bf714d46fcc53700110f9e1f389ac9bef115422b80930f8d32ae3568caa9beb0c842284bb786862eda6f9c1e70d3d37c63ab870e9bdf00ec6be49f7844a27da6f6c7530982116c22a85290a461a9c1f883d10db60e242134deb83320a9a6f4c381061e0d1a6f3c42f095a1152530c6b514c1378642a8ae0977303845dc48319062131c5824ce599ca131c6f04de590e219da54ac6171529378e19487749bc3339460c829f1819377e20888158032205269fc32b0bda34fa6ebc61714fa1c3a6e7c461095a10bc6ba4dcd99a61afa6c8c6b50b261b825f1c81b17c52f9641f8be49b0708bc4394d7b8bde19e2084c1090ad1356e1888cff87960d1a5a8cb51118133e66c9845899ab163c6c14b519af61bc445f896719f226445a887550ea2248c4c5826d03a236444b388bf0eaa248c3a8898b03a209b46ad88bf0eaa248c111826d040e00dc4b38cd50ea2262c67f8dcf129137261ab837699ff22fc4b38dcd1bae33fa66ac8bf0eaa248c3a8898b03a209b466a8d9192e6356c4444cd5917e1d5449187511316) (ReplayFast.packedGroup 6 0x42640f8861b0335426634a868b0335276e4ed848aa12f10bc58f89db891201844ed509584663a260558e88a12710dc0044ab585b22ad41024c3d852a30f27a8c4c11ea1424611988de9c0314a4700851ea11f1bd437988fca11b2c7483f9088a11711942d58be0a1131c3438584c91c4d421e35a85991d594216076855ca10703ac10b50818e1e1c2c83fc6131c4d342e2c08d0b0b0941f6328802aa0f700441cc416b82d600aa83cc4c11d9541de05084ef1c1141d635780ef05460872839c0cb02ea00a465a90718b1216042c78368a0df1a9c836c6610e6932de83682a3054a32da836c6af043a41a42238a950e2541ae133809d00d941a635780450439419e1458289004141962c78afca0c727b438950618e1e1c2c82fc297152932de3558021152a32da82ec295181d416e39f8f04a0b3091c10b4f098eae3c2282bc6a70d56197c39d83fb0b1137f635384ef1bf93d4e0c28f529d270604749505580da008404e829520a7058c13050518e6a1cdc0dd904f87fe00aa826c25d201d412e110821b199d412632386490055411e323802a9dab099c130809d1da9411610282090a8e01ec1e28794a087038c2a28185040941061b28582a07f17f42ea503d897212d4010503b832a040a81cc535001140de713870d206b065c10e503389ea00aa818cc0f0c4140be35583d907b61162706c0f91c1a15741ec8f1ea05b1a943539000a05706640cb821ea053166478950279372174a812c435004227c41d4848896ef0a5c14a8253004227c41d5848c893b127425188af16ee22c2811c6bd11e131060508c40a03b1aa43568585191206fc08d44c388aa11642308346897f12fc261802097171c745c585689ee718c47b98ac0a02f12d4247500da01a26443748958a01b1b943778956a00f3c0c2499009202e180c38489b90c16021c04884c7201a07d48038267043a08840b780d501fe3b4411b901ca0432554377898ea03b239c30185db203a15144b78917129a407e26c8b82a03b2834440901b8d8623c2806d00d11b940662eb85d1037605c280bd00d0e1a0a4c46e4d7b839e35ea808c5d12022175280ac6a50e5a1742809c645195e175439a90118a76403e0dc8170a01b1bdc805cf0311ca402625d84bd1c4e3062781cf030e15401e1498c190e1e40160488218a0071d546795001868235d42ac855d18fe0f6c7ffc19700413a1e35a8e869ffb21643d284df16492f563598bd49ff70fd418b83b49ff30eac01084b300ba122a7fbc6b50b3616027fac0ed19693fce0fd80089fe3198439d4fef8b1616027f6c58f0b013fae03082668f7b028404e848a8f67039408787bd0f653fa623583969fcf19443994fe583b61a7a7f1c2c31c113f8653e87109fbf024401a4fdd8b9a12427edc09701613f6603280349faf03943b787b29fab06541304fd387660da27e8c32917dd3f3e0d08e289f9b0f341db4fcb920203844534fc9844622927e3c4910912021c0354fc5803613527e1c9070bd624025e2c32917893f0649f88d112ba3a1448c4ef591aa3bd44684c37986e24ec24e894a87930fb41e484289f7f0aac2488489010e0f5c26a4fbd811e0aba7ddc1590bb13ee632d87329f6f197439a4da186ae0ca42078da116493ed60e086669c130b04015487d9d0a237a1bec22906f919962ee8e088cc708c443e45878bd238ba2c1c5870b05134633180290cc91336266801d09a1380e1118e02987317ec61c4a6d844629b206ec22301b92ede3078bb6995b0ffc6564aa98c9e2aa2659c53719653c9629d8f249d671acc7594ed38caa3b4a798c6b311e9341e2978d0699f706dc67d45518aa23cc276dc0c51db52bf657e802a9f67128c7d8cbbf0d8d3ebe146870e9f5b0d6c2b34fab868211627d4c3571b3d3e9e1ab8377137620127d2c1fb0d612cee41f8b3a9f47089c13f8a869e73103c3148f389f4321bc5ef4f9f89462e227cec003008d3e6e31a8d8a9f3300dc21f4f9786ee140459249a586d226927cac237042d3e4e35b86b09f23033408d4f8f8b1a1ad43704f8d818a03fa7c5c2930e250a163f38284956f2adc1cc4f8982de174a7c3ca7108793e16322874d057e1cd23cec6330f3a19f27c1c74315990006000832c9f0311ac1cc4869817a1512320c8690c813dfe2ee86789efb17745b64afb8d6e192c57d4f7b880e18dc7084e75878a39d23fec0d516d91f5e3fe87d69ef32ac42a14f7788b61154218834695672acc0234f75800a011a7b9cb8b0e3904be006822f01560744207850d107620f43e2880910e204bc6a4854116b13dc61e383c10a1d3dbe08280d29d0b08947424f6d84621afa7b5c5ef0f213da62fe870a9ecf06ac4d64f6583923bc27b1c35715d72bac4024f6185a2032c13443eb886a1ac21f4c3eb07d1284621b8a1095c700341178ae29ebf012410e43e387c60fac33b4f5d876612225cfcb9f05b13d6e0e882de9eb30c4c3584f5786523d3a33ac6750a193d5618c836e9ea705fc16c4f518e821c3a338c5db0ce21c4c13582d89e9f1af450e85469e9b17f45a94b99973231d27a5c06904cd3d262f285449e8f09e41034b7b96f61af27a2c46f08a1205603a8413902a104a7a1caf70a853ce679c86769e833ce46024f3f84d6082a79ec31506953cee034848e9e7321bc42a8c749e6f103c19486771c0a150a5f7c35717dd)))) (q (q (ReplayFast.packedGroup 6 0x1774594514b8a8623a28a4c11f01a5451e37282f18dce26120a4d09b03f6009c0a485310aaa0bc4719842f06820d0c12e825300c21ac406980210aee43c40cd81e30b750bc684d832105e20fdc2748f252272450289ec8f3227a4452178c14921360c848928765071a0e041c4858f192e0ec41789141a26243e435e887b227b29c437289671d5e2522899c4a3178144060fd913a992f3c9426884008ecb1554298909b03f6001c1a2911907963c9424684d104ba15d40694149a136001c3b28e3322820e9c24283ed068e0e340a482f18a3e148417891008293426c3b2842f1c6609741299141090a001c1d3834700c200841d8871303f60c8489985b5029203a40cd81e3220a325c88388d8992f325c35e51338b3a44cc89e8989131a260c4b888d9117a177472a514589be258a8a1c8b912da261c72a88d4a2831d9471982530e26426c1908f25227f44f48984c9790f62ac464b51338a6e03bc899513d992e283444086bd22572604376898e8ecb426c19082ab1e4a1d94274912b22731c4c385828d0ed544ae898912f225610f4886c4a311cd1d96190909b0556001c1a4834b003e0e3489c86ab1e4a0f440fd9125091a442412e825309a216742ba80d301aa0414886851f0a420bc43b251399e4a122424784e904a61c4c8989139225d44ee35c86b0a273320c89591350a8610f489bc4a312b544d65068881204544368989135225e44ac220843d006e128c10c8221221944d64b68f4f130d44ce06985770d6144c64c886ed130544be4a4912d8dda2502895c81d141a325e3728c96a21b256c4af8eff12c543e63738980a13707ec014800709e6449488686b3213614c42d285550b1a169c358811f085e034c1a2825d0796123284dc4f3224a443435982bf03f6000c87c8e33085e0974129806109121ac41d383f901923ccc39985b1213543e600384f3224a443415f81fb0052009c158832106960aac1a4801d07a23c94244848d22120e342cc85b10d56097439390f9023e02d406980d511e6320c3139127093a244449e893b115a150c6c18eb98f0a213a24ec49d087a1b9c40e891b1d7222da24ec4a3093a256c48a8b791c0a151a894c6e712e9449e4b6894312c2128c5f45125a2360e9c831511b891a094c389510d83f644342988555223638cc21783410686097412980611f2616ec06980210276066a88dd10d0aaa14c427981fb0052446c55f91250b52047c069825d091a122c1fc8e6ea24b155429882bf03f6001c15883450b760f2c1e88f25091a097412980d3027e085c8908525014a448c8928989131a24d44bd8b9913054496478899d0d7a22143c290c1123a243c48c8b991235448e46888d711aa234c5cc88c6a24323cc47886bd1102447e438911d91c223bc47688eb180a239a88dc5550a6213cc15f81fb00520ac4393876d22320e341c4858f0b520cfc290811f014a034c12881630042022410e88c111e623c466986bf110a1e1486088dea233155429881fb000e0d141e583d1091a100412e836b221f15e4069510d89e64434129848d1c660aaa886c4f3057e443455f85b50b660e2488d838d0a3e443c88c511b89e607ec719842f067a0974030848900420fe4074873303361a9409d80d2a2330c841558f25222f230488a9113220e2632889cc832225445643d9022a2272ac4888c6e70a8625aa0a4c0eb221e38cc19e825d00c23c8c01081490335443e07581fb05563efc24686ab04ba085c09f80d2957f1adc55f510d89e60afc01380070e4e1db488483a707da0aac1a38e3308c20184885c0b10a414426244842f06960d241e883810801441e4c48921130625c41138efea20b2604881c6e7131944061d381fb000e000c87f848b04ba094c03087130eca1b242d285b10d62032484d50ff885e0d2c2d290630ec943f614b8020a1f713b404c8520a1f3070451c85210a3e0264393802b09a20ec479250f7870e0f441a250f583ea364a879c021075632ba7f5cf211fd543c60de82d0a1df15a453386bea1db07f41344f5d886a3d72875c0f9046e087a7c3c3291f0d43a615186150e193a760fa8e9c9a63176c4b982ab069617441e88985073e177469850e7885e38cc5f8848ea1cb42a410e50e388b2438601b8d7ca1bf12dc2178d690e16180c54a8085011e38cc2478bf108b1437634f8699035e061c2d181eaa1b7118486450d9a1521ac286bc1f900114356356821aa1a714ac2bf85890b22046a868c52b0b2203b452241a7846207440d38b58a19f16242c1852b0b79433629585910b01432e39f908ca0cb14ac83250c98a56163c80050c79772177470350c593122f744b24dd79bae298a73fc6531cfd430e059830498ff115c63f80468a2314542888450a083197c8204e918c963a42860c27f05b542fe0d9869ea17b1c2c83f8df094730ffc0508a38a1771edc3ca50b98c961d3439c50b78766406285ac08b016109c61388cc4a1670a6c05950b18eda1cda360c6c11b0507be0aa8153031e07ba857c935215b1b9c49750ab9dd211627fcc4ed1ff142a60fc90a783ee0022852c3db0eaa4294181808d004206341328261183e025c0fe84b100d942961ed81930042021c7768263035e07ec0f685fd02e5428e11e82ff0602078c0468020a14317542e880d102e1427e1618734a13b18ec5d8509b8052009c010806d0762) (q (ReplayFast.packedGroup 6 0x46160fd81bd222b05a406950fb858e00aa7b7c0b503f604ec003832106960aac1a4801f1e4a43ec050802b157605a41629115231a16c48a78f8b230a3dba8c8c9830bba26228c6c0a100560b1415d81691576135c79281fb0562457c8c280d301aa23d48c6918f934623c28c6c87b10f22ac45358547192e1c728c2c6ab22a31c4c129848ea22b05a40fd85370b3a454406950fb9e4a446c246806700560b148a7449d8dda25fa05ac007000602d4355854f06960aac00e8db9091102d609d918507120e3419080b50aaa163c2d4833f0b4a168424e8bf1230e00ac87d80a1230e00ac04e848b222a0b2c8b691192317323c378890aa22b1abc8c3802b0586047c06985cd1cde1db43898e2704d6230488a8a710fb6462c59e8944a317334c103803b11c546264848def11f5461e0e081b90ba512768c0849d014228e40158abb0ba206e406986af091e449e042871322e139365a888dc893b123402e802b157606e406986af091102d609d918507120e041c6800706420d2c1559183003a460400f8003005601ac0e0848d0ba202d424786a7196613f424e85b1020a3934165449d893a1c4c38587570eb616d40758c06893b323c89840b5800601ac246802b0366070415882c10e521cbc275869f196602d4385849d020a16c488b449d81aa03ac24e89711312260c2ee9186893b320c893918712d624f44b486290939461e2a1884f0f0a237c4738d83114946160038349068a14c42aa801d079646068c09183814202742465181800600ac55d806b0372123c35780d28293020c035413b804e0524014813b05a545fe07580d2a2d325f45618936827745a421781490052009c00184f3136e122471983a707ea0fe4035801b0106021404081750e2604ec8bdc38d08a945d64b889890eea260a09dc42f000e0c841a385310aaa11548ba917902761acc3698732827716ec09d86a9019a1ccc16482ef0e9e0bac0a6800b22f6329c49a898312ca25ec772c40f1dc921464288c04a2fb23444698c75118d45ee4c3897712620d5c52f86bc82771ac40698723027e04ec18382c8a2f31adc2c49177819a1ac28bac5310b46162c8a486a90e661d341645169829200a40139169076245d41694af195e21af28bad17114c60b228b9c907123a23546e38960a2e3329c479516f92862cf446a5169829200a4013916905a545b653e8712a2d345a42aa8531029200a40138007000613cc332848900d61abc00e801b068a0e041c4858f0b52100432d8175229145a60a48029004e001c001834b05560074035866505a544de89b893c97171c4c172870a8ccb13cc2464149805207ec0a486651c6609745c585310aaa168c2c59148971719940a48007171616ac1a383cb22123c94719909b84a6426a8b3c029004e0b428a3c547192a449646980e1116d2e2e3328e3304a61c4c89283f71e4a0c840a48b8b227d44960a486651c66094c5c5842f09120ec41908713227d325e4b5863b12d12e2e7198061085e001c88483a7068e0e342d78b8a98e31d2c28f4b8b80420afc22a82471b2603bc79146658292001c33285ab0b3e0d22332c149000e0ac41908c710a6216842aa85a30b160d1400e83cb1e4a325c5c584d709d219947c58b090e2609ac89291671b9a44ce3768980a24b263c491896719a63a22332c1fb0052000c08f80d304a23d7c88c8665228e24d484e8982a233263c4c889492266259a5c5c14918e2001c2d083450796162c2d185550a6207ec0148b8b0919325e2d084f30ca24462638c14903f600a4003834b05560d2400f83d11e4a16542d791690d56442489284e907fe120c64b8105018a3e2c133828718e1325e0148c972135459e44287850dda239c48d8c6b11a5458e8b188daa24b001c0a482ab22120c841a485950b5e45a43558f25224a123412e916d01aa451c8b3516d83f645ae01491488ccb19944bd510989e6194488451699e4a123c244825309e6426a8b3c98d22cb3d3c4b85163931e22fc4b9916181c23d3a84dc713229d31c60f587670d3d19964ae8979127e3e7c468414983f600a40a486651c6610bc12e876518e214c42aa85a7229131c63328e3304a61c4c84d8c7107ee457e792914ea2af451c8ab50838476420a8abc93522ae26228aec23b042d31c60a48665085e38cc129806104ba001c0018489074e0d1c010838d0b62115463880ef008d456e4c884df12c9455626f895ca29b262c26f896098e300a40cd81f118e2011a3b2c537147519960a4909b03f6001c15886650a6216942aa858d068a1d941e584d71e4a4534389825101a6041c8aa915b1a6218c438e88a110aa2d5c2b68357125d456e4be91598dda25d28a6c4d70b4a16348a651579322260c4b2897b1ffa31d28aac98b12ee25fc7b991538c76215a8a6d147126a26244c18ee712f53dce4bb8357126134c649b898b130a3b9c4be4c9783f609448a44b8b84ba4522332c149213607ec00382b106420d2c1558349003a007c1e88f25071a0e441c085990b62134464b84d7229a1aac8a3913118e63e2c389810504d6094406981071a622e2c3328e038dda25aa332cf73123222d43328974971725dc4bf863b171534c61a4898b117e25cc69888db1c06248a8a6cf25091e094c8a69151820a3e2c8a7d14711e545360fd80030e26012410e914711b226244c18971128e) (ReplayFast.packedGroup 6 0x435e35884fb21ad484600283b3242149563aa8b06a4a7259c4a488db0efa248a909d2131a8548ce2598020a4270b4c9198007000a484c05a84750a9e1ca439786b103fe293c8b8525188ea42a489d524fa20a493691d86bd10f629c4375843d128d484e05a9233000a10d4909524b8de248ea924c90911ae09e440fc9451176235c01d8229103d491e5e08946a48b0244049821ca413009c904517da2fa2352921c983126a25ec63a8988a4832924875523f83821cca919c0b524160b4c2aa854f246602d291ed1d316a248ee5e088faa473247c68788d685d30ba41758526a46f034c004523591f61bc44a4523387ae3744918c493064223c4917cbc111c548b63a18b06a40f2f044a1893b115a2444360c2330d8133fe172849085a7481c05a8cff08ee2e2c05082d301422802915c4b72315318e0b2802b0a76318a67fc0b5244e33fa914cc7d0011489e25b9225a43223ca911d22312162594490898d11b209b484a52238dd623fc47b89091186488613f9094a43f355c39986a9202a11fc90ec0350011486e6698c85123d486637588dca42f1bac48452158dd6240280dcaab203542fe0e090bea4270c44908c2cf0921483e013809d241b2fc42485207816a481c905c4b722e1481e05a83d705562c3c79e8005086a0b3c8b892070921482601482d2a40f481c05082d3014212c48c05207886a001c00287290e5e480c38652058d8621ec5588a710a8e10f449e52039c4e2f2a900c93d178225ba8ffc84d141a1e0c44086bd23e310f44a24cff85562c3c00282cf147310d424842cf810e027403540b5816a0b3c67f91f10a9e461c51c833b2326446e8fb91bf001128e616791f10a9e461c67f80b5223602848df8a3923f70cd40044a39a23633fc16791d5147147ce790821ca3e347c48c98cff223647cc8df82cf016a47ec8fec333001147ee6ad8a38a3e747c42178cff059e02d40e082c50372461c8f991f50d5a01a41d58d5b04ce0e3422a804100420a548fccf0d11e547de5088008a23702d41678cff1422446a8f8ccff059e0aac8f88a39947247d62e885d50d56097424751f38382269c00451f189121234355825d0bad47b61d8802a99ff0b3c67f854f230e02d48f691ef814232b401551ed859e33fc2a79187016a3d748f5d1e90012319621b8c65005547a604e91e7801210dc245511b9eba002267fccff016a0b3c88d919305a602d4167911b232633fc21791e5936e00aa8e7c42f0912122c6ad919522f533fe05a82cf2236464c217832103822e2c4d38cff075600241c68455232a2c7c8e791e485c71d7c17151e5a31645b416551e39afa236a8e8c6e51319462e8c588f4a39f010c0d981b905821ca438591d101aa04042d891c5a33e44d64b791350a8d467e7a788e8a2370aac8c18b8b005627d42448cad07fe3cf400f9010971707046649010859f02d41678555238a2e2c8e7919f0e161c4c14a8297051a00841e5911b0e520b428cfc0b51716467c8a751e1942227cc8efca1105ca12228e7c029037206cc4fa8bf11e76123c004825300c20ce48e751bf80560fdc79dc4371e75467e1628a03058a471450882e5233d2e2e8df8b8b22e1477648486eb13192e760fc8b9c94bf263c49b88bf11b625f41ab8b2b001a297a7d4c92f116e3ea44ba51db8dd6240a8ecc8f523af1bc446e42f185e226426b5cd6b11b539c61758e70a3ab0f2c188834494cf299c4e951d392121bc44c751bfa37e0b2a8e8c04300820aa48e7c19b0041473648591cb8de226428e4c03f006946fe8df87290e1645c28e3c90f123231d448e51c5804e2fc48c151c38dce234a8e0cb51121946fe05a89f50916122404e8bf118db00a416442cf98da0b3c05a90e700d20b9412987132326453c162919e85cb0c4400442cf98da464c21791710e26439c385919505ca374c1c68d5b09121ca428a9181059d46f67e588c2a37711bc22a51b9808600228dbc381236146d637589068a27144c28a869ea3672fc424451b1861e0da28d7c8d5119e231c45188cd025e23128d6c45523470e342375151920a24044848eff120d32561c483d1084931b663682ab192a02d48d1843522a146ae080819aa3532b9437691a7925e46965928974a3470aac8d0d093091e426e03480089cfb166c35a8e7c992b02d484d91a3229d287650e8c94a13731b415580b5058a27d484d848e933f267c47846c98d921ac2636c0b518da46828d1c2ab2306467a8d0c2ab23060b4c155919f80564676279919793ea1222636cf6f055602d4014802513ea123c2448c6d071a45c48cb919d09fa1d6c38882e385c614a28cec2ab016a27d42449171232e0b2a8cdcedd0e252bde4c78af72331350e6a186f10dda24126a1cd43121946664b989850eea262a8cbc7290e1546560168148a31b02040585185804a460601484fc98db0d241a6800518d93dbe1c483d1069904ee1c0830f069102d609d80b5232600ac8c68f6ea24f14c42aa91849edf3dbc09d80b5232600ac162909b21cd3dbe09d80b5232600ac0dc81c11ede14c42aa85d317e2439c8939180a327028404e8b1ea3230da46594c83990646444b84f6f9ede463629d91869edf009405a842f000e000c873806b029200748bd8346816b04ec00380b51ede14c42aa8a23230a00ac03380a1091a2fc41d5816f068a174c2c785a10cd5))) (q (ReplayFast.packedGroup 6 0xac279865f080147464c486e712fd3bce1628a008d2f096418a831105a602d4779903d241e1a5a89ac49104b61ac234bc0b51de612dc19082d304b20c44187903d066610d4883914f086a0b1415f868700561a5c34983f1157e12442dc825d04a6066c06a80f5226a45947a789171f46233a779c259062a0c4416980b51de627c48e8920f82ce175a8e8cef305a602d44f88f6f04b20c3c18884350642441c58482950d0e474416851f3978244ba8e8c1b90366066c8e2c0d523893bce169825906220c3c7b78687086a3bcc248825d13a2453a8a3cfb11291411e200802a9de70b4c12c8311061e3dbc34383150142453c8c39047134d1a1e16282c7005613cc328840084b302d412c84ad1de612dc1eb868718c61d8c81e844f05a6451c15e828903c6453c0b3819b028e3b5c18351ab92e6262c5d48990a28f12dc25684930562451c8d591d111ce1b947968920a357259c4c789231322488446d4c638b4616bc1a34687816a096425b8ef305a61a1c8d582bb057a318c1a091f30b75483626f895ea3e7453c62b802aa3571a1c77980b504b240f4256842f05a60f5c631854f0aaa0d042dd91ab02ce3b042e981f10ae2093c56f51aba17e449e16891078142483a85fc029004a449c27e8b650011318e05a82d304b240f477984b70d0e10bc2da914f02ce14cc2e98571177f279c3584687816a096425b8ef3207a0b4c5df85550d0e0a240f3819b02ce453a343c0b504b212dc1698bbf0aaa162c2a784ad1de640f4217876718c60b4435c802700ce0284343920c98c700a464a90be977f02d412c84b71de640f422782d307ae0c848f982bb057a0a240f38bbf03ea441a5dfc8f3177e059c63191aa977f2efc89551f3816a0f5c1a3859507123bcc12c903d096e113c256842f05a61d9c85f91470d720b4403380a1241e47cc358868724b707ec08051f38d5a14ec90e468782ce1ac42e98687049d451e81e912183ea3c84883c2e9031203bc8834ef3816a096425b84ad05a60f5c16282c71de60d048a385910b4610b41b591ed2241451e12c8ef3068215542a782d3057e0b1405a903d085e451c8f985baa28f02d412c82d31de6153c81e914705a602d412c8ef30682113c1eb855505d212dc882858b06423344440880b1f52494637388f29de702d412c82d3057e0b1c162903d096e113c1eb83211bd20d1c1c4925b032a3bcc928819503ea03d492e4ef38b5e3bcc0fa925d848e086292dc2c7057e0b141748ef324a3445c8f6c02b18ab13cc32d8c54a20f426c1334ef38b5e23cc77981670c8a47b42ea4f79a20a320c88386bf0dce21ec7bc896aa3e707c41278f92a28f059c32285d29de723c45dfc6bd10f62ac48a388e885d307d48f94259816a3bcc16983d706422c3c588854f0aaa0e041c4858f0b5216845df825909660084174913ba30e059c2e985d7076219aa174c4b109260ba447888f319a221ec53891c3225e110e01d844285d33c8c92882e9048d0966587832104b21abc21b847d08f611d489d91419e4a002289dc4d1228210044f882951ad2099c3b581b9057a00aa12cd13b230e48ac12c83b10bae48d612e849084b3461c33585d304b2489e35c8adea277453c4f882951ad21dac177824f2275487e47685df11dd48261eb81f5248a3c8c26a8a4f05d61daa687c9f1052a35a25dfc0b5161e2c442d085a90aaa153c16983d7058a0afc0f88bbf1a1e12cc0108167049e174c2eb872d08f62b7a687c2c5057e07c490f92091a1e11ec909cf2513e948264f88b7702ce066a687c2c7058a13540308d0e977f124c1908bbf0962481e479922f21f139ce373891a849f0964127819a977f0b1415f81f1161e0ac41908e73086e2efc4f88295033647be0b180089ce70b1415f81f105620c845df89f1052a066c6b482590e461ac25dfc493240e4412169c0b507ae0b4c2a785552426461c5df91ef2412169c6e8842f095a113c1658e731c9947be00391ef242148265df921305a6153c8c380b5244e10bc23d8b110ba2163c2d092090cd5489e05a9235095a489a91ac0b5177e124c19092351782474a915c4770ba20ffc3354ef388923bca913cbbf24260b4c05a922b244d39ce86b86a91ce5489e2a7849306422c442c785a9247a1ae486b4bbfa4260b4c2a78555016a0f5c90f9211177e489c6e852498dd623ca90fc4770e6217425dfd21305a615542a780b507ae124c1909211177e12cc25684b100422c4477983890b52487c21b847b0bae0594004521fa30e487c479924924af1bac91d521fa43e0b2452482e92473085c10f81f90091487e04c90d70e46149a5dfc0b524264844169854f230e2efc21784b9096e487c91182c324721ac480a83b11fc548e65e78d0ea4470ac4911521f816a484c9088bbf207a12dc22782d3068210bc2a783d72472495c2dd92410eda435c396921ea4af0b4c2a792130aaa19142e9818b043a1aa486b52398d6e4362908c43524212efe90982d30a9e461c2aa80b507ae124c58885a90b42495c91c847b0ba2196c5df9259858600aa91cd18707ae124c5df82c3245a13548b9c0871a1f47b42484bbf85620c8490d901b0fde2efc47d88ad1286244468788c8977f486c80d87ef22e62efc6688909247222ea92bd25721ae1abc23d92450ba2175c26a80210e4e062c52e52578d521c8c922900909a9) (q (ReplayFast.packedGroup 6 0x1c4c53e838d07121c2c6ea876b09da056c2454dd5a582498c04f8d9b0556356c1c68dd3004e2fc41d587131c4e13d46ea409f813e4b448ec40d18de223d204fc0d12582498c8508321013e16cc9418713067a473c135916d09ae49fa941d26306420aac24484d725421c4c531826b24ff23c435e8883110a1e1441f887b1562424447788e711d2237c2a1856f815619d204fc0d12582498c85080b518ae4ad404f85bd239e0e0495b84fc81a34b0493180d10ade13ac2748bf1091e4a5c941834b25b6007493f806aa5074a0c28a870aa5b70d2c1a4801d003e16745e7806b00061c2c389875b054e300e123888e8adf4b0493180d1214215bc2d9838d25060d2c155801d091e01ac601927e95ef326c57b4c03980601aa96cc93d1dfe2502601cc030e1515be2b791a3993623d22b7d2c124c6034485080b509e62fc424792970ade468c6e9456fa36e1adc1a583490056007400f859d0dfa19845e781f3196615ba959c4ed25654b5e251895ca5ab01ac0b583ff09194b4e2e881bb0bad4b4685f84eb24e21224245838d07120aac2908097239d4a86587834b0556007400f848f1b3632640018c9325414b3e2ea802902e14b3695e802aa59740f4964c47700564b1e32e8cc8a58b4a7c00452c381d2034a960d0a106422ea647991dd0d7a21ec5588ba8a57f21ec44888f31f871c043758fc2975346d43758ba912014af632e81610ba54aee0328008813f167462b8533256a356c1a392710ba2405c32c809f00554ade95b92b98d6e309a95bc53318ae3afc27a87251da6174c0db802aa56b14cc62b8b0f06960aac00f85d71b3605ac80c52b3891a148404b806aa563198408b8588a2eb1cec9358488a26f320c19082ab091213ac88292610d7a21ec55891750a8644da957c0f5042d4ab64248cbca5571b9447952a983ba0bfa953c219028e087293ed27d0d7949ae1fc8bf0a303062c10e50a1a4d648949318b61254a460463185af003e0f2c1a49271252e366c6e98f692092145485052a58d5610bc7b482ab192146069359295244a498c5b08f690e261a143ab9181067a389c7265181a4c60d2c155801f0912366c850d18121414a8e26f88e6a54317548c08170a53f14ec0b585d2a53b14ec0b285d6a52701740329292a53705840155299a5160082949d29300414a5e2449281091d4a566ad85b90c862e1a949cd5700114a460178008a51f46e422a528da32a0872945c04100114a2605b8094a50f25ec5928934a4d749ac6a15285840a23a407088a4a507439c6e99281813e465293fc6b9006549f643d927b956232f293cc99f118132f665e88e8a4ef23c493ac6bd10f62ac447488f3197b32f42a140d1891203441555273920246f42a352719ab60d1c1eb8488a4df242c15a8920a4db038446c526ba2e22d84931c4b7161d44d60f0869ea223292460fcc1f060542fe2568b0e81a312248e7802717e1033e29e80d10056033c32987350d2a070a827c96f127a44dc5e04fb392823ecc4af4c038e4200ca34bc93512f626341ab9091180515be0bb81c30ade1ac2169c90b12ca248468088d884b3334447840b5816a0b4c12c8697086a0c4418a904f220e44d42aa90bf2222498c1688c73229d49a693486310c5625d2934c9770c7625fa931d26524b70a548a75209971a243a89ac2d30d2e413c21a9107062a0c4412c80b5226a12dc85f914ea26b0b4c34b904f086a441c18a831104b202d41eb834d0b6210d485f9111226a453a8f6c4e9080144d6639829505a21c3493286870d9144464f8914ea17f10d477986b322691a5e12c82d3016a0f5c1778697217e153c2aa858d0b4e3744217903d049e44ea85fc697016a0f5c1698de906960d1c25b8389217e47e256acad5001142fe16282c723d91a5e05a83d704b20bbc16986970a9e15542d38dd1085e113c81e9107049e42fc168828913ce444423f9208a22310bc2c689e7207a0b4414484ad0b4a10b41b5911108f248261338163243944462689046a17f0b4c12c80b507ae0bbc34b854f0aaa169c6e8842f207a093c25690be849f0b1415f86b303e2093c3584697816a0f5c12c82ef05a6124c190834b068e10bc22784b7207a16646418697229e0afc479911123861b9c764891aa22322544249110a2471b9c4b5469783ea3c84174821901de1b3c3fa468783ea496a177c59f0b560d1a12cc2d3016a0f5c249832104b210d4188830f062a413c88386970aaa0cd419d868713e212c414a8d6924ca00ac891842d24c648243b582ef049e1ac435c859124cf44ac6678bc1225a451a931cef30e4e1002891c25905a610d482791070d2e155405a868713e20a549328b0916c60b42343c2590d2e0cec19a855505a610d48279107062a0c4405a83d70d0e498c891914ea4cb06e40d9819aa24712cc21a800509260afc779849104a6096c7c98f5f224644144d188811432490c3738b891281498e21a84d500c21244779914e8d0f1a5c05a83d705a60964188830f086a413c883833b229e10d4162868700560fc420d92218922021c26a469785a6096421a904f220e0c3c18880b507ae1a5c93184ad096e0ccc21685b32442453a827c315062210d42eb9187134e097424880a1209d498e05a869709260c84930d1ff24c224f44a18775128149868ff9201178226043ba8986a4bf15c43585221858a) (ReplayFast.packedGroup 6 0x45048a7532b8ba24b4c3354c21a45e02d498f8f3b1f164cac1a2801d07a20c846109141265b441435e887b110229c440593270dce2f1a610c0b5263e16ec61084eb091a148403380b0a657155419f8f2105d22a8c994c06100914c7e0fa83cb05563c842aa826115460ba4034899302c60b9297fcb51263e4c8448088a7118623dc31590c6a59f12242478d9b1926326427e8003259e00ca97ec42f252e1152956d2ad11294bae0e1802aa5af10bc94b90e717e249060139194974b4b4c7548ba4a45f476404fd225013e1cf45f9870b0e1a0f5c58789f1032a153c6e8511f9352150a853c73509ea13cc329802aa0fb447c44b45cd88ee1cec935865d0b9a07c40cd4e5d9cba24fa839c9890946258272ed2d712f536f6357848f1b362f3a613c6b30e8e397204fd073013e0c8447884b72651049e3788908813f462c8ee80b520e6049c04f854f0b1e2c44613858b095a164435e88811016329c19088bd131236f44b24c278d6e309c32a8a3c9b9313d427982798cc200aa093c127231509065e08910824f23c405a9073013e48bc9268341207a113c25c83d70aaa153c19082790b461af4093888114323724313824126564bb2120c1e70e9a0c0c17f8241048937263a68df30e720fc464a4a4b8ca641f2120ca4b0d5232ec751412791e61af44408a1910164cac12086eb11f2229c48188c311ee0d5c7d1812706f1090610e821f03f2090213cc0b520e6027c917924d0682113c1eb854f064216ec24990a724821af443d88811122202c50c8bc7236a372497e827925fd372697587010cde1bac47c8dc912054cae0c592eb0c4e174c65350a78eda1af4440880b143245c45e3932b147a1cac853532b8e72189c9754bc792f626244b28bc71269493619091dd09264932917d07323ba12b42498321245d4ca6249922e822300340884f9792fa24dc4b389490d7a21e4572888110162f041ab8f96a0e741cc8ec5325891a4c9403553279306257c75789409f673ecc4c15325886e12227caca491f294c8e22e8ba2a6431bc4483531f8de22412406c80d10e9307647a8c1d11b94c7648588ff094623ea98dd145131d4c6686e85d2a62f1bc4372890aa62b1964015531389da123404b85249d530ec4754531183b2066a987c16b25d14c360b580d29d4f0ec47534c8f991e456a985c4df11fd4c2646d8227124535866b0891ca60f35f446053058a0219ea97ac085179d4bc602f8034a5d3174c4ea9236a0e7027c2a780b5244a1c2c3898b6125d24bd48399301010a2f3c358872109120f2c71386b725e24b8a981c975125e346c6e452f186824bc2980c48b091e13cc5f852f184d64bc297ad2e9013e4894389826b0e162d8491685550a9e02d44db93010e4a46dc2e885d3256e0f2c3f5818b1c4e33ec97a5301a5d226dc04f92250e2609ac3858b61245a15542a780b509164ae424480850796008471392bd03160644015902700ca1c7c00486b1019a4bd697a92fb0b754bfe47c88ff178e240a97ec8c7119a2f1c46852fb8026090c0a652f586824bc646088e31bde23c2974c09f244a1c2c7658b610e2648b405a86a7085e10dc97492f51dba4bdc26b84f30e4a46dc0ad92f125be260449989791dce261a978c26b064216a419f8e2711e2373443d888514e21e1497c88c122de2cf497852f991fe1bd44af52f78e7649ac24652f58d4e027c2aa854f016a3a9497985d109021cea979d2d500554ba604f92251d9610dc3538b61245a02d419084f520e6002439d92b925d223c44d192839102202c94188eea5d3009435785550a9e4ba20bfc67b02fe19da978c8ad1a422442977c93b167a2332976c97b15c224d2975c6eb11f22b8448152e98b520cfc8a485cd02ca12345a1c05d004115b6499896312f2261c2078357168615b2973c6bd1102202c941507389ea009401385550a9e2fc424486a70d5e10bc21b873b0012199c2c78575068a034c00f90729cdb13d401380b51d461a9c736848b07962fc43229292a5cb00ac02f92bd00414b8e47892df91c223bc4758b9911d94a0e47088e7081e4b7a853c73725061cd2625c085189509068538240a5c3238459288eaa5bf23846e488eaa5bb14843a7918ca5b724fc5928924a5ab1abc65a89f4a5a300d476cc08f1db14b0601f8a4aa56b4a7c95992cd00414ace02f8008a54300ec57852838cba280a850c65d00552e9e5d384889bab4b4c015417597e249ac2798738813f42849609263013e1aac21784370e161c4c1a583491ede0aac135801d071a37540138025256605d42e892830ed619ac14e859d16a246268c488c2a5074b0404f842f02ea10dc0049263069602ec1dc87130276428405a8321256e298c2da8c070246080493fc8f10d7a21ec55888e322a223bc4748f4f0a8617bc85dd0bb01c94546578807d178105d69609263013e10dc217834b1baa002435786a70d5642846a18025003e05d401380b5064213d4531873b0cce15d406980d511e242448a88f4f0dea25aa6eac09f085e0d2c00f801d055610dc35592c124c637542e885d725aa40626ead2c1013e10bc1559263086e0d2c00e806b091a42841908dd509d62bda6ead0a106422bdc960809f085e0aac931843706960074035848d09ae1c4c13590a10642298c93f415b805632cc004409fa582498c850809f004e366c5f883ab1ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac97b856d1856415c88a4a67886e00249178713085e163c1a283d123aa162c2aa84370d5e1aac05a8f250ada44e49a0933b09d2123412b80d30af215d48f6456d8d5e1a9c355933d04d2034c24185750e750bee2aa82fb0ada299c4fa922f085e47549a0834507a2007c00e836b0d5e1aac06780b516ae30a4157876118be13a465a4c29a6821abc35582631856120c88a851f0d0a47b25abc42f23aa48bc7929341068a0f441b585bb0ec647b431391050d7a220450c92430dce24bc570897494cf10dc004842f0ada0bec8ea922f06423c94996914f085e0bec1a283d123aa155435786a70d5648bc05a8e6d266a3a8c3a684f3196915b621782fb068a0f441b591d50aaa10dc917856d1e123b2c9a085bb228213448f680090ec71abc355933e8adb10dc004842f245e1c4c14680cf05f647542aa83211e4a15b45b085a30ec6135c4788dcd10f22b949704763891a095c35786ab14be2d5c478456d885e47549178f250e2609ac06786af0d4e1aac05a832122724cf413480d30906041c39d86270ada1af44408a1922fa15a46f7893e85f710bc917833f20c648bc05a833f0b420bec21b8009064244f435786a70ec612042418f2504c64cf413447638d5e1a9c39b8beb0eda1d8c246806100420a2482942fb886e00242d0833f0b520e2435785550a9e033c91780b514ce0bec27484ed26650bee1c486af245e02d4290851f21fe0bec057935094cf1abc35384eb0a421cdc39d80a50e9e1d8c792848d00c200840b1826101a609ac0838c29131a25ec4c4898314ce1af2614d0f919a61afc44287850dce30864bf891b1eb622da3b1c6af24d6121c367c16f04d1033e91780b503ea308406783d7089e40f47908c2905d1033e610842f245e07d43b186cf019e0e3422686d90d9a356c10d86b11e76032400440cfa45e3084217876303ea11540219109184210bc22a804300121d8c190922f18423e2c21786cf1bfa02d422a935924e2135c6ad80cf1e4a455c2d692511ec724bc4ba8f631f51033e26b842f1b36115402181f50d6613cc35880090d663e2c79280cf11e6320c4748df5108a2b9437391a6a2131d940044dfd98421d8c2318de70086011405a8c27085e48bc36793531ab600247c5915e8d9f07d42a7855506861ac43678f228ec71d8c1c6846f184210bc3b1838d245e11348849271068e0f4400f8d5b1b363cec7c581f5064213a46fe91110b2e4a548b280ff111e08741438246a2cb14dc93b80d511e249f48b25111a6be16f26fec0b5184248bc3b1838d089a44246ad8f3b1f1616cc6fe932ea21315541a182e88ec730842178455008a4d1c05a922f1f1644243b1804326a6356c190800903ea14dc7928f93227d1d8e02281f50a9e15541a1858b0b223e4c7918f210042091c3b182611546061c8885109984210bc22a8043001248bc610842f016a3e2c22a8045008647bc98f83cb067a004c2dc8d9b269e4d747929109229d4c7e0fa931ea3df4d3c0fa854f0aaa0d0c65c8f2123dd4d3e0fa934f26a94d468298020a68f308421784550086011491780b526a24d5c9ad85951ab60d1c9388d9b07a20024274934700561a540f08e00a6b702d49178c2126ae10bc22a935100864d6c6ad85bd24e2366c274935f801207d429b80eb022a44529abc42f08aa4d44021935726b6356c2dc801324e2366c274800926bb07d4075802b02d2044c0ef8261042605329adc42f08aa4d66021804526a707d49a95357a6a2010c02281f526ab16cc9a9c33d263d4d460218045269f07d41a1931f9e4200848f7d1ef04c1308691781f5016a30841eb8b0f1e421554551821d248a01a40244c2198420e341a48555245e02d498f8f3b03ea4d3c36c8c00a69f30841c6846ca4ef13a428a8cb49bfb13ac75186a70911308691780b5263e3cec7c5832118420d2c1a4801d24ee16ac2d885991bfa0024792934f04d60a1c9a6cc832692150c5068ab1112e21b49a688bd12f626244c189210c522de29a7c1f504c203147af534d8dce1c049a5c8e7094625029a4d12312e14bde03384f525ed4d1e0fa8537005604640b481c304d215c424186b0a4ef308491780b5263e49da9a2c981123622dc1188fb2a4ef3e2c1908f3b00123c9493b4cb58056445465a81b10d3d4d0e82785471e9e47fc4a2898d0946258a827d04f12e14d0603384ed09194cfe88a811300554bce3a780b0984348bc05a931f1e763e2c0fa854f0aaa30842c685a71ba200747af932f03ea1acc358933913ea4cf497980d2a67b095c0b492f70cca40ca979c11f019632d413484830e7537f679d8f8b184e4cba6a3cc27229d30862aa854f245e02d498f8f8b03ea30846a392f303ea4c7c2a7858f068a3cec2aa801d266e37f48a7533b8aaa153c8db906ea5e71744792857113ea2b7a88ad115005541be35392f302b537f635b8f931bfa1db4624873720de197c8194dfd8d6e13ac6fe848d1fe2289a610c555245e02d498f8f3b1f1607d461085a1068a007499b9335229e4ce679d914096af23b45ab810701a627d25abc6bd110228645ab88eaa66f07d41438f5ea66b39b42d0834507a215542a7922f1e7602d499a86b109121cac279872100121a7c86e802b0362034a99ac6a713ea3a8c2799333890628c40154c7189d631c2998c64521e530869178f8b016a4c7c79d8c21265f) (q (ReplayFast.packedGroup 6 0x46821a8cbd90bad012e02582fb245e02d41a8913322be44ac825515f816a48bc02583512266468402580b5245e0d4482991339e4a1214367512ba3422f46356848517a1442e1e591a0984707ec61149cd996a121436789cca1ff4cac829c48513ca098a825ccb5079612143678cb5090a27364f289cc996b123c12bc2570bad1b3e0fd86ce939b09a40b390528ae313d40fe80691d1646fa1a8c04b05f648bc05a8a110912122c4ed83b102ce0d440b38067142228ac0ca89cd25d10d467f98260827707ac34f404ba09604ec65a85710176012c06790ff09ae442c89981230b5e0d243898a8f04d60d44895913d8d7a44d68d4887886a3263c491930906a12cde08981c286a31afc442878510f22b944408a19126e135c8b48351166d44ce885922f196a012c067871306420a348b19115a266373443d8ab10dda25ac4698b81116d442e65a914ea1ff412c65a922f0ae207ec02582fb016a49c4244848b1f660e341c4926b00ce01840b18261052a0644144869f22161d9a825ccb5229e1c4c91782fb019e04ec0258571196a412c6a0848f00c216cc8a7829500420cf4146826b06423de2825c48909160aac03085b3071a000c0238454996b32d45b08e6d998623ca735c6530e9a44d265ad22f05f64c0403080670ae207ec025813b019e02d419085b50b660e4465a84f3005605a4130826b1cda0a547358021067a3de6460927911e21afc43d8a7122de37bc96c4e6d83f64c040338cb509e600ac0b48261022601841909137067a008407481d7051205341108f79118132d60fd83211f66058c13082950512445a025c13b0a9e15542b8804b0b4632d491782fb220132d691782fb03f61ac4736904b09e613ac3908c951969412e0fd84891f662fc40b1916a809748bc17d85710276012c2a791009f67122424583cb00c20082025d22f05f6153c2b881fb0d62155409d80cf06424c0403390ff091213cc2758721222a00ac38581130b760d04025910511e6412c3738fb2a1ff4c04030854f03f615541e58bf1004200a40b191490b524b8a2b8d22f05f6477c6a091a08287415c010413ba45e02d409d8c571d82050c87f857103f605bc888c02b221f019c13450ff8b2a165c94a4571828648bc2b8859d1ab646822b8c13b028648bc29982fb016a16f41c691f721f21aa42b891a10ba60f2c155848502ce008422a808f04c543e6004907383fa1ac20a1c13b0a660bec91780b5028607ec663857115bd3e9e276802a82870bec09d922f016a050c8d083cb090a3e9c354826304d2062c829c021011e48727d3c9e515bd050e8fb922e82773e9c09d80cf0b2e050a518c8ed11e21af443d8ab111d215d67a785430bca28c20a1c32111e223a44609161114904ee7d382fb245e02d4190813b21ce019c03485750012414c2ce9271028644e489f506f8a6e3e92539c3fb07fe16220a1c1150a6e07ec274802b14e605a40a1925f0385414e0fd90e700c216f419e802102c6496c13045758d6e45d427991b7005619840ad413b9f4e0bec91780cf06960d24155813b003e167479d8d9b091204142ba800920a607ec539505389d244e48a74a738a6e445408c802a8aeb1adc27985750d5a29ca2bac0090a6e44542ba815a9f4f0bec917854f0aaa3e9c873834300d201840108ff30d6215de2bb90530011415e14a8712a0a7058c0694fa78b1e48bc17d854f0aaa475479d848f14e63fcc3588577229e1c4c12b923694e73fcc7c942fba45e10bc21b8a730556450417d91a2969323bc5dc88a485f70bec2178a73069216ac05a83211692309c2178c832692150c42688f30f063d6e373932694e710bc17d922f0b4a475490982fb085e11b42d2859f064229cc385873d0ea63d6c4978975130a257c68d92691f4d3d6e37688f494e70bec217846d016a453c21785a50b4e167c1908c270adb14843738fa914e64c9a290cbc715b2490a236c58d0b320d2217dc42f019e0c8417d83490a4211b45b092a50b5e15b489991628adb458c2b68dfd8dda234a2b6c42f0d7a21ec5388b3d11c511b6917842f05f60aac21b914108da0bec2da922f0a4210bc09d82ab1ede10dc06780b5001215b489c84d1268247b43b1802b185a050c5abc137038515b619080cf0d4e1abc21b82fb08da48bc29080090e260a3421782ab0d5602d499e826909061cec313856d238a034a2b6c1071182267c47886bd10f622045388a1922de15a44b48eff12e9148621782fb055610dc9179141016a48bc290856d229d28c693688bc8adb10dc35786a71d4600242418a3114051486236842f05f60d241c682ab1ede10dc067922f016a16d4997842f055610dc8a086a7085e0d2c00f801d06424bdc849842f0d4e15b43b184f30e6e441464185211e86413a290d2f30a4115b621786af01aa30b49a1826109d60abc3a7851e88db10bc17d834b003e04ec1558f6f069248bc06785950b3a04142b6871308da44e49a084370d56002483784e916ad15b617d842f055610dc917856d265d299e4b888bd1caa23622b6c2fb08db033c217834b003e0d242ce810502760aac21b922f016a4adc2b6800885f70bec1c6842f08d90bee21b800905f6299c217858f23aa155491780b51e4a15b48a74c29a0e6250a5abcb570d5e1aac246840104ae443a5abc6af0d5615d41ff80d304ae12322b6c6af0d4e) (ReplayFast.packedGroup 6 0x3f0470a8143062a0c3c26b8493016a0c842aa8335192a13cc27a802b10461adc3308a1d0b121c1c0db916e90473b944b18979130e208c4994ee59782250c4a0892512763b9449f4c9582860cd40258f5b14be3854187800707ae02d46a189f108f23c64512833721a64b8a512c2951449297e64a804b1eb627c47e08e15028611e41eb80b514bd32560258f5b096227c427984f50e7e325401586531fc9297e1908a5f069a16bc6a182951546458c584911494bf135c19083350b46162c6a182951546297c3768f629eb73f0470a804b09260c8489b9105248e1af443d8a711eb544fe123821ea26f3854275914ea2531ae45e5511da256280a7e0ce15009612dc8b8804b096e050c19d83331c2a0c54187847907ae02d41908f191f8216cc2de913f2562280a7e0c0b5009611e481e8e1303ea12dc0a1833b095a0ccc70a83211f8213cc5018c950ca639ac0ed815f0386041c518859722e93f0602584b7229e38560a18315000e012c23b83d7092602d419089d11d4e4b4c198802b09ea026c70a8fc12032006c0c5818709aa42b49959119069a16742498321247a444c527511986422974889c76b05fa08848899147131d444e92588f0a15b32443864fc189ea124c0b389f122321b94733d247131938560a1804b08ee0c549698ea7005613d425b89d1207a351e0b3918a8287012c05a922f07ae11e478c84751a8e050c1a54d4788f240f45a5c28713ca384a143c1fb02c609a20a1c9e71bed012e0258005086a0c4418a814316960a1c2444b4b8e261c2c2478d9b0d92095476e428780960c4418a82fb050e45c23c1c6b30e920c0c7338734866f0ffc334433189d23e9a143cd4700960c4421a848f00c2366c5a584d7062a0bec0a180b506420a1c70a84f300560cdc85683310b62166c3c14f9783ea1ac23c1c52122263e5a198d0ad19060c54190911d066216640109349269a057c2a1826b04c2213455881f50d0e1e0c43688f303363f040e288ef0cf218a4993511d8b6e287436481f5235e330c49a8947117a25c41be8964a15b0c8419a858d0b4e15b219bc315061e0c8419d8333066e320c01091330b3614844748543214f2ac47cbc86d2239311e8e3891a850f351c0258311086a123c0308d9b1696135c18a82fb028602d41908e1509e61d24623802b050e28743138f970b621484894885706ae42b27cbcf97000e04042db83311b710a1e0fa82870472429a6a3c04b06220c5417d80b51a8e050a899c15f0b6e1ad435882550d0e066c0da81b11ae1429e13081af05fd41b649788b711a629dc4a04f978aaa0ce46dcd067226600825a5c143169636e26eac6b3214d36e60258311062a0bec6ea9170993300746dc4c4b989632626eac1431696012c1888435062a050c6cd8dd509e63de65ec802a95673b64559414380960c4421a814309112bde52489eb043a017402449eb9dba4a320a1c04b062210d4002814313d6123c6cd919a943b1adc83649eb8096050c188831505f645c20a1c04b062210d42478061143a3e2c4f59137062a0bec6cd830f000e02d4190814309e600ac82d8af70d6e198437e92b10b1216f408081b703620cc47bc916b00412bde82d85b30b6a0cc4010829503ae1c443928ea882872874025831506220bec21a848f00c244dc0a1832115ed050e025814306620c4421a848f00c2287489b89eb1f160c847cb85970e2609ac8b2896f1266251445d8a7711ad45964748f4f213a37bc460509d9192038445649eb8e260cdc4f54f9780960c4421a8a1d062a0bec6cd832102860cc419b8f971e1213f27cbc4d709d23e5c4c0898f12f242744994f97a27a3e5a0a1c04b062210d424780610286287289bc339028528760258311062a0bec21a848f00c2366c1878e1509e613ac0158c9522ca287489b83330b6645862de912b8d6e4ac250ec04b086a0c442478061062a0bec70a84eb1b3613cc0158c9522ca0c3c05a83211cd6194c50e85970d6e16240db912b24a24d12895c59715220c4421a848f00c20c8419b8021209e3c84518504fa2c2426250ed16509ae0c5419091a9268603548e28331143a263479ac6bd10f22b949434a1da09e28744c08933128a3cd44b14a1d8d7a287489551c58ca600840af81db0d3e066c39082550d6146a68b28e6b0ca60c8419983370b7200840eb91a582be070c0839175a20a1af443d927b0d2d459618a830f0642155419a833b067200840af9165265a3e4c35b86610b220954867916f8362066a8b5c26b033545960af85550ca6076c34f819b0e4209546fb51618d0e09828afc2892267057c988512b925e27048d24f358bca3cd2754c15f16ae066a70ac04b06220c546eac2fb229d0fc61f883ff0d3d0bee21a8d9b1d523752025c2fb00963854385873d2345442e4ba8985125e257c9348ffd9ffa2b8270ac2fb1cd937de2a786b097b31acc3a28bfa85f70bec9178bd91bee2844244848b13b628ac03381950762002429d930e9bef2f6491780b5226637dc14b8295221600826fbcbd9016a48bc89991a11bee02d4917913305f6033c1e5848517a20aac6ad9067071a11544f2808f1c2a1ac26fbc0b5245e44cc02582fb019e153c2d28cb523aa27941e5848504d22b7c83381670d9a38540478df697b348bc05a8c2317b247da829c9e704c5412e4f38ade97b302d49178c2320a6))) (q (ReplayFast.packedGroup 6 0x28c608e85550a9e027c0a1804b07ae02d451889f1097a12c414a8d690ed636e467f838107120cd46ea84d11c8a2d2e19a8b65169533fe8ea8345085a483c21a830f09a212442008a269463050c02583d7016a28c401080610126098c35781fb03fa33fa772c3b300113916200847b188b11fc7ad4a31816a012c2a78a31066a44925a5c02b00ce0a1c0044a31813e153c8ea8ac2823b027c0a1804b07ae02d42d185a1169647541a28ea3000e0c3c78c8a31023a021c033802b0042194c0ed8c449697155404f814300960f5c2d091d5068a10d41878491010e019c0108b4b052a35a43498685208e426270ac04905d1351e12282fe9697027c2a785a123aa012c1eb8143068a10d4248808715b30084561d20f229d14865e0893e84b309644298a1914e222046e691f084b32b844998bc11249033e4c08bc11281027e0a1804b092602d4190842f097240f425b84ad019e09643598ce91d461cec36a86270a422b0c04f800506220ccc24885b700d6009c012866713a2004c0c38189029a041c5a5893512f62b8456c8bc6969748548ed856910a62ac444885430dfe3f0a561c0cf0286012c1eb852104b202d4359873b0c4e33a475184b7207a10bc249832115860ccc5a5806908fe351c6418ff30d9214f40b1826104d623cc95687009a8f01a460fd29d00112b0e1908d5b1e6612441a88c8315861b9c49a897b17de25c2561c96b125e2fbc4ba452184b2033c359842f1c2909660a1804b04b212dc25c842f0a4248bc0028311062a124403580271a8d148602584b7016a453c81e8e4502ce274212cc04b096e453c067859f0b56356c02583d71e6612dc88f903c819f012c25b903d085e050c1eb80b50642442c12c85210b660ccc91780cf15863d6c034800903f6058c1309067222d2b0e81e8ee515851486885804b096e148460f917118c719144d34c1f816a050c885804b07ae09646f48521062228c481e83330b720794751842f092212b435486a5096e0c849078067183e00ac32991a49463194439c86930801148688580b502863a8c352804b07ae096425b903d064248bc0678c631e3211fc9078a3084b3442c02584ad096e050c1eb80b50642153c1a0833b245e09645618521220a1af4440880b0dce4c0c4734ac3895a12dc81e8167241e11fc78c82ef2161096602584b70676033c1a080b5221648bc2aa854f207a050c1eb83211d46168c3548f1900d211fc907800902c6034c08382591102202c50c8fa90dce24d4561897aa24b453c6eacdd5241d307e0f29067183e09843498685208f057c823510b809612dc81e910b229e0c54188911fa41e462a885c04b096e02d49178e45229d3d6e24882871c2607f41724e45a07a059c7228ee58d5a14ec84d8e129c8b40f42eb8dd588fe2d2a686c58d0b320d323c1c59f0b560d322b6c18b0bad11d649d8b8d12490bbe833826482870bbc0a1804b09ae0f5c24980b5064237543598c2708ea27c425b8b030e7a293c3868735052a062c313809f13a2208c2b6834d0b621e0c426843d103a283493986f51eb625aa426c8ad128224f448890c711911e0e45c894312da391446a456d8b4a15b43c1884d1252243c492877d118d2136570885310b229c441f8b8d25dd1e0e686895d127e2e34569843c8adb25dc7b9885688eb375427a84f3016a050c61382ef009611e423b83d7064211d426a801b011a024c2b68f3d069a16c42cc802b0f064b4c8b8826303ea4d3447991c304fe39ca2b6c04b016a050c6ea8c2708ea13d427982ef08ee0c842a7858d0b4e169401592d30ad911d66ea84f3236e13d405a8143184e0bbc025847909ae0f5c24983211dca11d42cc92b71e6600ac3308d71036e45c4641826504d6452c4268a0d107e225c3808fc088eb0bbc6ea8ee5009640f4227814309ea13cc05a86b308f211dc23a84930642447c04f8005000e0c54199802b0d6216dc96381ff047603d4885821ea23f384c356920f064200ac0af8265221709ac64188f311d2447c3804ee58096050c35984751c2b37dc19d89e7245d37561778143009611e41eb8493016a0c846ea89f1096212dc70a9185000e0c54772834d0b621664915910b02f22c0c0f89115a22a389c0cd80d511d22fa44715115a5fe4702581c7551605442e54e90bf91ea23a447186ed1eb744945f44ee58096375417781430b1a135c2d284b113e2385418a9185245634c4376910a9bab0bbc0a1804b07ae375477291851eb63cf41a685992456453a7adcee5230a012c1eb8dd51bd20bbc0a1903d1c2a001c18a8f5b217e0cdc73e50bf9dca012c81e8e150666050c7ad859b062a375417784d7016a274475381670316061c27e809b1ec63f9698b898b12ce25cc49b8923025e22fa7e0c965126a2e344c44f6386061b5417e4f5b9dca012c81e8e1506660bbc6498f5b22ad38560258479016a38527adc04b08ee269c2ea8167245d3b966ea804b08ee42fc18a833125a6453a6eac2ef0286012c23b854f0b1a375464985d1229d38565a5922e9bab050c2c6854f05de012c23b84e91a8f4cac8a74c958316070a177c143016a0bbc3a28dd485df012c0a1859f07ae16ac1a684b7229e012c0a1859f07ae16ac1a684b7207a0bbc6a389d094bf1bac47f482389e613d450e802a8287012c7e08a5f1c2a124c190926114be012c7ad84b113e2) (q (ReplayFast.packedGroup 6 0x1e0e1d88eaa8d9312b422845cd83ea10bc00180691422010c1c084b501f60ba22bbce132079155651486b08a9f0eb40044521875a00aa268c01f1f890f9e9228f5e870312441e68f2106972a8c13381b902e505e66f98020828703cc004411d832a0aba05ac19504c9012e02583d7013e04740a18d0d096e02d40bc834b257245c21a8c80d1a910d2e04f811d0b32166c02583d71a1a12e4217858d1ab6050c2488179068e00140358097004a009c79980071bd212b425b903d0b2602d41a589d10316061c7b18c8f1fc90d2e2c982598cd239f20bcc09f023a1ad402583d71a1a10bc2c685991e66356c0a18491068e001c25b903d1bd2166c2c98351226639f4178865f229d047604f81430096124c05a832102f24ae435b8ea304b212dc08e926084b302d404f814302f24ae435b873b24d6197c7f8804b069645c41788259161d0d2e05a809f028605e495c86b70e7649ac32f8ff10096124c190834b245e0cec927434b8b1e0bc45888259885e0962178c43504b300ac033849082f3027c0258179096e0f5c178834d0b3a16542588259245e12f421a814306221244002806b012e27c424980b50642498491e89d1149e389c0c3911285e3012c0bc84b70962027c12c922f061e12f421a814306221244002806b012e0094013800713e20f5c24980b5064215542c58591247a293c713876b15ee1aa4869866913a2061c88c4259809605e425b89f1013e0f5c249832105e20aac79e834d241e0962178c04b02f227c414a84b7096212f404f83d709260c842a785550b16163c2c88d6923aa0d143b5920f000a4cdc933417982f2462a12cc59524c105e60258143016a05e4217903d188a05e4217809f0286012c81e849100d22b0c18a8df88483212441d4179823a012c1eb814309260c841558f3d069610d47df8e670966008490786e505e104760a1804b016a0474217903d067648bc622804b023a027c19d922f085e153c81e8555028612440348ff30aee37da08ed2310095027e0a180b504b209044ee825904822c0c0a1809f00960f5c08e834d069610d42d887830556124425884bd13e2001c0028f3d09260c841c0806b004e009499581f102f244521c0c09f00960f5c08e834d069610d412082590b620aac4f88f3d09260c8414a920f0e1a1b240fa90be8483027c08e82ab00960f5c1a584350286096424889f102f612c425e8007000a0d341c88f3d09260c841c084d100d600942e685b524c2269c4e8818b030e062438687430c4e048c7228241040204840a6822111e2480472291ff0c4e14842a190ef0a8e17b405e927e848348041208945123e235c70e8908848348ec12086bd10f622044428a710fb621c450c878525de351429085670ad2041c0a68221178223241368b8304ee3a841f345cd869a0c8439f85af16c6293c1358a7d2436207c7d89205213a24f2268c295241e2d8c9304381813e0474155804b07ae0d2c21a814304b2124425e80051e7a124c190838100d6009c268932b24c1134604f811d0556012c1eb834b04b20e044f88f3d1a8627440c590ac8703027c08e82ab00960f5c1a584350286096424889f11ede3cf46f480b5052a483c03383810b6a1344200802b03ae3aa21c0c09f023a0aac02583d7069610d40a182590922019c4f88295069a3dbc6f48493016a0c842d78381149e47fc56c85cd24012b6645d896f1702235a2e6c547178242721c0c685208e413a12cc04b07ae027c08e834b086a050c05a82590702309c7df43818702027c02583d7023a09643c1834b086a001479e82ab02863efc24884b30b990e0604f804b07ae04741a584351e7a0aac0a18fbf09662b6212cc09f0096124c1908259070128c6329873884b3012c1eb809f023a3cf4155834b086a050c7df84b30042483c24983211cce47fc65e411d828602d412c811d13ba28c208ec259023a48bc1888435013e050c02583d7016a28c46139220969729247af4a3180960f5c0a1809f023a48bc21a831104b21e0c002854f0922021c2e6c06b004e2d2a12cc11d245e0cd404f81430096124c05a83210b9a12c4518922d04b2391497388f084b30cd419085a30e7e2d8c39c8a4f04d6189c40f8bc104b224fa518c11d245e001402585cd097a0c4421a8143092201ac013854f14622d2e9958d429463027c02585cd023a48bc2aa8007062227c400284bd086a050c248806b004a1ae45188c3913a2062c3864a318aaa153c0bc83d72252480c84c8a4e940f495c73345cd823a012c04f924c8703399c92b9216823b15542a7809f0286012c1eb80b5146204742d28dd1184e33a48ea84350e7a488208eca31023a15542a7804b016a33fc4f8922d052a3ea42d48381187a483c35485cc870302d40258cff13e20e240a18f5b08fe0e021c4c6af08fa384a1c0ca311f520cd467f8143092201a47f983890702012c4f882950a9e050c1eb80b5140e0984200815f16953ea667f804b13e204742a7809f23aa483c9714e45930e2f044a14db99276103c4924cff9462153c04f814300960f5c05a832119fe0cd46dc8e4509aa01840498eed1e32098c39d86af1fb939162598dd5004136e6249920699ff153c04f814300960f5c249832123aa0d1421a8491010e00849079206946315542a7809f0286012c1eb8a310b4a37448ea84350922021c010920f2345) (ReplayFast.packedGroup 6 0x14ec3c1920ca42f02449228147043142de0038539216d42c621b90b0a4270024906c02b0c924a7a903c76115112dce29c83b3063e2dcc6575205885e3d12901c00901d303a40b2819a888724d44a388d906521af443d8a710885480629c83b310ed02b63b080ad151147ce37588f8a3e307e4016821ca3df25c449a8b2d128d47b6030881f208e47260458524a38f0eac79251c583fa00d28d7cfeb0756175a8cdc53907661e0c4d382f0a2f700847908091043d401680280209fd707d47f58020a2eb269c015516b8d5611ec907509d851e079484e4ac3802a16bc35e8717158542760b380f50335425e28489d707c226b2663c53b03f6331a686c1fd1a193db631e835d0acd005600a88f087cb40f484b4015890216e41f280150bee4aac25b85fd1ed2012c38991891cee1d5c0478021052a3932454d03d085e3874022917a902b07d4790916e8bef17fc1d5841f067a12d41ee4149963e3d748a38e772526052200ac8eb22d612041f285b9255623a42fe804b237e218400a88ad11621af443d8a710de2337c4538815114617dc58488a88bef1af4441883f10f61f6c55886fb0b7e19b477c822720861e6443185f701bb150c4e48544802b21842fe804b237e1bec2df83710cda1bc400a88fb102a232484e91c71caa08c47b6887b15621f6c10280dd0a8e09f41e28d32902b17f4713918903ea401c4f8868502ce471481f401591ce17f42df866d0d7a21ec4408883156229c43ed8a19107e337c00a88150926198c284863d07c2159a40ac6fb0cda46248d78cd3118a410c0708e5522ea3d3a331c49313e210fc285850902f6205200ac6fb0b7e0054331919aa38f2c2448851c588fe099a8dfc5fd0756107c25d83dca35f1d647f051a98756469620f83dca337462446050fda2de30f487e51899c4e1c4a331c4930cc545d61928776937f0f844df4179987e05e285eca4903ea42f44da516f84c642f61308061217945ae1f2916b25553dc6441883f10f62ac40558f710a1e0ef42a1516b90c24a8a6c4c5ff00963622443c539110d399e4a3832b1cce45961e38542a2c7108c3b091630c0237ca8b1c021015e32f285ec167004142360b38d571e9b27440044d898bfe0eac25783dc972b27c44ed486189623d3241ac3ab07b90f9624088610dda36241f2914f096e423434586f11f162412364c42f08c21b2204fc321172a027a1f2c8b712ea25ac4a086bd10f621e44418885156229ac41f8785229e0f94584895f123608c43788ef9120a42f438e863d0c7e458c41a879ea2c70cac25091f2a17b07d414982b11e4e2a74822c06100d23d7c79fc1891f1936263768861229e0f9490648359ea620d22f8c32b0be2150a1f2c4b10eae42f2186c3e506192186240866d229e1bec376896b12ea234c45b8e5501c208ac2ed86bf009621ec55887db0a8e3cfc1e28941064a005448d87590eee05ec69c89f1120a0a343884777845617dc43088630f3200f46c4876e802b038411586bf10f62ac42a383251caa0f144408a190f0206943bb863d04561dc443085f7002a33923bbc0e104561afc43d8ab10a8e0c944408a190fb6395408480dd0eee411279fc4b71cee1c4c01b8f3e9e0312b47805157812e463231dc9030c7624128a3c0431ced44de1f089c48903120447a5133a26644da8a0c6f1231144de07d89f11b1938a67148566a2670654301852d01e6389c1d59018a25327c438951258de223ea88fc6f11185120624091d6a23310bc67c5117804e13b418d4481a3f212043018c9aa22b215457088e096a718342588b52a227487c479510b810e124287fcfdf207a33e25ccc8f91206241c5cc8904a1a7002421b81f9217f017c8e44e1d885e38725dec9f5177a002270ec0451c3942c602f848aa15b154c04f504f9d523fca823c9db091a1abc7f3c5c904cd3f96144818d04c13f7e81e8b1e9f8b3f1449a4fdd876e3cea7eac31f00113f1649284a312513f0e8df8a109f533a14473454f8a9e46727b7c4f31fcd3d8e13184791d453d6e12d83ad09213d2e328869e939b019c52587388903012c24091a30a5a157c57b8d0f1e7a27346ea89f11b1a0a5c01083ab267137562968195227637546c64f3d8a5a168c34288410ba5343e687870a9e370af415d802a9dd749940154eab83f609a40e18a269d5307f47a54af79f1603ec4f849cd886a3962240d14f0a5a2bdc7548ea70902461c78d44819d4e4cac1d98485090211dc1d586cf139a43fa754d14f0a5a2bdc7548435086e45041d8848713ea05bc36785d3230e19aa754c04b15ee453c754852d1cb23bac8a08eab07560ec40b780f10ba6276c010866b230e3bb2775c1fd00d23434508849122760eac7ef80209d57012c72c80089d5314b42af4e5987660c7c2e883fd26553916034834b042a00d270ed03d08b10e060fa8069070228426fbc0091a9310d4245848900c20ea40104d0d80d228447098263092240f440f8093079a135267fc42f207a3baa65ec81f18890d861b08008991f012c2af4c458a4a0e4c2914af795ee23d205ac841016a03f257bc8f1229e14b40258af70abe03cc0fa89f5244d30e63c1802a95ef453c2d085a3009614b435e8af70abd2e0640f89da95ef21042e9862715852b6635782689587220450c86e525d9277677684d4934f192472c481f895e48ca406cfd501f9)))) (q (q (ReplayFast.packedGroup 6 0x5e43d888111062adc1f08ab114321eac00b8543158a08b405380390616014c196800f10271e3c3ff44118d7a49a455b83e11032129489643e190f6220485d8ab110e2286400b85450a8619dc56280db07c2104418588129343364c8734391890200542da85b306e247e43fe84150bb6048c4dc80710722268435e8ab78c6221ec44090bb156221c450c85450cf219dc56080e3034233124d0cab7002a12042d985b5024647e43fe84150bb626e4038839122822cac43d8ab1013e150c4d0842f1cee364c0478b1f1c66123c27e85c91ca24c824d0c5db16da26e403889a0956f005424085b30b6a048c8fc87fd082a176c4dc807107220dc427f8ab7165642ee318887b11022ac44388a190a8a150c33b8ac501c60ef49564ab7845a1afc43d8ab1013e15142a186c9134327244a1439191aa35b41c888cd0d7a2db443d8881156221c450c86791a8a2b040be886921750e461b884ff2562232423086c913960e444628ab713414ac635e8b6d10f6220455888711432150c33c8677158a0cac0be92ad87c2377a8a0c493096e27c43058818882b1ff48fc8481002a16cc025841522824ab489c8d42a55b1b246fe871304d637bc8965141882a1ff48fc8493096e20666fe8b892259105602591f9090200542d988192282007400f83ab24ce20d420a932b0d4a1aac89c92cea283120400a85b323f21ff4025881922da45049339202a2834504901c76b0e154506364871304d627b48a048198ffa47e424080150b6a124c25b84bb13e21af443d8a71103229f44719203165e447a901c16713a2480a40cc4b10d7a22143c2887b096e124c3b5927f223e206449d89111a0623ea952c3c908520fcc2e8520383c6480a951d28d00114a5611688c2a51b059c754527f897627b4386527d89761c2a55bc63110f622045588871143219dc2018631013e2ada91cc919044e2342796d1550e391ff647891f9090200542da8f2d053a08dc93e92390f4f1c4c3fe87a71a851ff62ed87fca4fb47e4796829d090200542da927b846e48e438985db16da035410b86af053a085c10f81f7053a1c4c30489b90c16313c93bc03f1dca4a5a627c061189e3faa91cc237053a12dc4f884bd01ea48e2936c75b16d53cb68fc801524da1dac8048f2d0e1e0a4c6a14f2da012124c37688e71e5a246a936c481002a16cc93686c9013e283444089a2a4db47e42588481002a49b493b829323ad49de38985db18362db406a91d703ea49ce7af800300d2383a936c481002a16cc8fc926d06630cc48ec50479eba00748c482a5042e087409f803f01060024246853b0b92034a198c4b1003a4624152801b03ea018487e8feb208e06e4198526d896226e4025871309623c0c713870524cf107441a5009a0123c0a926c87707c920ce00c88330951492e0b780d2a47b1fe4196523b8d3e36142ea5207947e00228e4c0ff019203148d75145a28a1c3a8b5c32501bd45163458712802b005447a513d83f6099a89ac68d23922aba6a6c0a11a993f6e0dc826294d3012c1ee484b90962e5a3b0c15f04c102b60f48d890ec2481c0568abb015e29a40104bed896e2c747b4870b155e2fb404290e71ced145e28b907a9f0f3f6c6224f35987e19246644ac380060122534c23701ea0532430cb8520e500564788861002a29a42d78ac29a67089c8714ac38d7a135c89a4a6990c200542d7848114d221846a180150b5e218489e8ac3090200542d788611f0e2844699842f163e122460b80611ab61a2c73b8f8b008d34ce2d7866d228a3c2435e86ed10f62ac437d895f12823d5c59681831e6a12942508d32a28b45ac3ab8f049f0f124c25b86bd1c0621ec376892f1f0e250279ac87b14e245ac3768a0b128121864789145158600542d7848110c248ec79a522f93e211dc23c922ea47716bc92585fd009648ec2178a8f0e261c2c73b826b0d26023c41a918900420a5488f86f121c6089c47b523b8b7e1bec2d7866d24761bc447c88fb0d7a0ca47ab887b22a22f04558923d165948ee92586bd10f621e45588a7115ca4b6c92688e70b7e1bec3368cdf2476238292fc539001148ee5058b2d149a129491d524d8bfa1d5c6c4871193da1c42925c5fd092627c425b847708f21af443d8a71249a48be14a8167241e1ab41334861a28a2b0c00a85af0902218479ad22f12d134ae378890290c316bc9278f350b7e1bec33688610d7a21ec4418ab1107e1bc4473925f11f223ec1948b2d1eae34ac925525f8bfa1c2c389868516ee3d74508925b998e002279ac6bd10f629c42498f35249b1bc447c8a0b11f54516561924d10c24512926cac3249a005292bc26d044e0b62927c5fd009610bc25b8b1f09121c4c7ae870b1cee0eac342899325260a548ca524da49a21848aa524d8d7a220450c85af10c245ac38b8ae0a497454491d516b89be24a279ac9f10bfa45ac79a5247812e00aa91ec3c72477060c6994f358bfa466c5ca829503ca480a561cac311e1144e256842f08a239dc0228c3f004205240f2851295872b0c00a85af0dca3cd291bd06722dd48ce2178450a463012c7a2522f96f624aa913cae516491d866c481e9046e1d8452482fe9b1310846c44ac3958623c284ec6012139480e0b38ea9240548860308046992f0a3c07a81f5042d29a64b48c9714d224aa62fc81f18bd42c68588008a41b) (q (ReplayFast.packedGroup 6 0x317c35286ab0a7203644db85af01ea079465e8ea309ea00ac0b081c3020e23743758696997b0ac465e802b24ca09ac4c7893b212a24424c7c6bd10f629c44c7910d11e5263e3fe8a0b131d317e3228d5718bd03662dc8011002a19140bd8331002e1af443d8af900961a9429c8d2b056208d44d1901b110221e43f7878114322b9406c88e29a5700547518735193e1a4c7c04cbd89ea47a262fc7830ba6174495e818b03120ecc0048ba3886e47c4503c02b09ea122a0d2c6a70e5e027c24540d994e22ac4479910d140e48540d288df0be20c942a086eb1cc2036445341a5a3b6485446f8a590be21bac730879f034a229a57cc13b002a19140fa8af9003a006c03088151fd63a2c16391f502de3f0c7724af983ea04ec00a8277213a0a3c946804924b909de02586452662008435283ab106a47d434987348277005c00a83310c8a04ec268874d15f22e8c049808d151209dc2e985d108ee1ce480782c324192e8e26893310902135257cc2bf0e7211e44da43318e7e402209dc017002a2be44a3813b0b721bac19888fa95f3005c2498015027616e41988bc10ffa0ca44c7d21512e11ff68f989348f4f024c3569216866307d41988093242d0cc626886452662135435286ab0a760eac2ea816d06620b1c056879d9ede00aa198d3310d4a3a948198ea28277005c26880150c8a16bc09d83310122024c13b85d31f1a44fa198c4d1002a4cc426a833109031a941d59012827716bc2688015239204ec198801d048e45ea198c6930b5e0044268804b002a191499884d50d4a1aac29d8539075617540568ea3193e3e0213bc6ad0a7603fc922413b83ea4914268864526621354352841f17f604ea056c729209a124200bc0150c8a13ac3a58d890e7239bc39986a50d5209dc3c191870ba6005c15f8a4922c63b6c2dc8217029602b213bc68d187e18042598c5f197a020424540178e96191427587330d521a947378739202a461c2e983b3013e122c00b88e2813f4a4c12e82c8802f124c40f818b0312085c10e8221006e2a1200ac015002e262c2408973131e25f48fc85b50246027c16a8277130a0cc44a4842f096e1e7446d87a7183608b477f832108b2364c0238e33091e001477147a7802e1e7446d91f9090200542da812312fa027c16a82770662252425b842f131e012c389845904d600dc11691e28f3b47e400b8481002a16d4091897d013e0b5413b8331129212dc4b9898f053a08dc3d343319316261431489730bba263c35e887b11023df4558887114320f848cc867913a60c940be81d3017a1dbc3e94277813e0b5400b833112ce12044b9897d002a262c4c791f90b6a048c3fe88db04ee176c4dc8071045a2cac5b6888101c621c41f08cc50f3a38421f0ca1910e218d42b481a10cf109de04f833123f2005402583e1002e1ff446d8331002a12044b9898f23f2252435e887b156229c43ed803b045a2be489c890d04ee2b1406e4af991b6376c4a44ac584121504220481982ce4a347a647fd813e005c2408973131e47e400a85b5053a49ea04fc0170662259c240897312fa00544c5898f23f216cc1b885b50246248c3b5809f130a177431487fd11b64c2457c8eff108e384443d888101b6038c206840714e221c450c867917460724185877324791ff64c589850c5225cc2ee898f04022adc4a486bd10f622047be8ab110e228648cc867913a60c940e780bd1fad027e49189732012236c9848af910f62ac404f87fd0bb626e420a88470a8601c425e890d04da478c01b89c91cee25223fed00911b62be444187ab10f61f6c538896712e60dc409187df129212dc38543318902005c4b9897d002a262c4c791f90b6612c4198875b159a236c11686bf10f6220455887db10e2286404f86c9129200ec76287fd130a17743148ba313a63f3c33c47fd9032176c4dc807107210cc627f8481002e25cc4be80151316263c8fc85b306e2248c19889850bba18a43fe8d2b11b64c2457c8eff1c2222041de8ac49a572614491898b12e6263c69586c9064208cc77f4d2b9246263c6a18c1b12e6262c4c285dd052607d4119884701aa49ca3fec9850c52177449184ff06e2012c36489490ffa236c9848af91dfe3844440832b158b21c450c86791746072489b47fd89623e2c6a14331802e248c2408973002a263c8fc85b30ffa176c4dc80710662236c57c887b1562027c36480dd12910cc68fc8481002a16cc00b898f0ffa0cc44dc47fd924612c402586c924ce25248c488db26121ff401d890d04da478a55bc4b7085e1c3c38582931c4e0f641e789a1a52e39da00bc481002e23a240cc75b0962012c9338fe08ffb12c4025926720c5005e00b88f0882b26e425e841193de1c3a1f0c42f096e39dc89c916d07564a5a00bc01722b21ff400b801512ee12042d991f9082a45042ed89b900e20f8440c88d1045a1afc44088710cf221e4535841103463cb240cd1f9002e005420a84810b661ff48a0897707c2176c4dc80710c721046468822d12ba3dec35f8883107e21ec55888470a86038c8aa8cc51b2e1e7a1f0c9b900e2234411686bf10f62ac42ed8391127e10bc2308de70d9237d402083331a5644040044391845a1afc43d8ab1108e27242a14017890200542da85b306e21ff420a85db02460e449348dfd093a104421c80170d7900e622a89a12465) (ReplayFast.packedGroup 6 0x39da198c0150e7e005c09d82778b5e281a09dc09f085e0054454903d13b615c417d89b709ea484a04fc0150c8a0cc42d7813b013e1d340f4869f0e2209dc221c44309e61092388c01d003e1202221c6450e661ce435290150f0635e213bc6450e9a13ac54c8fe30e71027e19885af002a191413b809f0886173c7b78b6113e212ec0f284250d3d173e4d08b8a888712c47b4409f802a191413b813b066216bc00b809f088613cc27a802b03be1a7c91d842502c2007424044438c8a488c39c409f866216bc00b80150c8a09dc35e887b027613ac6c48e6f0e661ce435286a9202a174c8c383b3013e0b240d28ff90926355c0048035006e173c22189708b9f29c421f85ce85f714e41d982fa8b9f1bac47d4277802a04ec39f922482770cc42d780150c8a04ec3a681e9057e3e1434f87390d4a13cc2758d790ba104ee00a864502761cfc13b8739245e2d8213bc73f058a317c35389a10e5e2e5209dc017002a191409d82770e6a1ce435284f309ea45d213bc2c5058e317c3528c38827719143a5813b0b9e1c4413b8061197a05b45018ea30d4e276a388c64518d22b5c0b68a030c8a331c8cd8ea300121a9c68645cf8e960b1416387230e5248348cd911b18d2002421b81fd0d621aac03485cf1d510cc600a85b90e220a2c322874d1792263c198874d090242dc3228bc9241a1a9435386a90ba6403c0b892b303c24b44004498f8c8a1d345e48df308322be435292cc8517005432282bf1f0a22a435286a90ba24cc41d5828b22dd1c4600b8015131e1c445c5c9f116c1281e47986eb237a230c7d188f68e23489400b898f0b72012c00a8a070e7e46fc4f88710940f005c4c780150c8a2e2c13b8061140e31e45d184f317a2005463c8ba309ea13cc3228729174e32f62e986ad04d131e690682c70d9d2e9e0b6802a940f1a943538783134e281a5c5c0150c8a207c6348b8b174e3dbc5e8ca230e692e9e00a8b8b0c8a2e9c00e83ab238e4cc42ea86ab0d5a02b47b14ba7802a2e2c0108061174e3a8c5d182c724192e9e394847722de1ab46484ba3802a3a8c51183b113ea12425c5c6450d4a1aa43c185d114460f348b7498f802a1914454898f0e7e26847b787330e6a13d45c5847716c12e2e5c5802a9343006c32286a5204e062c5b1498f802a16e44c788a90c8a355c08082a909a226845448f6f0e661cd427a8eea9513191400f86a50d4e2e9c3c185d3257a0ecc0d28ba30055268600a85b9131e134445482a90c8a355c080801f213205844d08a031eba47ac75149a18c8a1a9435387210f063d7424592930055263e32284eb0e96108c399869f0d4a31e2454c015027719140b385d30baa0ec451180d98d4a2f447514017802a005c21780d9187e180425c80450a2622a422a8d5b091213ac23740d9802e012c06c813b0a27006c70e413b8b5e012c21780150276007c1d584b504ee268209dc42f0c8a008484e85131e8a079484e86451aae10bc09d818b13a2278c2ea80090d5a11fc0218034827703d46ab819b02c2048409d898f043a07e47728caa931f010c0098009029a083c646413b8d4a1aa42e8821d076646e206cc04b002e005432285b90bee1b2409d801b01b21d345e48a4903ce37cc05984191c120c0a09dc8a90041036600a80170b72012c2fb864501b204ec65e898f0e663dbc5444cbd8bee10bc3228459136e451c0a4929709ea0ecc909413b8d4a36cc09d498f802a19146ab898f1d4a3a8c544c4f52591263e00a872924220024123889282771a9435485d30312416206ccf21251a423200bc01501b217fc09d80168f4f1aa410c413b8276263a198c7351ede382209dc2bf1029005e00a8331002e191406c868b0d7a21ec4488ab10bfe180461f868d0d1e176c09d85af197a1e9c8f78b4b04d634ac00381f701d614ec1b58c5515121cd439984f515764c32544c0eb03ee1a9c10e8f1f252e020c09f85c9151134ae6cb8d2b0e6a1ccc80784f5016e0254242805f24be17626cbc03f13e649da695c6a70d5249dc95347a78c0230fc34586450f4e34ac39a87331ede13d423b85d902d6403a695c0930d52485a65ec1f50522018440a8e8b18be1a9c397921713b5317e163879c8277005406c813b131d2d2e38086eb26392a26353848b09ea1cbc975498f8662489209dc5ff0c0207d47f58f8d048e3c7a06cc017002a191409d80d90e9a2f249068b4b0b5e07a434f898f003a10944fa89b6931f19143a68bc9131e120414c80b315111206998848100412f261618ba389ea1ce25a5c015002e0364025813b0b7246a45a58011131e006c85b864501fe2e8c2e9900f1a56002435492c097471d343528f6f17912d2e06c804b027616e48d480150e9a19140bc841916962f22443c435110d2d2e0108a490c8a1a9435485d3257a06245d18b4a97931d3484f8af99c121cd24c7c2bf1f0a42f435286a707562e9a06cc13b002e0054198864515f2036400e801b216e317c2d786bd110a1e14869800303ee03ac90684f52526122c3538c011d460884158898f128e24ec4888bc911f5317e00a864518be174c57c80d9003642dc7c68cbd000607dc1238c00997b00240fc803f1805317e57c80d9003642dc35586ad0a761a5e85f800881b32be409d804b002a036499880210d4a0eac41a86932025036600a8331002e2be409d86451aae))) (q (ReplayFast.packedGroup 6 0x495c13681c505b635f40cd807502b2093402b87b10ef207560ea8bc1065623a20eac93d1ee224ea0aec2b1033a31c4245805511be02fe63688c11d26495c13682db1afa093403a80bf02ba1f443e787cb0f321edc3e980e703aa17b42a1832b11c531c64f887030e0e499406a88df18db2cd44604c5f923a09b446a46f98fb629c4558890111fe23ec46188f70df2089c66f90431a9e1de262ec42f096e122c0bc8f5d091201741d58c3993724a4a614c3fd07f23f525e8c027004a199a5e4c02718d92e9e256877697471c9c0514b8b89224a7495d4b7394e23e625abc65b18b92d4e40f8ff909112cce2e1805d09192be6235907a95af03dc6a54a9998523f1472e8c750d1917fe29685fe951312e481e8e2d1a9606242e94a4b876221da504c65b22e1281e1858566939b08dc075821e934f07dc8bf498f87562822342c01d07b64c9200bc01711e109de39f8bec81b3194c1608738802f005c00a82770d0a263c27984f51cda036401546858c1a1a124c7c015002e09dc736852d0c8a17ec78e919b0ba60c8c0b7802b0f070b1c004869f886e3432342c73f1a1d0c8e296878284ef005c2d08015064613cc27a84eb04ee183439f8b6116c627c425d8191084a292c34f42778646005c2d084d704ed0c8e00b85a1215a0054191860d16a61cfc2ba922d16c22d8c0d589f1097606440ca84250abe1a7c35286ab0a5e194c751802b076e38f2191c01506461a1439c864522e1242e24592470a4922a688c8b1e8d0b1a148b8469781f640f47a24685802e42b400a83231d461a94345855f0d0a1aa435385d30ba23cf40c480c507661a5c998432391e6005419180168d270f342484323a15a330c32285fb0d25035e1188b351a72354406b83228eef2c7c73b809d23291a4e29691870bff174c76d855e8beb0b1473f905b0d5227c423c8e12883327c430a8f0681b303643458c3f00c2106206cc16d0ca60b144d380d90ba917ce0fe85768bd30ec4057910b136d173e1d8924c8b7317f42e745af837240fc23b8f688aeb1cfc32285fd0b9e1cca057cc3f0f05005e4788017161217a2040c2bf1399005e00b80150be602042dc925120b643a44f84017802e23b2040c693002a17cc2dc80170cda02bc2d78dcd10f61ddc2ba8081092649442ff45758b7202bc2d787770d26005400b85f50dce15d44b847778d2a0052397c2c518bd15d66e6887915ca220450c878110f61f6c5588cd30dce15d44bd894711b222f473383251d8e296401e8ce48beb373443d87db14e22ac4336896b11a6257c4a088b70bea038472a86fb20b6151c66f89f1064a05ec3bb4711a2a220ca057c0150b7202bc34ad05b13e2185414a8b62815f1a4c35e887915ca220450c887b1562005c47686e7015d1a4e2f98bed0bd1110e221892a8aef11e42bb45f59306234c48d89410bea1a369a589828bff260c469891b0bea25022f9c0150e7e17a600b8e6c8b73005c2b5c8ed09031bd446e4443964a25a21c9c903164a23e2198c96915c224aa18ec93f15c224920d5c027005219441648738827f0014003831d179504ee29083b68103108c2758c4518e204ec353848b01023e1a09dcf6f0be60074040831a815f25ec4a38a5912e2179c49a91ef06ae2b8419485e90ad606ac8a8879e813f09b46994017802a191400b809f0d161a3c34685fd187e17fc09d80af027e0afc7c290670d5245ba057c4eb096602bc292413f802a2f242ed833109e60e4c01582c10e6a110c35386bd10f6224409f826b169623ca09fc2ff0606351c040813f091e17240e14443885e3b648d68e76872702340498fe306050cc65e48e6f0e720b048b991e48277027c3008c3f0d1a1a2c00a813b066213ac8f64331802a027c345813b187e018420c86450c0217f400b833114060e4a20cce8b0d522fea1c9ce6f0e66276c24886a918d23f9a198c09f187e04ec03080150c8a180421784b907ca26dc24784f50ae20ecc015828b858a496a13bc6bd10f22b9494386eb11f221e45728b25120505e68e781a48277027c2fe9224813f04ec14580150c8a04ec3a68bc9013e10bc025871102f226dc0d284eb04ee00ac735839308a109de00a874d0c8a16e422181e90d3d0696217848b232a11620bcc0150e9a1c443228bc9095a12e481e8179088610649648bc91c121ce209dc09f06622fb409d8015002e027c19881a5115213d427584f30e22191413b85af0056483408082a905f6002434989a109011a4e15486451512499439a42778b72109434f81df0055069600a83310e22191404f8017249e1ccc39c86a5230e40542e983b3034a12b481e81870d3e09dc2214331813e012c00b80150c8a1cfc3a5869302760aa419885b90e5e13cc27a8729241a22a417d8835005610bc004869500420104229c46f08a51a5634a898f02c22d5a397c13b0d26027c217804b002a19144858f5d091620d4397490b802a1cfc4798015002e012c04f874b0d2604ec19884b50c8a40f46ab890b140e1af443d84b9110a1e144408a190fb610bc52f91db0dd6230c47b8b7304fe089c0049293040e00dc54c8ea30d5200d254cc2b101564302503c02b18aa1e0c18c836a9217027c81e813b002e005435e887b0fb61cfc154898f01aa49e490c892112162ccc46c49a180be0104944498f82c24262454c4f509e64b2a397d293232a) (q (ReplayFast.packedGroup 6 0x2744778c79097a306413588c111ba237c6428ab5115a371c4584c798e7a2f6c38585c309192ad60e888e901c22ad262fc8b9120e235448e8c5f044631e26a8c8cf0bba234a679c0331c551f2e3e588a2961f392c2db91d9244a015c39e8ce917b61acc5818b131aba33cc1618fb507f20fcc6a889f10e12064c72e86d900220e6458784350345397605983069c9738a4912805723b21cf435985ab1612391e11f8e3d88d21b7a715c005086e1ebc2484e29a44a015c8ec873d1a8e40245668c6c9aa31cf4674870b1836354270ec4bb13e2389c0cb870c9c130214045831b091a0fb42924df59ad22b5c7134df396d612c46ae8a7d145a0f5498993249bb7236c49b837d117d36ce48186f112f9365e3aa8cf31a8501f603e89289b17236c49b8e47117d36263a984b116d61c2c71383cf07aa4c4c3424d79906a46226a8d18326492b3658187550472357414e8acd13e234ce0cb902b1a66085a6a3c75121d227c48404d39a0fe1c3a699c02f0091214646a88cd118e45f442888d290cf26240e88965218a392c4334d2b8de2236a687c329126134364a1896d164224c2672d26f1b8d32f61ed862498f33a0c4a14c71847231b63598ce90e662f247da4bd584722f5262ecb9d00113116934862913092fbe21784ad08c611425e3c941124a3d0449d48539c56159a03ec32915c22fbc42985ef0bda01f25a9c01d003e0eac2578b53264929364b28989126a0ca41ab840f1b422f1c5f384dd100e20145588a51149a150c57081831f3530e6373895e95970ca410c8217006e03545654c1f818600225e5c0ab00a52e9e26f89fa80fb29c421e807d08812e2e4ba86e712f52cce21784b7182d2b5e30b927c95372e9c39c407d80fa20ca4d3c945081e25e43148ae106ae216442a8857107e21bc26e867b02fe02ac0e48d8b0a1d11ee4f8847b0c164a723f2cf5d2576122a3ddc7bb01c9015e02b88f08fa71864078855e8f9f27c438180fb0abd1f2e5bc88c48f6f234c59a891a8f631bd445b47af87f20eda3bcce770a262a543b9ca9b0e251be654a87130abe065415346bf8156257a2e5c0070a5e2f2a2e3c4b703490e463a084b100e62f442e386a7086e2dac39b8edd07223ed22e3c4b10e82305a1c8c3f90919015e02b856a849b1bd4476424b98361c4a0eac6f511a5068e0138005075a01ac248419f919e3bd47bf88d4817f36342458195010a008202bd225002e015c2da8015245a14b430190ad0abe03548998dcd11ba237c43d87db18d9015e912801500ae42b4301852d15ae48b42af89f1216e03e40768d8d054e02148f34057a44a005c00a85b300ae1d042588c4500e6196c32e9247091a01d62e18eca80e712c43a08e6f182d015e9128015014a01d43138017244a067c35586af086a10bc21b81d500ae237400480bb01d6411c4dc8f5f0096462413583ab106a12342eb840300aa056447386bd10f22b944408a1910e221ec3f28a71049a238c477867b02fe068c47588e914b21dca02bc015244a01d432d865d033e10bc0ea86bd11061eac43d8437086a005c2d9837102460e4493c802b0012015c3898b331371015e05d86270b7e11c413588df0d7a22143c280bf0496015c03982da87231f6c5388123120223fc47d88c311ee089c3ef41d5886e10d44f8847b0c16307a0cfc01500ea189c09185bf244a1bec38a8471033e305c2458f5d09121c7c02a85cb0756170c358804b231200c4004927901761afc43d91190df249e42df88df017f230435f887b0fb622143c2888114321f9455880bf056638a4475419f802a01d491289f10c16067c804871f0d7a220450c80150cb61974025862700560754443834f0ace23aa0ead0d70b962e2a0cfd225096e124c00a85bf0df61c5423886bd10f61be493c87ca81cf3c444714075a44a005403a80a58e8633ca03ac015244a317403a86ab0d4e1abc21a84371cde1cec0ae80a501ce26e400480eb208d039e8c483ab0ba10296091927902ba1af443d82b10d5616fc37d871508e21be407385db13721c1405240e788e21c5437d85bf0d7a21ec37c87e505621c4c2e9826b180e05640c5900f049a008405d807111be015e35e887b0fb631b435e88850f0a3a4c43d8ab100ae1ebc3d887b70ef2039c0ea814b87864592052c071014a245c48883911189029635e887b00e222143c287e514e22ac421b8435014a233c46688c90012211c66f80bb1d261e543db814a814b1aac13682db1afa029401b809500aa121c7dd824c82bb1aac4f8847b10ed01d603a86bc8297233c072854480eb00549128c5d002e16cc09180750296122c7ae89b709120eac8c489b90b8e172402e805f001200ac08989a68297402400a89f109761c0c38380f50096355c0ae802708523ca4443800903f2085c0a58f8082bb03d40ae873b0d4a4af4525802a82bb4994164407590f61f6c5588015244a31742df86fb0e2a11c437c927900ea1a940ae8dc307620eac1d987cf0916067c02e8c38833f23044718d5111d203742ed92b4817f09b492b80bf033e09323e7d27909261f2e460887b0fb6237c59a88e31a9e2f044e488e882bb305c4f884bd1832062c813407590f61f6c93c84710e2a1bec2df86f9110a1e143f28ab10e661cec158815d05921ef424989f10e061c1c46f887b0fb631b406a88c1110a1e140bd887b0fca) (ReplayFast.packedGroup 6 0x180c480867710de212442a85431c5e3db46b7451798e200cc27584d71f6e365c3ec42e389d2119c29482e305ea1b8c36f85b10d4e145c247836f000a312a3ecc75309621c2c387826b11c629b437889370fb23e6a536c75308ce176c3788d431246180c4b98a6d117e16c479886da9f7717f46a14e1988ce38627dbcc7100663e162758f849f3727dc4914f998c06359c76d85d297ff3a04015404d8d422ffc34d403398e2013446e803301a13e1637591ca806713d4279802b0e921acc16087350cba08048b880331aba02ca740c2c11f6d00ce581900324aa1d2435982c10e6a06d41828303047a29f414f8df3020a0f3c733848f00663b72253cb2f094e27226acc02b19c71acc1608ba18e8a194c39a404d809a23725c9cb25104e20ec5b447b192da24c41948b2513f61ec4412485b91d23684470404d809a238c46f88ef0fc2239a026c04d11b91ec65588ce30a85013663888e31f0a1ec4100885b14722d442d6804d1a85216e42d89648f6331c44718f850d6613cc27a87450f6228e45d047b198e23e14471874509ea13cc35984d71742237c3a286b304da2e4c2348be10dbe16b411087b1088620943ed89f68fb3489c3ec4b938d661d142d586dd044235643d8895b0efa124c37a8f6912d51ec61368b930e163da42ed8a6d0f6135663a2824d1ed217f432289f103ca1a6a5d0c965124200ac1368d590ca62e8251cc7510b3e28e47408e4a9f1b0f542144f87998a14327c2c6fb0dd623ec47b931d11fe135c3be4f8199be38bc4eb8d3b1aa538be2f78e2e9ca7088c7294f6380ca3d8a7a6c5fb1e9937b60018dec94cb08c453245198ea614623bcc7cf0ef11c263848c72988b19b46224d19a1be34627bfc75721d2303484048318eb620c27bdc6550d661d1c39984eb0a6613bc39a80a1157635c401581b90bb2461c1e78ffa8fbf08943ef4c258a5e3092627cc4f00411a5e21786969ee301a48e24d59844a3562428c56310a12d2e37d8b4a9ec72d5c9724f4d8a5a4c626f6d05500dd14662318dec8a2f146428b4f41896e44621a5c1f506953cf629b91788e131c248524f35803e40da77dc4a51df5383e0fa8e0e951314b454445e989e617a23e7c7cf1be906ae39f81aa86c327d41b04f2d889e4b5a794c0a123d13c7600390d09e23001c80e4b75892a2dd2785c01b1e690a2e32e828a988b158c62245718ae22842779d2111eb93bae0508ef29dc707dc8414e918d6e3a4276fc52b1fd93a8e1ed90309d4314c47fa4e83885e405a735c6b71fe132c629d8cb081b31d3406c47d38a621f4a039c4eb00e50eee25b9232861b0eec1864e678d564b5272ec3fb06d11bf635b86fc976f14ac5db425584aa4bd2704c3111dbd37ce0cc8f0a821b275c3c889ad021a1dba6edc67b0a0a0b726b3c6031acd362637a8940821b18d408685689acb18d475085689a9718cc4d64c79856e18fc38e4c71859e23c2191c5fb0645316629686030ab2352c2ad42cfa3ae0b3a589c52d0c0644cc2ad42cf859e23d2522c6ab086a2912583c3cf0c3d1b4648a891b072a243a342c4b11b122dac38581991be6301c70482a686fb25b446a893106fa22e2324cddb12e50e562ee8f36809b1d447b485fd0e1a27c40c589d124c6351c2588685032231641b7869b0c921a8c0ca84bd1612013446e8b070d4a175c23f8b510d521a9c35286a313a20e54368839d027a034c90e43958dc60e540ab4b078dba1b6c11f839502a2048423d853b22ed28e63a88d690c1a392c385852f13e206540c88bf521ee1a8a342c4bb097a27c4557870d03220b863518c5908490b3e91280570d661cf436e8e5d059e402463842cfa44a015c359873d0dba08845ed8ce903820ac416790030592027463c84b11aca2372167d22500ae1acc39e86db1cba1b746748bdb072231b47da8bd1160e2c0c11e8b1305c20fcc1fc8685002211a4387839b19e60b3c51c92629cbb48942ba856a9c972b5c3068e249acb237c47188c11aca239a612c559184a0c7a71ec3cf0ab1358e292918d09191fb68ea8dae8fc309b4055803b044a371c4fb8d6305661f643f087db15ca20fc3f68c0b05be26b40e78d3a979b103c5e64e2988d22f826a5d1d51a034b4c76d85d699cb2f2439d4be78a5e15625d3c6b31e192e4e2498e82964325943728966956b00b4041804890b7264467289208f5f456c3be89208f4f240c375897a863b23d44708ba711d10a6e1ed83d30d4501f614d80910f4d015e02b922500fa10bc5f984b70da6115458f84510106012c4dc92d680fb489402b91d900fa167c18e873d15ae35a46748bdb182e1c2c21a8603152a1ebc7da80850cc90c7602b807d0b3e4764912873d1ad248b485689f1032a352c636407d80ae48948ec873d1c5201f42588b6b1d96066489a8df3054e0e440428c7880fb38a4912805723b22f6c39e8ce903820ac431386b30df611c455a85b10b5a2c8463682c9013a31e424984bd1832392c4758b9304d638f4110807d120224f448b8dc712b501f618e807d1ab22f9a18ec8fb1276244418e885b0f0a34025f3cbe7121d2e4e498894312da0ca45708b930879392e46888d51192233c46388cd17cf0d5c2078be69643015c55a91d90b62489439e86b3047a38f2587c8c9119e2c844634ab59c52489402b91d917b61cf467481c10562392c5878c6d0592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c280405391c6030408488a110de20ec35d805301a114067b2867a80a7048c42a803b044a02ac2808817104229443d687e31f5a014c00787890ede15a405e8b8e8a0302ac112803b024614fc2808829105a28643d68fad0f51140674281230a7e00ec11280ab165e2cf42508321140e302c3bd88590f56014c00788130f163bbc69d850102fe45323bdc53f1f5a0cbc3ff88f509be31e43bd4a079472308489848558f922e7a084c8df021223023d4cb2f167a014c25088128213239c4718c4b018214fc69f8827103621543d4803b044a02ac5978b3d00a612845038109164a2c0426f88be8213204c0848cea9a7f03044718c4b0246215441387a9103614fc01d822501562cbc59e80530942281c4098b251a73137c47a4813801e204c1974c4b989623025eec35717b9312e35d80d101821f244798fa911c52b363598acc9843167c0ea4b9f9d0a23ca566cacd11a92e4e7b7885f8056206627a880f858e1cda403cf6516b11f3675287cc8fd319e43f882de8fbf14b41458b571f891f367c2802a8f931cf43cdcd69094f2b5c4f640c19182030447443a59eca1e1416e40c18182237a053c0a70a150b5e450886f10760b5c28640c1818223aa16bc71d05ae19ea060c8e70fbe238c06084a70d7603443f4879b09be18c477d8da11af60e9411188068f371bec1248471117e088c40387ef10de1f342df87c909ba203c31a879b1359203e0e882230a0e19ec2ed850505be0b7413582b10e26308c40c89f08f93088c0e880e11df6203c31a86330f9234fc717879e8f9321144278ae50f92117c2b28128901f3bec111880710de141c6a285ef0f2e1e42403c7dd1bb91fa647187df01821fa442f880f126e368442b84dd100e20145588a7114a23e048b48f6715c1217e40488e110af0d5c5e247e991c61f7c06087e911ea203e26f8631101d20465588a711f011f3662287cd09be203e77d8d7a8f9b21bc622885f130a17743e647e986e2048c1d247df989623ba283ce07172d030647488c1094e1aec068873d0fa210542ed8c4b08e2237c06088e6874b206c3d487dd0fbd03064718249101e1fbc41d885f10de23bc06088ea861b18bc3168ef081831cf4408830d0fd20e94203840d0a0e140424984a50e1e09ac5c986290cf2215c0e780c0972722dc1118c20874b2f7c33b8629116d0c3639e87e909261284252870f04d60c341d24a4d839219e2408c81117250e9625284a1125e18a433c8677039e101c28083a4861b1acc2d886dd04422e7c0e781c90156275c6bf850d061a23b23f4c6b3165e207450683e11c5e02ac3f4850e9023135c7e8862717b5203e40d8d55109203723f4c0ab0a16331426b827d1d6e1cda3e8d27f0e15129e62586bb01a2129c46c86e511b61acc7db91c2894f312c2538d3925562642253cc4b0d76034412484710d66129c4b2897b128e24844b88989149a3edc4c18c831f7a18a442f886f0f9b19e433b81cf03920c321d2c85701831e6400c835b0fa220441d285c1018215a43f480dc861b101c31489ad198a1f34407803d1df63554593830d102e170452880c113a53f160158fc3858e3e127dec7dd0f52206c424837112e226244b2898317721f7a253c6b318961aec06884a722463ede6da8f9b94463e14745c02b05170a2c0fe80691d15129e62588e30d7603443598f9b0bd6129c44a88e70dce128c3808ec904d6246c6da8a2318462a84015816d1d520a2a550c02509ea38643c144a78bd621242a18aa11036129a7cdc9611d0a24727c2c02509ea019c34f86cf001238661d982f0851719740b6828b0a720ecc2ec4db589e63a941d8865b147e27d48ce849109a232f412e85d49b671b3c00447f98ace365c1ae87f89b2f2b842b38d4506b60cb26bdc85706ba20ec43788a11d9a31e46b7c7711af61e4269cc6e51642252449189731316128c13f85eb0e022254424881b235638e45504d2b89a232f2625c6bb01a2312c20cc75108323c12323c3b10c8e0fac9034c7183fa31047098fbd0069312e46088f318961b9463843eb8a720faa638c94912ce3a144914c4b8d760344576c6b3159b2f643a28f6f20661d145ec90fb19d129b646e8a6d059e13ac56684b10ea63c0c6a14acd9f0a0b3a536c2cf09d634aa3ecc60322662c4c856855e82a727c4245412182ae054c0d881208f631cfc87489f10dc734e45b040d181a223c20eac52d1b69034606886e303aa1ec4566918a8f630b3c27984f50e921acc11c802b05821cd40da830521660bfa0eac8c31a560b3c46186b309e613d43a48fe300561cd432e81d481a323ac46e86e311c603443ec82cf2492135c359873d0f62239a42dc23b0b621b723d8c8c1201237d43d888df11de23b447488a50bba18a442b8b7906b621bc43a8849107e179c2a28ef901bd1ec611d86dd0b62216c3d847d9a492351c46046e3806623c22d7c5af1cfd18ee25887530c061c2a28bc9730c062612171c05f012900ce638803309d636cc638803309d613a427684d70a2e23ec486802b0dc61d7c98b84b124aa400c5818b0924da240431d85db033229f47e88b0707b20f5417188f88dc7067448688fb04024c5c25887530e161c3c0cc82a700e2022c37188f9164a20a450c87d915da241a3ecc5db11f628e42fe89010c763f42371c5db0ea624342338e190a52241c20186311a86) (q (ReplayFast.packedGroup 6 0x39b4335c2bf0e920a347d784bb0c3b428c384431d80a6453c47388e3007e1aec06887551f5e2c0c4f881931aba014c47a87551f5e124c30e823d0e120ac43c4831d17c6228230ec755051a0bfc18382bd01650c7626f8abd0f11014e029803f0d760344801831d0d661d246da828b10bd0c7601f900323f1084e3598ce31725014e01f92551cda00fc35d80d100a61acc3a482bf0516206407fcea50055014e786803f24aa23ca01fc0ff0d760344576805301fe351c01f914e81ff00fc10986bb01a2014c07f8e6d03ea0a4c39e870d0e1e306c4f88e1d031a3aa47af40ff807e453c07f86bb01a2014c0fa829307d60c7447a43eb800612f44f880ef1ebd0c7610980ff00a61aec068829311ce00fc474800303ea3e2c2ed8c1b1ebe03540628f27056222743c440ff807e453c01f82130d76034402981f5052618745c2853d06320fac335806700c23d7c79f80ff1e4e007c0cb82b11f161c34249912f05a2239c0148429063a223c01b843f102e29ac47a878989be1dea18ec8e7225e3c5c36b86d511d60e7c18e43eb807e1aec06883eb00a5187635d80d100a60a4c01f81f50c3a10dc0348ea90d620d2c70781890e1a1b2c10b461d8d7603440298293007e084c0fa861d11c619ac0308f5f01aa3cfc07f8f27032e0ac47c5870d0012124c23f88e708fa07d435886cb111e00dc69c843f15ce205c40e834f14d6283418f83210ef6151c4b9477ba4d21c72335c1f50696099c00f801b1e7e385230ec6bb01a20fae14981f50476457410c80f50f5900fe35d80d1007e0fac359828b0e8a1dec57443eb80a600fc6a391f8807f084c35d80d100a600fc3598fb70e7a402201fc6bb01a2014c01f86ab0a7214ec8fc811f85264a8c4f88f8b0c12313a01fc2130d76034402981f5007e000c0b783eb01a619ac08f81bd037e1872335c6bb01a207d411d8c0087d71aec0688053042600fc1f58b2102de035407580ef23923fac2ed8cbd079e28fc649848d00ce3a34611826b11e619ac372870109462522335c89510921b942a2897287d705bc00181f505263c9c771826700c226e47af913b239100fe35d80d100a607d41f5878b1052087455a82671546059c0b682d10f12009c0048f290cd600fc4c7802090533c8414783ab0f12002421b80690f521244753932a8f171aec06881f50f1603fc79f8197032a44ec130478b8d7603440fa823b01ea1e24004843700d21ea48d7878b1d4e13f49958c4107563c823d4c625197a28ba3c5c069086e07d44ed869f092209441d590048f130ecc21a87890c4a32f41ec8f5d1b36328c27e4789886a0ecc5d28e5925a648ac7df43eb83ea0a4c8048789042e1b2c35883eb21251e260fa878901fe065c89d8c3c8f1303d44f88f8b0c1227d462742138d76034402981f50f121ea435982130b3e2f643a28e291ede1e2c414852f0a6200ac3c1c4f50f0520a60fa86b10fbe10d430787cd00420edc079802b248a018427a848c8c1f183c567478b8e8a167c5f086b307d6308432290f71e99084e3d486bb01a2014c3c4878b13f21aac2978531140e21ac2d288291452084c0fa90d5042e00dc1359113114521ae298852f0d561aec06880530f121acc514886b1472084e109801f09a23cec50883f7076d28e6298852f0d561aec06881f5042e3c8c370828f08d20e0419f8c9f0ac20f5478a486b80d21acc0fa915d047621ac147838109e613d4394802b04d206bc0db814e940f27e429886ab0d76034402987a90f1628a407d86bb01a207d472249f98d76034402987a90f161e2435981f50d6210dc4fa80f310aa16948568f0f0bb620a44168f5f11ce27e442cc85912f520b600e882c93f3128c135907d0e01228e4738b8b10b2128c591870090b3262449a8f39130521562ad855d07b23854416c01b0c4120a649f8943178e251a409cf39121d1e2e35981f50a5a0a2c56f878b023e27d429681f501e6492a109c1f500d20d2c10980348fbf006c07d8a468f9b3c84010806106951eb655a834a8f53014c35d80d10f1247e23c5c5a7047638323c4c1f51bea0a4c3e485170f121c0c25d84bd13e22bdc7af8f23086e01a475486d5153a057c89385608f130a4c7c58a950c2e18640308feb153a383c0b482d10142009c18d45178a5a180c57b855f0096156a060c47f04c9014e02988ea815b02ac605405391ce1aec06880c100a6145c3c489210f161acc57680ad123a18a448d478b8dca248a3c4c6bb01a20304029851711c623cc74288c08ef73dbc81945178c4e28e43e48517131649a429686030ef5145e3e48a390c4e14fc3148631188a145c296877b8ef617442e991d502ce05bc4fc405381821aec06880530f12248437289230d6639cc056c52d0f16288c279865b14960ec43998a3f0bb227d4056478b85161f323c4c91514721f2449186ed09be246c3bd8bb1121d1dee301852d0f9216946b38559066a0cfc6ea89ed2251014e02988e68213384c0b940538d760344060877b0f92014c084886f0f12228c56688d916f2470c2ed87de8f1303043bd88e30d762154068477b9182238c3bd92ab1d0a26423bdc10911c603043c4877a8ceb1c4c13586748f1334e4437883b0fde3bec11280ab0efa14346cc8493080e3d9433c8b4f05bd014e02988c08ef728e447740538182238c35d80d100a621547fe88f48a03) (ReplayFast.packedGroup 6 0x95e6c58972820b1cbc06080330d6a284412b86490b32149c357843500121ea43348b9f1cce098414a8f2702091ea62c0811901964442324c0330d6a095c508872f018210ac32486af086a0da41a48009106a19a456c8b9f1cce121c5038f270f5120d635a8d7102b6032c887464980661ad435881f514561c4c2ed837d906a35ec1be89430c5625221bec37d1b4e259a1bec6490c560df241ac84d11ce20d41be472f806621ac39780330b361ad457689f107121ac410989e706c629842c2811705e1084e25d89ed13e212f44dc816704252bb601986b504ae468a293c6b10912122c29389e684af2bb435790fd0c120eac389825709192bb63588b951456182c389472f80661cbc435c5331bf62d9425d8a108e5f00cc2cd80c10d6a1cbc25e89f107121ac40fd81fd00121fb44358a6193e20c5c23f857f144a19a2435c0330b361ad417881170b02189c4778855914620d647188e711c23cdc4744815978a24ba3f6c9b917551cbe2cd86b51422050c21a84890916149e18b8067067f16144ea857e82870da44178008818300cc2c6852b0d6a03043b4869f0dba050c013802907fa149c1b28da115fa20bc061865710aa08fa0a1c0330b1a1ad406087690dba1a7c29585270e5e08fc0fa8a3b086a050c40a87ed067e2c020a1c58d0a56050c42a47ed902a0cfc3028b1b10691cbe060876900661ad434f85270b1a14ac42d872f09a231a43f68b210ab6156407691fa8fdb1a7c611800906c60cd4443472f8d3e00cc2c6852b0d6a1cbc233806700561d8c08b8ae9091216143afc31700111cbe34f8b8f1eba00ac6d280088a4f00cc2348a608a2f10d400391de818300cc2c6852b0d6a0304013802907fa155428b836520ca0fcc39785272052284419f8da113da30aa397c52b105204548cb4517805202c429385168aab0fe41fa857e8a4f12ec4f68f2e8a2f28442448435183e29121fec58107fa1612157cd5d20be1562060c0330b1a14ac35a82af0aaa149c28b80c08a4f163429586b5059e27c45d88389066a2efa167c46700c22a542ac82cf0e25030620a86031ace149c38388410182175a2aac52b1052149c233806700c200ac54a87630ab22ba48ef45278c0636342ac82cf867e27b2157c0330b1a14ac35a82af0aaa149c28b82ce8aab00cc2c6852b0d6a12ec4f883890d622ec41a2c34523623c42293c52b1422119c0308a950ab6156443591b1183e1612233c48d06360f2c71e42cf8c06359c3f68558855f00cc2c680b18a563c744148a110012352430c886a806700cc01f84eb059e309c16386b30e8e38fc15784671446105c28f8527096602c2157c03f006613ac1678aed007e00cc27582cf169e0abc35987470e66189c61382c71c7e1554511865b07f20fcc6418d6319d6338c24984af0966207c6868cf31c2a035407a872f10921514474472f90de2de437388b68aab13ac3998627058e288c32d83f907e6320c6b18ceb19c6124c5878ec9112a206c59788e2855f00fc01984eb059e1acc61387470aaa1cbc1574555806600fc27582cf184e0b1c16286b31c7e1d1c399802b07f20fcc6b1841d095e12cc40f843717c10abe01f803309d60b3c5a78c27058e1acc71f87470e66288c32d83f907e6358c40f841d0d5e10d44fa847d162203c40b18f0f055e099a20ec49100d2096c2aa4033807e1aec019803f083a1d7c63091f89bab06347544db580220e826d9c3a907b929b68278ae68ec7009401489f501da1d8a20eca6d007e47e4233875309621c3c14b89ed083a38026d2c1fb1d42331a157c82d055d36868fd836095a307f45684d5d8aba34a44208d5c94db00fc35d8a6d006535fe20d84e90d42079c176881f0a4935ee836896a9abb07ec1304d47a2ae149269fc1f5154641141304d39928e25c449a88d914ee22f2675c9111232243c7e8891699c7251c4bd89711fa224d265ec94119471b9c4a34ad9973e2b642454c6f8d4e3c642454c4f804a00a40dd89d504d209840a88061023929b601f8a6d1e1247e2625c0071a512e7e508816902be37da536c03f0d762e7c019c03314d9311611e92a8811302241834be38a5a059c71685d6973f2e7c26b8be3193634c2610cde311c12f8e01f91f90ea61052253c4a70e1d27865d889e10ab12f8607d8e14978f2ba40044bb18aba065c2ac4b9f807e2e4e5a791f8971f2e14033869f1b652e1601280271c312d3e3a984b116d61f447d7829713da0f545168525268202c2591c2bf0e6d2c861ed862096030f6c2ac4af7804e0094033800905e205cc1e682ee8e131d543848fae95d314c47d24ae79fb6099a56fc6a30d3206d40f54acd897a2aba1e8c1fb1b490e7e1cf839d07a210a235fc6bf123524a64ad89611252378c4af4abd91f23a6c4534a4782e6099251cc4911f9a122a1a8c97f125e22dc68d832906a23a6a35fc95f0d7e346c286442d8912100425d842c909b21344a14a2f92be25fc497812f116d281e38983dd13d91b4648e86d1122d27e66a888d4914723a447685dd11dd227646088df1f922e3a435c5590e260ce44f64829897a27c454a87ad81ee156a3d4c19702090abe0cc82ae8f1706643d44415882a1f423c4c70713da0eac79d42138182483a029cc6f1e7d00fe01f80530eba1aec068821300a600fc58491f8863b206c0734053807e1aec0688053063a))) (q (ReplayFast.packedGroup 6 0xcdc2c6878b00550cde274847b145613a45808fa68577084c06080330d6a453c2168105057611e401583370eba0fec73e825685eb046c5394213818200cc35a82130b26106412b82f5163200ac03380a10d9e453a17ac0330d6a0304109859304ae106426b89f50d0e0bd43218d3d14c20d3c87980610cd22d3c00483b31b36174424985db2556248c46d899108be30cc764466988f62c0401542f5842610648a7425787f60ffc2bf4213818200cc35a8aef05ea084c00381fb0eca120c5b2802501421b3c33487a91c8220d2109c0330d6a0bd44f980330d6a1ebc17a8aef0182135c3438a6d004a13b403380a10012084c33487871cfa166c2c68599069e0c5c6cd849315d6095c4a4421384262a7a3c3c7af01822bbc53684ed00661ad417a8009004a135c33481bf0b020d3c1b183170236366c414849315d6259c4c58787126d2bae3768aeb023b04744a04a6d8066030435a82f50d62002427e875309622dac4f682550752123a3d7caef018200cc35a87af0d5e10d42418a6d16ca009405082690d9e032c3348e4296cb1ad4015816904d211ec0e08599232129b64fa87af80662054019868715de03043d7858d14da453c3c5802b00ce2d3c00483b31b3634ac2e8804b0ae6221a536c0330f5e163457780c1229e3e9c3c5cec10cb205b42ec848507661e2c5364b0f836e06ec6b847af961e2bbc06084fd23462c3c01986870182019c5a787af00112d3e0508c708f5f135c1d98d9b0926238c5a789650f5e23625a7c6e524a52c464f38109821209a2587c03315de030435a84ed08f63e9c8d18b018cb205b42ec8ad11dc906c60da81b10b012bde0db81bb0b012bbe06080330d6a00a453983fb07fe15fc2cd8aef1f221ac2577c029004e1abc4fa84831ec12bb646a894312da22e453b89308a4f149c4a14a81965e2522530c1670c02174a4efcf4915d9277610288c08c5724c4315892e93b7357c4b9481583f61d92060cb9301811a4e00483b3162d1926034864914210d661ac876e863731a418d847d803a319a060c0c1042310648fc40c180660844014847d0d5614d429b8533001201a45088491079a030426ac4d109aa05cc0498ea88183084423e86ab006614dc29a800900d2124450883cd0a6600a401380c113da3aa461d8c7305a111f6108869308fa00cc8a787ed8762195c51f447d8d2607ec01986b50d621fb4082847d0eb91fb6060916704211d7e246875d83f612ec4f889ed0e5f058c13346938182084401986b513ea0bd43588f5b001119263498b64842308448fc447b867e2aec5218580842300cc397821084b3070433442118066030410881fb0eca468c0fd8b7708f605bc38989df04cd084635a82f513e61ad417a82110d62096c2458491097a1924004831704b207040de8d708c931fb400442f5886e41ca108c6b5001210d4358870904b612f424887ed062e06fa060c0c108321a7c01985930d6a37ec108864d0afe0d9c0048cc7229d084601985930d6a19243ae821103f62c64015806704c61b7417a80a284231d7420c869f0066164c35a8211001210d438484d115ee0cfc015836303c2193c02646498066164c35a864903f62c643d4802b0c86019c1318a15003a024c18d464988321a7c01985930d6a084400484350e12192418b82f10922193c030858109aa06c41ed83d30d391c26244848b00ce1d7c19f42118d3e084461f800900c227d454046498832134401985930d6a16142bf80090c9e275421a817300ce1a1c6348264823b257c4bf881512d5030601980c1085a1a7c384811d0c92276c580914e93630d9c4d849db8052134435a858d07fa276c590855b0ab2030c1eb817313b9276e32b8cc71a120d9c00447099bf600ca324c033018210b4324914e8d0f07d451d4649823a00cc060842d0c9234ac1084649885a08443028e2d246e018477686af0b921242216c70907131d54549411d818200cc0828649023a0e240608105229d0e261c480c1020a28440198b8f145627ca1c4c0c1142200cc244848b00ce0e24015842d13ce4422216cb9f020a1ad46a48317051206fc57782610b1a1a1c30d915e871303045088f5d13b60a246118008820b1d547d740c18066030435685350a6e0024034869f1422384c4f840c18066041435a8029004e03042cc8afd0cae468a060c105018200cc5308b01229e00cc01480270d6a12ec4f8834d07121ac40fd81fd13ce30a41b3852108592c0662b82131a55047608e914e95db152c4974ad98052009c21a8521091129860198105023a468a1bec949126e236c45f8a7712e5047650886571eba496a082c033020a1a7c6fd80c1020a0474695914f006608465c78ec100550476082869f0ed200cc35a8a6106fa166436e81bf06c6279c00486b10f5219a47338ad9173e01841308211023906fe2c2857f037e19a21bec37d06d20c5c21a848886fb10ac08280c114c2186c641869f00661ad457684350d62122c0fa806700560df4577c6b50b36045c2c24aed80661ad44f3800906921ac441a866915b22e7c7338061090e09841ee8aee94c31a7c0198b8f1eba0024515d315198d041601981050e5f14cc32484bb16ca37ea324c033142237ea082c72f00661ad408289f107121ac44f386490b3221ae1b18f108c93041410984bb01821cbc4f68d3f11460df2293c62b1281) (q (ReplayFast.packedGroup 6 0x5d447985b713be07d40fd8851001229a430d88e902a2012c63f831f0db212140a6903b04c905465468c83002610bc36e815104420354081903b00360994023847908b20c842a48845109e29443f18c4704fe0812534c5a706762ec461249df951a48922dbc42f0b6e07d40fd8aeb0012341c19d848508ee11643c5cef704c910ae0e081bb14da2a34359873702ea1e2c52381c1037629b45468a290c3605d435987370d5a1e2c009842b244a15dc1308269090a277c5b78a691e41277e0da81c1189e3bdc0258e768f173d5421780111452186c4ef8465073e012c1cc878b08a12a3621784b7156e1c3c7108ef708b1277e26b88f31452277c4744a6d95a2296e5f99170948f11942d886da941310bc9808e76939f2fcc912485190a22342409c42f0db642b422b45b791ba23cc47788ed0bbe1fa41398c850b6d1fa648c8813122916de47685df0b6e22d44ae891903a202ac3f445b791da239c88a886f180a23820bac74902ea16dc335c4f3157d16de3a48175075a219401543ad858228720bac66b0e921acc0ba84f31c7e2824399417582ea19ac43287490d6600ac1608e8120a22b448b841dd8b4a296a0bac8650e921acc217817509e638fc54b4175939e05d433583ad148e21943a486b300560b040ee87350022189c0da8f5514da002429885b708ca0e7c5598aee8b6f16dc5464a6d82ea1d243598865148e273c01582c10e6e3d5439a81b50c4e0eb40ee866b085e14bc5368a9f151b2a34575466b8e9219ac15049cf939e05d21d6c4ad08c613ac6138e711d6505d643287490d6610bc35883ad000607ec0ba802b09e62a5e39983f91f8d05d6359874910ca0eb454b842f0d6207ec5f980c703ee000c52382c1184e1cd40ee8627036a2c0c57786db08ca2bac2ad855d105a05d42248dbc96073b640234a979d0200ac2798fb8875b1acc21786b110ca1d241d68031152e2c0c2798e330e6612d47154b03885e1acc3a48865075a1ac40188a9703fa2fcc0178c7d000a291c0158a39058213ac39a81dd0c4e06d457786db08ca2bac694844921cd2bbe2178aef215a2c0630d804a95df116422b8ed717652a5e740802b09e62a5a1d6c8650d6610bc57784f300120eb471f8fc695df1acc432874917fe2194577823d1d6600ac0eec23d0e921acc1608c4503ba1cdc182808b19752bbe359842f0d62291c432874900560b040048c270e6e1cd431381b514da0db454f8a8d03fe19ac575833b1a512bae47988ef11d2320c57588b1116a22dc79c88aa95d72bac42890a7172d2bae496897512ba23442078bb91c0a19da54fc42f0b6e341c856847708b2114476c86d9218529b6199846517aa31fa523c8650e921acc7b78d5890cb1d2427a82c319d11e7632c88648f070da419f46858ea61a12268c555062e0cfa18dc43507663f1a148c6590bb1068e2488489010e068a108c0330d6a0304108802709ea0b1c03388191c7e4ae4613873d09a207ec131831b05222852268c067058e13d401280270f06042421a81f509160c6c2688a468423030401986b504221d145ec879c8423084406080330d6a1d2415f8e3f143a2802522c73d145747449a489a913bf1b9c517891a9353248445e8935025e25924c8c00700560da43308cb28fdb22ac07088c68f5f38145ef421181820844279803300560b141458a1d0e7a39b23d4c53703f600ac51186610f51135608b8d2888db198400483631911084610880c100661ad441a84d50f5e166c2c685991322001c29b81fb005611b432f8abf0fda2f6c39d86d51906186c51589f31802030c0628d7104ce0d3c13589a92246219a4d4c0330fda32f401987ed0182197c0fd85371802035406180c501de35c41338feb069e0fbc1fa826b07ba219c24989df13521c02515c253156a08644f9cd390dce35ea4c8c0330b1a084426a8dfb0422135401980c1106a00ac06080330cbe27d400489b117b63efa26ac033018220d4001843700d2284401584910cbe0ec41d38bdb09a920d61628e6a8f5f00cc3d7853701821ad4015865f07fa155439d8afd018620d4522841c906b08443d7802b00661ad429b80c10cbe15fc57e834f0e760ff406580c3022a2f6c3f6855503f620d44c8848d04ce124c1358c8310ce1c0444a88090dce0472433c921117a219c49a499180c2094c7af48358f5e00ac01986b50a6e030432f83fd022a2bf4108846917a51ebe06080330d6a37ec334478b87a610a2334c00906ce11ec735802a86cf197c1b3857e84230304613803309d61d1c55f8a22818300cc06082110a6a14dc299866900ce028421647879be61a7223ec47d18d23f72334c0330f0e19a410885330a6e14d406091850012453c581828d18763aa2334c03304221e1c6fd80690a6614dc35680c1230a19a23c3c0c109d200cc10886ad1bf601a40158ae700660844299914f0ea612c44f6875d945a3cea334c2d10211084e0db8ad084230844109442d804a2c4219bcb1900550aee1eb834c8427030415d80330426028421691f88577030401982bb066e10d421b866900121fb427e4669890610d4357803309d22d944fa44199e7e099a19bc2130576400c0608033066e10642c6878b0cd21fb401546698066030410982bb20060cdc20c858d0f1600ac801858d0f16166c35a82f488331ad412b84fc866f00cc80186b509d2) (ReplayFast.packedGroup 6 0x4a5c0178ee48287032421789ff0d660f4414581fd13aa00245018e18808303240ba86b3085e0104107852b0b1a1ac4127820d06760dd44338a3923621e0c0188585004a050c7c8437589e613d43c1420d885e2ec42ae903d041a031c22c802f03fd093e359842f019214ac358858d102a1f2434381fd00120cec5d8855d0ab234a481e813308b23a444168046841f03240ba86b308920dd4224820f00820324359842f0db2093c4e79271000a001c29a86b11e2208ec0ff424f8082083c36c84491ab603240ba86b309e613d48d885eb25fa1b5c0158661049d112606484491d3e083c6ad804101921acc21786d90cd220d4938853506ce0bc2334c041041e1b6421780c9102a356c35984f309ea46c42f58f3b0cd11b6636a804b1c42186a334c6b320720cfa2f5c4b5096e3ccc30d804b067d1126064820f1ab6010435986d70db2112433588191e7646c46fd833e841f03240ba86b30bd6083c1bac7450b26192c127420f885e19a422b85eb008203240ba86b306ea219c1078c7f1b26001451c420f885e083c02186b10eca40e21bac42f0cd20eec2f58bef008203240ba86b309ae13cc27a83750b3608ec36d8c7f0e4a001401583690e13045c2c146698bd6010436b8a5a849f19ac399873509ea0b240de824f08f517ae2f58669077639b216dc0a905b519a6064883500821acc36b86688bd701042f5842f08a211e481e8457019205d435987090b3608ec36d8c7f0e5217ca384c23f041e1a7e147862195ce280a2f5c4f509e6032435986d71b9207be5fc802a820307d4174828f0312099a020c0c90d6610bc02081010a5616347c7833b0d6211248738031001203341fe91b10b09040602080c90e123acc0ba86b3085e356c3108449089a366c080848909e646c40f786dd17e62c020f7c7090d3e1acc4c884d70e7a1b4c477833f03de1ab444785eb11bd040621780411ab603243848621089220548ef919d23620402310c6b30dbe1b8439e8b00820310bc06488151ab61acc2248f3b14061984162800910461b4c644404181921c24359842f00820404295858d1762156436e903d0e7a116431083cf252d225e5e688e0912b1cec04e8a3909220c5c644410181921c2408080410d6622543bb87e90e6d2256020920a90cf197c67248518a6a0da2384c6b30e8a33f2080c0c909e613d434f80411d6604021bac8ef194e07be4d48970825b142c28480a91989040626b817502022fcc515410182ea2912020c0c90d6610bc40a80410a561634358868717621b740fe8d29207a214439290cd0a9e13d408b802a808307bc27984f51ef207bc38480c909e613d434f842f102a3acc0208687112640e2020c4f509e603240ba86b3085e04040fe8069005600d45738661058a010439a8e131d1d040621780c9102a040427a84d702ea1acc5018661058a2874004873d0da614d42688c890b022bdc0d8834f020e04b46ce8458825b186c6418493207a066c13588670e02225444b889910921f14438883f0d7e04b448e8b7d12c104b645e8543025a482448a412d990a28045ef81d1177204b41ba88c6917b256c5c6892a8e131acc21786df08a21ca42bb81fd03ea31fa34fc6b30b361b74392802b022e3fdc127c5830a6a39720f7c0c903de192c51b41ef80261a7c0f7842f01923acc45e842f019220540ba88510e12290c39e861b00361acc0808a692072093a534c8350e76197c46c802a8e13032441a86b30cd319ac42f41ef819220d475981750d6610bc2cd86dd0e8a07bc08a8a43001219a429a836709721c22521c42f03fa01a45088a15889600d2334c0090a6a19a416388d980ce285234fceb3019210bc6c88e870d3e22f634388931bf51a7e21783bb02ea31fc34f82b111de290c4908965117a260c4b888d91b063ae45dc4a438bd639ca500cd3711610e7e70d839e90a310bc87f40c981921cf442888f2939f0c3c938485190a2032439e86b3085e330c14583d1139e277e01589d5885e13cc32d83b10b9e124429c909a939f009c55045eb91ce238446088e9114a103c2f58e0b1f41227e29690009137001400381ff191909fe44d8785118209fc635485997be2292398c91d1236177c39848518192204e39e92248fd31cf48b845b788ca2a9a2a8c89f0a19107690a91b50bd60542064c6b30192273c145881901fe0a2c40c841d14021cca20ec65b14450fce4438205a28e00220a8c6eb1d92230a0a6cd5b0aa21762064c1750d6610bc0a68027005213cc7b78ce90e662ccc521862707e60fe42448491092640f42568205083a096c129825d19061ac4064853d1b26054423287310b6e21644b245b790a241f4764453d8476325a064cb330c3607c40cd80c90a7a00442db8465191516de5c58c830b6e23ca398c91d0fd2246a2dbc8e1187210ae5a0897f1e7223ba102c14d09e605d43598f6f18d90536359814d040a199c8198732840b0534359885f040904fe1648731013a124409f8a38840b2fb48b8414d840a05345f686b317f645c21b6c5510095081621784ad17de13ac8d9414d8d66053439a82c514b5077631488ea836b38841dd41518db610bc6e9845710262c020a6c1bb03821acc2178a6d151a10ac358814d08ca077436d86df0c36012c63f820f08ad053621580250c4e07044ea81b5037629b41b680130d6610bc3588a8d0e6e)))) (q (q (ReplayFast.packedGroup 6 0x2bc25684eb14fe26dc7ae92b9013a0da405acabb1da502be22986550a661adc0f78279016a12e45448409015e46c434340b588a602d413c92b91de6195429986b7085e26dc3bb83690d0f154c2bf427988a610bc4ff86550a661adc27984f5147a09e4640836902b6154c0178e7683df114c32a8533016a1adc21781ef25721ccc77992710d0e17a41b48ed30afe2aec0de85970d1602742e98fdf02ca046a343d2b90eee102632a86b70e664ae42998041207a12dc525881924b21db20f7c4530caa14cc05a86b7008213cc27a8a03147a07bc148840906e90a4632a853305220ecc1b48ed3157606dc75f868b0ba50a462998291192206e475f41ef8d6e13cc27a899108a614cc32a8a3d140602d4020842f0d0e0da40f780050766326434946878d6e458419f4453816a1adc21786870f0e114c42f8851095a1e0c43a848890bf1adc325885f0e65214643386b708a614ac21786b10f0e1a1c05a8041103221d42448491097240f40188bcf1762009c19d91b110a23e442c248758a5615545f88559105a2782433c4530a561e1c34386b7008210bc25b8489240a15545f8485f8e9a217c35b873b10ce21d429a847a911f334c54148758d6e1cec1648867037a0da42c1485f8d6e009c44a48519bf626940044823930225bc45d891f218e235a3c3c0b52416114c2a9842f0d0e02d402084510f0e11ba2a9c5530095114e05a920b08a5206635b86611cd61f2639982c10ed9114e34380b508a61e1e8b887838e822cca229c42f0d0e12246ad80411e891026217853509a2322494b830f08a51016441883f0ffa329c4b289210a161424054840908091d963a683ac8db31bac47b8901114e394c4614687816a482c34346978d6e198408b858110a2160a13cc6b709e613d44c8852b04f20cec1ba4687808213ac05a842f049e19a679691ba8be747746688883107e329c7e045eb931225945c8893485fb17746f286bc83df10bc72e830f062e4a5c73c40b5816a14cc32a828b1406173c87d92b8816b02d40f78bb51cd9097e29a89b1005507be0f780b50d6e10bc27984f51322097c81e847705fa00ac2bcc2c50be6002217ec64b0a6a3bac5018a9102be076c34581c3009615e418f425f8d6e13d427984eb03de02d40158041085e2fec3459230834f14d418f848f0af2097c0e140b583de1adc020842f034e20d417e852b15d2164435881fd0bd640f425a84b7095a2fac32f8009085e1ac40fa8ae900820cec0158819058e019c3b680b505de06342af45eb8d6e10bc35881f503fa477c245855da44239da17ec1a703de10bc17e804b1ab62dc430d42fd83de01042de81a7106a10bc17e84ad14fe122450880671bf6148435b80091322045432f8e7a85fb01040d388350d6e10bc17e855d096e2fac32f8a27147115760d3842f14223fcc1b6cdf91f250bf60d38835008210bc00280070a6a26c401582c700ce04240fa855c834f280c35b81a70a5610bc35881fd008213ac27a84f313220b1450e8009041a0cec7a241d98512076417e41a789e607bc02085bd034e46dc1b6911c8bcb247448a8b59121d0cde46688d516b2231a178c93312c6261c48f840f16b22cec43a420da07a12d425b847902be0bbc3b641ef8d6e10bc0f785e51ab60bc427984f5041a0cdc8d8864b067e3224799800900d23a0a2f2c52b06762ba487c42f1906a49c46ad836705e108360f786b709e613d46a087a923620cfc29a852b0bd646820f7c6b7085e07bc41a820d0c961cec163802b06ce17942a7c4891422153a2f2c02b085e40f4837800900d212441f683f50b06046c0f2869d033237521b3c6b70a6a0d9a106c1ef041a20d421784ad14fe122450880670056153e35b854e889310bc2958ae90ab22ec43588ea31a922792106c041041a11222a7c5550a6e153a224c04103de20d435b8beb0cbe112415f85e5144e26d22f2c42f03de010435b8beb0cbe19242aec46f18fd112602086b717d6197c41a876d10bd07be35b804109e613d427581a70c9607bc015872904fe481220ec4250d390f464c0896f0bca263213fd03d096a11e40af81db084a1e1c132427989d613d427986b7008214ac5d8855d067e1a5c07e8a031482083e08b90cc834f069c107824f808213ac902420f857e40f425a847905de057c50141a789d601040d3820d88de0eea0d3c0410d6e13cc27a84eb0eda09e40f7417592de24ac4ad81a7116503260e880c910de2d644998e55118d05364c0895f172224ba0a1c96f12562e444ad40c990922aac2a28cd101c2235a020c6b30082119406485990db61cf43a3842f2192422c0ba8143029a14cc32a89ff0afe16041b180cd001200bc63e8455092628f495c82b111e6237c473827f0839053602080c908ca1acc2cc86db0e7a45c40a1c6b30082119406485990db61d1c845888b085e20540a1814d106a0834013865f06ca410457e8c8902361ab48fb8009027a01a41ce844f00690836217864923fa10bc22884b5001210a41b18396829b050c21780c9102a1acc02084650b321b6c27984f50e5200ac23681fd00d215dc8738450808303240ba842f008214cc32a8143041e13cc27a820d005646c45878d09029a174a107c6550a661acc95c88671de60da4769857f1e7a06f473e420d8082050c064842f13fe195429986b309e613d451e899108b2) (q (ReplayFast.packedGroup 6 0x142e542898c2e0a22106c4f509e600ac47788ed010205441a08e771b2648b401b820d03fa2b9c1358995134621ec3ed820711810836217815101020d0473b8d93091e0e8c27a90df0e4a1c8457483c30e5208340ac922d1dee1c4c2ed89950d8e21ec42e81dd0b810836568820c8787163c2958edf09aa41920a8c1510e55061e790885082a302040a88725030e39b2143c479207a0a1c2bc43bd932a1b12106ce771b261e2a0c3c4b7156e1c2c38781870332187a0a8c4f509e600ac0a884b7041a45c21bbcdfb0531083623c84b500820b141068f190e690dae06a8b6d11d105460a8856a86470c5c64f42a187860ef4284429986c60c7a144c2a1180e1c4a127c5b51e2507be00e833d008d054627a84f302a200aa0f2cdfb1f2505467368151058a0204020842f14c61f447c587130e4227b414a8297067a33fc001886115a2040c3f581b70486268c43d8ab111da23a40b48b49118105a62ce814e82a30b140408371008210bc21c85db0c36306c0a881f51f063c9c1498a9d156e057c0b480690e42008400486b107720c24817803711d22db40f280d5024641620f2d0910d8e220c3d5887b1562150c19687ff0f1e003e00781d591ce2f2c46f4151858a13d4279808102a2061c1db89ed1e76217a0c3c42f067a0f3c7a0848e82a300141998cff1e822892040c041010223c2057c3e50516173c4338fc4810302bc12780810f064892040c24f015e0204256842f136e29fc1458a26815f093c04080af00820a24322801702a2061c0f2852d0bf60c8c0ea87df1886318c95a8fde830f10bc01381ef097240f425a8c3f1aae109434e81870322063c4e88c5c83cb054414485c701021914127888d097240f461f841d0347355c21780290762068c00485d51956010c76d918082a302041448645015e010400b85c706d6093c2178151004e079439d86a503de12e481e84b5187e109414c85d283df3d74244848b0756017461f929283cb02041448645015e010400b85c706d60544013824f0aea0ac4161809d03ca26540f7436b8a5a17ec1918d250ab6174c34e8edb03be21020a8c6010102093c14485750b8e02bc21788750d7a21ec4408891101610744db83b10bd2068c24986a506d63dbc62a874d08061ff490a86eb118623dc1ab8fa302a215041bb441d8512171c0578041002e0204127888d097240f461f802b01021914127841d0e761a9495e488d885e3d7493881a4883b10bc77981b324e21ddc25c84b5187e107243ac6010512171c05791da8c030a24040824f0aea23ca0f2c42f09223f7c6c2860103ca1a722e3c081049e19141f285cf14c21a9451a4289851248642e3406580ca12423c3c52d1761171e0208081049e171c14480af00ae23cc21784b716263d749388f448b9f196c1d88a3f13a90d56207817f1d3243bc6a2856703421e441aa87708b8f0a2491280af049e015c040842f096e122c24485c7075601743f28065004226e43108d5b008f011c73b42898f0e093c04083e510ce173c15f8289171e308c4ef45cf8102093c1f288670f0e173c32d8fc48b9f0104040824f07ca219c3b68beb0e721a942e78a2290cf12dc30590568f0f02041459219015e0204012824f0516015c47985c7885e12dc2e38f5d24e20d0c05f8d668d131d0c67a424f8102093c13b88f301b248622f5c5db08431af4202c87b1562452a14cc1870d39093e02088f109d6135c14c842111c2093c24985eb080a297a127c4eb008210bc1278f44884313d42798e8b010110165c891b4849f02bc190824e8533020406c84b709d6010414c83ab08de0eec6e9888d0a5a36342a9808f06190a6625b846f25f9093e94186bc81b30a2c5014081880a219c3a7842f049e12b42448a7f015e01043c3801701b2020443a865124d6491c48581a508421a2402e82c300420c0c14c88a890eb1d3c21784ad09122a6c39c8d7f17e102063a7808090cf093c202878322e2093c202878714fe019c21784ad09121d2c433842108360edc29082c51461219e3a58a7f095a351a395c04111e110162028693896e39b2334c9950d8621ec44088911432490c8be8ec91f46176c50b8c82880b19a4020842f080919a605780410f0e005c217824f091612240308693085e356c8ef8fb30c22188629880f10ab510163348692861b2a540108713032a156a17ec743166509fe35e8881110620fc438887b156224b44ba895d12ee25a420785dd172236a417e867d02960c32127c78704ee01048828787015e010400b84eb09e613d412786210055093e3c380af0082005c275824f207a05ec249827709ae280c0ce827f080a1af213fc4eb09e6194c162827e849f093c02084eb085e19a47a2424f8082093c47846218ca61d340f0804c849f1e1c0578041002e219c127872b0e421aa4352878709d613cc69286990c2201843108a08849f1e1c13b824f064249d2433c42f049e350479d886706762f1a433c3210f0e09dc93a485f90a20022310c061011e1882428c1fb005605a440cca2304c11e1e02080af25c51cc639889208bbf26044c3898d0bbe0b4a37fcc1b1bd51a4e02092048d0f066458342a18e860a82229ce230e1d0b4e499898112c6261c79c897884f31af443d8881156228642a1896912da274c4b541ef8d7a22143c282d30db2230437586ff1f962a1a057c42f08a6) (ReplayFast.packedGroup 6 0x3c21786b708124ae42998655136e464c09c4121805e01ac001808101b20d04190800f008210bc25b848b05fa1f942b88179006200b44ff8dd3071e048209ccabb08f637a42c4402f81b20c840408341001e13cc27a802b051600bc0208ba8805f003c279806b09ea00ac32e84d70006036404080410d1200bc4788341096e0c844ca89a3084221ec2ed87db0e26012c135812102720e3c10380371ba504e64428785110620fc46a88cd0ade2312090c24311e2265421085db0e2609ac81d812102722302017c081085e1adc29989ff005e374c1bf838d0afd01ae007814900d6033621785cf050d01ae007806b019a3f0c912424f96863f7a066c06b0082020406c834106660c840078f9b001214ec015816b0cba093c2e9406b8082020406c8341029209e419e8333001e10bc25b8b3309160bf4035806700ba002402b8021137214ec389929304d606440ca871f0d620334121814f2436230447881398d7a21ec3ed928480d710bc0a484b709160364040833d06820c84007804100d6021409c406b8042219c035427981020cf41998341001e10bc35b8409257214cc32a89b7232611ec6f4815a849f176c21091dc82930104040800f01b213d427990a1029104e647487130bb604e20a4c33306820c8447880090bd64a7a09ccf4311e103660078081008203640a48493207a12d425b8409027209e400281f900860ba402b878706360e14127865b0345093e214836f049d0e1607a8b9d04d64afc811431b9be640d2174c42f1ee109e60408139001e03640a48409096e12d481e8041085e09e402b828708520ba4313831b072e112c1c2431b869e477435e888114320c6a1c2c787110e0e6c127800901ea14ec0fb8165043604f4069431b8ace1e9a174d03d09724804004836f0a7607dc0778165072e278c59c4279896e003c1458278851f03541744289801e07c49124139829212dc912800f01b2052409c84b703e10a1e01383b11f8d09e600781f18b9e3f1209cc00f081212dc25a903d010201042178029051619742148057151207c400282450d4a1aa443b836f08fe04e2122c7c90e7507c60078029004a0a2c02b81610cba0204020831b00124a7c1b781970326093c59b81130582090c0a7414981b2003c0408041085e26dc7ae848909160eac1e481f10a26451c0108205144e1ddc00492b90a7607dc077816500ae0dbc8a480d31f2a0e6c083813d1e3e0524313820d91e223ac84890ee840b0094145806a83e3036445441ef803a006c58b862507664b1209dc5a92109036609d80d9244905464ca88c111ba3d1c479413b89ea13cc745800e81b3003c020842f096e39e406c9297075604ec28989b9231104ee344809f91e22374460809f11bd003e040842f001e12b4275846114fe122409d8bf1004e105c96e851e8277003c3648080801f003c2b54139942a0e5a078c58f0a562ec2023c3f5062e28e2007c151008e003c2e68279027207d481e828f03de0764078802a82730544007804701020d0413c85cd03ea10bc244848b1cee019c09c801f051e0764078813a8273264c1e78df701e63c3a007c72b008e0544040800f06660cf4102861b027240f422791208273020419e8f21066607d4020842f0912477c7d980b3076e0fe40b180ef17d609840cd8f230d4a0afc09c81f0840b011c040800f067a3c8419081f502a210bc25b82fd1f163ecc2ed8197132e1014363400f801e39b20ecc2c50ec104e609c92c281672e7c74b400f808205440238081085e07d41008371096e122c17e82931f1639e424480672122176c583818d032e00dc363817b04c2416444182c502461eac29088e901662db405d80e50f721e34007415f8cbe00aa059c4b70409011e02088f102a2011c13c80810682083481e842f0166057c078806909220f241fa8397073216a4008415f8102011c1a08151041a36dc90f81510166011c0408341041a36dc81e849303b21aa481681ef0b523344511887b11221c04135826102be00aa0ecc42f02a2192402380810682083402084b71b6e09e425a903d15d22fac00486270cce3ed4297815f0e6e2ec43b685a905de334423f88811a0e28641a786e70ace25d2059c151008e09e40408341041a12dc81e84b90082290c07881d90166176c35286a9158e157c2d48841032a2062078c02901020d045148361176203c40b181fb0b5245220ecc08102a2011c1a0820d008212dc6db8279096a40f425c8493085e192405986a50d522ec40f783850d7a288c43d8f19112211fc3808d0704d6217a059cbeb17a2199c7da8a2901661cdc5d8876d0b5209140ec427981020d0435b858f0891011e023872a841b10bc2458a110ab907be16380671c25011e349842f02a2122c030848914220104023832123be3ecc5f8926b02c607ec01483f51e7a07bc5f58c830d4a0834961810704f1083664181fb19a2452443d80d5156215249a441ef885e0204508848b00c2011c19081ef05fa27b44ca87130d8a176c20241518e56083425b815122e211e481e81f50d3d054610684b722e2083481e808102a20d0427a84f3085e00ac162815f15a231fc23b903d01020d041628a29050e2ec41c28d06841b054410682891cd90f0e2958f92851302041a0914714521de2106ce6d085e054404083411cee364c24784f321be1c841068289076e))) (q (ReplayFast.packedGroup 6 0x10400784d70d6e19840188493015e03343b68735037a43342f940cd8a56124c27986b709ea26444fa84d7001e27c425d86190d62050c2a98591019a157c499898712c6235c484891f117603545c6826d044621fc41d41438a561a5c1a28d28819b003c295861909ae154c2c886bd0abe21ec44180d50fb620fc62f889d08e902be02f86bd24c221ec43c888315622b9441f80970a12346c0578149028603320a4c93106e6117a0a1c5dd0285033635e887b156205245c880cd118d05264988b2d12d9033635e887b14e2050c71c8b6c815f36e44a1405f926626044c3896312de25145c682411bc500c6020917109e61adc27a899113ea1984020805f00621ca40de80af0b2214ac6b490cf0d6209541b48317091d02be38786ff0e15017e33084f30d6e13d44c8869700be14ac2bf91b11a51017e2798697001e135c5768d7b11d21774057403189e61adc27a899113ea010402f85530a561be4358801d03fe00140188b5c80bf13cc35b84f5132227d43308041001e16f408b80cd0292045c3588dfb0a6a1c4c60383b7091e017c15381d7192905262de81170cc2176c0a481c3031a05da0a4c1c511e21af44ca887b11022ac453888710bca23a446e83370a8609b44718d7d08762cba066c6ad0b120da418b8005091e36f476e824a8083010433092e28083010435b92e280830b1400787350eda04f402080cc827b27c423c8a2482431abc2418a3282270c541a4404180820b142798113000a2b441b481b70b05044e27984f51322010434b82c50e6a1db40078ca109ae00246fd812109a246c41578a071af62bb42ed80af815e24cc4b1891f12de04bc45d40af8d7a21ec55888e311be05d46f187ed1ef90106162800f00821db462487350bbe1cc42d990ad0d4a1af4334888114322a62020c0410d6e1c8425385b2808313d42798041132207ec2d985bb0ec62882020c2c51942003c27989f50082012c831801f07ba36cc2428369001243b40fe87eb036e1ac405780cda5be24cc4c0898712c6269c48f40b79286249463a893e815f14ac867810325f5025e494893a812b1f6c538843f040e2322020c2c50e6a1c1402080691899010616287350e0a27d40078009012a2a5402085b3003e28940c981d9069a12140d340958bb60b1460d80610a9a123c1328317036e162496f82d2810310fc01b8e35012901062ed82c509ae2a5401085b3160e0f646fd81e5063e069c1a781c505e200be68b86bc801f0204007802f09d61d2c780402f801e00bc0208277015e4892035c02500521adc95c853308f5010601784f309ea01ac007804101020364015800f0e9a02042fb8645085e0784160814f0d4212e476c8e77070e1152035ca03005e003c04b802f051601ac0208081001e03642fb864504ee10bc05b814f008a144c22a832106820e1c34c86a117ee176c0d982470e6a23cc3548f1f01aa23c44d1887b0dd62ac42a48900816f10bc0358081008200bc00780d90bee191439084fb016e0ccc00481f9008611549788c3f0042076c66040b7885e13ec145808108b2451c1f9929708da0c8a035c02f001e280c0358097a07a11dc785406b801e00bc32280810bee010406c806b029e09dc09e82a9012e0ccc1a084f5016e090c0a48009241a176c0668bf703be044c1c58154829f30fc01081db0d35027e0b585d880d71cac27a8081001e00bc04b8333016e09dc09e82a9013e1ca41a0804101b219140a78149001214ec035414f8102003c017809704ee04f41548341064217dc61f802102c2066c06a919e813f17dc34881db241a00844d08008812f003c017809f207a11dc7858a0280d7090c15486bd10f61f6c0a88037012a12142ec92d3036e176c03580968293017c6c3409f827a0104217809e827b13d42798e8b005d04e6023849082431adc64440d98b2a005a066c8f1012f1b64533406b829e30b40e1402f801e09dc736400f805e13ac0408a7f08c2003c0168de6801f003c217802f09d612b424483ab008202046e7878314fe3d744db8461019a1b24190806b0012025c27d85230e3e1d3c94985db11e210144d1406b80d600aa066c02f09d610bc00784ad010229fc6e7848907563d746c984c280d7009432e8205001214ec0f7402f801e020421780d906820cf40178149019a07e4021806b02f2048409c8fd90056319432d81a3207904e604080d906820cf401780cd001e05240358121008219740f886a504890486090862480d7000c21784b70fca01aa066c041010203640a48139005e0cf4199800f051204f431380cd0012093c29d81f702ca03bc0699149020e3e5410640cd81b200bc0a48289001e0334015413d81b200bc0a48289001e0204199833d04f2033409c802b1f86002412780570a7607dc00d816501de278c10b821d01a64524226813d073d0a26007808106660cf413c80cd068210bc012828b0cba002494f81f70c4a06640cb89eb043a113c2454279808212dc17e91891c4e26e4004804503ee087410c80eb048d0526017808101b20cf4007842f09e613d40a481f9008600ac32e8035090a017c0108cc9024306640cb8b9c80d7010c25b86892312389c05b82e3137100be0178121051100be02080d9064202041a08121005e003c035817923ba0cf432e82450d4a17ac0f8cf63257a3f7a0bcc28b03e104e6040833d0682) (q (ReplayFast.packedGroup 6 0x44e8d88113067d040e007808109e6000416286b71cfe238c5fd84f51322194c345804b006a258c499898d07a20ca425191ff0a8500d60fa89f509ae1af443c8ae508be0d3c0568069006a00dc5788329215d02b64fa8dfb0012162418f81b7090a09a2040c6b7000213cc04080d9163211b4056810311ba23a408b86f51235045e37a898111a6286c45b41038d6e2c640ef81170206090c0b441038ca630b408181c3032e1ca434d40ad800a003c162806903fa39fc23e8ae68103003c00084f3010202b4057c00f015e048437a8d7a8243242448088f9237a3d5a057c945122223ec49e88c9143622b2056c6b7058a39fc4f940818b2e1a5a000c001015a020447740ad801e00cc33086b309e616342958d09015a160408b81191a5246c41bf823f1f1d02064768001001e00cc2798211025a02bc26b80810242237c47488e7114a05243f48a1c829317741588d830fde1fcc424883f02910486000800f00661664359821110262dba040c08111be23a42ee88e111ce22946f1840f0f5d02be46e88df11ce2304057887d016f1cf447940af943a0ac46e340ad801e00cc33086b3042213d4279858d0a5602b4684847b06ea46c450e843509a215645d8873d147620b45908dbc8103166c34b400191e223b404080010dea237416280af0e421e6c92840af89ea07d409086b1145201a45688a9d0eda4142040c8ed0102003c35e887915ca135c0008201029e21ec538819d016e0dc4441883f11022864558816112c225dc4b686e714b2179c4c48663015e25b41498f8b0e1e176c3908b6d01aa05620b0c8e91efa0354240808100020b1437388f3052604f40ac87210e1d05661628121001e2a7474e88612651053e35e8881143221c443d8ab1127625044888943127e24f42ee8f7d0eea18a44e98d9716f219e443487ff039e1eea05bc6bd110620fc43c8ae511022864438887b1562025c623844304fe469c05b845f1df2179c7b985dd0c52274c5bc867910d2073c4e34081810223c20a4c5e70a8a150c77c916a80bf26044c3896f0bba251448f896306e2378c02f8845156212842528ae510da050c22f408191da23bc46f8001025a1af443c8ae509ae1adc330845f069e32cc4fa887b14e2220c41f888110e213d427980df0a5602b419f85890d62154c55d81f9143a056c3b6831f0f9e12141d491891c4e176c54a807111ce020425088e102870d4c40340df8d7a21e4572845f069e220c41f866111ce3be45b488e102ea23a435e887b15623df43ba85e7064a037c45240ad8a563b7c2c78119067e27d41b190d8800323c44778001001e00c497c88c10902246c3f089048063362447d4001918223b4007800109ae00c404a88e711be04b435e887b10f22b9426b845f069e217416282270dce02b431488f30f361c8409081430d6228a40348ae7006a09ac8704143827a048435689e7066a0c7c1d18485075227b483182650bb605642e040ad8dce135c162812106e225ec3cd87210d7a21ec43c8ae5110620fc53880ad08be06745748a5706be0c247778009088201a40fe89aa825b003c47140958d7a21e45728881143221ec5388ab1033a02544a1896112fe23544b689771aaa337c52c80d78b0e1e7a04ac6bd110620fc43c888110e2025446488d3119a3bd446288d1119e067c6a289bb1df20d747b240958d7a21e4572887b14e22ac404a894112be25ac4ba8d5508be38bc1ae8cdf0f3d025635e8881143221c404a88e91efa1af443d8ab10eea29c44738d551391025649d8911127a24fc1138eff0c521fe2000c8f1012a198435b8031001e13d427984d70002163c76f852b022e0cfc0a18dcc800300044bf80af8dea241a000c4d70d7a19840008151015e234c37a88c2815f1af443c8ae510f61f6c538819d015e25ac48287b71aaa117c06d80e319be1e444eb8359135902be35e887915ca06740a7888110e221ec3ed8cd3015e240448b88b31df609d406b8cc50c5a3472057cf7d0dea3f2a000c6bd110620fc43d8ab1033a24ec4a08911119224f400085870259025601880af012a23c2057c2c502421adc27a84f30b1e1ea423681fd0785025600786610062067426b86bd10f621e44418ab114e21f6c572883f012a250c4b0897f123a23544b6845f19be35541138587069e425c0a481751171025600784d70d7a21e4572887b0fb60b1435b86610e6a1db40188095000202bc48d88d312d6117c1a78161116e05d62ce870882c3089c0a4c0e11d8e10ec7a740af89ae1af443c8ae5058a198435b84f509e602bc3d4846d15a206dc0a440af801e135c00080af0d7a21ec5388ab10eea2cf446740af8b3a003c26b8001058a1adc3308321015e10ec66982c5024207940348ae704d64c1a0a8c87915ca21ec5588041029f167408b814988be0d3c2c140018d7a21e4572887b15620dc44a08911119224f41138eff02963df406d8eef0001025626b86bd058a1adc330803109ea13cc04a87a908da2b440db858302870d3c68b40cd93923df204ac0310d6e198416287350eda003c9308321015e1af443d859d19a6003c162812103ca01a4573826b13560252057c1210d5a07f40fd800906c60ddc2c48485075206dc4f682648083257c4ad88cd177222c2018c00f09ae010401880d117321af4440887914322b94623917d234e09b46f780b68063) (ReplayFast.packedGroup 6 0x2ac47be85dd0bce02f433c812502fa074c3c987d51aaa1ed407240178ca6005c0264023805e000404a8057004602b401280290cba14b43018c43253e4af485b92b513ea054a056c0950ad5008e477819d001e00bc09680950002015c06880230cba239c47586bd10f629c444287851102202c16a8029019e137446e88e919be215c47080d70562424405640d7801e02dc1e482ab07660dbc7f440cf833a003c017812d01a2000447386bd10f22b9443d8a71110620fc44088711562015c22f8ef9069e0d7447492e119be26b47b289d70bde150c33e832108063fa2056c0ad1359008e47788ed001e00bc04a80d10d7a220450c887915ca23ac52c887b1562067431489d300461f0c37a89010bba21a4532810e812b23c404a82c500020b5406781bb15a228a47938627025a0a2c01786bd10f6220453888711432036406b845d0acd035e0ce802912ea25744bb88d109ba355406f892d015e035c45a40df8816140206cc28b11da23bc09686bd110620fc017828b058a22044738ef90002025416a80cf0c4e00a40dd8ad1145221c40ce92e3015e229406bcb791a3a178c66240cf8f360b1414580290e761a9435386a90c9202cc38382970e0a0a545cf8fb3204a157c00480c31d5603b40f94095825a0b1414582d5005e003c0ce80d703763c9c04a86bd1102286443d8ab114e221e457280cf14b2239c47786bd10f629c455889ad11d23e0446040cf92ea25a42f380ce81af1af443d8a7111022864558828b058a0b540ce8001001e1cec35480b313da0a4c1dc8095019e23b499188ee819f25d44ae896911a213742c38d550f3d013639f804d1cde06cc34d8acd182d02de39c873b0d4a1a9c6e140b3816607644f840af8b5220a4167404d8ca61cfc39c402f8dfa237c35b8661000239ac0de8025106a00d40968bb511ce013447884dd00521adc33081bd005e0ac437e819d11de237447489ad0d7a21ec4428a710f0a337c84880ad9cc23d944eb826f05b100d60028535006a1622026c12d000239ac0de8bb50cc21adc014804d000a00bc47888ef0d7a21e4572845f069e3b4c06f88ec809b39ac0de86610d6e37ec2c4834f08be1e944419022806b10d418b8fc6805f14ac8384001940600bc000828b243100be000802f001e00cc01a80b71d7d00d600780330a661acc32e84f509e606f40dc847b1da617642cc8fd2805f04b4000802f014a135c47388f32046128c056402f80020a2c9128001005e16e4026402f806a04b446f800f00020a2c06886bd110620fc4428785005e003c26b819d00020a2c06888dd11ce3be4475835d11de42444d68b830156128469d8f6504de0b7a040c603191e359a017c00f09ae0004145802f01a100d601a88f1000202041a784d7005d020629986b70cba13d42798d3d19520a42026c65d0e7e16ba01ac0010a66003c14584d7006a1db475f81bd230e3b4c2ed834f1a2e1af448f8909131a117c1398c33169500d647886bd11de000443c8ae50a661adc32e828b09ea13cc26b845f069e32cc769912b13ea041c0db85d30bb2180c1d986b102b608d40fc88df11021e0443d87db006a23a44608889114900d645391bd1c9100060078001006a00cc3a483ac806b23c401a800f00020b0426b804d1612194c3a681e1002e30d434d86a10806020411086c31106494441f895f0d1a1422040c2ff060a419c524819901160ab2026c035001e00040ce84d7009a0204928895f0d1a1af4056c87b110629c45f2408191da0004240874305820a3409e870e809b0b54007893b1282250c49f804d245a328a026c629127a1af42ee8f7d10f62204558887114321dd433c89d31b2e05f409287d703a500d600086fd22e2000437e91050d7a04b400780010dfa19843b286b70582135c43c8ae508be0d3c6598035009a11b41098582809b135c43c8ae508be0d3c0ba858f0c36320c025804d2286299c37388d31f3e0542026ccb303ea26d403480ac806b49444bf868d02990006279800f0002194c01a80330d662e843a28593037a06cc55c8583009a0e0c5864035810245c401a800f0102034400087b1132a1b0c476800f09ae00043298035002e020439f87b1006221ec43c8883107e035c06c8113019e02ba089c6f511ed02be572845f06ba2ac40ce88c11df21bd4057890081b31bd447f40d78dea240a067cd270c1a34ba040c0010bea441400780010bea020401a801709ae035c06786bd197a067443d887911062ac44488ae5107e117c47986e712be246c4b5868d1df217c41409096819f033c27a84f31452183c3ef81870f99035e1de800f09ae000433685f5197a02041b8819d10f621e44418a7115ca20fc22f88e701ae128c7578509054226fa06bc0010bea23ca057c5e701ad020600080810f62441404080010f6200d426b89a310f22b9406c91a6810302048b88081000200d400b865309e61cfc02681df036639fc3528e4b015d03663739286810300042fa8e6c806b000401a858b0d6e14ac27984f5067e0d3c26b8d17231d00d635b800101021ec401a80d9163211b406791708207345c36140cf8ca60b140348ad1154606bc790841f0d3a37cc1e78f3a806b000404087b122e223a40078001058a1adc73f88e3006a24bc3468329019d00d6007808109e6000416286b71cfe238c27a89910ca6040c08980352205))))) (q (q (q (ReplayFast.packedGroup 6 0x10600c8001009a010435286a70e5a01ac1d892350bb101060208019000201ac32d83b117d628fc4fa85e909221ab4034864680d70134163805e809b006402686a50d4e1aa4035865b16ae26dc6f9898f22dd01ae020800100322e3c02fc02300550136020800100322e3c01180fe80830064020865b004643ec000804d00461cdc0158b8500ce1b3c0048437172a1e24946404180020064020804d8d4e1aa420a8b950e4630f2020c00100be0064011873300560ec451f89f5233a2e5438181670ba90066736804100322c244774019801e00640008041245a025c06882d500d623b435e8881143219b431489d311ce238c45188e907c20132035c06b1205025e3a182bf051a1cdc38686a91fca27c47d7407780ee3312035c6f512e9010647888ed0902010434a88ee80830104476402f86ba00ba020c48100d6006404b88df052607d44ce800f0d8e21ec4408a1910f22b9447188850f0a21c4538820104921bec38a88eb0c5229640648e610162359402080ae81631b1c43d8a71110a1e14730888110e202c204bc06b0032237c336829303ea025c4cb88a306d5025e35e887b110228644388ab10cda0804475862913a6228c474884707c22de433c8869039e1eca035c8df0032265400086c311022864096824900461c5403583df012e0324361887b14e222143c28e61110221c41ef8a1911d63eb405785e10bc60432064c8eb13a606a415c40b1935a02bc2f08d04815f19e433b83bf1ec9025e00c81dc80d719b4333802b00bf019c163873b0d4e31bc25d848a8033008c00086b700321d0c023c737157e496200cc24d00322372017c4dd08bd00660008bb50d6e008c007801905620b1c017879b0e4e419402388f111de237c47380538d822292023c591016100be00c82c70046057c0008bb5005e23ba020c5e10bc60a12017c8f111d2011c0008bb500320b1c017804111da0a4c0fa8f7d01aa4162023c001176a0064163802f0082003c01188e311d243ec47689950d7a177477f8321008e10dc50881fd00d2124c4d58a84808f0d9444088710d6e011c0fd85370b12032c79e805f0802014c46f405f890e0e9c4f6826680a7100c42c4047a0720d82020c6b700460004007859d00562bf41b38365015e1aac0568ad4805f0064163802302be00045da800f005e238c0208046805f00bc0078019056200045da88e30da201044b0898712da24c446a899506523d5c57882031d1101060078001176a2154017c001176a003c01788e30082011e4c3896d12620ca47ab8af101aa00dc74e4041801e00045da802f11c60a4c0fa802300320b1c01583df056201044b18981123e24cc4b7806b00be378c9308acb109e1294250850304420e92020c00f00022ed401788e3052607d4029802300320b1c01582b10082011c04b88e8808f000c21b8069023612440238582812f1af443d8ab1012e220440588850f0a1e04538836707be1adc004853707fa15fc0838c1f069e265c5e2811d19be243c455862f1cc2072c3cf4041801e000447183670d6e02bc4fa80090a9e0e0403484bb020200dc067402f80a600045da88ef001e008c0008bb500320ac416388e300560f7c01789631302247c499896f11ae01ac02f8de3133e498442784a50942140c1d2402f801e008c0008bb50032238c35e887b1562025c0178d7b11be23a42ee8de3019222aa017c6bd110a1e1443d8a71132a0b1c015800f05622ed435b802f015e27d4245849324c2010447440af8a6e02ba017c2c700560d9c35b8069005e002435580af822a0ff2029c00f00022ed401185bd015e07d414988e3019a099c0298e9d006e033c4c3896d1262034e1948af0819f033c35e898112de01ac2ee8b26819f21ec55888ed184223a2066c1f500c201a47af8147017b2ad410c40af80022ed42de800f00320b1c35b802311de02bc35586af086a10dc0158009022a16241a783f50ebe097406980d511e21af4440880b023a3df447440af801e008c0008bb500320ac416388e3005e122c248849313e212ec290926102f60edc03583df132a1af443d888514e21e14020896b122e24ac730862f064e1e7a020c329125e243c4638e61019900be163806904b600ac1b6800f15b20aec12f401980321abc35b80010e76008c0af806704c60a5c46c40198d6e000439d865f0c9200bc00c8ae90b1e14ac7cb80af00120cd41574019805e1adc000873b0cbe189c1248bb50df6003c011871508e2057c033848b09222a7451c8047092627c4184817b015a23bc1b8859d24c2213441189950d7a2a1443d8881156221c40208dd9017a00f400c87910ffe1dbc19780db1efa1e5a05ecd510f9500be35b80010e76197c3138737176a008c05e8ae90a5600ac033842d0916124401783110e061c1c2af818904c902f60008023001e00ac033848b0926498442a89431a1e25b2035c933065225ba01ac93b1366256a011c001004a003c01180330cc208443598e6b037a00d401480bd00d6390476940bd801e008c0198661000208445ed9170816714ac7f740ad85560f247f44017976a005a017c9f11a91008e01780232449025635e887b14e201fc3c8818503022db2017c023051639b2011c02f012a000400b80230ad6029446f4095800200bc00b802311be0b143a1828d0e6e1aa4059404d8d7a2204438887b14e2) (q (ReplayFast.packedGroup 6 0x6040fa8003034e30640108e0f005a3cd20d3c01b01223b420d1c2930e1a1c3c1ed818103ea3b540c68c0f00420f9c04880c51da1067e0fa806d15ce0b44551419783ea0a4c0cb419d83ea0a4c10b821911263cfc0228197a0d63c9a0c3c1f5052608ec77192af043201cc02180450c12383c0368025013a05cc79341858eaa237a0c0c1f505261c343878a5d152a1864043924501e60d2a0becc2f127901ee54385451e9e082403d81851ce905e62f7871082ef1d0476580750e1905d6301852d1b6105c635b81698b2214ac2c240d7817627bc06b416189823da20afcf5109820664765415d898211520adc60d16c1056623084c11ae9054e00d8167204d05461eb821d248a113c267414f9be6024c29c855f07ae0c442b68020829b10c419d84591be6157a0a4c6e9027d051e26f84d9027f23d409ec00111c904e637788f481a303445ee412d83a2103c00680ab0a1e20ec41e87c5101221c45bf837b0aca3a62092cc8d245104861088cca819b124c00087450dc6033208ec32911c1045e0fa87511e0a0a4c3868aaf248a021c20c411384ce098404e8e8c821f27b4829410791ce230446f8d0311b9040637686ef12a103fe0fd872e81db4abc01040e59ba612dc6ce40d98bda3daa06bc70f0c163032068c80515ca3aea053c49b014d033e7818713053a1daa066cc3712ae259424a894681931d4c05dc70d0e160a5460640b79be64222058c3170aaa0eda056c363066a0e6a052c021152a2b3a04bc4f9000213f200ac0010029025638583d50a5101fe2188433001101d62628e2680e707d410c8f23008a3ffa035cb1d0cfe1c4a032c7251745017e2968e2d0abe03ec0799019079a0082020cf511d96023c54a4031889a020c6c989b91af1006625b84c111fa136c47f401780fe081a007cc9b11ea000600c86eb001e005c108800100663dec65240198002005c275800f006608447bd868511e5005e00b800109d6006401880290cb6017c02087328063005c00c806500624892032c0311f35013635b8bd680630004275804d00621cdc0158001096201cc03a91828033005c00c805f000213ac3a78029004e196c02082c91d49017e1d8865b000213ac51f89f517021244900909a8033005c00087411f36489200bc8ed0dce0064479805f009a005c00084eb00ca01ac1c88e4f005501ae02f801700560004275804d0e6e12c403983f90cca094c5b5406580be005c335802a80bf0004275804d0e6e12c404e9183145a445a018c00109d601cc02681c10e6d005e661803111e600042758073002e19841c840318062000427582c50e6e23cc026c6a7000213ac2588c168063330c00cc0010e8223ca000c00f0032084400092248047166c5b74001801e006401980010e7a2f6c6748abf0caa017c04e80230b1a14ac6b48ad708ce37cc712402380be01940078019006600045ed86550e7a2afc6748bb500461abc21a8437001220bc03584bb009a498c2149029006101364f882a307d500c6007801900661cf402f8865004610dc21a800900ca20bc3598e468047000400c873d19d2017c04e886500ca003c0198bdb0caa189c55f8bb50d6608440119107027e12441e4803110b640a2018c031009a1b4447384690db6166c47486f506a1017e00780190066000439e8abf00bd01960078019006600045ed86550e7a2afc67486b30af629042b9809d0db604e421a836906fe019407889f108cd0196007801904221acc0008e650e7a33a40198bdb0caa290404e8139157e10d41b488e30562189c5da88dd00ca239a035c70b0e1e1a1c8c1406591be23bc4518dc71182216c4528b790fe2360a02bc0671471014e295858b0afd013647f8905120e24041ca88f880330064478404187621a943538a4b0bb20a1c0018170803300640209224805f032c08d4019803200bc32d8001008202941d88bc9016d00be00c80010082003c026865500ae00bc916852d0c061f646b38559132a035419086c310f629c43ed88e3087a124c6c6826b13b900be00c80a5003200042ba804d0caa008c020812d0d7a21e457288811432015c31388df11ce23ac47788dd005623a40178ae10ad223842b3834f00a60acc1f09091110a1e142f7887b14e2337c4408a191f5a21e4572802f1cc20432029c0010032014c47386bd10f629c44748cdf11de22143c289ad0f421dc43e0809500ca08c40354065801e043c05680bb001227d4032406b83a2299416f85ef0152275a029cf5d110e124c5e1404d808200640118001009a3bcc096805300ae0dbc035852d1f3101ae020800100ae00640528023059238c40358575001e1af4440880b11ce23ac47788e910ae02b4470405380820064011853300a6180c7cc85530bfd014e00c85330d6e04b4000804d014a010477982b10aea237c47388ef11d21af443d8879110a29c4572878519be014c2c0857f069e117c26e8097132a266408a8bbc812f39847b2887280a7006400085750082013415880a51de623bc35e887b14e2239c46f805300020064052802300820b24718806b001e0aac299857507923bcc7698097003200042ba800f15f216f204bc6b7001e04547948bbd0926039a029c3690b3a014a035d18302ba1242026c019000215d4020800f00464ae439d80570d4a238c7cc86bd1102202c47588e711de23a442b80d711c1) (ReplayFast.packedGroup 6 0xfc366875108c604048ec8187050a069c322827682031d440908b1c8197239c68888e2807f00fc3a880cb1e0a04047dd4107820e23d2080c75101963c1401f85fd000209da065c03f0c2a17f40a087510c46303c0808683033a1acc39a8733034e1b7417381b3012e07ac0658186833b00fc2fe861513e20672080c03f0bfa18544f88c0f0282188c08080cb04ed069e39a80a10e6504060d382790ea21b740a0803f0bfa1854311810104fe0a04142c02b012e194c51b4281955e02346f9823f05860c0a13fcc5b143d040601f82790bfa050430a8c0f13e2124c2ed810111b622fc4b9884b150109e601f861513e217f40248277a11e241437b8950834f00fc30a89f10bfa1acc0cec10111e900fe0d386b30ea21c2c386803f003e131425d84c907a6067447a80490ea21c2c25d8ccc833b1d44359819d18e6335a0cec09315be032c153403f834e1d44385870d13da00fc258819c807f067435a875117da00fa0d3c7510e161c3404986db034e00844f681910d46146c17084650706097401f8d3d0002350a0d3c7510dba024c00f829b098a13241e982f315be032c5fe82a682831d442cf860d04ee069c35286dd0e161c34049819105e600841eb83d317ea050456f41a78c1a167c3a881a684ef18342cf87510d4609dc306859f0ea21a8c35286db0e161c3428d829b01260b840108387032a2fd213bcb1b1c49020e0fa82931d3a099c0168083032d08061ed8df3040109c635e877f15b509be159826f04e1070615281c082eb305426f800111b5053e0ba814e84eb02ac48742739a021554704426d84da13644a9426d8002453212fc239210d022614e8aaf0c2a1a3c0448c8684bb1c2c689870c84b714c407e418184b60a8c1528a950301096e3a0825483033034765405f8302180c7818a5d149e024c02f42558e1a1c3c30c8c0c849b13bc12642538e7a33a439a8bd1049f0ffc04b41ed86020c1c0d981ec829f14b43018a5d0e16024c0108195029e37420bac6090e1628b41eb8174849b13c4015424b800e14dc685424588ca227a121ce0907f2174a120c3fd0b0a342c8d88c4a84473fe46cd420b9d7a3b14105827d1ae5085e0fa82668427174c1fc85d6841b174c2ec83cf0769067e676845e824327b43a884c91e0901d67818075033d032e10884cd02421cf40658049092623044718ccb11ce1df446f420584ce098404e82d08243239c47181210196084426680490926237c3be88c083d3281472841c198361c32090c21119b2135c0658211099a012424981210d661ccc39b81c105620b1c0158a1f11ce30540f485b10dba088459788df104229c40558785107223bc635850f05ba09f475a41e981ce29c441c88ef11ce225c46f40cb842213343aa8c7307b60a3485182bf1996084424984cd00921d545498c7307b60a3485182b1057e08f4267808d060e07a4102831d1142032c47a4205929e1bbc4be4203a0ce1d5430e420184c63f940438020838705bc89e416b886610c400486ab02770d0409d4119805604640b58659038507fe2ad855901f61f1a0fcc2f5005507de12b833e83cb14cc1e78ffb03c907ce15e8260826f15fc09b8588837f15fc61481be83e323940f7c49511cd03b611b8cbf149203b20f2c5c30afd0786237845a80bb017424741df8c9e193401541dda52e43d424741db8186046a0ecc6f10dee248c000891283af00040eb85d30ba2403c00f8ffa83af000430286071ff6403c2ec41d38b522b1a0e7c02b09de3ee205dc0bb152a131c14b870e839713948a941bd8f02202c5bf8c5106f106be2968603034f1c2c2ac83d71c49068e4fb88de833f1c3c2638c18833b3334798418797921cd41ff8736830b303c223907482ab08e453c411f87b21142060d1d90093068c39e81510092001400181a30e7a030421781b914223cec8a3811f1a8101260d1873d009208440a8c8f502271bbc47240cb8e3a1bbc3188952809301247c581a30526032c54a8617008a01cc74e86d70aae116a065c15100923e2c0d1875103ea0a4c0898155019606140c380210c3e01140b78ed0830f068c1ec83d50776061c008819d0daa0e820c2c1a31f16176c3a8873d0ea6061430f83d9077611440c38ccb0d561a9c218819d0daa342c69888eb24d2238421588e6830b26e430480451eed032e0fa8293036e032c61d8ed102e701144dc415583461d443aa87eb03ea0a4c36b86d308ca085c0398013018a3cfc3048173036e0552089c1a302a201247c587510e7a1d543a981f505263c9c133809d022608640398efd079e10bc244918505a1044e0fa8267013a3c5c36a86d70d96044c16890f100523e340c286ab086210bc2c08f2b1dfa3ba422d418588a211541ec899282a301247c581a30ea21cf43aa875303ea0a4c00f801b031a186429e80731e4e099c0cb80110daa1b5c3658067085e0eec16886b11e6600a46fd839e8093068c3a8873d0eaa1d4c0fa82930e0606e476a8049181e132c29e84c902ce06240b18011042e08740a880090daa1b5c3658447033e15843588027030a0c6429a8429073223a466588eb145e239c080898b126e177479c404987ce03140c48009009202440d382190a5e1b543658f590ab1012600480490042086476883d70daa2f9a0d1c2930e1e06bc0d181bb800206e625b80c0835f0a4c386870f07b6))) (q (ReplayFast.packedGroup 6 0x35ca17fc9f523c2350424742fd9b36025c24440158b1e005217cc04515290bde1af8d2306590bd6208870a85e70eac30484bb196901764fa8093011e01741d9921c85e3001c29d82e085d306546ff42e7885e000435880c72522374c22b876900961b6a172d00d0422462a060d1f900df1694060806f0072090e2968d670c0621042ac82430bad01be060806f04223932171c86b215105062c68140829f1d4c68c814e85c3174c2eb83f9076906d60da803285bb00a4012809710690b6635a8bdb0406270a16ac3fb17b506e639e86da8327303c6f9819303710b4e3a980d685a3190c2e9421f843e2b9c2458a0f091d087e0338a12843720cc71c414d8436053410f40cd8682169423283a1073a0fbc06642cf93ce0f0a0a6c6ad029a42a2151c2cf01f7303c15180fa859f0aac1678a95008a0a9422c855706764392167c2d1059e1dcc05fc531017d0b461558459059f0d0c8c440fb8996303c54a80fb059e087435690a90676157a167cc0f01f6132c54a844f0abe1f4c05f404f89b2013a126c24d101e00aa164c6351a950af637988ec857723740008cda839f00040e78cdc8567238c47083291651073e0e78038855b106c15642b18e962fec1268732855f077c55d8582855b1d347a54283858642e212dccef088505863ab8160846710fc71b843c845f1d4c76142238b1a11941a0839d07420d9406641bd88ca33da07ec0c301f90696572840f09be139c22f82d7028618e41564157845e00342958781037a345457140cd86823e342148ac70ac2007c12d40bf8a5e46e205bcd35016e3c0a040cebb11f100f63a980cc8063052c1958bc0802f00f400b40138de21c546a18ccd262e10bc25b801311fe272c0ab87130e1600c40d2852d01020d0c05f80690a2a05720d2c4b70e2609ac38582fb139623dc2178233252e088c1d58227034908ce25b842f0986057428a8b52844700dc94b8d7d075606968c488c2806312dc2178e790776144428e80310915055e4e588f7096e10bc2ed82850c1626e4480822304661b1443d8ab10a860c8473c83bb034a023c28a8b6a8027333498b84b7085e1bc438a8d430dca1aec27f80131cf20eec01b929707560f240188b1f09ae033c2ed828513720acc4808071011e144c5b68d3511864a5435e8d7d0ed6038c44182d5107e0a0c15087e6819f12dc1574013896e350c35d83210566033c389870b00960ac4461929504d61dac5438a7d05f2035419e83430026055c8de42b38bb60a147a1890085631c4c38582f70ed50abe8b69202855b1dc406c42ab996e03cc03f41ff9c5a07fa129c03f04a500c625b8030855300045d240e5885e0392031c063085901062608040853719545c3406f8c7600e202cd0030071002602c800880c7018c004402d805a0022002c00500dd01b6002806c8007000c036412d845e04b2145c28b12b10a56142860311e60a4637488e4848b169c0b582448517254c4a7894b1b8a249a0e7c6b30e8e0a2c16382c5039d0a2e3a386b319d21cd432e824c851331ec47942878f3a065a111c81f04450a16000860323f1065e015865715f9010e0488c0f096e010c0c4819685030f6c18082ff011a064c010426d89fe09b213fcf8307b61c3213bc039029f401c0a742398a4614a4277842683f334d414a89ef1a3d045e35a85330caa3afc7bd804d022e069c16281f9012e0fdc51f4203814211ea0fec0a90a1907de00091f883bb230411288de828f051c47341b9860e0bfc04c8ed6820b1ad45374069811e065410a82a68073080c000914f1a8600fc0248211037210bc08282390ea6239c0df80390da6119403481dd0dda262c4be8d31126e135c79c8489142222a42ed82e51ab618847d941dd92fe26144ba892f1a3649a426f8de105ad00e61018001229e350c0dc8049042210bc01c41bf92361bb4491410991a61bb446d4069840600046a18211085e453c0dc80490072080c0008d43042210bc8a788150d6a08e43a981b9007e1b4c03480090a6a1ac4084830f05ca145c6cd81f68213002429a842f000239e40df831703b901a6217800100d207f45088e33230a13f43de8108847300040dc82110e1e27b43ae8a8c833b32740ce8982840723b40f5c6f311c9072e39e8faf18e60afc1ed82028367418460786191e0d02ee3a980ba833b1bcc4ab41418a5a180c2ac8d6718b247540248dae82432b4c5e641179d7e01340508101830e025a066c03f08c6146436f403f807e033408088e2819b06cc66e40898dee237201fc1eb011210e401f85ab0b5a0672044c03f019a16b40a0875104720a74044870c819b10e401f859302821d440e586b304ee045c0c381211efe033414288e9034e0ca4313843d102e294457088ea822f072c3598439007e16ac2d681410ea23c2408b8e46841700ec5f488210fc6082a13bc03f0b5623820e5c03f0b56072c0d989270dde24da0e5c1cb036623920e5c27703d601240d9803f0b56164c3a888f51efe332c13f895d06ae27ec0e584931e06257a13fc4951416205c57282798de20e4a13bc439036600fc2d585ad028209dc377837c84ef25344578a77119507ae0a088e8824304840d9c03f0b261d445f68032824300fc2d6823f0b5605043a881210dbe1acc47a81b302023332090c03f0b5616b40a08121036723a40cec8c1114a238c53b88e08243) (q (ReplayFast.packedGroup 6 0xf2007c4ff0242003c0a38097033623ca04bc4990dca04fa007c121019206ec0ee8a470b6e071424984ff0e7a23d40898465085e00e40728dd30762364c2458097001e475a0eec4ff028e237c05588eb11c2071401f832311dd048609081c5829223ca090c0c909fe051c01f88ef11d606ec0cd88df024202ac2db832311c1066e064803f11de08f43aa8cf503360712090c8c1019213fc0a388eb0376237c0ee80ab0a1620ec41b87dd104e29ac970845f148e11941ae835b0e7a23d409c8c9b18f2239412289af1ba623a401b8ec48193238c01980bb007a239c0f8829111be032446081470ef903264718033017600f40f8829111be032447981bb16de012439e8cd6819302ec479803f11de00f447385a70b62238409080c88523238c05d803d11e606ec11e8a791d9e3ab2145c02f0ba506ae1f881aa84db417482d4251858e0b1401586510bfa09b450f83f704a21752136c5fd0d4a174c128c2510e19040632581a702022ed2117c7db111d06de0e78f0c817702ec0008290828b0d3c81440c991c2282c47440bb8df610e4172403d91e605140db80c90bb602ec0dd803d0092230415988e8838b23b44708ee711d506de0e791d8828b23cc0e7822f028a0b4a0cdc1bb08ca38ea093c0010a6619542c0857f06ca0d8c106802f836e00ba07bc50505bd03b61368960819f1af4441883f11023d0c1f082a12479020e7708cf50606033c04187030c0626e4304804503c20d1c21891ba8107033c041829d0d122b7466b4083853a1a241818cf51dc22a3c0fa821f01da44e46078167187a020c175804315fd03b60fa8cf50c0626e43048cbf008a03b41758e9d1e7e3c9a067c6891dc2049c146821f20420c0c4738a8f1dc20c0c3448cf505c2049c146821f0d7a220c41f828b181e033c0b38703110221c419c8a190dde249c4a78349081e18c4116867b06aa07144a6819b013603dc2dd428b951e0c0c093828d0d7a2204438821f0d123b8489c85db068a0a2a10fc42f096e363c0308e1f05da087a19cc8d50dde232c56e85db0671049e1708ee1151e004c0934349851a44e456e84931296249c2078e56868b1bbc1704339919a231c6b68b5a85c31a2447a40cf92a61bbc4c5409b8d120c0c770852d0c06359c2ac8343067629f406782e11b1a062460740958e0a13040478199004202541ea851f01360f64228807f216a3e0c7ce433792e6261477f898a866b0bfc01b86ab088e157c38980d504d62d7a178c4c9181e12dc4f68ded01fd05962648c0f096e0594178422b8456038453d432f8d56115212dc00f04b50b4e47a8039201a0b4c666432b8c6e26b2193c84110190c8e207855116490c7e4dc860b0376303c523889b00fe4a2c855425d83761c2c3868093180e0a9c12e818b11360b82012c029004a025a18ec091054a086203bcf5300ed0c663cc88630bf10c562ee891684a706ec0e782530e7a00fc1848fb5034d037e05480de836b16a42658a95036906160c2807e860f0c1c01c419b8e26066c607412f91ce23a446f88ef114a051c09788e086231d5411f43098376025c015923f19d10bfe22d8457181e1f4c03f42f38a6a0a62173c4c90c260cf48d2424b8d4e01fc11dc115049505364168f9c81f303e4082823b14ea11340a641f78abe36ec2b040638b4235da02ecbad1719015e7b282de804f05ac7d5400f801e009c2178b85076614e46cd903d02ce483c0cc8e50804f019c0138b1f096e07da013c02713ce10bc050857700ba366a013c42f13ce009c02b80a10aee366c1db801d00ce018c87384591f3a00040338a9d229d098e7ce845880bb019c1318e1307561b3c02e802085b72ba4825806285b318d452642d593ea1e6c382870713da0bcc2ac82ff0672426a158c9632636136400089548553333c478421f885e087a0edc743057e076a143c27d05b50a162648c0f14fa18643864173896e46240b98dd283771acc47a91d70d6623d45d388f3050a044c14b86a90d4e06ec1844285974e23cc35988f5050a044c01f86b50d4e1a9401c81bb13720aa2142cba711e61acc47a86b5022600cc01c83ab10ce0082130c039200e0a2212dc59d0a660a1a0a4c6e5029106d66bb80f7181d051601984630ea606d208ec45f104a1f6c763405b858e09840b3826300b6008462092b9000226e4386873d0e821d0c14282b10926303c1e983d7023a24ec488901f1271047635e887915ca21ec538843d087e00dc16a8e9d043211ac12380f9028a047412d42d58d7a21ec53880e68563016c6c74285858e098c02d89b90e1a1cf44784205804a0812139c5d903ca174a126c14708bd090e35a857f05aa0b62100c6b70401090607d845906860cec71390e484031d2c1588bfb0ca209320edc28d0d523ebc100870c829f0ccc228414188b2021c90e40c1835e180c6b385330d6a00fc0a7873d0482090c42081db13a20b9c060814084831ad429986030ab2359c0248b1304e5076e3018d670a6621042e9865903b61ad429986030ab216141bf8240802b14b41428015158d0bf681e82fc861f008425f8aac8613018410f430783f22fca176c3b313cd0ab61ab885284af1d3c35b865504ad079e3a587391fc60ab420d81e705da12fc29242578e6a41dc399420384ae080a182c7151e190b4629982d086071d6c67a43018d7a21ec5388bc11aaa) (ReplayFast.packedGroup 6 0x2b1c093814c80a31114223816b068203c42c78b0b009a03f476f82cd0a562b1c101847b1b6a026404e8627055221042ed840316361a0421482e90a46099c03282cb1cb647348e98e11236901361a0807f01e62c2a025c5310275012603f845108aa0cf494c403f80fe4a3a01cc87900910036006803391da00040f5402984da2c72006c00f005211bc014803f11d6003445281470066239c00088e5001e23c429688e90d7a21ec4408879110622145588a1915ca20fc3c287a309c6029c1ad81c50d12237c84880ab17063664249804a8067051c00088e711ca003c478804910f6220443c8883110a2ac450c8ae5107e1e143d184e3014e0d6c019868911be42440558af31b32124c01c88e90097012c3898b6104d6015c477404b8bb617f42a288ef168a043201cc03903a501260079022807f00a4473800d114a0004472800f11e21adc32a8533007e16742bf8581069e0d8c08a87a30f4a220c59588c12152049201fc029007b003c2374029800223940a488f300471d0406b8088801b003c4788123005223a4296803d0c8a17ec2e98bbb005e238401f88eb06ae11bc006874b16aa220443c880b15ca0dec011840309ae079c86e403f8d6e02ca01ec02911d20a5400088e5005223a4477803d11c2003c478852d024600fc11a86c311021e04405804911d616ec1ab85590642367a024c8e111de14b40918001001e1adc12b86550536237c2e98ae3005e035486781f706863fea01fc00111ca00a447488ef007a14b400788f111ce048c0a389c10002239400787a325c20d3c35b86550516433a01ec00f11e214b4091834108c208d447381470d8e220443c88830f022b9441f87a3014e00e466a855f11d60354271835b19e204a409581c7039a01447c340398c0600ce37488f28053048c00088e5001e23c401488ef038a1a2446f899b0d8a21ec4408883110a2ac4438883f0f0a00cc230824711ce051c69080ab1b06029c5c1826b0a1a09bc2498d8f11ba1c4c00e85db00e62de446081ad1c5e3312019c00f11e200a44778123038a1a244cd86c510f22b9429f800111ca23842de803311d600e42ed90791d76239a01cc00f11e2048c344899b11be1b14440887110f62ac40e88b59172e239c4608741016d00ce00086b70caa14cc63b802f04e500a6091800f11e208d4363887b0fb6071454790cb0e7e07e446f88c111122372011c74b25c2117c35b82571d7e0804026834f0142061c05a400f838a00cc47a873d037600a401e84650dbe008c007803f0d1200e201fc73d037608fc02480b7030e094a01ec03f11de00cc47a81cf11ce0004472802311d6003c45280d111c100ce38a8151004623ac18288f3007e23bc318803311d200a400788a50376016401c88df007a11941dd833d02e6230411f85070dc2176c025403d860a23cc01f88ef007a00cc082802880670714014802311d6003c00888a50df600fc01e88ef11ce01bc470803300020344472406f8df600f401f80cd08ca0d0407d82ab08a100ce37d803d11ce00fc47788e1081e003c452800d004623ac47a8631055900a6014800f11c602ec479803311be1d5413b40338052238c05d803d11ce23cc01f88ef004600cc0f888eb001e229409688e100de1cf413b402991c602ec47980230066239447486ef11ea1cf404b88df0052012413040978046238c05d88f30066239437788f503960222014c00f190a008c45288e3017600f401981f11182039c070820a8047025c007802900460524479873d022e00e2011c02900460b0c3a48ebf007100a6064866d029223cc07c80290182039207cc14701f201640a840f991c6239c46f91d90092084446081f10ef900a60a488f311ea00a407c41058cda003c097875519ea326a07cc8f3019219b40078025018204ba012c88b062206f2011c0f911c602ec01e88f3004a06ec01188c104be11a40aa402381f2238c05d803d028e239c01288f300b207c44728755004623bc00788a504522cbc40e8a71141a20e45c68b7511c2100c2cc810511d214ac03783090cbe090a082c03b01c2151c08e8321028903e60128149018323cc3aa8cf50071009604b8024805301248eb40258182008c0a488f3001e04bc0dd8599007214cc0cb80290cb206c457b847b067e046481385d90ba60d8c012801b03ca27c485840c1829223cc007858d018200e2072c00f029223cc477801101ca088c23282ab219103962c688df11ce02ac00788a5037623842078157107a051c286400f801e03264778023807e0712007c00f0376052447980c911c2008c523873d11ea476408981bb04b600e2011c00f029223cc0dd80e51182008c024873d23b10396471800f029223cc1c488df012e051c473877d03e208443f088dc8193025c473800f029223cc1c488df0156051c2cd81bb06e2103c286883b1086206c3c280e511c611a408281b901ce032408340e5812e051c473840f001e0524479838911be02ac28688430f0a166c0dd83710476039407c852b02421cf447a81070dde1bb447288ed05aa087a090c00f029223cc072859b035e00e2072c00f0b3606ec1b8823b029223cc1c4809701ca008c18380390a6607e418f825c81cb003c2cd83710496052447981bb0e7a23d437686f111da23742998bbf022612dc10f870505f5032610881f0801f003c4738097836e)))) (q (q (ReplayFast.packedGroup 6 0x6c6030814e835b032438740c591ea1bb406241a5918208b405f412f825a0692095c145029101b6095812f004100b6036802c835704b47c540698e2601a422c41a5824205320cfd0610e1a04dc4f6419d8a5e0cec2ac419b8a5616443d64199828204dc01041978076089456241938e1a1c2c09b8a7c83230534940814e82fb35045f89241029105ce48e83151235046e0be8942805f00bc08d85d30bb2001c30483f702a9037e24b8172814b178c2f080a901be275c6d1405d8d8e220c41f805d0926103c0fe813d1a5a22143c2887915ca220443887150f460d4c0a185010c8206b433840978c6a18cc16487710ff6025c2a185ef0cde02920c5c5590abe16a4420417389363d920b8c679078219ea0b5c86f0349025604a90788233130408c41178036045a04ec2ab0139041e3a1810682d3006c5f1415788e2133a002c4710009000e238800280db11c4036415588e20ed20a8c47109ed053e24788e4829b12244724149891623920a2d09b11c9050625e88e4827f11fc472406180c22392033c06711c904ee25b88e4826f12ec472413589da2392098c4e911c904be25988e4825b12c4472412b895e2392093c3b111c904961d988e482470eac472412193ea239208fc42f11c9025604a8f50823b03040ea41198e06064a08bc1991a650456230830e813b03ec04e411386160bda086c1f30409015e7848056820f0a7413f41059be60a02026c1fb0099000600088f480df48e403740a18142071207ed007038903e624688e481e71244472400f801e0ac2078c00f03c1039e0078c0281cb003c82c40e3801e44e206bc00f048d03460078962819b003c48f40c9801e1daa063c00f08d5031600789808187003c4a24093801e1ae2037c00f12f1016600785b48003071432280590e7e17f47b48b6300020a7c0378a7c80031cfc7b480c30bfa0164322800101260a9c0c8818b0356409c29c8b15207d030e2fe873f00b21914874870d1e06389c037c06f079a4042060c00f212223c205fc00f11e102ee07d870e816b1bdc378813e80cb01944ec40b38a12142c207827481630f6c08f40739e4201ca056c0bf013900fe607803e814f09f414382070e363702052c50903fa052c3c840a18526389c304856a813b116412083430aae462204cc53b1f11025e150832c80531cfc014406f8e6a28b44fe40598c8a1cfc2fe8b6304a21cd44f682970d4a28b465740478e861bf435b804680af1d6414682bf03b63ac439a824f1a9a1a0c6184053851a1d0c15f81db16461cd40f4824e80a31d0c14287431bad013626582f080970ca495040498c6226f2020cbc10a8e038c419403f80fe053c024403980fe053c01f40279ea241e4230809502b9009633d867903060f044eb401590f22b94440887107d20f8c6048e108013163c2958ac706822c2c012900108ca00e402580090c0600540268027201a1adc32a82cf03ae04da013c58f0a562b1c0048603004a40042328027008101362c7852b158e00242fd802506820a642e180508083005480640278b1e14ac56380090bf600948008465002a00e402586b713fe19540f2820f20ca014416d8caa801300e402583410b1e14ac01280f1158e002475180270ad6010494582cf014a453a020c56b0b1e14ac0128341007229d456380f100123a8c0138d9300962c2c1b182991eea01340288041026a30441fc826502e20962028c0390b1e0d045858363009a04d42c140098b1e14ac563860d00121adc8a740098b1e14ac56380390c2200948008465068218345db804b21b603c45858aa900a6015c1b28363070602c4945800905fa009c04680510a5602cc09886a100b2080c0378283201901be006876680b3028c00684f680a700e42c78341161614ac563805302d21a04629405783be4192020c08f1be6009a01cc58f0a56009486d834116162b1c01c8bb70c2217ec02b80f3018a030c0638afb0082016422c8df31c2d01666c982e904cd015e2c7852b158e00e42fd86110c1a00941a08d29008a144c22c8df3010e383c14440398b1e14ac0128011068203c45858ac7009a00e454a8c0f08b24a2c0638f930b1e14ac0128ac700722a541a080f1181e116430186170022013486d8b0b008a4a2c063884105d2364c13380419936470201cc58f0a560094008804d06822c2c01c82e301e601040ff80450281013601290db0682163c2958ac7015a0a641f68f8c8083163c1a08b0b01e60094078852b158e3a8c416845913c20a648dc40398b1e14ac0128011068203c45858ac701fa34a44208007018e00e4751882d04c500e62c7852b004a400423290db06822b1c00a80390b060d9410640398cae1ac47c6857d073500961a080f10b1e2c2c2958ac70d4e05ac026842f01fa210476f802500ae00e417f845b097e3a8c1ed84d30caa010201cc4610b1e14ac1a08b0b02d6013435380f101fa16141a7842f11ce00e4572819e80af1a9c0b5834101e2163c585804d01fa3b7c217852b158e1834028c6430339010635784bf1be6021c5a8826711b900962c7852b158e05ac353834101e22c2c02680fd1dbe111401283410d0236d2012c4450d4e05ac1a0858f1616013442086af01aa14ac56380570c2e00940088d931b7e0aa4028826910620104460803723a608bc104405782d61a9c2c7804d085e01fc806858f0a56) (q (ReplayFast.packedGroup 6 0x256019803880bb04f426c805c80e701cc05f408b8bb619d2039c07311d101e6361887915ca117c1ad8883107e21ec558809680e70254003809d00e6024c47388eb11be00144ca86c310f22b9401c813d08be0d6c271887b110620fc1b888c1087201e40068b9b01b6022a04ac007000a2654361887915ca00e4039845f069e024c04a8032813b027401c409585ba025204ec02911dd025635b813d012a19542998ed3166200ba04ac9ff2572279c08783af1445024e05f88df011f01cc0028007132a00e4473802911de017602e88e0811706dc067405d827a1b14441883f00f221e457287a3110221c45bd805c80f302a424d8af280bb04f46968adb00ba0d4c052814280e7001c0a3403991ea00e48eb40658de24c2a01cc8f5007223d43778007193600fe09d81f9019217f401f8712809300144604045800e239a01fc02713d900e6377811e804f048c0a7801f828a019c8244013807a364c077845080170124005400780ca004c3a084c11d96057c7a8813d003e118401f8027012a116c19780070d4e0d0419e8e23030e008430f81550116148c27889d9013d007e26080131d963d4409e801f13de022200fc01309823b2c7a88741003e2a5430b808b001a08e200fc0130e821304765815f0c3e306c00f40138982011423080130eae108c7008529011637c2009c0bf11ea1bbc039804508c21304002811f08a205741998d93029e052409381350056004c01c89e715cd01ce0228461000a04e4260811f08a205746c980ee808b0114032c16100b73c242b54045817e04e400284c12346011402d8d8c808b0014022805b8072004a022d1a309821c3c6c780450027004c47a4045823e06c40308d5b0a220522021c11f011e021407784588073047c26089ed014228b47118cf9029d0076264811f003a010c22a400b93160ad44834005800a09ac05f80c1001604f4865803911be239c47786c5015621e4441888515ca20fc3c282df028e2e0c60580de8073002c0028e2709920a943a08177003f0f540068e00801700147138039016e002c064801f05ce04e4091401f801600141498c1d04d602fc02286ef003e259a022c00b0072001471382930992047c09181910161002e01c80050272389c2648293023e048c0c8800a80730014149856a803f4254491401d823e02ec22a400b823e132422c807907b24222002c01d007203ec0c28c0f0166001407390a90666007c0068456800b007401c80b70e06059426084cb01721324607813b016602fc0608037089646e429c804521964a9402d80050a721b1c44187ab00ca174418b8c8b0016047202dc1f500b627640a94045803a028c01cc045003a02cc072800d0071011600e8d8f008a1c4c2fe80b70166032423080ad02b901ae3d188e6803b00cc07880b300e6038c07a801d013a01ac8a280ad08aa1164199837f2152087410c80d701d604cc2c180930fe902b6357807f015a41a207ac0e3035903be0a78d410291038e260846101de00e422a845b20ea0cf47bf8b66813b03d40d64073817e268c04e80f110f229ac02280bf01c6239c60e807301eb2abc389407380e623d2071c0e31f1503be1558158813b027426080b308c204e405dc11f032205f4228409d818202fc2608f8b013a3c2405984610072011405d81150272047a05dc0072152058c07f810d0006047c228832119360cda051cc0f0c1605948dc801f898204ec0a88c0f099602dc06480bb017203ec00f82cb000a028a05dc539209232bc81383af253502ce0a580bf018202ec86584c10d8e220c41f813b092623bc47384d90165039e10e80ef043a03d4073414b817603c609c813a817703c46c78d8d0e2601140a58f510175052e0788d8d0e2602dc2fe80c91b1e0114072807f08aa116428a8d5b02720532078d1a321963d4405f80c1027a1b1c441883f11ce136437986be813b0be404e40bb807a03c200ec0bb003a0322078c0f108aa0c4c77440e5800e42a46c78045043a02b610c80eb01ad010e0918190803f17f40b280b70e0e303c0fa909d01ca010c073401d8c1a03ec1559189013a02b4389801d003e085465c40e38e1e2abc06440a1823e01e46c9814f02920f2c2884079823e115422c851507960532039c6ef014201cc146801280e71bbc050813b0e2a10e438985db09be1c743768079002601cc1b881090ef625fc2b180091592038c4ed410f86660bca084c13b0e26047c6c7860900c206c41fb81251e36043a039c0130dde04ec389811f00e6326c6c7860900c206c4092810e80f31bbc09d811f029a1c4c1e785db02921c5437d84390e3a1bb40098061152a363c01089db24d225fc0bd8563159201e41b880e38d7a21ec43c888315622b9441f854308be0a84089407992fe18ac35e8271172221ec03c8ab1029612aa039c6ef00e6028609d811f0e2a0324387870b04d60284009899508a60bd4871810880e71c540398012816300f422a40738276047c0718f1b1f5e0bac01e8455016201cc6c9814907ee053a0a2c06103ae32c40a241d7824a14e42e841d5839e084c09f41cf8d5a14e40a28266827f059c9078f1b027e0bba0e6d2d31e4a00ac0908135029901b609381691e4a01b20e5c6390655071e2e88123004106f66c6814d024629f20ddc061029101b60368121024e04c40a641b9824605320dbc76f01b1) (ReplayFast.packedGroup 6 0x211c74980388027004c35e4039968e19ca009c8ef009623a4441883f11ea18e431b8015002617bc2f6866f03962d1c69d850e8027220c41f887915ca21ec5588aab000e23d431b80150ac6468c064824d028e3b3477c816b0072230471780130a86200467340398dde402a01bc6bd09be21ec4408883110a2aac38e8ab10fb621c441f878505ae03f415b8d45080e265446489ad1c5e029c4eb40198bda19bc00bcb470a19005600388e680273be43c884a11b590036830819f02822a52005c49f1aa5001e00588f5000e1bbc3ab812d1ed1002e02d800791ea475c47a91a3001a23d400391d6801326b43b889d701b22d32003c0bf0492002427f80050df6002c488891d122e1af443d8ab114e21f6c3778007132a2314717807b002e00c406d88330465002e00485bf0df623bc005804b002a006446789950d8621ec4408a710fb621c450c86ef002625a400b8f6d015e00dc18c827b03062a1a01bc3c5078e10f200cc015009623bc35e887b0fb62ac43778031132a13fc37d88c11c5e353c4198b88802b002409c8006801723bc004800b0c620054025801912d21bbc00940198c6e18c41b884ff0df61af443d8885156229c43c286ef0e2e1c640098d6d00de39847178103006201043ca83251005005600486ef000f0a4c09681ab000e363c2e28061042d001e14981f5025a06ac6c7860b00c2001c5738c41026200aa004c56b001613fc00286fb0012005400c8985131617744b9401980121bec00284ff0016005405f89f9132a046c0b98e03017e1b0c43d8a710fb6065a00ac0bf11ea06fc24e837111d2006489686bd10f6220453888710cf219dc0e483bf132a005200cc5271ad61af44ca887b156229c43ed8e2f0dde00c400b8b6d0436150a00ac015138900260048f8b0356124c06280050dde26144a4898b12e63df435e80d510f62dcc74e4009817e001460d8293193626144c589731efa03540048e9c8017002c05f40138a6604b401f8039026a04c40a9801900560a5c030816d15ce176409289e6801723d48d1800b121e010c48b80051222247435e887b14e22ac427f86fb0dde0112005d1a3002600dc15b82b511de001435e888110f21e040068c5911f2139c3d087c10016240c2c888a7046207440884013806e23bc15b80050d7a004c0258879110221c443d8a7100a900e632c8657009200e202ac8e111d20ca42739151009b1dc406c80ae809700144714049826a00aa009c6bd10f62ac431b877111c623a4470832922a2004a01bd1a3006e010e8eb800d8dde003201bd1a3006e010c35e888110f2286453586f10e3a240437784d7007e0cc2021d1a311de00dc02184ff0df61af443d888110f222145588a7110e229ac3c286f10dde00c446e812d008a398c02480711cc226e41138f8b118d01260578f650bde377c33d404580620ca450581791659010e00289250d7a220443c8a1914d62b84892871d0dde24fc26b803f825a14cc01c8153000d00e632c86570056019c07c81230b86418a01bc00511de238c8eb88e90d7a22143c2887b14e22ac431c863709fe072c47080390442069414981f5043200dc0694039865220ac3b886fb1cc23ec437780d30096036425488c1006e152c1dc828e803326e40e34007825a0064091812513da0084003802980c2070a00cca3f025d0036296860300da04b400681cd024627b2009c0d916590036096871280132b0c55a8e0e800f04840954005817e237c002801311821c5400389950052003400c8341001200fc01c86030a5a2cfc0e9818b01aa174c362862710f6220444287db10e21e043c28b35120623fc48388a703a22de468e8129080e042c15c8076807f056c5d7860d181e06540314019801a00140098995008a0064362887915ca04f437b8042807300342b54019808a0014009899500ba004c006800700aa23ba006c005002623044ca8029011e0d0401c860300320d0459f80d511821b1443d87db041200dc0068dca807300cc0094019801a0cd2009c0190026076447b40198052001c00280390c1a004c01f83411776018c3558069092606d48e08b5100322e0c47f40438102240a01fc013009200a401c8005000e2654361887b007e1f6c48691c1166a168c06a8d670ad500fe00280070086004c4ca86c310f22b940328278802704e40248029007218340028007132a04ec08f803f0e2609ac4f6834308b200dc5af80d500c6004a024c00511b6447c00288db0dde001c00288db023e00fc6fe4043800a265401480391b560354024804d008601ac52a8b3480d71bbc486404d8052162c306819d1b562edc004800513da279c3898c0f009a066c0c78189064e04346099167055d010e2c5860d033a36ac5db852b001204ec08f8713061a0654021808505a2190c0a48e5d19f6160a01cc0070052032468c81b30ad500a601482bb0071015635b873f020100a605f88e90072001c00289950d8621e4572813d00d60014039807f012a001c01c86ab01260dc44ca86c310f62ac43fb887915ca015401488c1027a23bc46f86c3110a1e14441883f10f22b944408a1910e221ec5588371009a10e471788e709b223ac271807906b6351406785db01161c4c5a3826b1ac901560b7813d0872158c32a9027198e026451f82971446176c1d181c307be015447384d90f4611cc24b81132295))) (q (ReplayFast.packedGroup 5 0x220c538883f001a239a00ac0bf000e04f40118014802f1bdc47d40158012001c460813d000a016c4ca800b8d8621ec5588a7111c6002c009c8e911460372001c7411efe07040014009801202fa006c4950019002646f80070012060400b80130029005e00380090302239a009c00700120604009400d809e10fa004c009001a237c4738015828e2e0a009c13d000a07bc471400d8096001c00481ef02790026003874100ea001c7bf8741038215ac001c1770e8204f414981f50e1e30340c6831b1e4e085c16380030059001e47a86ef23b2001c8d185fd0026468c00385fd003e27b40e1812100120034552816d039e461a006c9ed04ca059c0068712801317f400f89ed001203cc0b3812513d1004e09b8123004e3c94090400980120524006c1410041002609b81b8800f02fc00380c9001223d437786f1001a2372004c0132346001c06488f5000a1bec00a8911122a247448b8d6112321af4377887b110221e48058ab10fb628645358995118a2b0400486f10e3a01ec0d4881101b603843df40098d7a21ec5588e2f1102286456088710fb629c427086f100f6355406d80090602068498240158026468c2df8007019223d400286fb002a2654362887b110221e45558a7110e229ac4738019002e00c401b8969119e355401c871d05ae31e401f8407135a33147b2802504f62a1a01cc6c510f629c43ed8d55110a1e14440887109c21c6c74a803903920b640b88318807326b401c8d3b1bb210f201fc4a1081a397a01cc79f1eca05fc13d80f6806f001400388f52346004c00a899511ce032400c801700621b1443c8a6b007100c64ca86c510f229ac01b893c802f239c4b6897711aa250c362887914d6220450c80ed18f23db400b4019800a001c47a8013002a26544738d81006218c400c89688063005400388f5002635b40028d81132a239c4b689770c7a18fc00bc6c5110620fc43c8ae510f61f6c5388ab101da2c9477c8cdf2086104c00b4015800e03248d181392015004e8d18007019223d40028533002a004c02f81af132a163c2c886c516a2220443880310c4e1bbc0068907157a23da018c6030ba6174442091d5167d004e46f8af500260054025803111dd00e68d18007019223d435e86ef1556402c4ca80390d7a22044388d45110620fc01f871d1df20adc6b7403f8d7a22044388d4510f622143c28883107e1f6c0ba80a70e363d946ed40318d7a21ec4408883155629c4438883f11d2001c47a80310073138420382d68063051c38e8ef9056e013200cc6bd110620fc31c86370e2e00c42f7801880631c5c38c86bd110a1e14441883f10f62ac431c86370062) (q (ReplayFast.packedGroup 4 0x1c002883100a20694460813d0d8621ec53880ca80171adc00280470dfa1d0c09e86550a66069c0178a730055001e0068009001e001c0d288c1001604f2007c00911ce0694362887b1562003c53888c1027a00646aa8012801f0014460813d00a6338400b400d801200143448032801323d464d8009003a1bbc01291d68013326c00a800916a2003400286030dde003c0cc813711ba14b409f812702d1003e00788dc803b00341518c9b001a002400286030a5a007404183410316174c64986ef023e04ec0de401d801a001404d80090b1e00f4377801f027600746ca400d801a02d446e400d993600343778023004b001414681f52016003c0a081370042059c61e821705d602f2011c00d002a23a447188c1114a00ec115401f8276003a00acc9b23ae1bbc00a800f800a0a340078d8f0052048200ac005051a050409b89b90042059c0f180e903a9003e002828d0e26363c0d88125024e17244f38f1b1cd10036002828d0dde04ec08f81090376363a004d1a3000f272c002c0bf0012001c4608995000a1b0c43d8a71027a3444025400591ce001c3a0800d0012095413588c1132a00144718a830fb6068a006c007002a00340028009118204f406880c3092a0334007877c80331bcc4a0400d800a005447180070012265409e86c310f6) (ReplayFast.packedGroup 3 0x1c50006001c00080050012015c2b5400991ea001e3778003000a1d640034003800602fa003c1930c2a2abc0cc8b0480070014004813d0e86001c005883100ea000c044400b801204f415e8007001e001400487431f06041c09e800d02ae0234008829d003607b411080871516294c249860300161b0c02c887b10f22b9453880c7002e10f41908dbf25c2136401a400f800a0024003810714a608dc0078013022e0082009c0050012001c7c1874314a608dc08282c1058600ac15f829d00fa0c7404886ad21d6273460d8cad13b21cca007c00514a604647c140078012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3642,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,Z1269,Z2005,Z2783⟩,⟨⟨(R u70 Z661 70),Z3862,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1496,Z2313,Z2888⟩,⟨⟨(R Z895 u66 66),Z4083,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1636,Z2437,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z1074 6),Z4159,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,Z2642,Z3335⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3715,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1375,Z2051,Z2803⟩,⟨⟨(R u71 Z732 71),Z3883,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,Z2340,Z2910⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4100,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1693,Z2483,Z3243⟩,⟨(R u7 Z1116 7),Z1851,Z2685,Z3385⟩⟩,⟨⟨⟨Z454,Z3763,Z454,Z454⟩,(R Z1423 u91 91),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2832⟩,⟨⟨(R u1 Z804 1),(R (R Z4048 u27 27) u91 91),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1569,Z2367,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z988,Z4118,Z988,Z988⟩,Z1733,Z2560,Z3293⟩,⟨(R u71 Z1156 71),(R u6 Z1921 6),(R Z2723 u49 49),Z3501⟩⟩,⟨⟨⟨Z616,Z3810,Z616,Z616⟩,(R Z1476 u125 125),Z2260,Z2850⟩,⟨⟨Z860,(R (R Z4065 u27 27) u91 91),Z860,Z860⟩,Z1614,Z2390,(R Z3102 u122 122)⟩,⟨⟨Z1034,Z4143,Z1034,Z1034⟩,Z1773,(R Z2593 u122 122),Z3310⟩,⟨Z1198,(R u7 Z1965 7),Z2756,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3654,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1293 u25 25) u58 58),Z2022,Z2787⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,(R Z2323 u125 125),Z2895⟩,⟨⟨Z902,Z4087,Z902,Z902⟩,Z1640,(R (R Z2456 u44 44) u64 64),Z3204⟩,⟨⟨(R u70 Z1089 70),Z4163,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,Z2646,Z3351⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u12 Z1389 12),(R Z2061 u72 72),Z2807⟩,⟨⟨Z755,Z4035,Z755,Z755⟩,Z1529,Z2353,(R u121 Z2938 121)⟩,⟨⟨(R Z973 u52 52),Z4105,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1707,Z2487,Z3247⟩,⟨(R u7 Z1127 7),Z1883,Z2689,Z3434⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3778,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1428,Z2154,Z2836⟩,⟨⟨(R u65 Z828 65),Z4052,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1581 u91 91),Z2372,Z3083⟩,⟨⟨Z995,Z4122,Z995,Z995⟩,(R Z1743 u66 66),(R (R Z2566 u49 49) u58 58),Z3297⟩,⟨Z1172,(R u70 Z1935 70),Z2736,Z3515⟩⟩,⟨⟨⟨Z625,Z3825,Z625,Z625⟩,(R Z1480 u125 125),(R (R Z2271 u76 76) u107 107),Z2856⟩,⟨⟨Z872,(R (R Z4070 u27 27) u91 91),Z872,Z872⟩,Z1619,Z2410,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z1041,Z4147,Z1041,Z1041⟩,(R (R Z1794 u67 67) u107 107),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3314⟩,⟨Z1207,(R u7 Z1977 7),Z2760,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3670,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,Z1306,(R Z2033 u8 8),Z2792⟩,⟨⟨(R u70 Z677 70),Z3874,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,(R Z2328 u125 125),Z2900⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4091,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1673 65),Z2464,(R Z3208 u125 125)⟩,⟨⟨(R u70 Z1097 70),Z4167,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1841,Z2677,Z3372⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3743,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1393,(R u121 Z2098 121),Z2811⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4040,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1534,Z2358,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z978,Z4109,Z978,Z978⟩,Z1720,(R u121 Z2523 121),Z3257⟩,⟨(R u71 Z1142 71),Z1892,Z2693,Z3446⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z3784,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1456,(R Z2164 u122 122),Z2840⟩,⟨⟨(R u65 Z837 65),Z4057,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1585 u91 91),Z2378,Z3088⟩,⟨⟨Z1000,Z4135,Z1000,Z1000⟩,(R u43 Z1748 43),Z2573,Z3301⟩,⟨Z1181,(R u70 Z1944 70),(R Z2747 u125 125),Z3524⟩⟩,⟨⟨⟨Z633,Z3829,Z633,Z633⟩,Z1484,Z2276,Z2863⟩,⟨⟨Z878,(R (R Z4074 u27 27) u91 91),Z878,Z878⟩,Z1623,Z2418,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R Z1051 u69 69),Z4151,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,Z2625,Z3318⟩,⟨(R Z1214 u72 72),(R u71 Z1993 71),Z2770,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3708,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1318 u122 122),Z2043,Z2797⟩,⟨⟨(R u71 Z720 71),Z3878,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1518,Z2332,Z2906⟩,⟨⟨Z937,Z4096,Z937,Z937⟩,(R u65 Z1682 65),Z2470,(R u61 Z3226 61)⟩,⟨(R u70 Z1103 70),Z1847,Z2681,Z3378⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3759,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1414,Z2117,Z2815⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4044,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,(R (R Z1560 u15 15) u27 27),Z2362,(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z982,Z4114,Z982,Z982⟩,Z1725,(R u121 Z2531 121),(R Z3261 u125 125)⟩,⟨(R u71 Z1150 71),Z1905,Z2697,Z3495⟩⟩,⟨⟨⟨Z607,Z3791,Z607,Z607⟩,Z1465,(R Z2168 u122 122),Z2845⟩,⟨⟨Z849,Z4061,Z849,Z849⟩,(R Z1609 u64 64),(R u43 Z2383 43),Z3098⟩,⟨⟨Z1004,Z4139,Z1004,Z1004⟩,(R u43 Z1757 43),(R Z2588 u122 122),Z3305⟩,⟨Z1191,(R u70 Z1950 70),(R Z2752 u125 125),Z3563⟩⟩,⟨⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,Z2306,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z886,Z4078,Z886,Z886⟩,Z1628,(R Z2430 u107 107),(R u61 Z3129 61)⟩,⟨⟨(R Z1056 u69 69),Z4155,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2630,Z3327⟩,⟨(R u121 Z1252 121),(R u71 Z2000 71),Z2778,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1286,Z2011,Z2784⟩,⟨⟨(R u70 Z664 70),Z3863,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1505,Z2315,Z2889⟩,⟨⟨(R Z896 u66 66),Z4084,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1637,Z2439,Z3198⟩,⟨⟨(R u6 Z1076 6),Z4160,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1830,Z2643,Z3337⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3716,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,Z1386,Z2054,Z2804⟩,⟨⟨(R Z735 u75 75),Z4032,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1525,Z2341,Z2911⟩,⟨⟨Z951,Z4101,Z951,Z951⟩,Z1698,Z2484,Z3244⟩,⟨(R u7 Z1118 7),Z1852,Z2686,Z3386⟩⟩,⟨⟨⟨Z457,Z3764,Z457,Z457⟩,(R (R Z1424 u76 76) u91 91),(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1570,Z2368,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z990,Z4119,Z990,Z990⟩,Z1736,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3294⟩,⟨Z1158,(R u6 Z1923 6),Z2729,Z3505⟩⟩,⟨⟨⟨Z618,Z3816,Z618,Z618⟩,(R Z1477 u125 125),Z2261,Z2853⟩,⟨⟨Z863,(R (R Z4066 u27 27) u91 91),Z863,Z863⟩,Z1616,(R u43 Z2393 43),(R Z3104 u122 122)⟩,⟨⟨Z1035,Z4144,Z1035,Z1035⟩,Z1775,Z2594,Z3311⟩,⟨Z1200,(R u7 Z1967 7),Z2757,Z3570⟩⟩⟩,⟨⟨⟨⟨Z141,Z3656,Z141,Z141⟩,(R Z1295 u58 58),Z2023,Z2788⟩,⟨⟨(R u70 Z673 70),Z3867,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,(R Z2325 u125 125),Z2896⟩,⟨⟨Z905,Z4088,Z905,Z905⟩,(R u1 Z1644 1),(R (R Z2458 u44 44) u64 64),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z1091 70),Z4164,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1838,Z2674,Z3352⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3722,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1390,(R Z2062 u72 72),Z2808⟩,⟨⟨(R u12 Z758 12),Z4036,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1530,Z2354,(R u121 Z2942 121)⟩,⟨⟨(R Z975 u52 52),Z4106,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1710,(R u121 Z2516 121),Z3254⟩,⟨(R u7 Z1129 7),Z1886,Z2690,Z3437⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3780,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u61 Z1444 61),Z2156,Z2837⟩,⟨⟨(R u65 Z830 65),Z4054,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1582 u91 91),Z2374,Z3085⟩,⟨⟨Z997,Z4132,Z997,Z997⟩,(R Z1744 u66 66),(R (R Z2567 u52 52) u58 58),Z3298⟩,⟨Z1174,(R u70 Z1938 70),Z2738,Z3517⟩⟩,⟨⟨⟨(R Z627 u69 69),Z3826,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,(R (R Z2272 u76 76) u107 107),Z2857⟩,⟨⟨Z873,(R (R Z4071 u27 27) u91 91),Z873,Z873⟩,Z1620,Z2411,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z1043,Z4148,Z1043,Z1043⟩,(R (R Z1796 u67 67) u107 107),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3315⟩,⟨(R Z1210 u72 72),(R u7 Z1978 7),Z2764,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3689,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,Z1307,(R Z2034 u8 8),Z2793⟩,⟨⟨(R u70 Z679 70),Z3875,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,Z2329,Z2902⟩,⟨⟨Z925,Z4093,Z925,Z925⟩,(R u65 Z1675 65),Z2466,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z1099 70),Z1842,Z2678,Z3373⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3749,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u12 Z1394 12),(R u121 Z2100 121),Z2812⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4041,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1536,Z2359,(R u121 Z3026 121)⟩,⟨⟨Z979,Z4110,Z979,Z979⟩,Z1721,(R u121 Z2525 121),(R Z3258 u125 125)⟩,⟨(R u71 Z1144 71),Z1895,Z2694,Z3488⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z3786,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,Z1457,Z2165,Z2841⟩,⟨⟨Z840,Z4058,Z840,Z840⟩,(R Z1586 u91 91),Z2379,Z3095⟩,⟨⟨Z1001,Z4136,Z1001,Z1001⟩,(R u43 Z1751 43),Z2579,Z3302⟩,⟨(R Z1184 u8 8),(R u70 Z1946 70),(R Z2748 u125 125),Z3545⟩⟩,⟨⟨⟨(R u6 Z635 6),Z3830,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1485,(R Z2298 u41 41),Z2869⟩,⟨⟨Z880,(R (R Z4075 u27 27) u91 91),Z880,Z880⟩,Z1624,Z2422,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R Z1053 u69 69),Z4152,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1800,Z2626,Z3319⟩,⟨(R Z1215 u72 72),(R u71 Z1994 71),Z2771,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3710,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1319 u122 122),Z2045,Z2800⟩,⟨⟨(R u71 Z721 71),Z3879,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1519,Z2333,Z2907⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4097,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u65 Z1684 65),Z2472,(R u61 Z3227 61)⟩,⟨Z1105,Z1848,Z2682,Z3380⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3760,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1416,Z2135,Z2817⟩,⟨⟨Z792,Z4045,Z792,Z792⟩,Z1562,Z2363,Z3052⟩,⟨⟨Z984,Z4115,Z984,Z984⟩,Z1727,(R u121 Z2532 121),(R Z3263 u125 125)⟩,⟨(R u71 Z1152 71),(R u6 Z1912 6),Z2698,Z3496⟩⟩,⟨⟨⟨Z609,Z3792,Z609,Z609⟩,Z1466,(R Z2169 u122 122),Z2846⟩,⟨⟨Z854,Z4062,Z854,Z854⟩,(R Z1610 u64 64),Z2385,(R Z3099 u122 122)⟩,⟨⟨(R Z1025 u5 5),Z4140,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u43 Z1760 43),(R Z2589 u122 122),Z3306⟩,⟨Z1193,(R u70 Z1951 70),Z2753,Z3564⟩⟩,⟨⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1492,Z2307,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z889,Z4079,Z889,Z889⟩,Z1629,(R Z2431 u107 107),Z3158⟩,⟨⟨Z1057,Z4156,Z1057,Z1057⟩,(R (R Z1824 u44 44) u52 52),Z2632,Z3328⟩,⟨(R u121 Z1260 121),(R u71 Z2002 71),Z2780,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1291 u25 25) u58 58),Z2016,Z2785⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1506,Z2317,Z2890⟩,⟨⟨(R Z897 u66 66),Z4085,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1638,Z2444,Z3199⟩,⟨⟨(R u6 Z1077 6),Z4161,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1833,Z2644,Z3339⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3718,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u12 Z1387 12),(R Z2059 u72 72),Z2805⟩,⟨⟨Z739,(R (R Z4033 u27 27) u91 91),Z739,Z739⟩,Z1526,Z2342,(R u121 Z2936 121)⟩,⟨⟨Z952,Z4102,Z952,Z952⟩,Z1701,Z2485,Z3245⟩,⟨(R u7 Z1120 7),(R Z1874 u5 5),Z2687,Z3388⟩⟩,⟨⟨⟨Z466,Z3775,Z466,Z466⟩,(R (R Z1425 u76 76) u91 91),Z2147,Z2834⟩,⟨⟨(R u65 Z824 65),Z4050,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2369,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z991,Z4120,Z991,Z991⟩,(R Z1741 u66 66),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3295⟩,⟨Z1163,(R u6 Z1924 6),Z2730,Z3510⟩⟩,⟨⟨⟨Z619,Z3817,Z619,Z619⟩,(R Z1478 u125 125),Z2263,Z2854⟩,⟨⟨(R Z866 u2 2),(R (R Z4068 u27 27) u91 91),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1617,(R u43 Z2394 43),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z1037,Z4145,Z1037,Z1037⟩,Z1778,Z2613,Z3312⟩,⟨Z1202,(R u7 Z1973 7),Z2758,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3658,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1297,Z2025,Z2790⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1511,(R Z2326 u125 125),Z2897⟩,⟨⟨Z911,Z4089,Z911,Z911⟩,(R u1 Z1647 1),(R (R Z2460 u44 44) u64 64),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z1093 70),Z4165,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1839,Z2675,Z3357⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3724,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u12 Z1391 12),(R Z2063 u72 72),Z2809⟩,⟨⟨Z775,Z4037,Z775,Z775⟩,Z1532,Z2356,(R u121 Z2943 121)⟩,⟨⟨(R Z976 u52 52),Z4107,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1715 u2 2),(R u121 Z2519 121),Z3255⟩,⟨(R u7 Z1130 7),Z1889,Z2691,Z3439⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3782,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R Z1449 u25 25),Z2158,Z2838⟩,⟨⟨(R u65 Z832 65),Z4055,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1583 u91 91),Z2376,Z3086⟩,⟨⟨Z998,Z4133,Z998,Z998⟩,(R Z1745 u66 66),Z2568,Z3299⟩,⟨Z1176,(R u70 Z1940 70),Z2742,Z3519⟩⟩,⟨⟨⟨(R Z628 u69 69),Z3827,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1482,(R (R Z2273 u76 76) u107 107),Z2859⟩,⟨⟨Z875,(R (R Z4072 u27 27) u91 91),Z875,Z875⟩,Z1621,Z2412,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z1045,Z4149,Z1045,Z1045⟩,(R (R Z1797 u67 67) u107 107),(R (R Z2619 u52 52) u59 59),Z3316⟩,⟨(R Z1212 u72 72),(R u71 Z1988 71),Z2765,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3696,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1312,Z2038,Z2794⟩,⟨⟨Z682,Z3876,Z682,Z682⟩,Z1516,Z2330,Z2903⟩,⟨⟨Z928,Z4094,Z928,Z928⟩,(R u65 Z1676 65),Z2467,Z3211⟩,⟨(R u70 Z1100 70),Z1843,Z2679,Z3375⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3756,(R Z417 u75 75),(R Z417 u75 75)⟩,(R u12 Z1395 12),(R u121 Z2107 121),Z2813⟩,⟨⟨(R Z789 u72 72),Z4042,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1538,Z2360,(R u121 Z3027 121)⟩,⟨⟨Z980,Z4111,Z980,Z980⟩,Z1722,(R u121 Z2528 121),(R Z3259 u125 125)⟩,⟨(R u71 Z1146 71),(R Z1900 u69 69),Z2695,Z3489⟩⟩,⟨⟨⟨Z580,Z3787,Z580,Z580⟩,Z1460,(R Z2166 u122 122),Z2843⟩,⟨⟨Z845,Z4059,Z845,Z845⟩,Z1587,Z2381,Z3096⟩,⟨⟨Z1002,Z4137,Z1002,Z1002⟩,Z1752,Z2583,Z3303⟩,⟨(R Z1186 u8 8),(R u70 Z1947 70),(R Z2750 u125 125),Z3546⟩⟩,⟨⟨⟨(R u6 Z644 6),Z3831,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,Z2303,Z2875⟩,⟨⟨Z882,(R (R Z4076 u27 27) u91 91),Z882,Z882⟩,Z1625,Z2424,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R Z1054 u69 69),Z4153,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1812,Z2627,Z3320⟩,⟨(R u121 Z1249 121),(R u71 Z1997 71),Z2776,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3712,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1320 u122 122),Z2048,Z2801⟩,⟨⟨(R u71 Z726 71),Z3880,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,Z2335,Z2908⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4098,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u65 Z1685 65),Z2478,(R (R Z3236 u59 59) u64 64)⟩,⟨Z1110,Z1849,Z2683,Z3382⟩⟩,⟨⟨⟨Z440,Z3761,Z440,Z440⟩,Z1419,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2823⟩,⟨⟨(R u1 Z795 1),Z4046,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,Z2365,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z985,Z4116,Z985,Z985⟩,Z1730,Z2537,Z3291⟩,⟨(R u71 Z1153 71),(R u6 Z1918 6),Z2699,Z3498⟩⟩,⟨⟨⟨Z610,Z3803,Z610,Z610⟩,Z1468,(R u43 (R u11 Z2188 11) 43),Z2847⟩,⟨⟨Z856,(R (R Z4063 u27 27) u91 91),Z856,Z856⟩,(R Z1612 u64 64),(R u43 Z2387 43),(R Z3100 u122 122)⟩,⟨⟨(R Z1027 u5 5),Z4141,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u43 Z1763 43),(R Z2591 u122 122),Z3308⟩,⟨Z1194,Z1952,Z2754,Z3566⟩⟩,⟨⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1493,Z2309,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z892 u66 66),Z4081,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1634,(R Z2433 u107 107),(R u61 Z3166 61)⟩,⟨⟨(R u6 Z1069 6),Z4157,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1825 u44 44) u52 52),Z2637,Z3331⟩,⟨(R u121 Z1261 121),(R u71 Z2003 71),Z2781,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3653,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1292 u25 25) u58 58),Z2019,Z2786⟩,⟨⟨(R u70 Z668 70),Z3865,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1508,Z2320,Z2892⟩,⟨⟨Z898,Z4086,Z898,Z898⟩,Z1639,Z2450,Z3200⟩,⟨⟨(R u70 Z1086 70),Z4162,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1836,Z2645,Z3341⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1388,(R Z2060 u72 72),Z2806⟩,⟨⟨(R u12 Z752 12),Z4034,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1528,Z2348,(R u121 Z2937 121)⟩,⟨⟨Z954,Z4104,Z954,Z954⟩,Z1704,Z2486,Z3246⟩,⟨(R u7 Z1122 7),Z1880,Z2688,Z3390⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3776,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R (R Z1426 u76 76) u91 91),Z2150,Z2835⟩,⟨⟨(R u65 Z826 65),Z4051,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,Z2371,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z992,Z4121,Z992,Z992⟩,(R Z1742 u66 66),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3296⟩,⟨Z1170,(R u6 Z1925 6),Z2732,Z3512⟩⟩,⟨⟨⟨Z622,Z3823,Z622,Z622⟩,(R Z1479 u125 125),Z2266,Z2855⟩,⟨⟨(R Z868 u2 2),(R (R Z4069 u27 27) u91 91),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1618,(R u43 Z2399 43),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z1039,Z4146,Z1039,Z1039⟩,Z1784,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3313⟩,⟨Z1204,(R u7 Z1976 7),Z2759,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3663,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1298,Z2028,Z2791⟩,⟨⟨(R u70 Z676 70),Z3870,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,(R Z2327 u125 125),Z2898⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4090,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u65 Z1670 65),(R (R Z2461 u44 44) u64 64),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z1095 70),Z4166,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1840,Z2676,Z3359⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3735,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u12 Z1392 12),(R u121 Z2096 121),Z2810⟩,⟨⟨Z781,Z4039,Z781,Z781⟩,Z1533,Z2357,(R u121 Z2944 121)⟩,⟨⟨(R Z977 u52 52),Z4108,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1716 u2 2),(R u121 Z2522 121),Z3256⟩,⟨(R u71 Z1139 71),Z1890,Z2692,Z3445⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3783,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1455,Z2161,Z2839⟩,⟨⟨(R u65 Z834 65),Z4056,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1584,Z2377,Z3087⟩,⟨⟨Z999,Z4134,Z999,Z999⟩,Z1746,Z2570,Z3300⟩,⟨Z1178,(R u70 Z1941 70),Z2745,Z3521⟩⟩,⟨⟨⟨(R Z631 u69 69),Z3828,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1483,(R (R Z2274 u76 76) u107 107),Z2862⟩,⟨⟨Z876,(R (R Z4073 u27 27) u91 91),Z876,Z876⟩,Z1622,Z2416,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z1048,Z4150,Z1048,Z1048⟩,(R (R Z1798 u67 67) u107 107),Z2624,Z3317⟩,⟨(R Z1213 u72 72),(R u71 Z1991 71),Z2766,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3707,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1317 u122 122),Z2042,Z2796⟩,⟨⟨(R u71 Z714 71),Z3877,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2331,Z2904⟩,⟨⟨Z931,Z4095,Z931,Z931⟩,(R u65 Z1679 65),Z2468,(R u61 Z3225 61)⟩,⟨(R u70 Z1102 70),Z1846,Z2680,Z3376⟩⟩,⟨⟨⟨Z421,Z3758,Z421,Z421⟩,Z1412,(R u121 Z2109 121),Z2814⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z4043,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1543,Z2361,(R u121 Z3036 121)⟩,⟨⟨Z981,Z4112,Z981,Z981⟩,Z1724,(R u121 Z2529 121),(R Z3260 u125 125)⟩,⟨(R u71 Z1148 71),(R Z1901 u69 69),Z2696,Z3491⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3789,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1462,(R Z2167 u122 122),Z2844⟩,⟨⟨Z847,Z4060,Z847,Z847⟩,Z1595,Z2382,Z3097⟩,⟨⟨Z1003,Z4138,Z1003,Z1003⟩,(R u43 Z1754 43),Z2586,Z3304⟩,⟨Z1190,(R u70 Z1949 70),(R Z2751 u125 125),Z3550⟩⟩,⟨⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2304,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z884,Z4077,Z884,Z884⟩,Z1626,(R Z2429 u107 107),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z1055 u69 69),Z4154,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2629,Z3321⟩,⟨(R u121 Z1251 121),(R u71 Z1999 71),Z2777,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3713,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1321 u122 122),Z2049,Z2802⟩,⟨⟨(R u71 Z727 71),Z3881,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,Z2336,Z2909⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4099,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1687,Z2482,Z3242⟩,⟨(R u7 Z1113 7),Z1850,Z2684,Z3384⟩⟩,⟨⟨⟨Z453,Z3762,Z453,Z453⟩,(R (R Z1422 u76 76) u91 91),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2824⟩,⟨⟨(R u1 Z798 1),Z4047,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,Z2366,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z986,Z4117,Z986,Z986⟩,Z1731,Z2541,Z3292⟩,⟨(R u71 Z1155 71),(R u6 Z1920 6),Z2700,Z3500⟩⟩,⟨⟨⟨Z613,Z3805,Z613,Z613⟩,Z1471,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z2849⟩,⟨⟨Z858,(R (R Z4064 u27 27) u91 91),Z858,Z858⟩,(R Z1613 u64 64),(R u43 Z2388 43),(R Z3101 u122 122)⟩,⟨⟨Z1032,Z4142,Z1032,Z1032⟩,(R Z1769 u3 3),(R Z2592 u122 122),Z3309⟩,⟨Z1196,Z1958,Z2755,Z3568⟩⟩,⟨⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1494,Z2311,Z2887⟩,⟨⟨(R Z894 u66 66),Z4082,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1635,Z2435,(R u61 Z3167 61)⟩,⟨⟨(R u6 Z1073 6),Z4158,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1827,Z2641,Z3333⟩,⟨(R Z1263 u91 91),(R u71 Z2004 71),Z2782,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
