import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (lf 155653) (lf 3288719403) (lf 14027448521) (lf 3211543)) (node (lf 1712273) (lf 35737953443865) (lf 121510733455565) (lf 15436128358)) (node (lf 981871590655615122) (lf 106115691405487) (lf 56631493189671) (lf 117657945423896)) (node (lf 56628003282983) (lf 127007486189767) (lf 15906709713) (lf 14363033686))) (node (node (lf 73733) (lf 106114751783081) (lf 51682885648454) (lf 3244331)) (node (lf 7822230220957683957892) (lf 136902151184565) (lf 123710025195735) (lf 12885426183)) (node (lf 6375596059) (lf 9371810785588483047582) (lf 57731273269289) (lf 136350717116456)) (node (lf 6715398561535624495238) (lf 128106595131529) (lf 1876149) (lf 128657491050586))) (node (node (lf 40134926082057) (lf 252230719546621972) (lf 136903762043033) (lf 3187075)) (node (lf 118209782210711) (lf 104466222637210) (lf 9371954918370892693662) (lf 16643981319)) (node (lf 123705863954585) (lf 869298094524989600) (lf 15638012073) (lf 123157516910646)) (node (lf 8560118009301034107016) (lf 129206509461699) (lf 17114579134) (lf 139653681234026))) (node (node (lf 1302673) (lf 35737953558581) (lf 122610379350219) (lf 12482723845)) (node (lf 1269787) (lf 106115557138589) (lf 6778806307) (lf 14630920282)) (node (lf 29139809902627) (lf 125908377247941) (lf 59930565189677) (lf 14228652096)) (node (lf 837765199746654370) (lf 14832738501) (lf 3285391) (lf 837765199746654370)))) (node (node (node (lf 9518817198302440767492) (lf 7449468967) (lf 15101206729) (lf 3195163)) (node (lf 5570256915) (lf 94300641436780481776779288) (lf 8265136760400524181660) (lf 16644087928)) (node (lf 10537361557) (lf 106115691372703) (lf 15571148998) (lf 139648178307096)) (node (lf 88858040197222780681601030) (lf 127008023044291) (lf 129757943038128) (lf 15436775526))) (node (node (lf 1122437) (lf 12953460909) (lf 122609976533143) (lf 3244337)) (node (lf 47830836387863) (lf 136902151184537) (lf 123710025162959) (lf 14362001415)) (node (lf 12819112095) (lf 35738356162593) (lf 66527500509225) (lf 105565196386356)) (node (lf 1384489) (lf 8560262142083443753096) (lf 136904768684216) (lf 126458870415456))) (node (node (lf 7379454313395251101828) (lf 34638307680279) (lf 136904298930377) (lf 1089543)) (node (lf 1253401) (lf 35738222026805) (lf 123710025113761) (lf 10201735192)) (node (lf 123708011454617) (lf 6644342851) (lf 59930564976683) (lf 136351656640566)) (node (lf 58827831861283) (lf 1053955576194228418) (lf 8523817057) (lf 58827831861283))) (node (node (lf 1433735) (lf 35737953558569) (lf 999920078253801626) (lf 13422362629)) (node (lf 50031738707987) (lf 35738356244535) (lf 7181459523) (lf 15302008932)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 7315693613) (lf 125357211287616)) (node (lf 7315234853) (lf 1695823) (lf 3195149) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 11745452199) (lf 6107586627) (lf 3178789)) (node (lf 84672462880915) (lf 106115288719529) (lf 1826911) (lf 11274616839)) (node (lf 12684894365) (lf 105015911309487) (lf 127558852591782) (lf 105564391079976)) (node (lf 127004935774371) (lf 8486466157489704943750) (lf 811091) (lf 123159664394326))) (node (node (lf 73735) (lf 3959857203) (lf 122060220711062) (lf 3342667)) (node (lf 47832447049751) (lf 32439015923739) (lf 140202833862815) (lf 15033171975)) (node (lf 14966579355) (lf 106115691389105) (lf 15638257833) (lf 128654940913716)) (node (lf 3837174995301750325256) (lf 58829979607107) (lf 7248511036) (lf 126459138850916))) (node (node (lf 1286289) (lf 252231819058266134) (lf 8265118743802991411352) (lf 1089553)) (node (lf 101715094446217) (lf 4094124061) (lf 8302034753247350751392) (lf 12080783412)) (node (lf 2885984291) (lf 13624729795) (lf 130307900137643) (lf 14228602938)) (node (lf 129204361732267) (lf 7315497029) (lf 991297) (lf 129204361732267))) (node (node (lf 1695919) (lf 66524279136297) (lf 1810525) (lf 14362386518)) (node (lf 120407194837147) (lf 34638576148527) (lf 486445941139456036) (lf 16644186232)) (node (lf 99517413531813) (lf 56629748359235) (lf 15906726061) (lf 139650862661696)) (node (lf 12684992683) (lf 14027448523) (lf 3326221) (lf 12684992683)))) (node (node (node (lf 1597587) (lf 1450033) (lf 14832804037) (lf 3227943)) (node (lf 10182728842672787832836) (lf 136901614297257) (lf 69825364451415) (lf 12214255623)) (node (lf 14832607389) (lf 140200551866527) (lf 57731273498697) (lf 123156577386536)) (node (lf 100617059360931) (lf 468418346611146760) (lf 2040037) (lf 136353804124246))) (node (node (lf 1122439) (lf 1482805) (lf 123709622509769) (lf 3342687)) (node (lf 100615985504407) (lf 279255615845777434) (lf 140202699612319) (lf 15435874311)) (node (lf 8191210140627843104918) (lf 869299194305118384) (lf 15638241481) (lf 105565330604086)) (node (lf 6789194545579406164104) (lf 120410282221763) (lf 2089150) (lf 128658296356966))) (node (node (lf 1679533) (lf 101167352037526) (lf 423388948615282762) (lf 12080021509)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 1013430876934635680) (lf 12886089792)) (node (lf 11476967587) (lf 55530505183301) (lf 129758144315562) (lf 126456320278586)) (node (lf 102816082649251) (lf 15906480331) (lf 3195139) (lf 102816082649251))) (node (node (lf 663569) (lf 66524816023605) (lf 12839366271999406604316) (lf 15033475168)) (node (lf 120407194820755) (lf 69823216705567) (lf 128108474179749) (lf 98966247473176)) (node (lf 1368103) (lf 56630687948871) (lf 69826438324327) (lf 126457259802696)) (node (lf 12684992677) (lf 14966972619) (lf 3326223) (lf 12684992677))))) (node (node (node (node (lf 286725) (lf 3288719399) (lf 15101206735) (lf 3227927)) (node (lf 1543675923) (lf 66524816023593) (lf 121510733455517) (lf 15704342533)) (node (lf 1286173) (lf 106115691405471) (lf 495453140528414790) (lf 125354526933016)) (node (lf 56628540153895) (lf 127008023060679) (lf 15638077617) (lf 14631469146))) (node (node (lf 172037) (lf 11879702697) (lf 51682885648406) (lf 3260715)) (node (lf 1237015) (lf 136901614280857) (lf 123710025195727) (lf 13422362631)) (node (lf 6375596055) (lf 9371806279240076607646) (lf 66527500738633) (lf 139649252048936)) (node (lf 8486285992611741450374) (lf 8560262142083443769540) (lf 1745077) (lf 136354072559706))) (node (node (lf 110512261243017) (lf 270245118056103956) (lf 123709622493385) (lf 3219847)) (node (lf 6715326495144419672198) (lf 103366643761306) (lf 9371950412022486253726) (lf 16644104312)) (node (lf 123708011454623) (lf 1597507) (lf 136904835670185) (lf 125356540198966)) (node (lf 1400875) (lf 129207314800843) (lf 1040505) (lf 139654620758136))) (node (node (lf 1433745) (lf 31339772813353) (lf 122610379350171) (lf 12483338298)) (node (lf 32437539397651) (lf 851282596235411612) (lf 7181492323) (lf 15033171985)) (node (lf 55528894275619) (lf 7822338331541218279556) (lf 7315742797) (lf 117660629778496)) (node (lf 1053937981860438178) (lf 15906480325) (lf 3326211) (lf 1053937981860438178)))) (node (node (node (lf 1204357) (lf 11879702699) (lf 8265082710607389065360) (lf 3244315)) (node (lf 10134659219) (lf 106115288719541) (lf 1008927827197264028) (lf 17046683653)) (node (lf 12684861595) (lf 140200686117047) (lf 15571148966) (lf 98967321215016)) (node (lf 88859811120685952352403462) (lf 127008023109831) (lf 15839396016) (lf 15705210986))) (node (node (lf 1220741) (lf 12953460905) (lf 122060287959238) (lf 3211577)) (node (lf 47832447000599) (lf 136901614182553) (lf 140202833862871) (lf 14362402902)) (node (lf 14966595743) (lf 35738221944865) (lf 15638257893) (lf 14228553780)) (node (lf 57727649128487) (lf 1663051) (lf 893021) (lf 128657893703776))) (node (node (lf 237573) (lf 30239992635415) (lf 123709622395033) (lf 1106053)) (node (lf 31338296188951) (lf 4362575931) (lf 123709890896033) (lf 11274616849)) (node (lf 7084274890716363292816) (lf 5570650179) (lf 495455339820105802) (lf 139650191573046)) (node (lf 10994520702001000833058) (lf 7315497035) (lf 8523817025) (lf 10994520702001000833058))) (node (node (lf 1695879) (lf 35737953558553) (lf 122060556427418) (lf 1736709)) (node (lf 10404224882845128286226) (lf 69823350956091) (lf 1876069) (lf 15436226662)) (node (lf 55528894341157) (lf 8412670172896167501956) (lf 13429720636300764741676) (lf 126456722931776)) (node (lf 7315365933) (lf 5436465223) (lf 3244301) (lf 7315365933)))) (node (node (node (lf 1335431) (lf 12819226795) (lf 6107586579) (lf 3227941)) (node (lf 1220629) (lf 106115288719513) (lf 53332690034775) (lf 11275395112)) (node (lf 14832378013) (lf 105015911309471) (lf 15503769766) (lf 109962437656616)) (node (lf 100617059377319) (lf 1646665) (lf 811059) (lf 125358687682646))) (node (node (lf 188423) (lf 3557187619) (lf 123709622509781) (lf 3342673)) (node (lf 84023517546408279781031942) (lf 279256166205636650) (lf 140202699612375) (lf 15033491552)) (node (lf 12819095703) (lf 106115691323553) (lf 136904835915977) (lf 136351522422836)) (node (lf 3837174995301750308872) (lf 12175328513094859710530) (lf 2089087) (lf 128658162139236))) (node (node (lf 1679505) (lf 105015642742935) (lf 1794139) (lf 1187973)) (node (lf 119307280490633) (lf 4362575925) (lf 1013431976714764448) (lf 12215001142)) (node (lf 6644080675) (lf 111063963566275) (lf 15839617226) (lf 117660227125306)) (node (lf 102815948431523) (lf 14027432139) (lf 794689) (lf 102815948431523))) (node (node (lf 927837191354318982) (lf 66524279136281) (lf 6510321755) (lf 14630469637)) (node (lf 102814874558611) (lf 34638576148511) (lf 468429893160960036) (lf 17046683665)) (node (lf 125906229469349) (lf 47834058006599) (lf 15906676941) (lf 14228717640)) (node (lf 15906218155) (lf 14027448519) (lf 3162383) (lf 15906218155)))) (node (node (node (lf 1597603) (lf 11215908654132681342992) (lf 14295802005) (lf 3260711)) (node (lf 86321931657363) (lf 136901614297241) (lf 52232909938719) (lf 12214919222)) (node (lf 8117414157133615939732) (lf 140200551833775) (lf 57731273498665) (lf 125355600674856)) (node (lf 127005338427555) (lf 128106595147973) (lf 2040021) (lf 139652339056726))) (node (node (lf 1237127) (lf 33538661834789) (lf 136904298930391) (lf 3342701)) (node (lf 118208171548823) (lf 103916399583387) (lf 140202699579599) (lf 15436144742)) (node (lf 1318945) (lf 869299194305118368) (lf 15638241449) (lf 109963377180726)) (node (lf 8560118009301034123428) (lf 129206375243971) (lf 17114579134) (lf 136354877866086))) (node (node (lf 918828892453732484) (lf 855785096552431766) (lf 423388948615282714) (lf 12080685108)) (node (lf 7969822190145161576596) (lf 106115557187757) (lf 6913040483) (lf 1736721)) (node (lf 11476983971) (lf 117111478853827) (lf 15772237994) (lf 128655343566906)) (node (lf 129204361715875) (lf 14027432133) (lf 3219847) (lf 129204361715875))) (node (node (lf 1187977) (lf 31339638497305) (lf 123709890978005) (lf 15301640197)) (node (lf 120409073901723) (lf 69823216672815) (lf 15906676901) (lf 100065759117336)) (node (lf 30239321546787) (lf 98531217821735768159698950) (lf 61030076833871) (lf 128656283091016)) (node (lf 15906218149) (lf 14966972615) (lf 3195157) (lf 15906218149))))) (node (node (node (node (lf 548869) (lf 3154468903) (lf 123709085556937) (lf 3277079)) (node (lf 1812111379) (lf 66524816023577) (lf 123709890928845) (lf 15704563818)) (node (lf 1946378261) (lf 140200686117051) (lf 495453140528414758) (lf 128653061865496)) (node (lf 56628540137507) (lf 118211393151171) (lf 15839592656) (lf 15034122336))) (node (node (lf 303109) (lf 12953460911) (lf 51682885550102) (lf 3309867)) (node (lf 47830433718291) (lf 106115288604825) (lf 140202833862875) (lf 1736711)) (node (lf 6375858207) (lf 1581121) (lf 66527500738601) (lf 100067638165556)) (node (lf 8486322024707362447494) (lf 7969930299079227113608) (lf 136354744402100) (lf 139652607492186))) (node (node (lf 6198790635083801870468) (lf 270246767524872212) (lf 136904298930389) (lf 57349)) (node (lf 7895918115861830975622) (lf 104466155389082) (lf 1843297) (lf 17046683655)) (node (lf 123705863938201) (lf 5033730115) (lf 9150634525732254580904) (lf 126456051843126)) (node (lf 58827831877675) (lf 129207314768067) (lf 1040481) (lf 58827831877675))) (node (node (lf 1695889) (lf 31339772813337) (lf 122610245001371) (lf 12885426181)) (node (lf 50031738724379) (lf 864795044384964764) (lf 6913024067) (lf 15033573472)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 7315742765) (lf 119859653066816)) (node (lf 1417261) (lf 15906611405) (lf 3350935) (lf 1417261)))) (node (node (node (lf 1335429) (lf 11879702695) (lf 6107619411) (lf 3277083)) (node (lf 10403094675) (lf 101717107974313) (lf 995415378645057692) (lf 17046741118)) (node (lf 14832345243) (lf 140200686117039) (lf 127558852591782) (lf 100066832859176)) (node (lf 96218610196643) (lf 7896134315035445444742) (lf 15570960560) (lf 16644735096))) (node (node (lf 1351813) (lf 7084346957107568115856) (lf 122060287959190) (lf 3350935)) (node (lf 30238650327059) (lf 1531963) (lf 123710025162911) (lf 14630469639)) (node (lf 10671579287) (lf 4362477601) (lf 16712016103) (lf 123157382692916)) (node (lf 2066251531580122365960) (lf 58829979623499) (lf 892989) (lf 136354475212896))) (node (node (lf 368645) (lf 279253966913945638) (lf 136904298930329) (lf 139269)) (node (lf 252219172996677640) (lf 33539064504349) (lf 123709622460577) (lf 11275477032)) (node (lf 8264866511433774596240) (lf 13356277955) (lf 495455339820105770) (lf 105565599039546)) (node (lf 10994736874783114616866) (lf 7315529805) (lf 8523620417) (lf 10994736874783114616866))) (node (node (lf 1433759) (lf 66524816023607) (lf 120960977551514) (lf 1736837)) (node (lf 10404368998033204142098) (lf 35738356211759) (lf 59930162520101) (lf 15704342545)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 15906726117) (lf 128655746220096)) (node (lf 11879686315) (lf 7449862223) (lf 3260685) (lf 11879686315)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 14832836821) (lf 3162407)) (node (lf 29138736029715) (lf 136902151184567) (lf 69825498701911) (lf 12080021511)) (node (lf 12684861589) (lf 140200551866551) (lf 1908841) (lf 14228455464)) (node (lf 127005338443943) (lf 468418346611163204) (lf 679987) (lf 126458199326806))) (node (node (lf 319495) (lf 3557187603) (lf 119311441764553) (lf 3277149)) (node (lf 100615582834835) (lf 279256166205636634) (lf 122610245099679) (lf 15301640199)) (node (lf 14966579351) (lf 106115557171361) (lf 128108608430249) (lf 139650057355316)) (node (lf 128105521160359) (lf 120410416455883) (lf 8523604031) (lf 136354743648356))) (node (node (lf 1417373) (lf 104465954168998) (lf 51133398278219) (lf 11274616837)) (node (lf 101715631349897) (lf 4094074925) (lf 1013431976714698912) (lf 12483436602)) (node (lf 2886000675) (lf 1613893) (lf 15839617194) (lf 123157785346106)) (node (lf 129204227498147) (lf 13758980293) (lf 3162371) (lf 129204227498147))) (node (node (lf 139273) (lf 35737953542185) (lf 6241869901) (lf 14630821978)) (node (lf 120409073885339) (lf 69823216705591) (lf 486445941139210276) (lf 17046839422)) (node (lf 8412526040113556504708) (lf 56630151028807) (lf 15906676909) (lf 117661166649416)) (node (lf 12685025453) (lf 14966989007) (lf 3211535) (lf 12685025453)))) (node (node (node (lf 873787397950718084) (lf 106114751783085) (lf 990910679573102740) (lf 3162411)) (node (lf 117108525703317) (lf 106115288703145) (lf 69825364451407) (lf 12482723847)) (node (lf 1302559) (lf 140200551833759) (lf 66527500755017) (lf 126455112319016)) (node (lf 127005875298467) (lf 128107132035269) (lf 2039989) (lf 123159932829786))) (node (node (lf 1368199) (lf 270246767524986916) (lf 123709622509721) (lf 3285391)) (node (lf 118209782161559) (lf 105015911211163) (lf 140202699579551) (lf 15704342535)) (node (lf 53330676293657) (lf 869299194305052832) (lf 16712016073) (lf 14228570166)) (node (lf 8560081976655523119240) (lf 129207314784459) (lf 17114579134) (lf 139653412798566))) (node (node (lf 647199) (lf 104465886920854) (lf 423388948615217178) (lf 12214255621)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 7181475939) (lf 1736849)) (node (lf 93469629776035) (lf 117111747322053) (lf 1941613) (lf 136351925076026)) (node (lf 129205167055019) (lf 14832771277) (lf 3227907) (lf 129205167055019))) (node (node (lf 1319057) (lf 66524279119913) (lf 123709890977997) (lf 15301910628)) (node (lf 120409073868947) (lf 69823216672799) (lf 1062977070777794724) (lf 102264782405656)) (node (lf 56627600613411) (lf 118210990497987) (lf 61030076833839) (lf 136352864600136)) (node (lf 15906349229) (lf 999913480378728646) (lf 3227925) (lf 15906349229))))) (node (node (node (node (lf 286739) (lf 4228243499) (lf 15101206733) (lf 3162395)) (node (lf 5570224147) (lf 66524279021593) (lf 123709890928797) (lf 16643981317)) (node (lf 10805813403) (lf 106115691372719) (lf 468430992672604198) (lf 136349643374616)) (node (lf 56628540203047) (lf 127007486173379) (lf 15839592624) (lf 15302557796))) (node (node (lf 565253) (lf 106114751766697) (lf 423386199232135190) (lf 3178801)) (node (lf 30238650343447) (lf 136902151184553) (lf 123710025195679) (lf 1736839)) (node (lf 10805829787) (lf 35738356260897) (lf 57731139051561) (lf 102266661453876)) (node (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 2039929) (lf 125359358771296))) (node (node (lf 7379382255801213173892) (lf 1499191) (lf 123709622493337) (lf 1105925)) (node (lf 7896026205551422750854) (lf 1548349) (lf 123710025179345) (lf 17046757502)) (node (lf 123708011454621) (lf 5570601027) (lf 1925227) (lf 128655075131446)) (node (lf 58827831894059) (lf 981897982156300482) (lf 1040449) (lf 58827831894059))) (node (node (lf 1302663) (lf 66524279136309) (lf 122060556427466) (lf 12885991488)) (node (lf 50031738740763) (lf 1564735) (lf 6913024035) (lf 15301640209)) (node (lf 55528357437477) (lf 8412670170696942895236) (lf 7315693645) (lf 123158187999296)) (node (lf 3020251173) (lf 8707854109071898132676) (lf 3178765) (lf 3020251173)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 5839151171) (lf 3178785)) (node (lf 10403111059) (lf 136901614297269) (lf 1008927826794610844) (lf 139271)) (node (lf 10805813397) (lf 140200686117023) (lf 127558852591782) (lf 102265856147496)) (node (lf 100616656707747) (lf 8486430125394151096454) (lf 129757943038128) (lf 17047388286))) (node (node (lf 1613957) (lf 3691421747) (lf 118761685827734) (lf 3227975)) (node (lf 47832446984211) (lf 34638576115739) (lf 140202833862863) (lf 14630838362)) (node (lf 12819095707) (lf 106115691421873) (lf 15638257865) (lf 125356405981236)) (node (lf 3837174991453258285064) (lf 58829979639883) (lf 7315628093) (lf 139653010145376))) (node (node (lf 9887797121271134814212) (lf 279253966913945622) (lf 136903761928345) (lf 1187845)) (node (lf 101715094462601) (lf 4094124085) (lf 1013431976714764496) (lf 12080021521)) (node (lf 8265006124671624773776) (lf 13624713411) (lf 486447590205374506) (lf 109963645616186)) (node (lf 102816082665643) (lf 6241755205) (lf 991329) (lf 102816082665643))) (node (node (lf 1695903) (lf 31339772715033) (lf 122060489179290) (lf 14362001413)) (node (lf 102815008792731) (lf 69823350956087) (lf 486445941139456068) (lf 16643981329)) (node (lf 95119098552483) (lf 47833655337027) (lf 15906726093) (lf 136352327729216)) (node (lf 11611234469) (lf 4058707078566841499718) (lf 3293453) (lf 11611234469)))) (node (node (node (lf 1335443) (lf 855780697969082534) (lf 14564368581) (lf 3211559)) (node (lf 29139004497941) (lf 101717107875993) (lf 52232909938767) (lf 12080701492)) (node (lf 14832345237) (lf 140200551866543) (lf 66527500755045) (lf 117659019165736)) (node (lf 127005875314855) (lf 468414498119122952) (lf 6577340466) (lf 128657222615126))) (node (node (lf 581639) (lf 3959873587) (lf 136903762043093) (lf 3318163)) (node (lf 118207768879251) (lf 270248416591036442) (lf 140202699612367) (lf 15301927012)) (node (lf 14966841503) (lf 106115557105825) (lf 16712016101) (lf 102266795671606)) (node (lf 128104447402121) (lf 129206509478091) (lf 2089182) (lf 139653278580836))) (node (node (lf 1679517) (lf 104465954168982) (lf 51133398278171) (lf 11275378728)) (node (lf 6789122479188201341064) (lf 4094074909) (lf 1013431976446263456) (lf 12885426193)) (node (lf 11208532131) (lf 55530236715075) (lf 129758144315562) (lf 125356808634426)) (node (lf 129205167038635) (lf 14832738507) (lf 3187075) (lf 129205167038635))) (node (node (lf 401425) (lf 35737953542169) (lf 6241869853) (lf 15033171973)) (node (lf 102815008776339) (lf 69823216705583) (lf 15638241477) (lf 92369177608216)) (node (lf 8412526040113757855876) (lf 56630687899719) (lf 1067481769849749676) (lf 125357748158536)) (node (lf 15906250925) (lf 13893198023) (lf 3244303) (lf 15906250925)))) (node (node (node (lf 1089541) (lf 11879702701) (lf 1761367) (lf 3195179)) (node (lf 6641530511650192507012) (lf 106115288703129) (lf 105785658228184424664121374) (lf 12483354682)) (node (lf 2080595991) (lf 7084410014100092207262) (lf 66527500754985) (lf 128654135607336)) (node (lf 127005875364007) (lf 128107668906181) (lf 1876181) (lf 125358956118106))) (node (node (lf 1630343) (lf 270246767524986900) (lf 136903762043081) (lf 3252619)) (node (lf 118209782145171) (lf 104466222637226) (lf 8265145767599913156766) (lf 15704580202)) (node (lf 87046201075363972919820304) (lf 869299194036617376) (lf 16712016041) (lf 117659958689846)) (node (lf 8560118009301034123400) (lf 120410416439491) (lf 17114579134) (lf 136355146301546))) (node (node (lf 9961593105864873607174) (lf 1515577) (lf 414381199000682522) (lf 12214902838)) (node (lf 7969822190145161560200) (lf 106115557138605) (lf 6778806339) (lf 14362484822)) (node (lf 1351717) (lf 125908377215173) (lf 7315742821) (lf 139650460008506)) (node (lf 129205167022243) (lf 15906513101) (lf 3252619) (lf 129205167022243))) (node (node (lf 1450129) (lf 66524279119897) (lf 123709890977949) (lf 15435874309)) (node (lf 837756402579759250) (lf 106115691405495) (lf 1892455) (lf 14228324376)) (node (lf 30239724216359) (lf 127007083520195) (lf 69826438291535) (lf 139651399532616)) (node (lf 8707709976289488486564) (lf 12396644407632502292496) (lf 3162391) (lf 8707709976289488486564))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x432283130cfe061433282ed0cba02cc30186010cb2176c30480eb055e0902176c68704920bb42fa41858006032c08f80a303090c4e34382e70006032c08f80a3030a199428786550626197414882568627032c00186870a1e1954051811f030a0924176c02500460c4c332828d85ce0a7409d8510830b0b9c012802300420ca409e83270cee09140d686590caa061432e828d04ad0616025864d0002191417782e905da1a2c33080eb030a18241f487d0872f0e5c34380cb023e012c00086450bbe02cc30085db0c1203ac302c025004616742ffc659046209022efc7f50b430094011822f0481125e21d85de872f19bc00180cb023e028c02580010c8a125c32e80b30bfe18042eb85db0c1e182407585a10cfe0e5c2fac5f50ca9180e14582568beb140428a85290cd20fae1c18508872f065c1cb865904620faa2f0c4330bbf12ac21643eb804a008c0cb83ea8b4319bc2d0850f0ca9168609d804b0c9a0cb4332813f05221724345830b0a2308ac19f450f8a3e14060128021035d125e126822f0cb2168c335432d827a107c33b418b865a145c0c5441f8cd610cc20f842c835708ac1a041738c9e191c0b984bb097a01ca0b9c64f0c8e10c41c58073004f0c3c2df40038146000c01380ab0cba19540b98179072e097412c8659052208c43328661062a06aa0b9c0cb0006009c055865d0caa05e4051817287d70e5c189424b88f611aa0b9c623072e1962013c0030caa05e4065811f0146012c000864507d6009c33780030196092c287865502e619fc28a81790a1505ce28a8179004a008c28b851d0cf619a424b8665045605cc1894497827604f433b84390812135c20fc4ab0b961a2a013c0030caa05e4065811f0146012c0008645004e0fae32e80b30c02176c30480eb0fd20e5e1468258804f000c06580a30496009a1bdc6230cb10c4e1208658830b193c32384ab030a17020b9c29d02e606ea013c66f02f200940118313004e19fc120865906560cb62d0867a8657136c0c54027804e00843fc8669083e0e5a189c655004e0084298867f0a8219a41cb8501031614ec33d42b1845606ea0c5c027004a13ca026c3750a05000e06580a300060134055865d03161a1c0bc87ed0cc2096412e8295062a19940d5c5c70d15062e28a81790a3e142c33f41398c7e1862026c00302f2032c08f80a300960004322866f009a1a1c09c865d01661fc430086590bb6182431380ea827305e402686870306185433f404d8a3e0dec33f40038196009401081b3056202ac32e813b023e0384051864f0c8e012c32680030002191410181ab0cc203ac30485db0bea180430b805f03160fa4026862f0fd604f433986830cee0c4c16281dd00e6129c09c43138c9e191c189831100e506ae10182b1015606ac08f864d0c8a0cac02f832d0be50cae08f83eb009a0ca419582b30b2616541bc404d8406047c026804b0c9a000431780ed0fe6181a1f5c20302f2012c00180010c8a19fc0c586170bb61824076840d092e10841cc836d0a2219a2158c1ab0196047c02580010c8a0ac405985ff0c02180c30285d70bb6177c2f086090bee186c1f580ea8fdb1fc43f4c6590c4f08c4311c0250046090230fc669086b0e0c21a43eb8cde193401280210c8a187c0c0805f0366189c1cc866907d60ca406486470c9e007c0d48045004e0094195813d056619dc2c98439081213cc33d866b0a720d7c1d4461f804a008400186450316080c0d9450f8d0e009401183ed84821fd2158c0a3023e05fc0c1867f0cde1fe43348399000b19340138021000a19143fb41ab8356143c158851b0a3e19ec2cc86868563032c158437986f210841f685028a1f06ac08f820502f2032c025864d00060004322867f0c3e062c30b86190c36176c2ef85e10c1217dc30280ed00be02cc24b840d05621454287836d0841187e33f8179019602ac33782b106f61a1c30ac7ed0cd2149c2cc867a86f7145429486690706143a158c025004206ca0d5c11f040a1fa4158804d0096193400180010c8a188c07681ab06f619bc20686150c5e017c2fa85db0c3e07343f7c4e30b2d18be206849706f2108230ac205000619140c5832d0c29107e1b6850e86f708140008645083e02cc2ff832d8bae0cb20d5c11f040a06ac051864d004e008400286450156060c337867f0fde017c2fb85df0c5e0dec1cb86690ff30e0c3358435886a10ba3fbc05f0bee177c317837b072d1fd62ce86588fe7175c313821a8733009c01083988c4706ac102804d0c9a000c32286090c1a176c2f085f50c02185c311805f039a1fbc3f547f1851e09623f7c1ab02f2009c01080ab030619bc33f87ef073219a23f7c3830a2314bc28843eb809a193410d432d8c4e0134326832d04350e661cb83eb07311fb61c185330a1d1fae00180010c8a02cc0c5837909c615ec28147e9809a012c001800101d6072c306863d0c451f9e11882cf0479061e26d84f0830b0c6418b8072815f02c40578185030e1f4e3e980088fcb03bc16047e381fa11aa3f0c0ab049d1f7e2aa855b03fa0f6402d45e98bea013c2ed85e88fbb175400447db8012013c2ea86410bcd1f661e187d7896e119a3eac38308551f4e02f85d90c8617d23e8c5db0f9f17d402f47cd869e154a3e5c0bd085d1f2613c87388f8f1f1439c82790e491f16133826d0e51) (q (ReplayFast.packedGroup 6 0xbc1b2436b805e0daa0bac02d02e91ba601586e88c3f0f5430f4497805e125a2eac43b0855139e26d84e509ce00240b685d50c821842400c119091e1ffe02c82e48fbf0f0c233467f8fbe0c143c786a70dba19b42e287850cfe1ff62e1878c8fd70ddc3f5467f84560a9c2cc853f0b52161c2ce844d0892011c0e081bf03f619fa3fdc3f50b191fe61e185528fef09943f047f58b861e3a3f9c5990f0d1fc6083833a8fdb04c416047df8fbe1e342e187ec8be715bc2b8805a80bf17cc02f47ed8b721e3a323c3770c8d18de04b82d7047d17be02786370bdd1fae24c840d08411fa623987828fbf1b7433682a70a7e08ac19c82dd05b6016c11583de899b13342c743df8b0e0f7c2c647dd82560cfa3e8c0a304a117662ec80088ef3077415f46e9811a0424050415982b205d236ac15b057d1b4e0ef82be8cff055c0ba4673881a1e0a337c4090b1919ae16282bf02161f7a025c575009519a60cb82548ccb08dc17a82b484bb067412e4589871a0fcc2c4413f807a04fa32ec3170b711956118822f0e6d193e36180728c9b136c26e87b88be719042f9461f869e0f222fcc231047916fe18a825c8a0b136c28d861e8917020403f8658882b167c374405389c615e4282405180a211ec36e4051853e020420a807d00a2014c26b848a8913167c2464415882a16fc24486f100a6014420a84450919122624486dc8bef137427845018bee017a244c6e10912126437a8415053e111c36485010ba21b642de82e706160c1436985f90da91226244864e8a0310540288053091a174422386d90a021b22244c4150dc2103414f805100a612342e884470db21b2430382af0da510560288053082a1222301c01901fa180a313c3150b710a7e32a86270dbe1b7424884710c9a1bc42e885cf0db21b9423d86e10cba0a7c330c1730da50ec60ad81e2853f1034040807f0b16157430386c9053e0ec232ec08100fe01f41a082c70b1615742d846598aba162a313c6270cab1934378864f8b861bd2326c59b0db9191e27185028c8b08bc11e462f85ce16e2313c05100a612ac259848a8c4705a40c3461f82d213ca30dc52d0b1918662ae84ee8a0b060c2824617845e165a30ac1690479183e05e829301b9140603f807d04be09cc280460982d20912303c0ab0845181625284d48c070f242374601879211b22ffc5790a0517e60558237049d17d61bb85068bd315e4282435986b213ba2f3c55f0b61179611b85968bb3190c2ec45df8bd2017a2edc0ab04a1175e04b823e8b97179c02745bf8dbe10cc36e45a18bae1f72287c3770841140628086d287630ec4368450186160cfa1d8c07f00fa174436c85b10b860b1c16786f5067a0c1436a41c5838a072422d845901ca03a41d883ad0fb5125e1a783d506d10e5e2038396886b066c285441f852209521ccc38b0a110cb61f0836286570f841b442ed85da1de4293871c85db146428d871285d70c342df42af861616ea146c44b09ad06b61c085088317102426c41858952133a0b9c30b0b7104f60ca850a827710241d340cd855e1a1a010c0cd0cfd000605182af0d0e0004055865d05da0082066c32b0cf5008600080ab0cba0abc34380a3030a19942e1868b0616180c32c80250046008412280cd058e04ec12b825d052205e432a81ad04320cf2002c3770a05000605182af0d0e19bc00080050cba05cc332827f0c4e198417782ff05220974335865502f204f4280417384fe0cb2002c2af0d0e09fc2d04001855e1a1c000865d000a199405182ea827b147c29485da800b0abc34382850cde028c0118021000a1a2c066813d02e5001615785cb0d0d000605182af0d0e196405380010bbe00143454173892e19da002c021004609cc20f8665019a19ac002850f03160a3432a40058cde04ec33f84350cd2001432a829d04560cfc1868172800b14a41cc850102fe00120c5c13b04e6143c0c5865503560b1c16c82b50cc1177e15785c30d0d06ae14e81aa865b008c010832d0199107e010802304e6033409e8677083e19ba2edc61f0cfd062e2c9818a8a1f060c287457380be17942fc44978bc219aa21bc2cf05690fb61a6838e819703f4162404b8ae6016a000c0010146032c055865d055e012c34342eb85d619621cbc5730b1d0ca626d8596864f136c281431389b6141a177c2ff04ad09260cb850a8197000405180cb0492012e02582ed84fe0a1432c866505d70bb430142d3897616da124c687019619bc00080a30096097c12484370cd509263278647085a10bc12c8257026e0fec09fc21500e5032e065865c823f128421640cb8002012c13282730cb2167434340b38c82181a025c02300420332001c4ab0b75000608f80a30196000c05980ab0492199432e813b000219dc025830b0b8a1a2a025c6650cba009401180210c06196412282c706760cf4148821905a50006332865d0096193400084c5027e183c2eb860701d60bac17686050d0d0bb618585c30d150bae332865d004a008c30185fe85a706b432a42498196061601280230ba21a1c2ce865905a60912059c39705ce028c0c280b30cca092432e829504ad09260658025004609241f642af8b3619aa059c66f014604f433b80b3092e1a2a059c11f0096000432282eb05de03ac05986090c8618020c2c39705ce19bc00180cb023e028c02580250046) (ReplayFast.packedGroup 6 0xca2005c00b109d19b600588468cd7002c407466980161aba034c00b00d1199e005869a80cf002c033403b801600ea035c00b00d500f6005803c807f002c01f464b8016192a025c00b00951916005866a8be7002c2f9405b8016016a302c08100fa181231ec3e306c916fe08580fe821f043c19e407384ce191200fc29105fe19a2007c00b007a00ec11782310c7a16fc0ac400d8522096a005c00d0016003c00f80730ccd007e00f868d0b8619b2437c53f0b5121b626e855f10b1031609680c490d714c4124486986ce10c2422c4a50b6d007e0b9801e812f0b5c04b82448d131034422466d8cda1a22433c35709be13ca422c499084520562018584892710342498422862b0c542e046978b4618fa342c1dd058919e623884d28ce3059440a4663895e16da00fc01f0cce002c007800d00e719b42e88622803f0034005800f003e01cc344444f8552113c1f5465f8422142a329c1a10a150e962af83a481d70214075401f803e170c346465185fa029c12746498a8219ba0e2c5c30c4501ce2cd863e80731134422401f8cbe003c006800b0b6e16e41738305061a0c3c01c84bb096e12bc03986530ce21034005800d001e198c11b84910ca2192400f86970d0a19e4344859d0bfa0b3c0e246798b9e19e2432c2250679218e26e85968cdb166c3364861832a088410b485f83260c1c12d485d83ba155242dc149067d2166292816909e1215e26f84e10b4114162fd85050bd921561fc846c8bef05ac2fb485380ae01542bb45218a42141a428c53d07510e3e1a6838e840b0b040f882c4839708140aa81ca8297164c11e412b8256052a316c6e500260044316484f88d611bc08c83d700b5213627082330b2d030e09680c29097025411a823e9093111c3c648478026005401d48458292037a421c59f0f19203613e880c908310342cb41858806061241fc40709b120f60a4829301bd20ee045802a907308a42c5483782a605b2404c1490526202241ac14909a520ce01880350d6a0a7e0b481ae80eb01d40b486e68407080c03e8081053e1362307c149087a183a101c07d0102135a0f7c1b3035e080c0f7427584fa09d43b747d588721f52418c5030b221082417c34f07aa0d92412c27d10490dbe1b7840f084104c60988466902705a4409482d8f7e13743da4131826211b2046c109011a00aa2ebc1830d650b3611882cd0bad20ae2cd872a8da30be417b87ce82cf15a40b343d387a6027a347c6d10022005400985fc8c63167c3c743b38f4e167c3c24009876618c4027868f001120a62cd878e904f136c28d84f2904b0b3c3c7880d0c6b167c3db447988f2102c31a4823802617b2410c0850131207e0098622903b08a42c7481b8af21eea40cc59b0fe5205e2cd86a4902b05843ed48138b3e1ed21f5c53d0b51078629783ea80ef056c0f0407580ea01dc0d943498692165a21fc43f075120460ea8554901f0054008803c901b05a42fc44f582d213d2405c3f90c3d202605e80da8827104c1ff48078a521dda402c0bd085913a627481818822165a0bec18102fa1f4a401c0bd04ad07160e282b28dc314ac28446c785f20bdc2ef46c38aba086a35fc0e90fb51aee13d85f88d6f1b8400a8011002601ca30ac615050609e438546158e2209f439442718c2a09c413e87248c2b1c2c133870c85930b2430a46b3846e0932357c1df0cd51aae3a3855f0e851a9e143804103651a7e0cd85128d3717cc2a9469780e20fe42ad864103c11a4e1fd838e8bd3138c2f446818f5611cc3d0435d86ba19f63e0855f0f6d19d609880fe86bb1f041ae87b68cb719342af84ee874b184c2f8835d89ba13ba1adc06d09810a061ae83a480f70d6c1d2402980f600a2134c2690e1a09ac37b4269850209a437d40bf817e095a32bc1ed0aa9194e03984730c59192e01f803d0a25190e0b487e68c2b08c413a86148c83154c0f9855a82cf059c0c3401d8ce2007231fc66d0c8518f632f86408c5b19e431f46238d1218f230ec68d0c59184e34286228bfb196c30e45fb8d02184a2f8c67d0bf917b632b85fa82b3198c2f840738cea17b201cc65300e500b60168158805300a401c404580520112023c029008d01ce3258072802b00540394013802601ca008c01100e50076355801c8c871a9c00e46418d36007231fc6b3003918f6361801c8c5b1b1c00e46238d7e007230ec6970039184e35d801c8bfb1adc00e45fb8d2600722f8c69f003917b6357801c80d301a400e406780ce007201fc03f003900f601e801c80d701ac00e403b80760072027c62d009d00263168008881718f420543ff8c7e0ffa2f5c63f0c25178e31f85fc8bbb190c2fd45898c821872027c5f1009d139e2f5804e881717b402740098bc600221ffc5dd001102be01980ae87db00fc2c44391804a139a10dc51b0c4507be03b821a8133008c04c416d804a05b20c4c035031101e603c83fe82b307bc0ac432d807e0fb2017c02f06590cae017832a871f00fc1c8438d807e0e321b3c03f071d01260178366807300e4024409f8102102a015c02b013d028601580a0845b01fc116414b80fa052a022c0390089011e01c8046829b01f40a640c38076030a062c03b0189069601e81a4834300f40d040c78076031a1b1c02f06c505de0168176829f01f40a741a7807a069a0d1c03d03450da6017836886cb))) (q (q (ReplayFast.packedGroup 6 0x131e263858a919b14bc462851280c701c403148c5869a0e32460c5c311811f161da83550a2a22bc09785b7096e12943e488a90f891f261ce83db013d1a6e1da88c511ae1f2424b869b06aa145429e852d0092005423384a3119a238e2e2878491af1f2424b869b06aa145446b88c911c3229c00888df8b86207a46bc49708cd1f2624b869b06aa14543eb87c5802a0e960088613074a17c2130c7c50e9209843b747c58f8a1f22467c53d11912316107858b09f30e741ed836a89a30f6c2c543b589a2166c27c83b51102004c18b83010c7513e61da88810026084c03f88c509f20572462c8d909a201b410a8213118a057400b88af01fe01542d188d6918b01b400d801706ca015c07f88ae89a30ed400d84d1118a13e446f801301f604dc234861f077a233a46fc21511bb07640ae48db862e0c6400948c5876a006c1b4849707b6119c09b88a900251346462853909a12366109855489a3006c1b4849700ae134246bc54102ed231600d836300ae0f54268c4d10d3704dc097846889a3005c07f846c876b0d541da88c5118e235c1cf839d06be1fe403780170a2a1a6c07f81070b36232426883f091af13dc46b48d1918623443e148d780de0ed400d801706ca015c07f869a8beb1e6c3de85f50efd10de118843691ab1e2c271878891a71e2c2f48788918b13dc46248d18b9e1eba467c53906c523161da806f002e006c1b4805701fe125c23643b589ee23142cd83b4919b1f042fb87b68ae70ddc2b948cb89e617dc39881690e3d0ed61da83f910aa14541aa88c71193128c1f8c8c306b90ed634d88c701ea119c1da83f100b620e431d481b90361efa463c4b70b6d231600d88c50a7a14dc02448c589ee006c1aa851506d2125c024805907b614bc2a088550c9a01c42368467057a128c25b88c502ba057c46184f30f6d23160d282ff117d230e2e185c50f5923063df85f70f6922fe116858a8c9b19343d984e30f6122f626e84f2917713dc1b448b980b6199e1de8666916f04b404780c6916b015c02c82e28f9f0bc417987ce914f004c45348b3844222c6183833e915f1a6c30f846c8c7718ec3b785c70f850a36204828c8d7f039435f48ad871200fa455c2ff058122a6107858a914f004400a861c914b16342c281f70459228e2f584e691430e241c58011007d007600a801100260072286c5310a19227e1f9838c913b00a406e4885894e221244dc2a50292036a44cc29305dd0b8618785b885bf0b8416f805a912f11ac23380f5077a016a320c64100ed04ae26c812b099d225624385f283b7076c009484f85ba0b6c02d471d85fe095228fc71d0e36147c3d8471d8a2e149438e405180a2213a005c051001519a602886688ccf0144333401380a2004a008c05100210056028801480970144025464580a219122f9c0510be501160288044808f0144023405b80a2016a449c051057e0b040eb80f500b507ae28b816b030e07ac11e489180a2019400880150026223e01f850c911b136c28b84ee89070144241848100b521de26e8876911707e40ba481f80a2005440f464f80a212dc25c864e9047014400a88228d9b043436647ed826e1fb2444c051090a121c02d415980a2004c008801502b114860c1852090df0a9c437488787ee0d441e343c180360f040f1488580a20ef402d847f01e211aa366c12d0d99220e0eb85548c0b1504302427384e61c92440c137025e11aa090c14909ad03ae22f8459024203aa43ec82b0e6621ce43987350ba2173c394872d10fa0c3c18686630d1d21fe2a0858e90fb21cc2dc873490e720ac2e1873290571674415485f826602421e9c3f107a51fde14a8135026e095a3f4c0510992051c2f9858a883f064c20f46f58a5a1bc609b850b0a120fec03f432786ee15e419343eb80a214f4204844907d6133c15482a7008a21441d3834d06551bae1bb8519064d1b9629e844907451b7e39382370e491b761eb83c88db3015424746cd811e03fa336c051002219b2364c7e90f091a9e24b846f08ce04341f0848e8cd70454172431b863616e2330c4ab0b6d196e02181c08c0b010c0df45ff818210b2032c05100c917de2a3865a8ac315842fb410980a2042402d417d806a05f22fdc5290d4d15ce27185fe82cf146c0b3448b8522217a03bc21100ed01f61fb807c8187023c061441580a2004c00880150bf506b60d68196818b023c062419780a2004400a80130c9504fe39081970f7501fe028813e80cb004c335405180a21b72031c61f08cd0146028841480c314ac285405189160144031806100ca21cc347857300fe14fc30286ea8c73077c2aa40518de201442e786e4831f063c12a461b802e0282040c3050b7101fe040807f0b19181610d86cc84a308bc1284445845e1fda015c0190055080e0e081bf02ae05d203ec35106cd014602886dd010201f4031806100ca080c222844708661bc436486df0b86174437a86d90c0a135435b8491081a181c3304573810201fc30d449f8ae618e424f487b878a119a43cc0fd058521de2af84f090eb03f423648738b461b72045c0df01ba022c063438f874e0e3c1d448718456161a42ac1df0ab1213e1f2811900b5104e2088412908f102422184ce827b14c409e43598ace0d62407c30d0b7118ee2e185d10ee115ae027863b0ad51abe276814a8d372154235468d845e) (ReplayFast.packedGroup 6 0x19d42df814f020e23440ec863a84d31cf42ed86fe843f14bc44141d989460cf41128014836b06d410b41c58e5606660b48714831b00bc1a781310036018c0a788d10c76071411288bd07b61324427833c829f12dc25280150ece1f2445e40f982d21c82039c1cf057d01261fa858a805f00bc29b853d0b360122017c15900e6076401788e107aa0662017c1d900c60564039818d029e13dc15e802f0a8a0e7407c414f90aa119423440f986aa06641ea819908ca0b140eb81dd00b60b7408a814f01f21a6a0ecc07302b2018c2a983d51125066623682bb0ab1063623383d511c213dc017807302b20af403183550fc619a40a7c5fd0a0a17c2039c159029e202c23680f5026201cc259806311a218ec251801303b2089415f82db09a2016a0a7c07309ee232447388d080e712cc27b815900c6187c07d80730a8220bc3eb801303b20634111821680e7056425984f7057a00bc03185150a8a0e7c1d0839b073a235c2e088af0c3e03d407d8355074a076415f82c7117a053c1728059043e0da410b8179033222dc039841b01b217dc134872f0e861e4c38180ab04a112ce0ac87c5101621d40988069038a056427b87c5101621d403483550a2a0e9215ec2bd0a5612ca2f6c0fb058912ce297887c857b14ac0ac852f119220bc0988515005e14c443a84b3057a0d9402c81770bda128c46840738f7e1ecc398871f0e8e05a4039464b84c6176a15ec355057912ce297882f10ea0d5428a87d70966231432583a48c270fec28945ed91ba066c00942bd8bfa17c42f682bd0c2511a60ef82c4805f168c01742d98ed2157c3b6402f805e0b641cf84f700910b6627b80490a7a13dc024852f08d22344031815911da21d4234863f0fae204400981d9057e0b643b3446989ee0564476887506aa145447884690c9a057c279878688d30d540ac88ed10ea13dc27c88f111de11a443a85150f0e0d7423384a311a617dc30948d391ba05e446948f190aa18fa234c0fb094e11a246ec8dd002523be25284ce91db13dc24b435b80e20d6a0cfc19f04a905660ac859b02b223b429e804891db14dc0ac48eb817219b2472c4a108cd23063df87210f76014c3a448bf8b060cfa454c0110c7d096e032866d04b5023e047803a81e3129c078846a83b7076c0ae4823807600f4006415989ee056230fc46b08da12dc30f41cd856e0ad410381cc902312e42e0c0630b811fc608587f08a430ddc290410f822a043a174c2e90e791a7e11b87488c971a7c32542e985d21d8237dc26704fe1bea36fc1d10aa90566165815887fb050c0c5415982b20ff44548553077a125c4178417073a2394468432b859e0ada105c1db0aa9056616588a902b223841ea855282b322a443e839d02b204c424b841b01f304c41de806d01e211ac09a80910dbe22fa078c0f101f21b7c02d41598aa615541e1849703b6168c0ac820b0b150b2e20c832a82b300444118159103e1a3c2f882cb10191b7e40880668cab195436f48a987fa1454454852f118123960c5814707e122a61fe88a911ca0d941ed84a3094e18ec45e80130389239e1cf839d099d22a647288a908ce2324423849691cb0ff446848c9905e0d941f08466917b08942c543a5896e12e41d248af894a133c454c47b0655220e3c585f70f0d0ff603185b8857b05a445e4063857a14dc0318419057a018c1f0853d06d50af627b888305790ed60eb8558857b0af4457834f069a13e41da846f01f622a41fe8014876b0af4457834f069a13e447283550f9a04dc28a88c90769239618b8319002a12dc1fe48e18a7615041b248df896616da457c063083222ba3b3c7670ede174c3d647678b9e17443b348d7896610aa457c063005f00bc19547d988fe016a230c06f115d0af627b82bc805f14e401742bd8fb2018c15e84610aa50af6031841905790b2e16782cb0e5109a630a82690edd233e46c8322919b171c2e28766915f01c419143a5802a004c1d247d98fb2220e20c80628fb3018c1f0836b065613e424b83550a2a1f6444181371152233c00a488380c60af6195849700320af423747d980320af42378137096e0ed64548014857b043409780fe80c713dc45788810fb2220c46b8063076a0af429e81c4857b20bc15e48af915e22043ec888311ae1a6c03183b506aa12cc25b87cd0aa6231403f882f0a2610542f884db119a17c2441c0630fb2220c44b48af8fb2018c24b82bd8ab20af423647d989ee1f623efc7df00211f6646b8063115e22043ec859b11be119c1e188e091bf235c1da8063115e22043ec859b038921f641785528fb3235c1da8063115e220417387d902b2005400885a310fa003c167855503860aca466c0150022145427985410bda05a446648d791b2018a457c4970aa5018e27b80628f8b1f8c3e284668d3700441fc8874838b234425188a7002a00440e243f19072016a18fc071063d018e1da85150d36220403188af01fa1f1423388d706020c142cd83f10946237c45348cd8b461a3a1f8c35507e11f1630f834f00d5018e34d859b11021f14473832300e2085403188e50942233428a88c0864f1ed43df877d0f320c9c3dd48e98e96099c39a48c186aa23041ae48e791ca235c3e2869b11020c1c2cd88e709462382473c69b11ca211c417846691cb1f1434d859b11a123161cd88c491af1a6c2cd87c50c75)) (q (ReplayFast.packedGroup 6 0x55e11581bf0382055c4458175068207ec26644c78b6e122e3b082e98b8e1e3a135c7610dfe0ba439e8781046e09ac3f043dd8b6e09a2089c1190226123a08cc3e507b9044e08c811306810f761ee858e85171ba406b426f8516166c3c4828b0b3616dc3c7828b0b360a2c29b826f0f0d11fe23f857284df0a2c471826f09161d4429f81ab8e2a06ac395426f8ea20a2c29e811f0b3a14fc26386550ae609bc29f85798e2a1cf40ec872b0c961bfa2b9c53d0a7e00a41548149089a037426b808b026622fa263c47f0a7e12ce38a872b038a1bfc16786ba88ff0a5429e853f0052052422680dd01be134c05a847f014109be38b873f04de1c02245c59d051509be17a826f0bad09a63c285c50f1d047e21d811f085601f413443e7846220aa1d0c5cf0f210c9e2e78740863f173c3aa42c98b9e1ea215ec2630e650a2e2db800c84d3119c366846e843f0c3418783b4842f01bc18f4129825204cc06e41f187ca119a0f5c3d708dd07563c481d904d106d62f987f883570b243b041a7828e13520b8c2a5067d05be167880c825f0c6446d83a0821702dc01d40ff8e4e09fc37e40af8422056c0d3406381fa01aa016c02d037100be13c86f8801b2344017810b01fe087c3db87c30f1e00343af863b0946129c45385410efe1ef4250879b06ee124428784250b2a028c2d1848b0e6a23a41678063047e1c24049844711350036085802f01fe128c25388a7044615042508491043e1edc3de84db0a2a18ec180877f0f7a1e6c1bb868b0de620c42fa836f084a05e40518217001a07743a587c10af602ba085c02f01fe087c2a287230c7623443db87bd0946129c20488a702161e3c10d85a30e69042e112865881ff2344085802f01fe1d7c31d821f0f6e1f0c23d84b30efe168c39a80630d361c22031c231059e11ec3de84db0d8a1a2c379851504fe165c031835903d6212c16687e7047e172c0b180930b42107420784330f3503fe017863b043e1edc28a88d1025e1f8c07f867d0f82042c23584b308ce15141f3822b02de213c20383d90b1505be1d580fb0f7a136c278854f0bea057c0e18179057e057418082bd0c3904be468802f08f61e3a07fc7e301fe21ec427861d0ade1862085c02f0f1d03fe3f1887b0c3a077c36982c3025e03d42f980fe81e3084c160402f843e170c3da851511a218ec078816f094205c42a2878d064e11ec25384a3076a0894250879903aa082c16f873303561c1c01785f3021611b42a881f1036a0cfa0f8c2e7060e0a2a017c47b005e131c20e81150aaa07c445c41ab841611ec11286a682e31eec2a0872102e21efc2af85c082e315043908409094e128c1da822503aa0b7c2c586c30e6505be2e188d1043e1ed43dd81710f7e157c2bc816f0f1905c62e188d10c7603c4316878c81e318ec468821f0b861ed43dd85150ffa03c425084a3094e1e641da8225035615143be8675008e05c42b987be82e3129c25183b5044a19d438384a10f3205c4105873306820cf414882e7051711143a441ab894e128c1da822508f61eec28a85410812110c39084d904161efc2af81aa841708943f440f191a21ff42e1863b043e1ed43dd84b30a8a03c43df855f0af205be23d87b50f76136c23383ab0a9503c6115847b03aa05bc235820b028e17cc078805a841708ac1a0833d09aa0a440978581119d06ae460830706720a2c2df41718456075410581ab0c3e01fc0a3817100b505be2fb887b112e15c40b745f788fe0e742f985f702dd1b663ae85e50e911a9e22382a509b20cfc2c088d88d37111c41a462d83aa092c42782df02160b8c2f980f08c470054316429d909e0c0419e4171853a05c40dc418f8522063c05f882287cf11ec250843311ca01f4215420b83aa07fe115829d05be0ce20eac40707cd05be0eb887902de188a07fc7f9041503c602a805908f6092c43d80f101fe1b7c3ef416f82de07540ff4675854a199e0a483408c3f050c0d54619877a21522fec3bf10be00422fbc3c50ff2217409345db81ea11ba2e0c78d0b4616fe10d87328ab3213c4494505909e1de227cc0570ccd13de11283010fd20cf21f3c56f005e15bc1de847d07cd018e28a83550c32018a146c149051913462048439099d12ce23d8846892f05a443b4483880e016a232c3910b2d118e05a803a88371cac133873c88330b3c11882b2850f09f414386f887b7213c45543d585b607cc15f43b988d6119c07a83b900b50efe07e87e3040a0b042378483073a04641eb848e8017081400582c0876b004440f43a580260e8600a88a8873f225c1cec47d0fb10e6e00a866d10d10d3e1808864843f167c10f42bd877e005215dc0590db1087e3fe878e83a715942ef415988de03f40e981cf007e0e14093c01501f611ba017c02f0832049c01783e100c614bc1b541278a56018e01783e102b213dc1b480630d4e11fc24b846f00320dac1cf84f9043e03fc09384d6843f00bc1f0815909ee125c03186a708fe016c1da83550a2a220a0ecc71503061cf2031c02f07c2056403183550a2a13dc10f836a80c71f340314159883200ba031c02f00c605641f088bb08c60814241418d8946129c00a4107919a1ebc2e98770805f00bc1a78553020e14b429f853706aa14542cd859d0c9a232c3c3414f8b8e1d82083c02f069e119c0c6802f069e0064031846d0262) (ReplayFast.packedGroup 6 0x1daa0e7c5170a3a1dda0dac64f025f173c3114127901e1d9a08cc7bf0abe1ed2062c5230a4a1c4a05ac82f0ab500f62968890801704bc00580b5094e0194296803d096a16fc09b80fb00da1fdc06284690ca5031603280b5001603ec09b852d031a03140368118816b0194005852d031a02d4065c435002502d601e80650a5a002c0c68509016a13041c48107024e032c31f40b5831a06d400980b4836b08940cdc58d07be0566264829c807f0f841b5403d80160194296818d007a006c21a8013094e03ec09b87ed08d2167440081eb0c0100f6032800b0a5a06342ce819b0a1213e445c80f5007e129c0ac803d078a04c440087ec807f041c01f889083370194005819b00da03ec09b8118833714b42ce818d020e066c01e80110197197c065419b8a5a063408380150cbe018c2cc84cd0b0d06361fd850882b304d409b83c8824f130445085088233078c162403f83ba156c06583c5007d02d6253818d002200f2031c20d0a15002e005806500c614b420180b50b1a16140fb839d08cd03f60d58449074e150c022406380160194296839f00c6006c21a801301f60752031c00b00ca14b41cf8063007a0bb407e8119024e0d440ac41198a5a01b40e78107057d03f6032852d00160e7c031819b007a0bb40fa80510b0d018e07e81b50fc5002e032852d0016018c00b801b086a046403783990a1606b42848191033a056c44f80290642031c2ce858d06660cc419785a905860a2c22841eb80ae1ffa031c0650a5a046405a850908de0e1c0314119801601942968107060604620dac1eb0c0504662ce82ba820f01fc285400b80ca14b408383990015041e1df80650a5a002c03780710a1602d40d68509070e0fcc035819102b61b5416280f5020e213c0f88584820f14b40f683ed0b3a041a005c0650a5a046421a801301f6002a08cc3bf00ca14b401e819b02b20d44093846f01ea142c247820d023100f601e888e8337119c2848351007d0566032852d0a11047e00a80130445044e397822f0e850316285819b02b617b444840b587ee1422032c065108a01942d3882b016a12cc250811e816b166403280b5094210ec2ea848b07d6128421680c5022601f423e839d109e056415f82ff060206d41cd814907e6135a062c0fb0266002a05ac59d00ca122c062822d0946129c1c785990b3a055c05a83b8845b122c032859907d6122c062859d00ca096c014822d0771096e24585990b3a055c03240c580ca0bfc14a82ef04aa031423f84a3094e096a290c84f06750316108820d058a0cfc0a480c488ff0a5417f80650b3a148423f81aa8a43002c0628256873f0e7c27cc1d70ae21552137c53f04dd043e22485430356043a266c853020e0afa107c20f0641131e271854c888b1e6c3a58735088a1c22218c403094616341148333073a13521dcc73d0e5608bc1dc43d78f261ddc3d887430a421c6a1dcc7810af21e22116c4c7094e022a0abc53f02ae09bc02341ed845a07b40fa82be86b707ec0ba407380e6016a176c39d0771083e107858c843b087414e408b85520524045406580ca237c13442e58d061af437685de854f19ec35a86e70bbd088e01f803b0861027e05e829b013d06fe1118193037d027e04f880281e303c416141f98abe1cc2060c0c10cd907663c5855f0f0d06d6215842d00fa06d20eac46f0dba11aa0dac0c308dd05360fc8176822710ac03e8466820f07f4172409f80fe0962032c7810b4e1604097878900ca041c2cc85a70b02027c33f87870f161c543c781d90a3617a204fc065020e16642d3858105fe0a5412a8179013e19fc3c3878b0f1e0bb42f4409f85fe0a5412b8255089e031400582c5040a0d6c1d840658b32041c2d3858107ae1e2441581d5045614fc15385bf022606d444b846b00b201542b882db01f621742c7834100ca027c302814c83ab1e1c38a873d04c608bc266844f03a9133639e84db0a421dca1ebc1070b4e160417f84f90ab1078e10281e287931fb4102866b012106d61e185db0369041e2eb8106857701b407d846b08de0f5c40082bb091e0b0c08b84cd0bea0f2400d81e28beb0f140ef80668baf169c2c0812f8cba231c09784b9074904be32e812f0b75022e226808a8ba7231c2e2c21f0b7116063c6882b09661e322a1c2a70a8616a2259c4b30ea114de224818a896714dc2c084a50946129c11c84b309150e3e05a853d08921024437810f808a0e3a05ac1ab02920aa4226844f0a7e00a404580df01ba02d433680a1044a0c1c08744b3874a1fcc11285c5096606ac0a482a9089a14fc19f8029060e022a259c4eb008e12cc29f8157854e055c43745c5844a14f433745c18a7a10242c245bf854e08ac3fd84c1026e1f722c0c53704d609a425b84b9101e0e922b9c56d11b114de08f878c899b03f42fe44c78ae606aa1eec4b1004d0cae118832a87830a4445942e9887a2022155c4090dc9098611c8260854701c41e0405183fa0142150c2a50cb50a6604281cc823f166408f426f889a09ba147c44d054616a2137c2ab0b5109ae3c285d30ec106ae22682a90b51047e1ee826f0f1206ac14a83eb05420a9c15486550af2047c3c041ab8ec206ac33082e883571d443c3828f0ea209ac3c3875105460aac0d5428f851e0a640d5426f8ea20f7413785a9098e113422480470b3a055c3c3859d0965)))) (q (q (q (ReplayFast.packedGroup 6 0x2b401e84ce815b110c0ec408386120464247855d0012170c33e8003010602b4008830f0731020e45e84090a8a161a001c3090232170c33e81270516123c004864d0aba08ac00188bd05d6101c25584c9053a11bc1e0830b081a179435540038aba0c2408c848f0b8619f411580ad00ea0404093828b001219340088143061e0cfc14886ab045e165c206800308dd01d618481190b8619f4247855d00ea0cec1158083061a0c3c00880ad8806162a041c22b03fe101c2c54075861204642e1867d091e0abc18481190012170c33e848f0c9a157403a8083046e0c2c1828003048e06a41eb8409117a0e62041c0090f6206a422c812705161934041884108dd020e0c180830f0d01d61848119001206a422c85c30cfa049c145848f0c9a157c3dc818300ea165c20681d908de020e3e885e080eb0c2408c85c30cfa08dc040830a80130024228405d8cba0fda004c00903e100f644481d8801300242e7848b07ba020a004c55d001212942474009891e002403a83990105002600480810105002617385310676116403a803d0d560c2c11b80b100121acc0bf80830f6615a417382d9024e0c3c145801107d20b9416883b880131ecc2b4868306160b9c35582d9023a0c8c093828b01ce017411b82b505721acc12785af05a20554056812308ba116c1a5800881631aac185823705ce0b642e1867d024e0c3c145801107d202c4073824f056a0ae409185af0a921172058c55f0dce19ec35a8565046e13a4359817f02f60a9c35f82d1056901d603a830d010501d603a80838b8619f203ac2250a5e07e429884590a2a00f4355855d024e16ec04088bd0516124424780030992101c237833d081a0b1c16f81010caa165c15f86af0296054c1bd823f00ea0dbc21084230f661d5c041837301620bb2185c75b0abe1d5a01ec03d0cfa0c2418e42d98ace158c3d9403d8aba16e4185803d05b10c762e18118863712a4256801085b304640f8c5d105b1073e0e781f0807b14b418d85b70b72161418e83f500790abe15786aa894b20541c5c011044a161a01dc389071600ea245c48b0f4d0a9e2b2855f054d123e0f685cf0917157c3d5445983b2168c22c447f8896062a237c7970abe1e4a22cc33b020209f4228c1190613166c0ec41f98ef6157c3bb412d860e0c24008410183f21cba047c7050abe1c0a00bc08f025a005a047c08f025a04020dac433071610aa03bc50b036a01da220c447083910d60a48196885315a42734427901e0fda20ac5d10e9906b6204806303591016117886288030524149833e87ef0ebc2db43f3863e0e763ae83318b361d42097c12f06360e62176c23707fe176428087cf05d903de21e8804817f008c05f40f389c60cc2033c0f300cd028607b80668137026c033401980320282080c0190201005e00b8100818f005c06340d9901e16dc16984bd01b104be18d831d025d04c61ce813087db1034346429f8306098c28d829e84bb039c2ef40bf88b6116408283450fb5027e14d8441100a1f2c04f80bf04b9027e22087cb0716201409b809e84bb22b4214825c820f04dc08343d988020e9a1e4c1270f1d0c6618c8010834b08540d243c78f3610343d240918122019a1dfc75f04621cd2157c31b055d0e661d785bc809309c430a8049077d0cee38f855f0e3507d61f2805107310126385827f0c2a09c412f86f702920ed40fa8715088e22241148341067e014418480110806012426b41f582920ed41e38011061202e419d833f03ea0f24225802901ae045444c82e2879305240c5889c878f052420184d9088e1c521dac22511610abe15783dd07690efe38c85c902e61c8a1dcc0e505690ed62578010875f12bc25880108263221409843a58aaa156c1ec83c6873f0a44177431186221a1218bc319062e00421cdc4bd00210e6616083d5021a016a158c84f058106062728180801f0c3c186800e80d70c0c00840698a620ac2033c06700d601a400842738ade09ca1c1c5310a1618ec468853110e217cc2b8822b07be1634201819500220e0c284438f909e0c0c19e43838706156c03b884f06061f921c1c885110d0dae2db808107f2184c320855a857f164401b8033084d0a06019803504a21a620cbc2a50a2104be3318010803b16e43e14015857e165a009c2170b7100460cb800f81b20ed400785c3114d003e06c83b50cda00540098011024e1adc007840d003a18fc2f0812e801f0054009801106d617c426d8597001e0a021b5c59f07490a0634b868e832f065c20a413b8456192206cc59b0749032e224853d027502ee04e814501b102de2028280807702ec05b80cb00750cce1c185330a110cc61d7857b0a950c86224854285db071c15942c3869a142215fc78f024e0aea038c07111490aee339878085171e7c2af87a084e7101c2c2406380c6163212dc37106ea1f4a116c4130a01088e03b855a841b12fc09384c0801b049c006409584fe08d404a8240823f10b405d811e82e30b9c0a48170836b15c432b8586824f21140da812700ca06862dc86f50b6d049e3b38127118e16dc2e984b9025d047e008811e82b7056c0d0411186720cfc42782df03fa044417141f18a461ec20f6c5cf0f4d01d636780750d9507ae13087c70e65078e37d82730df102362d1808c836b16dc2cd84b7097212940da880f094a166c3b341d58ba2) (ReplayFast.packedGroup 6 0x1c03b88d10c76052400d8231059e17e41218093020e097c115853b032e023c01d807f037613ec2c3403b829200ec0cb401b800e01dc11882cf0bf2090c04981070f86234431d825f02aa08e415680db0e9219941318265020a021439087070456052419f8461003600ee09988491135006e383814904560cfc33387b5012601fc302809909b600ec3dd889b0a1a14c41c58069087a0e3400d835a81331c1c302877d0f6a024c011878d088e02642f180c70a2a13c41ac8428818f06ec2c3835b00a2006c31e841c80771ed426d87bb0a1a14c41c58069007607f4063817481b708c403b8007059e17e41218093020e1ed4468863b04be04f4390827b0e0e05241da80d701720044201816f08e216c42ae883902f5035e06b80db089600a20bdc8890f1905be0a4884909b104f6003807704620b3c2fc82430126041c468863b04be08e4156822b027a1e340b7808f003b08ac096833f003a050c03a8011008e06fa0b7c22b0a2a032c29888770f461eec3df818709b615742cb84f3081a0d543cc843302021074444858b0aaa100c0e88010827b01dc003863b0352091c11882cf0bf2090c0498107064a2344064801305120b9c31584370bba0414410410791a218ec11c827d04fe170c02488e90e1208ac1748013025a023c065853b0a620f1c3db83290f79023e201858c80c308e413e804904ce1d0439c84350df5004e1158400800f001c09380770026023c0bf840d0cc201840cc401d867222d408840138462004c00e85970ba201dc0038107084e1dac27184db02f615b43b44107802600742e880070b6e12bc1d785b9027a041c186852b0e2205bc3b4401d846201dc00381270cc2055c00e84b10b6d055e3dd81570f7e165c2b684db0f690076003866300ee004409e8721025616cc03b852b0f6a190c13a821f003906660bf840d0ec5055e0ab87a283071b0434387d282ff1e8c2e8876480c317443cc401382fe001c03b8231055a19840978427024e01842e887650ec610343f785970ed613742dc80130ed1018609387a30f3210343f785970f7613742dc87b5002716dc009813700fe01820bfc077059e08c4047817b0aaa070c31782b282f71efc2e8876c811f109c003c08f000e0eca0bbc0770d0e1b040aa8419086e071c072825c811f0b3c03b8127028a11cc2d885cf0d0e1b043b38155011e1efc2b185c507d216e41738419086e071c07280e703a5055e3cc81570f75023e1678077024e051423985b10aba173c0478766800f049c03b8007028b1e8c2e7879c800f13ac03b82cf0ece001c2e784730b621574001808f8b7201dc10f82d3011d001e03b8767059e1eb4003816b0bf2099c0b98326800f0b3c0bb85b108ea11dc33b86b1024e055411884e7000e1a0426e859708aa104c0e4854e800f19dc16781770b6211d423b815509ce178c2f786250b9601dc3d686b10ece08c42a38173064e099c3f3823f02c6001c209884b028905de03b87670f5a05bc38c822b0cee1ac42758155059e08c42ae80030ad2159c0b988710b160c9c2a0853107a6099c3d485570fce06040e181630d7e0ada0abc40d0fdd051642b859681b307a44518144811f055c2db40778b36023c2cc8077059e1e3c00a86c90b621574001826b0b6e0364170820d07f2154a0abc5b905ce04dc20c820d03860fe42ab408f80ee166c1e440778b36238c40c814f00ee019411c84eb0a5a06ac04786ff02ae09ec38a40778b8e1d842d9807704d1055e0cc87e680ef05dc2d98231055a16643c381570a5a165c26e878b0a1201dc2ad8273110d05de40c87890b8e16cc11884db0b2e1d840abc2bb059e08c411c8269087621bc0e287150bf2090c131827b01261cf417486fe82ab1b6c0aa859b0ddd05562e185d10b9e1bcc36b84270dc5054e2988870828b13b441b410d824e1ab2075c347069103561e883cf0b61034602c80550919033e14e8010801b14ac00640cb8a620032054c40b09ce18341ff834501d502460cf88eb04ad01c60a1838e80db14cc22480570812113c2cc80fd008a06b41bf83a905960ff2031c44907520e9c1a680a880af14f4204806300ae0f8c2c2405780c6166c02b84490a7a16a4036853701aa0514065834d0b82012c1b4406d80c6166c224853d0b52015c20480150b320b2c161834d00ca032c06780d5085e135c038806c80c714f4204809100c62292048c53d081211242d4805710a2035426c81530b320aac26b83fb019e03442cd829b051e00540328887091a0154086858502ee214c036837d095a024410784690446076a036c4c300da22920a9c3e50b09015e204853d0892011406583a9069a015c054c5990b360da2052c0a9014a1f4a095c5b90de216da056c4a90021001e04c8007053100562ce8819034202b42cd8661002a136c3c440158b660052056c05d0caa02b41f3833082470c642dd4119881a126c0548422820312b42ff40038612046400181f08163141c104850280af015c20383e1025502b632e83af0629023e1908156810712ec1cd40758456102443f403d90722222001c3090232170c247867d010608a411283af0006023c0ec800991121a6a001c03d03f20c2408c85c30cfa123c04182190012000c28f8459067601d408080410bf606c40b487b103060aba01ec3090232170c33e848f010608941d782290812)) (q (ReplayFast.packedGroup 6 0xc635280a7102e1b04018869904da0a02018c8170d8200dc34882830d4a00d401880850d6a14940d78169014d00de04c886b0d7100ce0198037084a124c24a810d0d8902ce2dc85b711b2020a055c5a30d49029e2d186948133205c36080a70a2e0262053c037006a0c4c04cc6b5010b167c352407783be075c05080ef0776016a01dc485107d0096033805a803b14ec1cb401b870e0042009c7f1002d0036265858a800f001c00680770f86004c41287228027001c03b801b002618ea00dc00700ee2342009c007001a08ac00e80770f86006c0aa82310472009413f88e90e12004c09682e7011e106421b80cb02a2079c3d280e901550096003800d004a18c43db4025800e0034167801b02be01dc118823f01320214115801d02aa05ac0b180ab004a1c241528435011e06ec173812d02f209343a540258462055403b80070036003400e8163059e08fc04c808502d602ac0af87c302761dfc11581a90d8a009406480470f1e07040de829102f21d2c128824d0076029c178879b01b210cc05985b1028612b433c4099859e08c400e8007001a01dc3e1801b02aa0ad419582e70386054410381e7086a1c24425878f013202ac09d80c681a70d5420e40c782860b9c21a822b004a057c3bf8047038206f4148874b05e600ec3cd84330c6a02ce0bc86c50a46094405180b30f7a06440ca88a1085d02ce12d8312815706a436280250a2a032c29d85410a621e943db80c70efd026611f84350e121e3c4258093045606a43628025067e0cf4148874b01321e94059877f0156145429d85310f6e031e3de839103020d643ed40ab816608ac055803b0f3502ce03a8051011102ae21980ab00ea01440c540ab8f8602ac028887081571dfc219841d0b3e0d543db8523016a0d7204cc22b019611ec044803b0f36128421984d28113110c0c5403b8e1202ac0af8047037a05e4128401d800e003403b82cf046218ec468822b003a08fc16681050e1205c415a401d800e003403b863b045623443e1823904fe23a4384801305ce04b421b808f01ca032c3d2400d80ee001c31d801b004a057c003807704720ab400e85c311a2052404c872104560a940cb866705ce22d420c843702a2079c00687b502da14ec308808f03760a8403f8137011200ec07487a30f1a11ec34d403b8292065c11582a50a7606ec047807f026e047405981c10cce00ec076811501a6114c24484d281131b0408180e301ca012c2d087a309fa0d0c1b1847b1101003603b81490e42065c1738437054a08ac333801b04720ab404480c70206039417187a303fa00342c3408985ce10640e1843700ee006c0af822b0462022407485970f46137400687bf086215540dd807f03fa04c2063c01b00ee0524390819705ce10640f38151086e001c3608155059e08c415680c701b6047409b80d90b6211c434d878c81b3159c06c40db82921c840cb8215054a08ac360807f0646023c09f8253001a06dc1c880dd0c1e165c22382ba818f01dc39082a50036057c11586c102aa0b3c1188605037601a43be8515001a1eec3d1839101ce041c1ac80d90b61026603b801b0b86026200ec0771186170c00e807700360266409878c803b01dc2e18707018e026411c82ad0e4200743a4826501b50076148801c81b7170c03b8707059e08c442586370d82031c262801b004a05543a4866505ea10640a881e701b616c407084e708f217ac1ff845702da137c2cb40e1859e08c403b801b018e170c383863710961e343a4866505ea10640a881e701b616c407084750f4603e4305865101d903e636080250bd60ffc0b684df0b2e092c20784a10f31036e390855d10e10366012840b09ce036430683ff0b2e104407640c78b86145400d802500ee055416782310d821c1c00687a3018e1c8429d85410a621ed43be87bb02d6058c0c084db0b2e0d6420986bf0c42139c0e684770bcd031e03b801b001a1e8c0aa82cf046205a413d87b50c6e212c29c852b01b61df43dd84750b620f341e580c706ea12742bf83ee818f01dc00d800d04620b3c0b487b50f46055413d86371096036c23a85b10ac6059401286c102c214ac3dd818107fe18840e680e70bb214e43be80410a2a1b440be8183083208040d84099803601dc16783e90132170c06385b102661e8c006c00d019603e43da413380ee1b0400d802502aa0b3c118847708ea041c15a832b03ce1b1a083c47508ee01dc360801b02aa08c422b80e901b61c8429d85310f6a1eec0b5846481b71b0401281690ce21ed429581810f75031e20180990b8601dc36083e90b56031c3d1810701ca036c2b388430f69041e00d802502aa0b3c11882b5065616d417c82f702a208b422d40db803607a42ae80770d8200940aa86c702ee15ac0b4858b04561c82063c55d001a1fe400140998b8601dc3c68077003608c4201815f01321c840b487b5018e128c25487a30b0a1e64206818d02ad031e20180c70b0e13f411483611112069c02d4099880608ac2c6401b800e01dc167823104720ab42fc824304be024c31d88d1020e006c04c870704ca09ec3a4878d0e4208ac29d801d0b0e1fec20180c78aea012c44481a68133006c003807704620b3c2fc82430126041c468863b04be052404c872101ae098c3a483b5017200443c68403088e20f4090802907f60d7c29c83a28133) (ReplayFast.packedGroup 6 0x135202fc2fb00bd060613280b882ff04a430b4069908203b201bc22b006e01a20bac17502f602c20bec22f073a189c085417b8b3e00fa0bbc27b017105d627584508197032c053412381ca048c08b886b022904c60ba813101c90136271857b009905d6213872d0b9e03920b8c0db061a088412f885b03c503fe11c800701fd04ce00a87290236017409940178c72005a0b7c453098500ce236803282db11ac0194165890200ca07ac0f5006503ee07d803282c3129c019415d894600ca0adc4a10065055e23e803282ab11ec0194151878600ca052c3c50065008e1de8032803f008c00f406184f20182000c0010149053e183841e80ef04b403b40e98a5e03a205bc443016d02ee22380ba80b3016410e414d8726073a093c025024d05160f680b08283075404540ff81fe0e7209fc2c9011504f61d080ec8273106c01f413591d2020a024c049022904ce003874c81ef119c01940bd81ee0c6c0c980bc8263174439440bd817a0a5c12c400b8016206a097c00b03d5036e00580da8253002c416412780160e0a091c00b04c1048600588d0823b002c461411b801618ea08bc00b04e904560058720821f002c3b7410d80161efa085c00b0e91040e00585a481f3002c3be40ed80161e62072c00b0e6502e600587068163002c3da407f80161512029c355111900de0de82a5008d0096012803700160c943b3402580160094093803300fe1dbc3da8173004e02c43cc87bb081a136c040805280ff002c01b8767010201fa051c3a105920c9c1f681ec80ff01fc01b831f016200dc0138173004a049c01980d307420b2405181ec8163009c01b85b706d60b84106407f80161d9c01bc5b900ba002c01b8427025e085c03f81d50f7501fe09385b7026e0ebc03f82130a26156c1a883a4806f002c330812f004a049c0198663062e02c401b40b38ba21da2058c4270cc60c5c20a84270cc20244012812f084e049c019840d013e08dc2e883290ed1028e11b80b0806f00dc3cc80b10f69027e2e88738812317443b1405380161b6201fc00b0f1900e600587990e660fb43da4025804a16e42b983f6804b16dc012856d0aa60fe410681370b7100962b680b2803303243144017804a155200ac7670017002c198859d0b36001c3954013824e00ca005c82b002602e41178019002a005c2cd800b057623542cb4015802a166400c859b0f121c543c3851b01f220a400a8019002e004c05c859b0f161e240298714802b166c33f80150cfe1d843c280f90b9a20a200cc59b034200e400c83330ee619fc38a859d0e56005c3c588190a4e125a00cc59d002602e400582bb002e1e2c3958599080a1e1a00bc599007e166c00b867f0029005e01f859b0016004c00b87890a5a09cc28480910a15005e01f859b002a00fc2cd87870e2a004c27f80b90b3a005c39580190ee61bfc020829e812303b4443855a807f166c01f808104d100fe2cd826a8027166c005803301221674415871510320714009803f0ec20a54040871d05de20a40bc80a3013e1a243c0409f813e0ccc37f877304f6010429381ae807f189c2e38828802700fc048800b0026040a048c67f007f00fc135408390521f0a019c0e501220512013c027101e020a013c0270065041e0fb858c81230394083817e80ef0a4c048401d84560072012c55303ba075c03b8011076e0a8c012410781ca1e8c21385c30f4901ae180806a81fb0c6c07b40e38456199a06ec51d0c8d034e05c83270e9102c626d88408157136c18980b1015503461ab84ee8173166c39e40ad81a60912045c7bb0b361e22036c32f00cb01442c54063845619d201fc59b002b005401cc14f10510066226806500520aa401c814901ba018c09a803f003202b2031c0df09a6135c06881170905015e0a080b901b900fe22681ab02920aa406e803f00ae04a409a833f0b06048202bc2a90292038c045403f889a052415480dd007201bc201808b024213641fc83fb007e045c1a9861b08c500660a480bd044a199c19f814d022a0694109815d0032042a00bc53d0812015c1908063008a005c21f40638a7a102403683eb01fa0fec087401780c60f8c2e04013852a0bfc009825704aa0b7400b84690622068a081c29505fe004c12b825505b60b7400b82c504220ec207cc65d05a6020c091406d864201b2050c0a1058103b6108815a81a7024c06940e987020f62073c169045e098c11e40718b16100c20380710021004e14a82ef05fe004c45540e58b361e0a055c0ab02720622071c3b50021038604e811a81b709c439082bd0e9102a64278338803f007c0aa80a8814b007c0aa80a4817f007c0aa80be81b3007c0aa849e8197007c20940c9803e0ffa062c01f0b4102ae00f81550a01017e0aa801f00bd013e0aa804e814f0554273409982aa172a02bc26f089e015a042c0c5100e1c6a01bc69f0eb900d62a083a280670b4c01b4031829211fa00fc0ab0062007c40b86c101321ae434a827d04ce1a4434c8535049100c6018801f0d5202640f086b8806300c401986b08063021401886910d4a00d40534031803e00c409d86a0803f1a9405380310d42026435c80c90d22007c064869101321ae440b86c104ce21ac34c40c9902e1b0413e86a30a521a942cf8832803f001c34e801f0501031e25481b4806f0bac00840358d6a205c36085251065))) (q (q (ReplayFast.packedGroup 6 0x4c42087928047009c010c0010b861eda001c0f5000602d4019401f82aa10cc01e815b09a6133c34d8847028e100c196836700561072000c019000204fc00f81310002006401083f30462005426d80130b2e1034013813c8043005400980270c4e028a00fc0010241000e07a82b102ca15bc08e400180320004098801f0006198409880130042189c26d80230b2e10340484023845e027a010c0070829000e0008103003204c4013802302760094001801f09b6145c00984c5000e00840c3888d00c2165c20687970eea1d4c026800f0e0101860b1816b004a000c009822f046a08ec2d880d508ee026406280d10e9e189c39d4023804a000c00f84db0026001c10d870f004e189c38b80e30e19007e0a080250c9a004c0038759004e189c3ca80e30e89000608d801f020608ac00085c30e6a01840aa800700461d7a030c5c30e6a0184000801f020608ac003875f001e1c2403e879b009f014c027407d89b6145c0d4840d0b2e21341bc8119045e02ac1bb808680d3162c03884070a09008e07d80f502da00cc3f4815d0046033a030c0190b861ef2029c4330be6121c0a382dd02e2134a027c85d00e1000600c81030002013c0aa815b007a211c03e404f820600642e187bd0f821cd4001864d003e1a2c26280070ebe003c3848087009b145c0c3816301e615841ac804d046a08ec02784770b6101363f78637019500d6219814f0301000600c85c30f7a1f0439a80030c9a007c081879b006a040c3cd87bd0a2e1f0439a80030c9a131400381870ebe057c0b1813b0efe03741bb80d1009a15f418981790002003e03180af109d00063cd822b0e12003c0008291084a111409280d8806b145c0d4840d01e6165c030822f04661d2c17f84350e120464055836d06ee1dfc221840900ea00d42ae8052807b10cc08f401f8032040c01e80430b861c8c0b487bd0236001c10d8167104e1d7c2ae85ab0b5a159c042823d0c1216541178233046a1d2c00f80bf012e1244384828d005201a2042c155010a03ec03f84a4810b055407d8847011205741058010807b010c2e18134806f054444a8409007a054200cc019028a170c2e8814d0f6d006601b8019004a048200cc037024e00dc012811b020603a404285c30e6a1c8c3bf80070ebe13e444480930f36031c21981690b861a2c08d832510ce0254270814b058e0b5405280190e1102560b4885909e616b40564093804a170c3af84f9111205a4345811b064a219c04a859309c2052c12082d50b5a024c00c84f50e120d5422040958b861d7c0b4811b10b213cc1ac855d0b5616b42b480a10aa608f4122840d075608cc11a845f020a007a00cc041012a00640f74037806e04c405380150102001c1f940a7806e029c298812a814f00dc098805d000e060c436870e806f048408d85c30e6a04d401b8523010f04ec3bf4037826a04ec3bf886b0e9608bc29887c109ba1a2c2cb856106ba21dc1ac80eb02be058c01b8179049a09441738087086a0324053870881d314bc20480e902ae041c4444183804a01743ad4181863610aa050c55d0142000a0bec4cf0d36134c1c48407028e0d9441d841c814b05241a780a482e313dc18d41578a5e03a4204881d111104ce2018147026503a6297844300620ff402280e90cde08940084079825201e42cb40fd82920ed407e4079846205f2027c04f013218cc062807906ae0dc41ca41138262044c11886270ead03d607a85f3002d029e31b80a682a310e420484d109b2082c18d414d884e1da209cc15b085904de0ad87d482670b7409941358f6e1c8c43687c0801b003419e413380d60cf207bc6ff04fe1caa03ec07d01ed04be1438048822f21ac30a40bd821e09dc08b80b9017a0452017c02f017a185208fc15b085503460a680d0823b008c00b8032805f04cc142802e821309e409940e3845e210206dc00b0dd6022a046c08d083902be0a48447007501a617f81490802111c41e803b045204241ed406189ba08e41df8840801f06e40dd8541008d0026007800900260482007c061025e097c06d817101c60524004843501ca04740ab88b5030601aa004c061023e0e7409780db02e2002400780e5045e02bc034822b026a022c2988121086a023c035413580c205ec030800f015e00e208fc061031901a601288710a7604a403440af825e009c057411d909e062a069c18d073902be03080e5031604d406d812f045600240b8811d086a0c04038402d815e00b205ac15100d5029621e80b48143217431c855302a20294011806b0022213c05040b58636047a030c061001d0026007800900c3099c43940438b861cd2004c12f01a6003c072822f030204bc06d817104be034c1158043086a199c030813900a20524223803b0012016c2bb884f026e02742138323083a084c05a41818242004c0128129004e01a2021c0430a82080c0fd81c082e3003c0f1818101c9034e2cf813880c3089c0fe8674801f003c08581e301b604bc12f822b0cce034a007c10b0e4a036c0c985310e8a06543a08061001e170c09a406d8b86042a007c1e3025e05240b883af001e100c03684d48327036c097822b02161c940ca874100c2023c0358192832b173c0854193800e1cda0c8c23904fa01220c6c00701c9062e003839c83131fac07c41618a1e03e207dc0fb02c205b20c1c40302ba) (ReplayFast.packedGroup 5 0x2c404585190a3603e408a813b0235001609d81148007046c0008083002603940818003000a0034076840d00460e7400b810b003603a401480270292008402a822900b201c42f9817e804f03b420684990c0e02e2010c889029202bc427805b017622dc070401b845e0e7402681291081005e000808300060014011839d001a004c07280b1020621ac17f811501d203e401280b90082008432280170cd2077420b80270be615bc2a883db00ce03bc00d8352804f05a403482190365008601080b0802f13e444480170be615bc0a383db09a61364077840302dd005e17f8069002e0f6c16083370075009617f8149015e0a4c290400d8026000407280b10206008c1ce800b022a0034010c4970219003621980c700d6014c006885d06360082005c103018e01ac219886b001e002c010842d1112030c102400b8a6208ac0cd831a800b000407280b1000a043401580010106022c0018013001603b424c840d0a1e0092005c00101060014005810d02ea02c404584db0006004c07280cd0206008c1ce8019021608bc01384711112079407984c70a9616c41d682d7013216240e5824d05fa017a013c103002610cc0c2806b0026040c219800f0276011c00c822b00420c6c01884d9004e00b41ea857707c60234078402d8206213c19a83e3005a02341624031880e0562013c433004222f418d4021830a134c26781470286101c008884f00e5006601a82ff00420e140c74005800202c404580830006004c0728103000a045400c80ed081a190c1ce868d02160bfc018802703ea0032018c18901d9009e221840901120ff40188847028e01140b783fb0be601ec0194019886600641ce8053006e01fc2528143095a0c0c00684d2803310cc08a80b101160b3c073821b0216157408084a5006e01fa002c0010116020c00180130456001407684990032009c2f9814705ba0d04148803900d9001611580130206013c00c4003800203940588003021a0014015801f8002004c081815501ca08ac2988007073a03ec25283df0b1a15dc20181f300d6218400840058002000c0ba80e50162022c01e80030002002c009801f0002022c076812900260014012c13b01f1007e0818025003d0136115853102a6163409985f2807b086c08a400d911208a416d800c804f0004076840d004e004a019c847081202240188693028e011405b83f0804f01d40b040038002004c072810302aa000c0c54025820610cc0aa815b026e047c0be8138802700040728121004a0054009802701da103403c402b892e0452011c001031900861cf814f018100660698001800202cc0008021004a006432681130046)) (q (ReplayFast.packedGroup 4 0x15c04e801100b6100c114883909b201443334005802a000400481730241000e0008009000604c431380050212062a002c001001205cc001c0010012097c090800b01ca005c05c827b04ee0454087822b0006007429d85870222023c09640038242002c0728001002e02e413b810f04f6045400180ed010602c400280f901b6000412f800904560394003839d05fe004c2b78068800b039400080b904ee043c13d8004802f046c00b800b02f5005e090800b01ca00040048103004a062a005c0430242000413f81910212002c2e1870880270bfc054400b84560004004843500c60524096808f080614ec081844700ca1362001c0010012048400180e5017a05ec072800104be002407e80b904f6002c08a40038086000412f81210006002407e80130b3e03da009c0010242000c004825f01fa04bc005c103003203fa001c02f001100060058001000600362e88760800300040bd8013084e0032009c00d02620204003831e801f21ac0a48293076a003c0378076801f14ac008850b0dc2100c0ce83870b0a118c025809b01ad0036001803f00061fd2005c03f0007167c000c0010006004c011805d0739000e00180010106004c0588103001a046c00b886b0216008c1ce804d001e002c013801e802f0454074852701f1003600180010026) (ReplayFast.packedGroup 2 0x3000200fa001c0070002000c2138004800f000400640058b9e1e12001c7f50003168c0008003000a048c00080050012045c001400580060004004886b00920014143817701c90016000800900060014435825f001e052408183b501d2111c057802901be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h42 h44 h58 h59 h61 h62 h64 h119 h120 h122 h126 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1113 7),(R u120 Z2043 120),Z3424⟩,⟨(R u71 (R u70 Z345 70) 71),Z1392,Z2360,Z3928⟩,⟨(R Z628 u69 69),Z1562,Z2610,Z4022⟩,⟨Z905,Z1778,(R u120 Z2897 120),(R Z4113 u42 42)⟩⟩,⟨⟨(R u6 (R u1 Z36 1) 6),Z1194,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3521⟩,⟨Z472,Z1414,Z2409,Z3953⟩,⟨(R u7 Z701 7),Z1585,Z2657,Z4045⟩,⟨Z945,Z1841,(R u122 (R u121 Z2981 121) 122),Z4135⟩⟩,⟨⟨Z161,(R (R Z1293 u58 58) u154 154),Z2259,Z3866⟩,⟨Z519,(R (R Z1477 u89 89) u125 125),Z2433,Z3973⟩,⟨Z772,(R Z1639 u128 128),(R u120 Z2692 120),Z4069⟩,⟨Z1003,Z1890,(R (R (R Z3263 u119 119) u123 123) u125 125),Z4161⟩⟩,⟨⟨(R u71 Z301 71),Z1376,Z2304,Z3911⟩,⟨Z580,Z1519,(R u57 Z2497 57),Z3998⟩,⟨Z847,Z1736,Z2760,(R Z4091 u42 42)⟩,⟨(R Z1051 u69 69),(R u70 Z1949 70),Z3324,(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1129 7),(R u120 Z2054 120),Z3443⟩,⟨(R u1 Z386 1),Z1400,Z2377,Z3934⟩,⟨(R u70 Z664 70),Z1566,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4031⟩,⟨Z919,Z1786,(R u120 (R Z2908 u119 119) 120),(R Z4117 u42 42)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z1204 120),Z2214,Z3547⟩,⟨Z481,Z1420,Z2413,Z3959⟩,⟨(R u71 Z720 71),Z1595,Z2667,Z4050⟩,⟨Z951,Z1851,(R (R Z3103 u123 123) u128 128),Z4141⟩⟩,⟨⟨Z190,Z1334,Z2266,Z3897⟩,⟨Z527,Z1482,Z2470,Z3980⟩,⟨Z784,(R u1 Z1650 1),Z2710,Z4074⟩,⟨Z1022,(R Z1901 u69 69),(R u64 Z3270 64),Z1022⟩⟩,⟨⟨(R u71 Z309 71),Z1380,(R Z2324 u105 105),Z3915⟩,⟨Z599,Z1535,(R u57 Z2505 57),Z4002⟩,⟨Z860,Z1744,(R u62 Z2771 62),Z4095⟩,⟨(R u6 Z1076 6),Z1958,Z3373,(R u6 Z1076 6)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1148 71),(R u57 Z2081 57),Z3488⟩,⟨(R (R Z417 u89 89) u105 105),Z1406,Z2382,Z3945⟩,⟨(R u70 Z673 70),Z1571,(R (R Z2645 u119 119) u123 123),Z4035⟩,⟨Z928,Z1798,(R u57 Z2926 57),Z4124⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1223 57),(R (R Z2222 u105 105) u123 123),Z3670⟩,⟨Z493,Z1445,Z2418,Z3963⟩,⟨(R u71 Z727 71),Z1618,(R u120 Z2680 120),Z4058⟩,⟨(R Z976 u148 148),Z1869,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),Z4147⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1346 u59 59) u155 155),Z2271,Z3901⟩,⟨Z567,(R u62 Z1491 62),Z2483,Z3984⟩,⟨(R u1 Z798 1),(R u65 Z1679 65),Z2736,(R Z4079 u42 42)⟩,⟨Z1034,(R u6 Z1924 6),(R u64 (R u62 Z3277 62) 64),Z1034⟩⟩,⟨⟨(R u71 Z313 71),Z1384,Z2329,Z3920⟩,⟨Z610,Z1545,(R (R Z2563 u58 58) u178 178),Z4010⟩,⟨Z882,Z1749,(R u120 Z2783 120),Z4101⟩,⟨(R u70 Z1091 70),(R u71 Z1988 71),Z3380,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1163,(R u122 Z2160 122),Z3501⟩,⟨(R Z443 u42 42),Z1410,Z2394,Z3949⟩,⟨(R u70 Z679 70),Z1576,Z2650,Z4040⟩,⟨Z935,(R (R Z1825 u44 44) u164 164),(R u122 (R u121 Z2974 121) 122),Z4129⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1269,Z2254,Z3757⟩,⟨Z506,(R (R Z1454 u61 61) u157 157),Z2424,Z3967⟩,⟨Z735,(R Z1635 u128 128),(R u120 Z2685 120),Z4064⟩,⟨Z998,Z1883,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128),Z4153⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1372 u89 89) u123 123),(R (R Z2297 u61 61) u173 173),Z3907⟩,⟨Z575,Z1508,(R Z2487 u128 128),Z3990⟩,⟨(R u65 Z824 65),Z1705,(R (R Z2751 u113 113) u125 125),Z4084⟩,⟨Z1041,(R u70 Z1941 70),Z3319,Z1041⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1388,(R Z2351 u42 42),Z3924⟩,⟨Z619,Z1550,Z2583,Z4016⟩,⟨Z898,Z1763,Z2817,Z4107⟩,⟨(R u70 Z1100 70),(R u71 Z1999 71),Z3390,(R u70 Z1100 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1116 7),(R u120 Z2045 120),Z3425⟩,⟨(R u1 Z370 1),Z1393,Z2362,Z3929⟩,⟨Z633,Z1563,(R (R Z2615 u59 59) u179 179),Z4025⟩,⟨Z907,Z1780,(R u120 Z2904 120),(R Z4114 u42 42)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z1196 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3522⟩,⟨Z474,Z1417,Z2410,Z3955⟩,⟨(R u7 Z704 7),Z1586,Z2661,Z4047⟩,⟨Z947,Z1846,(R u122 (R u121 Z2982 121) 122),Z4137⟩⟩,⟨⟨Z187,(R (R Z1294 u58 58) u154 154),Z2260,Z3868⟩,⟨Z521,(R (R Z1479 u89 89) u125 125),Z2434,Z3974⟩,⟨Z775,Z1640,Z2693,Z4070⟩,⟨Z1004,Z1892,(R u64 (R u62 Z3265 62) 64),Z4166⟩⟩,⟨⟨(R u71 Z302 71),Z1377,Z2306,Z3912⟩,⟨Z586,(R Z1532 u126 126),(R u57 Z2499 57),Z3999⟩,⟨Z854,Z1741,(R u62 Z2761 62),Z4092⟩,⟨(R Z1053 u69 69),(R u70 Z1950 70),Z3327,(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1139 71),Z2059,Z3445⟩,⟨(R u65 Z396 65),Z1402,(R Z2379 u126 126),Z3937⟩,⟨(R u70 Z667 70),Z1567,(R (R (R Z2642 u113 113) u119 119) u123 123),Z4032⟩,⟨Z924,Z1789,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z4118 u42 42)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z1207 120),(R (R Z2217 u105 105) u123 123),Z3582⟩,⟨Z484,Z1421,Z2414,Z3960⟩,⟨(R u71 Z721 71),Z1601,(R u120 Z2674 120),(R Z4052 u42 42)⟩,⟨Z958,Z1852,(R u64 (R u62 Z3172 62) 64),Z4142⟩⟩,⟨⟨(R u6 Z258 6),Z1336,Z2267,Z3898⟩,⟨Z533,(R u62 Z1485 62),Z2476,Z3981⟩,⟨Z786,(R u1 Z1658 1),(R (R Z2721 u61 61) u181 181),Z4076⟩,⟨(R Z1025 u5 5),(R u6 Z1915 6),(R u64 Z3271 64),(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 Z310 71),Z1381,(R (R Z2325 u105 105) u125 125),(R Z3917 u42 42)⟩,⟨(R Z601 u5 5),Z1538,Z2541,Z4004⟩,⟨Z863,Z1745,(R Z2776 u56 56),Z4096⟩,⟨(R u6 Z1077 6),(R u7 Z1965 7),Z3375,(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1150 71),(R u57 Z2083 57),Z3491⟩,⟨Z421,Z1407,Z2383,Z3946⟩,⟨(R u70 Z674 70),Z1572,(R (R (R Z2646 u113 113) u119 119) u123 123),Z4036⟩,⟨Z929,Z1799,(R u57 Z2927 57),Z4125⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1225 57),Z2250,Z3696⟩,⟨Z500,(R (R Z1450 u61 61) u157 157),Z2420,Z3964⟩,⟨(R u71 Z729 71),Z1621,Z2681,Z4060⟩,⟨(R Z977 u148 148),(R Z1875 u5 5),Z3211,Z4148⟩⟩,⟨⟨(R u70 Z273 70),Z1365,Z2276,Z3902⟩,⟨Z568,(R u62 Z1494 62),(R Z2484 u128 128),Z3986⟩,⟨(R u1 Z802 1),(R (R Z1687 u105 105) u113 113),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4080⟩,⟨Z1035,(R u70 Z1935 70),(R u64 (R u62 Z3280 62) 64),Z1035⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1385,(R u62 Z2332 62),Z3921⟩,⟨Z612,Z1546,(R (R Z2565 u58 58) u178 178),Z4013⟩,⟨Z886,Z1751,(R u120 Z2791 120),(R Z4102 u42 42)⟩,⟨(R u70 Z1093 70),(R u71 Z1991 71),Z3382,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1187 u56 56),(R u122 Z2163 122),Z3503⟩,⟨Z448,Z1411,Z2395,Z3950⟩,⟨Z682,Z1578,Z2651,Z4041⟩,⟨Z937,Z1828,(R u122 (R u121 Z2975 121) 122),Z4131⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1274,Z2255,Z3817⟩,⟨Z507,Z1462,Z2425,Z3968⟩,⟨Z739,(R Z1636 u128 128),(R u120 Z2686 120),Z4065⟩,⟨Z999,Z1884,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4155⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1373 u123 123),(R (R Z2299 u61 61) u173 173),Z3908⟩,⟨Z576,Z1509,(R u57 Z2490 57),(R Z3993 u42 42)⟩,⟨(R u65 Z830 65),Z1721,(R (R (R Z2752 u113 113) u119 119) u125 125),Z4085⟩,⟨Z1043,(R u70 Z1944 70),Z3320,Z1043⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1389,Z2356,Z3925⟩,⟨Z622,Z1552,(R u122 Z2585 122),Z4017⟩,⟨Z900,Z1772,Z2818,Z4108⟩,⟨(R u70 Z1102 70),(R u71 Z2002 71),Z3413,(R u70 Z1102 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u7 Z1122 7),Z2048,Z3427⟩,⟨(R u1 Z373 1),Z1394,Z2366,Z3930⟩,⟨(R u6 Z638 6),Z1564,(R (R Z2616 u59 59) u179 179),Z4027⟩,⟨Z913,Z1783,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z4115 u42 42)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z1198 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3524⟩,⟨Z478,Z1418,Z2411,(R Z3957 u42 42)⟩,⟨(R u7 Z706 7),Z1587,Z2662,Z4048⟩,⟨Z949,Z1847,(R (R u122 Z2998 122) u126 126),Z4139⟩⟩,⟨⟨Z188,(R (R Z1295 u58 58) u154 154),Z2261,Z3895⟩,⟨Z522,(R (R Z1480 u89 89) u125 125),Z2435,Z3977⟩,⟨Z778,(R u1 Z1647 1),Z2697,Z4071⟩,⟨Z1013,Z1895,(R u64 (R u62 Z3267 62) 64),Z1013⟩⟩,⟨⟨(R u71 Z303 71),Z1378,Z2317,Z3913⟩,⟨Z590,(R Z1533 u126 126),(R u57 Z2502 57),Z4000⟩,⟨Z856,Z1742,(R u62 Z2762 62),Z4093⟩,⟨Z1057,(R u70 Z1951 70),Z3328,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1142 71),(R u57 Z2076 57),Z3446⟩,⟨(R u65 Z399 65),Z1403,(R Z2380 u126 126),Z3938⟩,⟨(R u70 Z668 70),Z1569,(R (R Z2643 u113 113) u119 119),Z4033⟩,⟨Z925,Z1794,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z4120 u42 42)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1210,(R (R Z2219 u105 105) u123 123),Z3613⟩,⟨Z486,Z1428,Z2415,Z3961⟩,⟨(R u71 Z723 71),(R u64 Z1607 64),(R u120 Z2678 120),Z4055⟩,⟨(R Z972 u148 148),Z1860,(R u64 (R u62 Z3173 62) 64),Z4144⟩⟩,⟨⟨(R u6 Z259 6),(R (R Z1344 u59 59) u155 155),Z2268,Z3899⟩,⟨(R (R Z553 u44 44) u140 140),Z1487,Z2479,Z3982⟩,⟨Z787,(R u65 Z1670 65),(R (R Z2722 u61 61) u181 181),Z4077⟩,⟨(R Z1027 u5 5),(R u6 Z1921 6),(R u64 Z3274 64),(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 Z311 71),Z1382,(R (R Z2327 u105 105) u125 125),(R Z3918 u42 42)⟩,⟨(R Z602 u5 5),Z1539,Z2548,Z4005⟩,⟨Z868,Z1746,(R u120 Z2780 120),Z4097⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),Z3376,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1153 71),(R u122 Z2155 122),Z3498⟩,⟨Z424,Z1408,Z2388,Z3947⟩,⟨(R u70 Z676 70),Z1573,Z2647,(R Z4037 u42 42)⟩,⟨Z931,(R (R Z1820 u44 44) u164 164),(R u57 Z2928 57),Z4126⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1226 57),Z2251,Z3746⟩,⟨Z503,(R (R Z1451 u61 61) u157 157),Z2421,Z3965⟩,⟨(R u71 Z730 71),Z1625,Z2683,Z4062⟩,⟨Z986,Z1880,(R u64 Z3221 64),Z4150⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1370 u89 89) u123 123),Z2281,Z3905⟩,⟨Z570,(R u62 Z1499 62),(R Z2485 u128 128),Z3988⟩,⟨(R u1 Z804 1),Z1693,(R (R (R Z2748 u113 113) u119 119) u125 125),Z4082⟩,⟨Z1037,(R u70 Z1938 70),Z3317,Z1037⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1386,(R u62 Z2337 62),Z3922⟩,⟨Z616,Z1547,(R (R Z2567 u58 58) u178 178),Z4014⟩,⟨Z896,Z1752,(R u120 Z2792 120),Z4103⟩,⟨(R u70 Z1097 70),(R u71 Z1993 71),Z3384,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1191,(R Z2165 u105 105),Z3517⟩,⟨Z460,Z1412,Z2396,Z3951⟩,⟨Z686,Z1579,Z2655,Z4042⟩,⟨Z939,Z1837,(R u122 (R u121 Z2976 121) 122),Z4132⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1291 u58 58) u154 154),Z2256,Z3823⟩,⟨Z510,Z1468,Z2427,Z3969⟩,⟨Z758,(R Z1637 u128 128),(R u120 Z2690 120),(R Z4066 u42 42)⟩,⟨Z1000,Z1886,(R (R (R Z3261 u119 119) u125 125) u128 128),Z4157⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1374 u89 89) u123 123),(R (R Z2300 u61 61) u173 173),Z3909⟩,⟨Z578,Z1510,(R u57 Z2493 57),(R Z3994 u42 42)⟩,⟨(R (R Z840 u89 89) u113 113),Z1730,Z2753,Z4087⟩,⟨Z1045,(R u70 Z1946 70),Z3321,Z1045⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1390,Z2357,Z3926⟩,⟨Z625,Z1553,(R Z2590 u113 113),Z4018⟩,⟨Z902,Z1774,Z2819,Z4110⟩,⟨(R u70 Z1103 70),(R Z2005 u119 119),Z3415,(R u70 Z1103 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1124 7),(R u120 Z2051 120),Z3441⟩,⟨(R u1 Z383 1),Z1395,Z2368,Z3933⟩,⟨(R u70 Z661 70),Z1565,(R (R Z2618 u59 59) u179 179),Z4029⟩,⟨Z916,Z1784,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z4116 u42 42)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1200,(R (R Z2196 u59 59) u171 171),Z3545⟩,⟨Z480,Z1419,Z2412,(R Z3958 u42 42)⟩,⟨(R u71 Z714 71),Z1590,Z2663,Z4049⟩,⟨Z950,Z1850,Z3052,Z4140⟩⟩,⟨⟨Z189,Z1322,Z2262,Z3896⟩,⟨Z526,Z1481,Z2466,Z3978⟩,⟨Z781,(R u1 Z1649 1),Z2700,Z4072⟩,⟨Z1019,(R Z1900 u69 69),(R u64 (R u62 Z3268 62) 64),Z1019⟩⟩,⟨⟨(R u71 Z308 71),Z1379,(R (R Z2323 u105 105) u125 125),Z3914⟩,⟨Z596,Z1534,(R u57 Z2503 57),Z4001⟩,⟨Z858,Z1743,(R u62 Z2770 62),Z4094⟩,⟨(R u6 Z1063 6),Z1952,Z3372,(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1144 71),(R u57 Z2078 57),Z3469⟩,⟨(R u65 Z405 65),Z1405,(R Z2381 u126 126),Z3939⟩,⟨(R u70 Z670 70),Z1570,(R (R Z2644 u113 113) u123 123),Z4034⟩,⟨Z926,Z1795,(R (R u120 Z2911 120) u128 128),(R Z4122 u42 42)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1220 57),(R (R Z2220 u105 105) u123 123),Z3645⟩,⟨Z490,Z1440,Z2416,Z3962⟩,⟨(R u71 Z726 71),Z1615,(R u120 Z2679 120),Z4056⟩,⟨(R Z975 u148 148),Z1866,(R u62 Z3178 62),Z4146⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1345 u59 59) u155 155),Z2269,Z3900⟩,⟨Z561,(R u62 Z1488 62),(R Z2482 u128 128),Z3983⟩,⟨Z789,(R u65 Z1673 65),(R (R Z2725 u61 61) u181 181),Z4078⟩,⟨Z1032,(R u6 Z1923 6),(R u64 (R u62 Z3276 62) 64),Z1032⟩⟩,⟨⟨(R u71 Z312 71),Z1383,(R (R Z2328 u105 105) u125 125),Z3919⟩,⟨Z609,Z1541,(R (R Z2562 u58 58) u178 178),Z4009⟩,⟨Z872,Z1748,(R u120 Z2782 120),Z4099⟩,⟨(R u70 Z1089 70),(R Z1979 u167 167),Z3378,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1158 u119 119),(R u122 Z2157 122),Z3500⟩,⟨Z433,Z1409,Z2393,Z3948⟩,⟨(R u70 Z677 70),Z1575,Z2649,Z4038⟩,⟨Z933,(R (R Z1823 u44 44) u164 164),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4127⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1229 57),Z2252,Z3756⟩,⟨Z504,(R (R Z1453 u61 61) u157 157),Z2422,Z3966⟩,⟨(R u71 Z732 71),Z1627,(R u120 Z2684 120),Z4063⟩,⟨Z987,Z1881,(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128),Z4152⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1371 u89 89) u123 123),Z2283,Z3906⟩,⟨Z574,(R u62 Z1500 62),(R Z2486 u128 128),Z3989⟩,⟨(R u65 Z821 65),Z1696,(R (R Z2750 u119 119) u125 125),Z4083⟩,⟨Z1039,(R u70 Z1940 70),Z3318,Z1039⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1387,(R u62 Z2339 62),Z3923⟩,⟨Z618,Z1549,(R u122 Z2581 122),Z4015⟩,⟨Z897,Z1754,(R Z2804 u126 126),Z4106⟩,⟨(R u70 Z1099 70),(R u71 Z1997 71),Z3385,(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1193 120),Z2170,Z3519⟩,⟨Z468,Z1413,Z2406,Z3952⟩,⟨(R u7 Z697 7),Z1581,Z2656,Z4043⟩,⟨Z942,Z1839,(R u122 (R u121 Z2980 121) 122),Z4133⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1292 u58 58) u154 154),Z2257,Z3854⟩,⟨Z516,(R (R Z1476 u89 89) u125 125),Z2430,Z3970⟩,⟨Z763,(R Z1638 u128 128),(R u120 Z2691 120),Z4067⟩,⟨Z1002,Z1889,(R (R (R Z3262 u119 119) u123 123) u128 128),Z4159⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1375,(R (R Z2301 u61 61) u173 173),Z3910⟩,⟨Z579,Z1518,(R u57 Z2496 57),Z3996⟩,⟨Z845,Z1733,(R u62 Z2758 62),Z4089⟩,⟨Z1048,(R u70 Z1947 70),Z3322,Z1048⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1391,Z2359,Z3927⟩,⟨(R Z627 u69 69),Z1561,Z2594,(R Z4021 u42 42)⟩,⟨Z903,Z1775,Z2823,Z4112⟩,⟨Z1105,(R Z2035 u56 56),Z3422,Z1105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
