import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2434438 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138552693194836) (lf 286739) (lf 286739)) (lf 11611234469) (lf 7969930299079227113608) (lf 132506789388457)) (node (lf 810733705035423890) (lf 252230719546621972) (lf 62128917192783) (lf 132507057856721)) (node (lf 12684861589) (lf 33539064504349) (lf 423388948615282714) (lf 3260687)) (node (lf 10773348923201055662114) (lf 7121298999747529801888) (lf 778271) (lf 3285391))) (node (node (lf 630813) (lf 4228243495) (lf 14698537163) (lf 68727060930661)) (node (lf 252215324504653832) (lf 1564839) (lf 1008921229322191048) (lf 2072701)) (node (lf 14966595743) (lf 103916399665325) (lf 53332555816989) (lf 3277089)) (node (lf 25841275035683) (lf 111063963566275) (lf 141302345490649) (lf 138548666662936))) (node (node (lf 1812111379) (lf 35737416605737) (lf 15906480331) (lf 15906676909)) (node (lf 50031738740763) (lf 12416622761) (lf 50583239802948) (lf 901182)) (node (lf 10625756967207516225564) (lf 9298010295745849426076) (lf 123709890978005) (lf 3309881)) (node (lf 128104984289447) (lf 117111747289283) (lf 1594329250314862626) (lf 125356405981236))) (node (node (lf 29139004497941) (lf 132504104607913) (lf 6375989319) (lf 16175194287)) (node (lf 2214830107) (lf 270248416591036442) (lf 6308905030) (lf 3260675)) (node (lf 2885984291) (lf 864796144299262110) (lf 8265136760400524181660) (lf 3342667)) (node (lf 102816082649251) (lf 113812943986883) (lf 130307497435301) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 131956025983066) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 8560262142083443753096) (lf 131957033566376)) (node (lf 1677910035) (lf 101716973625493) (lf 62128917192777) (lf 141303419314385)) (node (lf 1302559) (lf 35738221977645) (lf 122610379350171) (lf 3195157)) (node (lf 99517413499043) (lf 9445602264933327044768) (lf 123160269373598) (lf 3187075))) (node (node (lf 1679517) (lf 12819243183) (lf 5436448843) (lf 68727060930605)) (node (lf 101715631349909) (lf 35737953542185) (lf 6107603027) (lf 8389361724)) (node (lf 12819095703) (lf 139100906021021) (lf 68725718605901) (lf 3309861)) (node (lf 11745435815) (lf 55530505150531) (lf 123709890896033) (lf 116559507521576))) (node (node (lf 5570224147) (lf 11215908654132681343016) (lf 14832738501) (lf 132507057823949)) (node (lf 102815008792731) (lf 12416524441) (lf 50583239688212) (lf 141304224686273)) (node (lf 123708011454623) (lf 4362592303) (lf 121510733455565) (lf 3350935)) (node (lf 6789194545579406164104) (lf 125907840344261) (lf 55531981545509) (lf 105565599039546))) (node (node (lf 10182836931263069331474) (lf 3959857203) (lf 14027448523) (lf 508967238281003088)) (node (lf 4093911069) (lf 103916399583387) (lf 123709622493385) (lf 3178761)) (node (lf 6644129827) (lf 35738356162593) (lf 6510338139) (lf 3178845)) (node (lf 837765199746654370) (lf 1646665) (lf 129757741613220) (lf 138551351017536)))) (node (node (node (node (lf 40134926082057) (lf 131956428636256) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 113813212455107) (lf 15906463915)) (node (lf 10268893331) (lf 101167217803412) (lf 123709085573325) (lf 8892402629997261095088)) (node (lf 2080595991) (lf 68723839311901) (lf 122060556427418) (lf 3211543)) (node (lf 125905692598437) (lf 5033730115) (lf 53332690051153) (lf 102264782405656))) (node (node (lf 647199) (lf 16040452267) (lf 7315529805) (lf 13429734148748914294828)) (node (lf 6789122479188201341064) (lf 3825639465) (lf 680003) (lf 140754468831452)) (node (lf 1318945) (lf 139101174472877) (lf 53332555767837) (lf 3162411)) (node (lf 26940786647049) (lf 55531042054213) (lf 9445746397716005191888) (lf 1376296))) (node (node (lf 10403094675) (lf 97318524526761) (lf 1695823) (lf 139104127590605)) (node (lf 120409073885339) (lf 106115288604825) (lf 121510330671253) (lf 141304157569216)) (node (lf 123708011454617) (lf 11732417495893935505438) (lf 139103053766813) (lf 3260741)) (node (lf 8560118009301034107016) (lf 1026932878649893058) (lf 486445941139456068) (lf 123157785346106))) (node (node (lf 117108257235091) (lf 3959840787) (lf 14966972619) (lf 508966138500743216)) (node (lf 6241624093) (lf 855787295844155546) (lf 123159866671304) (lf 3195149)) (node (lf 93469629776035) (lf 292768064398032928) (lf 794719) (lf 3318163)) (node (lf 7315234859) (lf 468418346611163144) (lf 62129454227497) (lf 1638472)))) (node (node (node (node (lf 110512261243017) (lf 138553766936676) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 13758980291) (lf 130857723052202)) (node (lf 1253401) (lf 1564857) (lf 123709085556937) (lf 811091)) (node (lf 6375858207) (lf 106115557187765) (lf 1810525) (lf 3195163)) (node (lf 1026915284316102818) (lf 6644359235) (lf 53332622835744) (lf 123155503644696))) (node (node (lf 1695919) (lf 1450033) (lf 3984911095072614334532) (lf 16175177933)) (node (lf 7969822190145161576584) (lf 4362543129) (lf 1744981) (lf 139104060407996)) (node (lf 53330676293661) (lf 7084401006900703232156) (lf 68725718556701) (lf 3178801)) (node (lf 3837174995301750308872) (lf 11953940565910847266882) (lf 9445746397715736690848) (lf 105565196386356))) (node (node (lf 29138736029715) (lf 132504104607919) (lf 7449747535) (lf 7584211023)) (node (lf 120409073868947) (lf 34638576115739) (lf 118761551593620) (lf 3187075)) (node (lf 1008911880453079192) (lf 12953575599) (lf 139103322218701) (lf 3227975)) (node (lf 11745468587) (lf 1630279) (lf 486445941139210276) (lf 138550948364346))) (node (node (lf 99516339658901) (lf 29140480991253) (lf 16040845519) (lf 141303419363561)) (node (lf 14832345243) (lf 35738222026805) (lf 1794139) (lf 3326221)) (node (lf 29140078370853) (lf 141300197728441) (lf 6376087583) (lf 3244397)) (node (lf 4094009381) (lf 128107132035269) (lf 7584161865) (lf 123159530176596))))) (node (node (node (node (node (lf 548883) (lf 123159932829786) (lf 548883) (lf 548883)) (lf 12684992683) (lf 8560226109437932765320) (lf 128108474212521)) (node (lf 954848893111279762) (lf 270245118056103956) (lf 53331750395977) (lf 132507057856689)) (node (lf 14832345237) (lf 68723570860085) (lf 414381199000682522) (lf 3293455)) (node (lf 95119098552483) (lf 9445602264933595545776) (lf 123710025195727) (lf 3309935))) (node (node (lf 630829) (lf 7449468967) (lf 14698504387) (lf 62129722662989)) (node (lf 252219172996694024) (lf 1368215) (lf 1080978823360118984) (lf 68726792364093)) (node (lf 10671579287) (lf 103916399665309) (lf 51133398294605) (lf 3293473)) (node (lf 161631296610338) (lf 1613893) (lf 123710025179297) (lf 98967321215016))) (node (node (lf 3422724115) (lf 62125695672361) (lf 14027432133) (lf 16980484301)) (node (lf 10404224882845128286226) (lf 12416622745) (lf 50583239802900) (lf 770110)) (node (lf 106113677910173) (lf 9298023808193998979228) (lf 123709890977997) (lf 3277117)) (node (lf 97318121808009) (lf 125907840311491) (lf 1876069) (lf 1474612))) (node (node (lf 46731190542357) (lf 864788446912544936) (lf 7449731143) (lf 131957436039342)) (node (lf 1946378261) (lf 279255615845777434) (lf 6308904982) (lf 3293443)) (node (lf 6644080675) (lf 1581121) (lf 9298167940976811278492) (lf 3178833)) (node (lf 11745452195) (lf 13423403202) (lf 129757943210180) (lf 125357211287616)))) (node (node (node (node (lf 1597587) (lf 138553095848026) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 1663051) (lf 128108407095464)) (node (lf 2080579607) (lf 103915996881045) (lf 12396644407632502292552) (lf 141303419314353)) (node (lf 2214846487) (lf 35738221977629) (lf 121510733373595) (lf 3227925)) (node (lf 125905692565667) (lf 9445602263833815416992) (lf 123160269275294) (lf 3219847))) (node (node (lf 1679533) (lf 16040468655) (lf 6241755211) (lf 68726792429645)) (node (lf 119307817394325) (lf 35737953542169) (lf 5704933443) (lf 141304224653533)) (node (lf 14966579351) (lf 106115557138605) (lf 68725718605853) (lf 3211559)) (node (lf 11745419427) (lf 55531042021443) (lf 141302345441489) (lf 119858042454056))) (node (node (lf 5570256915) (lf 11216124826914795126824) (lf 15906480325) (lf 132507057823917)) (node (lf 120407194837147) (lf 106115288703145) (lf 121510599237829) (lf 141304224555201)) (node (lf 106113677893785) (lf 4362592287) (lf 139103053766869) (lf 3178821)) (node (lf 8560118009301034123428) (lf 125908377215173) (lf 59930430971973) (lf 109963645616186))) (node (node (lf 10182981046451145187346) (lf 3557187619) (lf 14027448519) (lf 508967238281003056)) (node (lf 6241394717) (lf 105015911211163) (lf 123709622493337) (lf 3211529)) (node (lf 11208532131) (lf 35738221944865) (lf 53332690034767) (lf 3195229)) (node (lf 1417261) (lf 44535120437257) (lf 1062977070777794724) (lf 116561655005256)))) (node (node (node (node (lf 145138219417609) (lf 138553498501216) (lf 145138219417609) (lf 145138219417609)) (lf 8707709976289488486564) (lf 120410416455883) (lf 16040681643)) (node (lf 10671562903) (lf 103366241058964) (lf 123709085573321) (lf 9445818464107209818288)) (node (lf 4228112411) (lf 68723570810925) (lf 999920078253801626) (lf 3227927)) (node (lf 125906229469349) (lf 5570601027) (lf 53332690051105) (lf 105563317338136))) (node (node (lf 148439304618014) (lf 12819226791) (lf 6241755205) (lf 13429788193594314162220)) (node (lf 7969714099905612644488) (lf 3825639449) (lf 679955) (lf 140754468831420)) (node (lf 53328528793625) (lf 139101174472861) (lf 68725987057741) (lf 3195179)) (node (lf 3837174995301750325284) (lf 55531042086981) (lf 8302034753247350751392) (lf 131952670539816))) (node (node (lf 10403111059) (lf 106114751783085) (lf 5436465227) (lf 139104127590573)) (node (lf 102815008776339) (lf 864792845361676440) (lf 120960776315076) (lf 141304157438144)) (node (lf 864779649745649816) (lf 12953575611) (lf 123709890928845) (lf 3342661)) (node (lf 1400875) (lf 1026937276696404162) (lf 486445941139456036) (lf 125356808634426))) (node (node (lf 99516339626131) (lf 1482805) (lf 16040714443) (lf 132507192107241)) (node (lf 10805813403) (lf 103366643761306) (lf 123159866671256) (lf 3244301)) (node (lf 1351717) (lf 292766964886405152) (lf 6510338127) (lf 3195235)) (node (lf 3288703013) (lf 468418346611146760) (lf 7047258185) (lf 131954818023496)))) (node (node (node (node (lf 11275534473) (lf 1966192) (lf 11275534473) (lf 11275534473)) (lf 7449485359) (lf 14698520779) (lf 15839346858)) (node (lf 18143619768341) (lf 1515687) (lf 132505178579145) (lf 811059)) (node (lf 10805829787) (lf 106115557187757) (lf 53332555817045) (lf 3277083)) (node (lf 1026919682362613922) (lf 6644392003) (lf 53332488618016) (lf 125354526933016))) (node (node (lf 13825851550) (lf 35737416622121) (lf 14027432139) (lf 16175177901)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 51132995624981) (lf 1153060608667254972)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 105180088500219139439820828) (lf 3211569)) (node (lf 97318121824421) (lf 112713432342723) (lf 9445746396616225063072) (lf 116560312827956))) (node (node (lf 46730922074131) (lf 106114751766697) (lf 5302214727) (lf 7584210991)) (node (lf 837756402579759250) (lf 279256166205636650) (lf 120960574849172) (lf 3195139)) (node (lf 1008911880453062808) (lf 12953575583) (lf 139103322218653) (lf 3342663)) (node (lf 102815948431523) (lf 4899528771) (lf 130307766132933) (lf 109964048269376))) (node (node (lf 117108525703317) (lf 33538661720085) (lf 8781650092566125297862) (lf 132507192074449)) (node (lf 10805813397) (lf 35738222026797) (lf 52233044189211) (lf 3162383)) (node (lf 55528894308389) (lf 106115557105825) (lf 6376087631) (lf 3309933)) (node (lf 7315234853) (lf 128107668906181) (lf 7584161833) (lf 125358553464916))))) (node (node (node (node (node (lf 548899) (lf 125358956118106) (lf 548899) (lf 548899)) (lf 15906218155) (lf 8560262138234951729288) (lf 132506789159081)) (node (lf 954862087519248530) (lf 270246767524872212) (lf 62127843418185) (lf 141303419347121)) (node (lf 14832607389) (lf 68723570860077) (lf 423388398255423514) (lf 3326223)) (node (lf 99517145063587) (lf 9445602264933595545760) (lf 123710025195679) (lf 3342703))) (node (node (lf 147339658756124) (lf 7449600047) (lf 981897982156300482) (lf 62129722662957)) (node (lf 252219172996677640) (lf 104465954029718) (lf 1080987069898670284) (lf 8389492828)) (node (lf 12819095707) (lf 139100906021045) (lf 68725718605909) (lf 3195173)) (node (lf 96218610196643) (lf 55530236715075) (lf 123710025113761) (lf 102265856147496))) (node (node (lf 5570207763) (lf 62126769446957) (lf 14832771277) (lf 16980484269)) (node (lf 10404368998033204142098) (lf 12953526441) (lf 46734747664404) (lf 7382745150)) (node (lf 123705863954589) (lf 1564735) (lf 139103322218715) (lf 3162431)) (node (lf 128104984289445) (lf 125908377182403) (lf 59930162520133) (lf 131953475846196))) (node (node (lf 46732801155093) (lf 1080961229026328744) (lf 7449862223) (lf 1974385)) (node (lf 6241361947) (lf 105016045559979) (lf 5503500310) (lf 3326211)) (node (lf 3422871587) (lf 35738356260913) (lf 9298167940976408625308) (lf 3211601)) (node (lf 12550791339) (lf 13826064583) (lf 129757943210148) (lf 1572928)))) (node (node (node (node (lf 1597603) (lf 125359358771296) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 50033081278531) (lf 131957033337000)) (node (lf 1252017190694215698) (lf 103366442524836) (lf 12396716465226540220488) (lf 9445818464107210014928)) (node (lf 4228128799) (lf 68723839311925) (lf 122610245001371) (lf 3277077)) (node (lf 125906229436579) (lf 1597507) (lf 122610177917086) (lf 92369177608216))) (node (node (lf 13691617436) (lf 11745452199) (lf 5436448837) (lf 68726792429613)) (node (lf 119307280490633) (lf 4362543157) (lf 5704933395) (lf 141304224653501)) (node (lf 14966841503) (lf 106115557138589) (lf 53332555767885) (lf 3227943)) (node (lf 95668787273890) (lf 46734412161093) (lf 123709622460577) (lf 123156577386536))) (node (node (lf 3025491222364862709779) (lf 11216124835161333678124) (lf 15906611405) (lf 139104396091597)) (node (lf 102814874558611) (lf 106115288703129) (lf 121510599237781) (lf 141303419248833)) (node (lf 123705863938201) (lf 4228341807) (lf 121510733455517) (lf 3195205)) (node (lf 8560118005452542083208) (lf 125908377247941) (lf 57731139018789) (lf 116560715481146))) (node (node (lf 86321931657363) (lf 3557187603) (lf 14966989007) (lf 508967238280806448)) (node (lf 4093878293) (lf 104466222637226) (lf 119311307448473) (lf 3227913)) (node (lf 11476967587) (lf 292768064666533936) (lf 6510338139) (lf 3277149)) (node (lf 3288703019) (lf 468418346611163204) (lf 1908841) (lf 119860189937736)))) (node (node (node (node (lf 145140366901257) (lf 1867876) (lf 145140366901257) (lf 145140366901257)) (lf 1433647) (lf 13893214411) (lf 15973843146)) (node (lf 10671546515) (lf 846777897163456660) (lf 132505178595529) (lf 9445818464106941382832)) (node (lf 6375596059) (lf 68723570810909) (lf 120960977551514) (lf 3277079)) (node (lf 125906229502117) (lf 6644342851) (lf 53332622934096) (lf 116558433779736))) (node (node (lf 1433759) (lf 16040452263) (lf 7315497029) (lf 16175177957)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 6107586627) (lf 140754468700348)) (node (lf 53330676293663) (lf 139100905971885) (lf 68725987057693) (lf 3244331)) (node (lf 3837174991453258285064) (lf 11953868503918762827842) (lf 9445746397716005191840) (lf 138549740404776))) (node (node (lf 84672462880915) (lf 106114751783081) (lf 5436465223) (lf 9298240007367613317292)) (node (lf 120407194820755) (lf 1531963) (lf 990910679573102740) (lf 141303352131776)) (node (lf 1008894837821505688) (lf 106115691405487) (lf 139103322218709) (lf 3162439)) (node (lf 1342097980676988962) (lf 1026937276964839618) (lf 468429893160960036) (lf 1523770))) (node (node (lf 117108525670547) (lf 31339638579221) (lf 14966972615) (lf 141303419363565)) (node (lf 10537361557) (lf 104466155389082) (lf 119311240331416) (lf 3260685)) (node (lf 29139809902627) (lf 141300197744829) (lf 6510338079) (lf 3228003)) (node (lf 4094042157) (lf 128106595147973) (lf 7047258153) (lf 138551887888456)))) (node (node (node (node (lf 13423018121) (lf 2064508) (lf 13423018121) (lf 13423018121)) (lf 4228243499) (lf 120410416439491) (lf 15973564586)) (node (lf 18143619768329) (lf 1515671) (lf 132506252353741) (lf 679987)) (node (lf 10805829783) (lf 106115557187741) (lf 53332555817037) (lf 3178785)) (node (lf 1026919682631049378) (lf 13356277955) (lf 141302345490653) (lf 1245208))) (node (node (lf 1204243) (lf 62125695688745) (lf 13758980293) (lf 16980484325)) (node (lf 1269787) (lf 11511056563710483300376) (lf 46734814781461) (lf 7449862207)) (node (lf 10625612834976808796184) (lf 9298023808194401697948) (lf 105181121531399715726983196) (lf 3309873)) (node (lf 92919941079177) (lf 117111478853827) (lf 6778806339) (lf 119858847760436))) (node (node (lf 46731190509587) (lf 132503030833321) (lf 6375989323) (lf 1648379043718479918)) (node (lf 981871590655615122) (lf 279256166205636634) (lf 990910679573102740) (lf 3219847)) (node (lf 1335331) (lf 12819325103) (lf 139103053717709) (lf 3162443)) (node (lf 11611234467) (lf 5302198343) (lf 130307766132901) (lf 116561118134336))) (node (node (lf 117110136316053) (lf 270246767524986916) (lf 1712209) (lf 132507192074417)) (node (lf 12684894365) (lf 68723839311931) (lf 51133398278171) (lf 3211535)) (node (lf 55528894341157) (lf 141300197728433) (lf 6376087583) (lf 3342701)) (node (lf 7315365933) (lf 128106595131529) (lf 7047028777) (lf 1736788))))) (node (node (node (node (node (lf 141841429446674) (lf 1785946) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 8560262142083443769480) (lf 131957033566408)) (node (lf 1237015) (lf 103916265447573) (lf 62128917192781) (lf 132507057660081)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 122610379350219) (lf 3178773)) (node (lf 125905424130211) (lf 9445602264933595480224) (lf 123160269373646) (lf 3252619))) (node (node (lf 1417373) (lf 11879702699) (lf 1679437) (lf 68727060930637)) (node (lf 88520954929301) (lf 1515577) (lf 696403) (lf 8389492796)) (node (lf 14966579355) (lf 139100906021037) (lf 51133398294557) (lf 3227941)) (node (lf 11342766243) (lf 46734412128323) (lf 141302345490593) (lf 105564391079976))) (node (node (lf 1812127763) (lf 62126769446953) (lf 15906513101) (lf 139104396091621)) (node (lf 87421711769747) (lf 12953526425) (lf 414377900465750036) (lf 141304224686305)) (node (lf 106113677910169) (lf 4362592315) (lf 123709890977949) (lf 3277119)) (node (lf 128105521225897) (lf 117111747322053) (lf 59930162520101) (lf 138550545711156))) (node (node (lf 46732801187861) (lf 1080969475564880040) (lf 4058707078566841499718) (lf 62129856946257)) (node (lf 2214830101) (lf 105016045559963) (lf 6308806678) (lf 3350935)) (node (lf 6644097059) (lf 35738356260897) (lf 1826911) (lf 3342673)) (node (lf 12550758563) (lf 13826056386) (lf 127558718357668) (lf 131954281152576)))) (node (node (node (node (lf 13020446866) (lf 1835104) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 1486230763086635074) (lf 16040960171)) (node (lf 87421443301523) (lf 103366442524820) (lf 114912858317001) (lf 9445818464107210014896)) (node (lf 6375612447) (lf 68723839311917) (lf 122060556427466) (lf 3162391)) (node (lf 99517413531813) (lf 4765294659) (lf 1843297) (lf 98966247473176))) (node (node (lf 385055) (lf 12819226795) (lf 6241787981) (lf 13429788193594314358828)) (node (lf 119309428007061) (lf 31339638497305) (lf 745555) (lf 141304224522429)) (node (lf 8191210140627843104918) (lf 139101174472885) (lf 68725987057749) (lf 3309863)) (node (lf 1384489) (lf 55530505183301) (lf 141302345441441) (lf 125355600674856))) (node (node (lf 10134659219) (lf 11216124835161333661736) (lf 8707854109071898132676) (lf 139104396091565)) (node (lf 120407060603027) (lf 101716973658265) (lf 119311307415701) (lf 141304157569248)) (node (lf 123708011454621) (lf 4228341791) (lf 139103053766861) (lf 3227973)) (node (lf 8560118009301034123400) (lf 954875284611965122) (lf 59930162274341) (lf 119859250413626))) (node (node (lf 99516071190675) (lf 3959840803) (lf 16040730831) (lf 508967238012370992)) (node (lf 6241361941) (lf 104466222637210) (lf 123709622395033) (lf 3178765)) (node (lf 11476983971) (lf 292768064666533920) (lf 6510338127) (lf 3342685)) (node (lf 3020251173) (lf 468414498119122952) (lf 7584161893) (lf 125357748158536)))) (node (node (node (node (lf 145140367032329) (lf 131956697071716) (lf 145140367032329) (lf 145140367032329)) (lf 3288719399) (lf 120410282221763) (lf 15973843114)) (node (lf 86871620378770) (lf 12819308695) (lf 132506252353743) (lf 9445818463007429755056)) (node (lf 4228112407) (lf 95507501207548606221221916) (lf 122060489179290) (lf 3162395)) (node (lf 810742502202319010) (lf 5033746499) (lf 53332622934048) (lf 119856968712216))) (node (node (lf 1695903) (lf 16040583343) (lf 7315628109) (lf 16980517101)) (node (lf 7969822186296669536392) (lf 4362543145) (lf 6107586579) (lf 1153060608667254972)) (node (lf 53328528777241) (lf 139100905971869) (lf 68725718556749) (lf 3309867)) (node (lf 3837174995301750325256) (lf 11953940561512800755778) (lf 9445746397716005126304) (lf 102266661453876))) (node (node (lf 1220629) (lf 132503030849705) (lf 6376005711) (lf 1957999)) (node (lf 120409073901723) (lf 34638710399003) (lf 120960776315028) (lf 3162371)) (node (lf 1008911880453079196) (lf 106115691405471) (lf 123709890928797) (lf 3211591)) (node (lf 102816082665643) (lf 1026937276964864197) (lf 486444291670442020) (lf 131953878499386))) (node (node (lf 117110136283283) (lf 33538661834773) (lf 16040714439) (lf 132507192107217)) (node (lf 12684861595) (lf 1548349) (lf 123159866572952) (lf 3293453)) (node (lf 55528894275619) (lf 141300197744825) (lf 778331) (lf 3309923)) (node (lf 7315267629) (lf 128107668906183) (lf 57731139051561) (lf 119860995244116)))) (node (node (node (node (lf 13423149193) (lf 138554572243056) (lf 13423149193) (lf 13423149193)) (lf 7449468971) (lf 13893198019) (lf 1941613)) (node (lf 18143619751945) (lf 12819161239) (lf 132506252353737) (lf 6577340466)) (node (lf 12819112095) (lf 139101174472891) (lf 68725987057755) (lf 3211553)) (node (lf 1368103) (lf 13624713411) (lf 123710025179345) (lf 131951596797976))) (node (node (lf 1543675923) (lf 62126769446959) (lf 14832738507) (lf 15906676941)) (node (lf 50031738724379) (lf 12953526453) (lf 51132995510293) (lf 901214)) (node (lf 10625756950164884652056) (lf 9298023808194401632412) (lf 105181121531399715726917660) (lf 3211577)) (node (lf 128104447402149) (lf 125907571876035) (lf 6778806307) (lf 123157382692916))) (node (node (lf 46732801122323) (lf 132504104607917) (lf 7449731147) (lf 16175194319)) (node (lf 1286173) (lf 279256166205571098) (lf 6375923735) (lf 3227907)) (node (lf 2617548835) (lf 12819325087) (lf 139103053717661) (lf 3195211)) (node (lf 12550774955) (lf 1468216364308684866) (lf 128108474179749) (lf 119859653066816))) (node (node (lf 117110136348821) (lf 270246767524986900) (lf 53331750412361) (lf 141303419347177)) (node (lf 14832378013) (lf 33539064504365) (lf 423388948615282762) (lf 3244303)) (node (lf 10773132750418941878306) (lf 141300197630113) (lf 778319) (lf 3162479)) (node (lf 11879686315) (lf 128107668971721) (lf 132506789388489) (lf 131955623329876))))))
set_option maxRecDepth 524288 in
private def p2434438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36a4d2c4790cc6162601a858a8b0f162401b8586934319e433f86148ee31dc44d086a49347136408184d293431a9c18187bf0a3e1ef24cfc1ff0c2d23561cf83c10f15220e48c86a50c421f023c5c6150eea19523c4c5e90ee705b43b9478782f621823c0c291051e08340cc47718ee21a923bbc269055205ec13e47758c2a081430e42b582760ad41b947738402065a3b8c7d10a3e1f3a3b5c6cb11a91d261a98882804b1d2401240078e92001a019c77100651b8e3b886e28e471dc439146f58f021bd2372c7810dc91b863c086e08ea31e043a847018f0e1c0236fc7870dbd1c9e3c387268e271e1c389470b8f0e1c2a376c7870dd917063c585c08ebf1e2c3b547458f161d7a399c78b0e651c963c587248e131e2c38447318f121d12387c7890e611c0e3c4870e8b831dcc2e047018eea170237cc7770b8100ce38180328deb1c0401940258df20092379c6f300491b9637a8024800f1b9400346e38dc6001a370c6e1000d1b7e36f8006919f1b2446748d78d96235a155c13b05560dba4cec0190171266e210850e9333108430d49978b6e16c40a884f4932b18dc359499388f211b434a49918d1e11bc34b498f8032101a4c6c42108f5262e00c80ba9313184428a498781e60e124c2c3bf0741260e1e485ea9303049c177497f8c7218ec016497d906a1aca4bdc1df05d925e607786a88df71bec0194977889217a223ec47d0b3125d629a8973862a1aa24b8c5750d8525be030831504fd258e11c896292db03bc13f46f7804a1dc437b496b8aee12bc27049698d3217424b3c51f0fed1b6e36d80068e9f1e1c3a7474d8f161d324b2c0190161258e098838092c3147c352495f84020bb24aec1e705d9256e1df85e292b3046c079815492af0e8c23e840092ab0bdc35349538d9a127c34a486d858a0c6443649518792178a4a7c087054922ae17a82ed01ee210a325c64b11551d563c48754929b174c2ec85bd0769252e2a586b512931444287821101ee251e42a802c925f14d449786a8928b160436149438f5a20443e88247068e0db24a0c55f0aba00b249fc5590ab600b249ec02900560ce249dc291051a04040414939830e179249bc20906711bee3c486fa8eff1e243bf493584d209f2499c2470ce124c634e84c2925f03a42cb492d858a0e2a495c2d1070124a632b86c0924f15b448249258bfe229a491c56d0d7d24861a386c08dff1bfc019491f80661c043c08715011924761cb840e923712bc271491986061aa248bc08709c5245631086a49227198c30a491180fa02ea487c3450d85243630f86a486cf0d9c2cb490b8cae1afa484c61f0ba121964328032920f0194140490589121652481c2f70d51240609d859691ff129c271429781660a5c05d48fd894e130247dc2f70d7123e625384c291ef04cc2cc48f58a8a1ad2479c5710d7d23c61d785d091df12c436b48ed8d8e1ac2475c3a309b5212e25584ad10751b6e3c586da8dbb1b741d5884a9083210401948e980c209fa473c065110d2396156826905f209f2377c6ef004917362e684c491b7129c47046d98be6236a36bc6d90dad238e1a282f7070d238603284c291bf0c3435448dd80ca09fa46dc3b10ba12366019865d0e061dc43c1475d8f121d7219ec39f087a0f5219dc33d004e0cea43ec6c911b221c4326887c91b31ad4359855f113d21c6199887091ab23542ac86510d61235643f88d491af053c2ad85b491ab1ac4359855b10e1234e42a842491a311241e748cd88920f52464c8c90ca2194c46648cf9192193c32688cd908e00b4465c3330d69232635886b30662211a463c0110149211e2a88846918b0b440a880b8918713bc2dc48c1865e0a3a45fc5690b2d22f62aa83cb09b922ee106802c8e8f00cc1a887010f021d1a45cc1930c0218d42f248a188ae228243bc2cb10ed22de12a8380916b0c641464705859609841c046e780661b9c38248b386060b72458c4890b3122be34e84c4915b0c9435c48ab8c9200b2454c32f0d69229e1e585e2913f193444f48a5846600ea451c5730b32228622c86be913f193c016489d878e134a38bc7890e2d226e36184650d81226617b86b48dfb00cc06286fd0e331e2c38c48978ae21b0a44ac4110741224e27084630d7d224632c86be911f09841c4488d864a0bba445c28b0bd122261e6802c910f129c262488585fa1aa2441c31f05dd22061e084d290ff194c016487d8aba1ac243dc5670d8521e62b686c290ef09841c548758846145a439c5410a2121c6198802c90df1b1c32386b290db064c146486b8a3e1aa2396c7870e5921a62ff83cb0811219e31e86b290cb1bfc3acc7870eb1218e01986fd0dba1ccc0ea486184d20c0c13e485f889200b242ec3b10ba9216e195802c90ab10fc42a48598bce1794225864b0059215e11b803a90ab1104358485382e617a2428c2ef025a1442427c0d90a2121361d884c090971b6c003484980be130a41cc00702fa20e2423c54f0059211619488349087185c30e8211088200b2420c6fd0de3009436e86f0907f1b6402f86d78dae001a41ec4230c3520ee0038839804a1b5c3c486ee906f17bc2e948358c8a190c016483386320bba418c621105f0c34353482d87c210741d0482b800e00cc36d878b0df920a637e8032904f0e7c30a4825859202e2411c07d09b1208640a85ef1035) (q (ReplayFast.packedGroup 6 0x1ac435a89f5129128864de8594943f1ad43598653108d28663df88970f8e0d1c4e387b880b71bec41489f300b612ac261405b80c6016c1d3c6ef074e1b6a36ec94b0d3e175413786dc929716fc2de86da928715c447f44ad818212b4409894312961fe2509c8f9086613124a1c7ad138e1f841a382a905f227ec40682d50d821b0c50986471285284e23282f91426043c1b749c188ca129c2c0869f0b7e16f450c44ad93822072255c4ab095a1b6a504c16f03d1116e1a7845a938327040608a09138e2722389c6e70dfe1d6c389808d00be0f7c508c3b1098928264e38a089397284409e89ca802b1bb400a45f7876217dc260869910b9287610d822303651be610f884082f305e437b869f098a0e5437c4a1389f2284a50dc3950d3d286637086df0e361bfc062821f05c5285e05e82dc942b1bec41486ef13e60ecc2644a0d8df61bfc41486ef13e60e9c42486de941328342b88a089427280c13486b30d620bdc28c82dd05b61bf4424c4ad10910e9e25583a70981282613486c3069e0d341a38a0313ba272c508813d00ca282413f8a071131284638e871f0df627cc507c8a10b29283613484f90f4e0d1c17c86c10d8615d42b98a0304fe0b7416d805f0df9282e1d885d894131acc17b88dc940f154441a4a0583ba185a501c26906022806033827e938303044e0881c93ff00440db49fd8e321ccc0ea82e1008203124fbc6410bd1275e00883f29383252c3d4857113ed252e2a586b11382159c4a549c193ae0b543618347139a27024fdc17b126927062a586b50d62084430f83390202136c1d1863d0c6e1f8c4e089f982f617624fac33310e22154225851513ea136a4ebc54b1292159c4eb46fd843e1bf24a4c6b512921ac24fbc9f70ff623244f487dc93ef1ddc3ee89c78f5e153c2a889c693eb01444d349f38a6214b437849f18562277613489dc90970a0425ec699097a17520bcc17502f2212a4f7c51b095223824f6c4ab095a1b5a4f5c52d13c512de25b86de93d30d1c36146338c6600943be49e58a3a278e241859493bf091c1b649dd85fe05e413e49db837206dc0af81a2939f1d543a540e18c7a0384088c9410d61038632986b3041a080c2f486170c360f1423988d28183271408889cf13b6200440588130f8e129c28d84c30a021b0c03280c101c1276e4e286bf0cae18f430a86b10d662154082856093a3091c154836c939f12e408885c3138a273c40588130f8e1ed425782690e021a7a4e7c9db138a275c4e289d10b861b0c1a389dd0d860d1c25c89cf0e031b0c1a3834d069e1afc34c84e109c60e6423180bf0dfe05d438049d184d21a7c25786c3068e2772088c9c505aa04444e888190d860d1c4e687e293a30b5408884b9138a274440588130f8e1ed425789e293a327444edc9db0f7d27464e889e513bd279e1a7834d1081279613484af0d3d27464e889c513ca277e4ef87aa93cb27944e689d90f4d279634c84b913c705ec3bb84e109c602fc36149e18136165a4efc77713bb27343ef49d193a21eb24edc9cd0f7227661a3889693af1b0c1a389cd0f4d275638586f2817f045c1a686bf08c61bd437d870d0e42275c2808597017e27524ebc2690a42147437782ff050624d401f82af00d5275616b813d055e24d24e9c34d0d7e118c43283de93a31ddc4e7c7e1139b1ebc2af855d138f20d443886b2822304441a289c50d851f3e134869e885310a406147bd87560f7a3d7c6b10d6a1e8e199883481c30d341a380e088b70d3448f439b827a08e63728720800f116c1ef80070eb5067e1d984c0822327140cf87d10f9a1edc3e7851b0952248c47c850109fe138c361859500ce017c088419f938a271c1b1819f054e0b1c36186bf069e0d3411c826907361eb43d787a90f5612bc3de439b8d7e1e8c3fd87f70f2a05ec25784e105021a7c23180590b7a0e6a3d1c7a300ca0a040bd880d100a246e28d88f88f471e64070879688a71c7409e40e18952146c2ca859711421bd4390813d01c214020cfc19f0fa21f343e7851b0952248c261850109fe138c36185950b2e039c02081118222030c229822508531c64414419f833e10a43d687af0f521e8c3d58269095e1b0c1a7834d0f7b146c34f84c30a0213fc2de85bf0b2a0104229882a88530ac43dd87bf0f7a146c25489230a021b0c060834d0471067e4e386c30d7e0d3c1a6823904d2067c3d687af0f521eac25784e10a3613fc271869f08c613042618391007e0e6e2df882a84731eec3df87bd0a3612a427084c30b2e1404271846301ce010404d88290e1201a20cfc6c3069a0d3c35f8269033e1fec4068805095e138428d869f09fe118c2ca839b085220a43a2840e833f09a4361834d069e17d40bd827d05ee0c0417f8385070604c411c81b3033e0a9404389cd12361fda4e6c9cb100612a427149cb8b2e228c2968840938f271c4e4c9c9056e0ab43d149c98f4e0ac43dc49c78d860d1c3ee87a70f721f843f187df094e09a40bd827d0a360b5c280477785f21dda4e2c5710aee200a4e1c46d08ea101a4e0c7a70be21f9a4dfc1e7115526f62438481108126ee03f832d051d26e615d8011037126de0908154936b192c01683cd0bd126ce118823502e126c60f3897f0c2d26be4bf8614935b135c26d83bd09ed26ae01c84710c3a1dd40f449a988ea11c41d049a7824e) (ReplayFast.packedGroup 6 0x28a41a7834d143128ae25c82b109f2291237cc6f90f570ac43d846f980b628ac3d584f914861b0c44d857512ea0c0c48c86a70a661be2515ca2b00b5119e2f487730c35103637886ef10521b5c32c840d08cd08e62cb8595021604f4243823883630d1c17c82aa8183122448280eb0b31016e02d880e817f0f2c27b405b903a016c3d840a1824e145202dc0c100b615c405f80a1036127962cb84ad135b04f4229c6f50e4106c6361834705620d341a78453146606c437a8721027a1c762cc842f0b2d06c635f8463114604f438e87030091028605081b10b0d1c062fe801114a1147621985948363152c15886c30d7e09a40d884631146139c04d827f05020bdc0bd86b90c6e299440b41b1869a0d3c46c417985ee2992050c2b113e21afc36186650bf6196436a858711d20d341a78a55137a1bc42ca84370ce223a452a82690142015c0bc40a1850205d40d880a10907022436d84b10d3e0e64270417994aa1bc4213854b0132136c4d68a6a817f15c4361834700b612e413480c1090614740bc8a6d095e1a7c38084e109c605ec05f4179856205e228ec2b10d860d1c35f80c113e223a428e8a6d145a29a42fe801114a227944f34a2d89720fa45164a6d8fbe1b244044a2d8d860d3c13484af0d3e138438085bd13a5147615888e913e21afc36186650bf6196436a834d069e26f452a85950de2146428e8433084e10dc4fc887114ca2012241c2b10d7e1b0c134854b0a1e1444241809913e223a45338a2109b60e7c21e8a2d0cca17ec32c86d514d70e8c1a6834f137a29542ca86f1086e29ac1e589f9102929ae1e88a5b90e22992516c6c30132288426d82b1069a0d3c35f826909ee0f2c46c84631146139c04d827f05020bdc0bd86b90c6e205a510c0f500a20202241c2b1090605e64f886bf0cb21b0c1a3834d069e05e2241c2b10d860d1c1a6834f0d7e09a452d89f114ce13b453485fd08a628cc5168a2109061c742ca86fb0866118c1f644538d860d1c1a6834f04d20c044e5845304fd2886378813d090616620bcc1790dea272c3908a2094d31f6c36487f294cf152c26b851100ae03d413f82f714bf20d435c4a3d82ea01ac14049cb84d2297a3d9ca3d05c1016e02d880e8dfb09a413f82dd05b6017c08a86fc88b729543d9842f0de10e9e1a6834f14aa116c1d386ff0de200143ac84a709ca13041d683de82f31b0c1a6834f0d7e196437a8721068e09a45108453060209fa02dc0c100b615c43d886c3068e0d341a786bf0a32272c157817910021f744f886c90ffe17ec32c88e910521bc42138437086621c453289f90ff5299631e86b882f314c42968065055e09a44f8828102f605d40bc49cb8d860d1c1a6834f0d7e09a44e588010fba0ac436487ff0cb21bd439089f11442297e180896c944304f44de8598939714c43618347069a0d3c4f889ca8f671af452a86690f5310dc378405b84d2030452f85710d860d3c1a6834700b61ed43d487a70566019436487b3140609fc2ca82ff1379016e3618347069a0d3c157805b10021f744f886c90ffe23a4510405b8d860d341a7805a94c705d4140405b895a016a530c63d0bd123a6134830111d1016e03282af04d227c4140817500b5297e3d885710ffa1b0c1a3834d069e27c44e58a5d8562280a52dc7a10f261b243cf4a5983aa0b8a52bc3050d4e07c416d4a55869e0d344144a5388fe0f741f84a519142118c1f840c181821f0a525c6c3069a0d3c35486a50b2a12b4182843110810b7e16d82df04e2031251bc4ed1469278e21d84a08183278c0608a4b056228da4b3c52f12cd28de4f180c1146e292e3d687ab94961eaa51bc9e3018228dc3b8c77110060c0c1348919149f0b7427d86c28ee30c0c4ee89fb10060d341a782d50ee2246421b852b0de21bdc414877b0af622443184a37818228ae5158a4b146d114e25685970df6039c2294a2b949628aa526c0ff0175292e28f89188147045c08680a28adf04642b78828945f044c5174a4980820b84511c21d03a9278e51184f90182278c3d682b11489291e29d86e50ed92916181826912321a9c4b684370a761dbc4ee802493c7278c44b46f984d224d416d86c103f61be24eac9d500d528de1348303123225d416e86c30a6615d451749e3946e1ec20f7c53313c502360b081ef03a9012627384e100920232521c347069a0d3c1348303148624644ba86a7126a09fc29981fb00b215c437886e50dde1bdc35f88290e361c3c3bd8659018a18c4170817703a9290e181891912ea1a9c49a853303f628ea520c03f0966138a51dc6f1147620a251bc0c1056228da51fc05709ad28f60ba81d4947715cc25688a10a660e6c2cc4a39879617aa51bc4f9145724642998975069a0d3c1348303126a277451781750dee28ac1704a33868e0d341a78a32946b0f2c26940478966011c2714a3393ba1bc44148573145928c61e284d2945f09a44ee827f0dca010438d80c4945b1c7c41488a1027a1662511c0c1144628a2515c73703a928a61348a2786061a9c16d86c10c3e074c32b86169447288c06048938afe224a512c46309c1288e51189f50f59288e1a6834f09f2286615882690606246435389f1126a280c13f843702ea017c37787170e1e0314507c1d505c127d62978918895b15cc50743a78df60e9c41440c1818212b450c49498a96))) (q (ReplayFast.packedGroup 6 0x163c1d388190d6e026400d842b0fea17f400884610dea00cc390873d02820934052827b137102d61588347068a0e6453b82d713f602d440087dd0ff6191c44c86c70d7624fc12f83870b52242c34940b5856227ec1a38345073229dc16a84390dc21fa436687010f420544163838904120d042ab807b0b7616d40da80b5092e024c2c64701856209a413f827d0d7e015c0ba81b50772202a370c6c70aaa1ac443e86470fc510e61a3834508720e9c35bc7e90f421b3422d4439856209a413f827d0d7e015c0ba83b90871120e12f86928857127c43443b9895e138c270848308c629521d3c6c7074d0b5e16b83b9069a0d3c37387850d7e199432e43b98d7e0d3c2318301056209a402484e10e221c5425984b10e1228f437042d78d7e0b5c17f8301077212bc27085050a02118c21589e68c5f068c12681b287731afc17f830105ee0d341a7866504d20ee446c4439887206d4405853d8d8e1ad227dc4b10d3d0ee635f866508b2117c231870109ce138404484b1077220043fb86c70a8a18dc35b43b98562163c27d83b90502015c26b84398aaa150440543b982ea05ec36f86d70ef21bcc3a5862f077210e227dc5190a7a1da436b8175147e0a021ccc0150f61058e0b18180802b00541cc84fb0ea11c3e310866889f70c0c13482b112321a9c540827d0bee272c313817509f60b6c51986c089f7272c13483030dde1ecc38784fb141d0e6600a83990ea30c0c389c2b113f627c448c86a7139610dc2e0c6f70ef50e66158839888a714e429b89e6881b14a429589e687eb18342f243998d860fd4257886102ea27743c386bf0cb22954399834d069e09a4181827f0d3e246435385c10732272c2948667149210321fac6bf0cb20d341a7886102ea277452a8269060609fc48c89cb13f90abe1fa839d07a106d62a084d6802b00543d841798d96059e3d7855b0ea1005653b8179002a0ac40b38452802b05e40da881b103a29dc00a82ae8bef0d3454543958ca221fa00ac9d3002a27342bb839488b705441638384872b0ac42fd839508b605ec4fd83b10bee0bdc4fc85190c3e1ada22dc9c710090e564e387f6802b15dc158826905aa1fb43f7894902f61fac140806500290abe53b89d3139a1afc32c86c3069a0d3c2fd82690ffa129c22d88ff09c20f6c40a82af0e2505e653b8395056205e4229c81f117a1fa20bcc2b102f2218a1cac1b514ee284c229881d072a29da3a8c7af12fa0cc449f43a78aaa1ad21cac2b104d217ec2b383e90b1e15dc3b584a70d3e0e540bd8a2f0b7a16fc41f4395856209a4253869f140615dc1ca80158aee15fc2c082b113e217ec1d386c10cb600521cac4a700ca236c262839508660edc29f87510ed91dae158876b11921fdc3fd85450eed235e21689e6919313a42aa85b1093221c435a476b8ed623243fb476b89d2235c3b54453903e0ac413482d50aee114c4048545129223243ff881702f617d44fd82f70d6e1a7c30f85bd0b7e27e41d9883e942706d4509881c94b3122c0128766907f09a44ee8a03050220fc3774a2f8766188c4fc4a1387d209a44e6845b0ff9274e433889986661daa22dc6c3069e129c22d42af855e23a413489dd14aa2a344f34777913227ea22dc4e10d3e0e644e94453894e12bc3ff8949101106d653b81b5151e1b440b3c2b110c61ddc0b385fb13ba284c229889b0d821f6c3c9865b08b527061d685230981116e13485670b0215dc41487df0a8a116c3ee84a714061bf437882f7075a299426287e300be2702509c3470f2609a42b38577074e1f7c3ee845b89d6299a0b3c7770562277447481670bf60d1c3ed801108c2116a3bbc2b104d21f9c1a382f913ba1ddc47248638562218c3f288bd868e114a431c9e90fcd1186450846107e1116e35e89e7090a19a421a89d6836b29dc5488a8f0da20ac40bcc1b502f2116c0b3c4530fc9005637f801502cd116e15885fb13e20d1c2b382690aee0e9c22d87de8eef0b7443182da82f3159c2bb817888a70be44ef4179855e09a40bc88bd08a61ddc517806505f20a040bd87e28eef1f743bb87fa917b1f7c3bb880482f30abc13488070a8a114c3fe8179145d116e3ee845389d2299a0dac2690b1e1f9c158834705f206d413f82dd05b6226c360836f01ce045410f8452836b0ac43f382f913f6205c134827f145e015c3ff84e91179059e41487330e3227c41588269094e280c37e869f0de2284c134827b00be06d4062816714b10e9e2bf8a0308b621241d34a9389d2150451a4a918d860d1c3f28a8f8d962072546c17b0c460a042e9805912952a2e32d86c0951314cc31386a4950f14d4542c3070d512a0e49781ef0ddd2a061828a7f8c521a9a53ec51911f529ee1cf843d07a129e651084da94ef016c3e14a758ae21efa539c6ed0de525de4bb85e90bca19e42ff8827079d29c625484c094df0f6c5214a6d8e061b5c1ed804894d7015c26d4a698a96135a229c453027d05a60b481d48f671bdc39b830304d21eca431c89b0d8205d408a821f10c529461248670945f0abc46e47b390c228bc3d94a4587961362521c4b109c128ce32d81d50dee1cda3bdc77b0c6128b604388fe9457129c2704a2987320f7a4e8c2f913a10b8e02082e2814302842874a19879617fc3b8c6350bc51be636d8a5480b7016c37c87ad05621dc427c8a2b0ff2) (q (ReplayFast.packedGroup 6 0x2c6631286ee962f18dc35c419d83a2073c0b5819c962b18dc35848538c3e214a589c0eb06dd244627589109623159c35f4b0f8a5614a437848d5878a2352586c00901b52c2e30f895496131b0c08b84e2960f0d143604b0586222c0e29c86a896030c3c35381f706e52bfe29b83ad09812ade48b80b8847f08fc55b4afd900a0eda57dc345125129fe1878a7e95f307d43384a2581161604271446588ca289257bc18d05252bd617e86a695e70c3c1b6445788ae11943344af1907e241a577c4230a1d2bb6123837291bb198c30b48af8566237403288ae95d7014c28848a98d9222a2476c63711d92ba606c82f292f30c544bc828495cf1d94246423d81b214520d0c23d034206da531c26b14c524062b8890095cb01f426b43e7880e0f9c2044ae38c7e0f0c30a847707412b861a98adf01ea20ca56fc2bf051d2b76130868e95b70c941764ad983ce186a568c291051a04045684ad7851a2b56190832300592b4e148828d0bca179c080844b15a308440164acf8ae21afc270846307bd2b360f282ed046e185a565c21915152b2635286a90c4e0c1c3774ac585de0bd40828203005912de2268105005912d625a84b684df09bc34f455b958a156c49f889f158f0c9c35944298a0a13fc08980e508512b1635a86b10652227a561c835066e1ad2560c4db0bc20a4a478c49f09d216c2398c62b11e10d46181831306a21cc4377447f83de16542cb847f01d221022c9c59306dd2afe360889b021a086c4144abd893e1b342dd4aa98b8e1b723bbc7770a21121e243852d15512aee080808095730fec4684ab7848a2102521c38f14852ad608280f905e12ace2bb86be956313b40594aaf887a1092556c20103d12aae07f81548233115c08c46c58b020d2c3624aa98ae2165222dc3b30756116a553c17704d60a02552c2c505492a8e2bb89e89543048c04b46778cee16da54fc30902fa0a1254ec4af0ad2138223ec47d080109c613882da80c30c540308284942706b411a8a128d170e141c0868b0d9d2a662578a9895370e942de85d4953315dc2714a978696210254ac5770d852a46257856909c52a3e29788fc951b14bc3544a6d8a1e043e23c8614821b043408786c294cf14643524a5d829216ca10bc2c105210596110821682bf05940af827c842f085c1b647af87621ebc36c4a59864a0a4a528c5250d5129262548525098528fe0f9836c947b14bc46f4a3383ca0bd2517c7270301284e1168616941f0c341b64a01861628021eec57f07ba13824fec2f713f7146435448a19142122a4f8c6c90d65276e31589f908661a924e9c0410185271e1898a7e92e310bc52849498ada1b0c2808345017a0bba47ac5370d491d0e37e8a46862f1b943a1831691af0c7c17648d386320bb2464c34f12e122f615988dc91771b2c47a48b5885a10bc47e489991220dbc07580e711f1224607880ed11f10da633783690b3521fe32c85730d7d21be2bf889090d30c0c353486383520d64152485f83ca185a402c8050d4920fe2e484c4907312fc14048058d3e171426047ed8502173c26447eb8bea05ec2e947b38b7a16fc36b47af8d3213123c2c0bb016e04740ab477b8c6e18523bcc3b3075620ea3bbc4710a291db6320863f00591dae03e828e8ea30cd419b802c8e971acc3588335066e217a38ac6b30d62179408288ba8e270c9c1948941005a112c358471181a21452384c06509890f9e1ce83e68e030bbc10182f48df3046c2d946f583261792370c6a70d4a0c44187842f14b11b7634d827c8d6f04840a9453d83261186320863f051a0a44080802c88b705dc41c4439862610ae31686a687e316fc135869e87df0b3445a4119823220a21dcc05904da09fa1d3c4d709b2041444441759376216a05ac0b506060e64332871282cf052412c803a816b0d1c1cc866504d229dc05a83f105ee059c3f482b104fa09fc0ba8057074e200446e805f0f4213bc0a882c7003e1fd405884a7010e23fc272857f07b61be21d3c9f1056213ac3d088e907dd059e36382f7068e0d3c13482b113e227ec13e827f02ea059c52e806500be0e9c3f1879b066221c42778151127e109c24e87ef0b6e1bbc2b38a6c874f0d1c3f286470d8e0cc449f86b082cf0bdc158826904fa05d44fd86c7068e0b541d387e30ff613ac4a4879b100a059c1dc86be874f0d1c1d385550ab221c43ee43f1885620721f7c347069a0d3c27487f50bfa00441f783dd0dfe00cc396873d049a276a1f7c3f107de228446b442b8d8e14f42ad897c82cf15dc40240b5873229dc05a8347068a09a416a82b102ce0bdc46e842b0fd21e843668151058e0e241048341020a04042dd80bb093e007a215c26905620bdc46e89fb068e10ac36387e30f360cc44388151127e12742dd442b8d8e0b5432383a70ab2151408288710672080c10689f70c36185c239839f11a50e9e32388ec82cf0ac41a3834504d2059c4fd88dd0d6e1b1c43787e308b61e6a0b3c81d0cca0d341a382ff02ce0ac4134817b0bea0a0402f84bd0dba1a7c395873b0b7e18ba0b3c6c7068e21bc0b387e2860312a428042d7809e020205ac39914ee02d416b88010d8e0d1c0b387dc85af0ac41a382d713f61b841588269085609fa16bc2b1068e0d341a7834505ee0c0417f82d702f60e9c13482810857015c0da857710150b5e17b82b10cca) (ReplayFast.packedGroup 6 0x2ae461b85470a8a00b41148c3991fa1eea114cbe5045230e255cc5070c2a11e433144cb89962ae261dc34517ed30e614c8290986f177c22483a311a2180c2ff8519182e2f9461286d516be1592610c00b08463082615c5470059309e3a58be50da9309608181050525305e53b82338f9a2f8426042298da216e408f8b5506c208cc117822904260cec037898d82e2003a3ddc7cd07321eea1fec2c305210abe23c803a852f2fec14b8507182e04b415786f50a8204b461589ab0b150abe466800d135600ea14bcbfb08920abc61283fb07fa0fe461385410a9a13442a586f5077a0a5c4c68037006a30dc3318a04931b1b3c4c6823706c200ec21086090a2e096c1628967016e25641c58c338406186a615c1dd1333266401d498d97ea30ca14bc6f50a96150428c8605131a198432f829712030d6c01d42979856047c61b829703ba0a840c48a770fa21f244808790931b26345028c3718560d6401d4c378252049461ac055001d30ce4c6803a98630c0c17e87b8985f1f4c44287e2985b216c1474c2b86c21b4c5cec237173930a642d8ade984b112453d8c2507a1309e466833d184b002c610cc210a2d308e47e8800984303e409280da983f2bbc427800e983b2b54149499b933600ea60ccc1318320f3a487c567121d306e287851114f630045f64c1980562d8260bc2370c29305601d84710479304e21e839f079d304642d8292981f1f641cc87c6981b09a417c82dc816702cc1694c0b8da61a4c3034b4996921eda604c2bf0f01301e2cf85a10d252f766018bdc980b0b3c1474c0387f2110c2504c0180a22fba5ffc3f908860f5a5fec02900560cfa5fdca6d13a62fd401d4bf98312084a5fbcbd30d852fd611b822f0c2d2fce366869297e32f9403f818900592fbe07a80da97db0fec26b48b384d222ca536c42114d927463d887d50fca27443e14beb851a0a4c1618b5497d3129c3ff4be790e21ae25f2c85b17c70afc1464be1894e1f325e4cbc90ff52f7e166876a97bb1b4c3494bdb901e1ff45ecc7c316d30d9c5b44bd7851a0a4c161808297ab15c44094bd38ae2203a5e8c57110210a861508170979f1ae4358831f0da92f362b8880c9797069c0b84bc98a5e20325e3c28d05260b3c0414bc58a5e1f825e1c32900592f062178a46977f00b420d89ae96a32b545a84bbd805200ac1a04bbb84aa2ee61ac8388976f0cd432786b2976b136c02b827e9767152c31e86b097631a4c346822703fe18041314baf8776100c21d83a0971b00b442d8b8c9187127c4614bad8c02179a5d5c18f0529277e15b89de9753035c01d4ba7803a07225d2c73d04952e8e09d830d1062092a2cec5a10b3a134a5d0c09305492e7e1a982ee973b08a4349485788f204b442b4b9b8e4e1bca5ccc2f710d52e5e2118b60871b0e342074b958bf61ec25c9c02d079a134a49dc93b0106009c0cc4b9189d62d9426b4b8f831a0a425acc58516b1139625384e4971b01e414743678ae214bc3548367112d140e292850290b70cb442d4a0f8a22143c068841b00591ea61868a0f06de20bc46f81f7157e03ac3d44b8b864e25ea35bc5bb0d6e16c25c4c6b30d6215743a84b0f830a0a32326c6b50d6219343a8440d8bee2c3c206857b8cb215ec35f440d869e2a0420686fb15912c3e2fb8a810d86226c2be86fb10522c3c56441e383c600ea5c3c34705b52e160d3860c97071a242da40dd85e6049406e4b8186ba00ea5bfc31d063600b25bec6b916f70ca45bcc32700592dde35a86b106520e522adc6c70ab52dd6360889b11b128fe0fc8a3e96e7197c5b8c66100752dbe40a85f50f612db60fe83168deb15342a4802c82eb01f40ba45e783261bd42f3844b15a105d63b5829102ea2dae1068105067d2da62b884a70a5e23cc4ba859711c212b4361810d044a26b233bc8350c2d0b9e194832705ce00b4423841b0a2519d633a8676930304b44c04b6789ae136c27483d096cb154c2ab802c96c7152428a4b618c36185411881e896bf153c2a88b5d8ea225f2561cac30d612d6e081828e96b3106c016854716af032c28849678246259a5aac0fb02a5274e09689d296a7149435243ed8be60ec41f64b5181a20bca59fc605167d274e0928510822b140c27f811513a52d3e302869693c704a402a446988d2278a047c08f001d2d362d2814f12fe1a4a5a5c4751149117e36186bf09fe089422f88d896931f4c0bd87a4968f009c2b24b458fae18843e9496780a6036a401c9670ff214944014b43867a145c28780f9089215921a1c10106852d0600c81d0967f00640e74235846a00ea1a8c30d06a102d613980b4802b06bc00a405b84e6016a571c0f500590d4618a8350816b06bc05a439984e60e624bbc63512ed28262088ae2800f0e5c00349ab88f226aa4dcc5fd1371218e162886282d307c40b4422d845a2822556c16d155911ae202846b08112a860298aa0967b00240c6893a93e30cbc4f84b3b8ada147c2ca4b3980b20a02040c00901012cde00580da82331bc408c40bf89b602fc26b4b3580fa2cce167829096630b041464b2f85960a32596c16d03312cae27684d686e7079c30b424b86de0dcc10c824a965300240b5893a92d325a42604b27861e1a9a592c4810cb219a2215c30508552c8e0058080964314bc3524b1f8696225a58ec4370862166a58dc1730519)))) (q (q (ReplayFast.packedGroup 6 0x128e3f28251868e1f52054c6d106fe237402985df0452183413383cd14ba306c25180a9099e13ac30985a3007608c42868107005a076412882128c271b4428885b701e6184a054c4d70b762d540548071014e0a945c2800e86ff237402985df07460fec1fc83cb0c060f244c68be50f76303c1bf8a770fa214bc60b437f8c060f242ef8be507961eec1fc83fb0746269c1bf85670b06129c48b437f87f20fec4d383c90bbe31042d9814f06fe00b410981d91335263660486d10b7616c42c2858317d61eec2538567122f23fc262808700ae159c35f86570c2a31742868c3484cf304c1e78c190c2a186c11880290012099c01b866291bb237402985df0452245c621860d058a2fec5de8a69131a108430a89a50a1d29a601b803514d2198c28886170256080c11682a498870bdc1e586030792216c3dd8a77181e2a343e8491791ba014c2ef89170c1a2fec5de8a5d183626364c68ba7858a00ec0d4886304aa02445d34c1b94ba1614534851097f7216c10b843d189d245e46e80530796180c1e4885b0f760e8c52e84a7098a015c48b4a5d8842160c2874917894e0fec1fc89a70c06177c4c680090076284c1188917019e144402a85671459245e11489170a1a259c62083790549245e28880550ace245a4c6c98d03c6003a4c6c617046a26324d3c58514b9237619d8bfd00a6177c5fd8c1b079e183410b8c4f020201dc210833f0406269c46e4c1b87460f2c604cbf718120d1c3ec87d106ce1f32604c7dd0fd22a3c3f04bfb86762ff436880530bbe2fec1e7860d042e133c627810100fa108425186b697f70cec2ef822907f60fe462085bb0b0a160c07e833f0d6e080c1fe82c30c2e029c11a82a497f30b6c08980c483ef19bc0fb866895db1f9457687b094470b8451182dc930f03dc4c34ab9819e003a37cc383070e0b444ac4121898a03bc260405382422fec0298ab90142106c53d86b910e20fec1fc86b10daa161437c8510957304845fd8ab917f21ae43588c1b0b42159c0da8c4f0202106c0168203121619da5fcc12117f60f5419e80290056145462480da957304845fd80530c0e2ae41e38bdd8d622f9c36a4b45809e003a55ccbfb18990f4e297880e84cf036c0f184790a250486090826707a6161461e851107f60fe437c43d380a604841e985670b06181c1fd803b04ce08c419e803b09ae242c441c2310836317430b81d918a908c630a82310c350f4e09082670a1e306c19e412180a608a41e9860707f6220c5ee8bf9006e00d409581210cc630240078c43103a1b3c2b38ab90c2e080c0ff838709ae01dc5a24c43806a07a430b4c09878e159c5028ab90c2e00b4116881d09ae01fc5528b458fca27a43db8b45105d2fe60298883134a162c2108614934f07644d3800e97bb23341ea833d005200ac62549a7834a05c2441c05307a6181c5a183c707f6269c28c84d10dea2f74441881c97bb063c10b4ab1830605c20abcab1016e0b440ab4a69806a198c62249a78a1e108426b8c1b188e267e01a86629107267c44189150fa5267e3eb89190f8924f60c7828c8c271b442db811b02a50f4e30480538452184c5fd899f173a1814014843d07a630f428a8c4f0d7221f44d38053188624f24cfc60b07f6184c5fd8b15119e1ae433c8bdd078e29a43a881010672080c33b46138452267c3098449119a134437a8267173a097c62d885b17f219e415f838297f3316c5028c088c27267c62c80a108360cf453d8b9d07f6314433e861318ce316c5fc84d698cf052455e4bf980fe01dc42d802d17f2003a628cc59014229ec1fd841b173a0cf4622851118a2135a62ccc59173a1814014802b087a312c61e4c6386060b8262ec1e30c2d2f7619e8614933f2f7422488cd09a21bd413383d1173a0fe462e899f18c6142c3098c5b18ce003c04a805498cf06240b8829b0521318e631800f01aa145c632c12b00a9318e0ee861a933f1b4c4cf4c5d8da62dcc4cfc99f0d252f7662e8b9d0c0a00a4015843d07a630f428a8c4f0142269c0048b730c3207a426b803904ae301c5ee4c45819603546224c5d8c160fec62683c709ae316462e86570cf22c446208c5f98be318649087d498bf23cc3f04c5d988e31462c28c5118b729dc3ea4c598c160fec62684d7189e10841e38b710c2e078c62a8c5783b200ea62ac02d18a701d40074c5180fe01dc622cc450059313e28781270a2931361ea833d005200ac2878c4b8a2a269c624c00916c1311e2888ae300a23116502800e824f049c6004c438c160b0410b81bf054931061fd83f90b6130fe3e983470fc530f653d83d1187711242874c378fb20d1c3f44bfb8a962332157c2590d25099e2a088cc845308a4133839f0c362fd441382eb0a2e04b4157499983be186a133c22917f6112413386f5133226ac5cec6010c0a0f424ccc99904ce18241e5860c933308a41a98bfb04ce152c11485410dea1b4c4cc803918062e724ccc35f03be2662610c0d9001d099e5fd82290892233446885df0c0617fc1338547005a26ae5fa81df05cf185c30d84210cc5099e2248bf515720d7c1a9826705ce15940688517084200ea265c847064e287a173c84705ce077c109422997f62fd4114800d184226ac096803a84532fec114854118750a5e23c858a84532fec265829717ea177c2248519074623441fc86030bfe) (q (ReplayFast.packedGroup 6 0x2c0078b4388460e8430a8477180d274637a84da92170364427870105de145c37a8987020a10fc2b2487b930e1e22416c82d001d1e262db83ff0b69048e091860100161e242f481950ace21ec1a2890b01a20c8c17749a1859a2e323c4c78916f2185a094c1291341048e00581230bd206544e880d7141e145c20d835f1589274642f89770075268608180548247217c4bb86010016048c2f442f18cae2812091c7730c2e186c32b86c1068a106c3b9803b01ae048c28882f1156a159242fc66110bd261e2a18c2a92ef108432f86148247035c0918b58904f1504269450986261aa21ebc4d309b601f427b42f18a220bc410686f487ab00ac5a3424b984a2f5a119c483005908a644988408247083417840b390b6084a042c03b01ae145a029c8fd0ff9002e0918053067a092c22483d50a12021428b855100162e7406d8037180e048c029833d049611241ea8085108e20f41018b82810b092c224812300a60f542848b430a8e0cf428b800b07ae0fec5ff808501b600dc08d85b91342301a042c12304961124029833d0a122d0c2a3898680a72e74029800b049608cc2a8839f0a12145c06d8037180e048c12582330a8a2e7402983bf09e211242ef800d073e002c2a885090a2e036c01b8035104e046c4b382290c02007c0d682a512ee021405949778ea22f5a413c8cf180d08ce5ce8053073e142428b800b049603e406d8037180e2e74029839f0a12145c005824b01f2036c08d8123089200b42ef851904520e8c4bb8827107a19f41018387184608cc44289d0973b092c2248229173a00b40688ac4973b092c114819a930f26640164123849608a40918c310c0e0ef460a419b984e2662091c24b0a821bd4091819b073e209c4cc89868337092c1148c148247092c61885410dea14241148123073e0ef428b860b04be20f44d082030df1048e618824b0dea1124114805302462e745bf81df12ba066c60b4c31849608a41e28c1580a6305437a861b184f142c3804c1784be2dfc1094c1583be1bd2601cb7f05e12e0e4d086b28a1314244138b798cae2c42284c24b0a1211241148ac500a52ac62c18585007529b65c185b2932f1ae41e08b788497092c1cf897b814229b4118803a9217242c5df495f92be14340d282f503be07940168101001e319460a424b8496014c114897b0ace265c60b49b3980e265e28682ee92f7092c029822912be10f428681a512be143417a897b03be04ac007802d020201524bdc95f0a1a0bd40f28c15001d257e28a88cd85d2186a125c053141e077c28880d70a1e108411482ed109e083400789bf136600ea09cc80f0fca0ab41a586fb10821ce409c824a8e0b069c55842878d9a265a0f0c1db005906960f382f48247014c11488cd0246112426886f515aa257c60e412380a6233409183fb099e069453d823c83830c645ef41a58bbe0f3460e4123919a135c03b800f00a6233411488ad15ca135c03f807703c225ec601843d0a1e2d8c4ac83c7003a182c0508443184e06140d2847902460704382828d038e302a0e0c60b06320a1c60581c1054925ee61385df079a26d456a897a984f309c61c41e1919a014c11484d7186201dc5728c41188629ec305801d187a02842c1800f034b061401d81e1034a095c17682870391310e26b807f078e300a620cc3100ee01fc61cc607078e2b5401682ed03b6003a618c07f184f0f34601cad5174f25ec01648cd80a608a460188cd174e234260dc293015e0a3260cc1730bb1305e48586149807014c1148c03047b08f4604cad9001d301e30a82310cc52e9e2ef83c915aa2e9a601c43d067a2b542ef8ba785da0bbc60e81df15c5048e09180968b1300e42c44913846229b44894b718ffa02a61e9881c80a7014c2ef80a916e2152c46886030bfe15142a585190746305c2a28449184d2dc6054844900a6177c5b885ff0c02234426885190a822e9c6038c0304cd301e3ec87e913b2204a601c90305252dc6054851900a6177c1148b7111a2183437a85410d9e300c12d881d12060b141c14c03903a240c598826696e3112428c85df07460f2c3018c23187208cc4428be513a323f43ee42678d5230c43db88df0f9102a602980a90d7227445b8860104ce0f343ea86b910e21d4417b87c30fca128c1348b8703a624a430b4bfb93d21f925b8c6b10d72274430686c7134210f43a88c5a93a3180c1e485ff0ea221c42d284a313a129a61cc89a792421ee2441c4eb15c916963eb83990f89167e53b87d083c71f643e8852f0f99048e09581230a2502a602981e314da0f3405485df045229a42cf8b710c2e31745fd858b0a21167e536859f0d9a2dc430b8c5d17f6144444184830406097c2d28386910707a462a8259180e135a2cfca6d16e2185c62e8bfb0a22167c26b88830075167e2d0859f134d2fee55c8c5713692fae067851094d3014c0f18a6d079a02a430085df11ba300c5348ba797ca316a534c8dd0da6261c4d3cbb10c2d261e32b8c5e91bb16142888c45023619e433d85b683c7014c05485ff1826306430a861b0cbe02840f1461380f6135a1bfc1d904a6084a054c8dd00a6177c114837f0c1a099c05482c5079a184c367868b0706095412d802d130e050c4c6c7770075184e3068a5d18362e9c0078b8503c605c2054c0a90c25043e210810e922f15c43e8461397ee) (ReplayFast.packedGroup 6 0x162c2c489d302df06b415240f3816a182c04f80f30c3e18ec33f868112fe1bd40b781b714ee20743e187d5105e1f94068831d173d06de37a874300fe2fb20b7c4e90b7603ec0da40f381e602d4305809f02a6002c0db87b1103a05bc53b87c30faa05ec15886c30b320d143f2824b061a29ac142416f903a203c005816f0d7e195c49786c3068a21ec3ea84a314960afc42d85190d1626ec4db810e8b331b0c1a2815316fe1ef2125c5190dea1aa40ef82f705d906de00580b5104e182a079c0b50c16027c2b380f317a5054e31c841b09360f1c2a4844e821f1444577810f09b631145f740f389d2150443988f114da2974577867f0cf21b34079811b0016054c62e84d500e301c4007409f816a182c04f87b1102a06dc31b800b143e23b43618345049629dc4fe87d4836f1ff41f48665103a06dc21386390836126c005844f027e1464407892f16421afc36184ad0b3106de40e87fd07d219942f68a850fca06dc40780a9125e2c8435f86c3095a18ac2ccc62d044a16620dbc6cd036e2b3430f86830ce61b0c3538b4d11c52b36366849f036e16142c182af8d7e00ec32b82ae950b0adc4f487d50d860d143de82f715aa1a9c35487c3155205ec229c4530ba9287e31b841b0936153c22749fd8f7a2e2c5e149a78ea21ae24afca8713cd233e29c8a84846725fc119487b95aa1ef617782ed01a2287a04fc09f0eaf23b45e9471f919e1f9233ec63712be077c1938977159a2ea41794371886e23f204fc9a7016a182c3d8881d013e2f4a111ca1d0d82086411081b2813f159c0db87e5056e027a0dbc49f027e1b3443d86570cfa197c33086c100760d140a4838713fa16da09fc6390016277204fc58f07d217b457087fd160a15fc2c084a700a61bc4411871f0eae08ec1a483710d8204fc11181b7013e027426287bd09c9014e3fe83b30a6e014a570c62d164d2ad62b9857510521bc429a83110d5129a621b85d090f7127c366887b0c76120a43dc02d029e21ea513c85b06a62b845d34a1f83be00b24eec6390836150c22749d186222c4c35449b3930e283a4d3c0b51029257e4238a0e91db1514476490f8836113a120c24115e5243621a86a492130c5458148c38a6618ac3524599804a1bc43b38829091a04342cc482789d2209a450c5ed07462424005488d84022cb2430cb210a5e24bc5258b6d0d51214e5828a969047160441486f10f7714e444886a88f1b0ecc31585d08497233c1a284a3064a2b6c44680d901a2227c45688470a96080412545dd8d9a05444614453897e0a1211ec2b705721e32087c07709b502d64af80b50c7a17a40b9810f047a064c0c3819116c2211c20d8be70f861f9447287d4847b257c05a863d0bd208f4087845306c605e42ee87730c36106c5f38519108e152c0f585a50f7629dc3db87d117c2130c47085711286019c11c45dd865e06544238a6488a718f422985dd0ee6185c32b8a690fa91776106863d031a1d4420d8b608a7b1f3449087dc88c3269c3db44538d72287c2a286d4821f02d431e810e847b02d44af8647021e08f42f48195031a211c5b08a6508361d4211ec0b512be191c2f4890f0d62287c1068846835714e429b86ee82df13b441140b58356257c05a82c1032614f42f440b588c206ac11e80b502de1832173c091001d05be1f4881d12be05bc32b8453168617a430a8195031a106c01682e7001e2fec0398c2885cf195c2b386bd05ce2fda22bcbeb001d114e30f85dd0c7e2bd45f287e485cf2d0c2f48615032a063420d898708a6003a0b7c95f0bda1b0449086bf068a0d341a7856702de115c30f8b430bd206540c68b61083600b400780cf136505be2b3895f0fce2f4415f82e7168605bc2f482a5032a06344c38aeb001d115e352866908ae10bc2c888a10df61d8a230c23d0fa9114e5f5802c85cf177423041ab847a02d442986030faa29dc54987bb181e169443084a7069a0d3c4498a810df6114c564416f942605bc0d582e690a708f43ea886110a62072430c86104d21f0a429c95f047a02d430687d5068a24345fd87c3058a09a418188691232214c30f851905662d0c2f48173030e06fc141800f054a015c048808709b623fc3ca490d8ace24343e188691232187c28c85e90a1e14440c3819108362744007490d95de2d0c28c890c93a3033c01648618f86289c40e485390d2214c43040b592be02d431a85e9032a08f40c68b61083600b43a184230bfe003c3fe80cf00e60154043829d0122250c47f828f09ea203c2b380fd020a29b24d9c51100e6041402a829d051d1d0e03f89d0816b08f430084f90faa29dc2c7881d0f621f0c181891910d202d415889dd086e1b04361889b13961d0a0b7c16f142526ae181826905b51e3e15882bb0f1d26262a0888292bf176c005423d821e1db430f823d103a034430f895509972624179423d8a321a9440e420586360814176419b96fe2e7a091c6f50a21043e005810f0bd2048c265890f1686066c4238a65065200b420d823c833708344d5819b14c9243e30086790ee6185a265c4cb0d61062e1af8b80825304b42c54123915a0654423410f824604a4487810f180e108c283841b12be26ca094c00b024617a45a1812918122d1c20d842103ce062c30b8a0f005a198c5fa8ab482530364485884f0a2e26ac5fa841b084200b4094803a968f))) (q (ReplayFast.packedGroup 6 0x1b8433486710cb60d9441186c287ab03ec07e828e870f237c28c84d4867713b457242f1805a0bae0c78be484f7129c402427983be0bca133c22f05dd08ce12c8661169907be5bf8355070d0766425869e8307002404141398dd61a0a019c139006607640f782330305092e10186b8846718dc00586c3068a27f420d844f0d121ac20f7c8470a0e1afc32b877483b304e4019867d03071f544f4871e82731d5c0194123817a303208dc2f9055a0db204fc7d104d21efa042c62d0ba607e43534033816a20540198267010a17b435f86c3044a027c40e87d5101e27a44648a87085607bc4208a3b08c6294c451809d09cd027e01980850d861afc32b809f068a060c25140498f6e27a43dc4033903a00cc09182670236021405a809f0c0a06bc33286bf0d86195c1a28225049609e40ec87c3101e1f9421c81ef125e2a0c18682ad06961bc438181390e76118c5d1804883b3181413081d909a613dc1688b7f070202ac26d41d98c72106c5b1844f0c320ba434486f88247046c04f8605016a036c37a827907ad00ce08d8085016a027c09181d9103a18142a082790246163c25c81af0cca13e435f86c30cae0d1411284d309d608cc3e1879d0fca10e415988df105e10dc523803312de1a744494279801629ec388897e83b3036c0ec4267813e18143f8423384c21b345bf83870b5a053c1194033861a00ca0ecc6f510f620f401682eb0e8612340054183858a098430281230d9a0e241c1814f029205440168233003a083424b81c9035200ea08dc085016a027c30286650bda046c3f888150ffa20743e1843912121afc3618225028a1bbc3bf865d08c611641f641458e621a6457f403391be0d2c523803301d62e92092c2790989046e40e811b010a02d404f8605028a1fc43fe87d508561afc3618345044a128c1a781250152203c23f86a8828b09cc30287ef0ff61f4c36189e9068a30fc092880d13d62182092c123024904fe215895e824b098416586cd10b60e0a091c49d027d046e04f80db010a1afc3618657068a213c43d40f386322cba06dc63b099502ce0c78b30810b02144bf863b0d0219fc30f8567016a027c30280b30dea048c28780d581ea29ec26d40b38ace02cc40e811b0d4902ce4c380f2810b02cc005856701aa021440e40d58dea048c287841b15c6136a042c0850166036c06a84a10237203c087c52f0ff90356087800b0ace16644c3802d17d6159c06a800e81b702cc04f80db17a503565ab897701aa00ea087c00d172d036e00585670b32261c0168beb0ace261c577800b0b3200b4302800f01b619e433d80f38b6216dc0a684f481b725dc0c2860518ba051453684f500f22cca06ac66118b902ce00580850ace02d404f866503d6035440c87d301b620342b98a87016603cc3e0891910d214cc2e040f38fa600ac0f580f30a3214cc087895f125103ce0c78266816702d43e98819179202cc48c87c081b71f4c0f5866503b21fec06d87c1123221a448485370b81036e3e9825d01b62bbc07987e304f62484178800e81b714644818c2f0d9a16a443b40d5810a159c05a80d503b22f5405a8567010a03540ec800b013e18141ea851107ae036c02884da81b71444577825d004e00ac00580db001e3114092811b030619e419d838905a22aec26d43d5810a027c28c83d509431f5448c87c287ab063c28c826792062cc20ecc02b0a8221cc57788dd18022d9a06ac0850ace099c05a809f0c0a0f54577825d004e00ac339800f0a22143c4b380d508422dcc4cd84a110c6302a059c3d515de027c12e802b016a18140c787050a22143c06a842116e6266c25081d90166302a382c00f0ce70774382426784ce021404f88f70ace19cc2888a5d01aa00ec5b981d90c2d19ce2b38aef04ba242c366800f140a25dc33d86610ce616da485c33b001e060e0c181dd042523de2b388f701e7063c015885b01e60dfc4cd48f78ace2bbc13d800f140a23b632b876789461b0213dc18f0a22014410b4267810a027c28c827b04ce2072341c01307e519ce0a4803a84cf1464133825d0b52097428c82670d9a1aa417b892c8b5305242d48b7317e512f61688151071509ee04f8605010a12f40c7825d1206084c0ec897704f512f63fa8801076223f213dc03b01e6071e3ea88850fc903ce366814910ed02162b380850c76207430f86a50a32283a042c0b501e6027c2b3800b038e1f045e688190b3226cc04281df04f6146425e851084f7237c35486730fc5071e2b381c7179903ce2b38085013e09ec07981df099620743e186830a32144428780d708421d9a341c02b11be1aa43f2867385ee19cc60b44bd94ba035c3b3427b813e18142f686830fe21ff440e80a907621aa426084c905ee015c25e817304f60a4c3e148539216278c01d4085884625dc42f8084909f00a45df483d96a200b2341c567013e26cc40e81df04ba20f4341884f0e0a003a341c1df107a1464341476790be00ea341c903042619ce5748183001d071e00581c70b3312744ee41c78b3207140e38ad689970c8412e84ca8b332b544d984cb83be063c109448d95aa132a169c7a9036f0d244294153804a1bc43b38829091a23da04fc0b5013e2052079c6f5141d027e05a860b013e054c079854b10fa18dc58a800b0d72269c26984db0d8e13b451082d3157614443bb8009009e) (q (ReplayFast.packedGroup 6 0x1bf62c7805a8a0712a428140e19766038237cc6c7176e24fc32646eb81b2214a0abc4ed02ad169e2d38b4c802b09cc00a42338b4e08ca35bc26918c51ab61628bba8d170ac45314689857e2302341c39f155d12de10884b68d030b445a0467f8c7a179233ec63512ed19ee0208a228ce718f42f185918b22179232ac6ad13061d42304c193166116b625988ee8b3306345694591982615ce1188aad0c350566083811f02b1020e02880f5010514ee1968b5a8a3b0e141c5835904c9141e01b899e899705ac00742138322084a22dc88b0d7111660c9821687ff10cc53443f9832227da0f9c76d03e50d961658c2c8543096c1c041f397ea185c55685e883630ac43c3414d829e16da09fc42312f504260138742816b313c26d407585fe07cc49a4033816a00cc40a40538d3a2802019c5ed027e0534019881b016a181c02981b1140e01d4084823997a61afa084c053006606c42f680b50c0e0fa409f814d140e1f0c3ce881b00ea187c4078b2504721ff441a80df0cb6042434c85bd159e289443241098f8617b44078b25106e22842e8817d09b62f4c51085110eee162c08489bd0a3a210211cc80f106a0acc40d8065154e0ffc3ea884501a21ad45cf86d480eb20d406f87c30f3a187c35084f90b1e08e43fe84e9036a209c0bc8a21020203ec03a83a3077a145428385d9001e18440b982a1034908e6159806504721a6434d8af0847320dc2e8817d0766116c0128459109106c6005814d027e014c05a80330c0e0fa430481af0f861e74159836507f208e45f381b087f30fe441387fd11ce129c5be87d504d21f3c2e4890688fb2f3c3ea43ff856609a446485f711d221fc45e890703f228320d8c80f0fca1b540d886bb16f61f521b2c79d056614642a588470a8a1ff40f5880f00ca238455384c9095627b41d986eb0dde005c09b80a48473106c265890e83a704ac2c5414d816a00cc304860700a605340e9880f10360b441b1809907d211f41ff84ed07f61ff45e984a709c608e4043853b106a052c4b28057098a0eac43f8bf70d7e2b3c08b83648a77243c5f3447d83a6203c40d82d106c6006404c8bd3047211f400588a1106a1a640a58ab688fb134c3fe88ff094e021c27080b907b204c423e42398a32152c42387fd03d615c44a188f90b2e039c11c44cb891e301a0e9c2d10a8a1b2c0a887890b0616145dd803a829b04fc02980b50066181c27c81d3029a0bdc2658835108a0404595853a899700cc26586d503a61ac40294209841a08240e444cb829a0bdc09f8053016a00cc30384f909de15cc41a8845099614ea2b9c0b50066181c0a682f703a604fc02984f900160fe45bd88270a771f943e187fd09461f54156826904fe019c49086c30a67226c37e414d83a6014c019814d05d71b5435a414d83a604fc0298a5f029a0bac283c7e50f86128c3ea82ad05f209a413f8057142e041a265c07b03690bae0138029141e160c2c2803b06ba1ef20e9c13f00a6211c2a882eb064e074a22bc7e5055a1f0a0e9c1d30ecd0bae01980530a8a1b542a8897c845f11cc33141d38cae1f943e186770faa074c17c8269170d04fe029813f065e22ec05a80330c120b2c30383e90bda0bac11786b90c3e2c6c2e986990b7a206c4078bd30f3a21fc35f8acf144a0d9632d886485d70cbc1b2822f8a9e0bac423413f80a600cc11786d5027d08be05a80330c12181c0298545099608bc283818509461b0c2b38aef08ad141e19b8b3089ab18440b8422f8a8a00a401389fd107a283c1178ab08997151441a800b0d72151456187510d5a0fe624c890e86cb1ae46028079106904fe5af8ac28233079c5e540858a5e2452029c0b5102a014c01980b50c0e0fa440d8085103a188440787c317a61afc361887f0d4a25d421c865b0a661bbc4208755022e138c27384b107bd021605a80330c120d9416585ed0c0e014c40d881d0c42046440780850d8621fc35286a7068a14cc17b813f0d161f544ac82ee823318841fc86a50a320cea042c81d101e18842b98575122a164429985350ce219a4353821b03ea2102029c0b5102a0d9401980b50c0e18242f68119010a1f0c40e881b0c42163c27c86a50d4e10e443486bf0d86146417b80f10faa195c32d8659068a26fc265879d00a612e452384270f79132e168815109de006405d80b907022d1412a8ab115dd021605a80330c120d941658607103a206c31081190bda1a9435386bf0d860bdc078865b0cb2132c3ce8053104e002c1e3893d0ca9014e3fe805311fe045c04488411052252c04244cb859626240a884ef00321ff451680b88233207440d858f06c60fa40d785ed09f216042bf86210d4a1a9c07881190cb61bec39c8769099612e429d802312e1132e2bf85810c421a9435381190cb61bec3b187fd00a6208c2458af8823303c433586690d8207d4565842f0231128601284598ede14fa1b2c033016a0d9422c8814891b14cc35244598bda206c40e87e5101e11643108ae10d4a1afc43f86c30a6614d432d8a9688b3203c40e862115c21a942c885330cd2196c55a43f99036205440e87fd015224521b2c0330da202d4303836508b213a42a08989036a134c03f83f90d6d116640d8815103a1f0c1f6c8310fc90d962c78033016a181c1f485ed1036205440e87fd0fca245429b86210ffa129c4498ae10d4e) (ReplayFast.packedGroup 6 0x11cc30d49438892136249ec35d1465247612385f10365240e1ea8154918b079c179414d8d9a053245fcb65172522262f285e3032a2222450c07f0aae135a107c20f03310d5e1ab803a912b0b2c4dd885b077510ee21d86148197032c28a488f82a213bc48145b58b6e16d424f84f4911707fc132488789d228d2318c4ef003218c243bc4eb0a41213e0bb8001154e09f407689d4816b1bd405a480b8d7e0894361480385a2223a3dec603114d1c5631e86b10bc6112438a477f8896134a3bec4d309ae112c57140dd864a037456d475b864a219a380c56d13d11b9e21684c088cf18f42334681895e15dc214891d09c118c624f8605080d188e130860512a5158e2aa8b148a43155426b450389d2155451a44df804e077c33b44cb8d9226521cfc4eb146109de03f8ac0838b12dc08285e908920e7c619802c808712a452886a5098207f407684350dde1b94012870d0ea61df4265804300d209dc0e2869e8087000c0218afc899712a42608435076218c2252c0030082140c180845d88ba103a202c0270ac5013e3c0804f109d0d0e380834305dd0fee2aa888a877724f4016433d8c462c6214fc195005904de290813684ab200c40588130a3620020e2c7b30c61055e25b8b8882631b9c3ad84a711fe138448f800307bd02ae016839512a10246252840509da0244098832f02ae0fec1fb80ab016600b2055c2d11182218c037829f001e02ac19782d117ae07141c0835b112a00ea0abc131065e129420284ed01220b4400c815704b60954016833d00de0a7c00783bb183606ec236c35b05490cf616888c082af04c434484a50d02063c01682d10032073c098832f080a01bc05584cb114a11b41dd413181220b4426f805712ca04c422c840509da13bc0ab860500660cf43bf88011016146c45f477f900627142cb44e58c4225821ddc3bb00760f844b3415789be015c0ab446d837611b226fc40509da13bc3bf44a581220b4403c814b12c911b61ad8876880b02444818405028e1292202c46d0032250c202803309be096c016848f082630ec20444df8122006416880b7006601bc4a181cf0d0205ac007818f07c22ebc0164405880a0244481813100320b4405b806f00fa015c46284e50f7a228426f47bd85a200641308495039e1a04203816b07c2003a272c6030c0a137e272833d12be1ef43fb84df153911b6048801905a202dc03e805712ae11d423688870801257e3de8597100620024abc0190122240c0a388c50b15101600c82d1012202dc037807d12860a7c0078903028e10141f084a590c600ea202c01905a2024405b806f00fa250c14f800f065e231417883bb080a1004302848f094a111435c494385a201e4053c14b13150246168809312ae25dc02b8079014e02444af8943110f0e8c44387fc92bf124c24c803b06b225c24a1c0191286255c043840107b224ea048c957012200cc043895e92ef255c04880330c0a180c4a1808705a200644c58689026205442724957928601f426c836508920cea272c33d09ca2a443fb44e5867a139454883d91016200c54789570b35257e3fe89c511fd24ee27287fc8f7b129c4af84c2867b2044409880d1006245214fc185065e2f1a048c09312860b4400c829f12761ef401d83e101220cf23dec2d100321ef214fc94305a200640378079014e25dc5a2829f080a0f8401d87bd84aa1ef24bbc00d06790a7e5a283bb10b600b412d829e92e3216c150802c92cf123c201494389da13bc04387fd1286203a4afc8030a36202a14fc1cf053e0e02452c039006a09540e788a5070124ee16880191316101c202814b0886216c5d5802c867b003c151c185034e07320abc2d100320a3c1488365030a055c0e7825506f602c4049803b0122003c1f08bae82af0b4400c8157054602c20abc2d105220614147832d06560c641b285e7003205440a382a302ae06a4116803b091e0cf4201847710850cf619e844b16c124b6159826d167116e623784790b7124ae3b685e9032a06345b0843f005923d60ca85e486e310d41b847a78f4e0aec3c947038c4e23d2370c6e1126506ae54081ab0e0524a606282e090f7064c167828c8fe719ac33488b5047d11560b9805714b10d061a088170be61fca1a0c5ef10f50bee42c81910059084611f86f105f60db204dc52f125e23e451588ff0b2a165c22a809a81fb0e0c1c48b7f10b6084407e83408137042c04d89ac92331fc42f98814921f1fc42fc881a921720743e188690fa9240e168899c91ef06342f44133826626f2216c433085a1652477c227155923762d6869e91770e5401686b9041a1792450c2cf0bcd226e2fc87f091171c4c35a487b8bf21fba129c31b04a60e0243bc147125521ce5bf82ec90c33074190820105e5214e53d861c909f24ec3c0484b83be18ec30b46eb84ce1baa424c3c916f5211e11382ec907b0794455482783be1db430d4823821a0dba3e7c0650505095e12b87bd8352073a133c26705e51e2635c844f16f51e1e1a982ec8eff1ff45b888f88eeb19244a8476f804e065442c476995aa2b5c147819500f200b2005c5e90016179209bc1370b2d1d5e36186bf068a195c4df47558c06179a3a1caf5178a1a92398c6cd04b218d4330868e894b111c252471f84b60644340471189de127c4c7470580ce14c4261470395022b220abc01902ad))))) (q (q (q (ReplayFast.packedGroup 6 0x60449a86a1056223943d88601043a1e6413b87930cfa1cc4050803a843b0d1416a83d30dea128a0f8c26906060a0c43481f105c2010405e8a5702260d1402286a901de187c0c08057126a1a8415888e505661ec403587070e2e031427c886b043a1e543ee86f504a90b1e36682c6843b180416a85e50bc6061c1e28c3505ce02543cc879316e61b34341404584d20c0c14186a901de24d410e84bb008a0fc4159806a87e30c0c3548869086e09a4383870d0e2e1b940f88a5705c20d3c27e80c4843b0c0c49a82b304d20c0c141881506061aa40778869086e09a421c83f10dca1bdc38d870d0e6e1344511852511b9060640d8169928a19944348621138e0c0c3548169002a060407286b7043a05845178734830321a431083030d5210dc4e382690dca1bdc0b1871b0e521cdc34f8181043a012c0b08bf891bb242418186a910d209a425d805f0d3e031408988dc82d30c0c3548869086e271c134893505060acc07786e50dee1c6c386873709a212ec02f869f11ba0d341a78169125123764d588b311ba05a24a2c3030cca1aa44348437138e09a4528852b0dca1bdc379870d0e6e005425a893505060acc26844b586061aa42958869086e09a425a8944811b02344d5421d860609a416e86b7043a02324a2c1630d3d24363ff86210ff503f61c18bbd01f9242e3008261058a074225ac4fd096a058435b416383f62e6c0b148dd805e0312365c16311b90ebe02b828302e6002a0b1c5c702c50e4e1c98a1a83eb17642e983af0dba1ecc07481f50ddd0f7e36589cc876f0edc4e783de8ad70ef459184d883df07bc01d4481890215ac2ca4901865e2f8a137c5bf04dd234631e88670e2a298435881c50c062342074c0e901da029243ac00d0849215e24c885187921022415c4d709a601ec41a8996874f01f41d344258c2e186c23984248317062c176408b81160224415467b8cf6099c4c6467b81ae2142104c6e900760a840d48208868728841a143a7852206541d3828e89a301ac000867a88b7116c4a0833509a1116e22d839500fe0cdc560445b90ea215c22d487589b6215e1e689a689a325040ca84d1052520e61e285e889a325040ca855f072a13442f448378ad2278454845098a3e1422416c52b0de515e61cc87b889c712bc2bc808b09c5010e29280428e230b3c4b340b780320a8c24f84ef0e2210241ce806f05ce02da412c26b0301208e1a588228ed70b0c3b5481f80e202da3fac6cd04c2127c5a747a18a5625ca3bbc58116111ba61ac89008ac71b3442d83850706053c12f802c89931b1c2b14139804610dc21780d313f204e20bec3b10be61a642ea86d902f605f40bb89ed0dd21bbc21b843109920fcc03280128e8715f41a586c28deb054436688028b93172441c41578d6a055c56141d982ee07641f842c782a20b1c1c446eb8a962f72018c4a90a0213fc25280c30062103a29cc53900c7018c26146338a6e243447e43098c4a0c240be86dd106d18761a589448bc3196c1a486c08a6715d408685968087010c52444d585621a2c14082850ef21a6c0fe87ea853b0ac42fa89f90baa18cc0fe8aa8853709b402f828083b31a6434e81d881a7252c2e985d102ee0ea2063c095018e30d203bca030a65003e03b800e819b033400740c7818e003a04bc0d3001d01b6036800e80df01bc007403d807a003a004c009012d09de3ca879714a21e820f1c7a50f92277c3eb410989522702067c0191049032e5fd87d4816b015c52440558c7a207402a80b50c7a032c3b6861f0d4e1a9417b8519021209dc06781e2821318d43b68055016a187c31e86a705ee1b3c15f83d517ee0d141c240cf95ea1d0c3ee40b58c7a02d202ac63d00aa02d6065861f121502864c380a080ab1904065861d016a00cc4c3876d0c7e042403f85e100aa003c2cc829301ee0a6c26a851480ab01fc0678ad1053a015230ec63510361ff431e881d01961f543b680df0e062a042fb861d0cb221044f389448c3b1afc360857f13cd0bd62cc80d980e60a3a05ac423078a02d2065c0d90eda034406585850b0604a649e803a819704a406c876d01a2187c0658a670eed04a631e863501b21db40688641103e204c30e88010dea14543bb861102520bd230ec56701a2187406587770a32040c47f88fd120a021c1d187f500aa20b2065c0d1127a00ec4c0835f020a0bd430880ca8c3b06940f388570c3a11c40c540d98eda034406c81a5118a04142898421031503663b680d110ea190431e8c1f01b2003c25b81030dd5036660f84210a2e03e406c802d1412003a4b8c4a71125082e0a884ef0b65037608189410a9601dc10080dc81ff11341c2838301fe082c016409b9016026a1fec07d07f9044635a8327108a044235ac6b50abe25f232ec02f006219724b3c07d0f09047e1c58383023e2aaa329c101041a0a2c19c41f796ee25043298ac681eb196c0fb4095812a003a028c32514b20bcc02880f501b925960a886cd0715211e2ff877484cb021c54c41ff870209940ff82ec84cb211c132495f84b22ee2099c597026616524abc079149924ae03c82c3051d1d6e3ad863d1586219c3a58105125501ce039800e92a7020c14748ef853e0a32347c2c917411a0e346868f092e1a0c477861881432d64050430b953e0a04553828504da0c2c3bc43a98db60ea437849518c2e) (q (ReplayFast.packedGroup 6 0xe0206ec87d0c2e186c5fa822e80a30cbc1ef89cd10fa04340c38bcf1282077c5c5805106ee03744604187939a18f441a8643137601fc44a837714b2223456d401587be203c43e8015063e04340c385191036201c49387f0830f21f41ef8015063e04345e78a650c3e201c0fa881a821b152c52f80d10cf5005643e881b07be005440387f1021a06fc0c3410d87be273443e810d002a201c3f887d514ee007430381f50c3e067435c81bf8a32249c4074015821a0e1c1ef887d06c6152c0df86b90c3e1f543e1881b002a01d6159879c802b005440785f7119221fc37d873900ea19c424487f080eb01d404641bf939a1abc3d1887110fa06fa0fac87d07be27341c387c30c0e043400e879d03ea06743f8837503e90676198837d06f206721bac80f091215b443c867111620d1416289628563248c40741f58566203c3f888150f6212240bd80110ce224b40fa410d90fa206c04c83df06c6203c3f88bd3120a22c4075886f0d7e196c08689ac837f106c4894187939a21f431e82b114ca1834199837506f221c41e68a610ae6061c0df841909b601c416b82a4870f21f42f682b10681029e03d80a685630f7c31e867f0bc60f341e288710dd6109453282011281081e1588206814f0b4405342c980320b3c4ab8710840f05ec14041cf861a0a1436e80570baa0e8c1c340c58bd203140cb41cd80320b240e7803b0352073401683c70812111426940cf8126033a0e7c0190592123c016846b077a07340d382e7103d07360e68207039d123e1e3848f08111346164898a816f181405b44cb8cb220a225dc103066e0a3a25ac5670a262712096c12d16950d862838360880b00ac2024217830a085a228c2cf17550fc600784d687df1aac3098834823f227c35d894104be047a1e9c81b0be21ec21dcc07d059e064c14843af8582179a14fc29f17c90c0e24e844e85c3194c2f442dd89da137201cc039058a1ba445b42db95aa099a163c0f1148d09de1068189058609da141c18d07dd05d657281c100fa250c0ba427f8ae21f82062c16d018a21d213bc06f051d089e113888a84af202c49789e484ab0bb41138380843b064c598860103260cb442c420b83261d2c2f541fb83ce077c04b80c9083200b20f8c60515b906d6310880c833f14dc0cf401794e6005a0d8c31f0995060635388e30d8105a613082d1167d058e066802c82c3054416284ef0c06223c00c898b0e3e024c42b802d0202040c452803b0926270c105413f85821d52089c193120103f603e8b35031e2e42072c3bd09a5031621f861a811b2b2c1244055859a2592025c0550066229a022c02d16ca2272005c4e91579000600581af008a2424000400b8606002c35482731392016c0d88256808b0c0c00586a910d2187c022826905aa06bc000853501ca272c29582dd0d6e0acc15687df02c21e4c3ee87e109d604fc0c08c3e800321a418186a9086e01140fd82690dca058c38d8000801703f418182690d52002c025853501ca06c416e87b1068a0984163880e809721a418186a9086e01140fd82690dca1c6c0b4805b035e058c000c69f043a012c000816105b60b841a780c48097011443481fb06061aa421b86f70e6e1b9438d82691446012c062802f022602320b4c04510d20c0c354843703f61bbc00580fd04d2163c36681510362058c34f87b110060d144d588b302c213f44f68a46801721a418186a9086e03f4022816904d2005410e800b036a12e4484816317d21a7a0dac1691022202443483030d5210dc02281fb0c3e09a43ff8a4709d6039435b8161027e205c0c0c3af036904fe0fd85c714461a7c39b84b309621b8a005c169002a087443483030d5210dc02281fb04d225d437986ef0e4e002c0bb86ca8017202430f81730016205a07ec169060609a407e879f002a087415988bd030103f607e805b035e04fc10e83030d421aa412a84b903e21e5a09fc0fd00b60c0c35488690c3e01140b984f9006604fc2f583a304fe09dc51c801d121504fe27c830301fa1aa44348045027e2f242e7827704ff14bc457879884ef0c0c3ca81f1856606061dc8180827f12e407e88690c3e0c0c3548519027e016c01984f904c210dc02281fb02e609a416281cb034e00f40c087990f3625d40bb85c70de613ec36f418190d20c0c3548437008a07ec0b48269056625bc37286f7148e170438d873702ee288c46480c481fb07c40c083030d420b5435481b101fa095e4e5825681fb1b3413982a701fa1ec212bc269008a0c0c3548869086e058c34f81fb0b1e09fc25d821d148d06c6022886903f60c0c354843702d206c20f8c58f008a05a418188690d5210dc0fd81f1036306c415889cb0b8107c60f8821d00661e5a10ec04510d207ec18186a9086e12d441641f1808a21a40fd83030d5210dc13482b3117a25bc52384b50de506060c0858f08a201140b4830310d21aa421b81fb0066087425c81f10f2e14ac2e086f302f612d20f8c04510d207ec18186a9086e09a4159896f03e2291a10ec04510d207ec18186a9086e1a841348277056622f44b787f703e3279c5274181892e1b34434861f0cbe1a3207ec2610dd20e2407e81490fea00ec00e82568143125c4c88695132612dc33a404584d20c0c141816910d21aa421b80ef008a170c2e0826906061aa452b81f10f9e14bc25c81eb008a) (ReplayFast.packedGroup 6 0xccc05540f581a21452060c4870ae217e424480c1116221bc47f810b073603d44d64619895e2acc4058777159e119443246138a06221a2f8c50f097d17ae2a5851088ef0b0c3b444078a12144c01643e7880e11dc1f345e781ae14c428845cf892e145c2db45c98a1e22b22e3c8470ede2e3211ac3bf0156052c11a45b396ee1acc29a8b7a8b2f0f142f145878a86161a2cac54b0a29164e2b681328b1b126c42845878a6a00b22c2c6b30d6214d44384127897e049c28a458389da22722b7c183042d15ae2f185e90c061dca047c08f0075093e253857111f2224c3bb880b13e620a20c5c1e503150236046824e8ac309ac427409b8ae2026a2abc69b0b91058e1b981628aa3009c41344f989f216322a7c4f90ac1153627c85868a2b145440345118a22201a2a5cc21100d152655c8806883b107440345478a92201a2a2c54d100d150e2a888068a17142c403450d8a1a201a068c0d1100d035e06b88068a83152c4034417882e201a29ac54f100d14c62c288068a2f160c40345138a8e201a287c545100d14262a188068a07150440344218842201a209c413100d108e21188068837106c40344a58cca2082018c52500610d8629284a4846f08dc1b04209858a0822184c2ad06110116274804485f7180417d404b8bfa012a280c2bb118d05d6166817489fb17f44eb40b7858602da27dc02b10c10b7e16182de814f13b405342a385820a8a07fc4b701fd1386301871e84a70d5412944d58c8223d225fc50f100d12f628988068943145c403449d924a0f2c27689a30c950d96016807318220d940cc448f963e202c37d43d189b60cec1e8448d892e16c40a6809c82c7058c30b446f88f211bc2d94483889a1dfa23ec47b007504d609a834b06dd11ce251887881cb250407244538c36185c239818a888f1bc457344458c6a185c492861508d22ec21ddc6fb077624bc38e86ee87772ad41b5cb1d09190b7e3a8892b077507b61a38abf06d61c6437881ed05bd10ee1618751125623ba217c3470b2627a2216c699107d08f637987790e1608f2212c07d1809107e21683b4880b1ae417b8bb487ef1ae41f8c2ed03be25021f5c26d0dbd0f7e2ba865d0d7d0f4e30a84690d210ea640581a082fb0c64149828f0596066201fc03f0db504e61568309076205f438484c50982017c09c84a0874f077c49f430b8242019c2e7830a874b23e454f84c508660eac37786df04da28021c3cad5079a17a414584da837313ac16183a681cb03940dc437f87961dc20fdc0e507e1058e30a81e503be07ec01d8415083e058a1abc44708750c5e1aa8356859309841658382856b18ac37842ab81062e7a08ec2bf0dd20e04481811d006a055415242a981d6291a14ec88107e106ae2fb86fb0355095e27682c90675073627680a7039a033e0a380ce848f03b418b423d898a0484034423b912618cc420423585a201b405841ff9002237c3ee41cf8c36185c2838473046906e626984d7078e31520d0c533095a1d1a0b2c53304ad057e26b84d300f60f3445d4133925e165435286a9149610c45b640e78e32038a062c23d0f4d02764bf8b730d1a120c1fb802d082a11ea030c6fb14fe1bba025c2bb13fd00ce0a882c306320d4c1c286cd03fd001e0d78b6f009610dc30f80330cca20540bd82a90a32001c40e80610ffa0a6c04e880f0d8e1aec17b86dd08a502760bd8531053a12fc26a40618d720bdc36e82850baa015c4754007886e0aa40bd830d0c5a09f436e82850d3a09ac13685d501de1de41d486f30ffa1c2c36f806b074a0e3c3f88007101e0aac15a84e1047615ba025c0330a322054025817b05521b743f5404b85ee0c3458b881c806720540bd82a9035e206c1e98247009610bc184891d037200cc07880250ea601843f589f90d3616f41f585c9076901860d782a902f610bc184891d006620c4030403386c600ca030c61f14fa2072025c81b048e20540d783d30ce21884025881c80670594019404b848e05ec15481af0a320d8c33789330c3e10dc312891d143a23ec019caed050a057c07381a30e5a1bca003c4e9000e20540bd83e909720acc21c89db039e018449686f1004a1bbc3d9872b0e761d4c2ea83b5000a088c317400784e60f2c0258387000e02741bf80330c061014062409d870e207454980070aa6155c5b284e90096026413980010faa077c2b58424800f0f7c1c3881d07d20acc4ba837f0bda00cc30185ff100e1ec440d84af0ad2147c2848a9d1522165c09984ff011202740d08006870f0dfc02583cb07d200cc30188070f6217a40b983870a321554407892d095e20dc2b48a9d0d16001c27f43878bfe180c0258273070e0f7e443880e870f163c53b847c86ff229c025c61f070e18f41bf804b100d0e1e281881d0c3e1a9428c888686ff20741bcc961101d0dde15f849d092e1ba42b1437584c212f2144c3810d0a0e12117c4390ddd040e08185ba818715dc449819d0a021c6406140e38082038c061422b83fa170207dc0fb02b507d604b82ee837f0ecc29188fc835b29043d9419d8e86202c41441878f6617520b5c3b50ba905560b581ac821b017c033883a81bb11a430c4015802a037441a807f0d11037600a832f0d72250406e82011201037600a832f0d7225042af83df10fa2f7c06e86890c2e186c283847302aa00ec1bf822b0512))) (q (ReplayFast.packedGroup 6 0x2312057c1930c19027e31e862f0a1e0204118841b16f5023e34d82e31295020628786b880c7149c031405b89be250431e80e080931f9406480af011e03940ab80810092016c38087d480b7115c04f87d105f2016c300827d01f705cc33f40e582ae0204064854101f627a43ea40c98092023c3238925019202bc047815708ae012408886470ad207dc3f88b1f15660394257846514de202c5bd86af0dfe0f34202812384d60faa088c081101d038635c82f716f60f3426d80570c7502be0ab87c2811f020402486d501c101ee0bb85d48093055c040807b011e0fa40888049152a2acc057822502461f24134834f153a12bc232869f0dfe1d645144123844a1af44f48a9d095e11940b886188223055c040807b0a82032c07dc56714ea09fc48b8511068e048a072c6c3068a0fda03dc0c902ae0204047854d022203ec36a807b01ca18dc35c8b7b06520f1c24d815b05da136a0b8c003072e10a203dc4ed0b06135c5bd807b05d50326040854102221b5431b86b902be2dea056ca7b024d023e056808f01022a5423980af85b21f82056c541011e03240408157162a18dc35c82f7066e0ce449b8203041a1acc26d84d300ae13dc05680af108619e40e88a7716921edc22b8284811f023c07dc54112820c9c54a834507e1023e064808102ae18dc35c8b7b0652057c2a6815f152a2acc1a28657137e04bc07d84d709b613dc53d844310a6079417483e3186a11ec04740fb937e01c407d412f8832185207dc4f701f6288459182d709a604bc53d844310a607941f1847c82bf106c28a80f78d0a035c5b940c981021b5406485411282157c35a82031566195c33b40c98192020436a86b50d6220d408080f709b629ec25a80ca8193020436a81108103132404040498aee0122040c157019202042aa84e909a60ef4290815f00f601c40228a5f106a077432981cf02e1057e149852102ae28842aa85110ace032a040c55509d214843658080819303242aa82e109d60e7c43b815f09a601c403d85db0bbe2e1445f824b02e10b8617082930192155417080e102ae10f4532863d0196159c28880f7005a080c476861685c303242aa82e109d60f6a170c0c90aaa055c31e8a65064e2dec19483cd117e0b8426d40c9819213ac2aa815710ee134c03d834d106a297c19c82030d650d362aa80c909d6134c53d887707f60fbc415855c81ab195c55940c981920354149c4a3152903562aa815701aa0cdc19c883504061ac435984db0b3a0a4a19bc10101ee136c53d851481ab155435a826514f6035419b4265824e12fc2d084d68193055c2aa80c904ca288449e82e109a629ec1a68b55007611bc30a434d806e301a170c1110aaa16bc2d585a105d909960ab82e10aaa032435c832909b6265c53d8ad9069a099461a434d94f62332176c6b906522dec51084cf05ae24f43c4841500760d7c09740c982ae0b8408885550c8a20d44228643069a288406484db16ce29ec1ce82ed0efa183c0f285ab0b4211f2176c85315f60bb21a6c2ef068a2a52170c1110aaa0b841a68a5e8d9704442c183ef16f91ace53d861a8abb2b6403843db89a6057c1e685db16f9039626b808194420f6c0808327010203921edca5f118a009c072434d81ea034453d83378b3a1442170c55516f610f442a871314f21452149ca210a21055e0ab87510aba0a4c16e807d05c20c941fe86430dd50b661a387d08527055c3a8855d05c20c9414983db066e1f8c3c987e10f9209fc54a834f069a12bc137889310522a7454880890116252c1cb869f05b2141219bc3db02ae1d442138325066d0f6e0ab875107b60f1c2ae832509ff1b7426d43db8526055c3a8855d084e0c9427b829d02ba0cd419b87db0f261f843e4827f152a0d342578a91112629bc0454337952a1b2c559870708c625aa19ac55d0dba135a149c157066e0cd402286f902ae1d442ae82e1084e0c9427f82930d661f8c3ed87930fce1f2443785f7095e2a644b5826f07b6022a359c6b30d9615ec383c34b06920d1c414874515321b8e04486808d670d1c3eb42938526055a27fc157152a0a4e3a8855d064a106c093855d09b61acc2258b8882af0a4c2aa81570a82146436a84af0aee2acc27f865708161dea175c2eb113e1ae2149ca650d7218dc52f807f0052055c36a8293051e0b04371820e883b107424442dd80fa0b72375c4db14f615ca371c00d16cd0b863a883250ca20f3417084da8dbf0a7401646dd8836049a36dc41b0a291b2e55187908d770adc3d689d90f490b761e382dc8d6f105c007443d8d66288428a8511087a1672359c4d709b6168421e84be8c7717a40b9828481ab150452f8a6501a916a621084be89eb246c4094103805a268414784f502050e2e284840710b6097c31d85a90715072e0e481cb0c0a0072355cb0f001d0a562b9812705291a2e20d861a8d0b034434189b10a951a0e21186148cfb254418dc1df13320c5c2858c0284b7108418b421384b60c6c0ef82128543054431783170cf60c6c150467b82a2101c118841b16fe01b40164231846200ec29884be8c5f10842a8862e8997196c265466f8cde185233ac615109619be20d802c8493196c124406d81a22314083806d08461452144c64b02960c74144465d8c4e1bc2317c4070c4b1084244c517097d121e2b6851f02c9042e20d84be8157) (q (ReplayFast.packedGroup 6 0x164041805d0ace1ff4253803f145613141c78ace80b3004c197801502421aaa023c01300062404023888d0faa0146009835311ad011e0098901030a1f54009835300a2042a001c0470026046c001805901320d8c2fb88c910fe1ff42b880c10261000e04780470236013404c801310fe016453b85f7119200541f484ed014e000c2a0833510e2297a001c56d15221864001891e80b3046c3ea804d80260d8c16a80f5124615b432d86590d861d1c08b8a90808f023c023804d101a1e6c3e087fb00ca246c02c80f50fa501660328269117a0bfc127404d809a023c023880f10fe016407185750faa17dc3fe87c30f3a09a45018065117a0bfc50a40e38bde21fc36187c30ffa1f5452a879d04d201940ec84ab11c213142ab869e80b3004c18f80f5021a1ff2023c815008e013603a87c2808f046c0478bf7022212e4009801507d21f543ce85f710fe232437d8a550bde23cc3a686bd0f8609a4474833d008e0e4c20f40478ba2038c34c8059008e0132090c541077a108c09384da811717dc43f88c90df617bc2b6808b0f39046e047880e8223004c3a48a2100261d241a9831f12ba2e2c4a08a5f09b600541de80cc809b0224026408b826e12bc548833d04de02240458a4301c50436254851b1291042e00988331716020c0be41058a82039a07dc5a90a22035c01d40f581ce004c2a18535106a00b40ef867c81cf004c18f86b914be03d42108611062e235a071c94b0ba102b605684d6813f1e3c3d8404b8442012a047c1790025014e28d8481098215a454e89271486027c1db4049821a10b414040138092004c029808f101e19943fe80d38a3615b4254853308bd023e3f2805301a6094444b808e81a718dc07b80d30a6a057a069c93d16f60bbc179835f03be00ec01684210a8603d202ec05d0a22150c016409f8a5a1b9a03bc90700ca1732033c64d176e161a02ec5350215014e00986d50092019c31e875b10ce1ac408280770cae014c3f087b9124601743e483390dfa0834468405380261b5403380770cae1c542f680490eb6115c31e86b10a32219c08282f7101e04d4491892100ba14f43eb87b70672014c0f58203041a2544468866303c608544de836880ef18f43588867020a185c30a8203128d019e03387e480a7014c38240678092004c03b8457101e1ff43e1881b00ce205203bc0130daa012404787fd158614642568076811f004c40740818a36241203bcac300ee146458f87010ada246c18080e7033901de56185430a6a2d72033c5ef0612178458f887f03b220a450684ab0e0901765bb85b30a860e52009c7e50026156c37c866500ba1d0c25187d50f862dd4360821b02350176363850f1629008e3ea83990f85004e009802300ba019c22b863d054e01dc062843b0052156424c83c911ee113c509841905ce0a9411b81f280ef180c22c81930c12040432a83950415019e02e829300ba008c31e80130a1e020403382f70ea2023c065807708c231843e48579126a180c07d40778d7a1f0c03b87d480bb008c31e8013013e044406a805c80cf12641e4813880bb18f426f8617127e15ac4248a64804701743b388150fca0174009882100921ff425383e90b1e187406585770afe143c40d865b09961c9403382ad08ae0adc15c80230f621e7406f812105be20d41d1815680cf132c392857f0cb61bec35e8899067a019c011c6fb0ec60cf401183b3116a17642e885bf01a5017602e87e481931ddc3a3405d902a0324047805d1036004c1f4858f01c5055e24c81398836113a071c6c5094e17bc4b885e10df61bfc3b180e30042048424583ab0cd2171434f81230f85032609c805d9036017404788150cb619643e18457094e187403386fb06160cf202ec8151036023c064801307d2163c088861f106a037c32d86590e861bec2f784a900ba0ecc29185d908aa131a09ccab301930c9428785c914be191406880c904ce260428b803a81a719c4499824502fd019e2f78309094e196c32c81d90c3a132c37f86fb074a019c02f80d280bb1d8c02e4111864a22b41d38452817b1a7c092885c8027004c3f2403f894e29bc47f8a1104de00fa009c0bd00260d1c40d87d506920d1c1a5809f1566027c31e83450cae196426589bf09be1d1449f8a6516f6109c097803d0d0102f600980bd10350426068802c817b0d041a483470696012405e808f0fe220541d884a710de048437d80e3867a1fca070c531007502f632b86590d7a132c37d87190e8a1ff405e87d30f962f8408840bd868a038405e87ef037e04c437188fe817b12a44df8109017a18542058505102a038c50840bd906a211417780bd019a0e342824111876228440908a41067a0442009c04900261b0431e86570c2e18546098a61040224fc0b686c30ace2a5431e868301ca1524288401380261b02047c0490ff9017619e8023891608fc3384013902a206c1a080490ffa187432d86590cae163c35084cb0dfe1d7c376815700460adc15c80130fe20ec41f98667090a1b643d789691296017454a853e80471ccc37d84a7152a226419e81390f9609bc108802307660754262808f0ba104e63af8725109a04e436c8a0b0a7e16fc51f8485126605fa0abca9501c104464a586d881cb20d433740e189be03242988517007607941ae88aa8193143c2f8841b08462dec01685eb01a2) (ReplayFast.packedGroup 6 0x1603b800480171b3428185e711e2002c28b82330075008e3ae817b0fd6088c54d86990d361ecc01186fa80a712bc2bb80531529022e2bb87a1138e1a9c437865d033902162f789c70f4215ec4188621122a14a437b86f10de61cf43b2874f09162534387867102f60922040c0810d19020e2f986a70d4a03c421c82c70dde1bcc2b88a6f0246020c2e981ad0501020e4798897044a05dc2d6877706a10206234861480f712bc2bb8ab311261ddc40588d880f307d401d40058d4a14ac29484390de61d3c37b873d0e5e20bc00240778c5a1e8431586f70e7a1bcc3a7872f000b05ec111824d0366068c00285610b7e26e40b5404981de03c4142404181e2174c1ff81f9148d00662578a9515661ddc1ee822511b1004e3fe801900f2004c00c804100b60124156809b101d012602088210091010600187c70f7e02143e2401980321ff2011c207081e01042be85048033205400980190f86016c1f6881a8033205401180130f86006403b881480331f0c3d582b30f3a13bc0a880cf111e0064268808700ae129c49d84c507b20e8c2008493093200ec104802d020200e203bc8210092016a029c80b0191004e3fe801300f201dc011c0230f85012621c80530d36012203bc7fd002601dc03cc7c1000620345b4881880ef016c03b801300f2203c03d852f04f501ee2978275126101e622b836300f21efa03bc7fd0006004c332807b010220645e4880d13ea1f4c46f89090fc61aa435282f70626187c2e08431167601da040c013010201ec02d880f147a1f92040c01300f60fa4332800306c6016c21c89090102203c0548b21118614cc25687ed088e01941cd859a8103000c48484390d3a09ac136877901521302024c6990b7e16f40cf804880f7000c3e387bf06ce01e6001809b0f8d004e00987fc80ef03dc5cf405f896212cc02f4067862a25b4354405f804a1bbc3a986d7076a01ea02ec0d112fe03da009c8150f86004c011c91900b61fc425383b112122134508853700be02f43d9822e80271f0c009805d0046016a02ec4570f5617743188169025a1bd2029c1d900b9008e21c805309de127c3d88605003218cc4b883e705a6188c3f240138f86016c011879d0566129c03b88e70872004a011c075087224240ec805d0d321a6c0cf880500461e7202ec43912121e3437789ed0d3e09b43bc81250ba9016e001881c80b31b343fa82610c46187c4bf865716e6050c0c040538bea05ec0ec84391212276c14d86ef0ef2061a028c7770475013625f84230bd5008e3778065154e27b426285570d3e004e29c826b04da1de2001c01302f2000c0118013057e013400986c900ce22a44f884bb089a153a026c013065e1b245ef89bb023d008e009800310fa008c0d8804d0b3e0134009836314ee01443e640238046000a028c5770a36013e1d48a94809b000c00986c90c6e013c32b804d0b09013e047863700260984364869303e211a43bd404d811e0ac201fc14906b60e22011c0130d921614327889f0b0e232a00ac2cd029601e405d4009878a1522001c013000600fc004832f0d12240421d818d032a01bc3288a65025e03542c34009802a000c047800900a2008c0478003002a002401f801309c2161c029400980120054001804f0012023c00a80030c7a013402e8053802618f4532887106620ccc20d80e5180e141c14b85a8809f01343068672809b18f400980e70b0e14d40234009800600542a080130012299443883cd0836119a00ac08f009a204400a80d30ffd0136027811b009a008a027c015007e000c31e804f023615b43fe80810fe1013e00984e10c06006449c85e3046a0efc17340158006013c31e80150ee6035430b404f8012000a01fc003002600fc1978901032a013c2c38a64809f014c0018013007e1a2402b808f1022246c22d87fe807f014c001808f009e00fc2d28051011500fe02c804f007e000a027c08f00a620443cf87c50566000c4f7804f0ffd014e001808f0026016402d81130d12240415f8083031a065402985870a2a144423881d30b121ba40b7405180261d2402880d101ae0e545e785870a16075c0ed803b0a960f844c2408b80261d2402880d10ee60e541fa405b80b2000c02980f5004600fe07a8013058a016c301867f0322161c01f405b8c7a004c2c2801d00b6299402ec5870a8614d41fc8c13079e1854603850708f22cdc250405b802621c4198837d0d16106c11685730391014e001808f00b2170c257880f00a61ff202cc003002618f4004845b002a1dcc02c868b0a82296a02cc0030c7a002422d80150ee6185c32b892300b100560098a610796005202cc00308b6002404f808f0f7e0e6455987d10cae016a027c00908b61f142d2810500b6195c4914047863610842a8403f81562992004c63d00261ef400a40039036000c01f8009102900fe00989010d120cbc047892b0ed620d452f803f111a011c0c4861b087e2682023c88d00de0664015861b0a9e108a01fc013065e24ac52f883512021a2416f81850a6a01bc06a812e8013004c00182bf12021a240478047007e046c2fb88c910fe2fdc414834501160164041804f1652060c1528543001204ac288404f911a083c02781cf05490166009832f00fe150452f403f808e0b5400980030d12015c15f832f0166046c2fb88c910fe1bfc41487590116)))) (q (q (ReplayFast.packedGroup 6 0x400988df0fc9012e000880f021e03ea020c05b0f8601c400089c710de1fc43f2880f17a6123c54140318a1218fc20d862f0461008e58380fe8027146451b40118062004400980e90d5203ac0778500802721bc008802300261bc426588290d822b2c02540138b02004a018c62904861a9c0fc89b88047189c24286a5086613f200bc45d0061004e05186c2801721fc4148a890de1000602d800b002e1f0c3d582b30f3a01c41b18013000221bc3ea8053009d004e00580170f860acc3ce82a700e20d8c009811f05aa016427581510a0601b4312893d04a61df433d40178f86005c2bb86bf00e2005c08f82d50cb2196c257805e802f047c16a800500e2002c1b1801906a601d400b87b10bf61afc43786c10b021d1c10c82150cd6187c3178c070076106c06b819a802f00640058005023e0d4c03a80710d7e159c2c0857f0082271c00b890900461ff2020c353084e18cc5bf80410ffa1e1c0c882050a06076c41c85ea802f06bc1a980750b1e0d8c37286f10e421cec3b28141013e226c2fc8161002e122c3ce808d014a19b4032861f0f7a1ff204fc1af06a601d41b1808d0cd6187c3178213180e106c02040758cae20f4455806d03be101a038c019103501b62f386250075013e1688151054219043b68407063a01b2023c581069e1b0a005c05b0f86002c03a880f06c6000403880050faa23cc04d8657008e1ff2005c7c3101e016c08282d5001602641b184870472195c5fb8047044a1ff429781a08017006404c83630026203c02d8001009e1f545fb857111e61d5c40581650cae002c28c80d70a96108c07283a1097e11d42c54071809e203a023c3531156077c020863f0a8e0f3420d8357089d0106084819a80331f0c00c804105661eac22b879d0d9a098437a837502a21ba405084970c02004c27585b90b7612dc5f940198f860104159879d00820a9c22b87ab0032011c03884f1013e18d4300826106a60f4c5b98093028e1a3c05c81bd0bc9027e00c80470082115c3d580710235011e02084570032016c3d580710f561804332809f0ffa02ac0238770813f0d8c00080810fa101c624e81110c02098431a87710b2e179408683cd05ce01c40c882fb10c607a40638b7301ba048a00cc0410f560acc22b8013003204943ce401980b6199400087d50fe2006404f41258c0a0732091c63516e61a42020c0490081048635286a9060a0c1c2e040d1886e291a03cc97105a5011e1e483bf16fe066c3c380d103c2152a020c7c3008e048402080050c6a18bc42f803b00b61f9446f85190bcd011e0908041000a18d4317831700f22dcc2f38509008e101a090c05b023f04143e1411b8c0218d42c88770822707b41b6410d8c0224e2082c0010fa903ee46f809b0209010640780410ffa2f6402d40ab8a4a236c021407980ba069430b86150cea1a0c0f28421063a01e2040c7cd013602aa020c04101aa0014040880f01aa111432b86610d7e1b042b3856d068a03ec047805d1589020608b80048083020453b880f000a1f5431a810d0082023c02385450059013e2b6851f009d04362b6863510f21afc3ab83450cae212c0b18197136a0c7417740818226043400280d50c0218d43b885e5010224e42cb83cd03222dcc0168c53018d045e62f86570889044e002860106fd0436086800482230d4c1628601051224e42cb82e700e230d42f180cd079a0bea086c2610c0218d43b889390b2e0f3445382fb18a6031c5b983d2812f025c61a410b8bce017431281288007000c27a4105800607fa080c003068503de001817481eb000c5b540a9800602a2078c003186d039e0018bfc81cb000c46a40e380061b4206fc0030d9d035600186d281a7000c3f440cf80062002064c003102503060018564817b000c19f40bb80061ed2055c0030fb1029e31682b4800b001440a40238a06020c07d841b0045020e28184be80bf2a541b180c880830174020825b0a290106047805d16fe0bba002c003000a004c25c80411042203c3e1881d1036230c21c89750c4213945e9880b010600f434c805e8083000c00280130972199440e80410f85027e02e819b011f151c31c815e810b01745cf40778ace1282035c421094101064078bd3125e230c21c880b0de61bbc3a7803d0d321a7425885ad02ee158413e80410be6054c1da84ad0d46175a020c69d125e10e446186ef0b5a05dc13e84af0d321bdc3c1880b00be020c1ef86a308fd00f63bb822880170d8c0d085190db6066a002c013000a016c00587c3000612e42c7882100021f5421c81af103620c431089150fca1a9c078806b148e01045e084270e1e19c432b808d0f161ce421184210f660c5c4df803c80d7206c418800100b315ec029400b8016016c3e187e50b1e004c25c8001087220bc46f87d50c3e18ac28c8049148e179c06f8b730ce90126332807a80470794439400b800a0984366805b00261f0c000800b0faa140c2f3805d16e6144428a85a70a2e106c0f7400b80b60014003c66500b200643f84005802612e42c78b6f00b61f0c002843910361ec4310891502f6276c0248a470dde15ec0118084800b004c00287e50f62001c46f400596de0d8c3328439000212e43d887d502f6276c11180050a06179c0058b730fe22a6c4bc80830de21bcc30f873b0e16048c1b98683049a081c01e89b900d5) (q (ReplayFast.packedGroup 6 0xddc366815112be008c2db8509080e216c12f80548047145c0704007802a001c00a800100120a9c130804b06ee1b3403b80230d4a1a9c28c82f7050e022c16440238d9a188c3fa8657004600043fa86cd00e211044aa82c909121ba2039c6a705ee01ca038c0a500e1022e28b86e880ef0004130804b0b1e12e444a84270d4a1a9c16383050fa901ce34a8afb070501c61788000802b028c0008009054e01dc0458015167a000431a809f065a14ec14780a700e500560568077011601c4278801f002901de056800900ee024e3ce82bb0f6101de40780ad018200241538077005200ac31c841b135e1a2c5b9822d012611b203bc00110b601dc211828d04ee2682060c0010ed60ff417b885b111a1a9c30f868a815b203c000821d04c200241538081015a0304014802b0c72106c2b78b608183000442d807708461084374828f070202cc1ea818306c901de000885b06c601dc093828e80ef001428c80c101f201dc09940ad800222542a380cb09ee02b41eb40cb800222542a38261078e136c068828b0396069c065800e81a3000444a8547078e136c35580cb882e049a040c005035e0d8c0048099057a1cfc3a08723019602044648a87027a0dac378842b1029032e00080910ed60ff444a82f7065606142a386a707ae187c53d8b60818f17fc4ad40b9892a197c3484051894e014200dc01b01721f3205fc0130fa2103440840b9881a1ffa05ac00116ca0b7401640af8d9a052429885b4815706e400040a1800201f42768a4480cf010c3ff4065836a204201ec4db078a0b9a017cbad0001002602d802f00120a4a017c03d00121f543f284a31036028454080650ffa129c4e8889300a200bc0d540658b1e2a0417e84b9110a1a9c4e88627148d00f601e80090faa1f9425187fd05fa18cc1b78065008e044a01ec00100ce00f425c88b90012163c3ea87e509461ec40e38af500ca090406840a18faa1f9440782fd085e2212033c03d0012035408b40098012016a00dca5105ee019a004c00900361f54206881a813b000415f89bb053e0f34015863f008a00d2013c50900520272004c001004e006c3ea803d057e0024050832d0a2624ac56f8b3d00e6108c09340a78002108c14a40a1800200f400d8027053e142404ec075083602743b68c06813b00dc28b8b0d09790026000858f0972184c004829f084e0f3401a861f0d4a1a9c18282c6806b000444480af0bd1009e1b180a10002006c06f803d057e01e414f876d00ea106c30a88f7171e141c4d28449180212f200dc7d5007a027405180a70002028c36682bf06ee006c01a80010052009c0a7832d020500d600080a300360ddc15f86cd0c960a7c01a8449050e159c35f86570d1a177c148805714921ff201ac001053e192c051801b043a170c47b84270cca00d428c8120806b00041bb82bf050e113c20c84710dd213e401a809502dd006e0008377057e08742ff808d003602ac014832d05ea158c1df86e907c2100a055c0010bfe1dd414f40a7807a000436682bf06ee26ec325829f079a154c47b84db089e003c20885e90dd20a2c1c281670705028e1b180a18026203a004c0010a06053c196807f020e136c57b8008813b000401e80a10d9a0ddc05180a50c960a7c04e8509050e159c28b8531055d029600086cd057e00a40a785130ac6173c37440a380020ddc15f89bb0a06192c14f83cd11ee113c35b84da8143000415f803d043a022c038801f09e218d400a8b3d013e009c1968b6115be108c039409f800201d414f401580020054000829f0c960afc03a841b11ee2e3c224812680e317fc04684f300361634000808d003617fc15f885b053e2f9417a83bf081211ac03885e2813b000415f85ff0b3213543b88847005a0efc42d80d8811b000415f85ff0b8d022e00082bf1376192c14f83cd0a8e24941eb40878fe217f43d8407980020afc013832d07aa182428e407580561db420d8b6080e31a1c08e4013800a004a033c001016a2b7a01ec05b102a00f43ea87e509460bf41b786a700ca029c55f836c80cb0d1c4e8403d807a016a02fc00109d207ea01ec81500020afc1b187d5007a1ff4319809b094e203c449842b119e011c4f3805103562a5436182151036159c3668377071616c42db8287029a052404e803a807b00f4029c40d00f500f600082bf137600f42f6882116de24641308895093600ac022880f11e6195c31c8690807b000425c842b007a163c02c881b122a188435382f7058e2f8c2198c18807b000415f8047085626ec4078bd311e62a1c461889710161bbc4208345001600f4231881b0b5a139c4bf815d010e014c15288951425016600085030c4a1ba415f89bb12fe158c029c0010a8e106c09385730521013e0028a51048e2922025c00106ee1b3415f803f0c3e2dcc3494041901e043c0e340198002063c0c28b650dbd004e28f8592800b09cc000c05b0002115c00287c300e200044e387e50ffa1c0c03c400580b61f0c25c80130b1e000422b800500820c3403889c711be20bc21b8aed01160aa2002c00108ae00142e18019035e010418688df105e208c21b87a90692206c4e3886f105221043928067104a25e2020c0010fc9004e02d87c300961f0c02d8013101e000422b800517ee0d142b887e50196237c0808519017d004e02d8bdb0f8601040008457000a) (ReplayFast.packedGroup 6 0x5402387fd094e1f94582861d103618a42f0823a806b005400e809d121a187c01a8041802a243404c80430073188440a4035803a001c01a85190a12101c47c807d00ae02b201ac02300da013449e81e50a1a186a017c099098603b401286f30ec21c2c1b08066803b000c00e87fd101e0d9c3f2401d811a0bdc00e8039000e023403e806f0a8e00d426d83cd00810076003808d00fa0bdc045806f002a00bc00e80a700ca1aa428c851f09b6106c1e0859480031aac00040af88ee0002056c4510001029e10b8000814b234c00040a381660002050cadf0001027e09f8000813b03f4000409b81e60002049cbe30001024626a8000811b1dac000400f801e0002045c3fd000102161d7800081072254000408181b6000203fcb31000100160028b6c80fb2b5400040799376000203bc781000101d6436800080e70afc000407180fe0002037c07d000101ae146800080d30a3c0004067800a01a202cc3210001015618c800080970634000402f83260002015c2cb000100a61608000803f0b0c000401d80022554212401580b600740158001000e199404c84770c9200543b582f713f60e1a00ec02b003a0004003803108ed0076000804b000e00ac017801f00060b0c23b80290c920154278878500ba24f4345801d05ca006a00ec001003a017420d806f05de145414581c480ab000423b876b0a8e0e1a017c001059e00ba029c4070215012e01580070002211c23b402b8056016a023c0010a06220a022c001000e01f427583fd0ed622341068ad516ca137453d844b0c3500fe00083fd0ed6083419180b48057199404c8013002a00ac01f8041800201f41fe876b111a0bdc35486a70a32187c35984da807f004c33280330002001c3b582f715aa27ec16e4035800201f4276833b09b215142a383bd005a30740c4854b09f500ae02d802b007e000407e8034807f00ac3328099002a01cc00040398d52147c40740358cca00ce04c80148057004c02d40278002036c02e84070a2a01b420d82da803b000402e801c804700040c281188027001c02e893d002500760f388c515aa18e434540138026006e003805d05de0d141af86c30076159c03540138002001c17b8ad50d5218e4006c51902bd000e00082cd000e0c6400d828f00ae21ec0e0800d019e004c01180330005003600080070632006c43d80330002003400e402380020b34003831900360a3c141806f0ed2008c0a885090bce107418b82550075008e000801d800e0c6400d887b00450036000801b000e0c6443d81c106c60264332801d0066003200ec01b000e02340008283059a0c64147876900de0f0c20b83a114120f9200dc001000e0074019801a8047037c00082cd06320d4c1c182270f0d007602d80010026024400381c10ffa0d8c04c801d00ce1494254800705aa245426087ef075a013c3148b52803b001c00d81510002289c2848001063200e4036401b8002001c1b181c10035004e000800703820c643fe86650132016c021808480132e5440d40078012004c020800900260164003800100260ee407e805b00e2012a009c013000f001c01a87d48037203c3fe809b00b5004e00980090126016c000800700260024153803f003e007400d80df0c1a1dac03c8b0b1111007600081511221006e02d800706c6004c05f80c08027016c0008023003a182442d8013000e006c0134023803a004c003809c803b001c3ea803500b6000400388950026154c00482a7137600ac02286070faa011c00e82a3053a014c00088950aa6106c04182650046168c3564047800203f401ac7fd00b625c402381ab1035004e0008055000e037c1b18009054e004c03b860900f2216c27b8035167a016c05f8074806b0f34241803480ef001400080550026001c00e8363101e181c15184f70ae2016c099809b0a321ff414e8894802700140008363101e004c2b8805b0266026c28c87fd112a0f1c27f40138026016a02ac00100aa18241dc82f700b6203c54687fc80ab02641b1880f00b6121c040400d8086004c3fc4007800e003400480418f620adc3f2400d80b6001c004805900020104006800700120a9c04c80b7005e246400287d5102a1fc43fe87e509460bf4490842b028a129c4b887bb0c3a2104137823d043e09c2020c001001a001c00480fd00b100f600080fd09d207ec45081a7030a011412e81ca801b001c0048041001a034c15b80ba801b001c020800d00121aec3f0809b0fb900360008009018a0a9c03e876b07fa083407a80bd07aa00340508b8f003e00f4058400d80020024062876b07fa03d4073807d054e1e0400683d08083001c02080c901e2225a020c04100aa001c038c00100e201ce4078b990ed5015602a8041800e0102038c00900b31f9415c879c80ab000400380091172012c3f282b90f2227643cc404b8002095c3b583fd01ce03d40c783370059001e003805a807f000427680f6800f0124003401580861ff2003c001000e005400482a706ee029401f805900aa012c325829f17e6142432b8b11050d012e00083770d9a182c0258072807f0024153801500e200fc02ac00100aa0294366825904be008c203802d0b6a02bc1bd803b0826254c25e403f8d9a0024153804b007e1a94353851905ee0e0c1ac86e900461232038c0010a0613a402f84d309ae0f1c5f840558002))) (q (ReplayFast.packedGroup 5 0x17b40424005803a000c00085ed010a002450c80868007000402d80030ffa129441080050002001c00a8525008629c45288b53002e10d42e5822a800b016c00080030ffa129405486a90d4a07f431988fd0f76172c2e04003800220845b789190026001c04085ed0052008c00f80d5000601fc0348071001e25fc01683bd025e106424d844f0d2e13340e183e6800700042f6800700fa0f1c31c849b0d1a2dcc001800f012a025a001c00700fa0bdc20c89fb089d000602d80010032000c00687e510362c144b886330c3a178403040038ffa000400c800d0006001c3f2879d1036001430e85e114fe00445e9880f125e002a008c0310a0601f4008400d8cca01ec0008635000e217c00d82f700fa0034354401d800e015400182ab014100660038075000e007402a8003012601cc1a98b9f02aa2a8415240178952018a00ac05300b2017413c80528003000402d40138032005a008c625031601b2002c4e3095e001c16a8a95153215dc4b58893069202240ce817108521d1420780210a52030a000c005000e000400a80030f3a0314009858f0fca206c3d888150c4221bc00886e080271f94001879d101e04ec58f8b0111460eec2f0881a800b009400980050ff9009600380010092023c02e807d05e60bbc446829900d5005e003801580aa1e1c4468092800b12a4292800705aa005435484c106220c3c52486a5086a009437287610e3604541c880168003000401387fd000a149401540058ffa1eec253800705aa1a943548371000a07f444981b700a22a2c40d402b800e008c01485190a5e0134407856700da23fc1ae81a9129d009e332807b0025005629280150d4900761aa81e5014900562548525000e0b5435484c103fa10d402740018032007400a80e30d4a1a9c28c82f7004e147c4078003000e00a401180a300d2017c0388001005a0f0420c83a107ca00dc4d4849116aa16da013c0070052008c0518069009a01c40008981005a0f0420c89a90742162c02f83e4802b00540038081003a00a41bc8b650d4e0bdc0348071000225fc01683c108320c0a00cc007005601e404d805500060d4c5cf8aa1154a06ec1c1838112b216bc00c401d807201ec00e401f96ca00f200ec81b002b001c00180270102023c02e807d010600b417780710a8a0562001c05b003a1ff40018014803b00740558035002a007404e87fd0007007c00186a71122129c3f287770bc20c3c11d4015802a206a00fc03f003e001c0578427008e00cc31487fd0a4a12bc01786a8807f007c055801c806b0074003803f0089007e02380350c3e001c020857700de1afc32b8373003e01da023c01d0006) (q (ReplayFast.packedGroup 1 0xc0008009013e243a002c005000600040058087000217b400380910c6a211c063885f0bca098c03e802d009602e4066803b06be0bba005c0030002) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434438 : (runProg 6 (evenMask 217) (s2434438,get4 s2434438 0) p2434438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h43 h44 h51 h53 h58 h59 h61 h64 h91 h122 h123 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u117 := (R (R (R Z4153 u51 51) u53 53) u115 115)
  have u60 := (R (R (R Z4155 u51 51) u115 115) u124 124)
  have u63 := (R (R (R Z4157 u51 51) u115 115) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434438 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4121,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),Z1847,Z2686⟩,⟨(R Z468 u66 66),(R (R Z1293 u58 58) u154 154),Z2019,Z2897⟩,⟨(R u70 Z676 70),Z1487,(R (R Z2299 u61 61) u173 173),Z3386⟩,⟨(R Z868 u2 2),Z1634,(R u63 (R u43 Z2401 43) 63),Z3823⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1127 7),(R u117 Z1892 117),Z2764⟩,⟨(R (R Z551 u44 44) u140 140),(R u123 (R u91 Z1366 91) 123),(R Z2059 u72 72),Z3158⟩,⟨(R u71 Z721 71),Z1512,Z2333,Z3472⟩,⟨Z899,(R (R Z1687 u105 105) u113 113),Z2467,Z4030⟩⟩,⟨⟨(R u1 Z373 1),Z1174,(R u70 Z1941 70),(R u117 Z2786 117)⟩,⟨Z596,(R u91 Z1403 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z763 u8 8),Z1532,Z2356,Z3586⟩,⟨Z984,Z1724,(R (R Z2511 u51 51) u53 53),Z4056⟩⟩,⟨⟨Z433,Z1207,(R u7 Z1976 7),(R u117 Z2836 117)⟩,⟨(R u6 Z635 6),(R (R Z1453 u61 61) u157 157),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3323⟩,⟨(R u1 Z798 1),(R Z1584 u127 127),Z2377,Z3670⟩,⟨Z1041,Z1773,Z2586,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),Z1851,(R (R Z2695 u115 115) u124 124)⟩,⟨(R u43 Z478 43),Z1309,Z2028,Z2902⟩,⟨Z686,Z1492,Z2306,Z3413⟩,⟨Z876,Z1638,(R (R Z2431 u107 107) u127 127),Z3866⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1144 71),(R u6 Z1909 6),Z2768⟩,⟨Z565,Z1386,(R u57 Z2070 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z729 71),Z1517,Z2337,Z3495⟩,⟨(R u91 Z929 91),Z1699,Z2476,Z4037⟩⟩,⟨⟨(R u1 Z383 1),(R Z1184 u8 8),(R u70 Z1949 70),Z2791⟩,⟨Z609,(R u91 Z1409 91),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3305⟩,⟨Z775,(R u63 Z1543 63),Z2360,Z3613⟩,⟨Z998,Z1731,Z2551,Z4077⟩⟩,⟨⟨(R Z442 u2 2),(R u57 Z1223 57),(R u71 Z1988 71),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u6 Z647 6),Z1462,Z2260,Z3351⟩,⟨(R u1 Z811 1),Z1595,(R u43 Z2383 43),Z3742⟩,⟨(R Z1051 u69 69),Z1799,(R (R Z2592 u113 113) u122 122),Z4100⟩⟩⟩,⟨⟨⟨⟨Z161,Z4143,Z161,Z161⟩,(R u70 Z1103 70),Z1879,(R u117 Z2736 117)⟩,⟨(R u91 Z503 91),(R (R Z1319 u89 89) u122 122),Z2039,Z2908⟩,⟨(R u7 Z697 7),Z1497,(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨Z884,(R u1 Z1647 1),Z2437,Z4018⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1152 71),(R u6 Z1921 6),(R Z2776 u53 53)⟩,⟨Z574,(R u60 Z1390 60),(R u57 (R u43 Z2078 43) 57),(R (R Z3205 u122 122) u125 125)⟩,⟨Z739,Z1522,Z2342,Z3517⟩,⟨Z963,Z1707,Z2482,(R (R Z4042 u51 51) u115 115)⟩⟩,⟨⟨(R u65 Z399 65),Z1190,Z1958,Z2796⟩,⟨Z616,Z1418,Z2161,(R (R Z3312 u124 124) u127 127)⟩,⟨Z784,(R Z1555 u27 27),Z2365,Z3637⟩,⟨Z1003,(R Z1742 u66 66),(R (R Z2562 u58 58) u178 178),Z4082⟩⟩,⟨⟨Z451,(R u57 Z1235 57),(R u71 Z1999 71),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u6 Z653 6),(R Z1478 u125 125),(R (R Z2270 u107 107) u124 124),Z3373⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1612 u64 64) u160 160),(R u63 (R u43 Z2388 43) 63),Z3756⟩,⟨(R u6 Z1067 6),(R (R Z1824 u44 44) u164 164),Z2660,(R (R Z4107 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4151,Z187,Z187⟩,(R u7 Z1118 7),(R u117 Z1884 117),(R (R u117 Z2750 117) u125 125)⟩,⟨Z527,(R u123 (R u91 Z1355 91) 123),Z2048,(R u57 Z2926 57)⟩,⟨(R u7 Z706 7),Z1508,Z2329,Z3443⟩,⟨(R Z894 u66 66),(R u1 Z1656 1),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4024⟩⟩,⟨⟨(R u71 Z313 71),Z1163,(R Z1926 u166 166),(R u117 Z2782 117)⟩,⟨Z578,(R u60 Z1394 60),Z2117,(R (R Z3209 u122 122) u125 125)⟩,⟨Z755,Z1528,Z2348,Z3545⟩,⟨(R Z977 u148 148),(R Z1717 u2 2),Z2486,Z4050⟩⟩,⟨⟨Z424,Z1198,(R u7 Z1968 7),(R u63 Z2814 63)⟩,⟨Z625,Z1440,(R (R Z2167 u105 105) u122 122),Z3318⟩,⟨(R Z790 u72 72),(R u91 Z1565 91),Z2369,Z3645⟩,⟨(R u117 Z1034 117),Z1746,(R (R Z2567 u58 58) u178 178),Z4088⟩⟩,⟨⟨Z459,Z1277,(R u71 Z2004 71),Z2890⟩,⟨(R u70 Z668 70),Z1482,Z2276,Z3380⟩,⟨Z856,Z1626,(R u43 Z2395 43),Z3813⟩,⟨(R u6 Z1074 6),Z1837,(R u60 Z2664 60),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4132,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),Z1848,Z2689⟩,⟨(R Z469 u66 66),(R (R Z1294 u58 58) u154 154),Z2022,Z2898⟩,⟨(R u70 Z677 70),Z1488,(R (R Z2301 u61 61) u173 173),Z3388⟩,⟨Z872,Z1635,Z2410,Z3824⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1129 7),(R u117 Z1895 117),Z2765⟩,⟨(R (R Z552 u44 44) u140 140),(R u123 (R u91 Z1368 91) 123),(R Z2060 u72 72),Z3178⟩,⟨(R u71 Z723 71),Z1513,Z2334,Z3473⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),Z1693,Z2468,Z4032⟩⟩,⟨⟨(R u1 Z376 1),Z1176,(R u70 Z1944 70),(R u117 Z2787 117)⟩,⟨(R Z601 u5 5),(R u91 Z1404 91),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z768,Z1533,Z2357,Z3602⟩,⟨Z989,Z1725,Z2541,(R (R Z4057 u51 51) u115 115)⟩⟩,⟨⟨Z434,(R Z1210 u72 72),(R u7 Z1977 7),(R (R Z2857 u115 115) u127 127)⟩,⟨(R u6 Z638 6),(R (R Z1454 u61 61) u157 157),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3325⟩,⟨(R u1 Z802 1),Z1587,Z2379,Z3689⟩,⟨(R u117 Z1043 117),(R (R (R Z1796 u67 67) u107 107) u115 115),(R (R Z2588 u113 113) u122 122),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),Z1852,(R (R Z2697 u115 115) u124 124)⟩,⟨(R u43 Z481 43),Z1312,(R Z2033 u8 8),Z2903⟩,⟨(R u7 Z691 7),Z1493,Z2311,Z3415⟩,⟨Z878,Z1639,(R (R Z2433 u107 107) u127 127),Z3868⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1146 71),(R u6 Z1914 6),Z2770⟩,⟨Z566,Z1387,(R u57 Z2072 57),Z3198⟩,⟨(R u71 Z730 71),Z1518,Z2339,Z3500⟩,⟨(R u91 Z935 91),Z1701,Z2478,Z4039⟩⟩,⟨⟨(R u1 Z386 1),(R Z1186 u8 8),(R u70 Z1950 70),Z2792⟩,⟨Z610,Z1412,Z2154,Z3306⟩,⟨Z777,(R u63 Z1544 63),Z2361,Z3632⟩,⟨Z999,Z1733,Z2553,Z4078⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1225 57),(R u71 Z1991 71),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u6 Z648 6),Z1468,Z2262,Z3352⟩,⟨(R u65 Z821 65),Z1601,Z2384,Z3743⟩,⟨Z1057,Z1812,(R Z2593 u122 122),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4145,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1105,Z1880,(R u117 Z2742 117)⟩,⟨(R u91 Z506 91),(R (R Z1320 u89 89) u122 122),Z2042,Z2909⟩,⟨(R u7 Z700 7),Z1499,(R Z2326 u125 125),Z3425⟩,⟨Z886,(R u1 Z1649 1),Z2439,Z4019⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1153 71),(R u6 Z1923 6),(R Z2777 u53 53)⟩,⟨Z575,(R u60 Z1391 60),(R u57 (R u43 Z2080 43) 57),(R (R Z3206 u122 122) u125 125)⟩,⟨Z746,Z1523,Z2343,Z3519⟩,⟨(R Z973 u148 148),Z1710,Z2483,Z4044⟩⟩,⟨⟨(R u65 Z405 65),Z1191,(R u7 Z1962 7),Z2797⟩,⟨Z618,(R Z1427 u124 124),(R (R Z2164 u105 105) u122 122),(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z786 u72 72),(R u91 Z1561 91),Z2366,Z3641⟩,⟨Z1004,(R Z1743 u66 66),(R (R Z2563 u58 58) u178 178),Z4083⟩⟩,⟨⟨Z453,Z1269,(R u71 Z2000 71),Z2886⟩,⟨(R u70 Z661 70),(R (R Z1479 u89 89) u125 125),(R (R Z2272 u107 107) u124 124),Z3375⟩,⟨Z845,(R (R Z1613 u64 64) u160 160),(R u63 Z2390 63),Z3767⟩,⟨(R u6 Z1069 6),(R (R Z1825 u44 44) u164 164),(R u60 Z2661 60),Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4154 u51 51) u115 115),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),(R u117 Z1886 117),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨Z528,(R u123 (R u91 Z1357 91) 123),Z2049,(R u57 Z2927 57)⟩,⟨(R u71 Z714 71),Z1509,Z2330,Z3446⟩,⟨(R Z895 u66 66),(R u1 Z1659 1),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4025⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1168,(R u70 Z1935 70),(R u117 Z2783 117)⟩,⟨Z579,(R u60 Z1395 60),Z2124,(R Z3210 u122 122)⟩,⟨Z758,Z1529,Z2351,Z3546⟩,⟨Z978,Z1720,Z2487,Z4052⟩⟩,⟨⟨Z425,Z1200,(R u7 Z1971 7),(R u63 Z2815 63)⟩,⟨(R Z627 u69 69),(R (R Z1450 u61 61) u157 157),(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨(R Z791 u72 72),(R u91 Z1566 91),Z2371,Z3651⟩,⟨Z1035,(R u43 Z1748 43),Z2579,Z4090⟩⟩,⟨⟨Z460,Z1286,Z2005,Z2891⟩,⟨(R u70 Z670 70),Z1483,Z2280,Z3382⟩,⟨Z860,Z1627,(R u63 Z2396 63),Z3816⟩,⟨(R u6 Z1076 6),Z1839,(R u60 Z2665 60),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4133,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),Z1849,Z2692⟩,⟨(R Z472 u66 66),(R (R Z1295 u58 58) u154 154),Z2023,Z2900⟩,⟨(R u70 Z679 70),Z1490,(R (R Z2302 u61 61) u173 173),Z3390⟩,⟨Z873,Z1636,Z2412,Z3825⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1130 7),(R Z1900 u69 69),Z2766⟩,⟨(R (R Z553 u44 44) u140 140),(R u91 (R Z1369 u89 89) 91),(R Z2061 u72 72),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z726 71),Z1514,Z2335,Z3489⟩,⟨Z925,Z1696,Z2470,Z4034⟩⟩,⟨⟨(R u1 Z377 1),Z1178,(R u70 Z1946 70),(R u117 Z2788 117)⟩,⟨(R Z602 u5 5),(R u91 Z1406 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z769,Z1534,Z2358,Z3606⟩,⟨Z990,Z1727,Z2547,Z4059⟩⟩,⟨⟨Z437,(R Z1212 u72 72),(R u7 Z1978 7),Z2859⟩,⟨(R u6 Z642 6),Z1456,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3327⟩,⟨(R u1 Z806 1),Z1589,Z2381,Z3690⟩,⟨(R u117 Z1045 117),(R (R (R Z1797 u67 67) u107 107) u115 115),(R (R Z2589 u113 113) u122 122),(R (R Z4096 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4140,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),Z1863,(R (R Z2698 u115 115) u124 124)⟩,⟨(R (R Z495 u3 3) u27 27),(R (R Z1317 u89 89) u122 122),(R Z2034 u8 8),Z2906⟩,⟨(R u7 Z694 7),Z1494,Z2317,Z3417⟩,⟨Z880,Z1640,(R (R Z2434 u107 107) u127 127),Z4015⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1148 71),(R u6 Z1918 6),Z2771⟩,⟨Z568,(R u60 Z1388 60),(R u57 Z2074 57),Z3199⟩,⟨(R u71 Z732 71),Z1519,Z2340,Z3501⟩,⟨(R (R Z947 u67 67) u115 115),Z1704,Z2479,Z4040⟩⟩,⟨⟨(R Z391 u137 137),(R Z1187 u8 8),(R u70 Z1951 70),Z2793⟩,⟨Z612,Z1413,Z2156,Z3310⟩,⟨Z778,(R u63 Z1549 63),Z2362,Z3633⟩,⟨Z1001,Z1736,Z2557,Z4079⟩⟩,⟨⟨Z448,(R u57 Z1226 57),(R u71 Z1993 71),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u6 Z650 6),(R (R Z1476 u89 89) u125 125),Z2264,Z3353⟩,⟨(R u65 Z824 65),(R (R Z1609 u64 64) u160 160),(R u63 Z2385 63),Z3746⟩,⟨(R u6 Z1060 6),(R (R Z1820 u44 44) u164 164),Z2647,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4147 u51 51) u115 115),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1110,(R u117 Z1881 117),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨(R u91 Z512 91),(R Z1321 u122 122),Z2043,Z2910⟩,⟨(R u7 Z701 7),Z1500,(R (R Z2327 u105 105) u125 125),Z3427⟩,⟨Z889,(R u1 Z1650 1),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4021⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1155 71),(R u6 Z1924 6),(R u117 Z2780 117)⟩,⟨Z576,Z1392,(R u57 Z2081 57),(R (R Z3207 u122 122) u125 125)⟩,⟨Z749,Z1525,Z2345,Z3521⟩,⟨(R Z975 u148 148),(R Z1715 u2 2),Z2484,Z4046⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1194,(R u7 Z1965 7),Z2805⟩,⟨Z619,Z1428,(R Z2165 u105 105),(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z787 u72 72),Z1562,Z2367,Z3642⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z1744 u66 66),(R (R Z2565 u58 58) u178 178),(R (R Z4084 u51 51) u115 115)⟩⟩,⟨⟨Z454,Z1272,(R u71 Z2002 71),Z2887⟩,⟨(R u70 Z664 70),(R (R Z1480 u89 89) u125 125),(R (R Z2273 u107 107) u124 124),Z3376⟩,⟨Z847,Z1617,(R u63 Z2392 63),Z3769⟩,⟨(R u6 Z1071 6),Z1828,(R u60 Z2662 60),Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4156 u51 51) u115 115),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),Z1889,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨Z532,(R u123 (R u91 Z1358 91) 123),Z2051,(R u57 Z2928 57)⟩,⟨(R u71 Z717 71),Z1510,Z2331,Z3469⟩,⟨(R Z896 u66 66),(R u65 Z1670 65),Z2464,(R (R Z4026 u51 51) u115 115)⟩⟩,⟨⟨Z368,Z1170,(R u70 Z1938 70),(R u117 Z2784 117)⟩,⟨Z580,(R Z1396 u27 27),Z2126,(R u63 Z3231 63)⟩,⟨(R Z760 u8 8),Z1530,Z2352,Z3550⟩,⟨Z980,Z1721,(R u57 Z2496 57),Z4054⟩⟩,⟨⟨Z428,Z1202,(R u7 Z1973 7),(R (R Z2829 u51 51) u53 53)⟩,⟨(R Z628 u69 69),(R (R Z1451 u61 61) u157 157),(R Z2169 u122 122),Z3320⟩,⟨Z792,(R u91 Z1571 91),Z2372,Z3661⟩,⟨(R u117 Z1037 117),(R u43 Z1751 43),Z2580,Z4091⟩⟩,⟨⟨Z463,(R (R Z1291 u58 58) u154 154),Z2011,Z2892⟩,⟨(R u70 Z673 70),Z1485,Z2283,Z3384⟩,⟨Z863,Z1628,(R u63 Z2398 63),Z3817⟩,⟨(R u6 Z1077 6),Z1841,(R u60 Z2667 60),(R (R Z4117 u51 51) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4134 u51 51) u115 115),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),Z1850,(R (R Z2694 u115 115) u124 124)⟩,⟨Z474,Z1307,Z2025,Z2901⟩,⟨Z682,Z1491,Z2304,Z3412⟩,⟨Z875,Z1637,(R (R Z2429 u107 107) u127 127),Z3854⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1139 71),Z1905,Z2767⟩,⟨Z554,Z1375,(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z727 71),Z1516,Z2336,Z3491⟩,⟨(R u91 Z926 91),Z1698,Z2471,Z4035⟩⟩,⟨⟨(R u1 Z379 1),Z1181,(R u70 Z1947 70),Z2790⟩,⟨Z607,(R u91 Z1407 91),(R (R Z2142 u58 58) u170 170),Z3304⟩,⟨Z771,(R u63 Z1538 63),Z2359,Z3610⟩,⟨Z995,Z1730,Z2548,Z4061⟩⟩,⟨⟨Z440,(R Z1214 u72 72),(R Z1979 u167 167),Z2862⟩,⟨(R u6 Z644 6),Z1457,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3328⟩,⟨(R u1 Z808 1),Z1590,Z2382,Z3696⟩,⟨(R u117 Z1048 117),(R (R (R Z1798 u67 67) u107 107) u115 115),(R (R Z2591 u113 113) u122 122),Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4141 u51 51) u115 115),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),(R (R Z1875 u5 5) u53 53),(R u117 Z2730 117)⟩,⟨Z501,(R (R Z1318 u89 89) u122 122),Z2038,Z2907⟩,⟨(R u7 Z695 7),Z1496,(R (R Z2323 u105 105) u125 125),Z3422⟩,⟨Z882,(R u1 Z1644 1),Z2435,Z4016⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1150 71),(R u6 Z1920 6),(R Z2775 u53 53)⟩,⟨Z569,Z1389,(R u57 (R u43 Z2076 43) 57),Z3200⟩,⟨Z735,Z1520,Z2341,Z3505⟩,⟨Z951,Z1705,Z2480,Z4041⟩⟩,⟨⟨(R u65 Z396 65),(R Z1189 u8 8),Z1952,Z2794⟩,⟨Z613,Z1415,Z2158,(R (R Z3311 u124 124) u127 127)⟩,⟨Z781,(R u63 Z1550 63),Z2363,Z3635⟩,⟨Z1002,(R Z1741 u66 66),Z2560,Z4081⟩⟩,⟨⟨Z450,(R u57 Z1234 57),(R u71 Z1994 71),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u6 Z651 6),(R (R Z1477 u89 89) u125 125),Z2267,Z3372⟩,⟨(R u65 Z830 65),(R (R Z1610 u64 64) u160 160),(R u43 Z2387 43),Z3749⟩,⟨(R u6 Z1063 6),(R (R Z1823 u44 44) u164 164),(R u60 Z2658 60),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4149,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1116 7),Z1883,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨(R (R Z522 u67 67) u107 107),(R u91 Z1354 91),Z2045,Z2911⟩,⟨(R u7 Z703 7),Z1502,(R (R Z2328 u105 105) u125 125),Z3441⟩,⟨(R Z892 u66 66),(R u1 Z1653 1),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4023⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1156 71),(R u6 Z1925 6),(R u117 Z2781 117)⟩,⟨Z577,(R u60 Z1393 60),(R u57 Z2083 57),(R Z3208 u125 125)⟩,⟨Z752,Z1526,Z2346,Z3524⟩,⟨(R Z976 u148 148),(R Z1716 u2 2),Z2485,Z4049⟩⟩,⟨⟨Z421,Z1196,(R u7 Z1967 7),Z2806⟩,⟨Z622,Z1431,(R (R Z2166 u105 105) u122 122),Z3317⟩,⟨(R Z789 u72 72),Z1563,Z2368,Z3644⟩,⟨Z1032,(R Z1745 u66 66),(R (R Z2566 u58 58) u178 178),Z4086⟩⟩,⟨⟨Z457,Z1275,(R u71 Z2003 71),Z2888⟩,⟨(R u70 Z667 70),Z1481,(R (R Z2274 u107 107) u124 124),Z3378⟩,⟨Z854,Z1620,(R u63 (R u43 Z2394 43) 63),Z3773⟩,⟨(R u6 Z1073 6),Z1833,Z2663,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4163,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),(R u117 Z1890 117),Z2753⟩,⟨Z538,(R u91 Z1365 91),Z2054,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u71 Z720 71),Z1511,Z2332,Z3470⟩,⟨Z898,(R u65 Z1673 65),Z2466,Z4028⟩⟩,⟨⟨(R u1 Z370 1),Z1172,(R u70 Z1940 70),(R u117 Z2785 117)⟩,⟨Z590,(R u91 Z1402 91),Z2135,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z761 u8 8),Z1531,Z2353,Z3582⟩,⟨Z981,Z1722,(R u57 Z2497 57),Z4055⟩⟩,⟨⟨Z431,Z1204,(R u7 Z1974 7),(R u117 Z2835 117)⟩,⟨Z633,(R (R Z1452 u61 61) u157 157),(R u43 Z2188 43),Z3321⟩,⟨(R u1 Z795 1),(R u91 Z1572 91),Z2374,Z3663⟩,⟨(R u117 Z1039 117),(R (R Z1769 u3 3) u51 51),Z2583,Z4093⟩⟩,⟨⟨Z466,(R (R Z1292 u58 58) u154 154),Z2016,Z2896⟩,⟨(R u70 Z674 70),Z1486,(R (R Z2297 u61 61) u173 173),Z3385⟩,⟨(R Z866 u2 2),Z1633,(R u63 (R u43 Z2399 43) 63),Z3818⟩,⟨(R u70 Z1086 70),Z1842,Z2685,Z4119⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434438 ok2434438)
