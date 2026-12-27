import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2312359 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 68726792429613) (lf 548883) (lf 548883)) (node (lf 3837174995301750308872) (lf 109962437656616) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744817) (lf 123159866671304)) (node (node (lf 1237015) (lf 16174948529) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 123159530176596) (lf 3288719403) (lf 3288719403)) (lf 56630151012419) (lf 9298167940976811278492)) (node (node (lf 4093878299) (lf 140204310257855) (lf 4093878299) (lf 4093878299)) (lf 105015777091735) (lf 1679437) (lf 7181475939)) (node (node (lf 864779649745649816) (lf 3162411) (lf 864779649745649816) (lf 864779649745649816)) (lf 11658900734477227884572) (lf 696403) (lf 7584161895))) (node (node (node (lf 368669) (lf 139104396091597) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 1835104) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 122610379350171)) (node (node (lf 1253401) (lf 2023651) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 128657893703776) (lf 1564847) (lf 1564847)) (lf 48933703852101) (lf 69825364451407)) (node (node (lf 14832345237) (lf 1157563658807279808) (lf 14832345237) (lf 14832345237)) (lf 35737953443865) (lf 14832771277) (lf 15772442787)) (node (node (lf 12013854883) (lf 3350935) (lf 12013854883) (lf 12013854883)) (lf 35738356244511) (lf 51132995625029) (lf 132506789404901))) (node (node (node (lf 1204243) (lf 16175128751) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (lf 8338874188302428700867) (lf 68725987057755)) (node (node (lf 119307280490633) (lf 68726792364093) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833321) (lf 138554572243056) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 1144036915530023070)) (node (node (lf 10805829783) (lf 3260685) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 14966989007) (lf 134705812644037)) (node (node (lf 125355869667493) (lf 3244369) (lf 125355869667493) (lf 125355869667493)) (lf 106115691405487) (lf 9003002018649834406036) (lf 59930565173323))) (node (node (node (lf 14161240211) (lf 1974385) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 123158187999296) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 123709890977997)) (node (node (lf 10404224882845128286226) (lf 1153060608667254972) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282388627) (lf 12175256455500821782594) (lf 141302345490593)) (node (node (lf 53328528777241) (lf 3195163) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221098) (lf 12396716465226540220488) (lf 57181517430822)) (node (node (lf 127005338443943) (lf 100065759117336) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751548590) (lf 6510288969) (lf 1941613)))) (node (node (node (node (lf 1597587) (lf 132507057873125) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 125355600674856) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 1794139)) (node (node (lf 30238650327059) (lf 132507057660081) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228243499) (lf 131955623329876) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 6510338139)) (node (node (lf 6241394717) (lf 141304359002337) (lf 6241394717) (lf 6241394717)) (lf 7010591510958326464662) (lf 7315497035) (lf 6913024067)) (node (node (lf 1335331) (lf 3309867) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 745555) (lf 7047274537))) (node (node (node (lf 1417373) (lf 9298240007368016167116) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 1966192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 122610245066955)) (node (node (lf 3246879176145877778440) (lf 1859763) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 35737416605737) (lf 126459138850916) (lf 35737416605737) (lf 35737416605737)) (lf 3837319128084159971336) (lf 105785658228184424664121374)) (node (node (lf 2214846491) (lf 3219847) (lf 2214846491) (lf 2214846491)) (lf 106115288719529) (lf 15906611405) (lf 55531981545509)) (node (node (lf 8338730055520019054755) (lf 3260741) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956087) (lf 414379549934518292) (lf 132506789404841))) (node (node (node (lf 1812127763) (lf 15772475599) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 68725718605901)) (node (node (lf 7969714099905612644488) (lf 68726725247036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1080961229026328744) (lf 128107132035209) (lf 53332689952801)) (node (node (lf 12819095707) (lf 3211535) (lf 12819095707) (lf 12819095707)) (lf 279256166205636650) (lf 1695947) (lf 9003074085041039229124)) (node (node (lf 56628003282983) (lf 3342685) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 6376022087) (lf 486447590205374506))) (node (node (node (lf 46731190509587) (lf 62129655382064) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 131954281152576) (lf 11879686315) (lf 11879686315)) (lf 125908377215173) (lf 139103053766869)) (node (node (lf 120407194837147) (lf 1040446) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 120410416455883) (lf 141302345441489)) (node (node (lf 10625756950164884652056) (lf 3211553) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 855786745484361882) (lf 123709085573321) (lf 15638257863)) (node (node (lf 127005875364007) (lf 116558433779736) (lf 127005875364007) (lf 127005875364007)) (lf 9371806279240076607646) (lf 729113) (lf 62129722712109)))) (node (node (node (node (lf 40134926082057) (lf 139104127639781) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 138549740404776) (lf 97318121808009) (lf 97318121808009)) (lf 141300197630113) (lf 51133398278171)) (node (node (lf 10256632915856673923090) (lf 811091) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11879702695) (lf 125358956118106) (lf 11879702695) (lf 11879702695)) (lf 113263121064130) (lf 6510338127)) (node (node (lf 10805813403) (lf 141304358772929) (lf 10805813403) (lf 10805813403)) (lf 9076653869361651826838) (lf 6241755205) (lf 15504023779)) (node (node (lf 2886000675) (lf 3326257) (lf 2886000675) (lf 2886000675)) (lf 864795044787617948) (lf 6107586579) (lf 62129454227497))) (node (node (node (lf 385055) (lf 9298226494919463764140) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 105565330604086) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 999920078253867210)) (node (node (lf 119307280507029) (lf 16980549845) (lf 119307280507029) (lf 119307280507029)) (node (lf 11215908654132681343016) (lf 139653278580836) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128107132035271) (lf 140202833862863)) (node (node (lf 2080595991) (lf 3326211) (lf 2080595991) (lf 2080595991)) (lf 105565532897448) (lf 5436465223) (lf 468429893160960036)) (node (node (lf 1315075283132653602) (lf 3342663) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 34638576148511) (lf 134705007239381) (lf 128108474212521))) (node (node (node (lf 10134659219) (lf 17114652879) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 126456320278586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 53332555767837)) (node (node (lf 7969822190145161560200) (lf 141304224653501) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959873587) (lf 8560226109437932765320) (lf 436900847076114464)) (node (node (lf 14966841503) (lf 3326223) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 1712209) (lf 9003074083391570215076)) (node (node (lf 56628540203047) (lf 3309933) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 51682952757270) (lf 15906726091))) (node (node (node (lf 86321931657363) (lf 17248952557) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 123158724870216) (lf 11879686309) (lf 11879686309)) (lf 1026937276696404162) (lf 123709890928845)) (node (node (lf 102815008776339) (lf 17249067255) (lf 102815008776339) (lf 102815008776339)) (lf 30239992635415) (lf 129207314784459) (lf 9445746397716005191888)) (node (node (lf 123705863954589) (lf 3227941) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 132505178579145) (lf 16577781959)) (node (node (lf 1035927981531652258) (lf 126454038577176) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 35738221944865) (lf 5973385241) (lf 68726792478797)))) (node (node (node (node (lf 110512261243017) (lf 139104127639725) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 1572928) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595480224) (lf 414381199000682522)) (node (node (lf 100615985488019) (lf 2023669) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 138553095848026) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 69825498701855)) (node (node (lf 10805813397) (lf 141303419248833) (lf 10805813397) (lf 10805813397)) (lf 35737953558553) (lf 13758980293) (lf 15772475619)) (node (node (lf 11208532131) (lf 3277117) (lf 11208532131) (lf 11208532131)) (lf 1135012671898615964) (lf 14698569923) (lf 7584161865))) (node (node (node (lf 1433759) (lf 16175161551) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 123157516910646) (lf 102816082665643) (lf 102816082665643)) (lf 14161600707) (lf 999919527894007962)) (node (node (lf 119309428007063) (lf 17114783927) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783081) (lf 139653412798566) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147913) (lf 1144037465621479630)) (node (node (lf 6375596055) (lf 3326217) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 6375989319) (lf 130307497681093)) (node (node (lf 125905692598437) (lf 3293515) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672815) (lf 121510330671253) (lf 1049465172316979368))) (node (node (node (lf 10403111059) (lf 1080992568866095278) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 139650460008506) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 68725718556701)) (node (node (lf 50031738724379) (lf 139104664395965) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 1663051) (lf 123710025212065)) (node (node (lf 35736342749209) (lf 3277077) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 62127843418185) (lf 56631493189671)) (node (node (lf 96218610196643) (lf 3187075) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 6510288981) (lf 15772442827))) (node (node (node (lf 85772108734610) (lf 16175145169) (lf 85772108734610) (lf 85772108734610)) (node (lf 15906218149) (lf 131954818023496) (lf 15906218149) (lf 15906218149)) (lf 4899528771) (lf 139103322218653)) (node (node (lf 837756402579759250) (lf 17249067199) (lf 837756402579759250) (lf 837756402579759250)) (lf 252231819058266134) (lf 129207314768067) (lf 9445746397715736690848)) (node (node (lf 106113677893785) (lf 3211559) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 1080978823360118984) (lf 62129454243941)) (node (node (lf 31338833174537) (lf 1376296) (lf 31338833174537) (lf 31338833174537)) (lf 292766964886405152) (lf 123709622493385) (lf 62129722662957))))) (node (node (node (node (node (lf 548899) (lf 110016382146554406048989228) (lf 548899) (lf 548899)) (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744801) (lf 123159866671256)) (node (node (lf 1677910035) (lf 141303419347177) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (lf 6912794691) (lf 9298154428528259072156)) (node (node (lf 6241361947) (lf 17114587327) (lf 6241361947) (lf 6241361947)) (lf 105015642841239) (lf 5436448843) (lf 6778806339)) (node (node (lf 1008894837821505688) (lf 3195179) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187757) (lf 6107603027) (lf 62129454243913))) (node (node (node (lf 630813) (lf 139104396091565) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 1867876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 121510733439179)) (node (node (lf 18143619768341) (lf 2023635) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (lf 44535120437257) (lf 69825364451359)) (node (node (lf 14832607389) (lf 3162371) (lf 14832607389) (lf 14832607389)) (lf 4362543145) (lf 15906513101) (lf 8634112179769926238370)) (node (node (lf 15235080355) (lf 3178821) (lf 15235080355) (lf 15235080355)) (lf 69823350956091) (lf 414379549934633028) (lf 128108608659657))) (node (node (node (lf 1543675923) (lf 17114734799) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 138550679928886) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 53332555816989)) (node (node (lf 119309428007061) (lf 8389492828) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607917) (lf 139654083887216) (lf 132504104607917) (lf 132504104607917)) (lf 119310502109321) (lf 1843297)) (node (node (lf 12819112095) (lf 3293453) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 1712335) (lf 134705812644005)) (node (node (lf 1368103) (lf 3342673) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 9002984002601856041108) (lf 59930565173291))) (node (node (node (lf 7748434236364146507923) (lf 62129722499121) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 125357211287616) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 139103322218715)) (node (node (lf 10404368998033204142098) (lf 1139544861982818492) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824099) (lf 12175328513094859710530) (lf 141302345474257)) (node (node (lf 53330676293661) (lf 3244315) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221082) (lf 12396716473473078771788) (lf 56631426072614)) (node (node (lf 127005875314855) (lf 102264782405656) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751548574) (lf 794713) (lf 62129722712165)))) (node (node (node (node (lf 1597603) (lf 139104396091627) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728433) (lf 52233044189259)) (node (node (lf 2080563219) (lf 141303419314385) (lf 2080563219) (lf 2080563219)) (node (lf 4228243495) (lf 138552693194836) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 53332690034767)) (node (node (lf 4093878293) (lf 141304359002305) (lf 4093878293) (lf 4093878293)) (lf 9076653869361651925158) (lf 5436448837) (lf 6913024035)) (node (node (lf 2617548835) (lf 3326251) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 680003) (lf 57731273269289))) (node (node (node (lf 1679517) (lf 9298240007368016167084) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 2064508) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 122610245066907)) (node (node (lf 3246879176145877762056) (lf 1728691) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 62125695672361) (lf 128658162139236) (lf 62125695672361) (lf 62125695672361)) (lf 3837319128084159954952) (lf 123710025195727)) (node (node (lf 2214846487) (lf 3227907) (lf 2214846487) (lf 2214846487)) (lf 106115288719513) (lf 8707854109071898132676) (lf 59930162274341)) (node (node (lf 1351717) (lf 3293509) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 119311307530437) (lf 128108608430249))) (node (node (node (lf 3422740499) (lf 15772475567) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 7969822190145161576596) (lf 141304224719069) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1080969475564880044) (lf 128107668906121) (lf 53332555735073)) (node (node (lf 14966579355) (lf 3244303) (lf 14966579355) (lf 14966579355)) (lf 279256166205636634) (lf 14966972615) (lf 9003074085041039229092)) (node (node (lf 56628540153895) (lf 3162463) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117047) (lf 6376022039) (lf 59380809154602))) (node (node (node (lf 46731190542357) (lf 62129386946608) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 138551351017536) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 121510733455517)) (node (node (lf 102814874558611) (lf 8523595838) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930791) (lf 129206509478091) (lf 123709622460577)) (node (node (lf 10625756967207516225564) (lf 3277089) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1548349) (lf 132505178595529) (lf 15638257831)) (node (node (lf 819750800968704162) (lf 119856968712216) (lf 819750800968704162) (lf 819750800968704162)) (lf 1581121) (lf 53332287332425) (lf 68726792478821)))) (node (node (node (node (lf 145138219417609) (lf 130307900350669) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104984289445) (lf 139649252048936) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 423388948615282762)) (node (node (lf 87421443301523) (lf 811059) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 126458467762266) (lf 12819243183) (lf 12819243183)) (lf 126457260597442) (lf 8523620447)) (node (node (lf 10537361557) (lf 141304224686305) (lf 10537361557) (lf 10537361557)) (lf 9076653868811560468630) (lf 7315497029) (lf 15772459235)) (node (node (lf 3422871587) (lf 3195187) (lf 3422871587) (lf 3422871587)) (lf 1135012671898730668) (lf 14698586323) (lf 7047258185))) (node (node (node (lf 647199) (lf 9298240007367613317292) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 109963377180726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161584323) (lf 999920078253867162)) (node (node (lf 101715631349911) (lf 16443547861) (lf 101715631349911) (lf 101715631349911)) (node (lf 11216124826914795126824) (lf 128658296356966) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 114912455614601) (lf 140202833862815)) (node (node (lf 4228112411) (lf 3350935) (lf 4228112411) (lf 4228112411)) (lf 105565532897432) (lf 6376005711) (lf 486445941139210276)) (node (node (lf 95119098552483) (lf 3162443) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 134704738771141) (lf 132506789159081))) (node (node (node (lf 10403094675) (lf 17114652847) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 11953868503918762827842) (lf 68725987057741)) (node (node (lf 1269787) (lf 141304224522429) (lf 1269787) (lf 1269787)) (lf 3691405347) (lf 8560262138234951729288) (lf 436900846807679008)) (node (node (lf 8191210140627843104918) (lf 3178773) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 62127843434569) (lf 9003074085041038983332)) (node (node (lf 10846928735012546469922) (lf 3342701) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 105015911309471) (lf 48384015122454) (lf 15906726059))) (node (node (node (lf 117108257235091) (lf 16175177937) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 125357748158536) (lf 12685025453) (lf 12685025453)) (lf 1026937276964839618) (lf 139103322218709)) (node (node (lf 120407194820755) (lf 141304358953183) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 120410416439491) (lf 8302034753247350751392)) (node (node (lf 106113677910169) (lf 3309861) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 132506252353741) (lf 15503777959)) (node (node (lf 1384489) (lf 128653061865496) (lf 1384489) (lf 1384489)) (lf 292768064666533936) (lf 6510288969) (lf 68726792478765)))) (node (node (node (node (lf 11275534473) (lf 139104396091621) (lf 11275534473) (lf 11275534473)) (node (lf 128105521225897) (lf 1638472) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933327044768) (lf 423388398255423514)) (node (node (lf 86871620378770) (lf 2007267) (lf 86871620378770) (lf 86871620378770)) (node (lf 1433771) (lf 139652607492186) (lf 1433771) (lf 1433771)) (lf 44535120453701) (lf 6376087631)) (node (node (lf 12684894365) (lf 1157564759124345056) (lf 12684894365) (lf 12684894365)) (lf 4362543159) (lf 14832738507) (lf 15504007363)) (node (node (lf 11476967587) (lf 3309885) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 14698569875) (lf 7584161833))) (node (node (node (lf 1695903) (lf 16175161519) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 125356540198966) (lf 129204361732267) (lf 129204361732267)) (lf 15235342531) (lf 1810525)) (node (node (lf 88520954912905) (lf 16577781943) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849705) (lf 131957099724906) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013061) (lf 1008928926708908190)) (node (node (lf 6375858207) (lf 3178765) (lf 6375858207) (lf 6375858207)) (lf 34638710399027) (lf 423382350740144198) (lf 134706081112293)) (node (node (lf 94569275629730) (lf 3342667) (lf 94569275629730) (lf 94569275629730)) (lf 69823216672799) (lf 134704470204565) (lf 1080992019110232232))) (node (node (node (lf 12013723795) (lf 1144046262452601006) (lf 12013723795) (lf 12013723795)) (node (lf 7315234859) (lf 109964048269376) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 105180088500219139439820828)) (node (node (lf 32437673615379) (lf 1153060609204256988) (lf 32437673615379) (lf 32437673615379)) (lf 11289668611578869858322) (lf 58829979623499) (lf 141302345490649)) (node (node (lf 53328528793625) (lf 3326229) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276715) (lf 62128917192781) (lf 57181517660230)) (node (node (lf 100616656707747) (lf 3219847) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 5973385289) (lf 15772246187))) (node (node (node (lf 116558434312338) (lf 16175145137) (lf 116558434312338) (lf 116558434312338)) (node (lf 15906349229) (lf 138551887888456) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 139103053717709)) (node (node (lf 981871590655615122) (lf 141304358756543) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913847318) (lf 981897982156300482) (lf 9445746396616225063072)) (node (node (lf 123705863938201) (lf 3227943) (lf 123705863938201) (lf 123705863938201)) (lf 11658630518499585654812) (lf 1080987069898670284) (lf 7047274597)) (node (node (lf 3837174995301750325284) (lf 100066832859176) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421881) (lf 123709622493337) (lf 68727060930637))))) (node (node (node (node (node (lf 141841429446674) (lf 110016824881924623630434348) (lf 141841429446674) (lf 141841429446674)) (node (lf 92919941079177) (lf 119858042454056) (lf 92919941079177) (lf 92919941079177)) (lf 106115557171377) (lf 119311240331416)) (node (node (lf 2080579607) (lf 132507057856721) (lf 2080579607) (lf 2080579607)) (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (lf 6912860231) (lf 9298167940976408625308)) (node (node (lf 2214830101) (lf 1153061708849987774) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 5167996997) (lf 6778806307)) (node (node (lf 1008911880453079196) (lf 3244331) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187741) (lf 5704933443) (lf 62129454243881))) (node (node (node (lf 630829) (lf 139104127590605) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 1884262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 121510733439131)) (node (node (lf 18143619768329) (lf 2023603) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688745) (lf 138553498501216) (lf 62125695688745) (lf 62125695688745)) (lf 3837319128084159971396) (lf 8523604047)) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362543129) (lf 14832738501) (lf 1876069)) (node (node (lf 12013887651) (lf 3195205) (lf 12013887651) (lf 12013887651)) (lf 35738356211759) (lf 414379549934632980) (lf 128108608659625))) (node (node (node (lf 1812111379) (lf 17114734767) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 139650191573046) (lf 129204361715875) (lf 129204361715875)) (lf 46734143692867) (lf 51133398294605)) (node (node (lf 119309428072601) (lf 8389492796) (lf 119309428072601) (lf 119309428072601)) (node (lf 132504104607913) (lf 139654889193596) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 53332690051153)) (node (node (lf 14966595743) (lf 3326221) (lf 14966595743) (lf 14966595743)) (lf 32439015923739) (lf 13893198023) (lf 128108474179749)) (node (node (lf 56627600613411) (lf 3195229) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 9003002017000365523092) (lf 59380809351242))) (node (node (node (lf 1220629) (lf 62129655578704) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 126456722931776) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 123709890977949)) (node (node (lf 87421711769747) (lf 2089087) (lf 87421711769747) (lf 87421711769747)) (lf 12550824083) (lf 12175328519692063703115) (lf 123709890896033)) (node (node (lf 53330676293657) (lf 3277083) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 114912858317001) (lf 15638257891)) (node (node (lf 100617059360931) (lf 105563317338136) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751483038) (lf 6510288921) (lf 68727060930667)))) (node (node (node (node (lf 13020446866) (lf 132507057873101) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402121) (lf 128654135607336) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728417) (lf 52233044189211)) (node (node (lf 3691175955) (lf 141303419314353) (lf 3691175955) (lf 3691175955)) (node (lf 279249568330498086) (lf 139652204838996) (lf 279249568330498086) (lf 279249568330498086)) (lf 127007486189767) (lf 69825498701915)) (node (node (lf 6241361941) (lf 141304358904033) (lf 6241361941) (lf 6241361941)) (lf 9076653869361651925142) (lf 6241787981) (lf 7181459523)) (node (node (lf 2885984291) (lf 3211569) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 679955) (lf 7584161893))) (node (node (node (lf 1679533) (lf 8855504637150434525356) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 2080894) (lf 58827831877675) (lf 58827831877675)) (lf 3615931174303144902723) (lf 122610245001371)) (node (node (lf 88520954929301) (lf 1108019663920054450) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 131956697071716) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125765) (lf 140202833862875)) (node (node (lf 4228128799) (lf 3260675) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 1695823) (lf 486445941139456068)) (node (node (lf 55528088969251) (lf 3342661) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956063) (lf 119311307530389) (lf 132506789388489))) (node (node (node (lf 3422773267) (lf 17114685647) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 53332555767885)) (node (node (lf 7969822186296669536392) (lf 141304224719037) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1080969475564880040) (lf 8560262142083443769540) (lf 436900847076180048)) (node (node (lf 12819095703) (lf 3260687) (lf 12819095703) (lf 12819095703)) (lf 279256166205571098) (lf 1695943) (lf 8707908163813707907236)) (node (node (lf 56628003266595) (lf 3318163) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117039) (lf 5570617367) (lf 486447590205374506))) (node (node (node (lf 1243008891927830546) (lf 508966138500743216) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12684992683) (lf 139650862661696) (lf 12684992683) (lf 12684992683)) (lf 954875284611965122) (lf 139103053766861)) (node (node (lf 120407060603027) (lf 8523595838) (lf 120407060603027) (lf 120407060603027)) (lf 34638441930775) (lf 120410282221763) (lf 141302345441441)) (node (node (lf 88521357631641) (lf 3178789) (lf 88521357631641) (lf 88521357631641)) (lf 35738222026797) (lf 132506252353743) (lf 135805324288167)) (node (node (lf 1035923583082487970) (lf 123155503644696) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738356260897) (lf 6510288981) (lf 59930565189709)))) (node (node (node (node (lf 145140366901257) (lf 130307900350637) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168319113) (lf 1490998) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595545776) (lf 423388948615282714)) (node (node (lf 100615582834835) (lf 679987) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450159) (lf 128657491050586) (lf 1450159) (lf 1450159)) (lf 126457663258823) (lf 6510338079)) (node (node (lf 12684861595) (lf 141304224686273) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 7315628109) (lf 15369789635)) (node (node (lf 6644097059) (lf 3277107) (lf 6644097059) (lf 6644097059)) (lf 1135012671898730652) (lf 14295916739) (lf 7047258153))) (node (node (node (lf 647215) (lf 16175161575) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 116560447045686) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235326147) (lf 999920078253801626)) (node (node (lf 119307817394327) (lf 138554908639444) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524526761) (lf 131956831289446) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 140202699612367)) (node (node (lf 6375596059) (lf 3178761) (lf 6375596059) (lf 6375596059)) (lf 101717040758936) (lf 5302214727) (lf 128108474425541)) (node (node (lf 125905424130211) (lf 3195211) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 119311307415701) (lf 1080992019110461640))) (node (node (node (lf 12013707411) (lf 1144046262452797646) (lf 12013707411) (lf 12013707411)) (node (lf 3288703019) (lf 131953878499386) (lf 3288703019) (lf 3288703019)) (lf 11953940561512800755778) (lf 68725987057693)) (node (node (lf 17044376608787) (lf 139104664527069) (lf 17044376608787) (lf 17044376608787)) (lf 3691405331) (lf 8560262142083443769480) (lf 436899747296051232)) (node (node (lf 1318945) (lf 3195157) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 62128917192783) (lf 1892455)) (node (node (lf 10847144907794660253730) (lf 3285391) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 140200551866551) (lf 51682952658966) (lf 130307900334283))) (node (node (node (lf 117108525670547) (lf 16175177905) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 126457259802696) (lf 15906250925) (lf 15906250925)) (lf 1026937276964864197) (lf 123709890928797)) (node (node (lf 120409073901723) (lf 141304358953151) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945638) (lf 129206509461699) (lf 9445746397716005191840)) (node (node (lf 123705863954585) (lf 3326245) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 132506252353737) (lf 9076843046387410583718)) (node (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (lf 292768064666533920) (lf 6510288921) (lf 68727060930661)))) (node (node (node (node (lf 13423018121) (lf 132507057823949) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160329) (lf 1736788) (lf 128105521160329) (lf 128105521160329)) (lf 9445602263833815416992) (lf 122610379350227)) (node (node (lf 100065759912082) (lf 2007251) (lf 100065759912082) (lf 100065759912082)) (node (lf 12819226791) (lf 125359358771296) (lf 12819226791) (lf 12819226791)) (lf 48933166964805) (lf 8523604059)) (node (node (lf 14832378013) (lf 1157564759124345024) (lf 14832378013) (lf 14832378013)) (lf 3825655849) (lf 15906480331) (lf 15504007331)) (node (node (lf 12013838499) (lf 3277119) (lf 12013838499) (lf 12013838499)) (lf 35738356244535) (lf 981901281160872082) (lf 62129453998121))) (node (node (node (lf 1695919) (lf 17114734823) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (lf 14161633475) (lf 53332555817045)) (node (node (lf 101715631349909) (lf 139654554501302) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607919) (lf 138554169589866) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 1144037465621479582)) (node (node (lf 3468267126628559306774) (lf 3195149) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 34638710399019) (lf 14027448523) (lf 130307766132933)) (node (node (lf 125355601207458) (lf 3178833) (lf 125355601207458) (lf 125355601207458)) (lf 96111964126363120197550110) (lf 9003002018649834406084) (lf 1080992018976014504))) (node (node (node (lf 14161207443) (lf 1144046262184165550) (lf 14161207443) (lf 14161207443)) (node (lf 3288703013) (lf 116561118134336) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 105181121531399715726917660)) (node (node (lf 50031738740763) (lf 1153060609204256956) (lf 50031738740763) (lf 50031738740763)) (lf 12550856883) (lf 58829979639883) (lf 123710025179297)) (node (node (lf 53330676293663) (lf 3211543) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276699) (lf 62128917192777) (lf 57181517660198)) (node (node (lf 127004935774371) (lf 92369177608216) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 729173) (lf 129207851638955))) (node (node (node (lf 116558702747794) (lf 17248952529) (lf 116558702747794) (lf 116558702747794)) (node (lf 8707709976289488486564) (lf 139651399532616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5302198343) (lf 139103053717661)) (node (node (lf 981886983818403986) (lf 17114783967) (lf 981886983818403986) (lf 981886983818403986)) (lf 279253416822489110) (lf 1053955576194228418) (lf 1859683)) (node (node (lf 123708011454621) (lf 3309863) (lf 123708011454621) (lf 123708011454621)) (lf 11658900736126696767532) (lf 1080987069898670280) (lf 57731273498697)) (node (node (lf 3837174991453258285064) (lf 102265856147496) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691421857) (lf 119311307448473) (lf 68727060930605))))) (node (node (node (node (node (lf 1335443) (lf 110016824868412175078228012) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 123156577386536) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171361) (lf 123159866572952)) (node (node (lf 3691192343) (lf 141303419347121) (lf 3691192343) (lf 3691192343)) (node (lf 3154468903) (lf 128657088397396) (lf 3154468903) (lf 3154468903)) (lf 12027736546106405347394) (lf 1826911)) (node (node (lf 4093911069) (lf 141304359002353) (lf 4093911069) (lf 4093911069)) (lf 135802505322663) (lf 6241755211) (lf 7181492323)) (node (node (lf 1008911880453062808) (lf 3260715) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139101174472891) (lf 5704933395) (lf 7047274569))) (node (node (node (lf 147339658756124) (lf 139104127590573) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123400) (lf 1917034) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 121510733373595)) (node (node (lf 3246879176145877778452) (lf 1859795) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 62126769446959) (lf 139653010145376) (lf 62126769446959) (lf 62126769446959)) (lf 3837319124235667931144) (lf 8523603999)) (node (node (lf 1302559) (lf 3195139) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 15906480325) (lf 59930162520133)) (node (node (lf 15235113123) (lf 3227973) (lf 15235113123) (lf 15235113123)) (lf 35738356211743) (lf 396363501956268052) (lf 132506789404873))) (node (node (node (lf 3422724115) (lf 17114685671) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 105565599039546) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 68725718605909)) (node (node (lf 6789122479188201341064) (lf 8389361724) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864788446912544936) (lf 128107668971721) (lf 53332690051105)) (node (node (lf 10671579287) (lf 3162383) (lf 10671579287) (lf 10671579287)) (lf 2287666513556575436826) (lf 14966972619) (lf 130307497435301)) (node (node (lf 30239724216359) (lf 3277149) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372719) (lf 9003002018649834291348) (lf 59380809351210))) (node (node (node (lf 46730922074131) (lf 62129655578672) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 128655746220096) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 121510733455565)) (node (node (lf 102815008792731) (lf 1040478) (lf 102815008792731) (lf 102815008792731)) (lf 837769598262853778) (lf 113813212455107) (lf 141302345474209)) (node (node (lf 10625612834976808796184) (lf 3178785) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 846779546229620890) (lf 123709085573325) (lf 16577798375)) (node (node (lf 127005875298467) (lf 109961363914776) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588483047582) (lf 729161) (lf 62129722712141)))) (node (node (node (node (lf 1122313) (lf 132507057873069) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 131952670539816) (lf 101716705222821) (lf 101716705222821)) (lf 141300197695649) (lf 51133398278219)) (node (node (lf 3691241495) (lf 9445818463007429755056) (lf 3691241495) (lf 3691241495)) (node (lf 11879702699) (lf 123159932829786) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 53332690034719)) (node (node (lf 6241624093) (lf 141304358904001) (lf 6241624093) (lf 6241624093)) (lf 9076626847213796245654) (lf 7315529805) (lf 7181459491)) (node (node (lf 3422855203) (lf 3309873) (lf 3422855203) (lf 3422855203)) (lf 139101174472861) (lf 6107586627) (lf 62129454227529))) (node (node (node (lf 13691617436) (lf 9298240007368015970476) (lf 13691617436) (lf 13691617436)) (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 120410684874907)) (node (node (lf 101715094462613) (lf 16980549861) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446953) (lf 138553766936676) (lf 62126769446953) (lf 62126769446953)) (lf 110514274869385) (lf 123710025195679)) (node (node (lf 6375612447) (lf 3293443) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 5436465227) (lf 486445941139456036)) (node (node (lf 55528357437477) (lf 3162439) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 121510599237829) (lf 132506789388457))) (node (node (node (lf 3025491222364862709779) (lf 17114685615) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944579064430763) (lf 125356808634426) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042054213) (lf 68725987057749)) (node (node (lf 7969822190145161576584) (lf 141304224653533) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1466419) (lf 7969930299079227113608) (lf 436900847076180000)) (node (node (lf 14966579351) (lf 3293455) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 1827023) (lf 9003056068993060733092)) (node (node (lf 56628540137507) (lf 3342687) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117023) (lf 51682952757318) (lf 58830449360938))) (node (node (node (lf 1243039678521843730) (lf 16175177961) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 15906218155) (lf 116561655005256) (lf 15906218155) (lf 15906218155)) (lf 1026932878649893058) (lf 139103053766813)) (node (node (lf 120409073885339) (lf 8523595838) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680279) (lf 129206375243971) (lf 141302345375905)) (node (node (lf 106113677910173) (lf 3195173) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026781) (lf 123709085556937) (lf 15504007335)) (node (node (lf 1035927981531660455) (lf 125354526933016) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738356228145) (lf 5973385289) (lf 59930565189677)))) (node (node (node (node (lf 145140367032329) (lf 139104127639757) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521160357) (lf 1523770) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545760) (lf 423388948615217178)) (node (node (lf 100615985504407) (lf 6577340466) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (lf 126457663250626) (lf 69825498701903)) (node (node (lf 14832345243) (lf 141304224555201) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 14027432139) (lf 15369789603)) (node (node (lf 3422904355) (lf 3195197) (lf 3422904355) (lf 3422904355)) (lf 1135011022429847708) (lf 14295916691) (lf 57731139051561))) (node (node (node (lf 148439304618014) (lf 17114734827) (lf 148439304618014) (lf 148439304618014)) (node (lf 96218878664867) (lf 119858981978166) (lf 96218878664867) (lf 96218878664867)) (lf 13624729795) (lf 990912328639266970)) (node (node (lf 101715094462601) (lf 17114783975) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783085) (lf 138553901154406) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125705) (lf 140202699612319)) (node (node (lf 4228112407) (lf 3211529) (lf 4228112407) (lf 4228112407)) (lf 105565532782744) (lf 6375989323) (lf 128108474425509)) (node (node (lf 125905692565667) (lf 3244363) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 134705007206597) (lf 1080992019110461608))) (node (node (node (lf 14161191059) (lf 1144046262452797614) (lf 14161191059) (lf 14161191059)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 11953940565911115702338) (lf 68725718556749)) (node (node (lf 32437539397651) (lf 139104664527037) (lf 32437539397651) (lf 32437539397651)) (lf 3959840803) (lf 8560262142083443753096) (lf 141302345490653)) (node (node (lf 35736342749213) (lf 3227925) (lf 35736342749213) (lf 35736342749213)) (lf 103916399648923) (lf 53331750395977) (lf 57731273252903)) (node (node (lf 10847144912193109418018) (lf 3252619) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 140200551866543) (lf 1777753) (lf 130307900137643))) (node (node (node (lf 117108525703317) (lf 17248952553) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 128656283091016) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 139103322218701)) (node (node (lf 120409073868947) (lf 17249067231) (lf 120409073868947) (lf 120409073868947)) (lf 279253966913945622) (lf 129207314800843) (lf 9445746397716005126304)) (node (node (lf 123708011454623) (lf 3162407) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 1008921229322191048) (lf 1908841)) (node (node (lf 22542605918217) (lf 139648178307096) (lf 22542605918217) (lf 22542605918217)) (lf 292768064398032928) (lf 5973286937) (lf 62129722662989)))) (node (node (node (node (lf 13423149193) (lf 132507057823917) (lf 13423149193) (lf 13423149193)) (node (lf 6789194545579406164104) (lf 1785946) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 122610379350219)) (node (node (lf 100066162565266) (lf 2007219) (lf 100066162565266) (lf 100066162565266)) (node (lf 1433767) (lf 126458870415456) (lf 1433767) (lf 1433767)) (lf 48933703852103) (lf 6376087583)) (node (node (lf 12684861589) (lf 1157564758318907584) (lf 12684861589) (lf 12684861589)) (lf 3825655833) (lf 14027432133) (lf 15772442819)) (node (node (lf 11476983971) (lf 3309887) (lf 11476983971) (lf 11476983971)) (lf 35738356244527) (lf 1744981) (lf 7047028777))) (node (node (node (lf 13825851550) (lf 16175128783) (lf 13825851550) (lf 13825851550)) (node (lf 129204227498147) (lf 128655075131446) (lf 129204227498147) (lf 129204227498147)) (lf 15235375299) (lf 53332555817037)) (node (node (lf 101715094446217) (lf 2072701) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751766697) (lf 139653681234026) (lf 106114751766697) (lf 106114751766697)) (lf 114912455598217) (lf 1144037465621381278)) (node (node (lf 10805829787) (lf 3244301) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 14027448519) (lf 130307766132901)) (node (node (lf 125355869642914) (lf 3211601) (lf 125355869642914) (lf 125355869642914)) (lf 106115691405495) (lf 8117540287063797563540) (lf 1925227))) (node (node (node (lf 12013756563) (lf 1144042963649282222) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 119859653066816) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 123709890978005)) (node (node (lf 50031738707987) (lf 1153060609204125884) (lf 50031738707987) (lf 50031738707987)) (lf 12282388643) (lf 58829979607107) (lf 141302345490641)) (node (node (lf 35736342732825) (lf 3162395) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 12396644407632502292552) (lf 468430992672604198)) (node (node (lf 100617059377319) (lf 1245208) (lf 100617059377319) (lf 100617059377319)) (lf 7084410014100092207262) (lf 5973385241) (lf 1062978719843958954))) (node (node (node (lf 116558702772373) (lf 17248952497) (lf 116558702772373) (lf 116558702772373)) (node (lf 1433647) (lf 119860995244116) (lf 1433647) (lf 1433647)) (lf 6912811079) (lf 8265136760400524181660)) (node (node (lf 1286173) (lf 17114783935) (lf 1286173) (lf 1286173)) (lf 105015777091751) (lf 1053962173398221003) (lf 6913040483)) (node (node (lf 123708011454617) (lf 3326247) (lf 123708011454617) (lf 123708011454617)) (lf 11658900736126696767516) (lf 1728595) (lf 57731273498665)) (node (node (lf 3837174995301750325256) (lf 105564391079976) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744829) (lf 123709622395033) (lf 68726792429645))))))
set_option maxRecDepth 524288 in
private def p2312359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a443698cc58a62173a661c40907fe0c2a660c02b005a0e4265fc15107c932f62ae87830fca219265dc5d9188132e63bd875e996f0f2404b830c996b294c1b88a6697e31bfc5f84cb385a232c61ce82f4995f06d43a54cad87ba2412655c6330c6a10f427e4ca98dfe1c04559494793b2251a653c43109f9329608f8b9a99470abc4364ca185ba0c4a3eec7dd0c71327e3838c56986b002402c8c3497f72fec4744c9d8fba0da264dc05f01f1326622784a4992f0cbc2094c958826324e1cd88e883fb00440fe4c918b121a242f185ce991f11fc646c55d0949322e34688e69913110c2d14c87874623a22cec00700161672642c2f30ec1320e17b8b2905e9252e4a58036990311fc2e94c7f8f0e2bd263ec7a10e9131ee387889698f3206c6194c778b12174263ac90b179d31ce2c486890ba131c600480f7186931be31d88c298db118c3b4c7490ed21102635c7f50e5931a61b58c678c76231a632cbff0831318e449875c98c31fd44614c5f8e0e1d6a62ec55d0be61b3262dc3ed0d9d31462fa8c5098b31f843964c5783961d7262ac3b311dd1c8e00380090e45314e2c08bf898a305943674c4f855e07fa626c5dd189716042e84c078e02301a624c0810ba1311e04385d0988b0abc4334c43889e168a620c5810b4530fe3348630987b1c043f1872e96a31e4c5a8493b804e13844d9893a98770b446004c3983ce1dd261bc66311bd30d627e86389867241c46e4c318b021692617c90711b530b639188ac985715744324c298aba21b2613c44d0e5930962c5892298471a1c3184c21810e307260fc7eb118930761ce82f698371c043f684510e59306638087e30f1a1cb260bc00512f2249e4ed89269317058c4a4c949006d24ce4c584e1126626ea60ac26304ba0fe2609c7cf0f8e14242704c1182ca1b4a607c47f0ebd30360e1875c981721bc4704c098d26239a603c7e31249301631e85a2980724ec0134c018b02225a5ffc36b118d2ff632788c2924b1e4c5f84923924a248a5fdc39b06d610625fcc47f0b9d2fde3f588c297eb1f844614bf38fca230a5f8c44f0e592fbe26f84db15f926ce4ec89b2872b10c428c847287270e54014839297db164c3194b6f916224545f58b6510422dba5f5c8b111be237433e8b9a973b15cc5ce4be986522f9e0f1822696cb0e3c5b24be58a46147c3a44be386520c2a5efcbdf17c319dc41288da97bf2dcc46d88dd0cf22d925eecb3109f520c6294802f0cf220c25ebc52508d91e7629284728f2f1e5c3ce8a010f2229ca3cec79d0f1e28223cbc79715592f4e5e98825104e2f5a5edc7110e9d2f665e9882310422f5e588802f17ab0e3c46f4bd391b623741c68b1097a30044055479794f21e5c5074b118cde2c425e7c3cb12092f362ff86f89797210459e4b8f823a14a45c74bc9858a10525e3c1d904492f163f0874897870ecc5c34bc184ee00ba5dfc3a911d121a63f08868977b1a4c5ddc3a911d52ee60aa80ce933b00dc1de894d13aa26724cbc9db132d2ede383878115e92ed638988ac976714cc47349cb93b2272a5d8c2b90825254601b893312a12ebe2ae86d2975b1a2430a4bab81ee18e25d4c55d09552e9e07b8368974b0e1c46f4ba3903a00ba5d0c69711d92e7e410888e973b20744474b9b90422e3a5ccc6ff0eb52dee1df8b7a972f0b741ea8362972b0a7401f4b9388ee1d6a5c8c69711cd2e3e411802e971b11942de4b8b85a20bd24afc9d912bd2e2634388ea92c3276c4b04b8585ba2e125c3c69311d52e161c3836297070e6c4754b818d3a23aa5bfc2c508352df635584f70c692dee16e830c96f31e045bbc7070eb92dd61b888c696e7209c0174b718d0e239a5b7c67b11b52db634688ea96d7164c5b34b6989f218e25b3c65f0c652d961c6802e96c711740064b618c82231a4bdc9d712f52d7e48588da96bb204446e4b5b890a1d6a5acc707112d2d5e23f84a696ab244c46d4b538b121a6c24285ce930f25944ea898696a3113c3984b4f8dfe1cba5a6c583112d2cc628d8b30969726cc4ec89a296931d3c3a58527103e00ba5a3c74f0e96149c2364b458a9a2ce25a1c8531683153401f4b3f8e021f8c3e34b3d907e00fa59dc7010fd61f1259cc2a1007d2cde38087ce966b070c0d44b3384860da2598c51d11b50d5e45583570c652cbe3f187c8965b1c5c4564b2b8fc61cb2594c08f011a2b82593c7e310c92c960918362964703dc3194b21810e0bda58fc1cb05e92c7646e88f111591f4e3e9890311ee0d8c44f88dc96371adc58cc6b5007d2c5e45b871911592c562cd8b138b320032588c66d005d2c3e1c58af2961b0b8c585c2e500192c2628e802e960f06ac0d44b05909e2c0e426803e9293252449ec027125324a449e492392460012580c71f09f21f7a57fc72100192bf600280271246276449d4afb8f1a1cba57cc9b313b226f257bca7115eb11fc3ad4af39032205c0174af189ee1ad43184aef9162238a576c8a9114a2b5a575c3b311d12ba62278a7095cf227444d848989122b96279844095c70d7c3194ae1839e074456fc005006e249c4ed894895bb252401b4adb85a2225a56cc1dd0ee92b5e0f1877495ab28943c08a2895a72a143c08a8895a3178c2f38a70959f2854566c31b14312b2e5658aa90f022ab2565c77b0f1a2ad2564c5dd0bc62a02563c113005d) (ReplayFast.packedGroup 6 0x442554e2d8e221e843a54e2b8fee156c4324cd591be236c66a86329bc73744336866f1bc538a657988dc9c4f151c6534e258ca2193449e4e2388ee26e2710c5850b0e248a2abc64d0aad387e2c8892a9bcb22c46f24805900a387601389d29c370edc475449d893a126c3664e198e1a385e2c788969c2b07240e28ade9c27209c46e4e118c7e155e2ab86cc9c1f110c706c74f0e9209e40dd4e0b855e0fca0ebc20103fe062c0eb49af935e268a704c2af17092f76459881117ba332446d4e079576157453b4bdd904e22cc38988dd04ee09b43a887df08c615245ee4e059366300a701c45500da256c4d64e0183d6002c0cc8b469bff37fc54085db14e137fe2ec85e114dd37f61d98b1e9bf70ecc17b4df98a9a12426fbc8110e9137d615289489be7165423184409be30a944354def876e0ed44a44ded8b12225a6f5c701112d37a6496895892bb037c57e409192ba02426f3c957127d37966e8867d0cf6378e5798de196ca23726efc6ff0e0229444238a529bbb2a743448a909bb7115400289ac9bb31bfc3808a85108e2a1a6ebc8eb145936ee6dd80e09bab24ac4b14dd38dfe1c146e34dd191b6237c6e7c38f15e5373616f81ec9b97059c6e4c93112d5371e29a8487000a26c26e2c64d1b8711442d14dc1925626da6dfc6ff112d36f63448a1e9b77258456e4db994320c8c4fc4db791d60e8c50c4db593f20c7450a4a9b95361a4c34e8a8e95372a9c3448a9a9b6715042a584d49b63156c2aa89489b5f294c533839d069527ce2e889f3010e28fa6d6c327002208020c1c145030536ae14d829f035136a62a584969b4f0e8c1d98a3099b723ac62a8cda9b47368c55f87eb156136960a580f89b472afc6ce8ab09b4332a46cfc7eb0e593676380872c9b27364c55d87eb1559366e2a7885d0d7b00e435f46b98d7a00ec35c4d998b2a1c7c4564d97829e026a6cac465099d364e3f287f5155536464f58087146d363e2f185e913d9362e6c588c29b1b170c09085bc9b1728843208a1e9b13230c6c3c7f5144535fe2f18a208b9b225c3af85cd05f133663a889db8336276a636c2df05c200325efc4f908812e160b2832107f1276e13581ba93b30b441ce8317163d275e0d78b4e93ab22cc63649cd922e2f7a4e2c5db18a526e63bc8b98936b22ec66c49a9877e2e124d0c28f1afd009e4d08026800b26840024991934226424bac9a112e925fe4d0897e9273268449c495b9342256a01bc9cd006d24be4e6892e932b27344dc494193aa2502498c9d5126124b64ea892c932727544d4492b93ae24aa4b8c9d712e1255e4eb8956928b276c4a2498393b627124c0c9db136925de4ed898292df276c4b7495593b625524a7c9d9130125364ec897685b7265416d494593260b6a01bc94f006d25064a68036804f2514013493f927e009a498c941004d00164988004925f24bc002492d925a0012495c92b000917562f385d498db1c6c6364bf18efa2fc23b4c71b0ed130d62cd8c3498e3166c6384bd9922a2f6265cc6ff197136163bc8ce287c31e8c1f04cd985be33626bec8bb1af9338645d8ce0996f0cac65b4d0f84d6343a63ac8b918e9329e28c8ca69b0717a46234d8191260b4c0d8872e9aff09a41654d7d85ba33826bdc1230d0a35e601683989ae724546b94d778032033a6bac4f70c6135ce1c38b8f971e10726b8c6f70de205fc3024d6f88fe34e26b6c179083935ae2a1888e9ad32c543184d6780321352697cd2f15112d764578b5c9acb08142684d638d0e1bca6b0c3b911d1357e00c80d09abb06e41144d5b837200ba6acc69d11cd355e3eb863681d703ac0064d5582de00ba6a9c111082d354609f83629a9f052c1b14d4d8ae61bda5c7c8dd171e237a6a5c80d101e00ba6a4c24106c1251e4a380369a8f22644824d4584de09326a1c47f19cd350623f8c5e9a7f055436a4457895212ac21084569a7b0eec34c88ea9a772c3407883629287009c4e689429a731a7469bc5890b9d34d6448872c9a6704843794d3191560d8a078c0f1001934be5438d2d8fca2312695c64114fd34a60a2841a9a4f1bfc5414d25915e2f4a493c927000926ae4e689aa9a4718ec3184d218c822fca68fc2b11253009c494898c934f275c4d34d1d828e18e268dc24706c12f7e4578bde9a3326fc4d2c9db1349345e1c388dc9a2b2414689c6b31a01344659485d09a1f066c0df4d0d8032031a685c053022601f2684c1a1033e0d82683cc0915011d4e0e7870b0eb91d363a6889b0ea534162b786f29a0709241b04d018a9e00fa67fc6ff0e5e219c3ae81ab19fb0a8c0e1821e99f719046304cf1888611dc6784cf9827e04440c14bab9756003267bc007013533d61158b3e99e713dc01f4ce799ce1d6a678c551099d33be43381ab0546087a676c36b118933ae32088c299d3162453f4ce79122174a5d1c4670e9120ae40f8ba2905320a4016882a935f27644d74ce58e5e1ccc381845299c71bfc3ae4ce183c60c2a3c8c7911889337e16883b30695337657588e919b70e8c5184cd983ce0c4a66bc02b005220b266ac63104f60f8e08a8b31005d0f86388848d0ee90c461f1803907c10c2618888a50611175623f85d499a7021c2ea4cd18caa231c08386ce999f0eec666c6a711d530e638e88bb1871332e14d824c999319f433d802e8cef19dc33c802e998f)) (q (ReplayFast.packedGroup 6 0x2d6c241900789ca10b2802c5d30a721742801c1c90eb93ba648b8ee8a00306bc0d68afc9fff0ca41df8d7c9ffb0f2c7fdc32906113fe6400837711893fde43986f69feb22c44564ff388fe162434485ce9a7f154469f4ff181ba0e8409e4fef853e07b27f6c4170826223448d4fe98b123fa27f5c55109a13fa634e85d09fcf24d40094fe58bfe133a7f1c3ad12913f864838904979f22e45e74fdf8c9e31027eec6ff18013f6e2c085d29fb3153c3184fd7825a04bc4754fd585260b2a7e9c87712093f461898fcf8656026a7e6c29d03d93f2e195817f08253f260a3809a9f8f070c1894fc582ee1bca7e1c28b05060fca73dc7131cf5161e16a8587112d3f0622789251122169a7dfc64f118d3ef643183f89f77191c4634fb98b06191c2d24fb7855e15744354fb587ae0d8260bcc1703a93ece12e83f29f6320dc4904faf848e0da27d6c24d06cd3eae04782f69f530d543194fa78d12360a464c7f511913e961dd82f7027223aa7d1c51111853e8602280e09f3f164c2e24f9d926226625e4c91517913e6e32b88c29f33108c2704f978b12360a72dc6951cb53e5604785d09f27193c6304f91926226641bd4f8d81ea3e3431c4f8f8d6e18c27c6c7db06d13e2e35989049f130f147c3c38706c13e1614a82c89f0717746184f8187ee041c1f94f7f8a1614346204f7d9ef60fd4084810518613dee087810b18613de634486cc9eef0a9c43340a7810e029a7bac8a5078a244435689049ee7077c1e383089ee3230c44b87270b453dbe2b081610da93db60bf841a9ed705440a583649ed305540634f679c4225b40d84f65839607ea2efc5810bbe311a7b1c0d1019a05040c24f6189a63a5c26b4f5f829218e27aec5470c6d3d6e0a483de9eb3061c0c086dd028624127abc815102600ba7aac1cb0e120be47a9c08d12553d4623f878b8f161d7a7a7c4390a7e125a7a6c483090a2b7a5e0c8dd11b61d2c0918bc09e970e241c58cc9005e149c46d4cd3885e125a2f2c5e50d22334a7a2c47708fe3d127a4c11706cd3d1e13783669e8b134c53e4f4386c609b41b44f41827e1bca79fc287032208ca79ec2af0f3621aa79dc6fd114e3c643964ebb8abe3aec4df4f3985ee3c7c1d389469e6f2314461837906ee14347714f35828a0602799c3d506c13cc628284529a2f227c68b4f2f913a18cc31c81230a3600ba795c80111893ca637f87790eb6239c29c8f2b11d23ca409d87790dfe1fd44328947137a1cb429c850b0d26157a796c93d1e453cae3bc86ff0fea219424d872c9e530a2c6c24f278e363c9638e800c9e4714e4790c13b15b93c7e17b828b05f111e62c584790ba53c763d8801909a53c6e39f87450a553c6622185bc9e2f11ac63e4f1590363c4e45788da8d431a844734f118ae61bea787c17f06560342786c5830c293c2e02880789e1317dc2554f079226237a740c8b11d013c163c68a089e071fd44324f0191663bca77fc6590cae37ba77ec6490c9637ba77dc95f02613be62ee8e9a9def05fc37a4ef584f60e42779c5930cbe1702778c4370a8a1242777c67911bd150637a86fb0a8215e2776c9bd0abd3ba66e886791dd13bae1da88e896e720945b94ee99ba238a4773c38d0ced3b96458867311bd005649a80149dc7157c770c02713853b7e5ae838f13993b760bb84189db717e432f85931cc13b6623f8ed78eb622442e74ed59d9e3b446018ed38ca61fec4614ed18caa0dd44634e8585be3a12767c3731d9b1ff44624ecb86e62312764c46911661d22190c3211d8f05941fb4ec58e1607143ae4ec38b7a3b06218851908dd3afe6048a2c9d77269475d893c9d7b239c5164ebb835e339275cc6331d6f3a0c2e24eb588fe1292759c5811519156e2ad851310c93ac60ad808502793abe38887ba9d5b1bfc55c4eab850a07fa754c8b10b2619a42e04ea78b262a6a752c58b0b9d3a8e15587fd10cd3a8606680cf0232061274fc1c31b093a760408c4a9d3716042e74e9985be00325dcc6d301022ee274bc53f0af53a2e74586309d2b166c17088ac9d23253c11a4dc98c863a420b3c6cf0d9a04ac0b3855b1b911f9e2ac87e710c93a4e16f872111593a4606c86149d1f0b8416f8e8d89f20032745c14b0c6d3a260b3894112d53a1e369850d0d9d3a160f2830a9d07044c02980789d0322cc5574e7f83962e2a73ec8af1022238a73dc8110ea139e61b988c504b60d2273bc3b7076a2b7273ac80113ad37ee1688dfa9ce701d40924e718bfa3982737cb87144139b60b283f49a57193c6954131826201240714e6b826e04b40544e6982761a4456e4e678dfe1dfc39849c78cb624c44e34e65808616342e84e3b927a2b7434b8e3b1766194c6e5cdcb0da5398e234874c9cc322cc23485bc9cbf163402485d09cbb118c2de4e5b825a1b3a72cc95f1805395e35288e69c771a5c71d4e559c9a28b2729c701144d394603580aa9c9f237c46e8827162139366048a209c9705944ef4e498bda251c56e8e250b0a16942d184510892300c03489269c8f260456e45858b0a161c4934e458e261d2a644c63b1911390e536839d148939063498c4a9c7f034c3194e3d91c218cc1b580d3069538ee5d986cc9c73113c399498781c6261c11a42a590ce21941528db09c6f051420c4e35802207fa719c04501c538c64bb8adc9c5f1c4c40a87508957) (q (ReplayFast.packedGroup 6 0x40c60186111df538f600c860291b3186430981351f4122263d9888e8db308ac13e4405879e43da1fdc3fb080a1a1c36c88e1173605f45c184168db319dc36c82c3083910161fd8405173623540be86f711121072202c3fb11c2198c33b8a1f058610541cd8b8087f722bc5119135144a1dec44f8899070e236446b8a1707f605dc1fe8407080a38f450a830b2253070c6714e3d916228744578a230dfe227416883b3112e38f48994405913e2264343854f209e0c2c62a8a1487f70e1c50b8b650ae623644578a23226a28943bd88b1143a227c44c86f70df61a1c2eb84050a9e44a41fd8ce311de3a740e1913ca253106c89f8b38880b2d942b988d90dee0e1c50b88af1446289437f88b1143a0af42028581228644a4680514395b6285289ac8af144622c450e8841106a20fc513803f0e0205dc89a82c310ea220433b88e10dee0e1c20291292283285c61d8a14a26b210441f803f02ee44fc89a8a1b0f4e15d444788d711aa10640a886f6a27f05dc20e841b11b22d940a88d4ca26b22bc51187931162287422785ef108220fc01f8177106a289c380889f11321cb43f0913511c20e1c5b283fb142e15cc37b888f0d0e053c3b588ef227b0c4c8984e9d8d0e3a7289ac63b0cc644d289dcd9d144d44e60a68062a26f18cc50f51358b4644ce2c18a1ea2630ecc50a4f8d913e22747c6512f81260032896c177007d44ae7948a28a253227c44c814f02a20c32893c1df17c5449602680e0a24705746d8512183ba08922a5c54b1729447e3188a1ea23b09dc1b0511b8d5600fa6cfc7011b3d1df623f877d1731446650b82d11429445e28d84fc9ef317647bc5115829a0f7a889c6390c62045c07c5111899a10dc24b510f80521a12886ca550fea293a885c05901f13236461878f9b0e28a22f5c78f089e17ac6464a8f9a562a043238a8e895f12bc259852aa213441c31c8631022e148434251078a7a145c2bd5105872a18e4318811722071494342510183be0c2a87fc11f073143f61508858a1f7120c64150f989a6135428f8472a1ef0f3401f50f5829a2d12879c019045143c600c8226a09f0a7c01f50158e3e413a6d0c7bf1b41275e3bc901490af22cc4eb485590aa00f442b502d912640b2877c78f1855414e3c48c56a09f139c8294f178e02413a4ebc81d1e2d155e2f585568eff1dfc4eb4dc78852371a6e9c42b1ba536b63cf8dac93ab16544ea4e758efe39d2826c72120993dce1948f729e63108c7984f3385ba3cca6f9c7151be5404e0cd9012a1db134c29f84d6a1d721445a18b950ee93f2602c8fc8a1d306ec3a850e78e12120c3ad50e5916611a42e250e385a22d62870c3b31715437e3278cbaa1bb0b8c456498b82ba262a86dcca70c6143664ed8360a1af22e416e83d5061543560038078a1a7002407c4ad989222b62868c8b71159433e7aa893ea19b098c12f81faa19706840f54f9d9f3a0e025c9cb93099d43262fe85c0a18f165c04f45e583b60c2a159c947090a1792142c3f507f20a1415950c58ef62d3a69acd350b4542ce38290b2a1870f2c5f150c18fc6219a61ec78d187942fe1718360a17b23a41458ce29e570dcc79549ab9356263a7e6c09b1f9942ee12f82b29c83176472050b98ff2300a85bc229044e06640df50b59016236a859c18b0e5d42c608483f4a15f021c6a150ad91d604dc2e850ab86f21964463444b8cae112c2d15023854e408a854c7fd055a219a6e6c30d1b9a0c22853c5dd188142963a48751042e1eea851cf7108a942864a889cf0d513b361bb8ecca13f021435385d0a13b1ff4462909b84be219a84cc32919c12c8e2cd8b22a12f0eac474509591862f162218bc4a127064c44b509186e22312847c37707e542362998864a11713e43184ad78f4a2b5a844c2af07f1421e00480789f7b3ef4369508580b218ca841c43b092d420613083f2a0ff242446f507d8626082c186507b81ee0d9a83cc7ff118541de3f5872ea0eb22a44508329061941ce2c4906ea0e30414770cee10ac141be2f38bf8a0db191c461506b8c9e2fca834c43508e5419e07b8636a0cb10d4237506380ba016c4564fdb8bba3f6a16dc92d05b5418619780cea0bf03440678051013d417645d88aca0b71584369505989aa334c26b5057806e41564be81d2a0a71184828c54d0881413e3f187c4988717bc6214fcd861e3f34186504d84921f7a825c28511d1412646188c70ff60dd46015047914a0d8c1b4812304da00ba822c2a107d200ec42d4e1f8a52048c017458f8b1e387a821c11101f5410616b8896a07f40ec33c8677173640f61c488dc9b77186c3098133020636ea81dc8df11b60e2c5cd50398aea17e43784c278ffe309a6fac3cf1209154e4328ea310ce1f9c2a98df4a06f1c5481ac717001940ce48a82c5111d1b1e46386c707e940c65358a571962290a7e0c5ef1f8140be2ba89190df540b62c382d3125540ae01389d310053d762c98f5d17d9365e02e8d96a053058c32886ce9e9f135c7a784d280f7015c03d502793f2289450a8a1913b2285a812c4c117ad408e15689489d4b108475250218246045c1b2501f823e01e280ec5fd0191406e28c84fa9cdb0c947365019822a03e280bc25104f92d563398b54a02b1fd45a7501384d6092a808c5ed0b493c862998f20a01f1a9c806c3ad11d9402e48488daa013) (ReplayFast.packedGroup 6 0x2f32917c5f922cd48b638887a5245706d45a34bc590ca2f142525123a2460fda4aec7f52121036606c895c9c170c8c7055229872a1342913c095066d459e45987110f46459a912c097066d488e2ae8f3ca44303d401f40e192be038290fcb5f11be0e3c5b9521d803a087a90dc3dd007d36362e18d8d00f148660ef8308a42f171405885bc8daf1b6c36b52158f56122c5765213865a483a36bc6d70b792a4e31e8a92a4230f7404c8312a41f0f74906c09706112b5e3888ad6a4170efc1b1520983c60ca43d49207a1ea4262902c54f2407054459c4e5182be3942900c22b160d47fe4258849007d47f64b8893ea3f713e412551f98f361f9462251f78fca219a8fac36f1b6147ce49089049c7f2dd41a5863b1c7d47c6113822504e20b2a8f7c02f08d616f28f6ca8f118d07f619381fca3d709c416451e98bf645c42e051e790a24796429803e980b110c60240d78d5e035a8f1c8b322cd47860d0819d0445477e1958b7aa3bb078c45d830e98b7178c349864f118e316c5c351db8c8e1862446c88d110609f28ebd1d70c6547662c98bed23af18c407784f1005d41fe2cd800c9a930e246a449e58ce622c483f49e1a3ae279418d89e0a3af0c9418f8a309e6b1bec79a86f0a3ab09b412751d382ea0f7404b8152a3a31e6c43251cf86a20d3416b82d906ea0dcc57e51cd836a1d3a190c2af064137e66fc8774a3970cfc3e34efd9dd623a435083b71d9e3bf44a39048a393210c01f51c78036133a8e2c3f3054e0abc0e982350eba224c1a451c3873a3a428e0c245007d46fe339900a87fb0ff448186f6a37b0e6c5b651bb9b56093a8dcc1e703b61eea445c88b0de946de1c28383005d46d647191b3871646c61c4802ea35f237c46d91ad87162dca8d5c4db129146a61c48cc8a34f241c81d503f922640fa8d1c3bf061541be34e906ea103099c8404fb384c63eca8ccc8b10bfa16f423285c1158e094c8cc845b001a398451180770886285c07e80f91b4a335401d8631194e2bcc577836b071a28648d18a210e4206246438a2d106e23c44238a29115a289456a82df0dfe2854398831b13b20e740d883f512e6058c7158942a34717f48d151a5847a0d828d1c8b10ce646642de85c11cc2110c2328077158e288c8d1838911c62e6c5798a291832289a8d1ca171b4a03f466a8909122e28b48d0cc87143146660309198a33f20e48cec83b007d466e41c803ea33301cc8644a09a33228243c48aa8a3331dec3ca8a0aa32f099c7c85195913e464e1b0836304824646077802ea31f2a645c08ac4a31b1bfc3bd872ca31719ac333802e9903179c64050778e0241da8c4c277037d461e8278312a30b332441751839472072c54f4e9186363a428c0c64f17ed45fe1ce8e90a2fb16640178b1109da18c28bdc38b07120d540178b1109e218d27fbc8711fed43d645d830f21ea1dd28bcc117221545de1eb829b06c1353e0a88d4e83d722944548775053e07aa8bac009000e11cc01681bea2e717042e285f908dd45c63388675005d45be2f08bf8a2db199c31b424b8fbe0a6c125516b873a45a618d8c82a2cf11a473087490e9e36342948279005d1e2e0e5878aa2cb2274332863289eb002c27a824c81af13c4017866501d218ca034c93d124e01a406b804ea2c706d46d5516185c600328afc0090135442e0a3910aa2bb35d450f515b823206028acc7e5144d455e076800ca2ab054487d4c998bde1e4c64c51538d2628825b3c89d16cd4546516914f87362e228a6c0d52297324c5165149847e00328a3c1110ded451644f80ef06cd450e3bd8a24a27f0d0430a50f18f6643c289ec31f142943ee0a486329c430dc47dd4de98c7a32ea6e0cde900d9305e6df8a2281ab240c06a4acd912e140e2c08a1c81ab03543088a15080a2b3460b8a250a0622bc511877b01aa184450a86ff07360a843ad803f07b2285c1688b5b21f503566e08a190a06210c514852d115e288c60b8a250dfe1dec4588a1d109a289c3f180d5142a0f5450b8c3d0f8e08bc11682310f22338c0d881d3129a25b206ac7e30dfe1dec8298c1908a211245a788670ea6097415381b112da25cc4a38e211246250c04780d505aa01a40274dc18a06210c514852d115e288c60b8a250dfe1dec4588a1d07960f1450a8a17109a289c3f182d10b0e225c60d8c191e2e1f1c2c184251f3208c46e04c17982e28641e783cd226b214401f4c178a0622bc511883d14521e343aa88b1143a0e6c4288611142a0c6c1508847007e289c1ec87010fc6306450b879110ce11245c582a70b0e42cc60b461187ba0f6c01f4503913a28ac3088a290a060f541ee83cb07b6285c01f8a1921222dd43fa87e50c76288c5138af11166287c3238a1c8a07140c50a51338396073c0d850f7826a0d427d0c92f12e5183e79b8ca28a0718445148a2b0542140c1e783c5007e285c42688510a920b445138a250e0e1f9444e8b5917e61f14307863b223d3bee0bf86f88a0718445158acd14320a84514839b1d22285c1ec803f109a21445138a2515aa1f945f987070eba42a446288650f8e1f1408785031e7e253c6014e9186e20b445ba90911d9e2e2c1a583490a2a040c3f28c031f860644748461194560e6c1508837107a210c5138a25007e0f3c1ec83dd1432285c50a837105a22b345ac8b75212239e41a582f70a2a)))) (q (q (ReplayFast.packedGroup 6 0xf94973c03d0d7d4b9623f8b98a5bb4b74966839b08864b3c9268593229a4b9c2e084c125c94b9e92f9232a5cb3b0431850db8b2600f486d52e3885e1242970c05901354b7648192dca5bf29445db8a48a5bb4b3496dc59325b318c496bc549194d4b561c9827ca5a741fc31b92d181ee0032589cb130c614b3e343929aa59b0e5479d829d054200fc58a8fd8a5972c5431b52c9807e4b1e35a8d68a1a72384660811521a611ca92fc05324bd4b1616892c38b022d626c9cb2b1b261cb45418bfd15394b06221925696572abc55e8b2b15814afe6c988c4a57729dc2f78a8685ff12f428f8474853b0bfc14e924d1671375e3438dd6a49b05440a48bec860f364c9268aae853b0bfc005830725761c5c3a292a7053a00fc07a81510c6a329c278846d0f461eb442e429d85c60a7495ec24303514a9e1eb83d9007d493655e87e315810c465588abf18322b0a183c2ff060e12f4260844325761d043d187b108ce1eb4150803f249a0544150803f02920e6c3198ac90afe4af495f8311255a4a9a95fcac907360f2448f8f13254d4af6150803f0c220f3c81352bb85fe0e5479d8b38a51b32a494652b98bba2a32183c00b08e211b438b8745005614641838f3b82a2052431a4307800e00fc5ca80f9053218dc45581a885ff3cec17f8307098200ec2c980071eba497c8a685c0a4bf044c07c43079e76497c17f92b90e821d142a785931aea164c01d803d07d21c5c95d82df000e3d7407c8029049e0c1a95dc2df20b94ae601d8f3b05fe002c003846f005603e47ae4c0f9572303c53e529b8eee4a6a92fd25f05fd498e9318a24a56f2ad45ab8a78a56b22b40d488b903dd0bfe2a482fe88074a1c37884030de54ace0aa8a2b1b72285c50c837107e94ac62c08a88a55f2af45088a43156e4aa63839052a307460c50342ff9e760bfc1cd854f25514ab65b288e2a557160452552a585be002c23691b925494aa601d800b000e110c31a863101f215fc0158115022211b426084bd0de6494c56492a791d24a02952c1a9005a093a951cabd16ee2ada17fd2a30e8a1c5c79d803d0076002c003839b0eee1ad494f863101a603e4455802b00520454088925308da130426284bd0f461ec43d686f3109a093c0d481c303de0c1417f83cb019e4a945608aa5142229ac19089f4a54b28943ae88930e0e32d41a58a52a4eb49d454152a39e7600ec1ca8007001611cc01580f92543153c31a529f8d6a18d294ec687253723ac6d1529995564a5e5548d4114e54a564748da2a52736845134da39b462b12948c90d0de14a065628a8d25022a9a79dcf3b1086452a947c8e914594a0e9418ac4a51b23a43988ab0a5170e6c6eb4307915a06a418388bca4e72b143498aa4a4db1a4c54f525d95861a4c55152558ec211fc53b5243956a11fc53c4ca999522aac3838aa89e774974171803b1e761c5c3a0874524aa3d742c9846908d60d7c1aa80ef115a06a4017876d2372490c13e82bf0f7549562a78f3b24ba002c1cd844324da49cc26084bd0f4649ec92a9287a50e4a265628c0915494a1e4749283954e437c54652818c9e168a93dd04d10a949ce3a2871724ba0b8c005846d0a32413431a885506be49663b581a89e77497400592591eba4a04274862d0a7a11bc2608f3b24ab1bc4379840324a93cee92e92590b263d741af83552502002c274846f01de00bc26084f715de0b8c221877724e61edc0d9827d041206a492d8d9311364a0c6d18f3b24f149ce5158d930e3a0e6c3bb9273250e06a40d5927aa50f1c743b69285a29a22b2940d2591eba0d54577859324ba110c82686312502496a941c8e71b454a06343839b0eee49ce4758da2a4e31db40d45259a4ba110c1ca904d24e222742bf92590d5649cc93fc8e311b60e1c48f5273a4b62b2493b85a30c9e49cc5515259888649741ca800b08e211cc2609271114e413428f82e30eee49b431a835f10aa1dac0d481ab24b21bc43798403123949f65608abd187a2aba93dcda30e6649e63498a9ca4e3413431886370d560d54938914d11c549c6938925aa4eb193c54e5271a4e249da92cd27924b22b2493c927524ed49e655d8aad0e021cc293bca83150e306454452719b262b2493892759fbe49ce54e8c19154149c65fe8aa2a4db49b427491b324a549b63188635113a0d54471525d85c6497438b87410e8a49b47ae859308d211ac1af835501de43443dd81a9005e082413e526da4ba1d1438b86b507aa0b8c01e885124da1ec40f781a906be49be2a48634a4db002c236851924d741349325269958229ec55b8bb71579499e5348a5b14ca2edc5335265944a28a4931ca27176e286a930ca21145628a4513906b1439497692e925f8d6a164c2a48630a4bb110c1ca904d24ad496e5609259957a306455752579452289c60c8a22a4ab13a400592510c660d5448e925391c62bbc3a08472a4a322748da891ca49f0e2c017524d8d5e050c37944bb8976147c236524b82fe3a0a924c25f138d491e28689c6a48b05340a38368a4870a741f35241828e016404f523f805600b41cb523d8ef6338a91dc7ad1d91422e2cc908a9ddf0ebc1d88adc939b245c77789cc9e2324647885239857248de1e3841aa46b0b143d48226a467164c7ae8ca70c6d48c633485931166393c789881116e6045408f8f5d0c6e329c2e24bcd8aea) (q (ReplayFast.packedGroup 6 0xd6c1a9827c91eb0f543ce88f5159218ec221933291eb0f5c1e282cd07b20f54292839b08864a74588838904fa393c1ad88f511594a76198863b0d0a4a7408e905ea53b36e49578ac9261e22549588bf3144a283458f8a3e843b0a7494e865f04394a7614e91498c7640962218e6da14e28721efc5af2049087672a89031cda4a7439a8741053a149431d844326160874332865f0cc600bc5eb87a30f620f7c2cd862322921f7a1efc39b26060f7c1e78db9263e4c9e99385dd14394c9e99b8c4116ea29721efc2a107bd087614e8e6d26164a7439a82a10e8218ec9a4859308d219ac2dc85af0cd24c0c423934d043a0f3c1efc3df222b23fc45643df993633ca10ec39b07be4454993814301920874065534d9cda20dc3dd530b8b324c2a9a4d34905394d2e1e7803ea69318ec9a44cf399e618e29a4c4431592310450e530b801213e498553478d562ce29a2c8eb14fa2a9c62e8ac2a2a319940174e6da68a45447365345920639b29a1d33d24d14d0699e8a8b19762a9299fc8e915194cf6514931397e6289a986ca1d2626286a736ce6d0b3210c4986829ca65f2bac50a53138bb631021f4c03b07d139b6989829d263639b2989ce6d253a164c39a874126064cbc989929d267711a49325339810e278a989c59326224ce41e6885126254ce615083dea65f0a7494e87410e6a39b42c993030e8a462c3348593265e0f344219312a65f164c988932f07bd39b694e87350e820a745eb9025098a12f43d187b10f5a39b48a5533794964aac2d1533583520032997c29905264b52736ce6d265e2f4c81353338afe168c5438a852663280c64f8a3497a7242c5e9532f8cc62b24337863b08860f741e588b9030a4b9c2cd807d07364ba42bf930f8b462a245408a0313d20c8452e4efb92223bea736ce6d25f14ace2f485dd13d139b673683cb073623e495986f89cdb149431d84430d0a048408e92f915920e6c1e588b925d231b4456857f0b4639b45258a8b06e2297294ed205053a4c3c94e931aa65b295c5528a4317862b12994d10d11854c661e4803ea53b0a7494e9319261e16e426284c126524cae1e783cd16054ca699086690cbe18ec1cd82a107be44540a180c9264f28ac50b8e6d264b0dc450c532380c60032990c3db07ba2c0a98fca5714862adc73f8a10a63b293c5ba8a62a633149498c8474a62b0c1c461925aa52b1ddc94a529da53a4c5414e931b8cbe395298cc5931d824c3423743e9807a0fa298bd10b0c714c56481929d0b260a74334844305424c4c31d877710862cac4288ca89cdb231c5528a6b1cda27d2989c03f262300ec0a48ca70c714c0e45c92e798da22b294ec29d072a1e74004859926064a7431c890302a234040a8866325cd4c166208a82a53b0a743ce83950736110c3bb9305253a4c4294dc68707364a6a988c29d261f1e742cc8395261b0024985d3030c714c268538a8aa60f0c1c461530580124c0c2cc89030c712cae18388c316554c0e08b814901f14bde45888daa5d72c8c00652c9964635a214ec2a1053a4a2e0a88d008807054401f429d88060a8414e908b251600346bac59b1aea00fa945c14921b700342cd863291f74b3c47d846c9ad3422c0064b138b2618c43198ec124be13042e048fb805a092a201c29d11f61d042018b1311c60d541c4838b246600bc233846121b52c4e14e88fb08062c4c23192d124652c4e14e88fb0e8a100c94592eb073635a49648b130d0e151c96e800d0b3200fc23086370d560d7c1aa80ef005e09f416192f6a6032c8c96e8630a59335a497592c907cd4a2e01e829905262c5465390670c6e00341aa80ef08c24a2a964cd6916264bac1cd83d125914bfe0068547807e151c83352c98d0e110c01f86ab11d64a0a86dd2cf25a5419e2cd906696272c8c96e8b129ad34bac1eb8b1907ae4bac59192dd2591100e47d87411ad2100c78983ff11c5240655f8a7d15862edc55c4403880624041cd92ff1bae4bac86d83e8a5ff24046b492eb078e4bfc01f86ab1ca94bfe96d8402a5fb2af455b8d4114f54bee55e8a43156e327c5084d2f918e193c6974cbd957e2b1453e8ac3157232f455352f9942e28545138a1d258a289297bc8eb259b4b345624f518e0e3d42966cabf151a2b0c8358aa6880724046b4839b259a228c6eb84030c614b364809151053a2c5447d87350e820a7496644038736110c653853d259e130420152f58bce177453752cf8a3210c423649019ad223ec14e89010b2648cc47f8d69079623ec39a8741053a22b402f82e692030f341e587350e82110c3bb8b15259e22dc48088f50c62329c28c84310a7a11b426087b10de22b2495792f31fbe2872979ca9f154228e464f8a06a59f4bac58c92cca51709f40174d699ad21a1c967928a9ad34bac96783e5007a329c14e8d68a5e32afc3f28ac2a5df29bc5428bb715114b3e967890111f61cd435a8ca70e820a7458a88ad0c6e017c30882e6a5db4aac6c189e2a5d700ec6538f3aa5d3032418080d0a59f0a749678b150c6618c40a48ca7007a0f7a967c8fb0e6a1d0414e88b9162a4b3645686330c62017c96e48fba59a164c47d829d246603dc96e863106aa2bbc926839b08864ba49674f5183963d42974c3d725914b76218800c91f74b34926859325ba22c4577923311b6497c1ff8ea909823b0431888fb0db6) (ReplayFast.packedGroup 6 0x4e2c51153998c6213dc589939780722172830c35d20c24e5631d9393991a28aa9c8c0f300194e2e39887330dfe4e2a9c7c2bf034a06cc0d0827d0812087a830d375270e4e241ae87b5109a441423287770c6218cc830889b113e213c3ed803f01d203cc017800d036606a40e1938d9446338c5125061a6ea18cc318938727120d743da84c1220a1194262821d0b822c4c5638053027e1f6c3ec800d0366418445288b911e206a40e1820b0412106c13e836b271a2abc91e8ab6a71b2314886938d14762ab48e18a62a71b48f49c5c7f5156941860a3813f120a3a0c8308920a7131eac42493831d8211bc9a4916d1096052c01f5387a6ea0d743db9385908e39529c1c71910921e742398395005a1f7c74591c104954e0631a86f3027e03e29bfc03f26fb077c1858313065a4b829bdc5b70f394de648e86f7027e06029bbd32511894dd61ae92c0a6df29645368a4505a20e741a34b17948e0ea4517435d86ba2c5c45385930f3a11cc2388395005a1f7c43b824b106e20e49b791c0a6e31abc9a9536382ee40ba58bd363162e3f3472a53658e4208fc3ef4b1786ba4dc458b851926c94dc69b1835d26ce4dc48cf5373828e03cc189819f0019489e189830b244e00329b8c87726df4dbc3578e54a6df4d4c72a536d94da3024530536ba6b600ba9b4c63126be18da9b3c8350f714d9631886370296467a9b1c83706b94d761ce8a18a6b701d400648f5847600fa446d119142e0d3c1a8932514d60e74521435d88861ddc1ae888d113a164c2cd879d08e611c417f8395098223d45ec934f9982238a47ac02b26b623d2869c8e71b453696185800d03ca00fa47ac63501f204fc3798e54911b0d7410e8777111a4a2c47a935d098212f43d387b326c211cc1ca802b0c6e3694885814b00be4d3c48986fb11b623848698899080e0c341fd8ab11572284c52281cb19c54d869198ea926bf052c92f535d911a4a2c237847115de2dbc66048f58c620e5445888f4911b0d743bb888d08864d6e5b88da2a6b3179c4f3535794ae0ecc521488d86ba22349a48e5512323f349a9535594f62bd455b5353898212f4378488da69e3f3431886332692329c28c853d072a13043d9803b007a40e43798111072600bc07c8007037a09444465351949e0e8c531534f86ba39529a4cec108de14943185347a21641f29a2ca57074629aa999ca530746299a1aec21d06ba4a2c617889925373f4c94ac84516354a2e334879ca2371adc01f4fcd8cbe1e726ebc63b05252c6652b8a11148629ac18e839d263d23d63188b130076329a1afc845007d0d76515883d0eee110c99b435b950e3efc5504353947e32d46d7429d873a298a149d31d118e2fdc65a421d843a0a7431d839b06b616642188fcd0e821d1422e82931622198c1c48e4f06a623e448f840104fa0d7c31c868726890d4e1ad821d1f9a0a741498b1107121d04231863b0736110c619933285270d6c7e6846308ba1d143a0821d0b324a2c47a843508620a7429284431bae4a54332802f16324a6c9a388bd115a0d741a986390526446a9a3c665005e16649a38293007e1aac31c835d0ece22b2149c299052609f29a3c63b07360d5431c868711d64c4294dc4350b32117497492649633166458c863906ba434493252958b3218ec1cd868501de18e43438b192689375e7e68745043a0d6c2cc928b11ea10c414e85251bae199401793470b3218e41af83552535375e7e6829d0a4a08741ad84310b32118c88a839b0d0a03bc6eb86389f5b0f4416e8fac9f9b08741ad928b053a18ec2218fcd252a19a498a528b886a10c42cc87df05420d7c9458638a52b0a747e6863b088649de853927696330f5c58c4fcd86b610d4218821d053a3f348c5928d053a3f34221821d0cd244541cd9294a5d30b7482e519b84fa06ac3988a229f9b0d6c21a8431043a0a748cd8b111f9a4a3612087de9f9b466c10e829d16220e2433786630a4a11d43d987a7098a13041ad84310b32002c22188f51f9a0f0401f854f037a18e41af929a9f9b0e2488a8777251a0f9c005800907a60b740c29349113201f497483371f994d2643b88dca51b0e6c14c8293251a09f28cdc29d0a4a11d43d3821d06b610c488a85990736110c3bb919b220a18e4332835f06aa00bc580929b251b06ac9465311a14e2a3294dc87b04f9466e10e91150886054494d82a1233544561eb83d9239131ae5588ac318d62b1258bc7af0f6611ba47ac15126210d6e8a5829d11ea16dc1ad8593043a1cd4586911486b70a7447a821d07b20f5c8c586690b6e164c292863b08861ddc237835b26924d3c3db8b17037a0b8c868435b87b20f5c3bb835b26924d3c58bc8a90dfa1ddc3db8b1716550d6e1ec83d70eee4d241ad934f8f562c0c9a6cca916550d6e1e283d70f6e0b341ad90d0a6931ddc3d38a2b106e4cde9498a2291eb0a7422188f5266d4cfe15082410fbe13dc42e53378c760e6c999d0a7267d4a76826800ca2f70a8442e4cf3947e1f94520490396220e2472748f5853a1e745eb87ad0f621e8c26287450e6a1d041ef821d0a4a1ddc1eb83c5059a23d44818665005e09041ad87df11fe188c5da490387ae0f14166890322f633cc311904d162945ee588917b048209f2679c3d907ae1a140778cf291eb18ec47a866325394c3e11e800ca53b0f5499e92ae86b7))) (q (ReplayFast.packedGroup 6 0x238c1b588bf0e8a1cd4392821d08861ddc3d88467256e1f7c0d4862f03de0ba40938039159236e40c480a1012e054c0aa816d005e094c4468a291b720244501908914b902462d385a3020638946258e65012122365038aa3211229820c4cac9066e37340408a21145217440c485a302061b14130c86b04c221920c4c9e91406382452e410396be168c32686c5004e21944e98806814f0bcc3a287350e4a087422187770c1223f401c81270d6e4e348dd87bf108e029c2bf88a31156164c2cd8905001a06249c086c31222223426084bd0f62119c37982cd256e05540b8814102ea06a401781c303de094c13e830d06d60c549598103158228448448a6a8207040c4fe8a552112291a081c8c5118e145470e810325aa1d743b08893090a0d3c1a58e33051238c296aca652112282a719c34f06960a2411a41038206271c60185a712be38ca70eca8910062d7c70e488d85e61cd410e92cf0fbe18d411580d326e6223295bc7db047e18d4857c0e9005d2ea69ba8a2a814f087447e86b705e64e348dd884700721d1439a87411f1e18cc28c80e9027e03cc017800d0fb6029c45288f103524ad4105820908364b525abcac1154a2adc6478a7a814f23f435b863301e600340748f8f0a3200bc129821d05e64e348dd87db028e04fc06988470f7e00ec3a287350e82110c3bb8609115a24141678c6d2756167c23487bb0af22d5c36189110de6175c2fd80a714ae29ac52189f513c23082053c0a71492294451790af13c5029e4f09325069623144638ea90ff6271c0868109142a029c4ef4b57859e06241298ad112424e3c15f800f04fa0dac5ab8ad1256e2ea41a7834b051208d44a78ed514414eae22192cf00fa130426284bd01921bcc5158d8f26e946ee35b803900761d1439a8ca70c6222ac2c9859b001a21643d1876b08da06a401691baa71b1adc01d821d1fa6228c7c78837194d23f69c6859311fa3a6435692d8a75328cc5208a3d176e28fa9d3c83725ad23f69c685931d3223f25abcab716ae29ea5d4ca49175229329cfca33147215749cf4e9995e2418247ec2f3271a11a42c988fd1d31354e08a8d52a74b08242094e99a5b2499435a91e491fb0bcc9c684690e82164c919925f0b821cd410e92db0c0e23f43d7801f24be22b464d805f022a044474c9241018e0cc4487887b08314e8e1a5834f075e0ec41188adea74328cc5fc8a3ca73f28cc75a8a3ca71b0bcc3a2873527021ab49c6859b27064e6c31a939d8a9200fa9cdc0f90056044423684c1097a1bca9c6d3810d5a0bcc39a87410c6218cc967925f0982131425e87b126a61bcc48881110302442c64d80cd115a22e419853899156228c0f28312a70b2a845bb8a9ea70722ac6d58b14a703110c5158ac926eb28747ef8a20a6c32a2451a8a5d22fe292a9abc8fd0c614bb696792a1a73200fa945c64f1439494e20a8419065e33e27a0d1fd03613aa6534839d1481336e9ab8a3496bf169c08685a28bbf32a41aed119112d0bce179835d0b264a2c239889d11b6238c2ef89171981177e72a82f306ba164c9458473113a238c5af8cc086bb0bcc945835d0bbe00ec7458ca709e20e54760925316ca22c426084bd11b6336c48f86af1e8218ca66dc2f32516177c74583951d82130475486b70c6646647414a8d811a3d322efc2f325164dd495093890bbe22c458986e18d0e3af22efd37525424e24179928b06ba08742398471072a4e0c015802d09821314318863726d21edc64d80f922161a1c35580070496226c45088db1dd24dfc37080c925da336c5468a450bbe27da976d2ed145d4a869ba82f325160d7495087b526c222c423288db16264ab447b891e80a301440065361a5160e543188d9b0d6a41829abc39d14b94a869ba82f3251621249c188b11626211c35f492f91624d8436d88da85e70d7410e844326ea0bcc45385930b361e74239847105fe0e54015802d09821f7c9cc824b18d624bc3579380925f00ec11585931156228c3bb938510ba1adc31a80d326e644645158c8d125e49d46ec86ff1f9b193c54f4c6b81f24a848e042f385e63f3463586af269218cc26084bd1e8131ae1ae937505e64e243bb93570d0e4e342218c6aa7330a6c3ef538da6ea0bcc9ab86ab109600fa9abc35d26ea0bcc9c48fcd043a110c3bb934926a618c431984c1097a247427b84f1072a1bcc5898111081e10342088899113e00bc885803f061a08ec13e884b26ad4e2e5278aeb14754e267e686ad15e24d2431984c1097a1bcc09f9060a70f00ec9cb537b8b82227c03142f386ba4dd49c3938905e64dec6cd4ead8c763232635c8e715623ab46355289909a4a229bdd375109a4a24179532d83b206a2944c6b720c3213c01f492f991a49d4396910d11820d3a179c35d26ea4e1c9c487b5098a130410e84430eee441423290612512226c44c889f26f616ec318863309ee4e5c9cd802f22160bcc4978d8ea5130d749ba93872712418488293990c7632349444985836606a2179c21d26fe0bcc996492fa03a0334197818485e708741ae937508861ddc17981ab27150bce3bb825301a607cc3df937f007e03e488c827f056a08ec020827d06d64e34462910d069e0d2c0c8823513122614497897b03a60754179848319cd4e6e07480ed26fe00fc00691c103b206a49abc1ab27162b149ab88e8a717) (q (ReplayFast.packedGroup 6 0x2ddc38388e903861f3c09d828b045606440d4800d00823d32943c10907f13dce31a92e701f10d6e55e8aa11fbe2a1a053c35b157901fe03f80ad01220bcc0538f730eee167c3048a2d181228ac513928714513dce72a8a2d16e23dcc967863527364b9e2cd86309ee71e8c23492f8814f0bcc0568f73014e1e9493248fd8b3623f2053c0ad01220bcc10e87410e6a1d1403f8f73014e164c3dd92a591764b9a943c7e51a5a2fcc4338865021e1434924515980b20032207c8c5018b456451440a7814e3954236851f00564b3c3dd92a5005a22ec94380c5007e0b2491f8c6d0d563f2c1868605081e1bca053c91d014e11b428f802b259e1eec06292a5a21618d4355803f270618da062c8bb250e00fc3558c6d0de21bdc18680c50c094a1e4da88bb03d2003417083129ee7024405682f30f46215203fc0ad01220bcc03f87a11ee5390e7218a58981f2afc55c8707181d4a0652b8a4d0c9e292a7f6ceb325013dce01c803b10bd337e9998b77197b29441d18a6480ff02b401d8ca701220bcc10e807f0b263a2a47dd3a915d608369cf8a528313053c7b940a7a6da29645628a6d25e2424203fc03b194e00e43a28735088601fc05387a50f6211b4016851f049e23ec0c48cbd250e4ea41d98fec83131abc0bb81890c6a034c0798147001a3a2c2eb857f115606a4302820b04120834063841300ca0dac48093a90b4e337c5254f73828e18d2053c07f0076329c22180a708da147c47d8f73259a4a949b9cb710c694a9648d8039005a0b2409f923f08313dce093877703123a2c2eb857f145a28745158b5f265e294c52489fd14aa1f942a948fb923a3dcc9b692cc814f01fc01d8ca708861ddc26084bd0f46029c0c48e8b0afe2b249408c0925e5029e25e803b194e110c47d407f8076329c01c87450e6a01fc3d892a5001a166c745407f98da00e43a28735014e4dcc3dd846d254a22ec015800d196e166c079809900fe018a9b9c4c1097a062472a5371a0d62952053c03b194e00e43a28735014e4a9400680f30c6a1a1c35788e72599029e48e844326e2029a47dc91d1ee6029a056d37311f6164c6cd919d01594dce47d8091015a3f6472a536da6da321c7f6cc0914993f663578bed027e21dc43c86f691f70bcc05687ad01221cd4967846d11f61f7c43b851f107247047b98e54815b024405692829ee71abc31a813f0ded3d767f6821b08313ad603b85c09bfb01dc8f44d9b89ee3f626b4c2b704f92df61688411863a37f2056cb7d01220bcc3a28735043a10446b487bb18d602b4194859308d6366c48d8fed082a0ae415f802f1aa605bc7ae803e9b371eec74e8c491d6a003416f91b9238206a26b4c41105e61cd43a0821d11763dcc11dc8bb10924b3c47d92ed0fbe0b7c4da9373029e18d2056c0ad0822024417987450e6a1d0410e87770f7631ac11d8d9b18d6164c5f6863109ee4e5c303832d007e077c1848059001a0b7c6d5423b8b2617049b484f704762fb43438d68a3770e8c50b4d6995a246ea11dd39724bd02b6048891d08220bcc39a8741043a02b445d8f73109211b447d92ed0a3e26d435781410ded02b6048891d08222df417987450e6a1d0410e87bb18d6164c2358e9d189215e405685b50bf635a436e803f273218b4092802f04760ad413e4d69923a2fb437b811126f102b62e086fb22b602f403980ad061246e4006441196fa02441798443098212f423493811caa1b8425e84c10312119c3a293530de605f4208802f04fa08ec11f8d751ad14e06053891d0dc21bc25bec09116fa4a0a96fc273072d4a0e516921da65e285a8ddc8e715723b6453e4fcf958a31545214c6ba59e11b447d87df273200ac0038c6b007621727e2c11519352df617987350e822df43d188bb247e11b47b9c59325cd2df60488b7d1ca936be6cd863096fb0e4c04882f30e8a1cd45be87bb247e11b42c98e9d18923ad46368dae9d6b0ca401f81df1ee60ae404a921c98933a749cb4b7d87260bcc2348a1d18da130425e8189043a110c5be8e9d0bba16042d3806518913a7627b86ab0c6131262c0821d098212f40c48b7d0f621d1439a8daf000e00fc7f79399189203b43198e9d00c5312610e8c490c5a442c9a984090611312631980630d0e31226d7cda5238200326d2d04f26692df62cd901916fa316e45588a31b4a3f3c47e41898d5e3f12053cac9250623a405383a314ae293462d8a4a814f29745358fdf14c1024617987350e82029c5e988db11c630bc8058091270246ec9c4938f022a326c45688f30c62329c29688b72232406402080d306d6110c3bb81891d6a4ea46d792df273f29245288bb714a94b7e2c593a29d6b446475a8ab516b22aea75acad1223228849cf8eb527564b7a75acab314ee381c75a53ab912e36bc38693a2a71f18cc31b86b5194d4e2645c88ad05be0b8496e90190c6d4e0604882f30e82029c46d900b185e2f4c39a84430eee211c47888ad18da062496acad1191e28a270ecaf7153d323e50d8a21191e2892704c01d0666087a0c4c7b1204d02461798741014e236c471859b0122062480c88f7111927a662389f091fb00fc9c4800c911b4b5c31a418985e61d1439a884d02db4e0c01f409185e61d04053900b0b26166c4718c2f17a61adc8dd800d108e0244081ccc108d902463df80390b2622ac451857f0e82) (ReplayFast.packedGroup 6 0x22ac453862b073224649c493b8881b02d403f8593072a166c94e92c082db164c05a8473005a0e54238889d00fe1e9c3d581c10976238c206927f2762166c453800d166605b225dc0b50b2611cc01684710f5607043d38501072a166c03f821d09764a742cd88a7001a4eec0b68a2b0a5a22ac3bb860916660d841159258897702d4206c59308e600b423887ab03820e542cd807f043a211c446800c816b166c00685530b36003403f8745081a13042c984bb259e18047f693b108da00b401588ab114e087482684bd0f5e4f0405a92cd923235c205ac7770b2618049df86051156228c1cc8d0910ee1bdc05a831325472914844c8e924f6289c6a09088a4f729941d48a3ca113296c5df8a329fdb166c44e9088881b166c006840d0aa73fb42c987a308da140496787a50f421d14455807f043a110c3bb8609209a22342a993b1275a14b45998361045628ac92cca27145234b45f987e5021e219c3e387cb04be1c3449d45538b261ddc564835b259a239c92e86a70d262a945388a81140e2fcc3f286590aa549461798a88966722ac453876b0a9e06a41ac8634911b22ac453888d1666342442892bc9fdb166c006889d00fe238c2c987a3259e1e843a288ab114e4134599927f27624eb4355863506b24962599c8ab114e4ebc92c440d8e8a166c2068b331fda003403f8593259e4ec4236851f005a00ac45588a7043a12f4315839912324f046b8462b91560d8c31588770de13fb62cd800d0b262b24599840d259e15fc03f84430eee41347ef92511fda49ae6048182a4a3164c20692cf11564d5a8d2c6b527713f7e564835b16ae4bbc2d18fdf05e602445db8a70a11340fc805929d10a92cce2cd800d113a236c2068877097b164c967926b00fd103644e807f08ce46d403f821d08ce1eb4206859b001a12f49e4927a897b22ac25e86290c5641341b193af06d112f645588a3120a24849e4863501de00bc1c191a4881b166c00687ad08ce1ec425e88ab0e8a1cd403f821d0eee422420686ab0d5e2cca206c4bd115601fc10e86f30de24944206817d2785422645588a30d5a1bcc482815512224f24826863501de00bc11e836103520dac0e192a31b7242246968b771569422655d8a67211228329e4c8ab25ae18bc9e3c24906d14f1651d8bbf14c54f0e8d2802ea7831aac9dc53bf8d5a3f4c4518630a77b193c543488d81ea1adc44653bb807600e442d53b99b5600fa9dbc03f03ca4af29dacac9155e49d498253b3a17a25229d8c0f50d5e18d29d7c3590486223494f911aa5e32ad45428ab301222fca509cac51586284c53692f118894eb63a2873502d94eae456876d001a4af695e803ea6af4e3439a874100fe08749d5935711594eae4518b151fa61ad4599c62b166600fa948c6ad25214e8e9cc885ca73f062404d46bd807a1af2981c1e906154bb64fc8c5714294b9e01d925ea5ab276450a4fcd94ce28fc55989d9141939b69cc8d9b10b93476532839d14790f7e0488a8485e72b043278aa281233f3455b407f80fe024417986631ca90bce179807f012219a45eb87b10f46198c39a874108862b245e986690c764b9c6dc83df260644648538a85140628d466d8b1e87bf18ec2bf85a3143902461ef82f3012201fc3d192d487bf01fc1ef809105e61e8c5eb88470eee1e842c9865f0b721e9431d8ad1267a007c2218a1115822a9453d8c5d0aba1a1c25586d510a627d40aa885125ae00fc68e80c88123024403f82f31cda1eb496ad31b17ad39b603f82f308861ddc7368bd70cbe4b52736c63b088611a473652e7a14e292a11dd0a714b9060e5388a9f1a822a82048c21d00fe0bcc048823b08d2462c33585930c761cd43a0877725ce1ebc976883703062ffc97e41838586243c20c841503064dbc9bac17306694dbe42291c883070cac0c18bcea5db41549818b18a5cf01fc1798091047611a4221877725a941564638ce7a64a285a635c92f24d108ee2218ac90c764dd4984409180fe0f7c1798745043a197c5eb84bd0f621eb40484103812e00fa048c5250cca00bc32f86ad0c76110c048930902061be448288b9047605dc582933c84772b3c11d41038c76197c9848911020624be46388c3196a1f9452a8b7514d1040e31d884f059a09f411f8fef1b72040c58c823ba14e4d82081c8b918da489a048c63b06d6231c515407f81223954179823b0f4a1e84048807f0e82236c471939f06d61cd448b8ce7020508ee0488e55012208ec179807f0e82236c471939f0e8a1cd43bb89170206164c919892f0c621364653803b1f8a28b447488e726664b9c65e423b98d60bcc3d287a1012201fc3a088e3273e1cd410e8e5511c60dac46d89170476339e2c98a2d254a339a11dc849259e08ec97687df0d5e08ac31a80d326de339e66e89fd14aa291c51783a91c1531ae179809100fe1d04471939f0e6a1ddc9d187af18d611ac2c988db11c62d9448f8c491b3607cc51693ab1492294401f85e708fe09fc76b86a50d4e2bd46738761006e1c243858b2920a94eae4718b6523414e8e3a088db11c64e7c43b87baa73f119c5b28a2d2737468450b4f51810e37ea522cabf1572284c53e8f51148902b609b8adc80ff0bcc03f80ad0eee1eb43d08a27144a1c1c9cbcaf514354e2635586f0a7030c2c0578312a6b317a49ac537994920e8c52d52e798be))))) (q (q (q (ReplayFast.packedGroup 6 0x18ae25e821d08de3f4c45080b50a4a4a84334918b08861ddc03f90470c4e4a3431550d38cbe19a48c58241251a189c82391e523e512f605a86690c7608742218777097a4a843da845b00fe4c349a64b0b96164a3225ec0b50cd24a8432f918b0c76110c3bb9253097a116c869843508624a349a2d05526da2b1225ec0b50cd24a8432f821d08861ddc03f930d1b46239c25e9278a5bb18e495a8f4305ca4b72986d18b04824c3497fc8a90e424b447a15253816a19a4950865f2316164c237863b043a110c3bb92ff0862116c31c87b924a6434e6d192fd11864a643f58aa10d26434a929c2c3160221dc1369252a5ff02d48c58525043a01fc8db8b0d06c60d8407b930ea54302d433485930c7608743bb873508d2118c03f92ff261a4bf495088a517fe0d82986d18b0fbe2c2e3138b0aa6030b0c8db827ca5ff118c8c585930a4a08f495092d1208d4bbe13687dea3cb46dc1b2476d9492280453a8a3313b2296a30ec6b50d6e4792237c0b50eda4bbc237863b088618728d2c29723494bbe94a86e0a5d71adc1af461da4ee110c05a863b0eda187422e930ca5a72fdc51352bba0aa28aa3b6c0b50cd21874231876d08df187421a80b50c3e153c9cc803f0d6e11bc343863b0886239c988446f8c3a02d430f84352732153c01f86b7028a11bc58086870c7608748c58669048209b413492d312364aea969c61d016a187c21a93990a9e00fc35b86691602462c134826d04820514343863b043a21dc95dc41920aa239c562461d816a087403f85250c42411c30e92bb254211ca95dc62123162c2e95a8b0b1e854ad6171823d06d14a86586835688df1aac237527f9472193c51a5271a77a2a827efc361051e10523a0c2bd083102d605a84310b321d043184d9f86524e945f14ba9a6a2367c9a2488b91161bca3a0c0b5086a10c42cc800908863f7c5d486371d162ccc80c88e111c61d0492b8687120e3af25d4c6e10d5a02d4218843516662ea43b652619806496649182d918010a7614e8a4e9753110c22e846315a22ea27efc0b50862166431b80ef1fbe496421a8b331d16110c37086b5007e211492b51b195de117c8d852598e8211848d888e29fbf02d42cc84310c6e03bc21a8b330dc21ab474586b5007e1db4221874508ba118c230802f047221144298fdea34b0a4413e4fdf95a21ddc1ad8fdf0f762d5c95882b51a5a0dac13e4d69847235a27a5ca63177628ea64eca77150e2acc95d8c52966716647458d9b25410d5e3a08735115905b63af889122dd02d60b680b500fe08741ab91a5166632747a551a5a09a18b457f4c9da5a622a43168c9c966705b403f821d1666340e1718d0296670d5c03f821d23492236599862d15fe2c2c1b48241048e00bc08f800d111a151a8c8d1912745469696991918c5a2c2c1b14f4b966614643168aff166618b458583691e9609040a7800d005e047c0314f4b966618b41b4824725fd2cce31b83590fbd2bfe17193c6911b053c031435782da02d403f821d164618c431991d709ee0904446824101ea2c8c1ab827715fe3692446d16106c105b6446868702da3af2479c1db0616085c0d4416d82da01fc05a938f01ea223435a835e911b02d496c416d82da4b02238c8b926fd05b60b687410e6a1d14238888d0f5e23cc03f80b505c622b43bb8b331c4e3a2c45e854f276d2cce1718f4b05fe070c5138b77144923ce03f80b505c64e348d282e30c623d2c653823d007a4ad2446c07f0e8202d439a847105c622b43a2816d043a2234479927f11c60e247a586ab0d5e4edc45e48f38e6a1d1447987b116663d2c3438fed91ce24027a5c6310c6614648c84b3385c61ddc11e82ff06c2070c8dc8383145a23a493d8b77142728fc1d48a6691e71cd417187450eee1eec234846711e61a1c713863701de00bc11e83610706239c50948f38f760b8c3bb863301de00bc11e82ff06c2070c1b58383123a4d4c5128b77014d223603f8741016a1cd423882e3115a1d140b6821d271e22e407a888d0c621ad435688f3257a00fc7898d0903b20dac3dd8469255e34bc510488da71e03bc3a0873505c61d1428c8ca7005e00f411e92b50ecf1ec49324471816a01fc9808e2725a5070658588ac82db01fc10e816d1092212c0e084bb08e20b8c124803f01ea0da225dc7a70f524d9a238c1c100fe11c43d58ec125a511c60b681c100fe212c38c80b50f7a13049758767001a0b9407b90670a8e22b41ca814f0b764dea0e0c16d016a01fc3a081c105c61d9c5da446f8d5e00fa0e0c0b502da01fc4258741109208740e092d30a3218b423788a506c60da4136802f023e00fc0a7932288df2c2c5da41c1a5d601fa0b6c0b500fe05b425d87a70f5211c4760846f2466419c01681c1001a0b8c38e888d11622bbc456835924e122360b6876d8eee110c315ca27144618066ce87eb1455154e4588f4a89774b040b6c0b500fe1d0439a874502da48cc23580f701de00bc8b088ad081b1db400682ff847a06a20b6c7a300fe02d43a087350f421d1496790670c6e3a2c3189161115a1db40b688e306b24cd20b6d16127561aac93040b5913a01fc05a840d185e40fc72a40b58b2602d41ca859b00fe4a7410e807f016a05b4206859308e600b423887b303821304015839505fe110c3bb907f0aa64ec425d4553a76a12f69498a2a8977) (ReplayFast.packedGroup 6 0x446e537864f14e1151e2a38b22a0a3124c01f462980fe1d4458587af00c618a40dd89db222a0b8c8bd46298f5e276c0318277036e18b424992a70c51124e24992c68c53276c10e86290296153c1af4b0b80c62c2c44c889f116641447a58845108646446bd83c522363f4a8c8c843254e41a61b186211fa541461ab86ad222a3f4a585c07f0ea21ebc03189db161641440dd918b05c641a46bd83c522f70da483dc84501ea4722834c2e3222a0d82828c7af00c609dc0db911513b60874310862896171ebc4ed86ad1e9609dc88a862986c222947e9406380fe018c45786290e261d444818877016a2c2c5888e7d071600bc278906725392c2e3898277267e2c2c73e4903915e240c7894e8d87122c42314c62910a922361e183c1007d18a6516862900c62dc44464b3d87a62cf2446c7170e2a22a400680f716462c446498f428c5301fc03188af0ea218a40db8b1110ee3c4a316c2e520f518a603f8063115e1d443d781bb04ee21dc72740b58b324a8a031d0690e2602d4031854f2406153c9d184f90c5a18a430f84f115fe22348c84063a0d202d403185990b364a7427b862f162a45ec57f406380fe02d483490510e264a8c031929d1d1a13c427b8249036e475c017885d05424082031c2e501ee44145918639267e0a8427884f7005e018c01f4e8d80fe3a32828c71320a21d42951c4f9088215349d15051913e4a8c44e90511d194a8e8268249035213dc14f885ca0a3227c44e914d22093a3674684f720a20032746ce8d27454a8688e87c4a4a71664319863101de13b401751a598be2af28a8c631229318ec99e511d8c76443e26c8630a20b03dc5918f4306c618e48c58f4b0246146c3425025913e3d0c81250d9a4e6239a844cf4b1ff91226244800ca0d302d442a42ff8706342417f5025913e3cbc1b14ffd8dee131c37a4ae795ce003205ac0b5145908764ed821d037502d65b880b480c7053409080628977160464040b5816a20ec41c87af00fe1c4c25d8751113a00fc07a86330c7213c4515863b118e0dac8a691948977276c3ef88e9073600fc25d80f51b4722ac1b444bb89e2276c01f80f51b4618cc25d90210d09346e1508d1a9e9719848a84f25a23a06ea6d1c0f5043a035a6b4ce8306d102d605a8a2c8e830f043a040b596e202d2607c65f0b79176e2ed8bf8967b0f4401f40b5945a02d43d6877724d518067a1918a89772fb41b28277231502d605a88b30b2601fc32f8b6b0b7a17142fd8e82892713cc006443b89e600fa1abc02d221d02d605a87ad0eee06f69358a2c816b06f43d687af00fe02d496685730ada0d5c65580ef087600ba1abd1b706ad02d60de87ad0f5e01fc05a84738eee4a3c1cd847305ba4a8a239c4930eee291460781c308e5124e3bb908908e6070c3158a2488e70c2c1898337017202cc44540b59142226445188a50ea218cc07789db016a11be13b8398837b1984332802f0f5e01fc0de91b706ae10ee8a582c3123246dc929841905ba3f2c0bb8f4306c24b8411e826b234a0c4a1abc8a11132229445e8751077e43620dec7ad0eee4bf43bb807f0f5e1eb43308665005e06f41ab92a308ee124c24a82dd0016166421d803d03da22b48a692a3062602047ed8a1c86af18ec463836b25460b748a586251e8603dc31383570e2a11021abd30f06c1087613b8364837b228444c88a50ea2276c13b80b5a2960d8203fc4bd08de02d431d821d088606f442388b71fa601fc334835724ed01fe10e84bd08de06f442388b725ae1d943b58851120a3f4c42980b50c7612ec239807f0012002c2cc803f0c72051c30085b70cbe116c45689210f7a3ff4173460188861802239c43508e61e7225dc21d097a11bc0de8847116e4b5c42889051fa6214c05a863b088612ec03f84630c034bfc9a044bb8f4610d45eb84738b26103221ac599081b00fc07a8638837b02d40de86690cc618ec2218e4d262106f625e846f016a149431d821d06ae06f403f80090b3210c431c811701f200bc09f840d160212ec1368269204a197c48d841926891036292863b2636110c23a87a724ed06f605a846f043a10342c9918b254210342c984bd08de02d41ab918b0c76110c31c80f7037a11cc21a8f2488e74a3498a41bd881a164c237863901ea12f405a852506ae197c2db918b08861ddc25d87a70f52368c9a4906500164ba40de8473236e35a459e447388e618045134473a4f23d2a206c357016a149425e846f0c76110c1ca906908ea11cc3d38599220a4c24332802f251a4c1a1abc46f016a08748a485932316118c03f92a1016a452425e846300fe164c39a918b0e8a11bc31c80f722c210341ab534d920a226446e53379fa6226461944bd897a45268a480b4a5ff244497f5327a66e4c228d2d1a503d94c366d38e42a5ff4c9c9844625915618947a152dd9502157453752a18c4e4b7292aca03039628d2929c919058646dc20c841502fe0cd28cdd0a71509434e8538a868c572ddc92a44bd816a19a423785250c7608742218777097a4a8431587b508b601fc9a6918b25fe434a315c4bd016a4a84334918b0cd6164c237863b043a18ac004800b0862116c31c925301f200e409f883704a232a43dc82c108861ddc986839323354c363dc82c10eee243c20c836b1952231c9aa525388de12f431584311086164c31c80f506bd)) (q (ReplayFast.packedGroup 6 0x1a5c34c85ed0c9e3e8c5fe90bd10022b744a3939f274a24f44de8f6ea6cf280c2ba86ff0d0e1ddc25e9389271a1ddc7fc9366a71b27fc48c938d04a64d9a9d2c6970d3217b432789471c76231c4de81070ac21b525efc71f17bd4e7e34b869915ba24f432a8379118d4dce9b99354a6132a2c2289309271f1454396538d805e05f48445389901a13c4330852aa6f70de485888c69f471ffc7d1918ca6e728ac3bb8a1d1cea4d9e37f9093217a1d6c29c9292a6ab018c511532f829200fa993c80b0cc6244c2ba90b511c23ff4378889d023617fc3198631027e13c45b28180a11f13c429542a98552423a982ca830bba4a4c32b930525f7144c46150798ca641e262cc027127a270c56e85611fae1b4a607c5930bf2303a25ec7770886316425e4fe3a1563f8a949c6a70bba2b7449e917d8cb245f2905c6991c91468632c85dd22fb3dec463509388a21ffc39650858a6e3e6283ad23d18be23a45df8539075604ec01b897d03a617248494fe5a0ee36845fb8c1f18be42f447482630a22043c7964bcd923205fc5e643bd944e0ef4512499f8bfe251609f888b822206021dec063111632a43bb894507d62dbc50e89f918be400c64f8ec511ce14e4474813b1e4600dc2c2899f112e0ef46d3c2d91e99251644580630f721ddc4738687128a164c33488b119aa18cc441807f1a4b16f45d4cf9f0bfa3a0a4a2cb7711d20a2c4738c5f0a7232a43048a2313f2286450e8f23193e3b141d18c1b12ee26042c28897128a000427087c50f9e1fbc79f488b9456222c03187b90eee2ea46928a269b3f197c81c4d258b3e1264511929320ee2fdc60f8b3b0a22098c0878f31004e26b25d4ca27241632a451187eb25262fdc60f8a1d06d61f1c2d0822b112e0b3c19f8a1711f70efc1b0488b9456289c47d877700c61ee45128c5f11ce11dc3438593111649e4499cbf7223a2cea445c59316d615d42fc865f2072222c441813f022201fc0c084cf017616fa47dd1a100c61ddc5138a250c1223ec4748933059e0b745ac82931752168452549339caa018c3bb8a27144a182447d88e907361ee42ba8d2512662ddc62f81c308ee0c2c1898337016e3f92692c8a311ce1a1c509ca130c7618c426c8cdf9676288a509cbf7144524ce03187b90eee110c25e932711ce220c31d868726a523ee4748ca9278a239c6d38a1324f64bec94990bd20ee1fac5bb8c5f17ee307c210851104c6062c59d87c70a7224cc11941bd94aa321c5344063945a06f447d88af00c64e6c7748e54986b292c6438a5c91f723ec9aa8063037a337c9978d25122e1ec43bb88e911ce0e6c3438c350fc22dcc46788d11b3e136466187c50e0e29d455a8c2b153d367e3188635114622ac6cf4cc395762a847038864986b34943d888af24d630d4471838f071a45f4661820723721d4400688a72109330e7fd910b0c66228c4558cc2986b3494457866d1622234c0dc82bf0ea209f438b9075206e094401e8c34a65f337c03188e9266632f438387b126f21ddc57a4cdfa6aa018c0de87770f76337c3f0932f26cd4db63e28a26a6cf28a443391a113fa0abc5234cdf8932337c997cd25122e395266fcdb9265e289c51488e706d623a48d0813b19be32f414589fd148e1c1c3ad82af1e7a14e443383f90a1e251c3648eeca65f22bc4718e4f0cc6247a698cd310c6123ee9aa8063265e1ec447d532fa65e44c29abc03b0d5e32aa698c4d90f89018e0de806316e60e2c33780ef11ce23a4343839b1a6218ca9aac1bd1caa206c33189131e2506f60de8a2ca68b196432b8c02a62b18e408b8f56a6230254006513194a227f452992a9145d06f60de91312622285c72a8edb143a28ac5148eff91d20ed41db8e571d9e251c77f9048a62306f489887bb262a4d14174877711ce07cc512931114354d160f987771492294417488e911ce04ec23f8af50d4a1d84385828b20ad4c5689887bb03e61ddc98a88e9076628f4519931b91ce4c463529310a62b06f43bb8a4914a228bc64288e8a5c30ac44354c858bce11fc6428d429b3f04446cf5085a10a41d2898d1311459129e4a889c3094d44c60de87ad0f5e1ddc50b9131144a4b844fc531188fe23a457a8761076a0edc987c70b20ad4bfe0408fdaa5fb067c7f752e191d20e6c1db83a31436286423f85e715ea395c6a187610e1202040e18e150612020c951c32b13bd44c651289f91b6a44648988b1f14294a7619389de9d57072475544a7894e12a42858562a53727f418e8a2ea4d71cf425e520b944e289450a8c9f13f135c65088a6b188a2b02522d1b7148906f603181bd1eae1f849058d71145945861b3862d22c1482e31d9203918628aa8c8d1d70c6a22ac88dc7d706cd35c607787d126e511ce461847295c70c4c185832b273d1b861c1826f06c110ae3e587c7085624ea239ca7b158230ac55241bd90aa018c3bb88090f5e1eb440f881d1056220c44280ef08e646dc0de86e1148b0b7490546e18d0e239c52241bd81de2c2c5718d71037911ce3708472a0a30dac47388c5158911ce8a584729617462c5f6447381de2214441877708e60b741b18e1f02361bdc0de447381de1ddc5718633114611cc9358a4495c73d2c0de4629a23629ea2a3c7af00c62c2c3148899113a227c3a1929b07ae0f541ec81ef0a8e00fc82886b515c606a28bdc4410019) (q (ReplayFast.packedGroup 6 0x303c2df86f324962d9a264c1d900c61ddc264919b155a298c4738a9d155e42a447483ab1da64e7a8cdc77723362ad44738a9f156e1fd446186c510c9466e89590d8a28f2ad45548ab7123b2a140488c608993076448e80630f6a1edc8cd8b710bf2197c2c9877726a63ff48a386f1181e16fc2a885690992227c5b3811900a601e409f8ac701f202f45128a2322562b0401f82b5247a21940e18307043e09dc68d519b944a076403191d70eee466a8ebc1d9225628aa8cdcaad155e298c72b90a911ce23a41d59304a28f19842b786f0a25b2a247948a8aa03f329446d50098dfe225c16b82d92126196460189b31fca248c6d090089fcb11242d0889705b23f6616b8922910b244c61b889d11093d9e9b2800c83b307645164e3785c60d9a6dbc1511c6d221633188e1110a36dc5cd4f5d913e4514077829985320d8a6dbc663228e18ca5a8c23906c111d633488b117d642d446d8b9b194a04549198f9e881b160451a41818aea3ff4378813f0bfe06021ded1b7078210620ecc1d9077a1ecc0318777253228940ec877700c60ef465481f308ea2d44304840d11cd2d460ec8a26901b164c406483ba36623820ecc8e700c607641de8a230d0e2d4441d926c96a31ddc3d98b5097e31a4c5384b51a5ca286a41dc663122642d444e88390c6621e441d8b078dee281e09f803e9107090493d880f8c5a0032406c8b10b7920162f38ed8850b042414247d590021cbc342c2631189179616f85e48b5336dc50b447b826e175223ac3bd0f66286a0ecc1d911cd0b067958a0683b3018c1de87b303e61ddc30481d919520b045548a7315562abc5bb8c5f11d20a2c29c8f2308f604ec4a58977130225ec609819103a60ecc79f87f304b22312160c1d900c632a41de87b303e61ddc30482c1156e2af453d840d96ee317c474828b0a723c8c23d813b129625dc4c0897b182606440e983b31e7e1fbc12b872e858307643bb8a271fca28920ecc06314460b044068d4b101e221444187e1081a1a1c03183bd0f6607cc3bb84750b26462c58586312116045407480ed0226044476084f70fae1f547cf86f7113e16a455b800d007e2d3c0ec8b068b53231450b9325229a3d7223ac0ff0d0e11d440286850b52231446183730c522d4454f8bf115012d4634b86990c9e194c9d98a84900b3d2c80f42c180c6288c160807f0d0e0ef43d981f30eee44b47ec8685951629ec55b86ff16a217bc3428265089e1efc430919b154a3d9c6e28b5f10093d9e7b3818b19c5466e5458a7b156e1bfc5a882650f7e21849b39105005e145407f8804a25b164c8c58b0b0c6213c401780e9233d3f661de87b30eee289450d8fd9143916a65248a4b250229445f885a9118d1ffe005871f23f516a63ff8dff1492292c5268a51089e466c2d4810b232d407e37886f702f618127ecc44f0dfe3e8c85e86a50e62463413292928583018c511912d1fb249cc343840d225a0ef48eb8bed26022fb484582c1005201fc07c800d029204fc39081b3047e49ec43b83930836082c19781a9203e227c7cf51d7881a44b47ec82530eee18ec46388c30ffe288434b8699142e0dd49d98a249fb3197c7ec919ea25b1034343912d24e60ef41ab908b23ae4e229b9d1191599475e1608721047e49ec1b588c725022bac93f8c6d03b62612896d1d7081a0ef434393730d0e422c160938d123220e443c883b225a1bda9c6c39324f600329c4c00d26e7166c319930181e6467a93dc1b3047e09f28ebc40d077a28ac31d905522c20b0431d90551232231c1b5841d065244648c8ca250dfe2b328b0c177233d44a6197817f0839441653d8a8b089e429a83fca5116ea29925d5ca4916ea296a206c68700c60ef43d9840d0fc2203c6a591d901de2eac704c685155d2eae3f088c3118a18ec1b591908d0b2adc53d8bf1151510360318a23077a1ecc2068a250d0e4764120938d0d0e476416082410b264c0400680f705ca44143168639070609dc27b82a1233e44e41e9807303e23822206c777077a1a1c93d9129260210348eb8685049241fa342c8ab114e1f7c31788e907360da2206c68726021034124824720fe458434284f11755458609080ef0c7213dc006913985ca441489c803e881b1a1c98091610d0a13c43ef88391076229c206516181de048c8b0530189f220e441d8434a2530d5c8458b23144a0904006872105c644a44c2527b80fe1a1c1de936727124e9455b936704820b0458093731646003439081b305c6261498081db24f623a29b9c241160218ec9b9538980fe4d9c34383bd27124e967a5802f21162c8c077800d19262bfa9c4c68704820b045809389164600349c6c72103660b8c0d481c324794e261208b010c7628ac9b9cbff04fa18b40d9800ca6cf15cc9c4503ba07603bc44e8632a64f03d47a18b0aa49f0b948824fe387563f8a8ecd18b23b10ef61de88e6a3373e8c7fc90bd273d0ef603187b9077a1a1c72a865f10ee40e28c9c0730019454e298875a9edf464c6a4924e940f3b446f743bd91ce018c1de87b9140e1a1c993915298d314548534a07a6aa018c1de87b9140e2adc936868718d23dbc5324c698aea246443d8839107623a401f839b02ee106463486f69edf3fe454286a51ede425c9494f6f950a114432b919a940f4d5403183bd0f721264430877726e6280c5089367140e) (ReplayFast.packedGroup 6 0x2d644f8d1b007d02b637f84c900c607643db81f30cda2c4433180ad16ca28a46c289b9016a130626088e6816b090458080b4815b1bfc331891f015a28a46c289b90b52130629c8a21142e1a6457585c923f502d615f8882815b19b47b791b311b9025603181d90f6e1ed42648095016a02b408242b59e2e239c26c8c22843f33d413e4105a4da239a056c06303b21edc04a832f0f6a00643bb912d015a1f8467f40ad815a44b437f806303b21edc3da84c9012a02d419780190eee087c2fe8d851372341c0e181050fc62a843498e4116b6120c476808116520e6c7fd8a3e843f076403187b70f6a132404a912d015a01fc05a832f00321bbc4068ac91a0e23d43f182b5154215443498bb91c8102b6896806303b21edc3da84c9012a02d419780190eee2ef42eb84c70bfa13046c281c3020a1f840568b650cda423a056cd071a6202b2082ccef169d02b684788e3113a226c6cd889f0eee36140e189b9065e0fac0f98a21015a00bc07f8179020a355c68791c1043e049c07482a30c6621ac43386870aaa1fe4476828b16cd355e0d4821310ba0a842094105837e087c15c885c815b0fac050825310ba121408286931c8209fc71280ad11d934c61f580a10c762c441298d07144204163498e411f061b3c0828166977b018c0ec87b70f6a132404a80b5177a2d946e7866d09e201fc685c52b0aca4e8c4538dae977b44b403181d90f6e1ed400c8bbd0fc223d25dec6ef225a018c0ec87b70f6a132404a80b5003201fc471889b113a39b48838e23099d1bbe03181d90f6e1ed42648095016a006433682b50a8615ea05ac32f0032198c48b817f0bfe3ff435586af20be48e401f40959c9a1ddc0ec80630f6e07cc3da8499012a32a47f286090d8602d455987e30ddd02d603181d90f6a17fc05a87770f6e07cc04a8ca91fca00642648da50fc6299c15a8c870ade46cc52940b5816a393236fc89f229a289c67a8360816b1ddc0ec80630f6e07cc3da8499012a32a47f286090d8602d43f086df15661bbe60c886511ce142c299855f0f8a26f44d98f988dbf1f8403181d90eee1edc0f98095195236947f240d183b6087a05ac4c90cc6076404a806319521edc0f9877711c22bbc471889d1fca02d455987e311ce1a1c69840b583b2018c3db87b5012a17fc264866300320ad42b785690dde1b7c6558d0b01a203241969240812b132405a912d1d0a02543f08b0f177a289267ec59321912ef603181d90f6a1edc3bb8d5700321ddc4338d85177a33f204ac1d91d0a247c89680b5012a018c3da87b70032132446d889b113a366c73684f1236628945de8e9f19ba0e4408d8115023e3cbc686814f0d7d337613b8273043d2ef61968cdd148e29345de8a2e9d0b44b4779806303b21ed42ff912d016a02543db8019099201fc83a91b3144a45141c8817b023e3a1406851659162303a8a2c27304ee36140e18e85043d44b60ec8a28816b025426481d9016a247c47087e115e603fc5148a2500c607643db81f30eee1bfc397918d10ce21946c2825d0a163d768598f409aaf06ac8b24207913a03bc6ab9144816b0254264806303b21ed43db8a29040e02d4779c7e1144a369603181d90f6a17fc3db801911e92e4e03b8ef291eb1ddc4328551056b1ddc37f84bd172502d615a817b0bfe006403f88e31136227444f80b51d3a312447a8da51d0b0cb45d04da5819e034401f807100a209146d248f59eba00fa15acaf311c6226c44e8e9d1cda13c40178c49056a23d413e420780c607643db84c9012a1ed42ff80190eee06ac6878207042e44b401481bf1d0a1f848b2cb4f14493a160bd80d102261c8401488e30fbe226444e91650a92217406b92051d0a417a896caf311c6226444e889f1b36217468d82a106162e8666e8a16812b132403181d90f6a1edc3bb86691622198c129912d012a0e241398ba10032087c5148e9f14ca321c5284095a25a07642648663123e2c4440c82530cde19a403187b50f6e00643bb8e2911363dbc15a927b04fa025410f8ba1865a33745288a4d148e292c5178ce307521d4c5dd81d1174102560ec84c91622206403f889b016a227c44c866300c61edc3bb81c3001a0a5c0f8809520fa0e6c671926d11d90ad640c89a1056a1f7c2a4885c9edf227c44d8b11103219b499f8f6ea25b07642648663123e2c4440c82530cde19a403187b70eee343c103821704ee38a444d8899113e1f7c2a4862710ba0d9c13f82a1061633745288a4d148e28bc52583a90ea62eec5d0cba12415443e8878f16a0eb15bc8474fe5956a29a455d907511cd13262648a2c9e5323144618263021e144447d89c69da7157c4324c59918a42ac44b8377127e063c4b881b091f7231446182630cb23e447f28c028993018c26488fb24f2239a5b3c0371b62263c97048fb8992076403187b509321ddc47d90d91e52289247dcac1156a2a8c92e86ff0bc63e8c66887d516b642f462c44c9a6aa289447381d923362b0426480630f6a1edc343912d1da617e432f85930dfe12f46c28c0f0b7e070c44f8b6702262b1c74182bf065e05fc00c821f019e343c13b924111f6442a896c1d9225a466c56086ff00c61edc0f989b91b0a14e42c086a70906475c8fd49c9804e272432e51fb91d2225c145819320ad475e2c38ae0a33707648954ed38bf2197c2c984650ade)))) (q (q (ReplayFast.packedGroup 6 0x3f4c4508899114622e4625886f10f2211443d883710861d441af8d07108620dc42288b91146060c5838f4b0eda4724736c2771db91db631d8e6d0ed92c1e58386329cdb289c6a0907e830739b40c18daf2516231a6d7c36b1b5d39b63b68a27030641546a0864f15090d7e1af8d07956e295c55e8e6d14210d7e6838ef317da3e7c2de925f1d0604fc1af4ef38c762ffe5ff8daf807e10649ba84149a0f1db45138d411449312e031890f03021ebc3c58fd3189622e46d78b1898970604031878b1fa6243c45c87af1632018c45c890f1896285c9ae8a149897018c45c8181121e1ebc6258db50c762fb40698d07098a285c74fd2d513f139b638385cd14851e2e031818110ee1e2c7364d0794ca294451e83711a0d3a1609c90a09cdb20dc1cd87af1d0a2f3c88c8db51cd93a163d78db9073620dc74291191cdb289473692c31cfd3a161ee83db239113a6274802e8a37146c31c4e7f949649545c58a349cdb302c5068a3f11262c7a720cc0119fb1c1c512478b80c606043d687af24d622cc5dc88371c822adc55e8a1114f611fc3838cfd0f16290a720c0630c764154704c3cf079a47226d7c063121a312c69aca1d1933193c5104c4b80c6243c82a4bb997da3e7c0a4925e910b2fb492f8f9e87fb1c5c128435f8186106a0c0ca231a6a018c0c08bb919520d7c35683fd19320f144428c4b0f663902442c90f0eee2acc6d78af5141a1ecc53b43fd8d5a243c5ec88850cc622645b28fd30ae60ff264cc06303020d7c69a8bb91952243c3568bcf26e5312e3568c4b0c7621e49664c0b950e294c61d8a3e86bf018c0c0890f06be0f1464c8bd9070e226444f9069181532660c0806306be0f1469a8ac9177232a464c8e09252a390648787771fa6228c4998ab71aae2842704c7770f66287462580911a8218a264cc777121e32a44308ab3150e2af45508d0b06b6326484985810b4a113c3d98b5b141a39d46d786870d9e41c43664daf979e315c51f435f80c606046d78bd91132210c9758fd3079e0d7a6d7cd350eee2b245dc8ca90c1236bc515877720ee2fdc60f8263099136be5438abd1542342c1ad8a532126160446184491da23dc44008da585ae49822e6c31d03960b442e64d57979e315c5214c9d8d6a1adc01f884500c531662ee8a8a9393307c3f590771b4210fe2888263021e3e444e385a118b10606031929500c621dc21f8bb9139232746ab81810c7631226abc43f10ee327469a8bb91aad32766d78062939334d40318877087e2ee465487770c1236943618a27193a272494b4c9d8cc632724e4ca1b189639045458e09261217bc22785810fde2d7c4e44e41984e368460f9077089e043c711c263138d36960318877087e36946d7cc9d1622208c1c49115266d327681d91a71736226444e88e11f523f4a64ccaab15662a845438a77193a11fc2278c990d8a434a6d2cd3517723124314877714464b945124d3580c64a5469a4d9b91720b748c34d3590ee11d45dc8d3498a7314c53946018c4218026abca271456288c50e9181144134d65138593144624cc5154d318ebe0bc444b4d0ba4e22af2625cbf7220931265138a2317ee28aa21fc063252a018c6258c4908ea2ee46548d0b00c6312c6248bb9195210fa685c8b926e5314e5548c53150533fe54292e514dd10fe68588431fa6211421f857f19fe225a21fc66d007e05241ee863909fa0024005843f05ce4a12685cd0b1132228c66a4d0b90863f4c4378845185e238444e8cc10c62455421d84fc99fb210c67e41818aea1ab47fe92910bfe342c451863302220602685c8431eb200ac0888caa9a0f0b441a54cff8c22446267ec8b91fa633d6422921a99df298c8488a4e9897018c4838c4994562ee4611c8f517bf2f7c511429385264a0493a937717bf1fac5134bbd852628aa5dcc83700c52eae0be86f696cf0dac59ac8c514552cce197841a937328ac47ad377142d13262648a1c91db2adc6298a8a91071c7c27c8b328fbb229c07b87dd0c591bbe123803e8dbf16645ef44c98b0249d404890092501131e5d58a7a898b28c45238e7f13fd13064c6821f92de06c2103c07719f90766671828310cd04160b38c4a80c7018c5164095a6d23e7a031c063012a288a05ac995131d02b6579866f161e081c46f4095944a1ddc0ec84c9012a02b405a821f02090ad618d83a71905041637f8104843f018c0ec87b70f6a132405687e103e62bcc07f86ff0eee28a410f8a210e5e219c7158d8504ba3d7210fc4990eee1b0c10f8a1d0bf2459426288f4843f1bfc397918d10ce21944dc845104ba14c477140b58fc2182431d86691622198c40c8a25145228845138d8f143a34d460d8f1710ce26e447388e917223e6482589811e4502b603181d90eee02b465480b5144a04165148a270fc61cbc0d582b5114e22ac2cc859b167e3614006822b166902d60ec80ad00c632a426487b70cda2c44331810503e613048d98a29144e1b7c61e88dd0356247c15f821e815b289403f806303b21ed405680b509e241d468540b580c607643da87b703e6132403f80ad016a1bfc5b288e1122e131c260ca29137213046c244c7a55a22746cd8b65232a0f0c26340b5816a13c483a908f0aca4e8c48f889b11b502d605a891f0dde238205ac0b50ddf46cc9cd40b5a736238c44e8c491b3602d2263cb65255a) (q (ReplayFast.packedGroup 6 0x10fe3618609087e273a2a3c03b109a152418388c30c763ff494f84cb82223dca264c65f16d64d4c7fe813f0a8d0a4e55786ff19c62b04304852d109a0c1c55e925b07fe076485987c505d2074c36c8f98842f22e43088904841728ac0c0820b0eee018c48e821711721824264420b80c6085c44c81810526082c42c9307007218ec10c420b80c6060410b88a1113222e4149884f007e23fc45288a3016a1edc2658c8d0c76422c5f6863101e603a409f84f10fb6003401782bf130a082c20d44cb83021ed43db87771a0e132c31d908b17da18c407980e909e21f443ed800d005e01fc4c285bd038617f467189e1156a2994528917f1479132e4e48d06852700ec10c863b109a4c1a10bc0b503021edc0f980630c1224141cd82a1042e0a4c426921b2696247421f8c9d0c9e4944940927f1d222972149c91d060e0a4c4618bcf18664a04685927f0afe438a10bc063030202d448282a1042e00fc1e7814919ba2fb2238c4831651085e2c9884d0a920c1c6378630816b02d4515418385a245aa05ac063016a2444265818303021edc4e78217060e32a44e786c303e61824212892f09b218ec3188635087e22ac87e8859007211c24e7cab5155229944ae8a50842f018c05a89110996060c0c087b711f223c442786c303e62394304843f042e2ab45278a8314c64c7476785812156195c2ee863b004e422c4e7803f024e31b483e8081189a12f680286a8842f213c3bb86ff19c612f43ad81c308ee1b7c01f8c6d061641f49088217001a1c840d487db047e3d2c0c4443f887e341e5568a4f14c6470c51d443f8dfe10fc4e448fb82860534067443f887e2b6c3fa89d7231a424428888fb14b910fe4e486ff14aa44344eb88c5087e463266ec63b193b4c744e4c8c3118e44343fa837114d102d626581810f6e07cc3bb860912420fac4e48ca9060e32745608ab7155e295c55e8a8b03b2496c60d87c50f8e2194433852f1f3208b405a82b0993b06044e48ca91242132c0c190fd10b2247401c8c330afe16642cd8c5b1816312e88c8b5898670c1c461863b24a249d48878d0a9393060449084cb03061edc0318777109e23e447889c915822adc5578a5715162a9401f86ff19c638ac093875b097a070c23b86df0f16290c168875303a21604242848315ba2ca40348b4b8ff21cbc12e886696571bfc1ff49c983021ed40c184cb00c6213c47888f912420fac3db87770c1224744e4908b007e049c5a58b2b24a249d476786ff0fea275c462918d03b22194794810f1b612cae24c8777118e230c1b9837516552d2e940932893930d5c31d84990eee231c4e4837506e6230c3f087ff16572cac55693b50ff624fc4d38455084e10843ad4b2b8dfe1fd46718adb03861e2a48ecab5123a2aa2264c4c90dfe2ab493a8d888993272456d84c9147630ec54144c99d9e13246304adba5622b6c52049c9949e29545268f931495132e0c181810f6a132c414807f1392151c589c03910b127260c084cb1952164c3da89c915822abc55e910f154a2af45578ac1060e167c24c87770c1218ec59587c510ca38ac2978f3116963e624e4c18109960c1c6548593139218c426c936c93930c1c637497f9a4a2fb2265c1810f6a1edc03184cb1222164c32f863121162dac3e887db0fb201fc2a38c0f01ae03cc44f8903801a0e4c437c1b30352082493d44cb899628aa3c5c32918da0c2a265c06303021edc3da81831242132c5124723857e104a265c5930eee213c01f8ead21162fb47c780f301d213c43e887db0fb20034017807f03660afc13e84090996070c6718a22899733744c284cb113e16f2200c3290826050409f830d1d1e18e210ccb131109060e0c087b703e61ddc304852d030632a4183821908022b0455b8aaf157a0ffc92d8b77167e07649848f1705d23e640c881d30db325fc4dd44018eee06043db81830802018c48886c3060e32a40f986090db224bc462857f196a225c3e3833f1392293a36cc3071952375c31884d9084b23143e28cb4880308640c08183060e32a43db80630eee24846c988f90802302c1ff88c3118a4944940927524fe0f7c2888373021e30f45bb91fd2265100601d88b9065217942a48b150c724b1c08b8c9b268d0ffe52b8a8b1876290a10cc181030620a403f8307195214b401e803b0f6a1edc03187770b26151c490872307fe10042a1854d0a9218c431c863b0cd6462c0698c9b221603e459582bf115a41f400380410b62094488c84cf043209f41b588971186109455b8a57157a290c5bb834b07622b82200c03b0a8e32a444c888512420fac2cf8307093207cc31d918b1656094c4618ac1155e295c55e87c710ce3c5c11782b113563cc21ffc03b0a8e2484654840107fe1b6406a8bb88db30c1c414863b2316230c5608aaf157a30f40d586d90f8d1c8e2c9803b0e46152431886390cd603e22a3c5930cbe2dac2fc925f0b7d060e42680628303060403181830f1632742a3478b90361e2a2a3c181030630cc481886f0a8d240e03187150e2e21144814c339086018a481c03f10f70f6400688798b36493a3c5c90712051db640f882b01de2c2a0c1c063252a060a1afca85012241fa0c1c18124d6018c0c188af103620dc6178c3310862c4433682770ea222844538715108a3f4c01f84fd1ebd060e0c087ad0f5e49ac03187770f16) (ReplayFast.packedGroup 6 0x2d40c081ef0f762134057926b0eee00fc1ef807b01633d5c3e88665049501ee2cc859b001a213c3898751202606dc3ef8f4b09e218bc01781712112244447c839302a6049403d80b10de6154451489f91e7a28621efc713115a0a4c1678253102a38bc1358271033a2c040068c6d01e618cc31d88c7041224441e78dae841328a446187fb118e36d49b0907f264a177421f41ef9456018c0f7884f016a1c4c39d884d113e22743d8818100b649ac01f8293005a15e424a86df06ae1f6c1048633160e03cc4888902841307bc031889d016a1cec3bb818100b602bc3d88899113e1c4c426884f007e0a4c93584950dbe0d5c3ed87430c76035448289110dce0e4c313827d02a608240408985001a024c95984c71a8641fa1abc63926ca4e42149cf4b01ae18c20f7c06300b602d4389926b139e3d2c845884d03de166c427803f001a06d43a88f570fa2092e074863483df018c02d80b524d6273c7a5884d0c62035c83040afa4d63b6c61987ba80b702d40c0805b015e22744598293145502be02d818100c61ddc05781ef21fa21641258a2b00720a4c45185990b36241499e892118b62472149d33d0c7649441ef8d0b0c621f944e4424b8302016c0f78859007202d49358885229228aa0f7c181015e1eec02d80b5007615240f78a2b0a9200ec935824b052615fc99e925125020f7c6858d2d0e0e2d643f291ca852718e4318811706ae00bc07c8529000e43a2125c8a722a107be93587770b26221431c863b0cd6034c92f80f90b8601042eb85fd22922adc5528a11157a27d462f870720063b147a686951cb63ac2057c05b016a06043d881ef0302016c0578859007202d43d8926b110a084e31d9342815f02d43d8805b030202bc0f7c4c924d102be01e803b016a1ec402d926b0302221431d8c6b052649a202dc0b524d6060403187770e26213410987b100b602bc44c889d113e1d0c8848401092e05545158ac9109e213401f824b03de18a431d86310c661f6c07993348c5336d488c8a291442231c4618a2504ce1fec21f8ed113f2287450a893f1d8a3d54600443f93fa292c5178ec518023dec867424b87ba32dc8f941558c06471a057c0b504261ec4031884f109a1ddc0578ab714ae00fc50881271d8a055445c88f114862c646ab82d1063a072c58f8f550ec20ebc242894a82ab02bc55b80b504261ec4508877700b63b14031884d109e00fc0938a5724d6060421f8a4305a20c740e58b1f05f21d841d78a8c815f016c05a82130f62018c427884d0e2649ac0c080af117223c447f803f04961d448f58d3502a902be02d80b504261ec4031884f109a1c4c9358181007e10fc1258751202647ac58087df09e218a42cd86230c5e00340db802f1a6a415446383cf02de0dac0a98413024a02bc04e4629915a067400681bb01e60d5c319443f8e260f744828921087e22ac2cc859b196e125c00686030036133c883857b102614843a8819915c510fe38988ad18da1006845835718c9016e05a82130f62018c427884d0e2649ac3bb85931166100402d8ab714ae2a9401f8a110bc6049c0fd88b914860b440e5831d18ae0be45c58891011a0ebc47641fb824e284452b8ab7115a0b3c6368db514864c7c0e59053075e1d8417c870b1519016e03180b524d61c4c426884f042622cc3d881810eee00fc02d88b911e223fc125875123d622cc2c981550c7610fa0aacbff20a9016e426884f007e049c20088b30b261c4c4568c6d1b6a092c64e8751079e06ac0ce81bb001a094c079805b00aa2fb40a985c30c7605542eb8a291442230c36a855510c62894254904913f228544a381d103f512a64fe8f65145d1006459859318ca2054717826b1601084e031884f109a02d493581810eee1eec0f98c331bfe084c44c889f080212a455b803f14f6290c6a183dd19b9100605a926b00c6213442781810f7630cc1098899113a125436f873b113e1ddc2be8713007e3274200863b0c520f7c3188633211e11fc3ed80e901e61d84017800d03862612200c7771bfe231c4618a2906d6099c3fd8401144a323c50b83751436287450a893f1a8611143a98f5288030f3c86182090801084e03180b524d606043dd8c330eee37fc0f9884f109a125436f821309522adc01f8a7b1486350c1ee8c6d11723376040907c842749ac031884d109e06043dd84950dbe1c4c01f824b0ea206d4006859b01e618cc31d821320a9092e3f08f570fa2230c074863b0c69084e03183cf24d606043dd89cf0e26231c461836b0fc242943a881b50426092c20984f11aa932764909055120a18ec87d4c6589f2422c98a87fe9867164c45989cf23162c2c7cf863109e22b1a4e7c1b91c5d272626c83fc91db1c2438589271e9a39a42e744a994f62adc23f8ac1154a15742f98a8b1fb6023c043808d16ae12a4476844500261a4457089350ebe1c2c491491da5e60f7c685864f2661151e074803e89934cf4928862907be2edc685443f9cc22ea45f643fd8e0e1f12149c8b324d6060431d918b0f7606e415f88c711860dac3f0820b9c5e1d441fe827c816b060403187770f6e1ed40f980b50416132421f8ab7155e1bfc9848293042e0ffa21fc06303021ed405a820b0f6e151c26481f3042e10fc202890511462474427803f02ee42247fe82bf0c76319248ecca9060e302c36cd2a11185))) (q (ReplayFast.packedGroup 6 0x1d0e0cc800c8e7f09c413b84188e6f0b446df46238b2619a44588cd4880320943368f1287bf18c48bc863886af242c6a38de2849f2c44311881926c9082e84593910c6502be4ba81b080b7016c0318181015e12a41ab926b0416229c58a82cd1622166445588af17a61ddc3ec802b0ffe18d408a88e30fc21cfc9c1824f0352070c1ef8a2913f231145328b7714cd0f7e0c08766859b22bc41381b70ea1082e0c080af03f6018c10586310a92413c26c805b09520d5c4578cd511e223e4319874324d618bc5e98777059a10043f089f91452311453283fd14cd082e0c0874300c6016c05784a906ae49ac45781fb0c5e2f4c10582cda26244641668fcc8417018c45c805b030202bc254835724d622bc0fd862f041622b41678a27059b28943838acc84171d0c031805b030202bc254835724d622bc5e98b11104e22e439b820b05420a7c1ef420b93f21c5c16681ed04160f7c1b5839b0f6a28a20aac2af02a91ffe2a484fc8fb72ad45348a4113b2283a3ecc8af16e6238c3a887c984ee0e423dace0b14311d0e031805b030202bc254876706ad1cee5288a491a82294a317c669110912a6484866303f612a444e88a30b3630dc482901924de43f2254c663121212a21abc1810f6e02bc1ab859b0b3222ac2bf88a719520d745138a291446003459f8c3d03b64802254c63119aa152444c90fd12090d5e0c080af03f6016c3bb862f06ae18c426c873b159212a239dc8b1043118be0c080af03f61edc02d806311720d5c31986310a9243f442c937d113e3f143178c9a86af06043db81f3015e016c3bb863b0cd22c4412992771952285c5138a291446289450e8ce3089230f43f1818b06ae49644b646e794ce0c6c51f44a98dce32a42548adb0e7630041688f1714751b9e6548a4f14aa294c3f18c19187a1b9c12b87c88e773c5c54146e79952293c5288a55149a292c5298a2f25561f8c224875303b22ddc5ad8e4916521a542e8462f99ae238a262ca85190628d2254cca9181512562428c5e853b288c8608a2882ab0fdc7258a20815f016c0c08063015e1edc457881102aa198c805415580b6060405787b710221c4c031926b115e1d444ed87df09e2213c5808bd3109a1eec883829d0b2618bc31184971cfa236c0aa827711f200bc01f811b02a6025c813429d80b6060405787b710221c4c93588af0ea2276c3ef84f1053a103e73e863304ee0454017429d80b6060405787b700c622bc5e987131022213493587510356276c4278777007e049c5808db90cd22c4413b81b7163a2b240068c6d00820a742078a6513fe28c452e8a61098a315c1d7858111d9103e74f8a24853b294452a89fd148e0abc25440af80b6018c057926b115e204438989cf17a61d4458887ff036a39f41c8811521b502be02d818100c61ed405789090cc63ff4426884f140e18cc31a80d5913a1f4480540af80b6018c057890b1bc6226406a40af80c6016c057829d0b36166445588a30afe2274453840f22321252264ce590261103e426840f15e61f4431a80e9022a4dfc47c88de881f213c42688db11c623e4660803f001a4adc479429d8b361664588862310323d9a057c063109e213402d829d1136226444f80af0c66422c31884f10fa21f6c01f9155081e2334482440f81d203cc017886f001902be02d88b11132018c427884d03021ddc31d8b111196094c56489050736085c56780af09910a7603181810f6a016c2078cd50c66422c31888f101a61f643e888ad00fe238c167836b18da18a405a829d069518a65d4880c8993293c5288a55149a292c6ef803f145e17b4093923d039e07443ad8e490aaa14e4366440f80b619a4031884d0992085c207412987e60fd41408129130d132602d8b110cd218ec2649119159e285c564829d015d132621f805b0eee234c03188f111f22c4440c807f0cde132458e82df05c22894006875b08ee1b7a264c8a90fb24c5c83e44c78a224e3a24ac897087f288c37f8a24881f44648c88a2286af288c51281b1169d0a7605a8cdb06ae0e7414e8fdd14c90d5e51e8fdd147502d65278a511fba292a057ca1904a6288c5128a21143a1bfc2c08c411efa30046e2807b8892369202dc18100c61ddc02d86c300f602bc3dd8499016a2b0455b8a5714222af4957870703de29ac19182af1e7a219c62f90030a1e1fa4298855f137a26fc4a3893d07423e02125cabb141a3cf453340b5816a016c0c080af0f763b6c03d80630eee092c1ab81ef25f110061ef88ad0ea20b7c64d802903750f7e45487150e2e489a1abd325081d092e8988a5513fa294c0f787e5188a291a06ac0d5120908262a6854922f507ee01d8b1283df24445e740af816a1ec403d818124c901ee02d80b50302018c3bb80af03de213403d8899113a227c39d87431456213c01f829304a605c4166839304fa1f6c97e863106ae18e431d930b028e0c4c88c820882e324446fa407b80c6016c05a8713030207bc426926b109e05c401f80b10ea247ac03d88a3117223c447f82931cda2c6203dc0b500b6018c389818103de1eec426884f02e200fc058926b0ea2404c58080af0eee01ec0fd417180c6213c02d80b50e2606040f7884d015e49ac3bb8171114622e447888ff007e02c4149875104a609ac13881b71602003488c80f30c6618ec4638daf041105c6031884f00b6) (q (ReplayFast.packedGroup 6 0x702247d2d3144510d638d848f007d0b961eb910f0019087645891a68383070445b85930c3a214c21a88b30e22414c3d288ad05ca124c8c586670cd2197c428800d0b2622cc8298463007e3d941ec80f5124208748f2826f0ea1124e45b8593115a0b9442986330926488221ac61d0382164c21a807f1d8230fc41444358c3a451421a4c978bf601e221ac1c10f7a18744298593086a21449108b00886b187442988b70b26002438d848f086a00fc2768f6507b203d48128633161619a449091b7057e325a0e0c8b70b2644e40e0861d22a10706459871108c6414c0e0515190a64d247608851086944e641e861d22a2451489c515190a60f5416e8851264e00fa8a2c8530b26197c8a28b6aa27318744298593227219a48a4c633228b18c407a939ca2731874898859310a2214c89c92210c6544e61e285930c3a214428d88532316199c1c1803f01ea40948f28b010c723d0c134843703d6325e64b86071b19325e0b98c96a26322dc428885312423d9401f512da36e0d82895c5930cd222c42e2511794e6317454e51158916133202ac05505cd443e1728600830f03d40c34185830a417a886c85310a21dac907803ea217334c28f51099f920c4a882c2dd0c012cb616f8b2c830b061408c811d0b8144064f78a3b0632293a4f8c9f114a20c6451e50fb852e2e9a879c039001a0b946bd4f79a562173a6bdcf7906d1146e07b851b164532ae6bd8cab1af300ac6bc50ef8c6a0b8c3368b11236631c611e83668a37146c63850cf968a433a72dc2991cb52b96150885a830f02740c38152891f123c57250eb807a00ec2cc843b0c613e3e33691b3162219bc57982411f1d433e8278774968f1c4424890cf168d43a62a68774a17f42fc8d68748a1bb2b340778b730e92238c86dc4672365433e3a18774959b18d46558519159943262a490530c7203dc81b8208a18715142664feb8e0e1f1a244ccaf09112d8e7d48fea89132d8c2444ba785ca2e9a860cb631c1942fe3a78e0d13b642fa852cfc906d142567a592529b470ef46d18632a11f228c82386329f9b002c70643bd9646090c11c8fcc856f0adc1de50898e2609047ab87de961342145848748a10b1d3c13c8748a0eb3d4c07a887915fe00327a9c03900763d4a838c3c5120941a65128a2d145644ac51150678a5220ba0efc2bb03be089a1afc35f156d414e38b90dc85330a641b342c7911e0a54163451f89aa134c28f857aa0932a745518a71180e2a82580c639222e18ca500c7e316021e44500504385ba0f448804317862e27e281dc8e30a5646ca52dca6914b6298a80dc8ff1451406651d8a3f0fc62902804c66f16222dcc801c1b90e953fce1e9803e9fd709ec1cc40ad815a3a327f2c8d3236613c48334f8f9f1e4a327efc4f72595318e63182f48f0b1e146224fcda4a600327e2c2d512553ef640e8ba29f5300ac014882e9f331d4403f874a9f1f189c1b2487b909e213443d803e90d318ec1f983f706d61b2c43488e29ef33d0c1264f738fc218ec36588e306d63ef27b8c55d204621aa7b7c7e51542213c7aec84d1eb93d9e1d28f4c9ecb1adc692c3d912091006692840123653d7e0b086ce9d1b236c74688dc9ebb00fc7acc3d910f53d56953906110f703d457f80390d6e21ec7a9c4f908693cbe3bc86ff15ea1d6c715848308a52a360478a8c9e53193c84a90de9de702344918ed49dbf0b4451c4c4793de311c51d4edd96522dda758cf1718361382756c32d24313a7e00582e69d23148c2bd4e8f857e06e46324e6d8bfe05d437a4d678bfe15d46b34b9f8ae22e7a734cecf209132163c38c8487f7245c1fd4629916218a20fec79f03f9377e2c191da97c30b846ef4bdda4622f724e6c8af122e27345f08b648b0b42048e240698b0a01a20aad29d02a917363c485cc9cb703dc89c4e599172461a314c6690c5107663bc81d887830f047ef42ff85c60bfa727c8b12549392e3cc8c289c931dec85e4bc1915e2f02610c70b184102c635780b08f170f243c54489962a1222722c66f207523f62cc88fc9c5f0b8c95e4e1f801648b26ffc707200507ae00581ea9beb18f47bc4b93916e43aa359c5fb1725081e335820682e31acc0b84de391764c0a6efc8b92421375e35991d2939b22bc4e64dbf8a5246126d7c71722c517862f08ff29b4b164c8b64d9386724c32166c71705992036334880c9aaf14148424bd3915e2f4a56bc8bb15ad13d601e84f49aab14147cc48578e22215a69ac9171dbd34964578e4e99bb04fc8214c9d8862406a647c27b1c3d31ae49e8c0315ba30844914c65865e43ca62dc55b08a9315e12e8265182a1b244364bff90222ffa619c695184b05743674c21839a1d72605cfc30eb9139621685cf0d2213925ffc8af1c892fb60e88b769753210c45c86111fc1261e38988110e92261c3a54b579952225a58fc4771fd527a64f48a3c963b2c4c471811507212c4e28e882c94b729845338a5b16031f8c8774ae3911e35ac2bb4acd8a3a1d224e7c58d18492726327889718623b54384870b00ce248a445c6f7111618d24c3d2cf12eb4e6480987de86330b4418c8c20923b11dc2a884cc920714a4290888e8fb71f6c52a48ff94461f8c51348f3944627e4476c79114312336004859b0ffe18e2437c44f14f11ed629488328ecf2a942ec8a7b089e2d5a082cc470209) (ReplayFast.packedGroup 6 0x61401f83d704722e9c6c6861f2316014c23488b307ae40dc1729085096a37ca0c2c161030a0f54882418582c2070435b86b5007e014c23488b30b2617f42e180730c3e1adc1eb903705ca478c6f987b109720cc40c245cd956e290c5088a570e0e1732239c71121a105860e088b300a611a47cf85931cc217f4741863709b205842398a27144a28a41fe87e5145511ce3d1847282c3070447b923082b71b34367816102b636c274cc3db0625070635b86b5038200fa172c62123164ad417241c190a6014c47b81c10932167c3048acb19523a6492b8511144a1d6c2108453134626cc76c85351aa93b66183936c838319a445888db11be070413d882c9d7319a431d8e99860e480a6c3c5110a161b3264bcabd0e022aba5e2c48b08812c7645b8ff4940f28a43c68a228f2f1edc00d84d08f1f2b045938aae8c5f34b4515451d945228ac6968a26884b2ddc433825d226507062c984650a3a18a431b4053838220dc3c788b303821094317865f21162dac0298593140e016c5e2829301e6205464b478f884a18bc2c981c10cbe2bc431884f10af22dac5e2813f0de6014c61f85fb21163d6401c8b0712224d243cb8b1d144a361c3c793769b0f29243be8a4e963b2c7455b4bc58c5e164c32f8e99038118be0e088370c5d0ace043831f1e3e0aca53dc71321091e5e2c98eb88c5f281c3178053084a016c0e08ad10f2e18b453d8a1b0c5a016c5e288b31db2361c3be8aac9b0f15746c388649db31df454e4bc58c5a2884514855d10ca1fd451187130aba11fc5e24a7b954a29ec5608b1d08fe2bd43be855d0dfa2f145574765956a29443b28a3c8c5f014c212805b0382164c3348623116218cc64d86310c5e13c4074820b01e600bc579872111c6432c139827711e23b044568e931f3e16f40d080790182088c8134b03a0ea2c0a503ca07038210948ec8f5d1abb19a445888190712238a63fc9471da918be2c986690c5e422c9a4846b081e2ffa503c84f03811e5e0298a24884b4a240e042138f0e3b620e0c213084a164c3cb865f0c622dac0e0884520f6210c96b861d807e0f3c30e49458bf63bda316c7810f0e29e221dcaa918fe29ca212c5930f2e084c32f863116d61094486862d0ae615b427e8ca7108a10ec50381490dea24142fd88991d6d10963cb8213187e25142c9865f0c6213640298a2724d2289438380c5084925163cb8213128a070256cc3a715c125165b580f50b26197c318862d0ae615b427e8845087518b64868b6b0cbe4a4437b85fb128915de15f8d5c84272b64334857700a61e5c02d8667231618ec10992bb121e0b0c5158bf515c5084e56c866900a6084a2bbc0530f2e2b648c586670c5a49941e28181121e0b0c4828843114a15dc370888e8c5b2b6431685b70cd2199c8c5863b0f2e014c0e0818118921db423190cb119b003407b88cc992f432c006462d95b219a48c5866b0c7618b40e04bf795662fdc554462d80a606043cb8c4911661db4842874d0e2a11bc135862d20692b660e08c970b261e5c3188ef515b24b5c2c987970c6618740a491c88c3b243c23a85930c6624144218899140e00fc7cf85bd01d23a0c061861c95b32b642c9879725b12c7653d877d1d012b660e0847500a6060477a8b1d15b1432e38b81b70e953bd60e085930f2e41ec3194e9f8ef61e1c5394cef96e600bc47182770e95326e4858622992f21140e04c2382ba408a5dcc8b916592c7645985931f3e16f49b4860700ee01cc81b8b0895b3308c51548298fd623d2406c8b906251e5e94a81c08ecb29948e18ab68c3b105c96f841a85cf236c46f8cd71de90866458855311bd0706029926480bf03cc5804053908e20f417388b700a61c442c988b3115a086430e81c110a611cc31886390cd6462c02f8c9b210a00ec23192e318da2b64865877488e71c442a48ca70e923ea458442e780a61c4430e81c10b2619a45e9863125ae1d92029c2190c3a070445b859300a6197c61f863109b23b041738905121a33ba029c0530cd218ec41e8473267a2c72128c79914e5014e10c861d0382164c31884d900a620f440682510f2d0b9e2c986310a920b9a128c1c10c3a08642c986311d82014c4298829060e136431988b710a2203450382e7120a248401f80e901e63c9c56c825106d6231458e4ad99e4e2b640064251801610dc27682510eea2bb40174b1d95821e345574aed857e104c101827c85cf164c3198bb90292226c86740538b2618c47608633116e20f431188b1121644ac3178b1d00a600ec01684fd00161c6c21b88ad05ce2bb4249d01b11e628a210cc2190f42124c442c63b0cd24cf45154493843201fc45b88b30b261c44456861d038218c4319805f110a3e7c2de80e90ed63a7c0068c970c0e124c061920e9d3f002c0ce87ff0a3a1d4203fc73d00fd1d962c986331166221407487d8843320f43bb82190c7619a432f8473860e11ca10cc61d0382164c318863309b2086461f88530eca33be4888cb5860e330c95f8cb5167633ba661cac1157a3c5c5574c3f9212188a10cc5930c3a18c426c8777043220361838cc30f8a1c045568a7318562a723b2c8b710a24cbc48242198b2618743188ec10c66070445b862311622034895890b0432181c02980c3163a00ec0168765221a13f474f8ff488eb241c23a449380120b9a0e0c847107a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc62e8a1a836729e44928aac81e74b745444073953e2a044e28a7080bf4124540405380a601cc02f86ad121a367a02fc073106e017a03cc0ed1ce5017e02f807900a618ec234856b00e501e60ef92db00bf077c0298073097e11d40d985b100be243c5e7883d108603cc31d918b058600fc1e78905114222648428127097e32a403c8d8f22320d4c46188c714421f841b5888f1a7e10621a9caaf156e290c3bd923d03a2073c44b858d1e9a18a203cc17308361064197836b00f2480c51387eb0b9903ce03988430c39017e0d981df00a601cc25f859301e619ac8c58353116620ac86590850e2a0034421805f007d0d4e03980f308ea18ec2d88bbc81e716c40398475072606cc0ef8053097e164c3188633077a226444f85451f920d4c421803f01e605244828313061a21c443f833703b6080c80b84b486a7014c2c981df0c6601cc25f85b10c620ef444c85451166034c23a91191456151c49983528a8b17f42df854524be0524482887d107a44422d8c1df0b6201cc02984bf11661db41de874d1d92462c33381b70e2a23322d8c0730b6206cc0ef8593229116ce1268f328b6318ec2b5c475189115162b590c28987006411144bf8f4e0602159c82b2475081e45c83db03ca0b7c18941df8d6e1ad401f81b3908a01ca09fc32d0032077a03cc8c7155d01ce039859300f21ab432f8b6b15e204fc0799060827f01cc03c86ad16d6014c76d8c3f0b26197c578908b109e17e4103803f1eb20a4c006924d027e051c390823f108e1bcc37a8acb0aa212fc48882b31132227c2dd901d09860cdc0d944c3930a070c0ed8a2519c6151a159c0790d5a30fc2c980730cbe2bc47ac80530bf22dac09f86f512220e4c37985511db62b2c0a382930c6213c484591731b123a0c06783310fa249ec151886b1451081e03980790d5a2dac0298edb187e164c32f8af12116213c2fc8c0f0b7e2264741803f1eb205d40b88149028e1bcc42385511596016c24b84d3003202fc0d9cdcd16321f6c7818d0680f3284c0d980530b6211a42a2807900e6081c9ca8d74840f16c402984690a8a01e42c980f3272a18ca0d9c54500f2001c03985930cd2082c4278d7481f31e54507407980a616c4232845b08d201cc2c9854512fe2b2c42680791136226444f88b10b6e16cc4278633007e049c7ac800d0f2e493409f814700b608fc4828921221603e400d8c97130903e665b84b9040d01e602985b10a8a25fc232845b00e6164c07c88851eb200346c4879700520acc03c81b28567164c03980530b62116c442800d1b1203e47ac854512fe188a0d9c4650f2e016c09384691596164c51289ef038628ac9c982b30c7606cc26185c0856744648c18a17142a072c4ee82b3141d06ce0d989f093df446467189ef145527c61118225057e0cca3cbd0af1615188e02d8469159617f48858019040f289451186ff25d903e602985b10a8a25fc232845b00e6164c33486230c66326c07c80f501d2003402d802f15e61c846c488e304e609dc47888ad0342081c1998221204d081e2c98669233218ca07cc5930a8a19a464d86330b6225fc029846508b611a4221807301f203bc103811511c61f844f8879681f300bc6ae80f893e322e4749800c8f2f151c8c689f114c918a65578b99156d16c603985450c52211c334866700a6284c53d85b10f2e00247ae805b109a15ec5a847978c5229ec2d880730a8a211c333866914261e5c02d80530b2632d42bd84cd08ee22cc31d8d76998722e474a4a7b80e6151431488472316330c02d8a7b19bd362645c8e929aef2b2c512875b0dfe2ab46c48aae99bf18a431d86692725330e0398629142619a47ae4cb5807613dc8894bb9887e1d6a3cbcf5d00e518a62c985450c6601cc427862901e635d2314c0530b261514319862900e60ef442788b3113e226c318910709e2422c5788bb9108e2b2c24b8797001a00fc09380e9005e06cc11f81a9192f070c0ed9119116628946718e8113df2ab454e8a4f13de28ec159c2b31da92ee62c985450c6601cc4278af1244118a602985930c6618a4318910700e6422c57885fd1eaa211c02d8b51892e1332573c7b12399284e4278072942344f44ef497f908e01ca442d06100e5151694480738b2601cc32f86ad25b2164c03986ad0cbe18c426c80531db630fc5b585f9181e16fc44c854524be05c465a454580a601cc32f86ad0bf2164c31885bf16d6303c7418545113e3b6c61f80f5060e28ac01f8ced22ed15162b485450de602ec2674547a202298a039c05300e611a4960407380e6014c2a388b3110a0ef247bc1b90441203e3d18711210918862a284371601187e55e8c970f8d151e75c85468c03284c513454780a6164c03986310c6618a426c8cc319be289a25cc32f1aed12d657384b50a8e00ba25ac4ed00190ef62c9897e85cb0f5c5a841c1877a3ed20c2c8a1120905860dc87b1210a1d3438b8715191e09bc407415b87b203d47a1407382c2462c12986690c761adc35a868700e6363c01f827f267a2b04552815b13e901ce0c281610cd2187c31d8053038211a445985930bfa459c2e18073206e478c3bb87b111664cf455e8ab7234a173423b8bb91be600320c2c1610c42199c8c58053038211a44598185078a4794300826b04de22a43a8418582c2462c02981c108d222cc35b86b50b26) (ReplayFast.packedGroup 6 0x1c1c1ff493b909e027a47eca811516211442782e48e6f293454e8737147123268a38b2b155d024642280908fb720ac40e80ef211d1cee01e8da30c6203bc6538b088123214c56a809083bf4bc455b40a7953e1e0455140918c12014c2a2807310a6213c1eb88790b9a02443928581159209fc04f80a7093a077c6858abd1576230c46385bb0ff61ff47bd862d8d2a1726348894883bf027c19c81df15820bcc2b5c8c711863dec3f8919683bf1c1c5ad8bb718be439c0ef449d954a2a8c7b78aa1093a3fac5ac836b04560b3c1b040a780e6014c429884f0b9a2b24304854507ae21e4048872504fe0fac4908905114a0a6c1b0836b093a15ac05345b184c216c22b5c09f21ce1c1c6a08b5b0eb6077c56082f3118d077e2c0826103be174224ecaa515463dbc462409f953e2ad455b906b1565024613f8ca91596024404d809f07d6127455e8abb1f262aaa24ec49d15824604556449d96ee41ac0d98aae813f0f5c01c8921120a229445c829b013e0d841b58ac907ae09fc01c803d0ad6172424e906b14811726873858116b60d744a5902d16b115ae6858abd15762324555409b81362a8a048c091156d151e6ad8b488a5f174c260c2f10ebd0d7634a8f9485cb2a1c5428a8915a61f945f98d2f07fa219c43290e70ca6195412f852f127501ce422807305ca2f4c50c42e590a61734172884500e6213c65485450b02286463a835c85cb1514429884500e6173413f884f07ae0b945328a6114d2299c26087810e0e2edc3928b5b18be439c25a84e584c23132260cacb097d0b961eb890b070e241445282e4897f289451382e196ee288c0d9cc3d0fc6062c43381f504ba1304158409b99522a745508c07036501ce4278a2900a62b2442985cd00e6026c510872504fe28941708a2708eb16043c08707176e317c5ad90e704c21744814854685c3014c56488530b9a16043c088af0e4a151402d827f0e76294c24c870716ee317c5ad90e7038611dc13085d1010215ac1ed88b9007200f40298207062623f445482e12226430488392d71d5a180c266443b86360e741688cb105ee225c046808f0e1a1c3c493897915ba07542aa8f3c8137213c04d40b58b02293c51786ff1b8a02d42c3840185a640b47a6844909c90e4e2c08a9f149a2a743ed86ff0b9e3f6c5ad8e848137289c029885300e618241f58a2514422b2c6548b5b04fe0e4c34a89511376172450b407387ae213c429803d0a8a026c14d8ba7206e01cc200862d0f021e244428a0e88032ad43cc879b14ea22145054073813617344298073144a28a44278a2721ce1c9413f87071a822d6c51082618d2a254456e89ad18b6429c36282611c490d4e6228f3d0fd236c2039c0531592214c2e6858101360f5c20088f1115e213c2e885cf01020d4c5128a2716ee01cc2d88a4080e7014c56485cd10a6160442783d70ba2173c21d90290a8a026c1f5803d080223c414d8ba7206e02044578353144a2b3c13f870716ee01cc2d8888513f61e1479e87e91ee630cc6d8443b88ea2a821a9c039007a23f425f409b8b9a0f5c42783eb10a6014c564827f007200f43048acb1952413c14d8ba706a628943ad8af508ee289c4bf89a311720b7486b831306d2026c9bf80b9016e1edc28f9243140210ea4d1cca9144a2bd45ad897f14521a541f58acf006e25cc50a92a90ea6288c4c2cc3d18ae06c24bfcca9154606cc54e4183a1ce060a2e4cc5f21ce172460988970462369a466d10724510b960e082e51621221645787b1201243722d8c483090a16c468840af950a2a0c3bd80ae868f0db41f98255068d15162a28b1a8bb317642c08c510b4a334486f88c71cca1b34036850b06ee379a43fc36b1c1516ee3278cd118623a6c62686cd0d9e14c42dd480d8b02225c3858e9b151a3132082c64f0b02334476781048fd72b4c3cb8a4a8fb72a7c51c84850906060a3d3c603003643e23cbca5d146a336c18d82d117160bdc0e7808d011e3d3476b476d86da36c22a2c84f0a891ad620a841b236e09ec08d83968ccf28ac8358a2083bf02042c0847520d62adc3838b7708e2070c0ef4471956e11c4521462395b6295230eca830fc630f460c886716ee3cbc12e81f513560ac22e6c053143916ee09580a31d1102460488bf68b6f3a7c53a85a78f262aa22abca2b19324aea2a2c8450a89151e2418581112e0b6416b89231e9a254c4d1808500da316c2d340739592160474d85d124ce01cc9d4808f0a8e11c65ad847116ed151e8148a750aae11f42a387e9129116c62c6889506362b64641456b94a228bc5ad8edc815f2a045438a5d15122a1454187e3187a30645bb8f2f188a219c85989ad055a02ba2a3c55d08fa30a461186d2897f0b7425f88ac8a8b214c56a885300a628742c0868715923a6c6268081144e28948738b770e0e12140e18b29112e285416788b91d3112fe81b90fb062512d60408a6516ee121424181c31652077c518449d9b36290a23ac081153e4e1438384850906225c0e18b29059e203451c439395922b2c1a9ca29053b32a450e8a27144223fc50c8a2514460a743ae8e2b21ce3b5c8148485189a0ab481190b31806022e045892283bf22e465041b39832112460d8a9f16b63ac45938af90abd03ce564927700be1b3470380f306a6445c0ef870103650d4e53c849d1ef1077e3f191168367)) (q (ReplayFast.packedGroup 6 0x1fe0298a250f022184039854510b2150c2a682dd07aa22e43048a811542026c9c287070386387486b831302b60cdc05b80b909aa01fc267449384d609320adc7b102b511d616e83d511721a540ae8c33189a18ec0408137258e0c4c1fa836b1a1100d6513805f006a10ee2e68a2508031c1c8a040af953e4b1452640358a8a00d4057435b8ec60bd4241902c815f28a44838e4517363a3444c914d1fc100d602f8053159202bc5438aa1147e1b9c5598035012312141ad403580a62a1c559878114ce2a84304875321ce00d40e883a518c500d62c0835d15662b744a58981124e40b401a8587101a1c9404840358b022acc6548aab112e161c6e284008063218401a858108ea1e040538a5114ca28f468e82d106363004386870f087600c41178f1f1efa0d440468dd501c511d62c08187144a1c1c8738b5b084a28c4517889705b20b5c49589b71d62304c1178474884b16043838b5b21ce2ddc5db835d03a22ca456e8c4d12de09843f184251879061e54f8707030d00d64308a81150a292c52e8a3515a6060c01a86910f2d122615687e910cd0fc64b78984815f017c05787250b9a28841f88a6514621e045db870721ce2ddc5ad81d1165213921f8c05f10c22b54244424b87e21b520adc24b115e15240ad863b1622310431284432191056e4578b230c6a40dc0ad448980be014c56480af0b9a2884392807303d614b45128a15176e317c8738b7703a216c214ec86710ca3dfc811424b9146228445787b120122c8c319815b891203bc5b940af80a62b24430805f159602bc1258a65097e28c40ad8a628497014c3048a2310c21f8c43382a713460a720f5c86110b102be43080ae82b70744671405f80e6151445b805f1216055648288512695017e41e8a2900be286203dc695189a04ac369405f82b601ec02f83251b7205544ef405f80be289a0aacad703c6484c5a1405f80a62b2403d8711115e056c02f854500e644d401d812707ba07ac50e824b144227e42c0879b055e05547db8869012e286c2d189b50f46383a125c725142e28844fc839f0b02092c3cd8f3d092636c444b8fb70aaa17aa03dc15b00e601ec192853a8c430f7489a453b90a200fc6dc862113bd01ee029805f159201cc3048851007e285c50e853b144e049c03d8a230f1a30645938f17167e15546aa822f1c8d01ee54e878d00f514ee29d8a268c43078c90945eba0521c34130453b944616043808b3f0686225a03dcf7d0e0230f460c8c1b18023ecc03d415b80be20f40298ac90c12056c5448aa314aa29a455d8ea914824ac4168831b18021c34387831905ee3df4046892b1246258c4a98131068e01b449f864d0b49056e567815b1431124e3f482ab10cd0d4e4a38923011a40120adc05f2232056a125c2af0f360e7c19d83f902c60d4a0adca1500a62b2402f815b0a8a01cc41e8851007e1734249853b024e1d540f58a21196216047be824b0876071c4fc453b873a2852249c05f142d07ae38888af0f4a402456680e916e64d3c677415b80be20f4029815b1512295455d8a4103d62ab21adc6911d35056e02f883d02b5092e533839d141a092c70581c70ed907ae2c082d11bd5061e5268c3b1471056e0298755143a288450c8a1711fe289c50a8a070b023ddc21d40f9943a286c92b844f1445017e2a2883d116e01cc02f83d505ba2144482803f01ea40945cb83691af646cc468822b03361c7487785190ea21364513901b0f95017e02f83d900e644d202fc54510a207ac453889d00be03e43d190dd0c4a2c4207cc05f03d6166c2cc88ab0a8a20f4039913501ea43cc0ad836906c60b2c0cd819f0716061c43784c3092503ce07980f9155903ce3cd8f0480bf07ac2cd85991156227445388b70a8a2144482807300a6017c5a3807f007e03d4879836906c6066c468875080bf22dc2a2885103d6166424888ab114e20f40298073007e03d487990ef06d2136427e822b033e14043ba8777145225fc52d812700be0d6c32880f286b70d6c539855d1ee21a4423e853a86b70d6c53b8701165d0d6e2f5847d1ee107ae45b854510a2146c1ad81eb115e414c3d18711110a003422e90be83d70d6c45b854510a2146c41e805300e644d407a8f270c7240945808621115a07ac437c86f145107ae31681ea90df1eac47f88f286b722dc2a28851120a20f4039886f115e414c388803f01ea43cc319863906b610c446788d30ea209ac1b2486f8a8a01cc029803f01ea18cc31d80f381e609461288aad0f2629e2079d27701e62a244378aac81e72b2493b893b01e626ac364901b10c926ae36a855d143525fe54392dd164e2a0a49dca8115d22a7247ec2d106e238fa264ca8b14962a1c52e8a3506e20b4418d937b118a1fc43f9834b09920bda466ca4b149a295c9b88a528c5b0e5488388cd1c7a13322ddca4d14720e7453042518f1a09422adc93315590d6e588925280e72114039410596ea299c8718a3080e7213c03940918d221e04384870b124e023425d826080e7014c2a2807310a6024430488fd127609fc01e90fd0cce28a42c08ac90f02041445c890512420fac2e48aa106b6294c76885bb0ab63b3c31645c98e0e41ac3f28b591a5a472c52641058b0225fc550835b1a16294c51f8ed106ba156c5ba8ecf0b9204124bfd06b16b23b7c5264667957a199c56043ff957a) (q (ReplayFast.packedGroup 6 0x119c5e088f900a631d442388af0e26016c5ff8a1d1022261c3a484671782330c22e8743088622e4853863b1cfa33bc207803f01d2046c45580ad02a60c2c0da922480f7026c039921b00a62b240188545106e026c4238acb0b9a00d402d80e30306125c03d8a2318da22e441b80530efa338c0e18be10626003404b86030312441c1ca84cd143506261ef824f0311060e2c08847016a11dc5dc40e3908e2892056c00d162a330c465820a813700c42a28837006a014c5648073108e016c0568bd3115e1c4c4088bff130e1d24809844319a6117423387df007e049c04d8c410c76103c2cd800d036a409a04dca35150a2b4c3a9809a815b00c42a280ad080a0d5a056c0310a8a20dc4238acb00e6014c564803503061efc4728609015a285205ad08b19121b7a056c581015a0d7405a82d101c629a45328a6301221d4c8738ce303a22ca437f8dc515ba2d2c03440e3815a038c05ac58106ba29445238a4f0122439c67180b515c20b548b4418380a6211c5258a35007e2a145418dd90eb612140c18a5d079e0d5a071c0e3144902b60568a9e81c702440c140b5873a0e9456e894b130202d2056ca4d14c216ec1c982d10636074417a409f85a20bdc046892d015e25940718346813713645648a8114ba2a145258a3506360e741688b8b1cfe0bdc0e8808d0fd63d3434885cb098a1c2421684431bee2a0c316844714dd01fe1ea8b02806b00c4426803507b201ee039803e806b00d443d8030806b00c40398545109a4a9c01f8f5301ea3e3457f80ad001a2c8c7f287dd1f1d00c60188053006a151403f807b179e243c04d81df00a615145e7890f0c1206cc2c0809f0476342c99e423b8b9228a204fc60900a615145e7890f0cce06ca04dc03100f601fc2a28bcf121e0f2c0fd803510f2026c02986090366027c2c081c3093a08ec0f8cabd16f22b0204dc2dd079622e47e890d680f701fc04d80350062014c564860905c217340c0807b144d061e632819903e101ee43083eb030e437c3278f831186231c3f887f3021624f401389bf13762894383809100f6355456e9197045e1f3a170c1b303020b8411d8aa285c306041af8187154106061ff8ab68137014c2a28ac9006a00c403f8a1d078a026c17982e104760604487890511422264451884307e210943ed8748884b0f144878905114618021f8c053194e18e431880ef22050b861e280730a8a0b8455142f380a62b2401a803100fe287404d83c505e60d7e327931285e721842c0849d153d026e1e280730a8a2a9455e8ab701362b04170c90f120a228c421803f01ea423c58084ed0c71026e3c0809a80ff01fc17085cc85cb1f94168858118022314386870f06ea0dcc5f98657015e0ec47d542e1907a288411dc64f267902be49f8c0312560d4c0468f1e806300d42e680310aad01fe01a8a2a806300c445c8053006a01cc2a283d505ba24144908843007e03d465582608063014c01a8609006208ec1af83ff0502160403f8d0b020a294a03fcac905020d7c1ff870700fe28c461d8a4680ff01fc93f8b75145d01fe03f80ae8503292c66d84c884c303d41ec8362847728540298ac9006a00c42e68339047629845358a670c9e15aa11dc60914562884513807f8636193c2c085a506ba437c46390ab11860ddc3f885d9127e009c49e869112ae26ec56e8d55074a33f403f405f81de13a2018c03100a600d402f883d15122a8c5348a4115820bcc52a839d06360dc436385d880bf20f402f407f8b0e1f3c03682811d8d00c6029803515921824430807f04c208ec466876500620ffc53391c3147d09864308781013e2b4a11dc053159200d403f88610c1206cc04f8a2718be2edc04d8485154a29847b781eb9e6e21920d9ca8105ca2a2a04dd06b084a290a03fc03510c224842a288b7120a017c03f8abd14ce28fc8e18a5280ff01fc3048053073613248358a2a80ff2a945268a392386298202fd131006b014c039854500be00d44858bd318ea01fc04d81b317b2226448283cf239106ce65486228137014c0398ac900be151401a8c7517a621840fd8acb00fe00fc29683eb0c12026c513886116ee07ac11d8425203228ec0ec81b2847728d45f6861c83d7061c540409b950a026c528407f92160f141c38905269a226445286e116222e9203dc69500f627142b0403580fe00d402f81eb108628a20f5c54500e62ea442c415b9f02448a03fc05f00fe00d41748053159201cc3048a250f0207ac29682610b9a16040ad8a67148e1c1c5db90e7112e0b6416b892b000a248c4db89ad1d62304c62d822d04762d7c3268c0282b7017c01a807f144a01cc0f585cd144e1824174852d0b021e043838b7721ce285c44b82d905ae056a130c781150229345508a610b021c1c44b82d905ae2ddc873815b924e00144bc89bb182608bc19f83431c16074a04dcab30b022aa45ab8c1905b20b5c224800513763ac203fc05300e600d41ea805f10c2151442c852d159228943c090e700fe0fc452e8a6724ce2edc62f84b5189a026c392815b04c237fc4ff409b8f020b8404d8a6287e3289c0298ac900be00d403988b907aa21842a2807f144a1e0487388590a5a152416e8bb716ee070c86b8313062a02042e68475189a49941f8872502b609846ff89f887e31e045bb88ff14461e140ec90b307e22b7204dc7e303b1) (ReplayFast.packedGroup 6 0x229c44e81830e0e0a945ac418380621ab402d8a5120fe0b4431d8acd16ad060601886ad160218cc20f863b205a2d6483f407380f6058402981cd00be00c435688b7120a0e6c41e921b07d601cc0c08a4080e70fac0c08a5515b60dc4168824f2121017e0e6818302c222fc03d80310d5a014c039803f04c2299c1e28f75120a21e445088a30a92017c31883830c760d84869823d08860822130c073039a01ec0c1803f10a200c435682b5147e05844218abb1d9a2acc55d8053150e07ae3c0831b041607aa02fc0310d5a017a039c26100f605840e6807300621ab4177884314d20f147ba8905114615242ad86310cc23d2c8db86e106c209ac05342ef839a01ec0c1803e84c301ec0b08053039a01cc13080310d5a0ad40c1803f10862a249588ab5148217745ac870706360bc481684830ba60bbc15242f1a1560b8446288c306ee195c49f42e18fe21fcc49f42a58bba1604816835b09060bc42e9423b80621ab436c407384c200c4356818306721b0c029803f054a01cc1e289051146152411d40738fca218445f807314ca2fcc696820b1fd6043c12c8f90854b060c13082a5007d0ad645c83d512090a961f5818317e618ec01886ad0a92150c44586f10bfe498a130c183226907360e68a268477348c5f941cd839a08ea127c7c3069107360b081cd006224440c04217a11a331443241cd839a289a105c7fb1f3507ae85585dd0b0224fc019902d1126120c29741cd82c2082c0e6852d0062244448680530d8618240f5821714d229943f287070f021d6c2418bf31a5a0ff47f586590cae138412c8e04842f00c44868217145108ee018890d1451085e0b087e500a600c4361890d12220734296820b03d61ab43048ecd118a0dac1bc8bf30c76195c8758b0d11f20d84115842a83d72a145448a5d15a61f945db81ea841721440e641df917e4c1a0e6c16100f600fc5138031121a28a407a80310d5a34b45f9836b0c760984455863282c302d40b08a2a80bf3d2c318805f0c65060e01886ad07b203d47b2908f11461984319416182c201ec01886ad030607348e484a8839b058403d803f00621ab40e089050cc61524318929f113a0d5461b418382c201ec89a416180621ab40e089050cc645540a48f3b113a2cc49ab40ad80621ab40e082a1120901ee01886ad0306073403d8845145102462c0870716b20b44524878708fe130425d407b815a0244029885304fe01ec5438a53147e2acc16885dd0b021e0440688971d9e0624385894f013608d41d890f680f7060c01886ad0d86214c05688bf00a60244430807b079a24144518a250fca00c43568bf3223a0ff2048c18300621ab41eb8905114a211404880ad80621ab40c18853015a05840e68ab700a60ffa0e6c03d042d058601886ad108a214c25440ad830600c435683d710a6241445088991146229445c81c1255e07cc55e803110a62adc3838a43108a2b040298a8b04fe1b0c9348781176e1d6c2428161060e02b4557927d0f1e219c1f58c1b04ba157c15889911385058601886ad007a146c1eb8daf0f62003439d909508ba05820e0c8a3113200c4356866319a906ce52591c31469060e0188909122224340c18a2b1452289c0c0c7e511e901ee03981810eca01ec5188a2f19e6424203dc58100f62aec52991c314cd01ee3838b590c462edc16887e50f0201ec523418380a600c4361890d122224244298073016a289c0c18091818a02420c1c2cf1c8102d60188909145502b66548abd156e29ac5608aaf0f1e18a460390e716b60c6c60d84710abe26f44e0902d1e71029e44c88a11f3100ce2c085dd18021c2438580af00660ad2048c0310d5a2314461863b06d6070203dcb5b03d501ce5458a87150a29745698a890fca2edc43284951e6d019e0b98b32806b22e435b8cac806300c4426805300f600d401880730a8a024405388b9108e02b441b8a1d00b61c4c5128a2b1442285c01f8ac90c9e160479485a51452227c56a8e69196e277c4e4806721ce3f62056c54500e600c405680a780a62b24018803500f628ac03988470306289441b80a7142e285441b8ad50b020d7405a8a28814f293451c803f014e2a8c093809b03133b3c9a28e6883072a045458a4b146a00fc5428127106e2b4c54480b59daa026e168875321ce273c1a9892303a20ebc04682fc812301ec01a803100a601cc2a2809b1172211c0c4883715962b248a381b300b6439c2c0818303be024405a864f21be3b4446388c306e600fc289893d1806049c56e8a230dfe338c0e69258816b2b24565803f155e18a43b38ce308ee070c05a878b18da32dc3d341df8b022a9454e803f15461bfc0938ecf18c2424c44b8b5b0cb20b646354183830629320d9ca811516292c01f8a8315123b440938ce31c563b3c3fa89d721660a947a041898a8a01cc018809b015b22e403d921b1f62241204dc09b00a601ec0188073006a20dc5648acb228e02b42c087370122060c0c4803f0c9e437c4638ed1024e230c1b98513127a2b740d98aad147630841688eef03a2439c77982fc83671bfc6308ada8313014c01a807b1191060e52b8a4f1f262952056c07300a6292c51a803f150a2a0c16881270ef61bfc44b875d0b1a07440e78f4d0eb5026e423803080f700c442680310a8a00d402980730136211c02d807b115e1c4c40889870e92)))) (q (q (ReplayFast.packedGroup 6 0x17fc25c44cb8dee1bd42ba8604899328544fc81cb1971131648b8b65082d13062df889d0b8d12fe2868ca2897b09a416444b58bf23982254cc550b9637ea1b8c5ff00320dc224ec5fb06a912565c082ed1fd10f6e1ed862088eb1f043094095a3160252238c32f16fd10ee2f186ce8863160c34e85da885b04145b986790716237a215c71310223c4c3a484258a4a2f02207c5bd0b82149c56344019bf210e43ba435b91620d6a1ffc65707e31fc446143df8022129a18ec8e70a721d8200ac1cb063a1e243ae889305f20bd409b87090ec23b146428087011a3d3449180151d550f5e45b83b18f4a1c443ba42cb84ea0b2a0d9c1b302090ebe30c850911850e762c4869d1b76173c21484e2872b2bcc47143938c7a3e0a1b8c5750f66135217ecb530f02162423f82fd190106ce58781b286bf0be417d82d505a63d9a1aec67321690d6e4f2867304f6402a1abc56f1b290d5645886730b810d4e2ba84ce868f206c617431b8bf219cc73042fd96521d82179c5fb05490bc63388d0480d701ac2d242ef8036135a172c4dd0f890b8e64781230e3e1d44292843125de00ba163c79520ed0a964598e5c8003160c7dd88c30b46099c08585131262009c4ac89ad13a60a940368001008e428a152c5830b46144c227880300da011c02288970f82377a149c53709c50a062c08a8084d73acc01881f484c30e6c1b0824f9c86364c58b423b97164ce417d42098ae60b1a0fac58119d107ae535864714b907867a190ff06c50736339821883830b8c63841bf8fee42e20d9c8df103219da0c3c1991bf1060e3218f5e83032d3c43390b304ba07d47a0416195062a4431e8a9c82532264471410591ba236c1c4867681c710dc3ff40db829e02ba06acad707922d12053c48b08ba134203dc8af005e2dcc5d1406780320cbc05382c5246a319401f817300ce00a413c826b04ee06e4576841d11f605342fe80c700fa45d43b9887d09a1019e00c82c5065e48d463281dd01aa05cc01781bf00f61d0c245845d09a221f4033841d029a047c063407b865e01c403d40d5805a15c40df84670ee6134205ac32f0032061c11340af8d7600c435f40ad82f2357a031c03100c5029e0f082b9044d026e54b8c731545024e31e805b8d12016a03fc03d00720ae41138b95082501ee04981731a1901a638887a30e91016e2ee8cbb19221b342218b1e80a7236c29186fa8093150c2a786f8806b16247d34033922640e2018c05b109a016c0348049006620dc01886ad00f6213c01a884700a62a2455a8a41007e3d640b883cf02ee295445182d10526026c39f80a71fba2ab2019c05b00d2012401a80ad108e01fc0298837151229a455a8a5500662902056c05b00d202b204dc27504f61062024c05b00d2211c01a80ad109e01242e6803f144a1e0409385dd0312026c50a404980621ab43048053108e01fc03d80350092213c05a88a3015a292c9558a51145e1e0401f8127079e05dc149825321ce1d4c8d080af062a4a6c15f841a815f177404f8c03015e0b5449140b58c12014c018884700fe01ec01a8049109e0412056c07b145500d6427803480ff3d5403dc0310d5a07040568905007e00c4331915501aa3cea034c05b109a00c44868a290062244450c803100b601ec427890900fe22e450b80b501c61e042e68069059e224c16b80db062a00fc1ee8c0d0615036e1b882e90f7e4244767820b21561e046058b5b127e250c601897b1312251c1d0858480d317341b880310f7e1b0c472860921563b3c2c085dd00d2062204fcf7f02c2219203fc0310d5a213c03f407b80a600c44848911121a016c7aa807b013e29545608a89156a290453480339d520b4418d937b16ea39e432b8032813f00c448889091eaa014c30480498f7e1b0c472809f009228c45178a3d146a10342ee83711d9e0624855911900d3272c4a7895f112e1c2438589231c6604c472f80db097901260248a4714ba29942c085dd05a2225c767818904161c243858923011a3f6c0349005030101260d9804905a2060a024c31b039a0dc41ce8ecf196230749bd8349069606440248128839b06cc0c1c07314a1027e5218ab718b229ac5458a570f0216041ce831b05a23df481882f703a2073c047808d1e9a3a6c850908d21ce027c0b0c51318d101ee423805a80e73b340f5405f931208ca02dc05f00621ab402d88510a5a0584029807b150e294c559807303de28fc42182d10b022aec44b81891d9e082c384870b124602347ed806903031d6477782fc80f7017c02d807310a228942e6870700621ab40f7914080e7017c0e6805b02c2210c039863b125d01ce2a18549007600c4356929f09961bda02dca2700be016c03d81cd00e502460dc8b4880e700d421d405b80f6073402d803500a600c403d88b700e6058441e805f012204160b8803e812317745238a6914622b3c1724073807e05c452e405b82c2017c0e6807b00e6016c01ac035007d016e02980310d5a22fc1f5885900b618241408581030224144508899114602445178a3d07d600c43568933020a424451d863b0fc21d249d386308123228c2c080310d5a016c49981830e0e02445ac823b0aea0b443f08b07111e293c05382711e95060e1f580310d5a294468e88fc8303014c45f83eb0c120a041cd8f5b0302100451e41818b020fac18d82f10302) (q (ReplayFast.packedGroup 6 0x23a240ccfa31c922522406c0d5213100060008fb890073dec8cb47c392124c844278d148f2f1c6c38e80508133026400693228f1717ec2e082a52325127e24d849f0b451afe2ee880c830300940c042fd8bce0bf235dc0310f2d189637f86248d671e3459346a980161e2a172c70705c917ae2f98bae8b3303c487940338ce600ca21ac5990869165e16e85ea854b165415240e5a42a31b203ec59500f90036072800c80e301c4006406180c2003202bc057001901f62cb800c80bb0174006404180820032004c00900f903f600480fc81f7002407d409d80120272003c00701f519d65028647140507ae0f58a5e8b3718f461245418b06191428585a289d3161425a44bb9222213c35d441180ee19d423484c0848b0b64493408f811e313209cca990d122a92088cb0d176903de0be854081db1f0c50a40d7954a29ac0b289f48163039c57f409fa0c6027204ac9e9274217445fc808713cd01e65168bc3142901d60188811101201d407b8a29145a28ac5108a1711ce1a5c77585c680eb20547a5809f10223d5c07b859b00621f8404a800d01da01d45b58f010d0e1b748288078812b20547a5809f0b263a7406b803f1eae03dc0588edb11661acc0318031012a067409c40959eae20547a5809f0b263a7408880d7007e22cc38988ad0b7e025209cc01d05be04e45e383330572478209cc2df059e28945168411142a00544fe40d79e96035a088c7d709d2470204fc0310162204440486c301ee18247ab80ff0fc21afc12287e1101220447ab80ff006203dc05881110d7e1b0c30485dd013e29645628ab904163b3c0c48781127a272c4df8803211a1aa409c84bb1da5200e74d89c5090a3b4a04fce57013e294455b8eeb04163b3c40c409f8bba160472b878111d2239c04f886510ce04ec1458947129626f4601897b0abe0aac642847f0e1a074a088c0311022202407b8f5701fe1f8408886bf95822b0c5448a55118a230c1b986570d7d04460588111150a02c44088ab701ee29447ab80ff04163b3c4014819929237bc666480380622ae435fc8e711d21a946f741118162204440486c301ee18247ab80ff0fc20444122ca4b15162b4c43288c31d9e491a088c031102203dc7ab80ff0fc2044452b8a590f02239c462820b10ce1d84474825f20963cb2088c031145a23a401887e110221b0c0888f5701fe0ed43c088e704163b3c796876082232b143c0886511ce42343b088e91dd60edc4a385dd1efe11fc7764095848a00c405880631022202440a8f4b01ee3d5c3f087131132228c45e81e503521d1c51587d105420a5404a86310c6e28745148687022a04442ee88f5144a10647e5878111ce1b6c00d8f451dad16fe0da932c882328544fc8411144902c64258849016200fa2cdc593116613e423180948a533be450e40f7806228b407b85291eae03bc40a8f4b0b7e1a1c2cd45bf8b7e4b2a294c52901ee3d5c3f088c501de0dac2dd80310fc2200c0a88c6f1fbe1afa401c36b0fc20d941b187d7115631bc31b45bfa40a2bfa2cdc4f90fae2c345c183688a53204451540f79eae03bc07b85bb10220dac3f08b3481ef3d5c07785bf161a205440892c901ee003464781210b36396a07bd2c9162a13dc31c811701ee00bc80a800c897b117488a43c182fe17fc3794269912a404202cc3bf1f0e26a41c383c1082a105c6a984bd04d200bc294889b11322dec2f28059001a093466e88171f1e220a294c387174a14a446e45a19122230c2d0872c8a5314a420b8415023a09d401747eb80ca3da23eec107021e10ea358c6f50df61ac42bc47db91be19f471447d382a2433a3e4c1630da51f0e50c83a914591f0608f87c88f4f46bc664882720791e5e16e83d5056a153c0fd88591cb20a6c79983690716016407d478f94322efc516474394521d0c511478b8e2e48aa3c2ca851fd62a1a3bcc4dd23551d96421921b0ec91db65f58673203e0d523b3c84319ea1d964228d131fc11d8e7298a228ebf0f3c20c41a5822e40841b181a50499026604c800c884b109478947439436301c50e45378a6e08cc4c48995006e1a8c6ab473f82fe246420e473b8f5a3ef239bc8450d7517262948c8f0b910b2645c8c75196e1a42147c2dd08260a3c1348360851f0b74164828f06c11c6615e92368d7722e45e781710d751c3e2ff86fa8e1b1c2c44b81930ebd1b9e64389fc8dc332fc1f286f3007615e236fc39f07420db48fa46d98e324172363c91711c11aee358803e8d2736f434986b7806228b2356c71118f91a6633b900a8d2b209c33b46918a9e02ba333cce123ba05345e54651865a4832327c00b0e3a37e2037c0a90156010c037464da1d21dd46fc92e31f99035e06b8e8a8c6722c481f462d9872153442d4629915e39ea312c77922a62192311c8a70c4315243ef461d8b9e174c3448d908c030ca45bd45eb87a23eba2edc077024617020c0c7790ff206022eccfad06c50f9e1cd8d7c82930d9c1b0814907cd17363e98f6a8b97271450d45c986c61b8408b802e8b8f1a6463f45bf8b322da22ddc2491c6d16c648c8baa8b0f1c2470b45858b2e1654006889d114e15c62348ae68ad745c48f7455b82821bca2abc3c306c11516874885a8a7728dc31e8a388a731ea416282208a5f0e6c28dc8c3231d144e29385c489d303a431b44e5a36e0f0c20c44e182fe) (ReplayFast.packedGroup 6 0x61c3a549eda1aa1712363cb650d8d27ae4f5868913d905060a0830c90fb1a1c31a8a9a8a9705442a542df85be21f229fc46909a6135c29f90831e9e478a164c8ab12160f2c5e782c91b2e26d2551d1b315dd2a761ea9109172d233e4678eb515e50b3626085c319920b3403e4a978e362f1254ac8bb00fa079c2004a93914601f4327c1dd0c9d2a463a88eaf0e992a366488aa495171c4c4ba87509513251c77645a98f5a398a283c7990bd6308c61443fd8b5228b2141c78105064234473428391ce1e0414188e902762b741fe8feb118a230c08782590a0e24f2141c86705062dda540d04b10cd29fe01e832911fa2ec253dc58521c929ce16e8a73007d29e608789c694ef2f7c4624a7387a635ea538c00b0072164c8c5824d1d1617147b584ed2366047c8db83988b33414c088859894d31fcc3f88c0294cf186c30b858f0c8624fa521c90b078a290a4f7cd310ba524ce2c48a1e925b349c54247578cf633245b28e128e631d5c899873091e346dc20a48cb82a21bd243ec30f10fa0c2a401c6110615133654b864715110d262ee880282030d241a881010261030622e87150f46122c5f284cd018213422edc17f1265172e5ef8cea8afb1e6461544b18bf624241ad867313ca22c42de85db0aa60e42257c8b1237d116638b871513dd05861698fc480b70f641b0824106c6039c0178d0301e21c7c5318d4f00622bcc9a6890911e2016c31d8cc9119622b42bf836301a605845408bad14fd05861b180d31442287c3448f0c80b70f6468180f10e3e039c579934d121220dc4238031007639f44718aef1596227422c852b088215f423b84af096228943ad86ff15222a0c54e816100b5116656580310886116456481f5125a33fc2d185cb15262a7a2e5c5cb14cb1a4c5104a638492090407880e709de00ba530c039007627140a4417382e644bc25c440b8816089c11481dd2311297e45b89aa94bb1e044324a5b97f6231252bc56d0a9e1bc2338c6711e21294e457903e8803229c2004425921222bc2128068949f15d44228d1312c60b14421803f02ee1d7c64786f69357243442288431355292e2c28e60948f0b1452345b192c616c44108b64948f0cbc8784a43870e229444c8ba50b93172446e40eb81d600ba520c8a3113217ec8f480770ad528fe4528899122e0e1c08285c911bd280e1858a030625103e137840e947b1ebc5ce480d81ca203234acc6d08b61a5251dc2dd234528de22d85bc8563412c1584631a31618c2518c2bf005d28be01791711719284e459882b103e37f2507c0c7019617fc00f4a0d82fe1cfc505cd6b0a9e323c7fb4a05952e3eec54449af8f0e350239bc90d0e6d1f4e2a787d28a0b245c6f24427884e184c74d85051ba614d422a89af090d280e1968fc893af0b743328f4b2112090431384f713ae0da2048d18b0cd60242500c01d0aed27fe2aa868b0d99108e21184e28c633a2c057863093f71d24842882e93e3121c4d784528b371a3c2cd442b8e0a41021cfc8af10222d7421586291e260b8c3d88bd6851b0a9c7e1839f045e0a32498c93123521f6a498c8db161e237a46cc931127e2594495842311b1040e45d8de302060c32083c107021602aa4f7d1930b8527a613b811f005d279e54a8647150d27762b7846709ad272e3898bff102225d43a48c9d08ce117401e90131395275e2cb8ff293a706dc01749cf8b2a17042de807715e646c24e5c7df0a9213ea4e4cdab10b9271659e8360936f00f401c86c0810b02140418ade9347287c4ef8035142920160428ff08f072e045614695913e22ac2de45f58f562f9a1afc3cb065605fc43d841704e63e120f0ce8303c10c6645788df0d2a237218bc69b0d3e252a17dc78310090aa65868472814717d43448c73014610ea0e5c9f9038e289450a89df14320c5c4d18a19039617a404385890ba60d041af41c793be285450c831713f2268c4db8a2b0bd2021c2c48f97006a0d048028fe90d0e288451688b7038e0e6c4828847121a289c8fc8a28838f0c640438b2105f64dec1548893038e211c01b8add144e262449e87791e7e1fc43e649b79346277c50c8a150632285c4db89c1945a03b45c049b7916e00d4510890910a2214c4d5cd131a4a00fa4d1ca1f00621e3a4cac0ed11d12646472878f8f1e28524c5c67305cd26160308c2c92ff2f942bc47dd94ee34b453c45e385ba429472c447b9c0219321a0c5890d3e02142e840018c8e0002095c47b11d503368c980cc81c31a2432088c704ce178c2c485d10fba10ec44b86150256012c601834101c1258e48c82c5111315d4444488182ee2464440857309c9169e74f85a692af35ac42f4953858645c249dc2d318f524ce2ff902e925f1a9c856492d9bba314a47ec3c7263123d6161802e8d1b1a3462a48d391a6051c00348d3a2b2051c07d475f82ee1d7a466c6cd0d9e143c4c5435d92260d72464d0f5061505ae7eb816a8d471a8c806447182fe2464238488b8abe21b2442c89f1136078c84c832921e9220e2c291e290fb053467b41bb833206ea3acc8930eb20be243dc17f0656106a43ccb7317811f0e45c87c290df131c6e1486983c622ec07283129063115468c85608b630b142ba87b3111e202c40d8823173620c42d8817d0a9e36dc59c84188ecf22e43b3406b8cb201aa42cc65725f6429a1ffc3ff1fc6))) (q (ReplayFast.packedGroup 6 0x1e8c38881bb23c617f4234819d1d9222cc407800d1b7e29ec741857117b6122c5e2908705660bc41028ccb0a920d941eb8ae4812302440ce84690ae21e8c3888ec91166203c0068dbf14f601540dd88ad116e22ec8224091833a11a42b887a30e223b24459880f001a36fc53d809100ab039402a409f882e083c20c40918f461c440dd91e30bfa11a40ce8ec91166203c0068dbf14f63a0c91787e1115a22dc45d8091005e2c2403d8da510fa0542048c19d0f461c4476488b308d2203c0068dbf14f615c40dd922f17b63ea4178935b0232237c159891f042a0844209400d833a1e8c38881bb245e3b243f0881b10560bc400688a5116e22ec04f80911536045c1b18151942e362c7e74117822e044c53d4091813e1e8c3888ec9001a22dc0dd922f23c622ec452819d10560bc423485710bfa22cc4078091077a29ec35e935b0232093421a8a7102a2098416288710831054688c8a1513be2844590409f8f461c44764881b001a22dc45d88a51056215c0ce857108d206ec8f185fd1166203c5ed87e10736146c53d935b178a027c5e584ff02a20ef204fc3e909ea0b22006c7a30e223b240ce882b0376478c234881b10ae15c42fe922f1166203c3f088ad07c203945e5848d0916038c04f935b001a18c453d863b023a20f435c852f02a50f860ce87a3116611a45ed87111d920ec44398d6485e3047c6478a7a833b06ec917819d107a3952164c2c90b8a323c7a442c99d0627a41b341c78d0e2a6c8c583bc833b1e8c38881bb23c617f400d88b308d2203c5ed8ec90566071c5b98cc90b8a4d6c0ce8b1d037648bc72a42b3837648bc23487a30e223b240538bc50a7a3a420e3c7a30e2206ec8f185fd003622cc234880f17b63b24706819d038e36fc7d489ec838f1e8c38881bb245e11a476488b3109222b4748877109a106ee4598469101e1e8c3888ec9038e0b240dd84c11b7e211c17841bb916617e43d1871108d22f6c2c288a3101e06ec3ba82b30bfa175c23b85930afe0f8430e8a3887c3164c2bf85cf0ba6021c4f542c9838e22cc234880f05910ace0e388b308d2203c15982c9907a0b2426082f1a2e23952164c5f91ca90ace45588c9038e228c3d187110b0a22cc234880f17b606ec3ba847707c2164c03e8ec90fc20acc00d82f10bf20cdc47e831319ee00e42d68811059218b22d6cd8b151a2a62178c8b308d2203c3d18711059a13048b88aac8567071c4598469101e1e8c3888ec90bfa13048b88dbf108e3a9c75e41c7914616144598469101e1e8c5ed81bb07c222ac3888ec90b5a0acc0e382f100ee4e047ab861115c90bc645587a30e223b242c288a3116611a44078bdb037616b415981c711921dd423b83e10afe0cdc47e83130102174c177c5e913bd0ace234882b10e601dc17741c78b5a161423487a30e223b241598ae7104a006c7b089cd038d0ace3d185930e223b243f089b9116611a4407858511461e8c5ed8f850b5a164c03e87111d920acc58382f110263d5c4f4807702320cd420981c685e316b44518585116611a440787a317b606ec1f0859300fa1c44764885b1f5227ec4db90d513ba02ec1784b078f4622cc23487111d921f8442388531f5227ec86a8be509ae02ec4dc8d1305e126e66c58a2a856716b42c288b308d2203c3d18bdb03760f8403e87111d921f8486782a1160e135c00d8ae700ee0acc7ab885b079e0f644dc4b078fc215444398a2923a227e228dc63b0cd6146a464c7a30e2222ec46488b308d2203c3d18bdb03c606ea182c30521e92c0e3ef93870a92413a2b8c8b30e2e15c2580c1b50f4a448257cc8b10729156e0a7855a95e301f42de85c108ca4daa23ac6410c26136c23a47c5912e0b643e2496990a6344a10ec21d17d511d63208ceb08ea0382460c2a50b8216f48c9807708d61c5c67742718bfa09c2299c691179d08768d4821c897f07441d282f4825b0fcc09683f8814b0c8c3cd82af014a0fcc4608c44814b0c8c1578af10f3612fc6958ea31e7a311449e88c112d20fe40968169014a26fc790853305162bb42af40a586460abc3cd8af1188a23041fc812d097e3a8c49e89691a5605a40508c031e7a07d495985cf0ba214c405289470516313a578c379250d12fe3fd84be95db0c9c71a4ae9913226aa21dc6890875139616184e48f5b1eb423485f90aea2b6c26b81b900352b9e5b9807705992b6e3d684690bf215d48b88a4b05dd0336066813f007d191626d86450c25221e1978d6c8d030b1489445c38826221c20b41e183c2170434085c295b306e473146818a4a1a0408b8b2487e3194c1f842f780860bda104c02d04110b6e0ba8097019d036606c82da8f8b225c3e287c705ae137c26d822d15f92b4e228864518812b360cc81ec958300e41ec8d7a919f045446945878b0e320a2b2c7e1145228842be8a1a88b322c446740ad80ee02b21abc32901ca078c903405391a222c4339811f04f600bc02985230a4e16f42ca807d21aa1bc40a2811f005e02ec1ab8b431b510b3645982cc84e311a491d88a704e10ace38b82b2815b0cbc056427191661162066c019065a159401790ed08b6089c0ed93110199089e1128271044d1596232856509ad2af66d980db015e05140674aada10a1d2426b8aad17ca20ba556c74909ae134c4098e9693b7276c7924aab807a00e405741878e22) (q (ReplayFast.packedGroup 6 0xa5c126802d006222cc44e889b145600ec69d83d909fe0ad43b984410886078448881eb267907865479340814b0b741ea88b901360c4c052819f052e0d646bd40a591720b741ea809b061a0c4c0f080a507ae26d40f181e9042a00fc1ec8b6308120ad21ebc0a503c20b741ea88b901360c4c0fd8b630c02477c10a85e2814b026c05283d711720b741ea876b06250f5e04d81e105ba0f5445c80a520fa0c4c01881fb034a3fba052c1e105ba0f541b4811506d622e404d8313038628ac05281e30c020e641eb82610fba0f8455d89af15690f8669687990c562aca1ebc031118e281469689e6814b078416e83d51172026c1898215014a07ec82740a585ba0f5445c809b062608540f0836b061a28ac01889b50e2207a44ed874b007e22cc1ec82b50812029210ac3d505ba00c401d803d034a21440f641e185ba0f541b4811506d6026c515882b03c222e416e83d50626085414f8242842b22e44d582dd07aa0da418980310e2e06640d2814b1fa61d2c4598214848720f40f641e1822a20ac45c89ab06d60b741ea830d062600c4196860103b60e6410a807d1166098430381e0842b00c48f6409b87aa0b74018809b042a0d8204dc09b07aa0b74018829b0445029646380a5140907ae26680a58cea02940f542239af6093401488d281370f5416e80310272090c04d4139a48a069204dc22b0136344c0f7823d05ba00c41ea857121ae088c04b80b3017204e401f4223917208ac04d89ab1a2607bc4d0819b047a088c0fd8cf684470b7401883d50ae2435c19b800b1172479c42883d70f4a2a7424882230af612cc25b855a816f289c0188a1f267a191c26687e50f09026e16e83d5006215c486b8a2b07c20ad405b80810062287c63b8c731542149430587cf0f961c1c3f28a9f107a026a292c0810062231c5f9836b01362e5c4218147007d02de2eb8d8f15922b4419580b7001a14fc43b892087c30204159c6870062287c6bf8c7683e30f5416e88b90626070c827884310a207c455b41a586c20f841b441398a8615ec0d28007172d0476037833681af22e4159406f83e621844fa8a6b064a17a40188a1f0b12047455280d702723144321863f0c7a331c369883d156e2fe42b089bf1386255449c801700dd04769b7890d07ba22e47c540cd80321ecc19680310aea17fc68982db0df21bc426b811d0a4a033434140d9809a137c26d80d88c5b17f429f45c78d2e171a30ec031143d185e0b18c228bef299c31f86168927066c24945cd9c6208ca2d9c01f1ec5150e2a785430de516b601481150b6515ee09183988ae3067c10a8d088a7b33ac510453b85ba1b62297c03b007229ca154ccc90551147e45889308293346c3ef81490a92271228dc6cd0b9e14c446642f7808e0bda100c79b0401145e215844924b10876483821c89eb1d642e9405b913e016c58244c59b62372a0aac90b10a622dc0aa44c3922a0e1c1e28a431fc21a446a78db710ea345a258c3871216290c838869102961732233c90b115e20445ae8b651662119c54544ad915e242c3ab848d915e242c90f44738fe61a1221ac7f31d95092e2f9855d0496392a1f0c115000d0f660a58ac0879f22cc23943bd92960b6449543b197be4242199cae9207d0bc672b847f15ea4c3c3b042cb928e3f9c25342c98bee2f42159cfc724790aa603e8a3715e109863d88ad8849f0864260423b85ba271410ac8cf06d107d62bf84b103e9084648883cf03f6351c774420f86560b740814205805a00ac2fd917111661bcc28b856b209a01f2101c9191a9a1b1a0ddc2c5147906763c48dff0e0e2d6c64f88e911ce04ec4ce40eb848e0904531803f09d613d40754189922e2d94262841502fa28c20b4c8b710a605c489a41519dd6251c0c441438dfe2d6c40c40cd8bfa1ecc0664119858a1cfa08bd0b305a60bd2088c7b10e26220a064c8cf06c1031e48488b90f861aec060c96912090246010816880af395c4a388591805015638888b70f461f4c5c983d9079e050c47c82a1107a0e6c02a8057066602440e183b123e212dc25986f88123278411d8a1480af00c44d18a2080ab1e8c3888b9307b20f3c0a1814d10a220f41cd8057012201548a680c680ab22dc00c83d90e22030c58080552509024645b883d0f461c445c983cf00621f4c47c814d02860064060800d159223941358851054223ec28f80910ee6130c165914d0e95030600687a30e2239b42ff89dd0192048443c868280af0064018800d0f4622742ce80c700ae10cc21c80a701823c742ff857a818f2394006826b116e2b3c00c911900621e8c06380c90bae17fc0488bdb088612b41eb81c305ea28d429d90a68123080c1d8847714ca173a006c7a30e223b243f0819d0ae200344088f57022e4d6c53d80910736211c28d4091822e02443d187111d9206740068f5705e22024409881108d206ec91788b317b61f8408c891b0221045e3d187111d9200340dd84690fa22f12088c1170ae222cc9ad8a7b023a146c04f824f208e044208cc847001902460ce81bb0e2222cc45d80e5115900360ce857108d21e8c38881bb23c617f4459880f1d921f840068dbf14f63a0c048811926b62c3403d815116ce0d8a0a8c7a30e2206ec8f18469033a22cc4078ec9001a36fc53d857102324d6c0488b09245e0aa451685fd1d0621f45c141198122) (ReplayFast.packedGroup 6 0xb0227fc8b11181133634f88048987246450640f79162273a015c02b01ed01ae2f8806a897b31b433344b792261db2259c8af19dd12463088e5888bb17e4517442d8f5e151a0fac50b106100c601881f4864f160c32243058f3e2bb2181c30306090b2619382c8813331b404c44119172200a200c42113e10f9e3cf8f0887c3155c530435f92220d7a02cc2dd00b10f76457898687b322cc2b540678f56019a1e3c3c7224d0aa645882a880ab0f6c02a43d78666130a107c8fd041d031e19980c6815b17f405643578f560d5a1d7c8a308010da64878a4e86bb0b744e2434791622d52183c9110ebd0bce2fe8410856f1e8c25e42b38e2e16fa14bc8b10fb5093645787a68493245c2d8423b8f623a3a053c7a3014d089e2ca82f2844700b415b4215915e31e2075c24901d507ee457834683e312642d341ef91620d720f5c837145907a6457842c82db117478e40cd80321eac06640e18c6a287a03aca651d7a05b450d8db9159e0c5403a8a2501ca0f6c6704075806224cc56788b91b7205b450d807514ca35fc18a87550ba2020418782cf01c22d64513416d80ea28842f98acf062a29940b68a25034f36e45678315034e1744040830923ba0b741ed83fc834f36e45678315126600c451683fd07ce23aa0b6c5d501020c248b7839b12662e1c35b4075944229946dc8acf0386078c512807514361e1c23f816c80eb299475e80311266287c56788b91b72078c50c832513be01d456a8019144a070c5108d7f062a2ddc6398a270102038418683dd1d4217f450e863d1f061fac21d40e18062227c16782dd01c228ac44b843f0f62272a09fc639143d01d65678db90f6604fc00c8315034e01d416d8b411acd01d618a8acf1b7201d40d38e550f6604fc00c88b90eca2af45d441a79b7200643d985ff0bfa288450e81a7145a00c40498a1e834f17fc72640fd94ca0ff203ac063106e28b47268acf1b721ecc09f8074819b078c07285f5044e3f54670407580ea018c5158a19064a277c5678315006222e450f8b0507ba025c6eb830d113e22ac16e8c6d142e03f4014811323d2388450e4075959e28640318a2d11d2239c6438d5907361a1c50b8a1f20ea00fc8cf84f720d201d44eb904d2591018e0668063143e28845158acf034e07866458a2c834f01bc07040cd819a018e5138a2b144a00c403181a71459033650c8a2b144a36e45678a1f1ab228b40378ce70199076e50e82711435033619289df1ab228b451389af143614743d9813f121a03320d3ca29018a0a0a031ca2714320c944ef8a251b7200c45168e4d00c6068e4d78a1a80c7018c00c8d670aea17fc2a69058833f1e043ae419b8c26186409a9124823b047451541398bc2286a08ec641144103ce51580e18062287c6738b611441035e3d980190bfe4162064c5e708fe27ba052d119182d02569ac809480df28ac0a38061014a0c1c06b806100620b741ea806f028e032409c822b0ae2435c052830701c2435c19688b905ba33b454e40e1866e069404b91e681af00c450f853d016f344c0f740a580c2029445c89ab0062068c50f40a5908a01bc45c89ab01020f5416e8031019215c486b82b3056a210c487803f012e0472037c061117200c450f806f1356068c515406f814a0b741ea88b9062607a44da8d7b03c601bc44e889b00c200c418380f3016e0ad43b98851007e03c406b89111ae24afc1b58f33049a00b427f8441088644ec51140d780c20c1c01889b8816f018405282dd07aa22e418981e9060e00c450f8d1301c1029645c82dd07aa0c4c0e180610062287c052819f03b602da052c14700c232a445c82dd07aa0c4c0e181ed01ae0c1c0fd81f1257e0dac5118f33247a08ac3e38ab280df01841ea82dd117200c40378039014a0c4c103829703d20d841b48985022a03ea052c06f006200f41ea80a4828f00e401e83d505ba00c472c80a5853608ea037c0a500de0ad40a78d130d2101be16e803107aa0294064857121ae051c1b184090272069c037822b03360cdc04b81e0828f0b7401883d5014a03242b88139034e08ac0cd814703c338bc428806110860c1c0d2cca90f8e289a037c06f034a2e5a037c3d51172179419682dd006215c45f18139045601841b58a7700de0c1c462861e834b0f5445c82dd006215c450140c99af6088c06440a580c20f5416e88b900620c4c05281e303b635ec06b81fb130a16b407d40d7917226ac16e83d50626078c0308031143e035c0d1cbdf0a79035e55780d7156d029645c82dd07aa0c4c05288ad03461dbc0f640e18a7a28aa052c8b905ba0f5418981c300c200c450f80a503da067c05bc1a503f626ac6548a090eba2adc2e58a9e814b0f544da807d00c200c450f883d060e28ac04dd06d143901861ea82dd1172026c18980a51a123ccc5cb82971a8a124c07080b703da1c4486887510866018205bc09b05ba0f5445c8313014a342479982971a8a0934016802901c20784249822b1456078c83e874d267602da0f0c2dd07aa22e4189824320fa151c45387150b324722070c0a51e660b741ea88b901360c4c14b8d09172e034c5158031143e239445981e11356090c54781e304d60ebc5138a25144214f438380e083c322cc0528f33045628ac05b80a505ba0f5445c809b06263ccc14b913505ba0f5445c809b0626078c0528f331a12))))) (q (q (q (ReplayFast.packedGroup 6 0x289430e800f0271020e30b86d480cb15743698e110c2d003e01a86c300ea28645148ad5144a1874049800f00ca020c4fc82af1afe29942c481ff040231cc0e48f3d188a099428d815b0c8604dc6d840838c3a02bc01a86c3143200643d889df1b1e05943618a651922247436940658126003c30e803514321b0c03a85d7010600644ef816501560194301843b0c7629ea049c61d006a286405780b701061ec42eb86c314ca32440498477143a13442fe85511822277a041cad5006a286451486c300ea175c24c8725144a18744fc82af14ca32446398b53090603642fe89df02ca0c845c2834118a2060c04186d31d0e1b7c70a8641219a3e7206cc5890d8629942eb8a1d0c0618f41c98df50b4640a42a080a11cca380a05bc61d006a286451480af016e27e46488477099e154479e40b78d8618743d88f6109ae14845258093143902be22184691bd2287204fca211b1e17b42f981da806b02bc50a809f14420fac30e8d7f14ca00d463980b714520364515811d19d63344463826702cd02de0578a15013e28846bf861d18e6023401a858914ca20dc51380b7127628ac5b783d7143a285c88c863d1862372470c8dc0815f187404f80db145220dc51380af145602de5108a6508e902be04f80db1452288430e8b6f18ea287456480af0c7a30c419580a313bd027e0b4809f0296344c0a38a1701be18742c484bb144e28943838a2901b202dc51588ff0279052e04f84bb144e289438380df145218744888c75056a28ac50b80c50b1202dc09ec7c50c96077a06fc737013f037c04f813d028b28442388db481bf382404fca29027a037c6898a111222187404f8145144a211c0aa8a2714562fcc31d8647128a28720a2c61d0b1204f406f8d13142228541e284052232051450d88970e120bf20a2c5690bfe3bea09ec145142a04f44fc814b2232297c00a8a248297187441b8a270b122d6412141458c3a2854514809f07360f1420291190a5a161c108413d86d2286c50a861d0b12382423889df010e320441e8a2481bf36d448883cd0572051206dca2107d618746bf8a650b120364515811d0c2632446688ceb1a42231c4ff84290a12465c27189b31da902de43080d9145618745f9863b0c8e047450e80b710c21efc30e80d914562fcc08e816924c902de45c85f9096a292c03e835f016e05c467b820681b3187406c8725139a12342568185144218ec50e8c750b0617b434385a31b0e169462e8a1b01b6289c10d86130c2a011c26f80d31bb626a416b8a1681b72734258846681b308b448582cf01b2037c88c8a431f0e0e1c1b189050536052c68040d991260b3c1e588b918ea153c06c8a270976211c06d8a250626070c0cf40d998ea153c34382e9112a224c1678a2310c2281c30e87e30f8e3c5c397822b032e095c26e84df01b23e2430a8a1705b21f141a1822f125604244a5813d024e0204248422d8c3a0684485861d1bca211c50e843f1699061606f81851442242c30e88af091a12b431d8a1d0b0617b42d18443045a086c5138b5d10221c4c3148b65070e2cc44ba422d859e44641c385c8843718742568a1d0b0617b4246863b0b4a168c44b8b59144a05543438c5d1cca109a06fc1850c3a45341e28405142e446406f84ad143a160c9958a2716b208464288a2481bf1874510890b11ca288c1088dd11bca18ec564826b14ca18543098c5d1a6e225c06f8dd2842318740d0c7631bd906164308a150c3a027c4e68169229a0f14503843f144628947748a172232289c47f8e19112e1f1c5bb8b4f0ea616441168fa12265027e430809f139a08440b48a07087e06849768a24813f21845158a1512220fac30e8589061a07cc0d081851a8e17d45128ad521ce0bf450d8601160a05dc04f836b118a231c7dd87e10fea18ec50e8a231ffa3b2204fc1771456244420b8307013e0a8c10d88670fc21fd43a58a228c0321845158a27018a147499e8bed1fd647dc08782590c92347a2fac9111a8e0614515861d116e211c429885120e2147499e803f22320dac31d864702ee225c20b8307143a1bdc3b1821b001a25fa186c861145628544fc879b002a2894423885310a2289c28e803f23ee0dac1518306848705a451242118c3a16240b48a25122224141088b05147e312c51341a1942a344c30e85890d0e0ae4121832f0341090e68983cd122218742c48687083605fc0d0cd8313bd051618a8f6d142102be4878aab079622e442180af01b60514184830d08360684162824288eb162423a450f90ce143c435417b82f615ac37943038bf614f4181412b8d4e04aa266c547223d06060108180833722540cd405380a612ba147c3bf051d12de0ac84cc860722c425b430186020c0a141c7e50505031e1ea80c68be300a484445e58c121b022f1c6090cfd001e304800681f7182407d459d8c12167227dc60909f5175631b8a1e8b974b4450f45bfa2ae287a279c4f3143d16c63358a1e8b5b19bc50f45a78c4e287a074c0e9143d03be0778a1e81eb03d450f45958cd2287a276c4ed143d164e3368a1e8af71abc50f45718d56287a2b5c665143d15863318a1e8aaf198450f45478cbe287a27bc4f7143d13e627c8a1e89e313c450f453f962a287a29ec593143d149637f873088171c44326405380a627920c3c00b030d1026204840a851f0cac14742c1a0f2) (ReplayFast.packedGroup 6 0xbc0758af304d214ac33d8a1c816f142c0ae86cb0d922b7430989810845016e057806f00be288401888371452003c51180351432013c00188bf144a1dec21f861d0fee1fe402d8163127a250c4cd815d02c6225456e8c0b10d60e0436586c9227d016e01888371452003c51187f90fee1f8403782cf00be288401a8a19009e000c45f861d07ee0fe41cd833b06d6285c7ce805b1a92190c08588e304d2332450e40af80de017c5108031106e28a40078a23006a2864512877b087e187415682a7055e027c3fb88630c2e48f45cc8193015e252c82b897105aa2b842108524815f017c510861d0d1e35fc369409f855e0a9c1568a2115f61cb40c781b112da251c0ae868f1afe361c36786431e8102262ae85f30bd601943e4815d0111024e2428a2480df003c21f806e8113251c0df8c2880bf00c40078003087e1f0c02f911900df225c031c5890c39017e0018909006206cc8a680af1a8d013e0018031006a2b3c3e180748007003c5118031106e28a451587f5006a2864512877b087e18746308afb0c82191c324864b0e5a23143128377180624fc0018447009e163c491889700963202027c00f144600c441b8a2914561fd421f8afb0c3a063c6f64003927e269c307845300063d02018ca25001e288c3bd803514321874513806f143600c402780631456017c5ef88c30c76191c08e8a1d135636842fc889911463c62031c61d0b1228940078a230ef600c4513861d16b2018c01a8a19009e2184037843f247a2e640c980890fda1fbc0498a17066608745108d7f14ca28748148df5090a3b82049ca25001e288c3bd861d06720b6488c8ba90ece1a1c5108dc921ce2bf2044c1931b3a1cbc17287c708420a1c12b8add12ee249c16c823280c7003c018861d006a28640278093066608745108d7f0b362872027ca27144a288c3bd843f1452406c91e8afb031607640c08f17167e0b9462281b109be25b44a6894f128e248c0e9823301ba0e842c882d505ee0224027403180de286c5138a25001e288c3bd843f006a286403a8acf00c636e4192809f12121d9c4ef8a29203617fc00c80310162287405b85dd0eb62d7c67886b2816322c44c5406f806a003c511806f00be02c4512800f087e18742f08ded14421d9c88c406f8c3a28940078a230ef610fc05880bf00de28542c480c8817f18744728333043a288450e826b0c7a310a058ca27144a288c3bd8a292036219462f849b1831027e01a8acf00c6031c03a4093806a003c511805f1432285c1d0861d01ba289c030836b06da0dbc04988950b0616441a88a1d046227945f78a210d1e17da049c0351432285c1b7836d001e288c30e8a27087e28945ac842b05b20cfc5f787ce80c30e8406e834d06960fcc1fa82550462225416c8157025e2fbc30d405f944e20a4515400f944a003c41b8a2700be0184049809f143a068c055c0ab05e620ac13840ab8f5a2b6c40f85a8813f00d45158ce71f761872049c061121a285c01a8a190ece22bc40d821503f61a6450a8347198219e4139827713b227e43d78889085a1d3438a846c80c300d4510861d00c2206c10a81fb1982048c01785e304ee16a409c4061806a03ca02fca25001e20dc5138707006a286430e8339012628ac031806100be28543f087f10fe602ac50e80b11442047404f88c706f229a4170893d12be02fc44a858f097e073c17a83a707da2b7434586ce817f24ec5ac82d517de066a058c8370126018450a8a270e0e18744d588a12476162450d8787019102ae19c861d0b06191c2ee8c01214e169416a82d322fa2362049c8610e4a0ccc40d81fb043a288404f863b143a299477c848508fe429c24181f50d99017e30e800f144a28ac02f87890f0e27e450d88c300e728ac31d8647023a13a450e405f906e018450a8a2b144e1c1c30e88c30c76191c08e8a1d1356228c25a85890192286a007ca25006a28645148ad5015628ac0498a17001e289c03080c50e0e18bc52e8a1511860de41bb850d12861f1c7bb875300bd003e0558a2b001e288401a8a1914522b5451280b1142a02fc0398a1c817f1874873801505fa27e450d85f9022102c63898093142e02ac5158035143228a456a861d11720f5416e884d160a42a405f8a1d116636642cc807d1a0602c46bc83991eae13ec94640bf87aa1efc30e85830c8e3eec855820b06d6300c5cb8d031366034c07886150c32107c1494093815628ac01a861d264a024c7dd8a1c812702ac515861d15aa00d450c800f144228a4992862f144e2dd43258649144a3b3c4a1898921221f8431d91c3142a213c19c85890126286c839847f15ea183438688931c65024e45987130c3a17e42348111096a1a5404982a50ea213045458acd0c46125c27d84110ade365405f8336815f213c68940ab801e28845148ad5144a187448481e9142e02ac51380af0fc22dcc07f85890e0e1f1205bc7070c3a285c50e85830f8902be51080ab144e187448481e9142e0c641b588af006a286425786992016287413b863b0b06312c17480af1b72429c5db844314361ec43a640af8b060a345ac82d705b22ddc62f80af03a625e449384df0902184c30c813520ad02be1578f3d0a1e04b4298849f151102ae484831903d2285c4578035143220443e18bdd0d32285413b89d9073e27e2049c713116611a40888cd8801f)) (q (ReplayFast.packedGroup 6 0x48e2ff817f00320774245817320bd048648b86770df500262ff80190782135426781210b721ec4004879c822328446da8acf028a2f341b8854b148d042e07785d481e722e47fa40eb81d6161418d80f1800a3952075c0eb0b0a00140788a7b1d0628b447386871ab244da078c00501e203cc56280f11ab2151a078c00508d222cc07840f38c7645c45fa826081e303c41308a2d038e239a078c63b0fc228b446190d881d71ec400680190c59037e38881e70a9e002c636854925d216742b080e111c60d648d981a90ace3c6a06ec5cb226d018648982a101ba222414f806081bb0a8415d829100c315d4489806111b62264189830b066e02cc38740db8aae15ac01740d9803a15dc01740d383c63fea064c919037502be2ab856b11ea246405740c5923215ec0bb84ca818315b42b886f6817f03d42bd80b786c622ac89b40b1922e0e1c4708677058602be4478d6b11021b943a0803e814722ec0f18544813f1ebc447895705420a6c1b2836101de22a444f8be50859024e38b8cae81170a242e6408991661c54231874881071c443d2900280f714f4974406d8b5a01b2009c199036a0cdc00940738e2222cc126891f0f422a54974406f89b2447a036c593005d019601c849307c1018e46e88db0b262d92030c89f11b5015688f935f0ba9014e7138ca725ce44da027c71d0e36464a026c5fd1719011e6bd8aab226d00c68ea81a880270b7c02e830e800b003c4fc803500b628a40028a21000622dc50c8853108e344c5138013121224141cd80311446406c3c8403190fe0c62009ca1913f20abc3cd91f71455003e00780030062122c50d85e70c3a162402d8a290f3210dc217843908ee214c428803f024e211c51381f3006a28640098a230fce173c34d80470ed227544578a1d1456191c99e404794521f84433902301fe2dcc51583790a3900c60188003001e1c6c45b80350eea070c0f18acf142a000c4298851007e049c30e8847144e016c007841f000a288401a8a191966285c9538053121228ac28e80c5267a0de41bb8649128624fc4c4816105ea0e943bc80630f9624ec119403180061eac50d805b108e1e945118a2703e628a492b86b30942004a007c003009e000c4238861006a003c5118031009a011c51580030f4a187499e851d0c8e339c50e8b0d15260f3a023ca2b00061874039804680a722dc060404d8062003c51180051442000c45b8909009a0154060404d800622dc0078a2300621e94388804d03c637e2026c035000622dc0028a21001e288c01887a512121c440f48a19142e2b3c50a8cb3038637e2018c0310fc2003c5118861000a28840018053009a1e8c388842480a700c43f0800f144621840028a2100a622bc4848319095e402c34c8bd704ee2a42029c03100062184026ca2b108e0312018c9f90f3600d46228a18801f00d4392800f11e600c40f9804d142a175c007872510c200145108003006a286430e85890bce177450d8a1d00c228ac48488470ce6014c12780b080c31e3463088c50c92192c1bb8027128626b44b98ce5036236043828896809b000c45b8c6d03c60134185832d05dd01361ed80028063003c009803511d9004e30e8589006a28643c6872510c20134513901b183230f46f582171eee063c00984890361004e2c4896d12e2251c18b85d11d4a022a002c013000a187402681a08027000c0098a1b006a1b0c50c87550c3a003450e8d7f0b060e4c31e85a30d261b346488e651d4a14c401840138006013c0268a270be600d450c861d0f3215743448e1118ba17ac3e4863d02ca15f43f187e9127a009c49b89ad2446004c22b404d908e000a002c6c300b61874002811d1456000c023c847267900c631e85ed07261b0c5328ef9014640a4243806d12b626c2002c003108e289c02d8a290062225401a86c300ea000c3aa8a190c3a001445780470fc21a4c0268a1b001a01a46bf8c05143901363cc85f30aba0194435404780b628a40188895006a2864001861d009a018450e83930bda168c0238693064d011e22188af0e221c94361808314361e8c407807b01fe2994023889518a2184c03684df12b2264c22a40618006016c51486c3001a286c5328c5c809b000c02d8a2900621b0c01a8a190c3a18fc321863d143a003450d8a650a0d00165138a291126288c50388ff18321cbc7bb80050c7e190c31e804d0f9a182c0448401192101360c78257127a300c7a08add129e0abc119833f025900167bb88930e5e063c60c8895000a01844a58add134e25dc026806f0126184c3e68c570465013644a804d008e09a430c809389b63cc4041c5f30aba020c7254061912a224c361815d0d1e30543688615013e04cc0ad400598320b64037809309be136c4958005129626b4030824b08a5024e44a88930f9a0d1430c406f8bda11242cd8ade80b720f40014031800600c4027c83d145100c602780030062288c30e863d143a003450d847d1921013e0188a230c3a1a2c44a800318ba184c50d8535001a14a2018c5550f1a2194007c72510c2000c423901a800728940078a230ef6000c0498b98800701bc44a82cf00be288401888371452003c51180351432013c00188bf0f7e28943bd843f0c3a02bc02d8afb03b21cb443684430aa2142c05b83f707f230541cd833b06d6285c7ce8d4906c20d8c07f86430216) (q (ReplayFast.packedGroup 6 0x1c4c6da8a15001e28b40498a2915aa289403c836b0ea62bac6b088e711d2285c1cd82eb0776340c0cf8761063a252c38484771256010423084ef08821a7429f40b59b6a28540078a2d00f20dac0158acf057e06e413e8105144e090405a41059b6a28540078a2d01262b540828a248223289c082c08916ed024e6da800f145a01e41b5831514222b3c162873f1c99022617588e880f301e40158a111b6a2b3c0828777029a02245118a070f26044450d40898bf622cc044809302ae01f48c98a2b18ce1702082c079142205342fd8acf02fe36d450a800f145a00ac18a8aeb142e041451588e711d2319c343839b0de605142a88a290a3a21ac78182a31446104c10291b6820b22c448b810482af245c33992f68297245c2b088e080f301e45158a111b6a2b3c18a814d02fe245c0a5838d057e10720a6cdb5001e39520a5ca1500f228ac6da800f145a00ac56789170cee23841c380b595d6285a03ccdb5142a003c51680791452287446386570cb2395c4628d61199e1ff44a4407f9cae333c56e4079943a36d450a802b14222b3c18a82c500f21cfc510807f1f7e28aa03fc2c50e7e28840078a2d122a2f248a68d7300c61a3450b40799b6a28540078a2d159e01e403f8a2b070e02d203fca1d00f23efc51040799b6a003c5168acf19260512015ca111b6a2b3c18a87e100560b140908a2b00f22884676873e80f336d450a800f145a2b3c508802b024228ac03f8a23062a0b1403c8a1b0f261f840f983eb1916230c462907917fa18ec32a836b143a14f40a384430296352c513907704c62f0c7c8414b82f201dc2e1914d0b89051e39687330e0a098c7a04121858a2e6c48a814a80f300643d990b704f208a2015c0a100fe288c3f08a15159e0fac6da83151452003c516802b00f228ac8348121144235fc5328c6111d6195432982ed07720eec26285d1118a098c4488afa824300640bf85ff09c2417c47d814f0242323c39187b482431eac37a86f3081215bc391883280f300ac03f8db5159e01e409e8a2102fe17fc48b8157105a148c090413d9b6a003c75f41259b0a289203ccdb5159e0c5457988171b9e05e40a68a21024a01e42d68071142d01e66da800f00f1049600781e080e303bc2dd81250a7e01c427c85d48057159409e8a1b00fe281c6da8a29159e05fc48b8157028e00aa0a6cee9229a0622015c677122e04840158523005d051e6da800f145a01fc51187e103e62b3c1f585d70bf628742278581214e1ccc5af886510ce0974286904b1a3d04f650d8a151b6a003c516807f1452288c3f081f3159e0fac515857d144204f42fd8c61143a19640ae413d862a2b3c6da807f145228540078a2d0fc2286c2be8a2102fe04f447388e915d61a1c1cd8a170de6148c41991b70e4504f664787b511d20e6c39140cb84be347c1588c27089a2634382821f0e65014600c8d5f09722c04028848b02d902d650b83b31cdd01fe6da807f143a02d40758a1a816b02d4513807f143a22cc50a831f1422051c6da8acf062a032c40f882b02f204f45108145123217ec8b888cb02c504f60078a2d103628ac415807701fe1ebc24c88b30fc20fac09e8ceb152616c42e28747194e118c29c81dd0b7e1752065c4991b6a02d4513807f143a28440a387e1159e0c545148799019630ac51040cb82fe17ec0658827104a15e409040cb8bf605fc459800f145a28ac7d48283144a1e943888a9307b20afc13d88f7210a104c0ee8463172a05348c980ca816b01fc50e88b31422051c3f08db5159e0c5440488131eae20545148179015a01dc50d85790afa28842fd917102c6156c065407f942a36d40078a2d1422051c3f081f3159e0fac18a80b51012204c7ab8811145203fc0bc8a2b02ba286c00c87b10bba059c1cd82ed07663fa450b91b7082e01fc48d815b007d02d60b88db502e6286c3d880b482e736d450a800f145a0c545678a1107360ecc50b817314520ee417687e107d617bc3cc857d11ce3f6c5108f23139a265c28e88671ef6097c1bd4173905605e41c285c2816b28546da800f145a0ecc50b8a11028e2b3c18a817300320b144158067016a05e41c2807e82e72b3c6da8a11047600640078a2d181228842ff89dd139a20ba0b8cdb502cf003c947416581d244da0adc56b017d051e002814682af0afc13d9128828f3afc5168147007636d45678315142228a4510817f139a28ac0ad88b30bf6058c7ab8a2701d60a0c51287a51526055c1ec41638bf600a403b91e9218e032a0adc315159e36d450a8a21139a28ac508817f145a051c51487e103e60fac50e815b144e3d5c07f816302ba286a0b1c0190f6215a42ff8d5f1b6634ca0aec799118a082c0ae886682b7287450a8acf1b6a28844e68a2b142205fc5168147145207cc1f587bf1f522dc40ad802f20ce14042b383c114361e645f986591a5a47dc0aecd6104be347a0adca2d1b6a2b3c18a8157857e09ec64a4155913a1aa429f414b871e221a0a3cdb50f5e20ac40e8005028e36d456782c5062a28442618a20828f36d456782c514222b3c0bc8a2d142a0c545c38bc30736285c8db8412827b17cc512878707e223147f58bed1a7a096471d413981b614fc09bc4f7026b15c488f413387060e141ec412f89e2447a096c38f070e2e6c77383e90542100c10141278f660b1401e8bcb0169) (ReplayFast.packedGroup 6 0xd1c08a88230721014e00386731162171433988b11e0e32941a3402d94320c944ef4029865a0332003c03d036600b40038673116217e42de845b06aa1a54516802900ee464c22e80530db22be45798721047e1f0458181a880a700b433985f90366001c0298a2c805335641aa8e830ce62dc489b40078ce622c42fc85bd08b611941aa831b0d2a46cc5778029035e01dc8c9804f030a02fc04d800704f209d42b48571223e1bcc07180bd0176135406887b6805322c42de845b08ca00a47418184805b00f401681b30ce622c405680fb0bf6089c24e84ff0b7a31b48c980770e7a1d1439a846b23720f640d4823704da04a49c083e502ea1b8207dc181145a06cc01680fb0e2622c433980ad17ba046427c8e4f09ee044c73e82e911ce1a1c89b811509661ddc3dd81f310ba23a413f9379197a04ec17840fb815a00b40d980fb1202056c47440fb8ce622c43888e4f08c61f642e281711d0605b446f40ad805a19cc05685fb032d02b645881b3005a03dc33980ad0222204473e838923660e2c23583d901f6171207bc71125d102b612686731162059c73e8aef02da03bc5b9402d807a00b42fd8673116212742de807708863b040568055028a2bcc57c8cc1072209b40d140ad8ce622c401685fb0b7a3b0424e81b3039a02b4027811108b203dc0cd41119ab22402027c04f25d102b633988b1005a17ec2de81cd03660b74760849d03421754343857b0ae200fc1e8809b2366234422f919303ca4e0445d81111fd9026e4588aef081e0d72016c03d145a026c01680ad026b1a741fe40ad8ce622c4056813519820e44579826d11b6068c2e286d702c504d608f81150b8a3b042ea40ad8ce622c414b81191d8202b40b9411980aa447c36d85c0813700b40c0809a81f7147c33986ed0dd21b6c577838b236622c474185b51e16165c81d84eb007e0f4c0a9409b8a3e19cc458816702f22be2016c183005a04d429e867311620b9c36d809b02d900b6339803d005a2bbc0c08166807b060429e402d99ae06cc16e8673116200b41b5816711a246cc10c85010a46171474190d50a5e456c37b85e5007a14b46bd839b02b203ec1928a1881f71e0c08c8158805b0b7407d802d0a4e171474190d50bb103ee16e802f04de0d9c1ae83e11d0645cc07d812c836700143c741af8a3e22c402684591545068e76090650fbd068629e8ec3223d04462788111033741348c940539ab2014a0cccd590a79065e45885bd09fe11ac39e8aa283173b045b8911e831315d479a86fb02363c1a0c2d1b3161a02fc7a38aee80533a0c014811f07124354154402995f216ec01482a88307060433988b10a7a16f41aa8e8302ad024e458853d012506066ac8a2c8137447c741809a82f314f408580ef1d8205ce36b913682e314f408f811502ae17120b6c53d226e055c36b41678a7a19cc45891b302262cc42a98eb70ba9058e741913682bf022c59f413d8fde04f20aec2d906862cdc26f84dd15bd056e93389010746083208cc119170229b208cc3f302320fd20accb8113ed04660ac811880a722c429e80530b8104d69ac82511ab229f453689f714b212dc09a41578baa389c89b414f9162053a003c23d03820f84003414f829e247c46f414f97362bba0a6cb87145905166ac831080a722c429e805500a616f209ec1af0e5d04e66438a4c826b16245618abf15620c443f18deb0856085c2238f77077904b62798134824f0efc0bf887b0bf63c3c33882c3158e2912091c5db12a621ea08cc15f2045044e29e81111d06175489b85190dad044629e85c10b8a1b6c28c911e820b1f841a340bf905a22c40178cc90b82047c47140b594060d8a056c5950a7a22c41ca8e7d0226026e76085c48127236c46f827b223e0f8c89b4089825a11c203cc0790c42019a03cc8a90e3e172c1b3406784824a3444685a723c901066b088e71e4223a2015c1b503ba0882010c71302fe003c446802107061c8a010c17f01b6006427891b700e200ba00cd399209a00fc29f857b223d003e27b85f1209a04e2004ca110142285456783eb1b6a003c51680211456002450d8019144229940498a2918ba17ac475865507720eec72b8e8880330c545678db5142201e41b58119003228740bf8a15001e00ac50b80091436452c391917108260ae451685e7092a02fc01f85fb0a8500665678009143628540158db5001e0084515807903e60fac5148a2d041617bc7bd834902b900260158a171b6a0084515804100f20dac5088acf062a00643d58067145204f4510817f0bfe13840288d5f0112417c9208a23082e053c1b287f51a1e08940ee8123225e002426984330dc6116c04d9136811300642ff88fb20bd01460bf85ff00a1019e033803b024d00ae50a8db5001e2bac516402180f20dac6da8a15001e28b40158a11159e0fac0448a21178628b451088bf004226646b08d3d17222502010c37d00420dfa044c9172252238415f8676808336d450a800f145a28940498a290082288c0448d84808336d450a800f145a28945088acf016a01040178105015a286c64288e8820b28540828a2b159e02d4020802f01fe36d40078a2d012628a456a807907d628741058aeb232e426c7c84105820a289c05a8041005e36d40078a2d00f20dac5678d351cfa288464585ac808336d450a800f145a024c56a8a250222)))) (q (q (ReplayFast.packedGroup 6 0xf0c470836301ce2bca041c57b010644dc36380e915e5030e0c080ba817f273400340bb800e245c4588673174a141429e8063139a3b9413d8b1316ca01542894007800a001a059c92d112d0246380813c8107164c0974061a236042a003c0071ca9012e60c8d551e2d011e6458a20800f28b400385dd0185001e50c8007008e02440298a190186020c2c1833900c21efc35186a1212e2b744c08a23087e2b4c44b8fe91702012c1ce4091800e20d402340619016244c0484047945a001c4898047103635642b08f1280bb1a7444b842b11de0ed41db815c808f356450c80530ac2001c059878f122640fc16e889d015a23848d9804701761ee410440478ac2244c16e80ad11c246cc2b9903f113a011c02e857100c200fa05dc573195202ec51280a3272d02ee444805d057615c442f40b9a72e2892059c0071432014c6ac80b2816f0c540168db923ba025c5e540b3a07e22740238bca815b40fc44e80470ac22e6c46b80ef053202fc89b40a3a286288a048c8af14a61c4c5ae8f13198219dc2b0826d04ee18843ef82e309f5020e81f889d1016244c2b0803d107501a651984311469017637886f7133e44da026c57b1795011e2b0802381ea15ec89b4007800e28b200ccf7f1dc5001e9cd8023003228646ac80230f1e01340038047186a28a436185811cae403c84b894715ba26f44bb898100ba23a46439333197a1c1c3c08b5921ce067c2448c13032608ca02ec8af093223a41cd805d0dce1e6c1578f3d0a1e157a02ec8bb0e221e8c0728ad7014621a4456829b09160acc02e404d9ab2008c3c7804710aa0134457808321b601a2027c3f721760fd2011ca2d0122011c50c802326a223a2011c00701662b2c0de8499000e1b0c61a8c87201e23a484b8e570bba160452883a915ba00dc4a386ff12de25f44de819f112e02b40638023009d02ce24c86c3186a321c80788e711d2177452a86a507561e344a38935137a02e4011855f1e7a21ac4fe801707de394405b40ad928e26f40df80ad08a23dfc399872d0e0a02ea048ca191446030c5148091008e12643618d590166403c2c085dd0f1a395c4749097075200dc4a3897d137a02e40118b5f0abe219479e8727112e0494063c19303a5030e0038a1c817f15c401f40bb90da328c15681b0816f2e84643802913c5024600386c3008e406c5168a1914521264511878d143a17742c0886710ca403c1538f7f012100c63c68c3d1bd6063c0184091842e2a22023ca2d1432011c05b8811115e23a41d483ab07460eb451487bf0d86001c45f801907ba29243bb8e571282252c01b896b12f627446ac808306d602443aa82f103e61eea048c7770e4a29443d289fd06460abc62281d70a1e0fe44038011012100666ac8018816f23a4514804704a20eac1d680b7000e286c97a8a23089e160405d40bd8b2e00fa05dce5716be251c05cc1bf053902de0038a6f150630d43be8d59150a02ce059884b109215ec01f40b38ac2212c424803f01ea038489b84f10fa222748da40ad8abe408c436408f8d4e023a04ccb5f0cb9024e07785ba80331c4c40888af001e1584041801909e246ca023c0471459020e2b088e2808f011c9cd4053a37623a2027c55f1e79011e516818124ca001c5148e570ac2011c45781e911ce1a1c474839b009e04ec19c899505d222ec07b82dd0a7e387c0c381e701be26d4185833710b602e4059827f0de626742a88f3d13f1013e5b988d101de02da026c2dd0ac207a45b988d101de0d8c59e85710a920382023c00701f100c647388e9211a04ec0af40138a7e0372003c005000d002e3d2864e800f28640098007144228b46458007001600c440d804d144a28b429e804f144e26bc50d923b1152324c023404d801600c440d88b10d5a215c0038a2d1442013450b83a316da014a039c0991795014e3d0881b1162215c388859515de12cc41a8170809b002c0068007116201cc8d98aef199219f42d785b90106072c19885b28063001c0058a2d123e093401883a3029a04e2018ca4d1916239c2ca86870125002e002800701fa28b400580071d4e239a005ca2d1ab200c40054047809e1654458805323660e2c232804d0b8a3a0c86a804680a716540a780ef06c500c6003803111cd013e2ca88b10a3e247c40588e3007a46ca018c59511621a1c89b80ef029e0e248d98465038d002e51681990016004e00380fc801728b4009800b000e22c4018880b11c646cc01e804f154e29f42f088351571013e6ac803d89e21754019c0f5233d00c65168d59000e22c401885c51d82055c88f80f50d2100c600388b1031600c42de9217018600cc02788e907360c240e188e717e249e493681f119c500ce53280ed11d500c63038e8302ae16f2005ca2d0016004e6ac8594801728b46ac8007123e28b45b88092800f22c433981b3000e1d9c4f280c706b6402c48487c3198200bc416811f023600cc00585f908d20b32005c07d001622ac4538cc111721ac42fd85ab00261d3c6d591b9006100ce45885c508c61ce463680f2800f001c029803d060617ec4898673006615d437d81750a9e1792029c00700a600f601e881b068d026e50d8a250b1241ba029c9130ce622c42fc8188807b00f4003805308863b0404d8a2d000e18cc0f7869d11d64de49a893330f2604146ce409b8c6619cc45885d51e0e) (q (ReplayFast.packedGroup 6 0x212459e4031945200c45164043800a010a00cc5811cae00646f8806a8087001c02383eb20d228ac5118a2d140e28a43fa80611436113c63086570cb21d0c4928fc11c722314382870304c6051c49e8c031f2240044a78eeb008a010c11a8c4d1fb63c8c8e74061800e12645118a2b008e28a43fa8a070d86318432b86590b42018450a85dd00db3584462808f1cae01ac4a3825f137a222a030c0071456288c0238a290fea281c462836b0b42318432388b50bba001c5158061144e395c4978151142e0efc29d8d030a7d0176194806c803b017400e81e317960f24328406d86ae1c6c25e4047808e288402d8ebe808f28740028047144628b40368a24810724644b182c50fc2352c8cf816f14b501e673588ea80db001c51585030bba395c8be892f1032200434290c4808f00140238a1c80d724bc02b4047906a28b402380071456289c5118e5700d6123c50d863b0bb628647fc83fe808f0014023406b800e288c5158bdf0ec62492034c38501a1011e3aa8047106a001c9598a2b14461d8c5138a1d13be140c0348a1517be021c42c806b07d6231460085d305a20b541698f91124a09646e387cc808f011c41a8069800e28ac50c8a23144e28b450e8ff91cae0ffa031c0f5018a3d0c06d4047906a011a02ec2c50f522fa2023c3eb00b2001c5158a230ec6289c50e850317be011a02cc919058a0ca406f8bca808f001c51589df13f201ac42c88c5058e1e542398c031f22145c6ce4007800e02fc0784007800e030c02c804700c603c40038ee91016245c1fd914d00ba3b9c33b82c322c2106202ec007122e01e44704047808e27e4031805d1446289c50e87010f2a01b40788069142e001c1fd80911836020c3f08b9b1b3a1cbc07f8449035a4982041c561000e052c03cc40716e2080a031c005145901760028180808f001c02389cd000e0164023881b0f5e40cc4578915058a03945cf8de0808f01e402c800700c6011c02e858903d628b41eb81690bbd01e602c8063008e1d9c516406380b2011c031805d03d61624003807907ae446441e8b5680f3011c5164063808e016400382c5065228b4003891517520f2c694853280bb011c30e8a2c808f016400388e500ba39341248079008e18cc302806900c616240414063a07e227c00382c5122a1ea442080b100c6235452b40838d3a0252034d03f113e001c1c380ad0295011e034869d0b12011c02c80071c9a0924472805d00f24d6488c889713e61c046234069808e0164472805d1c9a01e40038249122a15840368b6f0012446444e8a170c0a01a44208a57007e15ec0664079800e245404440699952225c254840c80c7001c1c380dd111a354401f404780b220d4512805d000e01645b78835008e0924031806900f220e404540798b12002488c8a17016643840e8869d0d7d018e2b08083233d011e023805d000e01645b78079142e018c03c805d0149018e1408bc308190176003805901ce03cc02e82490136001c48a82c50652037c124856100da226444f83c7007e15b42b892cc80bb0164079806301ce001c19482c5122a038c2c4805d15522a7c542863d188629d43d98b9f16ca46f45e440e381c603a2079c00706520b143d4888501e503a6003806d1136227c9048a2480bb018c02c80e300c60164074875500b903ce003891501e62d94410890311b503ce0038915171d038e3aa88e501c61d542db8ca918122bda071c06d113e001c44c83c7113a0ca416289150f662e7c4ab8b6502422f2420e88fd19f2153c2a4813e80db001c48a806c80c701640038329058a2454405919f01c60f24031841b1132227c0a040e9800e0ca41c383bf1791038e02c80e3008d039e00380c396de016202ecca90186288c2c48c8b00ba2932044c17f01121a02072c007122a206c57185211e29038e00382c5122a0ca48cf80df82ee0f2420d406d80c6208c5cd806d17a90376003838701a3223420c40cd800e05dc2b09137040603a45cd4059800a0162033c71300ce13dc2f840c399162a82049c8fd0205015602a85c480f3001c1c3807880b3016472a407980f2024c44e889f1a3602ec6a786908177457489b80f5007d024e003838701760e54049853e80f3001c1c385ad0b262bcc0178241057e49ec03c40bb800e0e1c4718395021613e427b87d7161a22347c340598176016406192b8818f4a744fc40bb80b2175c003891701764acc0bf8d590ac22dc437a408b800e3ba444f8917111a35247c38677011502ee6ac80ba80b3001c4e6805880a30cbc028409985160c12045c0c70ddd018661e8c191e2e23a44738b3f1bd606341448257068614da018c78d144e406c61e886704ba00c202cca2d1446030c04580cd00c2001c77489171132227c02c8a170a061b0c45f8eeb1cae24bc56e8acb0856287421f81810132300202cc007070e0efc4d480591f0e340c1958329048e07b48844061800e3ba444f889d01a235649c58561070e052c57980ef00c103465148acb143a289421f8a151b0a2d6c873808f23ad022e51680c31452288c281808a819b28b46ac8a23019a158404191fe8133260c44982d910de249c2248099214d03360618a290ac2022c2bf806f0b022a1a037c8e71e2e1a1c037408b8f1a289c80d8c3d1bd623a459f8217125e06341a182570115020e0038ee9113a020a063c007070e) (ReplayFast.packedGroup 6 0x467c0bb857b0ded00be5168e55004e02ac017806f144a286c4d78a2680df151c29e8023233d00be9cd8e550a8e009c05586c310c201bc00f802f145a289450b8a1b13f23bac72b847f0f0e00542f3812b01162852017c0ab003e24642a3853d1166008c04f803f057a026c446882b005e22f48298095066a106c20a8133236e1bac36e846b0a5613b4009409591661e2a017c919013e151c29e8023007e0af404d8095077e0b74459802f08d60a6c6b485c4805f46dc017823906b9027e2a3853d0ae2152488f406f9caa151c01380a500de4a0c034c2c5019224648db809f105605f4060806880df03242a3853d11661c4c8cf806f0859029616287af0192151c0558329014a05fc0be80d8814b246406088fd083502460118033026e02f2003c00713f5022600386b48107001c237407f800e48fa02ec007072d009e0138a22809f151c01e80bb09f213c4123804e807b14f42664027800a001c0209069008a017401e8861145a1dec37f8b5b1f4628843ea8a651afe33440a180271fae04ac4e1905a807b00140038041007a41a2027cb0d225900f6022803d00fe0174516886103e628643bd90bd1f461bfc3ea80831fae0eb49bd8929009d020e3bd86ff16b642f40a1803706f2263c14288c680ff28b402e807f007a0114041877d143501fe0228bdf008232a436180310b3e01743bd88c3169e131c4628263030229e202ec041144900f6003805d008a0104504803120d210fc512807f142e28b45ad8e4913f239d40448a19201e206407f837926f6231c1cd80ed0c76192c16e853d006600f47a1802e8113285c5ad886113f21b0c48c8089003e286c00a847f0bce2854095812707be277a044ca1701122e042c48897012228542648ccf05aa0b4c7a64091873624641f582e9024626744ef85e90681022648c853d0a8e008c81c8571233901fe0038339008a010451289f9141228b473a8fa3087e41a402e87bf0d8600c42cf807f143241546738135074642c44e3407f93f22df450a8b5b1c922184361807f1cce110c044801f143611fc2f38d6f0256151c045c3df012a277a044c91913f22df450a85f90116277c00d85e906a611dc69c8ed70a8e1a1c81c407f96fa28545ad8e491cea218436181ad00fe286c23f85e7197204ac0fb84a680ff24647248fa30112225c04589df0bd2427c03f88190e560dd4462408b92322f348a78122811316242c5858d0a8e249c81c8e77171101fe44a82d9125e3d344a88add1a7226ec803892680bb01145ef8041145a289451389f9247a239c0d281c9038a46343bf88c5167623a419e8536808f2f34091854f11f901160038a2a8083001400e4025808221aa00ec0070eaa00c42cf8a2b144628b400e8a1500ba07cc022802507d62642012c07f18c21fd4462810f1ac21e34012857d0ca634f4048804704c62694672407f98c21fd4462810f1ac21e34324807f127a0244351804680ff1fd43c6909a808b017400e8a2d00fe01144ca406f8af60592022c00703e6288c51580450f2602244618a29143600c431d808b1c99011600383eb145228545118a2b0eaa022446188c5021e0114510865300dd01160038a2b118a230c5148045144501fe514801d1382001c02e81f3003a28545168a23145600c403f80a50f26286c46180070c76022c08e40a5800e0fac51587551186192432588c500df0244131907700dd026e0be8068812324f47c88979076643846b0811703a90176003801d142a28b45118a2b0062167c4fc879500ba1fd46308091118a043c04d8ff919462eec36292468137001c5158c6113f21fd44628a2d012235843ca8ebf004b043c3fa808f11261c043828fa5008e25844bb89971306196c012823506f60ecc0808dfa80bb06044fc808900ba3952037c835144d01760038a2b144623143ca88c314520116018859f0d86017200ec007145a288c51580310b3e22ec00e87f518c218ec462836b021e026c0f180a50a7a02b467382dd00de289c022914d016902b60038a2b0fea23143c68fff142e3bac05685c717220b0447540ad800e3ffc50b8eeb14560dcc1f581f3021e1fd404792470dfa21b41ab80cb14350296003878d14563bf43248a171ffe28647fc90970d4624f4023409b945a007472a80070062167c5158a2313f202443fa88c50f1a1b0c7518c61021e1e349238f02812331843fa88c5021e1a8477e8cfb0c9202447c88c03212e1a8c4a340918f1a098c155873310da08042518eba803b001c5118a2b1452007450c8835107e289c3b18bdf0762307c50b836b0f8e08ac1ae405d811e20d43b1401d9452288c00e89f90f2a024200ec05d0039024651680911ca901fe003807e8123001c4fc8a29144628ac018859f0d86022446188c50c76043c0458a1b003e3564047809513be4d6404887331b5a1134924409592320cac0bf85fb0e32030416d803e8123043c1318729248e12aa047c10f0e5e131c711408b8bf24d8c5e54089800e28a403fca2b106a2f7a023cadd17663c0a018ca1d1446011c0188007145628847c98a28806328740188a2280c33f8c49e8b5b17660c744bc870b1e7a074a018c04700620014021c00720d100c600280071456011c51487f5008628645038a2d116a318432b86470cb24ddc4628ff90b42425c50b836b127a00c4022807f1429011629d853f1a06))) (q (ReplayFast.packedGroup 6 0x1e6c0128a1b0bce002c50a8d610056140c50e917d1d4601aa015ca2d000e003c020800b0e22006c2fd88b30a7a151c2e0809500ee0f640db921d22960bfa005c0011452395c00d800f0016285c0178151143a22cc00b4025800228a44fc879b001e010400d86c3093200342818a1d0bba21648be80191d9e1ff450b806d0016285200bc8bb0a7a151c596809480170cac45d817f16f6083c1478a3b236e079c2ab93110a7e04b2003c007145a35644ef8e570bd2003c02087a503e6006c361875507d6002c50a8d61199e021c7a880371296254450b897d1376005c50d847902c22c8417c839b038607541d781950322239c6008c130d0e28740278a26802f358472b8ccf128e259c49a80870932003400b8a1d015245f40b5400b8f4a1c4445d81e3101a035456b8df91ff60ebc7788fc922be15ec09f4007945a35640008a29001e010400d817f00a2001c50a8a2d1436179c3cc81f307d6002c2818a1d089645f4012400b80a20cbc3d28a930a8e0254005802b057e2902003c7a50e22000445d8fff03c6035456b88850ca237e4874842f23fe00fc003807f14fd009e3fe82ab118a098c6d640259ac2427401240218ff61564461851107cd005638888b300f5003e0228a250036005401d878100be00040218a2d0506289c010800911ce356435386a5001e23a2010c01b00be0004021803b145a0a0c5138015142e0084063817f004e06042fd805f0002010c45987130a7a151c019813714361eec4bf8d6305f500ce29e85471ce1008600482e903e6008450d80eb004f3bfc50e40218f024c6a00ac01b00be0604512803b0036017c51688e900022b54473813b0506289c02380270d4a439c0078a151ac21d4c00a8c8515ba252c4fc8a1b124e058401080eb0b1a023444b92b309e9003e389833907d60ba4019899d15021f8400793a3007e13c407a8a44808f009c01d801b0002017c56a8a25145a487450b88e91dfa239c1cd83b7076a1a948738151143a14f42a384b51436179c23f8af51a861d843858081010a070c9518308807700045144023804600e609b803e80670ce413f899d11d10086197817f004220547ab80db070a01c2017c6a71c35009649e8d1f0049006e01a8e548003006c01780090002286405b800505ba014c516402f81e2000400d800900b227e494e801b0012000401980f08003016c72a801b00120c545168001018e00b41628919005e03243d7803b11d20e6c20d8415011205f402e8963140100be00d8e55000200b448c8a2d006210fc05188e70d0e1a742a39039017100065168a251caa1b0c00d88610142000450c8db9064600bc50d847f0f0e179c09580490d4a425c1654001814228b40228a251caa1b0c00d8861007227e43c48047009a140c50e85dd0002395c033892f142e3bac75e8687179a286c23f84a703f21d82026c9190156286c0268048808f395448c8a2d0062011c026c6870d3a151c4a240478062289400d8e55001201240238a1a8093179c10940479232011a01dc3bf11e100e648c82c500360024238868102fe23f450587af006217ec024401b80b6006a019c059123205fc1958bcb00760f2404b80df082e283c161811f041e0172017c09b0a9a0dc200dca2d1ab2009c01787a10e2239540198039179615ec07a801b009a008c09f863b0a8e15ac06d92cf008a231c41590850e9a0dac44f8064803703d42bd803b004e15d402b863b0aae15ac06d8045118e20ac1b581c10a7e04fc031801b106a029c27e40638f4206e441a8ca70e99015e07a857b0e22008c070889d087a1cec41a87fe809b1e8429e884100c500e602687a10e22015c5e580390af603d40348063004604fc2b592cf161220ac3a6889f0106019641a806480c70554031406982ea03d42bd803b0f4215d42ff82b702f61bcc415855701b620d427e813f113a432c29f40638e222274451853f075e079c23d404d809a01a45e581770af60f0c07a806302a62c3416e809c80d324640bf808b179601a42ab84e501b501a62bd88812599013629e854700462f2a019ca2d005e395436180270e4a21840228a170066286467383a3009a167c462937b20aa420428a89c6809b0e8c0228a1d10b21774462937b009a42048154033942e009c3d08711106a289c01989df0bd23d4450a88bb00b227e402688b3001a14f450d840b0386079c0fe8e0d0356118c5a4935b00e50136034804480670114019804d25ea01a650e843510b2395c8be8def11d1015e45988570a7a151c2fd8a130b8238b404a807713a501360268bcc8067151c48c804d128900be516806f005e39540138a1d008a140c2ee917d125e019c50c909700ae094c1bb80db118a1fcc8408a27073603b4019809f0121019e512833907d6019c5138069033a27e204fcaff0a7d026e2ba80d6811724645e6817f0bb615c42bd80db044600fa033c8090066003c4468aff233e14fc011855700ce036a034c0c90f5e01a48db856b105602ba037ca2d005e3954037804525ea1b0c4308a1d144a285c2818a1b22fa3bac42c847f1cae24bc640878712822b744a8806b0e1a25944e183730262158c46284a504b61114122834e80df00bc72a806f008a339c50e8a19142e140c1d185dd26f62314775908100d501be02289190aea287450b85030bba45f44978eeb00ae094c21a80db144e) (q (ReplayFast.packedGroup 4 0x286472a88e911ce0e8c3438a1705ba060429e8547007a04dc011913709f2091c07780130fa22724041814880172654003c035008a28b4003800900020fac5148011018e003c0188a1d0416002c8368fbb1dfa0d22007c0c7000228a4004801b001e0064459802b142e3bf400b40198036031c2fd859f000228a44fc879b02fe003c00483150d86288c3fa8019003e286c3de82db1e1e033c2f38a950f2e02041808c610c7623147f4836b011e3f2c3b1829500710066511801b018e05fc000800f001222ec18a8019142e2dec51d820f051e079c8db807d262211942738a968033003c00d8315001200642fd80011e56323431d864b0c921a54049852d1bde2e0200cc5fb0a8e1a5404985710ad20f02008c00f002200c450e80d515ae034c23b92fe8023003c0f18fff1176006c00887110f4a035456b880d11662a4c87480d31de24b8c50d90850102179c8b88fe900a900462cf800f1ffe285c0008a2914463bf40568c60800f28b40128007001e0104000801b0d8628a44ef89f90bd21e6c0088a1b001a28748be8ea3003100462f480270022008408388c70212043416440219cae0044010802f127a2b74474904b013100be3538078804b0604012402b8bf605fc45d832b051e28ec09981e700f90096003800f008200045148a2d13f2) (ReplayFast.packedGroup 3 0xc0008007008a001450c8a29145a003418a800900ea36e401688bb03c600a450d87990bce395c0d39097201e002c343869d12a200c4511853d1376151c4ae804b142e289c82180ba801b001451680011452001c50c80450006007400787991436003450e85030bba3b34855909700d5003e0028a2d000e000c00e8995001700040038a29000a28b472b8a19008a000c474909d1ab24e6c00a8a1d04163f8a001c003145a002c5168045001e0ba4000800715aa289450c8a29143a42a447483ab041642ac030400f808a00040218a29144a0a0c5138713000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312359 : (runProg 6 (evenMask 217) (s2312359,get4 s2312359 0) p2312359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h43 h58 h59 h60 h61 h64 h90 h107 h119 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312359 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z2771,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z977 u148 148),Z4036,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1622,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨Z474,(R u119 Z2895 119),Z474,Z474⟩,⟨(R u7 Z1113 7),Z4115,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1758,Z2379⟩,⟨⟨(R u6 Z641 6),Z3256,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1354,Z1905,(R u57 Z2493 57)⟩,⟨⟨(R Z786 u72 72),Z3517,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1506 u26 26),(R u57 (R u43 Z2067 43) 57),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2793,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,(R (R Z4055 u26 26) u90 90),Z999,Z999⟩,(R u1 Z1644 1),Z2306⟩,⟨⟨Z527,(R u121 Z2936 121),Z527,Z527⟩,⟨(R u119 (R u71 Z1156 71) 119),Z4142,(R u119 (R u71 Z1156 71) 119),(R u119 (R u71 Z1156 71) 119)⟩,Z1810,Z2396⟩,⟨⟨(R u70 Z677 70),(R Z3316 u124 124),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1392,(R u70 Z1946 70),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z832 65),Z3613,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1537,Z2122,Z2674⟩⟩,⟨⟨⟨Z368,(R u119 Z2839 119),Z368,Z368⟩,⟨Z1039,Z4073,Z1039,Z1039⟩,Z1687,Z2332⟩,⟨⟨Z568,Z3178,Z568,Z568⟩,⟨Z1202,Z4163,Z1202,Z1202⟩,Z1839,(R Z2434 u107 107)⟩,⟨⟨(R u71 Z717 71),Z3376,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,(R u71 Z1993 71),Z2581⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3691,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,Z1562,Z2166,Z2706⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2859,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z4094,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2357⟩,⟨⟨(R Z601 u5 5),(R Z3208 u125 125),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1258 121),(R Z1874 u5 5),Z2471⟩,⟨⟨Z752,Z3443,Z752,Z752⟩,(R Z1476 u125 125),(R Z2034 u8 8),(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨Z931,Z4017,Z931,Z931⟩,Z1582,(R u43 Z2228 43),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4041,Z984,Z984⟩,Z1626,Z2276⟩,⟨⟨Z486,Z2901,Z486,Z486⟩,⟨(R u7 Z1124 7),Z4119,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,(R u43 Z2383 43)⟩,⟨⟨(R u6 Z648 6),Z3293,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1369,(R u6 Z1915 6),(R u57 Z2502 57)⟩,⟨⟨Z792,Z3524,Z792,Z792⟩,Z1516,(R u57 (R u43 Z2076 43) 57),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2800,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,(R (R Z4059 u26 26) u90 90),Z1003,Z1003⟩,(R u1 Z1653 1),Z2313⟩,⟨⟨(R Z552 u140 140),(R u121 Z2943 121),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1174,Z4147,Z1174,Z1174⟩,(R Z1824 u164 164),Z2406⟩,⟨⟨(R u7 Z688 7),Z3320,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1406,(R u70 Z1951 70),Z2551⟩,⟨⟨Z840,Z3637,Z840,Z840⟩,Z1541,(R (R Z2143 u58 58) u170 170),Z2680⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u119 Z2844 119),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z4078,Z1048,Z1048⟩,Z1701,Z2337⟩,⟨⟨Z575,(R (R (R Z3184 u58 58) u64 64) u190 190),Z575,Z575⟩,(R Z1212 u72 72),Z1844,Z2444⟩,⟨⟨(R u71 Z726 71),Z3384,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1450 u61 61) u157 157),(R u119 (R u71 Z2000 71) 119),Z2588⟩,⟨⟨Z905,Z3749,Z905,Z905⟩,Z1566,(R u43 Z2181 43),(R (R Z2723 u55 55) u181 181)⟩⟩,⟨⟨⟨Z428,(R (R (R Z2883 u55 55) u64 64) u184 184),Z428,Z428⟩,⟨(R u70 Z1086 70),Z4098,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1733,Z2361⟩,⟨⟨Z610,(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),Z610,Z610⟩,Z1322,Z1880,Z2478⟩,⟨⟨(R Z761 u8 8),Z3470,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1480 u125 125),Z2042,(R u119 Z2626 119)⟩,⟨⟨Z942,Z4021,Z942,Z942⟩,Z1586,(R u60 (R u43 Z2233 43) 60),Z2757⟩⟩⟩,⟨⟨⟨⟨Z161,Z2784,Z161,Z161⟩,⟨Z989,Z4046,Z989,Z989⟩,Z1633,Z2283⟩,⟨⟨(R Z495 u3 3),(R u57 Z2926 57),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1142 71),Z4133,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1794 u67 67) u107 107),(R u43 Z2387 43)⟩,⟨⟨(R u70 Z661 70),Z3300,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1373,(R u6 Z1923 6),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z804 1),Z3551,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1528 u90 90),(R u57 Z2083 57),Z2660⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2804,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4064,Z1022,Z1022⟩,(R u65 Z1673 65),(R Z2323 u125 125)⟩,⟨⟨Z557,(R u121 Z2978 121),Z557,Z557⟩,⟨(R Z1184 u8 8),Z4152,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1831,Z2416⟩,⟨⟨(R u7 Z697 7),Z3327,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1423 u90 90) u124 124),(R u7 Z1965 7),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3651,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1546,Z2155,Z2689⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u119 Z2849 119),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z4084,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,Z2342⟩,⟨⟨Z579,Z3199,Z579,Z579⟩,(R u57 Z1229 57),Z1848,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z732 71),Z3390,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),Z2011,Z2592⟩,⟨⟨Z916,Z3816,Z916,Z916⟩,Z1571,(R (R (R u43 Z2193 43) u59 59) u171 171),(R u119 Z2729 119)⟩⟩,⟨⟨⟨Z448,(R u119 Z2887 119),Z448,Z448⟩,⟨(R u70 Z1095 70),Z4105,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1743 u66 66),Z2366⟩,⟨⟨Z618,(R u119 Z3242 119),Z618,Z618⟩,Z1336,Z1886,Z2482⟩,⟨⟨Z769,Z3491,Z769,Z769⟩,Z1485,Z2049,(R u119 Z2637 119)⟩,⟨⟨(R Z950 u67 67),Z4026,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1601,(R u60 Z2239 60),Z2761⟩⟩⟩,⟨⟨⟨⟨Z187,Z2788,Z187,Z187⟩,⟨Z993,(R (R Z4050 u26 26) u90 90),Z993,Z993⟩,Z1637,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z512,(R u121 Z2930 121),Z512,Z512⟩,⟨(R u71 Z1150 71),Z4138,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,Z2392⟩,⟨⟨(R u70 Z670 70),Z3310,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1381,(R u70 Z1938 70),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z821 65),Z3602,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1533 u90 90),(R u121 Z2107 121),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u119 Z2835 119),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4069,Z1032,Z1032⟩,(R u65 Z1681 65),(R Z2328 u125 125)⟩,⟨⟨Z563,(R u121 Z3038 121),Z563,Z563⟩,⟨Z1194,Z4157,Z1194,Z1194⟩,Z1835,(R Z2429 u107 107)⟩,⟨⟨(R u7 Z704 7),Z3359,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R u7 Z1976 7),Z2573⟩,⟨⟨Z884,Z3668,Z884,Z884⟩,Z1552,Z2161,(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u119 Z2855 119),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z4089,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2348⟩,⟨⟨Z590,Z3203,Z590,Z590⟩,(R u57 Z1235 57),Z1852,Z2465⟩,⟨⟨Z745,Z3417,Z745,Z745⟩,Z1462,Z2023,Z2610⟩,⟨⟨Z925,Z3866,Z925,Z925⟩,Z1576,(R u43 Z2224 43),(R u119 Z2738 119)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),(R u119 Z2891 119),(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨(R u70 Z1102 70),Z4109,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u43 Z1748 43),Z2371⟩,⟨⟨(R Z627 u69 69),(R u119 Z3246 119),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1346 u59 59) u155 155),Z1895,Z2486⟩,⟨⟨Z777,Z3500,Z777,Z777⟩,Z1497,(R Z2060 u72 72),Z2648⟩,⟨⟨Z959,(R (R Z4032 u26 26) u90 90),Z959,Z959⟩,(R (R Z1613 u64 64) u160 160),Z2260,Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z979,Z4037,Z979,Z979⟩,Z1623,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u43 Z478 43),Z2896,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1116 7),Z4116,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u43 Z1760 43),Z2380⟩,⟨⟨(R u6 Z642 6),(R u119 Z3257 119),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1360,(R u6 Z1909 6),(R u57 Z2496 57)⟩,⟨⟨(R Z787 u72 72),Z3519,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1509,(R u57 Z2070 57),Z2653⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2794,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,(R (R Z4056 u26 26) u90 90),Z1000,Z1000⟩,(R u1 Z1647 1),Z2307⟩,⟨⟨Z528,(R u121 Z2937 121),Z528,Z528⟩,⟨Z1163,Z4143,Z1163,Z1163⟩,Z1812,Z2398⟩,⟨⟨(R u70 Z679 70),Z3317,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u60 Z1393 60),(R u70 Z1947 70),Z2537⟩,⟨⟨(R u65 Z834 65),Z3632,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1538,(R (R Z2138 u58 58) u170 170),Z2676⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u119 Z2840 119),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z4075,Z1041,Z1041⟩,Z1693,Z2333⟩,⟨⟨Z569,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z569,Z569⟩,⟨Z1204,Z4164,Z1204,Z1204⟩,Z1840,Z2435⟩,⟨⟨(R u71 Z720 71),Z3378,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,(R u119 (R u71 Z1994 71) 119),Z2582⟩,⟨⟨Z898,Z3696,Z898,Z898⟩,Z1563,Z2167,Z2707⟩⟩,⟨⟨⟨Z417,Z2875,Z417,Z417⟩,⟨(R u6 Z1074 6),Z4095,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2358⟩,⟨⟨(R Z602 u5 5),(R Z3209 u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1260 121),(R Z1875 u5 5),Z2475⟩,⟨⟨Z755,Z3445,Z755,Z755⟩,(R Z1477 u125 125),(R Z2035 u8 8),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨Z933,Z4018,Z933,Z933⟩,Z1583,(R u60 (R u43 Z2229 43) 60),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2781,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4042,Z986,Z986⟩,Z1628,Z2278⟩,⟨⟨(R u43 Z487 43),Z2902,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u7 Z1127 7),Z4121,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2384⟩,⟨⟨(R u6 Z650 6),Z3294,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1370,(R u6 Z1918 6),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z795 1),Z3525,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,(R u57 (R u43 Z2078 43) 57),Z2657⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2801,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,(R (R Z4061 u26 26) u90 90),Z1004,Z1004⟩,(R u1 Z1659 1),Z2315⟩,⟨⟨(R Z553 u140 140),(R u121 Z2944 121),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1176,Z4148,Z1176,Z1176⟩,(R Z1825 u164 164),Z2410⟩,⟨⟨(R u7 Z691 7),Z3321,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1407,Z1952,Z2560⟩,⟨⟨Z845,Z3639,Z845,Z845⟩,Z1543,Z2145,Z2683⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u119 Z2845 119),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,Z2339⟩,⟨⟨Z576,Z3196,Z576,Z576⟩,(R Z1213 u72 72),Z1845,Z2450⟩,⟨⟨(R u71 Z727 71),Z3385,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2002 71),Z2589⟩,⟨⟨Z907,Z3750,Z907,Z907⟩,Z1567,(R u43 Z2183 43),(R (R (R Z2724 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨Z434,(R (R (R Z2884 u55 55) u64 64) u184 184),Z434,Z434⟩,⟨(R u70 Z1089 70),Z4100,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,Z2362⟩,⟨⟨Z612,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z612,Z612⟩,Z1327,Z1881,Z2479⟩,⟨⟨(R Z763 u8 8),Z3472,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1481,Z2043,(R u119 Z2627 119)⟩,⟨⟨(R Z945 u67 67),Z4023,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1587,Z2234,Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2785,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z990,Z4047,Z990,Z990⟩,Z1634,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z501,(R u57 Z2927 57),Z501,Z501⟩,⟨(R u71 Z1144 71),Z4134,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1796 u67 67) u107 107),(R u43 Z2388 43)⟩,⟨⟨(R u70 Z664 70),Z3304,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1374,(R u6 Z1924 6),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z806 1),Z3555,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1529 u90 90),(R u121 Z2096 121),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2805,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4065,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1675 65),(R Z2325 u125 125)⟩,⟨⟨Z559,(R u121 Z2980 121),Z559,Z559⟩,⟨(R Z1186 u8 8),Z4153,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1832,Z2418⟩,⟨⟨(R u7 Z700 7),Z3328,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1424 u90 90) u124 124),(R u7 Z1967 7),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z872,Z3661,Z872,Z872⟩,Z1547,Z2157,Z2692⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u119 Z2850 119),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,(R Z1715 u2 2),Z2343⟩,⟨⟨Z580,Z3200,Z580,Z580⟩,(R u57 Z1231 57),Z1849,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z735,Z3412,Z735,Z735⟩,Z1455,Z2017,Z2593⟩,⟨⟨(R Z919 u3 3),Z3817,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1572,(R (R (R u43 Z2194 43) u59 59) u171 171),(R u119 Z2730 119)⟩⟩,⟨⟨⟨Z451,(R u119 Z2888 119),Z451,Z451⟩,⟨(R u70 Z1097 70),Z4106,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1744 u66 66),Z2367⟩,⟨⟨Z619,Z3243,Z619,Z619⟩,Z1339,Z1889,Z2483⟩,⟨⟨Z771,Z3495,Z771,Z771⟩,Z1490,Z2051,(R u119 Z2639 119)⟩,⟨⟨Z951,Z4027,Z951,Z951⟩,(R (R Z1609 u64 64) u160 160),(R u60 Z2240 60),Z2762⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2790,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z995,(R (R Z4051 u26 26) u90 90),Z995,Z995⟩,Z1638,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u121 Z2932 121),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u119 (R u71 Z1152 71) 119),Z4139,(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z1152 71) 119)⟩,Z1800,(R u43 Z2393 43)⟩,⟨⟨(R u70 Z673 70),(R Z3311 u124 124),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 Z1382 60),(R u70 Z1940 70),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z824 65),Z3603,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R u121 Z2109 121),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u119 Z2836 119),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4070,Z1034,Z1034⟩,(R u65 Z1682 65),Z2329⟩,⟨⟨Z564,(R u121 Z3040 121),Z564,Z564⟩,⟨Z1196,Z4158,Z1196,Z1196⟩,Z1836,(R Z2430 u107 107)⟩,⟨⟨(R u7 Z706 7),Z3372,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1429,(R (R Z1979 u55 55) u167 167),Z2578⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3670,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1553,Z2163,(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u119 Z2856 119),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1067 6),Z4090,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,Z2351⟩,⟨⟨Z592,(R Z3205 u125 125),Z592,Z592⟩,(R Z1237 u26 26),Z1860,Z2467⟩,⟨⟨Z746,Z3420,Z746,Z746⟩,Z1465,Z2025,(R (R (R Z2615 u55 55) u59 59) u179 179)⟩,⟨⟨Z926,Z3868,Z926,Z926⟩,Z1578,(R u43 Z2225 43),(R u119 Z2742 119)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),(R u119 Z2892 119),(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,⟨(R u70 Z1103 70),Z4111,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,Z2372⟩,⟨⟨(R Z628 u69 69),Z3247,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R Z1900 u69 69),Z2487⟩,⟨⟨Z778,Z3501,Z778,Z778⟩,(R Z1502 u26 26),(R Z2061 u72 72),(R u60 Z2649 60)⟩,⟨⟨(R Z973 u148 148),Z4033,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1614,Z2262,Z2767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2777,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z980,Z4039,Z980,Z980⟩,Z1624,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u43 Z481 43),Z2897,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u7 Z1118 7),Z4117,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u43 Z1763 43),Z2381⟩,⟨⟨(R u6 Z644 6),(R Z3260 u125 125),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,(R u6 Z1912 6),(R u57 Z2497 57)⟩,⟨⟨(R Z789 u72 72),Z3521,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1510,(R u57 Z2072 57),Z2654⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2796,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,(R (R Z4057 u26 26) u90 90),Z1001,Z1001⟩,(R u1 Z1649 1),Z2309⟩,⟨⟨Z532,(R u121 Z2938 121),Z532,Z532⟩,⟨Z1170,Z4145,Z1170,Z1170⟩,(R Z1820 u164 164),(R u43 Z2399 43)⟩,⟨⟨Z682,Z3318,Z682,Z682⟩,(R u60 Z1394 60),(R u70 Z1949 70),Z2541⟩,⟨⟨(R u65 Z835 65),Z3633,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1539,(R (R Z2140 u58 58) u170 170),Z2677⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u119 Z2841 119),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z4076,Z1043,Z1043⟩,Z1695,Z2334⟩,⟨⟨Z572,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z572,Z572⟩,⟨Z1207,Z4167,Z1207,Z1207⟩,Z1841,Z2437⟩,⟨⟨(R u71 Z721 71),Z3380,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1445,(R u71 Z1997 71),Z2583⟩,⟨⟨Z902,Z3743,Z902,Z902⟩,Z1564,Z2168,(R (R (R Z2721 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨Z421,(R (R (R Z2880 u55 55) u64 64) u184 184),Z421,Z421⟩,⟨(R u6 Z1076 6),Z4096,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2359⟩,⟨⟨Z607,Z3211,Z607,Z607⟩,(R u121 Z1261 121),(R Z1876 u5 5),Z2476⟩,⟨⟨Z758,Z3446,Z758,Z758⟩,(R Z1478 u125 125),Z2038,(R u119 Z2621 119)⟩,⟨⟨Z935,Z4019,Z935,Z935⟩,Z1584,(R u43 Z2230 43),Z2755⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2782,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z987,Z4043,Z987,Z987⟩,Z1629,Z2280⟩,⟨⟨(R u43 Z490 43),Z2903,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R (R Z1132 u55 55) u151 151),Z4122,(R (R Z1132 u55 55) u151 151),(R (R Z1132 u55 55) u151 151)⟩,Z1778,Z2385⟩,⟨⟨(R u6 Z651 6),Z3298,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1371,(R u6 Z1920 6),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z798 1),Z3546,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,(R u57 (R u43 Z2080 43) 57),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2802,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,(R (R Z4062 u26 26) u90 90),Z1013,Z1013⟩,(R Z1661 u161 161),Z2317⟩,⟨⟨Z554,(R (R u121 Z2945 121) u125 125),Z554,Z554⟩,⟨Z1178,Z4149,Z1178,Z1178⟩,Z1827,Z2411⟩,⟨⟨(R u7 Z694 7),Z3323,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,Z1958,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z849,Z3641,Z849,Z849⟩,Z1544,Z2147,Z2685⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u119 Z2846 119),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,Z2340⟩,⟨⟨Z577,Z3197,Z577,Z577⟩,(R Z1214 u72 72),Z1846,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 Z729 71),Z3386,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1452 u61 61) u157 157),(R u119 (R u71 Z2003 71) 119),Z2590⟩,⟨⟨Z911,Z3756,Z911,Z911⟩,Z1569,(R u43 Z2185 43),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),(R (R Z2885 u64 64) u184 184),(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,⟨(R u70 Z1091 70),Z4101,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1741 u66 66),Z2363⟩,⟨⟨Z613,(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191),Z613,Z613⟩,Z1328,Z1883,Z2480⟩,⟨⟨Z766,Z3488,Z766,Z766⟩,Z1483,Z2045,Z2629⟩,⟨⟨(R Z947 u67 67),Z4024,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1590,(R u60 Z2235 60),Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2786,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z991,(R (R Z4048 u26 26) u90 90),Z991,Z991⟩,Z1635,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z503,(R u57 Z2928 57),Z503,Z503⟩,⟨(R u119 (R u71 Z1146 71) 119),Z4135,(R u119 (R u71 Z1146 71) 119),(R u119 (R u71 Z1146 71) 119)⟩,(R (R Z1797 u67 67) u107 107),(R u43 Z2389 43)⟩,⟨⟨(R u70 Z667 70),Z3305,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,(R u6 Z1925 6),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z808 1),Z3559,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1530 u90 90),(R u121 Z2098 121),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u119 Z2833 119),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4066,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1676 65),(R Z2326 u125 125)⟩,⟨⟨Z560,(R (R Z2998 u90 90) u124 124),Z560,Z560⟩,⟨Z1190,Z4154,Z1190,Z1190⟩,Z1833,Z2422⟩,⟨⟨(R u7 Z701 7),Z3351,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1425 u90 90) u124 124),(R u7 Z1971 7),Z2570⟩,⟨⟨Z875,Z3663,Z875,Z875⟩,Z1549,Z2158,(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u119 Z2853 119),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1060 6),Z4086,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1716 u2 2),Z2345⟩,⟨⟨Z581,Z3201,Z581,Z581⟩,(R u57 Z1232 57),Z1850,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z739,Z3413,Z739,Z739⟩,Z1457,Z2019,Z2594⟩,⟨⟨(R Z921 u3 3),Z3823,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1573,(R (R (R u43 Z2195 43) u59 59) u171 171),Z2732⟩⟩,⟨⟨⟨Z454,(R u119 Z2889 119),Z454,Z454⟩,⟨(R u70 Z1099 70),Z4107,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1745 u66 66),Z2368⟩,⟨⟨Z622,Z3244,Z622,Z622⟩,(R (R Z1344 u59 59) u155 155),Z1890,Z2484⟩,⟨⟨Z772,Z3496,Z772,Z772⟩,Z1491,Z2054,Z2644⟩,⟨⟨Z952,Z4030,Z952,Z952⟩,(R (R Z1610 u64 64) u160 160),(R u60 Z2242 60),Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2791,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z997,(R (R Z4052 u26 26) u90 90),Z997,Z997⟩,Z1639,Z2303⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R u121 Z2933 121),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨(R u71 Z1153 71),Z4140,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1801,(R u43 Z2394 43)⟩,⟨⟨(R u70 Z674 70),(R Z3312 u124 124),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1384 60),(R u70 Z1941 70),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z826 65),Z3610,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1535,(R Z2112 u107 107),Z2666⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u119 Z2837 119),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4071,Z1035,Z1035⟩,(R u65 Z1684 65),Z2330⟩,⟨⟨Z565,(R (R Z3050 u107 107) u124 124),Z565,Z565⟩,⟨Z1198,Z4160,Z1198,Z1198⟩,Z1837,(R Z2431 u107 107)⟩,⟨⟨(R Z709 u143 143),Z3373,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1430,(R u71 Z1988 71),Z2579⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z3689,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,Z1555,Z2164,(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u119 Z2857 119),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1069 6),Z4091,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2353⟩,⟨⟨Z596,(R Z3206 u125 125),Z596,Z596⟩,(R u121 Z1255 121),Z1866,Z2468⟩,⟨⟨Z749,Z3424,Z749,Z749⟩,Z1466,Z2028,(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨Z928,Z4015,Z928,Z928⟩,Z1579,(R u60 (R u43 Z2226 43) 60),Z2745⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),(R u119 Z2893 119),(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨Z1105,Z4112,Z1105,Z1105⟩,(R u43 Z1751 43),Z2374⟩,⟨⟨(R Z631 u69 69),(R u119 Z3254 119),(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R Z1901 u69 69),Z2488⟩,⟨⟨Z781,Z3505,Z781,Z781⟩,(R Z1503 u26 26),(R Z2062 u72 72),Z2650⟩,⟨⟨(R Z975 u148 148),Z4034,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1616,Z2264,Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4040,Z981,Z981⟩,Z1625,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u43 Z484 43),Z2900,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u7 Z1122 7),Z4118,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1769 u3 3),Z2382⟩,⟨⟨(R u6 Z647 6),Z3292,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1366,(R u6 Z1914 6),(R u57 Z2499 57)⟩,⟨⟨(R Z791 u72 72),Z3522,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1511,(R u57 Z2074 57),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2797,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1002,(R (R Z4058 u26 26) u90 90),Z1002,Z1002⟩,(R u1 Z1650 1),Z2311⟩,⟨⟨(R Z550 u140 140),(R u121 Z2942 121),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1172,Z4146,Z1172,Z1172⟩,(R Z1823 u164 164),(R u43 Z2401 43)⟩,⟨⟨Z686,Z3319,Z686,Z686⟩,(R u60 Z1395 60),(R u70 Z1950 70),Z2547⟩,⟨⟨(R u65 Z837 65),Z3635,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1540,(R (R Z2141 u58 58) u170 170),Z2679⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u119 Z2843 119),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z4077,Z1045,Z1045⟩,Z1696,Z2335⟩,⟨⟨Z574,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z574,Z574⟩,(R Z1210 u72 72),Z1842,Z2439⟩,⟨⟨(R u71 Z723 71),Z3382,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1449 u157 157),(R u71 Z1999 71),Z2586⟩,⟨⟨Z903,Z3746,Z903,Z903⟩,Z1565,Z2169,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨Z425,(R (R (R Z2881 u55 55) u64 64) u184 184),Z425,Z425⟩,⟨(R u6 Z1077 6),Z4097,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2360⟩,⟨⟨Z609,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),Z609,Z609⟩,(R Z1263 u90 90),Z1879,Z2477⟩,⟨⟨(R Z760 u8 8),Z3469,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1479 u125 125),Z2039,(R u119 Z2625 119)⟩,⟨⟨Z939,Z4020,Z939,Z939⟩,Z1585,(R u60 (R u43 Z2231 43) 60),Z2756⟩⟩⟩,⟨⟨⟨⟨Z141,Z2783,Z141,Z141⟩,⟨Z988,Z4044,Z988,Z988⟩,Z1632,Z2281⟩,⟨⟨(R u43 Z493 43),Z2911,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u71 Z1139 71),Z4132,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2386⟩,⟨⟨(R u6 Z653 6),Z3299,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1372,(R u6 Z1921 6),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z800 1),Z3550,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1523,(R u57 Z2081 57),Z2659⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2803,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1019,Z4063,Z1019,Z1019⟩,(R u65 Z1670 65),Z2320⟩,⟨⟨Z556,(R u121 Z2977 121),Z556,Z556⟩,⟨Z1181,Z4151,Z1181,Z1181⟩,Z1829,Z2412⟩,⟨⟨(R u7 Z695 7),Z3325,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R u7 Z1962 7),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z858,Z3642,Z858,Z858⟩,Z1545,Z2154,Z2686⟩⟩,⟨⟨⟨(R Z391 u137 137),(R u119 Z2847 119),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1054 u69 69),Z4083,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1707,Z2341⟩,⟨⟨Z578,Z3198,Z578,Z578⟩,Z1216,Z1847,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 Z730 71),Z3388,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),(R u119 (R u71 Z2004 71) 119),Z2591⟩,⟨⟨Z913,Z3757,Z913,Z913⟩,Z1570,(R (R (R u43 Z2191 43) u59 59) u171 171),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),(R u119 Z2886 119),(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,⟨(R u70 Z1093 70),Z4102,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1742 u66 66),Z2365⟩,⟨⟨Z616,(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191),Z616,Z616⟩,Z1334,Z1884,Z2481⟩,⟨⟨Z768,Z3489,Z768,Z768⟩,Z1484,Z2048,(R u119 Z2633 119)⟩,⟨⟨(R Z949 u67 67),Z4025,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1592,(R u60 Z2237 60),Z2760⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2787,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z992,(R (R Z4049 u26 26) u90 90),Z992,Z992⟩,Z1636,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z506,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z506,Z506⟩,⟨(R u71 Z1148 71),Z4136,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1798 u67 67) u107 107),Z2390⟩,⟨⟨(R u70 Z668 70),Z3306,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1380,(R u70 Z1935 70),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z809 1),Z3599,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1532 u90 90),(R u121 Z2100 121),Z2663⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u119 Z2834 119),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1031,Z4068,Z1031,Z1031⟩,(R u65 Z1679 65),(R Z2327 u125 125)⟩,⟨⟨Z561,(R u121 Z3036 121),Z561,Z561⟩,⟨Z1191,Z4156,Z1191,Z1191⟩,Z1834,Z2424⟩,⟨⟨(R u7 Z703 7),Z3352,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1427 u90 90) u124 124),(R u7 Z1973 7),Z2571⟩,⟨⟨Z878,Z3665,Z878,Z878⟩,Z1550,Z2160,(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u119 Z2854 119),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1718 u2 2),Z2346⟩,⟨⟨Z586,Z3202,Z586,Z586⟩,(R u57 Z1234 57),Z1851,Z2464⟩,⟨⟨Z742,Z3415,Z742,Z742⟩,Z1460,Z2022,Z2604⟩,⟨⟨(R Z924 u3 3),Z3854,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1575,Z2223,Z2736⟩⟩,⟨⟨⟨Z460,(R u119 Z2890 119),Z460,Z460⟩,⟨(R u70 Z1100 70),Z4108,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2369⟩,⟨⟨Z625,(R u119 Z3245 119),Z625,Z625⟩,(R (R Z1345 u59 59) u155 155),Z1892,Z2485⟩,⟨⟨Z775,Z3498,Z775,Z775⟩,Z1496,(R Z2059 u72 72),Z2647⟩,⟨⟨Z954,Z4031,Z954,Z954⟩,(R (R Z1612 u64 64) u160 160),(R u60 Z2243 60),Z2765⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2792,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z998,(R (R Z4054 u26 26) u90 90),Z998,Z998⟩,Z1640,Z2304⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u121 Z2934 121),(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨(R u119 (R u71 Z1155 71) 119),Z4141,(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z1155 71) 119)⟩,Z1804,(R u43 Z2395 43)⟩,⟨⟨(R u70 Z676 70),(R Z3315 u124 124),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1385 60),(R u70 Z1944 70),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z830 65),Z3611,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1536,Z2117,(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u119 Z2838 119),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1037,Z4072,Z1037,Z1037⟩,(R u65 Z1685 65),Z2331⟩,⟨⟨Z567,Z3158,Z567,Z567⟩,⟨Z1200,Z4161,Z1200,Z1200⟩,Z1838,(R Z2433 u107 107)⟩,⟨⟨(R u71 Z714 71),Z3375,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,(R u71 Z1991 71),Z2580⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3690,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1561,Z2165,Z2700⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u119 Z2858 119),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4093,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2356⟩,⟨⟨Z599,(R Z3207 u125 125),Z599,Z599⟩,(R u121 Z1257 121),Z1869,Z2469⟩,⟨⟨Z751,Z3441,Z751,Z751⟩,Z1468,(R Z2033 u8 8),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z929,(R (R Z4016 u26 26) u90 90),Z929,Z929⟩,Z1581,(R u43 Z2227 43),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),(R u119 Z2894 119),(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨Z1110,Z4114,Z1110,Z1110⟩,(R u43 Z1754 43),Z2377⟩,⟨⟨Z633,(R u119 Z3255 119),Z633,Z633⟩,Z1353,(R Z1902 u69 69),(R u57 Z2490 57)⟩,⟨⟨Z784,Z3506,Z784,Z784⟩,(R Z1504 u26 26),Z2064,Z2651⟩,⟨⟨(R Z976 u148 148),Z4035,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1617,Z2267,Z2770⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312359 ok2312359)
