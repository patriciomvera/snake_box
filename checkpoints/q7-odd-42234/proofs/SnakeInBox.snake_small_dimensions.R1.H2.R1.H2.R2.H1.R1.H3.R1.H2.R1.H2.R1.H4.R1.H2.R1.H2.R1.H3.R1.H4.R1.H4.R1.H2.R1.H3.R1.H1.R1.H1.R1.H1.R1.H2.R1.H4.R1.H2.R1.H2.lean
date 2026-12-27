import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1080995317913796782) (lf 548869) (lf 548869)) (node (lf 56627600613411) (lf 14362402902) (lf 56627600613411) (lf 56627600613411)) (lf 17248542909) (lf 123709622509769)) (node (node (lf 647215) (lf 16980484317) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 56629748359235) (lf 6376054815)) (node (node (lf 118208171532435) (lf 3293473) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855234388183685070992) (lf 16107913328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 130307766132901)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 8265082710607389065360) (lf 1941613))) (node (node (node (lf 1089541) (lf 141303419363561) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 16912539772) (lf 100617059360931) (lf 100617059360931)) (lf 855787295642878112) (lf 9150593986187843240136)) (node (node (lf 663569) (lf 141303956250849) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 125356540198966) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 53332690051153)) (node (node (lf 14564139157) (lf 3211569) (lf 14564139157) (lf 14564139157)) (node (lf 33538930286613) (lf 136354877866086) (lf 33538930286613) (lf 33538930286613)) (lf 14027432133) (lf 495452590436827174)) (node (node (lf 15100813471) (lf 1187973) (lf 15100813471) (lf 15100813471)) (lf 34638576115755) (lf 51133264076869) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 9445818464106941382832) (lf 1368199) (lf 1368199)) (node (lf 2066251531580122365960) (lf 1786001) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 13624713411) (lf 12839492374438441811996)) (node (node (lf 10403094675) (lf 3178761) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 138550948364346) (lf 7449485359) (lf 7449485359)) (lf 396360752573218824) (lf 141302345474257)) (node (node (lf 981871590655615122) (lf 3178821) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930791) (lf 14027448523) (lf 132506789404841)) (node (node (lf 11476967587) (lf 1785989) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227884572) (lf 52232775720983) (lf 139104396091565))) (node (node (node (lf 1417361) (lf 2072811) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 100066832859176) (lf 128105521225897) (lf 128105521225897)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 14295474325) (lf 3178773) (lf 14295474325) (lf 14295474325)) (node (lf 16040583343) (lf 128657088397396) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 6913024067)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (lf 104465886920854) (lf 62127843418185) (lf 8855486620552901755048)) (node (node (lf 99517145063587) (lf 1187847) (lf 99517145063587) (lf 99517145063587)) (lf 4228341807) (lf 122060220711062) (lf 7584210991)))) (node (node (node (node (lf 548899) (lf 1974385) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 15033491552) (lf 56628003266595) (lf 56628003266595)) (lf 12819243169) (lf 14564384969)) (node (node (lf 1695889) (lf 7449862207) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 125356405981236) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 10805764245) (lf 3309861) (lf 10805764245) (lf 10805764245)) (node (lf 3557187603) (lf 126458870415456) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 129757943210148)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (lf 16711622837) (lf 5839167571) (lf 62129722712109))) (node (node (node (lf 565253) (lf 141303419347177) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 12080783412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1153025970560958624) (lf 14967070923)) (node (node (lf 1712273) (lf 1157563659344281824) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 136351656640566) (lf 11611234469) (lf 11611234469)) (lf 8486430125394151096454) (lf 436900847076114464)) (node (node (lf 972878684649324680) (lf 3227961) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 270246767524986900) (lf 138554169589866) (lf 270246767524986900) (lf 270246767524986900)) (lf 15906480325) (lf 131407143297191)) (node (node (lf 1843361) (lf 12080685108) (lf 1843361) (lf 1843361)) (lf 270248416591036442) (lf 396363501956268052) (lf 139104396091627))) (node (node (node (lf 9740205138888510980100) (lf 679987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 252227970163589128) (lf 15302008932) (lf 252227970163589128) (lf 252227970163589128)) (lf 46734143692867) (lf 123709890977997)) (node (node (lf 46731190509587) (lf 3178765) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (lf 119311039013063) (lf 141302345441441)) (node (node (lf 4093878299) (lf 3162439) (lf 4093878299) (lf 4093878299)) (lf 34638307581975) (lf 13893198023) (lf 136905372803301)) (node (node (lf 29139809902627) (lf 15301910628) (lf 29139809902627) (lf 29139809902627)) (lf 16980091067) (lf 52232641372183) (lf 9298240007368016167084))) (node (node (node (lf 1417373) (lf 1925307) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 117659019165736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 8265136760400524181660)) (node (node (lf 1237015) (lf 3162391) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 14631485526) (lf 62125695672361) (lf 62125695672361)) (lf 113813212455107) (lf 106993846205060452603936802)) (node (node (lf 14832607389) (lf 3178845) (lf 14832607389) (lf 14832607389)) (lf 66524279136297) (lf 101553901283135817486237712) (lf 1925227)) (node (node (lf 125906229436579) (lf 11275395112) (lf 125906229436579) (lf 125906229436579)) (lf 11732412989545260630046) (lf 66526426882133) (lf 7449960495)))) (node (node (node (node (lf 1597573) (lf 62129789829200) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 15436144742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12685090977) (lf 15101272277)) (node (node (lf 1433759) (lf 7382745150) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 136351522422836) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217821735768159698950) (lf 122610245099679)) (node (node (lf 10805764233) (lf 3326247) (lf 10805764233) (lf 10805764233)) (node (lf 3959840803) (lf 138553498501216) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 1892455)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (lf 1515689) (lf 5839151123) (lf 68726792478797))) (node (node (node (lf 1613957) (lf 132507057660081) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 12483436602) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5033730115) (lf 53332555767885)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 15906250925) (lf 117660227125306) (lf 15906250925) (lf 15906250925)) (lf 40136939708425) (lf 141302345490653)) (node (node (lf 32437539397651) (lf 3277117) (lf 32437539397651) (lf 32437539397651)) (lf 103915996881045) (lf 5436465227) (lf 127558852591782)) (node (node (lf 3422855203) (lf 12483338298) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 121510330671253) (lf 130307900350669))) (node (node (node (lf 368657) (lf 141303956185273) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 15704662122) (lf 92919941079177) (lf 92919941079177)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 10182981046450943836164) (lf 3293453) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702695) (lf 131954818023496) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 9445746397716005126304)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (lf 279253966913847318) (lf 16040714439) (lf 136904835899561)) (node (node (lf 55528357437477) (lf 15704563818) (lf 55528357437477) (lf 55528357437477)) (lf 12685058221) (lf 423386749323493398) (lf 9298240007367613317292))) (node (node (node (lf 253969) (lf 68726792364093) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 126455112319016) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 9298167940976408625308)) (node (node (lf 10256777031044682629126) (lf 3162395) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879702701) (lf 128657222615126) (lf 11879702701) (lf 11879702701)) (lf 129207314784459) (lf 55531981545509)) (node (node (lf 4228128799) (lf 3211615) (lf 4228128799) (lf 4228128799)) (lf 12416639157) (lf 132505178595533) (lf 61030076801099)) (node (node (lf 125906229502117) (lf 12214919222) (lf 125906229502117) (lf 125906229502117)) (lf 12819292335) (lf 53332287332425) (lf 132507192090855)))) (node (node (node (node (lf 1335443) (lf 62129655382064) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 16107233392) (lf 127004935774371) (lf 127004935774371)) (lf 17248526497) (lf 136904298930377)) (node (node (lf 1187857) (lf 17249050873) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 116560447045686) (lf 7315234859) (lf 7315234859)) (lf 118211393167559) (lf 1008928926440472734)) (node (node (lf 10805747849) (lf 3260715) (lf 10805747849) (lf 10805747849)) (node (lf 31339638579221) (lf 136354743648356) (lf 31339638579221) (lf 31339638579221)) (lf 14027432139) (lf 60480052543558)) (node (node (lf 1297054836638056464) (lf 1106053) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1531963) (lf 48933972369429) (lf 62129722662957))) (node (node (node (lf 319495) (lf 9445818464107210014928) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 14228267092) (lf 26940786663433) (lf 26940786663433)) (lf 5570617411) (lf 68725987057693)) (node (node (lf 5570224147) (lf 3285391) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 3246987285079943315464) (lf 141302345490593)) (node (node (lf 120407194837147) (lf 3244351) (lf 120407194837147) (lf 120407194837147)) (lf 101167217803412) (lf 6375989323) (lf 128108608659657)) (node (node (lf 6644097059) (lf 14228168788) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 118761551593620) (lf 139104396091621))) (node (node (node (lf 630813) (lf 140754200232120) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 16644186232) (lf 128104447402121) (lf 128104447402121)) (lf 97926090784102505085681668) (lf 123709890928845)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 14631469140) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769540) (lf 7181475939)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (lf 104465954168998) (lf 53331750412361) (lf 132506789159081)) (node (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16980091037) (lf 122060287959238) (lf 7584211047))) (node (node (node (lf 385031) (lf 68726725247036) (lf 385031) (lf 385031)) (node (lf 10994736881380318609451) (lf 138549740404776) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8412670172895966150788) (lf 53332690001951)) (node (node (lf 12282224791) (lf 3178785) (lf 12282224791) (lf 12282224791)) (node (lf 11879686313) (lf 15034171488) (lf 11879686313) (lf 11879686313)) (lf 129207314768067) (lf 55531914428452)) (node (node (lf 6375596059) (lf 3195235) (lf 6375596059) (lf 6375596059)) (lf 12416639145) (lf 123709085556937) (lf 495455339819909162)) (node (node (lf 8412526040113556504708) (lf 13422878792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 860289795624386718) (lf 123709622509781) (lf 132507192058031))))) (node (node (node (node (node (lf 286727) (lf 1080995317913600174) (lf 286727) (lf 286727)) (node (lf 30239724216359) (lf 1785863) (lf 30239724216359) (lf 30239724216359)) (lf 12819308721) (lf 136904298930391)) (node (node (lf 9961593105864873607174) (lf 16980484285) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 117659824472116) (lf 102816082649251) (lf 102816082649251)) (lf 47834058006599) (lf 12913153249393488019486)) (node (node (lf 118209782145171) (lf 3178789) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 16644784248) (lf 3691421747) (lf 3691421747)) (lf 5436448843) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 16711622839) (lf 8855378520966094717072) (lf 62129722712165))) (node (node (node (lf 73733) (lf 132507192074417) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 11274616849) (lf 127005338427555) (lf 127005338427555)) (lf 1153025970829459632) (lf 14967087323)) (node (node (lf 1187977) (lf 17249018097) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 126456051843126) (lf 7315234853) (lf 7315234853)) (lf 127008023044291) (lf 53332690018385)) (node (node (lf 828750302433935496) (lf 3309873) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 31339638464533) (lf 138553901154406) (lf 31339638464533) (lf 31339638464533)) (lf 14832771277) (lf 131407277777095)) (node (node (lf 1319069) (lf 11274616837) (lf 1319069) (lf 1319069)) (lf 279256166205636650) (lf 51132995510293) (lf 110016382146554406048989228))) (node (node (node (lf 1630343) (lf 9445818463007429755056) (lf 1630343) (lf 1630343)) (node (lf 252227970163589156) (lf 15033171985) (lf 252227970163589156) (lf 252227970163589156)) (lf 13624729795) (lf 12839492374438441746460)) (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (lf 114912455614661) (lf 123709890896033)) (node (node (lf 981886983952629915) (lf 3195205) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638441930775) (lf 14027448519) (lf 136904835915977)) (node (node (lf 11476983971) (lf 15033171973) (lf 11476983971) (lf 11476983971)) (lf 12685107381) (lf 52232641470535) (lf 139104127590605))) (node (node (node (lf 1679505) (lf 2072795) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 14295670933) (lf 3195157) (lf 14295670933) (lf 14295670933)) (node (lf 8781505959783715651750) (lf 131955623329876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 6913024035)) (node (node (lf 14832378013) (lf 3162451) (lf 14832378013) (lf 14832378013)) (lf 1515577) (lf 62128917192781) (lf 9150634525732254580904)) (node (node (lf 125905424130211) (lf 1105937) (lf 125905424130211) (lf 125905424130211)) (lf 4228341791) (lf 1777753) (lf 7449960551)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856946257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 15301640199) (lf 56628540137507) (lf 56628540137507)) (lf 17248542897) (lf 16711885015)) (node (node (lf 1302663) (lf 901214) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 126455917625396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 10134659209) (lf 3211559) (lf 10134659209) (lf 10134659209)) (node (lf 3959873587) (lf 128657893703776) (lf 3959873587) (lf 3959873587)) (lf 5436448837) (lf 127558718357668)) (node (node (lf 12819095707) (lf 3342703) (lf 12819095707) (lf 12819095707)) (lf 12416622761) (lf 5704933443) (lf 68726792478821))) (node (node (node (lf 1122437) (lf 132507057856689) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 12214255633) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153024871049330848) (lf 14967070875)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (lf 8486466157489704943750) (lf 436900846807679008)) (node (node (lf 972878685320429704) (lf 3277113) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 252230719546621972) (lf 136355548954736) (lf 252230719546621972) (lf 252230719546621972)) (lf 15906611405) (lf 130857454854342)) (node (node (lf 1335331) (lf 12214255621) (lf 1335331) (lf 1335331)) (lf 279255615845777434) (lf 414379549934518292) (lf 132507057873101))) (node (node (node (lf 13490266249) (lf 6577340466) (lf 13490266249) (lf 13490266249)) (node (lf 252227970163572744) (lf 15435874321) (lf 252227970163572744) (lf 252227970163572744)) (lf 55530236715075) (lf 139103322218715)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 125357748158536) (lf 7449468967) (lf 7449468967)) (lf 128107132035271) (lf 9445746397716005191888)) (node (node (lf 6241361947) (lf 3211591) (lf 6241361947) (lf 6241361947)) (lf 279253966913945638) (lf 14966972619) (lf 132506789388489)) (node (node (lf 55528088969251) (lf 15435874309) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 423386749323591750) (lf 8855504637150434525356))) (node (node (node (lf 1679517) (lf 1794235) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 14631108648) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 9298167940976811344028)) (node (node (lf 47832446984211) (lf 3211543) (lf 47832446984211) (lf 47832446984211)) (node (lf 11215841098488869093392) (lf 123159664394326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416455883) (lf 1876069)) (node (node (lf 8117414157133615939732) (lf 3195229) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119913) (lf 101553901350691461298487312) (lf 61030211084387)) (node (node (lf 99517413531813) (lf 12080021511) (lf 99517413531813) (lf 99517413531813)) (lf 12819325111) (lf 53332287348809) (lf 7449927759)))) (node (node (node (node (lf 1204359) (lf 62129789829168) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 15704342535) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17248526521) (lf 136903762026697)) (node (node (lf 1695903) (lf 7382745150) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 1008928926708973774)) (node (node (lf 14563942551) (lf 3162411) (lf 14563942551) (lf 14563942551)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 61029808365639)) (node (node (lf 14966841503) (lf 57349) (lf 14966841503) (lf 14966841503)) (lf 16711622825) (lf 12470386349580669698066) (lf 68726792478765))) (node (node (node (lf 1105927) (lf 141303419314385) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 13422362641) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 68725987057749)) (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 14631256122) (lf 12684992677) (lf 12684992677)) (lf 44535120453641) (lf 123710025212065)) (node (node (lf 1270031589472165906) (lf 3309885) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 846777897163456660) (lf 5436465223) (lf 130857387475110)) (node (node (lf 6644080675) (lf 13422362629) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 120960776315076) (lf 130307900350637))) (node (node (node (lf 630801) (lf 136904835801273) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 16107044881) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 121510733455517)) (node (node (lf 10537312403) (lf 3326221) (lf 10537312403) (lf 10537312403)) (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 9445746397715736690848)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (lf 279253416822489110) (lf 16040845519) (lf 128108474212521)) (node (node (lf 55528894308389) (lf 16107044869) (lf 55528894308389) (lf 55528894308389)) (lf 12685058205) (lf 122610110881943) (lf 1957999))) (node (node (node (lf 385041) (lf 8389492828) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 7822338331541218279556) (lf 1826911)) (node (node (lf 10671546515) (lf 3195163) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 131955757547606) (lf 11879702697) (lf 11879702697)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 6375612447) (lf 3277151) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 123709085573321) (lf 61030076801067)) (node (node (lf 6641602578041397330052) (lf 12482723847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819292319) (lf 66526963769429) (lf 132507192090831)))) (node (node (node (node (lf 1597587) (lf 141303419363565) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 16643981319) (lf 100617059377319) (lf 100617059377319)) (lf 17248493745) (lf 15101272265)) (node (node (lf 139273) (lf 141304224686305) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 117659958689846) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 1004422578034032798)) (node (node (lf 12416458901) (lf 3309867) (lf 12416458901) (lf 12416458901)) (node (lf 33538661834789) (lf 138553766936676) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 60480052543526)) (node (node (lf 10805829789) (lf 139269) (lf 10805829789) (lf 10805829789)) (lf 34638710399027) (lf 51132995625029) (lf 68727060930637))) (node (node (node (lf 581639) (lf 9445818464107210014896) (lf 581639) (lf 581639)) (node (lf 31338833174537) (lf 14362001425) (lf 31338833174537) (lf 31338833174537)) (lf 6644359235) (lf 68725718556749)) (node (node (lf 5570256915) (lf 3293443) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 360328107062231048) (lf 123709890961617)) (node (node (lf 120407060603027) (lf 3277119) (lf 120407060603027) (lf 120407060603027)) (lf 103366241058964) (lf 6375989319) (lf 128108608659625)) (node (node (lf 6644129827) (lf 14362001413) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 120960574849172) (lf 132507057823949))) (node (node (node (lf 630829) (lf 136904768684216) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 16912449553) (lf 128104984289445) (lf 128104984289445)) (lf 97926681079912863791333380) (lf 139103322218709)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 123159530176596) (lf 16040452267) (lf 16040452267)) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (lf 104465954168982) (lf 62127843434569) (lf 136904835670185)) (node (node (lf 88255274414894044026257412) (lf 16912449541) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298010295745849426076) (lf 122060287959190) (lf 62129856897103))) (node (node (node (lf 647175) (lf 68726725247036) (lf 647175) (lf 647175)) (node (lf 96218878664867) (lf 100067638165556) (lf 96218878664867) (lf 96218878664867)) (lf 8412670172896167501956) (lf 6510338127)) (node (node (lf 14429708439) (lf 3211553) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833321) (lf 15302606948) (lf 132503030833321) (lf 132503030833321)) (lf 981897982156300482) (lf 486444291670442020)) (node (node (lf 4228112407) (lf 3228003) (lf 4228112407) (lf 4228112407)) (lf 1515703) (lf 132505178579145) (lf 495454789460115498)) (node (node (lf 8412526040113757855876) (lf 14227767303) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819341497) (lf 119311441764553) (lf 131407411994831))))) (node (node (node (node (node (lf 286739) (lf 1080995317645164718) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 1785991) (lf 56628003282983) (lf 56628003282983)) (lf 12819308705) (lf 15101272279)) (node (node (lf 1302673) (lf 16980353213) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 14631206964) (lf 129204361715875) (lf 129204361715875)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 118209782210711) (lf 3195173) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 16913219708) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 130307497435301)) (node (node (lf 12819112095) (lf 3162479) (lf 12819112095) (lf 12819112095)) (lf 12416622761) (lf 8855446076609906966672) (lf 68727060930667))) (node (node (node (lf 172037) (lf 141303419363537) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 11275477032) (lf 127005875298467) (lf 127005875298467)) (lf 1153025970829459616) (lf 14832853195)) (node (node (lf 1319057) (lf 17249018081) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 128655075131446) (lf 7315365933) (lf 7315365933)) (lf 127008023109831) (lf 436900847076180048)) (node (node (lf 972865490509791368) (lf 3178809) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 33538661720085) (lf 131957099724906) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 131407277777063)) (node (node (lf 15100813469) (lf 11275378728) (lf 15100813469) (lf 15100813469)) (lf 279256166205636634) (lf 414379549934633028) (lf 110016824881924623630434348))) (node (node (node (lf 1122313) (lf 811091) (lf 1122313) (lf 1122313)) (node (lf 216195324652584968) (lf 15033573472) (lf 216195324652584968) (lf 216195324652584968)) (lf 111063963566275) (lf 12839492372788570325020)) (node (node (lf 84672462880915) (lf 3227913) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 117661166649416) (lf 4228243499) (lf 4228243499)) (lf 119310502125765) (lf 141302345474209)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (lf 34638307680295) (lf 14966989007) (lf 136904835915945)) (node (node (lf 93469629776035) (lf 15033475168) (lf 93469629776035) (lf 93469629776035)) (lf 12685107373) (lf 52232641470487) (lf 139104127590573))) (node (node (node (lf 1417349) (lf 2072763) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 109962437656616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (lf 1486230763086635074) (lf 7181459523)) (node (node (lf 12684861589) (lf 3227987) (lf 12684861589) (lf 12684861589)) (lf 31339772813353) (lf 62128917192777) (lf 9150666052579047833768)) (node (node (lf 99517413499043) (lf 1187975) (lf 99517413499043) (lf 99517413499043)) (lf 4228309039) (lf 53332287348821) (lf 61030076833839)))) (node (node (node (node (lf 1204357) (lf 62129856946225) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 15301927012) (lf 56628540203047) (lf 56628540203047)) (lf 17248542881) (lf 123709622493385)) (node (node (lf 1433735) (lf 901182) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 128654940913716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98530627489893313900199942) (lf 123710025162911)) (node (node (lf 12416376981) (lf 3227943) (lf 12416376981) (lf 12416376981)) (node (lf 3691405347) (lf 131956428636256) (lf 3691405347) (lf 3691405347)) (lf 6241787981) (lf 129757741613220)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 5704933395) (lf 59930565189709))) (node (node (node (lf 1220741) (lf 141303419347153) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 12215001142) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1597507) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 109963645616186) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 436899747296051232)) (node (node (lf 972878685320413320) (lf 3309881) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 270245118056103956) (lf 138554572243056) (lf 270245118056103956) (lf 270245118056103956)) (lf 8707854109071898132676) (lf 130857454854310)) (node (node (lf 2617548835) (lf 12214902838) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 121510599237829) (lf 132507057873069))) (node (node (node (lf 7379454313395251101828) (lf 2039929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 15436226662) (lf 97318121824421) (lf 97318121824421)) (lf 46734412128323) (lf 123709890977949)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (lf 128107668906183) (lf 8302034753247350751392)) (node (node (lf 2214830101) (lf 3227975) (lf 2214830101) (lf 2214830101)) (lf 279253966913945622) (lf 16040714443) (lf 132506789388457)) (node (node (lf 55528894275619) (lf 15436128358) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 423386749323591702) (lf 9298240007368015970476))) (node (node (node (lf 1679533) (lf 138554170359994) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 123156577386536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 9298167940976811278492)) (node (node (lf 47832447049751) (lf 3227927) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124826914795126800) (lf 125358687682646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (lf 1405154423445291048) (lf 114912858317001) (lf 61030211084331)) (node (node (lf 125905692598437) (lf 12080701492) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 66526963769431) (lf 7449927727)))) (node (node (node (node (lf 1335431) (lf 508967238280806448) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 15704580202) (lf 96218610196643) (lf 96218610196643)) (lf 12685025441) (lf 14564368585)) (node (node (lf 1695919) (lf 141304224751857) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 102266795671606) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 1008928926708973726)) (node (node (lf 14563860617) (lf 3195179) (lf 14563860617) (lf 14563860617)) (node (lf 1482805) (lf 128658162139236) (lf 1482805) (lf 1482805)) (lf 7315628109) (lf 61029808365607)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 2039993) (lf 1744981) (lf 68727060930661))) (node (node (node (lf 73735) (lf 141303419314353) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 13422960712) (lf 31338833174565) (lf 31338833174565)) (lf 6644342851) (lf 53332555767837)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 123157785346106) (lf 15906218149) (lf 15906218149)) (lf 44535120437257) (lf 123710025179297)) (node (node (lf 87421711769747) (lf 3162431) (lf 87421711769747) (lf 87421711769747)) (lf 103366442524836) (lf 6376005711) (lf 132506789404901)) (node (node (lf 2886000675) (lf 13422862408) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 990910679573102740) (lf 139104127639757))) (node (node (node (lf 368645) (lf 140754200363224) (lf 368645) (lf 368645)) (node (lf 128104984289447) (lf 16107315312) (lf 128104984289447) (lf 128104984289447)) (lf 55531042054213) (lf 139103053766861)) (node (node (lf 12147925139) (lf 3162383) (lf 12147925139) (lf 12147925139)) (node (lf 16040468655) (lf 138551887888456) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 9445746396616225063072)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (lf 101717107859607) (lf 8781650092566125297862) (lf 136905372803273)) (node (node (lf 55528894341157) (lf 16107217008) (lf 55528894341157) (lf 55528894341157)) (lf 16980091061) (lf 119311441649815) (lf 62129856929895))) (node (node (node (lf 647185) (lf 8389492796) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 131952670539816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412634141899923931268) (lf 53332690001999)) (node (node (lf 12282159251) (lf 3244315) (lf 12282159251) (lf 12282159251)) (node (lf 132503030849705) (lf 136353804124246) (lf 132503030849705) (lf 132503030849705)) (lf 129206509461699) (lf 59380406698052)) (node (node (lf 2080595991) (lf 3318163) (lf 2080595991) (lf 2080595991)) (lf 12416639157) (lf 132505178595529) (lf 495455339820105802)) (node (node (lf 8412490009117514285188) (lf 12483354682) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309487) (lf 66526426865737) (lf 132507192090799)))) (node (node (node (node (lf 1597603) (lf 132507192107217) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 16644104312) (lf 127005338443943) (lf 127005338443943)) (lf 17248493729) (lf 16711950553)) (node (node (lf 270353) (lf 17249050865) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 14631223350) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 1843297)) (node (node (lf 14563942549) (lf 3326251) (lf 14563942549) (lf 14563942549)) (node (lf 29140480991253) (lf 128658296356966) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 56631426072614)) (node (node (lf 1319071) (lf 1187845) (lf 1319071) (lf 1319071)) (lf 34638710399019) (lf 51132995624981) (lf 68727060930605))) (node (node (node (lf 1122439) (lf 8892402629997261095088) (lf 1122439) (lf 1122439)) (node (lf 31339370061861) (lf 14362484822) (lf 31339370061861) (lf 31339370061861)) (lf 3615931174303144902723) (lf 68725718556701)) (node (node (lf 3025491222364862709779) (lf 3318163) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288719399) (lf 131953878499386) (lf 3288719399) (lf 3288719399)) (lf 396356904081195016) (lf 141302345474265)) (node (node (lf 120407194820755) (lf 3309887) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 7449731143) (lf 136905372803303)) (node (node (lf 3615787041520735256611) (lf 14362386518) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570810909) (lf 990910679573102740) (lf 132507057823917))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 16912621692) (lf 128105521160357) (lf 128105521160357)) (lf 97926681115943859833552900) (lf 123709890928797)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (lf 101167352037526) (lf 62128917192783) (lf 9150666052579048063176)) (node (node (lf 88255274414894044227608580) (lf 16912523388) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1564735) (lf 118761685827734) (lf 62129856897071))) (node (node (node (lf 385055) (lf 17249050861) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 102266661453876) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 6510338079)) (node (node (lf 14429905047) (lf 3244321) (lf 14429905047) (lf 14429905047)) (node (lf 16174686381) (lf 15436824678) (lf 16174686381) (lf 16174686381)) (lf 1053955576194228418) (lf 59380406452260)) (node (node (lf 6375596055) (lf 3309923) (lf 6375596055) (lf 6375596055)) (lf 16711622839) (lf 132506252353741) (lf 16040960235)) (node (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (lf 12819341489) (lf 136903762043093) (lf 131407411994799))))) (node (node (node (node (node (lf 548883) (lf 1076488969238724782) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 15033171975) (lf 56628540153895) (lf 56628540153895)) (lf 17248542905) (lf 136903762043081)) (node (node (lf 1433745) (lf 1153060608667254972) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 123157382692916) (lf 129205167022243) (lf 129205167022243)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 7896026205551422750854) (lf 3227941) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (lf 6241755211) (lf 129757943210180)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 1515701) (lf 8855446076609772716176) (lf 62129722712141))) (node (node (node (lf 303109) (lf 132507191877809) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 12080021521) (lf 127005875364007) (lf 127005875364007)) (lf 1153025970829394080) (lf 14832853147)) (node (node (lf 1450129) (lf 17248952545) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (lf 7896134315035445444742) (lf 436900847076180000)) (node (node (lf 972878685320429716) (lf 3211577) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 270246767524986916) (lf 136355146301546) (lf 270246767524986916) (lf 270246767524986916)) (lf 14832738501) (lf 128108608413863)) (node (node (lf 15100813469) (lf 12080021509) (lf 15100813469) (lf 15100813469)) (lf 279256166205571098) (lf 414379549934632980) (lf 132507057873125))) (node (node (node (lf 9740061023700435124228) (lf 811059) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 252224121671548936) (lf 15301640209) (lf 252224121671548936) (lf 252224121671548936)) (lf 1613893) (lf 123709890978005)) (node (node (lf 1220629) (lf 3293449) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 14631370824) (lf 7449468971) (lf 7449468971)) (lf 128106595147973) (lf 123709622460577)) (node (node (lf 1946378261) (lf 3342661) (lf 1946378261) (lf 1946378261)) (lf 34638307680279) (lf 16040730831) (lf 128108608430249)) (node (node (lf 1351717) (lf 15301640197) (lf 1351717) (lf 1351717)) (lf 12685107357) (lf 47834326425623) (lf 9298240007368016167116))) (node (node (node (lf 1679493) (lf 1925339) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 116559507521576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 9298167940976811344076)) (node (node (lf 7822230220957683957892) (lf 3277077) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 138552693194836) (lf 62125695688745) (lf 62125695688745)) (lf 1486246156383649867) (lf 7181459491)) (node (node (lf 14832345237) (lf 3277139) (lf 14832345237) (lf 14832345237)) (lf 66524279136309) (lf 101553310987325458780586000) (lf 9150666052578913616040)) (node (node (lf 125905692565667) (lf 11274616839) (lf 125905692565667) (lf 125905692565667)) (lf 4228309023) (lf 48934106603593) (lf 7449960527)))) (node (node (node (node (lf 1335429) (lf 62129856716849) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 15435874311) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685090993) (lf 136904298930389)) (node (node (lf 1695879) (lf 770110) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 131953475846196) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 98531217785703672605851654) (lf 122610245099727)) (node (node (lf 14563860629) (lf 3309863) (lf 14563860629) (lf 14563860629)) (node (lf 3691405331) (lf 136354475212896) (lf 3691405331) (lf 3691405331)) (lf 7315529805) (lf 1062977070777794724)) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (lf 16711622837) (lf 5839151171) (lf 59930565189677))) (node (node (node (lf 1351813) (lf 141303419347121) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 12482723857) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4765294659) (lf 1810525)) (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 123710025212113)) (node (node (lf 1269787) (lf 3178813) (lf 1269787) (lf 1269787)) (node (lf 270246767524872212) (lf 138555109113976) (lf 270246767524872212) (lf 270246767524872212)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 119311307415701) (lf 139104127639781))) (node (node (node (lf 237585) (lf 141303956185305) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 15704342545) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 10182836931262867980292) (lf 3260685) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702699) (lf 128656283091016) (lf 11879702699) (lf 11879702699)) (lf 128106595147913) (lf 9445746397716005191840)) (node (node (lf 4093911069) (lf 3342663) (lf 4093911069) (lf 4093911069)) (lf 252231819058266134) (lf 14966972615) (lf 136904835899593)) (node (node (lf 29140078370853) (lf 15704342533) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 396364601467912214) (lf 9298226494919463764140))) (node (node (node (lf 918828892453732484) (lf 2072701) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 125355600674856) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 10256632915856606773254) (lf 3277079) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124826914660876304) (lf 126458199326806) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129206375243971) (lf 59930162520101)) (node (node (lf 2214846487) (lf 3342685) (lf 2214846487) (lf 2214846487)) (lf 1405189058262908968) (lf 123709085573325) (lf 59930565173291)) (node (node (lf 125906229469349) (lf 12214255623) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 66526426882121) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1597575) (lf 62129789599792) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 16107044871) (lf 100616656707747) (lf 100616656707747)) (lf 17248526513) (lf 16711885013)) (node (node (lf 927837191354318982) (lf 141304224751841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 109963377180726) (lf 4094009387) (lf 4094009387)) (lf 127007083520195) (lf 1008928926708908190)) (node (node (lf 14564139159) (lf 3244331) (lf 14564139159) (lf 14564139159)) (node (lf 31339638579237) (lf 131956697071716) (lf 31339638579237) (lf 31339638579237)) (lf 3984911095072614334532) (lf 61029808136231)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 16711622825) (lf 48933972369477) (lf 62129722662989))) (node (node (node (lf 188423) (lf 132506789224625) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 14227767313) (lf 22542605918217) (lf 22542605918217)) (lf 5033746499) (lf 68725987057741)) (node (node (lf 3422740499) (lf 3260675) (lf 3422740499) (lf 3422740499)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 396360752573235268) (lf 123710025113761)) (node (node (lf 102815008792731) (lf 3211583) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524820) (lf 7449747535) (lf 136904835916005)) (node (node (lf 3422871587) (lf 14227767301) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 120960776315028) (lf 139104127639725))) (node (node (node (lf 368669) (lf 140754200363192) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 16643981329) (lf 128105521160359) (lf 128105521160359)) (lf 55531042086981) (lf 139103053766813)) (node (node (lf 14295408787) (lf 3211535) (lf 14295408787) (lf 14295408787)) (node (lf 11745452199) (lf 117661971955796) (lf 11745452199) (lf 11745452199)) (lf 128106595131529) (lf 6913040483)) (node (node (lf 6241624093) (lf 3293515) (lf 6241624093) (lf 6241624093)) (lf 105015642742935) (lf 1712209) (lf 136905372803241)) (node (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091053) (lf 122609976533143) (lf 7584211051))) (node (node (node (lf 253959) (lf 8389361724) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 136350717116456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670170696942895236) (lf 6510338135)) (node (node (lf 14429642899) (lf 3277083) (lf 14429642899) (lf 14429642899)) (node (lf 16174686383) (lf 138552827412566) (lf 16174686383) (lf 16174686383)) (lf 129207314800843) (lf 59380406698020)) (node (node (lf 4228112411) (lf 3342687) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 132506252353743) (lf 495455339820105770)) (node (node (lf 8412526037914533249156) (lf 13422362631) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015911309471) (lf 66526963769417) (lf 132507192058063)))) (node (node (node (node (lf 873787397950718084) (lf 132507192107185) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 16912449543) (lf 127005875314855) (lf 127005875314855)) (lf 17248428193) (lf 16711885001)) (node (node (lf 401425) (lf 17249050849) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 123157516910646) (lf 7315267629) (lf 7315267629)) (lf 118211393151171) (lf 53332690051161)) (node (node (lf 14563844233) (lf 3178801) (lf 14563844233) (lf 14563844233)) (node (lf 33538930286629) (lf 131956831289446) (lf 33538930286629) (lf 33538930286629)) (lf 15906480331) (lf 60480052314150)) (node (node (lf 15100813471) (lf 1089553) (lf 15100813471) (lf 15100813471)) (lf 33539064487979) (lf 46734814781461) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 9445818464107209818288) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 1785873) (lf 26940786647049) (lf 26940786647049)) (lf 13356277955) (lf 12839366271999003951132)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (lf 396360752573235208) (lf 123709890961569)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 7449862223) (lf 132506789404873)) (node (node (lf 11208532131) (lf 1785861) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 1761367) (lf 139104396091597))) (node (node (node (lf 1286289) (lf 1153058409375531192) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 98967321215016) (lf 128104447385737) (lf 128104447385737)) (lf 112713432342723) (lf 139103322218701)) (node (node (lf 12147990677) (lf 3326223) (lf 12147990677) (lf 12147990677)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 7181492323)) (node (node (lf 10805813397) (lf 3293521) (lf 10805813397) (lf 10805813397)) (lf 855785096552431766) (lf 53331750395977) (lf 9150666052579048063144)) (node (node (lf 95119098552483) (lf 139271) (lf 95119098552483) (lf 95119098552483)) (lf 4228341815) (lf 999917878962077846) (lf 7584211023))) (node (node (node (lf 647199) (lf 17249050845) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 47833655337027) (lf 6376054863)) (node (node (lf 100615985488019) (lf 3277089) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686377) (lf 15705260138) (lf 16174686377) (lf 16174686377)) (lf 1053962173398221003) (lf 130307766132933)) (node (node (lf 6375858207) (lf 3178861) (lf 6375858207) (lf 6375858207)) (lf 12416639145) (lf 132506252353737) (lf 1071986469458493610)) (node (node (lf 30239321546787) (lf 14362001415) (lf 30239321546787) (lf 30239321546787)) (lf 12819341473) (lf 14564384981) (lf 1080995317913796814))))))
set_option maxRecDepth 524288 in
private def p2472829 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29142f18cdb0cee173266dc0a7014a21241a7835306c60d9c1ee8a2908420ebc1ea887514b922f60e388b5149a029c051874104ce087c51688bd148a247666d8455117f186c51a48bd94a21bcc36c80a9014e22f445f87d3107a21f442048bf8eee1dd4445888d169a0a540d782c504ea10c4282867b123a139445f8958917b294437986d90dd6267405480a70132018c0308a5d0f9e21cc43a8639107a144415087d300ba1ddc4468b4d11a206bc1628275117a246a66dc611147122d652886d9116a29543c187d5038e178c05380a30dea1c6c40981fd035a0a6c1318cdb071628a266fc5651021336e11989e1133a029c05180990e361c64408881303fa10bc28584af04c60d8c66d88b1115e232c4a1800b00ba116418480c90b1a0ca40ab85a699b70af404c892105d52436181834c916b071c52886d919b628a40e681d50fc608cc4f080a70146026438d871903fa099c3ac8a3509021214445888d059205fc04188d711b222c445a891512a6243410783df04ea33763bd87770a12139266dca51070a1b6405380a304c607f466cc7e30e35335e07485e099ab232402e4cd3814e02941b1836708420fac5164b57915a2d5a668c3dd075e109a667c6851481333624385ca9997210c52a4cc98f0a21ca663c4550de93316446888f0a7e19f4661c0830fde23744ba898896c703f45b14951931e2542660c4410a3611e265fc1bf06aa0ce2616c57d185932f61bc8cbb843e09aa5e6c3d9179932e629285210e0d32de3fc82230e5932d61bc8358996712745694c83894a320a658c1390c5932be2938472995b128c656872b0bc21fe43fb8105012d32b600e84a30e561cc43fc822899572c1c3018aec9953149c23c4ca790c62c0a32ac6570ca932161c88c84994b186c3694ca387aa0cda650c49b0e55319e633832a993f17fc2ee4c9d8d161b2a64dc6151675326624e85dc992f038c3088126992b0bfc21142d5843a09ac16a872c98b30d9c62c4c9398ee26da648c1e1191f08541344c8d842e0d72645c419066932263458c878932177a642c1a90255320e3fb872a990331141b04c7f8f021c1a63ec7d3111531ee21f85b298f307f43994c778bd22fda63ac46f0b7931ce1ef8c0298e3273c3c589c698df106419b4c6d8c16216a635c60b18d30e5442c4c67860626aa632c1ef04d1318e1c7885a98c32fa44db4c5f81060fa446d89871275317636f8c5b890e1c6262cc027004a30fa608c5351821315e1c28bf8979f0e145e74c5585e6108261ec029004630f25f4c029004a2fa2629c3c3066931461c282ff0841237e04188bf11bd313e46d88b912e61a0a626c3b50749312e2b286aa98930f746014c4797aa31161ee888e9887272c5dc89c6988310fc2544c3f86060caa61ec565098130ee3dd806e98731e9c41e4c378fb2222a61ac7eb111530ce33d8890986311bc3834c2f8f7e1f040af806e985b1eec4214c0b8f7e302a615c7d918531b5c38c4c27890e309636b871c98471b5c3ec871a98430fac1ad4c1f843e1cb260ec49d0e55306e10f8bca98330b7404b4c178e7a215260ac37710b1304e33d86ab182314dc4454c0f87122162606c6850bb5302e3e0806e981312742ef47218fc61c82478c98f11e1301e447853f111923ce4c888f2980b1e545c44c038cee223a600c4e908892ffe2e5853d11152ff63ef888a97f70f541b8842497f30bfc2144bf7805200945f94bf588e201ba5f9c5890b512fc61bb835a97df11942d947c58f8a01ba5f6c74517d70e4c42b4be98c6616aa5f3c1c105152f96339888a97c7229442a4be18bfa21625efc21f06b92f7639b885a97b70e2442b4bd9937e218c4ed4bd78ce6176a5eac37106b52f4e34885e097a319cc4474bcf85fe10aa5e6c3d700dd2f2e1b9835c9793226442c4bc7871a216a5e2c7b90e112f0e32d85b297831f644464bbf870a0f0c5de4bb98dae2ee25dec1ef06692eee3ca89c6977300a401386f8976f121438c4bb58dae1be25d9c98d12192ec61be8856975f0c145d6c027004a0caa5d5c37d10b12ea624e8b98974f11bc2714ba58106235c45888f302652e8e1c48ba19146215a5cfc49d0e612e7646c894d931a25325cdc48709792e5e1b88b96973317ec2ee4b8f8052008c5c74b9787aa10aa5cac37706b92e4e39e8b91914221525c7c4bd0a66130248cc98712312e3618283b5064d2e2e22a86f897131b5c37b4b8788e216bc19d83d3170b0f440374b838bfa176a5c0c951131e25025bfc70b0e1214a43de806e96fb1c2c384852908e52dde2a88b7696f71b643c1877696f31b643c5877496ef0b8404b4b758db21dea5b9c7d516112dc607680eb16df082c1068b45968a002a5b6c0c70b4d2dae0e3870c96d3031c1954b67840e0d2a5b2c8af00152d4e00581d516a5195632a806e96c718242ee4b6191ae2d7e02e8b5d9162232a5adc7d50e352d6645680cb16af22ac0054b5580162d4e02e88ab131e23225a8c8d5131e256a5a7c71d16111ed63db87b500dd2d361ef888c969712742ec4b4988aa2b225a3c4f308892d1604188af1322235a5a1c8d701052d061bf812a967f03f42ee4b3d843e1cc259dc0e30b712ce60f7870a966f178c59885b308de2cd659a8aeb0bee2b1259ac5ed0bde2b22598cb3116662b5c2f68ada966717cc2f48aea96632b9457a85e5161d) (ReplayFast.packedGroup 6 0x1d0c5248a55146a1b643c18d490ca233ba6a4c78314ba348631788729997332c42a88a314a233145208d491472191c6908a449a9329446658d4900c6017c2ca88a50ce135266628a410c96291442a88951a43342452a4ccb998a352467a805f00c6332c35e86170ce1332e690806300c233d43e68cc5010e017c04488030e56354433885ad1995354666285bf13ca022430c84a7087e332e3838cca9a43348466286771aa1352639b8ccb99962922662ca4110c635246628a59147a017c03185fd0c0619c26a4cd49145a331452c8a4110ce21ac5288a31169a1f5c3f18a55149a305e4518c169b77228c6074db9914a1b4a6dbca511b6b21a45184db394aa36c63eb8d929a9328f46628a591b62180c6a44db1947a331452c805f00c619c42fe8d489b5f1b7c6c94cc5947a33d46624da78bf62d2a6caca450c8e28e2662ca5d1b4e331402f80631b2a19c43178877075e36a45188d5d145236b61b88dab81c60cda6d4c86b148136566ca88a714a9369e52e8d9514aa290405480a7010e022431788730f02355441f8da590ce201a6d0c5e31b31331652e8d9514aa18bc6628d9d8152029c052887310ee1e041d7883f0fa622341ee84269aab02a40538781107e210c3f887351b4a2942662ca2d14ba365452a805f00c635546ce8da11b2a29043238a450c5e21cc6cf87810e2229544f080a9014e02641ef830b169a0d2c3e982cb107a331439a8da58f1629226ceca2d148236741ef8d9e9b471b7c3f18d369aab365452a805f00c635546d0c8a70ce136766ce8a4c9b3f21ac5184d9d948222343f18d929b371b5c3ca8cc69b3303f42ed4d9788aa16aa6caccf514ba29043178cc91b27219c5284d91872210826b0cd610655363e0e9832a9b1b02a405189e50112138427184610955247605380a5123934ae2f58d2a9b1702a405387810f1620f43f88a509b1308643964d8788020cd26c2c7d31119360e3a78ba78152028c5d34d678152029c6b34d818aca12da6bfc749108535f60f78d7b8e761c2a6bcc487185135de3c18d0e9aeb1d2c4214d7386921c7a46cc8d9010535c624385ce9adf1cd43834d6d81d2048a6b5c74d144935a63e9883e9acf1ee441f4d6589b628d26b1c7070e4611126b0c1d31449357e05280a30bc6038c1c3812c9abb0ed443b4d4d8c8e2902667cd4d199e2974339862f1aad356e3c0883e9aa302a40538d509ab31e544394d57814e029444783dd1a4e109a6a6c089010a35326aac0a501460d8c1b38a290bfe354e071812c9aa331f44204d4f87ba10a26a6c6b10c461a5a6a5c86914a1352605280a301fa0e0c0954ccf999e022404286510cb61a5a6a3c7d51a8b1b7c38c4d438aca17dc3524d3f818e34fa6a0c0dd0675327e07e8c9e9a7f111c2dc4d3d83a62e22667c06300be333c31186689a77182c6074d398f021bd25cecb9d010534de103871a9a6b17c4695c5650d49333e6678d2a9a6703f4698c37b02552e5e05380a5010e02145cb83f9084d34be07e812a972f029c0528b969a5b16246664d2b81120214311869a9a530d8c0954d27875e21da692c1d3065d348e0e98bb49a4318745224ccb879e294436c8d21148a19dc6728a5519961bda690c3cf14a21b6430c860f146a2e2c51c4d1f8f161bda68ec62f0da1346e2c485a499cb1f5c4454ccb94a202a40538089010e1e04665884f19c9332e3c58ccb112a297268cc38d10ad345e2c485a69a2b017427289511191343639e8d0d1499344e11287329a2308943984d0f8db21bda686c4871a171f8c38c4d098fae3412683c7d31a0b19dc4454d038fae34061ee888c99e30c2c1a64ce98aca206248ec3dd07be109c1e48a30916b0dc421543cf916a28941e781d3070e28a245fc1c71173038c19d48ad88a61bd2455c58f16ad1916286805d119e22e44b6864490f3219452e43cf838e22d451281d314520f3c0718338879f294445a8a2503a2072c0e98a2919e228e467583cf19fa291451c86d90f16331c45f43cf8db228e42c481c70bc60f3c2d285a70de6031c19c833b123a0ebc43c8a5c879f1b642c485e313c2267404c86330c6a297402e88c9115a22ac48e8ce9066a113c1e7800b146233fe189884a923b04841ba833b123a28b2678ca510db228f4678878b19fb33d452e4cfb948a33e6319887299ef226c4434cf590c62902679c2070e3933c630485ff146a33be6638a3899db162c2c68b5499d71b643c684570de933a62c485a9018e0ce2665c0a9014e1e043c18cca99cf1e2c43a4ce5907e1cf4403491d879e28c445ec30b109522d60e380a7014622d452688bd14b21d141cb826c917b22d452688bd14a2338c52a891d0db21bd405480a70f021e2c421889d14b9338e36c8b658f061bd248ec6d90e821bd43c18a54917b22d452681c714a2029c05188bd14aa2474516821f06fe098a48ec447149a24745228b6519ca338c51a48af932222ba672c0a901461d1c24e84dc99c71bcc66dc5650fae20425b2c91d149a071c05380a316ca07f41c8826296cb1bcc42681c7014e02940518cdb01d22d941b1836704da048c514874719c3038c3104b65838e1bcc66d80e9109a33841a5839119c522c6458844f16c92d865b0808299c70f7405380a5014609b40918747018e18840718a2906520ebc2104ce1838e0c2c1818a3114520e2c6294cdb947a)) (q (ReplayFast.packedGroup 6 0x7a4beca0d003d25ee4f4801e92f327d400f4975940a007a4b5c9e5003d259e4f1801e811b023400f408b8116007a021c043003d0106020801e807b00f400f40338066007a49fc995003d023e047801e807f00fc00f405d927e0172488c93f1221020e4ba8082801725d4005495f92ea257a4abc97512ad24064ba8900918f25d446348cf930e233a45dc987117522de4c388b692c726344b148d3931a234a459c98d116524a64c68928920f263448348ed931a23b2472c98d11c923164c688c48dd326443744965932225aa4a9c99112a524564c88914920b264448248e39322238a46dc98f11b524d64c789349227263c48948e9931e23a2374c9790dd1258e4bd86e891bb25f4374459392ce164a46dc9630b25234e4b285928107237404148cf91b6020a02ec8d300b92336466805c9177233c02e400b9176002a45bc8b7001522ce459800a970f00c45c34de98bde37a2656c01719592dc601b8b7096df00e45b74de38086378a59bc84d166d2e5e1ea8b969ce31f5462e47218dbe1c82713c3971c4d2fae3a88bea9cdf0dec6eb4c3d8bee30f2078c03701e10bb604f82ec85df027c1774199813a0662068c02501a10bae04f82ea83b7009c0ed41d7804e075a0eec02703b9076601381d881df00dc077421180720842107c039041d084e01c8212891b00ec246449180761242247c03b091d116e014845a88b300a422c45678142159a024c0230091011e01180468ad702842b54569814215a2067c025019d374e0548dd298731cd461c4c4180863102657c031195d32a60188ca88957010c25544a78086129a254c043095111de0188476809b00f402645878152161a2c0c0a90b01161605485848b0702a42c140e7805a039a180c0a706012dde0218b76845f01041174229808208a2083c03f020d11ce018847283f700bc0fd422d808208b2118c041046108ae020822a88f300c423c4475806211d223dc03108f507e601781f883eb00bc0fa41f7805e07da0f9c02f03e538960168e249b17146c6c54cc180623302736c75110b539ae3d887089cd3012c0954e678fae2232732c56d09b5398e2a1872a9cc312943994e5f83521b4272ec1a30855396e2a985451081396641d85471085395e28688109cab012c2704e5390ce2b62728c04b0259390e0f6870891af056421248cb9c8a1f9c04188d71322232c72187930f220172727c57d0da139363d587ad00dd392e0aa887691ab23540414e03890e380a724c4b30ba1391e151832688bb12fc260842f08b9391631c83bd10ed390e43a8873077a0eec31b805c9c830b34165834a9c7f0f9c71ec67d111d38ee0aa8328989f313c04148d180ba25d44684e39908a1bd271bc7810e1938d63c288749c6720ec29288409c6311f42ec4e2f81d20d3a716c1a7084d22be457800a96bb0bac02e8b5d124125164c689449c571f646824e29818e0ca24a1c9911285389e3ad861f10b93896060815b01cd388e02581229c431f4c70fc47d0e55387630f885a9c37082c371871a9c3315e43664e178fc6222a5a8cb51010538563008e138ce61762708c1970d55380e70187189c1f111c2ab84da9c1b1d5c42b4e0b875e21d2704c79510e9381e3ad885a9c0b1a2c2ec44f589ea1112701c8450b9d38064348ae09bff229c2bf88409bfb21ac56c4dfb88da1c1a6fcc3c3084130ee3c088188f931ef461d47c78f8e01b43e44df785d6020c46a891e9293263c4a44df58dee1bf436d84589be7087c1ac4df195ce37be4308ae09bdb0c2c1ef83a49bd708941b04de9890e17426f3c63910ee053c3534de587ce1a044474de3894e150c2a8883c8cc71994331806e9bc3197c330806e9bbf104c20083589bbb15943ea8ddb8f0a20426ecc5e51a35375e1f980f906b52df65be8dd580621c2a6e9c5250b0137460f187089b9f1ee457d4c19808230626e6c455158d372e01680310b71372650280969b8f0c141818a949b8b17f42db4dc3831e17826e0c6d70db22c7246ac98f11a9362e22084fc919300b401885ba8d7b293467a8a5d0d7a29645248cc5148218bc4648a450c8e28e42c485e90b4a115451a88730f2a295439f8d8a919333d452e86bd14b229246628099133a18bc2f6867710ee21cc35286a71a0a300c0a782a50f2a1e2c3cf8c11059a01743f788c9130b263c4c24dbf810603bc46d898711dd352618283268d7b290443186bc9a1b115425b4ccb8f321bda35ec6bd0c2e352452a8a41198a332c35e8647148a34343a48a4d0152029c6df8d07107936fe3d38a511b7b1f8c6824d0d8b7e36f451a8a4d0152029c04380610112018c52486d710ce29443e788071a1a20f26dec7551b1936be3c588729aa31e044394d499482332c5268d491aa1360e0fe871c9aa3332c5268cc51b0628d42438d511481360e6628ccb149a297435e8d8319de292436b87951b5e359422386f49b5f332c6148a4c9acb02a4051847d090e35926c1c6170d7b297466780a9014a017c0318a390ce21af430e86d29aa336bc38c4d498faa364a35eccc5199616fc05480a313ca022431786bd114229546a48a351aa235645244d518e9e138c2708463095535266658a4d14aa1f646628589090e179c2e7871f111a03a40fe834907ba0d845164ccb9482219c6654c398152029c3f88c3899df184c6c14ccb9482294466587370e7a) (ReplayFast.packedGroup 6 0x3d266358b029e8f1f645a64f4587c222343f48ec29e8707240e78cec9e83162c2c68b569e7303f40934ec5950a3b1479c4f3f83a61b5c69e8c350df22d0c2898b5e8f4b1e9402e89829e733b0c5824491885e1242762ca6b1d8a3ce43894ee983a61b641b586f71dd2352279cc3051e722bec58186d903a617f442c83631a7d3cf62fe88549e77292c5078b609e730c142ca85bf06d62bec4df8a3f0db2074c42586f70df20c9c19580b30f1a1e3c21983b311b6335277ec1d31a7f1be469f832a9d8b3b1457c4eef8bfe3662762cec50ce63bbc389867d0cf629ac5428b051606218457f8efd1b4e17ec57e8f318fc61b7c71887189dfb29044308aff147e280c4df86eb0b2a2b1c79c8afd1e622c0439a8efc9e6317dc2b287d71e613ce63f186df0e323cde23e8f358bfe1762799c1990d593cc6182836b102e204417482e70f0e23544a08cd508ba0ecc11f83269e5f08141008b449e4717fc2d94ec58e263b14588886116163c8c70b8b089e473c8c522888b19ca1f4c5868c1d1df93c8e39a8ef199ca2c32762ceef0e262c147788ec49e03157c3524ef191161f8c7614ed7838e1c22762cf231dae3b144458ef10fa617dc60e8a351e023bf46728ad09e43369c5d48c1d0aa6064434b4efd9baa1ee464187071e4e11c44218bcd05fa198c4434ed79e46223c44587d31d8a3074395872d08fa12947938f291e423bf47808ed70aca089425b84471e5b1c2c38382b503e53cae3eb8b009e531ee441c4f2799721602762c88b0fa627345268ec50f7220e441d82fd0cc632e45e688869e4b03f41ad4f178762073c1934eff849609240d682129ddf1c4c2fe88550e6e1d2442c8b0115fa1f645a6837d15393b164458eff19ca1f8c58f47139d8a3bbc5828ae91d663c5c598871310c22b6457f85891c2e2bf42e58e219c42222a389ca85060a2b642c4884b0b96222c3898f2390c22bf457f87351e4333945804f1f95c233945714f179d663c5c78d4f1d9d0a2ec453d4f1b872a215a78ccf1915b6179c5644f198bca17ac5614f178e6e1d245808f15986e2bf2777cedd1ddd3c4e3a487371e232cb4787cc3716453c361ef8b669e1704cc06888e511e93c261ef834c9e0f121c5634f058aa2129a781c39510bd3c064308ace9dff3bec3ec8efd90c22c9277dc86116393bde39b872a9ddf3b145828eef15093bd61738b609ddf3acc77a888b0fa621845788ce50fc62bcc7778aee9deb3acc77b8ef49df311a42224ef7908a222c3e98ef115f217b44308aff0dbe339457e8b010b961cd470f4ef594d60c14425858f0b2226fc5018a3f111e222c1f183e10fa6218457f8ce50fc61f9c5808afd11b21cd4459872d039209cc779c1fd03793bc644587d31dca33943f18b2b16423bbe3dc87350e0e20e4395846f08e23bb62a185809d8b3b1457d4ec785ce205a762c3991d8e3b747628b049dd71bdc5a1878d16bd3b165428eb3060a3b144df8a03147e29ac58181d306d6218457f86f7064e3ba6447888b0fce1e343c783b31dcf0f8c1f08b609dcb21845934ee38e7a215a770c61717553b7e4458ce50fc62a3c39e8a8a9dbb185c6344edb91ca233276cc565097d3b5e1ef886115492e7601d83e1111614f45ce848e9dab028404e86aa9b9329046e44ed3937e280c51f8a6b1606074c1b58ec09da30c144254ecf9d66223a763cab3150a2b647638afa9d9b0f846df4ecb91da2362764c199117623fa763c305160a2ba42c4884b1d8b1b64761c86115fd3b06182884b0656352436d86dd019a032c1d88b5719aa3afe3188ebd88ae169275dc8f903313ae63538c130c622d8275bceb706d20dac53d4eb794be0d9c5304eb59d0a2a72759caf91d6319dc5744eaf86160d2a756c5450a9e1382755c5630aba2d82268c4d109aa20f2754c0e507a60cda753caa50f162a82752ca6d0bee2992751c7c900de11c43864ea185b60b7c0e24e9f84461cca74ecaa91d0a2afa74dc73f0e553a662a7854b08893a5e021803f0bb93a562a784aa99b31b7c66c4e939d0a3a465538ce515493a3e3ea87749d1b3704745c78b0de93a264c8897d1d0f1b6437a4e7f9cfe2c943c58b169bab00bc6ea4e8587be223a34ac02f005a0ce2349c69501261a4a741c46b09b52dce5b98b0a9d03028c0264e7f8f0a1e5458a4e7d942a2c6273bce77156539ee2dc81670b6539e6081835a9cef21d41da8a849ceb26642f689e8942300645084e739aba21cc3ca8a8894432a1c54185ed15212876035813e9433010c020873293eb07044fa4a1583a62e32508c0dd141b0ce419b82b303e928263098a058e86216a500c4f9088927f630989f98e9e216a4fac2a903e527c60e88b8893db179c696401f93aa007a4f4c9bd13e127964dc89ec93c726b44f449a193ba27924ccc9c513c526564ec8994932327444c8498f936a263a4c6c9a91319261e4e6898692fb27244be497b934a25ea4bcc9b112f125d64e08974812f268404b496b934225aa4b3c99f12cd00f6015803c8067265c019493f804224fa026c02b0099012604d8048808f026c0234049806a0122023c035008d025e4cc8096802f005c04b4015802a025a009c013012d007e50c801e93e3280400f49ed93fa007a4f4c9f1003d2796510801e93c7282400f4995943a007a4c8ca15003d263e4fc801e931b27b400f49879422))) (q (q (ReplayFast.packedGroup 6 0x2c3446a8bb10e7a3ed4584485d8c3e1d0c42e4fbf8eaa21725ffc67f17fd3ef629e85ca9f77290c4e18a0718d62ec45758f450e921cdc5868b091aba18ec31e8fb511aa33547dcc79d1f6f0ba44094fb58cfe30d27d9cfb31f2229b27d9c3e107c63e4450389c314862c3c7d8c36b060a0ed46ae88751e5235247ab83290a2a0724065859d19aa2334459884b11e2244c372813304ee0ea27c8c6331ab93dde1bd8f908a0719ec7bb444d91aa11345a142378a0608dc4318a929f5f1b645464fad951e1f645454fab951a1f5c5474fa98be623545a18f511f36169c2d28457089e335406488ae9f4f115425e4fa58e7e30727d1c6d7171533c630485db01d203f46788a7a889b335422688ae91633e8442586f9062222c27d0c6dd0db622ba7cfc6771eb108de281823710c62c427cec7e316153e6668b85110b513b0658687d7161508de11b8f991d813e6e2c5858d115d3e0617284289e271d2439b8b2d17822c8a779c1c305113b0653c8ec106c60d941b58b2f1de62aac1828c6b10b22ec457b85e30c3e19dc2c48ad51e262c6c0e9832d019a032c7c04ecd87c63b327c0c45513b6296c50f884b1f121bf436e86d70db618c459188b30e7a23343cc8b2c9de729e4760836b165e0d945558363064231ac42c8bb115ee178c30f86770b122b547898f7916353b0653c8ef31d822cba5ebc0e917ad3b066358af70cee223c6358af70b12179433b89db14b6287c1ef8aab17623c4c7608b1a9de7276c52d8a1f11ba35244ed8a5b0be63c5c50f88dd0abe0f841f18f571d7219ec5a18f5111aa33544608f7f07be2aac1bd83dd060a0ebc779884b084606e417282410b4a114402448dd9e2e3d5c0e488dd1f020f8c1f088891d713bce2c48af7108a3c5c7ab89db14b6287c182855f07ba0f8c1ef83e1073a3ae4555867b06f603f47bf8ef306bd3e6643185029f2f03f464c4f959f2608942f0868f0d5132663048c989f27089425286a89f2316547928b309ef311542d44eb98be63de40cc8eb88abf0c142f9832b01963c5c7ab8bad111a223c33e867b1f0e3dfc46a8b43118223e448f8cd511e63d440cc81330d5a0eac2af8563036a012417682409f1f23140244f8d806a00e41234f8b8136027c1254f8988aa16944228b8a9f0f0b0416582429f070b1c5b04f7f8be63dfa46ec5f3111e19ec33e888d1eae072401383051f06073c0e481d3004e0c143188f511e8623445a1884b0fd21fb416388dd086a0e8c19285a89f073df47c1858b0b4a3e1621a884a9f0722dc45988f711b204cc16383aa9f0317cc7ab888b111a19f433d83e11eff235446c8b4319aa3d4422688b31efb163406585a6889b162c22685a49ef70c1419480cb1436295c765c34d1c823b2c0784f7991f223ec46a8f511eef30443524f7388aa1bf27b3cb170fae2c527b2c6d915e13d662c485cc9eaf0c141d980cd065108de2818f5910c608da774c187084d1aa600b8013008108de3548a79165e19dc33d867d0ce60dac79483051dd2222411b83b30652051c1d2423795ee29e4597836b14b6287c573823706563d94555834d1c8202b47ab4f6595ee3bbc57342378fa629e4597836b13b6296c50f8eef15560d341a58e4101d207f4103823716862c8c5af8da70e66176c56a847d0bc6157c25f4ee995ee2b9c5a68eef155514263bb85090ef51aa653c8b2f1dd22c6c53c836b111e0f841f1888b1e52296c50f83051ee63d9c19383290392031c3548f6516523dd45a18c350fbe2c8c7b68b2c9eeb23cc48a827707523da605781329ecb2b9c52d8a1f0fce3d9446a865311f23da42dd46a9911e0f841f1888b14b6287c0a28155028e05347b283a90d5209dc608891516853d9e7428aab111e0f841f183af07663d9a7b9ca79038e3d843e98a5b143e33943f187e7165a2c8c46a8735123e1cb417681fd04853d9e44783dd11163d9c61a87df0fce2c8c5968b291edb1e9c7b14f6795ce276c52d8a1f168623545af88f90a023d9c7b68f6f16523da42d9870d0bc61e043d38645165a065c2b184271ee30b9440c4f6995ce11bc56a85f71ed13dbe3e989dd19ca1f8c7b28b2d1646036c39a872d0e16089423480409edb29744ee86530b6201bc7b28b291ed71ecc3864f6795ce3d9c2db85e31ed306643224f678ca63d847b2ca5d13ba33943f18b2d16461f247b1c7350e113ba659789db14b6287c7748f6190ce2ca2775c6d90fd23baa7afc1d31a913d760e986fc9eb3140c4318f589eb72cb43ec8b229eb33b74573464593b6296c35386450d552e961638ba49eaf034447288d88a072a142818af89eab1b8c5a24f538fd222327a7c7f10e553d263eb8b4c9e8b1cdc3a48ed396121f645864ec5888e16a2760c1d31d811c4e17288168a073b143898a6b1e923d3c33e867b15b226fc5018a3f160a3b4c2f98afb1e8a2d0c46c88d511f2247c2818f291ea216942d380cd16be142c7994f518c6a18c45af4f2986d63c5e1828f168a07231456c85f3147e280c4df836b060a21142c5858d116607241958d49019a16741d8819916be1ab42ab855f0a06158c563804916020bb43a5824110c23ca40da8aff0fa61dea7a7ca6b15b2222c7698afb160a1f4c4308aff19ca1f8c5808afd0e6a30746418f271e513b4e1b585f3109a0c140e98ed31e9b0cac2cfc8450b3e1be27a5c8450ded) (ReplayFast.packedGroup 6 0x2ccc4dd89ff113a23547e68af2a0630dec5f04fcd9d563c7647c8f3297c30f74792423797c208dc5424edf876e21d414c83a29d8f1f847634b8387c60f845a1423797c208dc81d8a811f9a2a1c8188b831e3a3b7c73e504f982214f425f4b838c5e19cc33b8a830bfa2e0c6e2810d10b141363d089f09e130c2c7845031a0762a047708a7b1d0a40c45a6504987e240e27e6cbe11f9a08da81fc88f07c20f8c43b88730d4a140c1db850f16c13f36548903b1502289c4f589a7150e40fc31b863920923a144478a7b07ba0f8c1f0837b1e4a28847e68b5f20970edc43a87931cf941263398677150617fc7778a7b1d6e0c2c823c3df069a03a42ed503f952240ec5408a2713d6269c543887710e60edc1dc903f1d0a223c53d83dd07c60f841bd903720873c94510503f944e27ac4d38a5f0ce619f433b8a831dde29ec75b830b07be2d3481f85f714fe369c5b38a8aa07f390481b503b950a2a1c81d903ea06321dc43983b7077240c281dca8720862a1c2f98633144e27ac4d3888d111e19f443b8873076e0ee481d50458a321602821c3e107c617cc3198a2713d6269c820c87710e60edc1dc9036a07f40fc54850399452004c00b8015131940c6543867b0cfa289c4f589a7207240c281fd03f18d6300c541503f87be29ec1be83dd0c6621dc1d78425032e18cc6358a830cee1794353503d8a7a3b3281dd03720731fa473e50378a0623547ff88f90a1e3cca818cb4316be1e4473ec86715192f865f08a6b17c22be473e836517c208dc81890371cfa0dac5f08b02a02f18cc56c4e7d97c229ac5f08af917c208dc73e89bf147e405a75dced50a061a9c46a814d1d7540de7708a9ca06b2a845768acb1f2e2c4a73eca3f140626fc73e503395be1f6457150319f222b620bac175016a04ca812c2bf04913ece0bb8fd697c33ecc11b8be114da2b6c7e8836b1dba2c3a80ec63f117625b27e8c3b51486270c1828d5d10ea38ec4b7c5150c7e25bc78b805c97c33ecc11b8fd1203a299c8128be1111d40be00a897a97c30d8c33b8a6920562f8453b502ba01a3ada812c88f0cf619f472289e71346288c7c1c3b51aba21d431b83051a920e8c44682a31f05407680e902506c60d941b5902b111d40b600a8994a0573fb4814c61710b13fb67f68aa8a04b40747f5888f203f35743178305076a19dc80f8bad1f9228ec7148dc49f9339141828fc9006e0d344f7501f8cee19cc80f9025204f3bbc51d50258cee19cc7228fc920433bbc4ff4feba04235743178feb202e275c811cc59135540866ae862f1fd6223c3398677202e407e77789baa03b40646358c0315ad406e44789fb146e26dc7e4c67b0cfa357431b8f1716be3f245a14edb9db6034280cca37136e2b941b59017860a0ed46ae8e45074a223c31b867d1fad3f467d982371fa2405a780c6371e01405e1ef83e107c6299c80aca61201a222c4f389a31446232c809c86714e5404629e900f8ba2172c05c80eea01b19cc33b8eef14d13fde1ef8a6107c20f8c1ee89e71346288c1bd8ff70bda3c945344ff7876a357472288751a9218dc1518ffe9fa33ecc11b8fd11dba31ac7fb8ad6a01702b42c885cc9fff2d7c7ff8b429fef19dc7fb83e107c628dc4db888b11963fe2804c7491761401e17e8842a00b1f8c5904fd1846e3ecc7e8836b1fce2b92801c0c70b6d40060e7832c9fe706740914fe787be2aa47f68a571436275c1f083e31fcd3f461ef8b371fa2178c7f98bab14553fce7f98b369fa33f4476e8a369fff19ec2818c110c6e3b243554ffd8ede09da7fdc86715493fe64338ae09fa33f447fbcedd13f53f466ae86371c8a3b744db8fd118d62b5a7faca991f762b5a7f9cd5d0c6e18bc1da88751c8a0f841f18305175a352478b83291cfa3f5c0e48cd5018e27ec1d489131b8a09dc4ff876d1a093fc6237870e9fdf03f40944fed8ce619dc7778af4966f35743178b371fd70c141da8a57146e3d7c5238feb0bc617dc7f18a329fd7026c0508329018e16ec223846f1fd313045194fe79116232c7ec4e7d9aba18dc72283e107c60c141da8d491e2e3f5c0e48b5f11a20ea45a1891b0cf609dc465888a966f39f459b4fe187c20f8c7f04e7d860a19dc7f28bad1cf93f9601d8037143617b42e84e7d8b7e357431b862f1c8a3f442f18b310bda17ac5698e7d1fc711bc2d94fdb9a923c5c0e48b549fa319dc1f083e31fb52cde6ae86370c5e39141f083e3076a3f4457a89bb13fe3d7c5768b371fc33c5c5af8b430cf63f327e8c3df07ba3f847e88fdf13dd3f864d58fdf86f63c927eec4690b653f466ae8637076a21d472283e107c60c147e8869f1116232c7ee83a905322d7c4688b4313021f7c50a87a29fbb0f8c1da8fd7860a3c5c19488bb015e23dc0994fd19aba18bc1ef8305076a3f5c1f183e11c8a357431b8fd11fb73f3478b8b5e9fb3219c5934fd795323f562ff8fd39c5216da2c9c0050012164a7e6c8fb1f9a2d0a7e8c3e107c619cc33d8eef16862b947948b5e9f9f19ec7e6cc1103321aaa7e5c1710d4d3ece11b8fb31f223f1a7e4c88d060a0ed416383a29f8f0c141da8875074622343b68fc590ce2c2a7e0c77304ed3eee3058d989f6708dc1f183df07c23ecc7c88a6d18d62a7c1da8fbb160e357431d863d1f813f0e33f85cc9f832bac52189c3140e21d43d0879519aa)) (q (ReplayFast.packedGroup 6 0x2cdc50389c3148629b457c8ee515b63f1c1f183e11f613b962ca836b1fa12cde02a8b3706d63b94799cf9114cd3b9659b836b00aa29ac1b5902b06ce223c1f083e320292cde02a8b3713ce268c5118ff7111e301c33e8e451f052cde02a8f911dca40647c88b369dcb0154766c595166e3faa75dc47d193d2f1639a8bc49a572c9c36c8b1891f317ac3c3c5651a560544355405580aa3a72374c5610f0e2042322c3e307c223644a688ed1706403c2e6847d08763b34395848f000a12b437486eb0ecd015611b8f3300aa2cbc44e8b2b19ca3b9202acf331d0a015482e8aab06f629e47428aab111e0f742ca86451e4a2bda322c36b14b6287c44783e107c6222c74285ed1e523aec322819911f223a480888d49dd71f9c7754f6f818e0cac0e381d31ede2c6a833c199119e23fa832c6ab0a1a1a9a831c2270e654186672905f90c63b0a82ecf3310c608dc82d889d1601416e6728ec29d77223c1f083e3060a0ecc7bd8ebb06513cce7999059994e2cba7f2c5651022205c14f82ea892312fc24884c09db300ec01a8ed913ed3cce33b867300aa3ccc2fb8fe514f22bdc56a836b1dde369c5558b2307be41461038eae9fcb17dc7f2904790c629aa7f2c36b0ce60c144318eb3158e3bbc6d38a9d1e1a2bf2799c6770cf619f43398055060a08dc7998a1f14b629e44548af706d620247778aab07be2d347208ecb069a0d2c04180b9016a081c4c4884b07561dcc3f74f339e6618bc33b867b0cfa19cc182823710c63acc5018a3f14d63bbc2ff836b153a16dc1ef8b4d018e3b2c1a6834b0656390444e8005000e02e410381d316862c0442587d70dd13f860e480d106553dee1828fe49e6719dc33d867d0ce60c1411b903b1ef63acc5018a6b160a3bbc1b58a9d07be2d34765834d1d5e390444e8005000e02b405c820716863ccc5804f7b8cee19cc182886314f22bdc1b58eef0bfe411c5554eeb83a63baa75ccaa71dde2bca02ac0551d3b2c444318af8974b1ce460e48fb87be366454f48dd860a0ca41d283a3019605e45d2469f970623742868b5e8abf0f841ef83e317063b3422688d9119e2d7c004894d12e61a0c2c485cf109616943718451091d015611b80550abe29ac56c888f0d3e18d431889bf140628fc581836b0be63f8234fcb030be63b5447d455f8cfa19ec4df8a03147e29ac5828ad9160617cc7948b330abe0f845c188cf1ea223fc44e819916023aac3564055860a08dc02a869f1d3a29e453b8a670c6a227453a888b1d0a2984511888f07c20f8c4f387df119e23fc2f983dd03320dec7928a690b12222c3ec888f07c63ae44254e9d911e0f841f183dd11163a141828e9d15ce26dc51b89fb15ca2a641b5889d06f62b8c3ef88cf11fe3c945988f291ef63f961d98e3a9ef7066475586aa9d3b18d474e90509d73172c355843b0aca2e7274ec88f07c20f8c1ee8e8506d617cc7948baf1daa3ae44f78fe51fbe27fa34fc69f10c629e26d0c3ab074a0a5c1638f51168523764448b83102214545af469f9b421a7c35086770ce60c1446e8f7b0136295c5158a3b06d60f7c1a68eaf01d2081c5258c991d3a178282ac47d097d3dee33b867b0cfa415459789d714362aa41ef8365169a3dec1d88f51113a2d0c3f08b2aa0ab19ec182836b1e522ebc7a8905507be27bc5c148dd8d3e1a8433b86731e3a237404d8a3b01fa176c2f086091d3b11f4659c4bf1465237634f86770cf619cc1b58f29175e3d44659855f007627fc07e85db0c122372659cb8310c6287a02ac237073201546598e851d3a298454c8a2b0be623ea659c3050cfa19ec33b8cb31446279c53b8a6714c217cc75b83df169a3df4765505784ee0eaa659c6770cf619f41828cb315ce28dc4fd8ae515320dac1ef8b4d1d960d347578e41113a001400380ad0172081c5a18ae31e670cac42587d703a61ba2659ccb30142027452b85f30d5932ce33b867b0cfa19cc7998b2f13ae286c5548af507be0d945a68f7b07660ec444e8b2b0fb21f8459088d51d5623e40cc86ad0bc617c465985d89e670c142f98b331e6641562af803700720d4c4f7455f86d62ebc2af4f3386d62ebc33d867d07be0f8455589ef113a23547f08aa711f2158c7994f7783920caa02ac23700aa29e453b8a671eee2274829ca7519ca404a818cecd0b993dde4f38a230ce619f433d867714d203f42ed85e10c1211f45328f77111a40c444e8a74a06317cc2b287e111aa230402384be9eef19dc8188a6880ab08dc02a8f7715ce22744338f1e9eef223c1ee8f771daa23ec828cb2f113a2cac7e6cce51fb123ee44783e107c60dac7948b33175e3ae435386a5143e066444e88fb142e158c5af405580aa36864318ae680ab19cc11b8fcd00aa223481d8da080ab19cc7e680552077028404e86ac9f9b178c6cc8b309b4336845998f1d90c62cba6d0c6771b422bd44dd89ff0abd368633d867d0ce603f42ed85e10c1211f446e8b2f14362b4c44e8b2b0fc2159446a8f1c91bb0dac5d7855f006a287c4fb889d1db2285a2afc36b11ba157a02ac0550cee2ccc8188af496670dac7ab40558cee3f3402a805b1b422bd459989ff06d63f826d0c6731b4219cc7948a1b01fa176c30483e10cf619f446a88f903321ab481d836b165e2b4c2b2889d165540ee02d80551fc13f361f086770cf619f48188af715ea) (ReplayFast.packedGroup 6 0x2a444548057209619cc33e867b0cee2a0c38b8a7f111a33c453d8eb706160d3407485db1b4217fc5404cf18bee19dc541867d0ce6289c4f589a719e21fb47778a810c664102678d04915151c5e5488a87111a1c5c75b8cf08e2f1f4c51389eb134e1c5c54587e30fda2a348458a810c6621dc43983b7077217cc81b508b8bf617642ed84950932040c082898d2072088417b83f1050a0b8a825c88f00af2a1c02b867721162a0a821c3b710e91c5e514873f093a32b468885e10206263202bc3e107c62a4451389eb134e2a1c02b85f71bce3c04542904b1ffd015e52f888b14fe0f7c53d83e107c60f7451389eb134e2a1c02b83632086379c81f862f0c6e18cc7ff8a81076e185443a8fe30f422a2202bc3df14f60f841f183dd1012289c4f5837b00ae1fac46a88d91182247c47680490e2e423e124824705360bb238bca7b03fa1c5c1af80fd1442403c541405794fe0f7c53d83e107c6202451389eb134e2a2c84988d511b2230448f8bb300923bfc176805700b6423a849c73f0fa628a44d4852f0e5a08941138e6f0d5142463a58c30a11f0f841f188df1dce262c1db87ef0f2621d2846c7370e1136862f9830b069a3b2c2c680ad016a36842d3504981fa412425285e0a0930dec79283f32091422e1ee83df1fbe29ea844c6091b3133c64478c030ce633c4541508780aa41ee83d8a92a10b1b8c100871aa107110428d8474a0f7218c542502ba0561034792506f8d4a05cc356506d88fe3f22829c8e916ae11fc807504788de4032810c0c70b7540362fd85b29ffb02b40784b69838e2da27e2c5ff0b6d3ae632885b691f719447f14055846e01544518787161a23ec44687d71e6506ee0dd8ffc91f708dc02a878711322c3458888fb15b63ae433983df153e0ed452189c3140e357443a863b0c7a1e747738fbb0cfe2baa75cc78700aa08dc44c8b11076a2b6c50389c314863ae24fcc61f13f13ece468891b076a0c147d94eb99116357443a87df0c7618f43ce8ee691f708dc02a878711322c345888eb90ce60ed430b88fb1d663d1643a87851f893ae602a82370f0e22641ef8a9f06fa2c3475c8b109e672c2c4338af89d730ed4445861710b63d147048b068f0f1e1c75c8f331d72015411b900d2026228c53a501394d622343eb9012a0371e14809500d80aa3ae411b83df14c2228c8068fe69feb0bac40c4fe7a0a629aa75cc78700aa08dc75c8fe71f22223c33b86731fea0d94722901aa03f1c24386874f08e53f9e1ef88a31fce19cc33b8d5d0c663fd27f3c3b51aba391443a86370c6626dc51b89fb15c61e745fe8ee69f672e347d9906c9f93163c2e54eb980aa1e1c11b904711463f9c75c8fc906ca407a7e4c3951aba19dc30b8673204241ec33d867d0c6e18e444683b50fc21f645a1885b10ea1e743ca906f16bd3ae633b867313a6294c5798eb91dde0d947e44fe78cee185c33983df072a40847f38d5ca103219c578507f804a009c196507d8f362042810d02113dd3f9e1ef83dd0cee18e4339907b0cf63f9c5c1507ba04e28aa83cc09f102d411e8238a0320f2222c3ef888f0f0e411c1cc8d5d1c8a39dc31b879d137e28fc7735079846e0154823907791462c02823c055046e411c3c350758fc209dc48d88d120d7219c5274eab81423aaa823c8a3111e3a1444583dd072a411c01d8035142e27bc3ec8a0f140a3c944fb89ff0aca17ac25f50479d0a0e5444783e107c60f7444588a320d61f7c3ec904720e941b61d481c904ed3f9e31786370b6e41b40638fe716bd41d630b885b076a357472288750c6e1e743ca906d1e761cdc5508f2515d941b64d58f251375411e1ca88a320d6223c44587df0fb2411c836507390ce2c52838c867163941b644587d90fbe223c1f083e3076a357472288750c6e1e743ca880b20da41c42f1885aa0e33b5483386aaa0db41b4837c9c70e6e272a836cf3b0e6e2b2c52385eb1ffd411e1f083e30c2628244e58a4b11aa27e48238b12a0d7223c1f083e31116294c4e988cb20d3219c5925047876a357472288750c6e1e8466a47878f0e3b368238a788f0f015411b8ecd11321e1c5734fd1872a281259bc5890b951e1e4518b2d13b6296c50f87870ce619f433d867715ee3f443058aab0bb20d945a687e10fb23c5c7ab8b4316463aac7a89067093a1ab42f88ad48f0f228c5968a5b143e223c742888b07ba0f8c1f08aab166e1f4c3ef87d9119e2c8c47f906915aa17c4792878715ed41a652e89dd0e861cac39684970936089411389a120bb1aa407f835aa05703f4305812a940b187c50250198876123a3c3c5650d561e1c0cc50158aca205a808c60716953b367668b05046e226402a4f138a861612766c055046e3b344318f12a00311f42224f1393b6296c50f8305111e300c4468c070ce619f457b85fd1dde2aac1b28f1711460e54596885b0fc21f5c7898b43163624540e98d3f06561b747d08277015e0eaa7fbc7d71ec13b3602a8ecd046d3f4633986771fa13fae5da8b1a9fcf0c141d890009d9b0f7c76686730cee22645558fd19f762bda7e3c54909f93b364518899165a33947b04b3786fa2264555405580aa2cdc7668ae51f222c3a766cb371d9a2c0a7c1c7a70e0d3b3659b805514ee3b341b28b0f1fda3f9c4474ecd961e3b347c88ae49d9b2c3c7668a769dcb22bc5c14b3780aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c7948d5d10ea223c4458f7b0a2a3b9c46887e713021e8a79cc1a91e713dd68688237207a3f3444783dd07be20341b1836b15ea3c94554480d87c20f7c1f1888b19ca1f647ba880ca1e33a042af480d8fbe1f6478b8305175a0f841ef83b51aba21d47bd879b101a23347738bb3006a3bfa7e6c23721a23f3481e50ef90ea1e1487750eb9aba410431e863b1dcd3f36875836b16060dac7e650eba1d6223c1f083df07c643d44458ce521e21f647ba50f58076286c4fd90f38bd22cda7bacb8d03923c5c87682131eea242a878c88b0fbe33941f083e3171a072478b8b831eeb0c141da83291aba3dec7ba50ef964e219c58150eb876a0c1419480c721b2223c4458ce50fbe43aa876c09b013e0922875cb8d03923c5c18283b5065243ac7bd8d5ca1d70f841f18a03147e3dd45c1503d965640f4579836b076a0c1419480c703523ce4874ce85154d3ce61bd8f38a1cf0ed41828329018e16dc872c62f1ab940f61b58a53142e0ed418290e515c617a42c483291eb2402c2e5888f1d0a40f444550e586d60ed41828329018e436458050e383521b3a870c58914cd437e2a08582a1bb131c21f8474a1b7435c5a150d98c8e16da86bcfa1109543564318a9ca1a71b3c36a85450b05434621d8237219f187463450cd8dce22ca634c8a518d143260e98d76a17b18745d550618c3a21525cec88b19ca1f6458e443b88763b324eec68d0d161aa238bc0c70b5113d61f18b9c887710ec7408717060a08dc82b9061165e13d41b5867313ba06a457b86050abe1b3c3698aab0a460f7c1a6858301d2150c2ef5061846e41846538e81217a4322865c0350072282c0e98246a193417c3eb8b4d10c6432283cc0a120f14326859855f1539431e1f0909c8f8b1f0c3e250c588aa338a861cf8b03a6291a860c1a9217f0dec21250bd90c60dac339905f0fae2234856867f1e520c145d68ac714061ba47738b3315b206a4308865b0d9d42ee22884b6a16f1ebc01780310e1942964308a50999f333c85b4d45805a00c44dc865b0b79333e05280a9199e1b522afc1a90c0a34ca21dc43b20ae416411b90a5046e157c6a250b990c62bea6a2c2370ce642cc3008d44a16f029405486d2a16b218c4e04d4590c2218c57f87d70bb211f424e8d4515f942ce4318ae8a007196c2db455f895a1a742af9002a15f00ec01b85ce8abf42b42af8f8f90c6280a2afc36b1e520c145d6855f1cce3e3a856c863147d3e3e33f868106d63ca41828bad0abe22343f08f8ea1472304024500386d60c1485190ab0c1a196c431900315f5428e85190ab90c62b62851c60d215d3e06024824b048e0af41764efb8dbe212a21dc4ad0e2e08dc82b843b143e296c597836b111e3a1444583dd07c60f8455587d90fbe23644628bb3009206a41bd8f811dfd10ee11b843b194d37be02e89609223115c3cb8f5c887712b4182836b175a223c742888b19ca1f4c3ec87df214637bc21d8efb206a074c7c5832b0b3e032c7c688b1170510ee44783e107c63a142c485e91096172c21d848f173a253c04d809f12223bfa77dd0ad174a3bea851c3050c1a196c7f190a32007074c801832aa147218458a5057965a34be4318b008e2f08dc38b8d2e9fef18146cc4f998bde403a697ce81060a227c50f8a5b165e2cb41b58f1709ea06a44ee8af70c0a34cc55583df069a3abc5a681ff180e05f416587d701063b2c48d80b520ad27761b58f17165a2c144ee8ff71119277658281a90ce6276c52d8a1f060a1a741ee83df1112157c5558ae706f61844323812d0d9a031c2ab90a306511916608853b097d13d65968e81060a223c742888b19ca2aac3e987d90fbe06a41bd84f515ee181469744f595562c8c52d83e1143e0f8c46788ef16522b545978e810bde403c23e87330e56089c112876709ea2b9c2c48645109513d652e89dd0c2204b409580d701f22684354846909e91c5e11b90ab0e2d3e3e46c8f8f1f3142c644687d720bd42be32d8fe2a15b218457850ab913e2cbc59690a5a14a22343eb90a99652429e4338b049f332d0c48a88f31e520dac18285891eae17a446e884b16be3e6418283250196091c09981b920ad429633983df1556186c8528d9915ed42961ef8aab06f6186c0d4888907ba3ca41b589db14b6287c339869d160a157c5738647213e1b3458d85571ebe428e40b83af05ca10822afc67f060a3d5c2f4869f1efa157a850c60d213f191c7f14b4b8c022d2a38bc88f11161f4c1f083df07c60f742568305113e287c52d8b2f165a2aac1b587d90fbe2c8c46c88c5176601240d4861b06f63bfc1728421075e3d7c1948b1b018e1ce4093872d0e5603d41128497134108de11b805711461c5a84dc719108a172a38bc05700aa2a1c5478717150a426c44687d71cf942763f0888ca13719dc541867307be3eec53d5099a082425466a90978c6e1e6c43950958c72424e1dc88768e2f1c5c4475087951e1f5c825ca8d10ce2a1238bc88b00aa0f7c53d83dd150e421c02b8a8f0e2e412c541837d1e49422e3ce905d85d22062825c5eb07c20f8c4f58a270fbe23544d390412093379c7808cd4a0830edc6d0c79d10e91c5e53f8717111d33c62f285ca8e2f0f741ef8a7b06fa222c51489a90fa61f6454587430e5a1cac1128227092e126c82e804080af421c4378055144e27ac4d38a87046e) (ReplayFast.packedGroup 6 0xdec0d48429025a0abc0b283da985f084c7f38237185e3dbc1ef83dd1be20f7c1ee861b194d3dbe61783df07ba3f9c11b8f6f1be3229c6f84f6f84260f7c1ee8fe7046e3dbc653cb33114e329a599c36b076a0f841f183050bea3ca45998d5d10ea41fc194863b0b3a168c4258d671fae3ecc3b783a89edf084c6e7c2371fce229c2bf8d5d0c5e1dc2617cfe7046e30bc6e74f4386d63d7a617c3df07ba229c3088c2e9e7f1fc43964eeb8a2a40726e7cfe7046e229c10983df07ba30bc6e790e69be343045544dcf86c606a42124ca7a1822a5a64ec02d006216f2617d0c1153127062bb8c9c8823219c6c5862c84270f7c7f3823704261044555861d11422eaa320c4470b65104630e83df10c643fa109c3df1fce0c1411b84110bc6084c1d78641143e296c4ed8aab165e0dac19383290392031c3088ae70196186c30281a906f63a0456a8af7024616240748f590b9e19fc23f8ee48c831904653489b88e235ba320c89b075e178c1ef83e3060a0dac7948f5f175a0c9c19481c90c822ccc06589c1141627245238a4907ae2f3430d860503523784280857d15962bb43688cd50ce6414a4e0c5e30c820dac18283af16660c9c44d89c09163192c52088b09383071c3dc8f63075e2184384870d13821d2c2238031179a14046b38c2f007600d425e89f69acf028404d8fe8985f0c1419480cb175a3d0c7ed884b0dca1b8458e4641875e0dac7af90b9075e0dac1828327038e226c3dc8f6310c219044e0c089010e201c6b3464187b20f5c3dc870d0062218c7518ad884270f7c1ee82130c8113d61768efe8427329c27a83dd04261afc3258a411136109c17e88b193823782109c80907be0f8479482131b9d13d644d83dd09ea196c35f864b148226e421382fd1bc113d627a889b110e218c3c0836b060a2bec0e986fd21560cac223902089eb226c3dc88870cb642aa208cfe7046e104482c83df07ba0e6427a88b114ba2aac453804d83520dec21482af07b605a40b286d5025a15fc02648b186d60ebc7af83df1162226c66789c907ae30bc0d48de11a8b15f436a48b19136333c1ef88b10cbe30be5e6802b005a26b40d4837b025922c6182836b11361ee466783af064e071c3868031179a15f436586d50ce610546f844f586d60f7c1ee88b11ebe190444d84f511c7430455044f59136333c27a48b187be0f74320880907be0f841d888e304270dac18286eb03a62eb419590cb0196167c458884b1216248436e86d70425238e44d8ccf2172226c27ac7b9110e0f74325889b138237840d482fd084d10461ee8fe7046e10444ec8a59165e2b9444d865b0b6e13d45e6857d0ee306a436a44f59136221c27a8c0a88233f9c11b841122120dac182877107be0f741d786730c82226c32d8d452006333c3678c2f110d104620884b1a15a296a208c36b07be0f747f3823709623d7c4718ae7147226e454c8add11361ee44308eeb07ae2f346f0857d0daa1b2c208841506b230b441f872505be154c4034eeb9136221c6f082fd084e1b0c6f8cc7d107d238e1b58305046e1dc63b8836b060a0ca406390d916091dc632d8fd28c832aac45390c08a2f0bf441f44b187ba0c141d7851709620dac5d64517932e278450f89fb1136196c4438c0b0b6e13d60af842710621b52258c3dd07be0ebc27a888b07620ecc1b583e3060a1a7447190131706259432084b10a2e3bac8688dcf1ede2aaa28bc3e107c6237c4c5888b07620ecc1d788090fde3cfc6f844f595ce2a6444d90c0896320241d883e107c6020c49182ed07663b9c44583af06d60f7c18290131fc23bac86880c70656072425885ef222112c644587e307c20f8c46c8bb3119e23bc1ef900f206213d445985911dfe212c25984b10ed61dc428b503187be001c2c790309fc3233c47788df1316222c40487ef20be3cfc88784871f31238e44583af06d60f7c1f183050fce14f44718df103a60cac063905f15563ce457b4df187be444c256905f1d022aac2af8af691c70ecc1b5830511c617bc6f8836b2026442c0e990ea91c7403c2e588eb11de16442c788e31fc222da889d109202644468878dcf9136221c4318dcea21f2c1458d909f15a9084e109910d85da090a885d05f16363f8c56a5109a1562b9a875c32b018e43462db90138cb6191c5824fe7846e43444068a751fce404a81ec1af052a09da80dc61d20e93f9e53a89e71346288c7f3901b0c22299c302903d14d1406e444867307be298453a89e71346288c6cc8a690cfe29ac80d90eb14cd441e24785cea03706a453a86470d9a155c408901b14e944160d981d8a20717a47ac480d846e433c4065101914a1b2a87fd075153943f64528edca1f7420457450f9914a3b8287bc69d203943d63ca8818a0eb22945d54f75855e0c02406d0d1046e3dd4406503d8cfe43aa7bacf75207a41d2877c795102141d61da90eea07b0ed4182836b1aba21d4820907f064e431c7bd879b0f0a072481e83a3074a22340bc8fd720ea28fa81ecf7b060a0ed483f888920f23eca7bac3b5060a1a745958a1713a6294c1b58f5f1e52357443a8f7b0a2a23444c087a31eea3f361d1876d11193dd66ae83b510ea0dac7bd83e307c23ec44b7480da1a208dc7ba8fcd111e203452b8a1b13ae1844572888b0fbe43aa406c36b101a223a7e6c3b51656285c4e98a5306d6)) (q (ReplayFast.packedGroup 6 0x1c2c39a8881109a00b403289b100ce21bc441833b0875019e008800f001a268471b8031005e1c343c0887480cb0194033886910ca1f3271bc2e7139a00bc018870b0022003c00687350e1a00b41d7833b131a38dc4c890b713420ed48a3c86912f1449e1bd81a9084138de007800d00220194033876921d61f326bdc1fd06c10b9e008800f001a45c44c68d7b05ce2754018802f0e1a1c2c89387810f721d2c4e889a1136a1b7c4398875076a1c6438d877507760ef424084850a0e46aa6bdc2e713aa449c3f189d085cf0044007800d110225ec8b8898d101200c401787d9101a0b9c6bd8e3710210b9e008800f001a22044bd8031005e0b9c71b8812a2670d8c1b5915a9af726b419f899f132e2234608888b02fe317a440cd7b002200340078031005e2324317870d0f0222048994d7b935a003c008800d06f246dc00f8d7b130e46c46ea8753109a26e48a38d6d01fa0d6c1ee8bc09adb26e44da802d005626f43108589090e06a46b685cea28f003c00680111af6261c8d891b7003e26b41bc802d00563fbc09489bd01d2451c2c491610b9d46e60d086cca36f26b41bc874d225146d617291b38fb2204a8a3c031005600bc3a9870f04da138c3c09146a36326b41bc85e31fde178c008800f001a45dc73a51af86e60ce28d6c2c9111946ae4cf802119aa244c4a8877b858613943bd4d7b806200bc6bd51a9861e163442551a78a6615aa8d2c38b0671468e35685350ad1468622a8cc7108a16a2893c031005e449a8cfc031005e1d24385519d8bfe16e28cdd0eb1341466648381d8a32f14ec38c51958cfe120c2e55193917625b432151918306041a8aec74510b544f689e888ea22f18748ae5113872a0044007800d0c3e45747df801f22263f5c88b4fbf91463efa8c7c7d716f5463611487329d132724008800f001a27443c58e88a31718bc43b51898fce23528c3cc110acd46161f3834d02fa223a8c1c79f1eba46062888872935b26b4008800f001a45fe43589749b430eec6d0517d8a1a3fd28bdc4530a1a12da8bbc3911edd45d643289a0a27f00c4016913ea2cb0f0445d8930992b227464a443b8022003c006843b131944462f18dcaa16b2794018802d0022003c0069110935b003c0068011135a42d44d0515d872a3dba4d6c9b1135a45948ba89a922ba45644ec515d935a45d44d4915d07be0c2c4cf8997111a3a14603834d069639040be8083123645da8bcc63b10e545de18583df1dbe00b4008800f001a00bc19c833b070a0ebc4bd8875074607fc7e68276a2eb1a748ba83b507be0c2c4cf8997004221d46ae8edf111a3a146038f7b0a2a237646e901c9edf00b40158f6ea2eb00b4015836306ce27648b9c61d1edd45964d88011001e00344e2917122ca26328b8c02d005e45be1c38338a2db0ce41fd833aa2d710c42725169805a00ac1ff83fb02453f2e33c8fcaa2cf03b42e651658022003c0068f911aba279431788c8a2c722ec49883bea2c3121c4da5159805a00bc8ac515f805a00bc1ea833aa2bb0d8c1b3915b8d2a26a28acc389067138f61f18e3c98671f7c61951578bd2345a8aac50b0a1a346a8a9c15702a6345a8a8c6090bb5453e3ef867b1115453633f8bfca29708748a4c2f305c5451e1728557103145161da8874a287086c1f8835ea2830f94720888ca27f19442dd513d980e313a89dd13510e544e67ae81d30b460caa89bc7f11f4944d642586ed0b4944ce43989a0a26306a42145129805600bc894512f83a61bda896c18f024544ae4478c0711b9444688885baa2530bfc13651278f4e1c32892c6032247229460751218e561cc43fc8228a23f1b6c36e8b56a23b182c88dc39710b13fbe016802b1fdd445688a801ea2331b4442786cca22f1d0c4e651159fae261a889c0310056019c789c4df1e26138a888c65112e9443e3ca801ea217033487fc457089e2d52875c86312e9439e0ea8d0e8f671ecc3d8806ea1a3081c370834f01d622ca860c38f1b5542e603580690f9d42ae244848b168941fe21f84aa85870b0c0da8274a0bf07bc38450598a1a4072829c847064d40c62828458a02707bc3d987b1066a0ce40b2806ea01f291400a801313312d4e0e68b52a01b0eec3d08874a0131b74183884a9faf1b5c3ec8fd70e313f861bb83589fb700ec7f04fd78fb2222c29d8fdb007622347eb817f0dae1e5483c881111aa237c4ad894f0dea14ec217850b091a19dc2b34fe98bfa17627f0cb5f1f653f6e3ec86d70f2a204425786f49faf0b246114fd3870e314a7d9c53b1f6305fc5a14ee5869a0b241a74df1843e0e041344dcf914640225fac5b70b7205a45fa4b859d522e12617c75316b7012c26f496f8dbe2d6a380c7010e0614b2109c46b201901361098fe7046e30bc026839910de229c1ef83dd12de276452c8aa90c3606a41bd8e8108520abc17b83db02d2059409180f901ea2c0c65385770d0e397a653c015002e00fa599c47f09063b924b7c3b507c20f8c182907f12de186c5998a3313ee3ec24b7c36b1aba3dec18283b520fe21d434e8611146e25ba026cfe7046e0e64109886f185e229c66783df07ba329c0268aa8994f3f9c11b8399042621bc61788a707be0f746f88dcf1d022ccc6538a969be30dac7f382370732084c4378c2f114e0f7c1ee8dcf1d02439c6f84f6f835204b26f8ca99194f) (ReplayFast.packedGroup 6 0x46ae43988770f360ee466a51a185c20fe40498802a33f17f42d9517f8a5605a403751778c5a21ac0c08159027d45d62bf860d0d9545c623e8487153617e42ec51698e82458610e872c915b1e7c4564935876a0eec1f4893519a9156678086a50d4e15640a78b60a2bf28b400a8013002e278a77ac8111f72204c374855b1de9456e44e82ff108545662fa91a0a27f15fc45386d4a27300a401386fca26701744c187a2a2531bbc8294c7987be2d341a587d318f1445e2b18631137944563ea8a8c9f9313546574b85885e3f22006c00d1709277600689dc994f003465347c5801a1f123d9c00d0f65404e006901297eb00345fa4f93801a3e4a354c00d0d513e560068f949d470034751408d801a0232045c00d011500fe006803e811f00340474041801a010274bc00d1d2d010e00680429433003450c4663801a198a3e4c00d0f9137860068de09c9b00347264c0b801a302a5e6c00d17991956006865496ff00345bf406f801a01ba3dac00d0f69444630a8124a16b057409f4fb18fa61cca7b7c29105713a26154828893a300344e84d7b85f2098a606c15f084d2d4e43283f893b30d9c181832693ab14d47d849d18fa61f6450c898693930cdc19d838d03e927160da8210937b19dc35249b988ae113c5a949b18fe21cba4d6c57f0e7e13724cfc2051f0e1c6a4cac1d103962d524c6c37907d637ca34ac1cd060e0caa015c37906bd008630c8fbe802304141ad400f8eae217a006c011001e00344c6899500421a544d685e913d200ac2f9855f1389263634a802113aa26b4008800f001a17944f4838313b11a560108011001e003488889e4804326b41bd80208667207436842c18e82307a04bc4a90bc100c63ec8816805f35ec38d4021806227244d886950022003c006802113721d643a39114805b3f5c00f40218022003c006897b00622724160801f13621e5434a84ad012e267c0168021005e356443a83af02ae0ccc4c6900d230644bc7ae805d108e1b6c4a3913908b10b06008800f001a25ec40489b10d2a025c4d68011001e00344de897907d627441ac898d03fa0b0460689c493a300b401783c306650b0601889c9133e00840e99183201a391412188d112460bb416082bf111926f64d880311392025c50a915a93630044007800d136226824dcc031139226b40158011001e00340178f6e936b0b4421449b18d2a30344e2800f001a00448af89ad13a20d6c07480fd137a3e7c85a46958d2a00c44e489b513721154008800f001a466c0188011001e00346f88e8891931094210883511511a56008800f001a45fc007800d00221a544c689b10022003c0068975227e232487289a0a227074c6c7884717153fbe3ca8cde9edf09a410f912903fa261c611801e9c6f0f746e5c7e31119360e22586db0df132762bb8838934b230402340978022003c0068097193a261a04bc3630022003c006809713ca372c4ca8695131a0dac4d28e37135a27446f94c9d8022003c006809713ca372c4ca83630d2a26341b589a500622724015802f0dae327430a85ff1ede26d44de82ff090e360c1314c9d801a0044007809713ca372c4ca83630d2a26341b589a51c6e27144d6802d005604b47f78c9d032e26f431786770d4d3dbe01889c90dae1c44015802f0c2a17fc4da875d137a121c6c182689c6f18448bb4dcb8c2e372a4ecc9ad0c163fba4e8c9ad07d626c44e2800f001a00444c689d100a9275688b89c4932f18cc68d409793aa003c006801106c6025c4ec8695131a00c44e489ad07d626c44cb89a1076a339c4c88df190ce25d24cbc00f001a00441b18695131a226442b8997222e01524eac00f001a00441b1809713b21a544c68031139227544bd81d3222e27143c3897922ea445c4e280311392444c3198f89136927564d6809713b20d8c01889c90022003c0068df3132e261c4ea801f1fae26846cdc89910ad27561b19128932f00c44e48011001a003c4cb89870dae1d5c3ad801f136a366c22a89a10dea1e0c4308990932f26b4015802f0e8a37c204bc097138a27541b1800f001a0044017802d066626341b589a5006227244d6899f132e00844e88df31c6e261c423884906120c1c18b831917121be42d38515089e18cc31a88b31342233464a8799003d27464d68011001e00341ee8c03111a27a44ba80fd10ce0d744e8821f0fc6261a4eac3630022003c00689d5131a0dac4d289cd13420f244d883051c6e26b4015802f07fa45a41ab82629c6f00c44e489ad0022003c0068df306b6261c07e86d7137a35b62c4884a93ab0ebc008800f001a457c4d489a0939b0ebc4d4c63310ed025e426859506c60044007800d012e27544d48d6d130d26a61b19133134a1d048944097806227241b189ad005a0044007800d005e3dbc4e680971be625ec1b58e36812f0d8c4d6802d0022003c006802f07ba0fc41f98097111a1f4c8ac8357043e25ec1b589a922d20cca8acc9ad06ba1ccc074847d094a26f485bc5890b9d3dbe426859506c635b271bc9a922be0ccc4d08dd5875e38226b6c9ad0056157c7b7861b1ad9303630d8f6e82e705c40b9888e91030dec21dc0fd18410b9e07e80678c0a3032032c2dd045500c6007800d0022019c4ec9159131a00c401782e71baa1d444bd880d12f2019438642e780ce467c4ec4067806200bc17389cd0e1a))) (q (q (ReplayFast.packedGroup 6 0x28e45228a35199e16d452486bd1abd16d639c8ba688ff11fc5998a2d01d202940518d3088ff359452685c908fe1cd452a873b144a2ccc0748c81146a278405280a30132267407680eb0256049406385b518f641b45fe85c7168931ee2e48d65149a11fc59980e90146029409280c70e6a29546408a3523a218bc8e48d17147116d61b485b48b8f0f943f088908b6b021c0428089061a0e1c7bb903888ff2ccc0748d65014a028c04380850112292435e91d1111e11fc42485b5068604ac09283870722031c6b090388b6b2ccc23f85c71092359452685c914921af48e88c81146a363451c888f11160b340bd8087010a02245168c7b2072427c29b87df096e295422387410b6a28940638d28a13f278404c88d911da3e6223fcd65149a292435e91d1190228d4599888f11160b343e9817b13c202640438085133a02248ca85cb1686236423e847f213e28b463d87332072087c8048a2511660dac0e980ad06120caa84fc9e1133a03ac1a390d698f7359435e91d11666223c1ee80e917a917266408a351aca293459985bf0112172452486bd23a2363451c888b0fa61cac63d84a69b1b03a405280a30b12115484f45c99902359452685c923a2222c3e98d8d1fba16fc0448e1f894e1caa6c6ca390b12387c2e545c999ea29746408a351666278405480a701322674317887310ee1e0415285c9111e222c0bd87d3059a20f452a87df23921e6c5a18a3922a62d7a2e4ccf514ba2ccc31788730f02290433b85c9148a191c51c8d8d088e1c1a84fc5a9018e0492599d09f14722ccc6b291d4a3bf04b409580bf020d47562c48087010a02242e68f9f23a23724522862f0d7a192c2d28a5d18ff111c63f8872a13f2ccc6408a350152029c84f862f1482191c32891c9148a297452a867711161f4c43987811079427e5998d65149a474471085d09667320451a8d65149a2ccc39a8a55213e475451c91c90b6547566b28a4d16661cd452a873b144a320451a89e10132021c042899d011216242e685cf1f863e7c34091d11b922914317864b0b4a297422884af10ee21cc152915316be3b1c5a1509f888e427c8ef8a390b4a18bc8ea51dfa13e2ccc6b28a4d0e6a29546408a35239247568e885cca39318bc5208647148a19dc6a1509f810e021404485891472372484f867723a2191c522509f9aca29345998085010e02246e487351b6729546728d92966732046b28a4d010e021404486bd23a2222c2e885cd220621142c88dc914722ccc51287411b652cce6b286bd23a2223c59985b29a530dac6c74b33946a29244f08099133a111c37c81cb1666367a640cd65149a278405480a3133a12b484f8a490d7a47448e487470e7e289452a8c810ba21734445847d108a16442c787df09b6123c223894b0df2072c4574c819aca427c8e480a5014603a469480e9149a1cfc52a8747144a1af48e88a4913c202a405280a30132021c042899d011204940638c81145a03b407591d5088e2e1426d847d0b9616244458a390fc21f7c0718b4320721a5445751d5818e021c042808923aa16a451c80e323ba40e2640c0a3014a0494063812b0e8e28940548087010a0224640837509b640e422391dd83a64732640c727190147664308a5ca3ab278404c899d108a163c44586f90fc21f7c0e58b44a393359484f86bd23a2292452685bf0152028c03184e109c611f421f84792392172c2e8884901d202940518087010a0224092812b018e038c81c832b03a60e4451251d18152029433986770d9a29128e4c0a7014a028c043808501120d8c095812d017e041c071896b044a40e4135836b1449427e6b28a4d0152028c39c8ba709c2138c51c847d088e36362c480a9014a172c3398677148a1b3431785a49acb02a405191d9213e36346b58a351aca28e42c485cb08fa13843a58c3714a935ae4f080a9014e02644ce8487199a174484d88450b22163c3e987d90fc61fac447871d14aa29440bd87a71e5e35ac41e4d8da13e29248ea91c90c5e33d452291d114b9359638885bf1b1a1d2c2378a551aca476e3ec909aa13f17a42f685ef1472291451a91c91492427c52051d98cee2914042808701123724052867301521b343238a390b1217a43258a5d0c5e19fc34089e1013226742d284471aca169c439887702a6144c1528b5f16861fb48d6d1ad0e3d475652491c9148a19dc52491c9148a17b45248a4523aa190436b89e10132021c042899d01121bd437c82a31b92218c52e8d051fae379c3cf8fb518061fb402e8b5f12c22d0c0bd81731bd2475e2b486aaa3ab021c0428089147216242e58d65088e16943198a5d23a7218c6e451d18cee278404c899d1bce21cc6828fb518061e843cf87ed1f962d826afc0a501521b343398d5ea39f038c2db51cd8df2211c1954d5f8bd228e434e80a7014a02640438085133a02246af889f114e40e452e8a550f2a4034447887510e60f741d783bd084240741c89183144941fe270907f09c5472e041890f041d472666788a714aa3f5c44f8a5c9bf3029c0528df897cf0fac1b88069238e056c0af83ad084221a41678be70669471e1b88336a38b0bfc41d51c38f061dd28e0ca951b462aea8dfc35d00ca0d6a8d8c339066a05948d851bd866a46ee1e583cd00dd46de19c83350e121c2c0b2852923630adc037509d857e42725e3c745178d) (ReplayFast.packedGroup 6 0x3f41ba835c923b367452a9233079e29243a48a590e6a1a7c52285f70e9a24745168315095a0f3c524806101121c340f9801d037e12a407e83610bc22da61ee8bd0923b0f3c5248a55246616fc6628303123a28e43868b690b7524761e78a4914aa1cd4526874d144a081c181834f069605ec34f8a45123a2974319869f148a297417489e1013226741f28e4510ee0a9481b491d913a2472919c3cf14921e043dc922ea46321142d3522f85d229726cecd9d010e02140448cf514ba364e3c28d929b2b1a7c522914f13c202644ce8de70d56222c5af81731b2948b600d813e9b3b1a7c522856505d220446ce8a5ca457182427152298c16176290ec749174547c65af89d499f70f3c52480a701461cec65e42e985d228e434f8cfa80bf017c07380a5014602148f8921d0245489e3a88c38a44b19ec61a522383de36a607191a485d336a451882e9079e292443a9145075e28a4909c1ef1acb0e1419a4c398c2e333a2aec2a1053a090a174c2e9149a289434f8a450132021c042899d011221d443986370c72372443588671462294466c83b70dbe1f8c102871911163f6c44642e9a4460ba434f8a4513c2029c0528099133a36a45188d6510ce294402b887510e6425471e83af076e18dc5af837108420f744468c070fd22d0a174d223144a28b434f8a4510de278405380a5013226744398e3f10ea18dc31c83af18722954454855d23d22d0c5af82e910321a8462284269873021404380890d3e29146e483af145a38fc1e78a490e6a30e452892131b3f28b45a68d9ea4271a7c52283cf1492278405480a7013226743e987e9119620f451480e324260e1c382833ca4470f3c5248617244629543a48f0391463c0a911c617079e29246778a350d3e29142b2839510b61cdc52687d91021488636b8cc6a43f08fc260521d8c16041a90dc1c103e9486605680d0a42f16ac90ac0c70679484e34f8a450c5e18cc51c921181c616ea907c21706b148361c5861501c63942905c303069d481e36e81ad0ded48163f6888d059242922aec55d0fbe2042320c0a7014a0de41f58420879f021404380891b92219c67a8a5d14a21e2c36c92071472481431786f70dea0f3c320520985422d82902ccf5240a2972903c69f19ea29745228633240b021c04280891b5e364a901c3871b5547fe36b86f4a3fb0e545044e399c7216928ecc63323b147ee33b8b36a3f3145428786aca3e70dd419a50d79b5228c2852c6d70e353e7e2f28f9e9bf31e2c36c8ce70dee0ebc0e383349b6706fc0fa4db18f3233526cec7d72149364e7258a509ac309b413581bf03f1357e22184a89aaf1f8440b4d558eb6333e1cb885a948318446a948e98152029c3c0878b107a1cd4524469f999e229452c8a4111d228e4043808501121a7c51e85f921ad1a7e66788a714aa021c04280891b921a7c6d8888c8d3f02140438089199e35546e486810cfe229c6cf8cf514ba29544f08099133a0f8482088d523561a7c0ab8d9310e9355604380850112372466788a71b65353600c813e999f23a451c8611199d29064748d4d147123a647480a9014a021c04280890b12357a474cd61148247cc30e8a590c0a28f467a8a5d0c3628d45ff91f90b2a278404c8087010a26740448d570c5e18f46aa8a551b3a47ec51691fd19aa23a48ff8a3107d637e481c88d50fc2427444688170592480c2e78487096629346f98a2506d60922901c0a50146017c07480ef024602ac0734d61948247cc30e8a590c0a28f46b09201911e05ec2e651ff933a02645af89e11dce431c4478681168547f66d09041145228c46fcc3eb1bf147ee5ff89e1013226746f291e916862d7c6d0879d208228a443a8a31075e0a7415088191ee629245df8337144a031c2d484b506d2092a6cec9e10132021c042899d01120dec1c38a2d207237948f48da116c1355667a8a5d148247cc30d8a350c0a28f405480a7014a229c72f8673111e33341ee8a4d084e35547054d57a3e6181451e8cf514ba355c33f868123f629544538d9ca3f7181451e8a4123f233d452e89e1014e02644ce887310ee0a941d7915319aa23548f490c7145a28c41f591269aaf33d452e8a4123e6181451e91f913c202644ce8d5714aa453443988771116223c2e682a522a61f840bd8b609aaf33d452e88a71aad47ce04380850112333c45291f314b129060438085011229028fcccf514ba18ec8fc88729483178c66788a514b2290486b4d5f947a33143028d5ea3f333d452e863b0f36144c52a88a7199e178c3028d1b147947de31e8876a3eb18ec22885a4a3e711fc66290d6a3e30294051805f025a04ac05f80e69ac3021c04280890d0228f46628dc90c0a35828f7c4550b4947b639b8856a3d7159c40c51e98fc2479e1f2888ca3cb0a7440c51e38f3a21d414e8812a3c30de46f94fbd8a7e3ef28eac1e9067547463f6888ca1af35846e44d938f0a364a84fca3110d637227bbc087010a0224725c8671b9137be29a853f102136563f08b42967b1cec59e4d8d8e661cac12b87669acb021c04280891b91358605480a50d9a1a1423f8a3c9abf2ff43664c8186c2095c1ad4a41948233142f685e91b2931ee1de8e4b065d2ff63428dc8974f37bc2b44b3392ba15a235ec7950de917262f78ccc8b8f18cc66445b58ce6333223fcd65149a11fc2f485ed0bde)) (q (ReplayFast.packedGroup 6 0x144c16682a51ffd476633b85ed0c66341472286a70a06223c0b982cd144947263198daea38718242ec433390360cca817c057002e40ba526c05706ba1cc4526872ca2d30b7c11451438036006423c806d03f1445602b86590cba01ba873c057002a004c00b897889f719dc68286331c7e3ed43f686a51bce21dc4398b4322aa0a945af413180ae11bc7f187070e1639ec29582b500dd003e1c988a3001d03262a4844309f502f65af88af019204c405e4b9f8e8e2e7a86bc10306c142ae0f18ea099df0624677509f8e6a1cb2833c5f51a1941163f18a8c948b1d645224d8183263602818c8a723894086103820b03ad405e0d486d29fcf1d644214fb38db2212a7bbc2fd0855378602b883b10720bf42be8de1179a221a080c10101153cf61cb8e509e7715048224f2f87be0c2c1a94ef381e6022a746c1a10d9d3a2e11b8a7c9d133f5c5474dd980ae1adc0d38e4d107d36de10d8cb49b6b08641344da58c0617626cfc2270e5936562438d938fc630a26c0c687207135fe1138d6b86fa0d626afc6d91d15352e30c83951f7d342e53e830b14f533f655b81d314c533ee034867099eb2af43ca8ab699df030c09f4cd3959a331622a85f11b01328602b8013194d31e65479115151530c680b8af89833148c3384b978a8214642c24a5d81f6176a52cc21b06b1268602b8015002e004c4d04a558956294626f84e10a4211e2526c18f16ed2926025826c948b012c1354a3d85be021251cc1050bb5021602b8084946b0c2c63c404d862a0132406c2331019015618a805490031da474647ff8f1e439a335c7ff012a2002333c66700d619aa49ac3bd12690136119804c932b009c4ca49b9804e26e2518c03b215528b618a8fe6945300e47974a25813a419a4f0c9cb1e75275636c91c291371eec44d499d8dbe342a43cc7f922d1201605089d48d5300ec7d9469f86f2450a320c431206106ee14c81ba88ff0b5c77943cf8a92357a174c1c11d11029e22384d8814b137c2a184e28147015c00a8013002e261a04ccca10113015c0098017002a2862043c0571831021600a86a880c72b9c7cf8af680c34084195405f870627e202bc05714b20e5405183cf1492018c51a805714b21d3c042805f1b36297202fc099079e29240318a3519de1d3c03082e90f021c240f9801900bd021602b8a59079e29240318a35144a02240438085013240e43a78dcf1762295444c880d08fe2972051c3cf1492018c51a805714b20e4c4fc405780c628d41e78a490d3e291402b8a250ea6028c51c899d10f228f49198d6b14aa342452840a380ae289467e869f148a0f3c5248063146a1d4c0448087010a026481c80a7014a028c31988050c8228b4181839104da09ac0e381fd0656031c7178e228c8302240438085013240e46ae8a311a4e1902402c69f148a18cc0448087010a026481c8d5d1462349c6694057900a015c52e82e90f0202240438085013240e41b583cf14921c240e38b8d213d21e60318a35079e30c45244057846621945188099109a1a7c02b4805813208cc4268063146a0f3c524869f0e96295402b8a3110f220146a5499d8b7e33140318a35079e411c524496b86163bea474c3df1d5d1e1e063833688ff20146db42898c663762054c0c70b55018e23f84ad079e2924030806311d20a2423980a9246635ac37f87cd14a2226479e8787147902a647483cf149202a4053896b0e92228c421496b810e02140448cf514a920163c282e8851325ac4748087010a022414488a31132364c52a4289803a0f3c52488e908fe021c0308089133a278414488050e6e215c384838917da07ca144c441003a021c03082890efd278634f8a4511d2267452a8565079e292423f8469147217c421f8447010e02244018ef7149a12dc2438c6b147926761e78a490152029c6bf48e999f628a404ccd9514aa026444e8865172d02666ca8a550d3e29144f08099010e02144ce808914ba0ba47bb8a510f221e4c474888d111619ec6e4886b1462367684a8ee691d30ba43e987e311d229326cac087010a022467accf51b2729746c982e899f733f434f8a4514b20ba42fb89e1013226747228cfb14aa15943cd879d229e365466a867d11aa355e84e8d5699f733ec18a869f00aa435a67dc2e90f020f3c52480a9014e021c04280890e9a20f43e98dc91b4a33ec6cf447f879e292423f870712d748cc03080631ad633d43e6491d8c16318a3c3ca550d3e3424522428990d20a2223fc47f14b2247451e83cf14921cdc526874914aa121c34f8a450bd619dc8ed447f8d3e291448e8a3d095a0f3c5248087010a0224426896b0e761cd452a8d9d14a211fc31091c9242240e43c38db49b3b1a7c5228d09147935ae1e78a490f021ebc917496b8d3e2914526891d147a17ac1e78a490cee35aa48ec3cf1492367452a87490e9a1cd452c8a25246624741b1836b06d228a451680fd246a1c340df91be923b367452a9233079e29243a48a590e6a29343a68a25010e2474514870d03d208ac91a8a2d040e0f3c52492330e1a07a4044806323b203a407b896b069e211c185871d146211f4434886b09fe11128ecd233014a028c8ec8387024547661e78a490e1a07a434f8a450bee021c0428089018e038c06a8a3912d6476438e847d088a17843148dc8a3b31a7c52288450dbe169c8ec8a50a46b) (q (ReplayFast.packedGroup 6 0x24c04a8eef07f14dfe3b2926306f24a960e292a504c54df611b8ab91b962aea9bdc095012600644338225038a490c1468069027e18b49bcc5490a9a344a9a6c09310d6007400c83dd08ea01ac28d813f26994d4e58d935316594d661828c4ca6a7338c59444f790d60254049801d07ba111c9a9870326b213ac2a484f70a82152c80f847309aa1ce43a9874b07f24da42ec886326ef2dcc9bac6cb081a1b329b9c1290256057c07353718dbe1c6a9b7cae30b122bca9b6cae10dbe2b7a9b5cb2d165229e45558b2326cb1f549b1c6df1a6d4d7691e8a6ca6b34d4c435809501260fe49ae93590e922da49b1535b95c2385c56f535990d64d4c049809507f24d7438183dd088e4d649b2868f0d0e219c9ad875308da4da44318b7396e608dc9b35369a4ea47ca9b3cab10b122aba9adc01d08e6498c9ad5365a6ba4d8e049801d0032219c316866b027e01ac23984c709a615529b0c01d003218b409f806b08e64d7e26a84c70bb14d763818095003a219c39c822508e64d6e0e2806d05194d664359353003a1d2c239809326af00649a853559652385c5915311a6222b729a9c86b0126330400c801d08f24d46035813f269f0f749a6cbd10c594d2e6e09344a6932c545768b1315964d1e243899ca68b1be44008a8d03a629ca9a1c407080620fa9a0c78b225d4cfe5948dcb16454cf65938dcb16414cee99b888ca673370444686f9266d40168028b26a66f2c543f18b12a66b0e349335333a64e2cb2998cb9d1b272c7c5928b1715e64c7c6c9532f95ee19dc588532da6563f5c989d31315d94cae584867715dd4ca6579867716194c9e57b8b111c562c8a992caf326474c7c2e55321963e385c592531f963e121c5684dc19b822c5436f8b12a63b4c7c5954b7396e64c165968af7165234245884b7396624c1498e888d18062dca98fcb2715ca171c587531d95c62c3498dc6330b494c6657a8677161d4c5e36c912ea62b3f5c58453138cee2c1a988c633160d4c3e36c86f8a61b2cb46728b28a6172c1c6718b0aa61333e4586530795da2bcc6718af0a60b2bac56b8af30b8e2bc2981c30306954c0654b8aa7154a2a8c6ee8a9ea5ff2a1c5498a8f151a171c54052fd8a4211ca97dc29d20394be61528b60805b00b44be52f78312030c08352f390ce2ca459687d725e54bd62c186cd09fa45da979c86b158222345a683dd23c22aaa978c06b00da0f6a80bc8a7202d4bbe0f792ed870a0cf2975c2050fca1c6a6a2c8a71a894ba617992e787e210a2972c2ff0e8209aa714ce290b754b8e3f987f519414b8668d8ae8a5bf117c26e92dd8a32111293cc06f24ea49e296dc1e11b694b662939274994b15fc65252d78e561ccc39d8228a5ab1cec0f18b7ca5a717fc8e752d183d60cf2967c8c3008d4676071919ca59b1cec39652cb85ba08a2964ccc109b94b1e39c8130a58b0d5c39952c38c0a176a960c0fd257f0dec1af52bd876a38d295dc5bb021e16ca95cc2f304c54ade07c835ea56b128c02152b3947a1cc2958c73b0e614a8625283f307e24a82957c37917bd4ab610f83790e824aae52691e0a5530b4c41f52a78cc6221a688c2251a221ccc2a992a71bd60644650929d1d4207a43b352a78aa6064c1708014a54b0be414652a387e6021c1b883f119420d72950c015252d4a7e3fe87fb19414a763fb87f919414a6e48388cca5330dcc6f95297894612940098042a52b005c009801513d14a4e1138f930bc14a4627485550a4211128d3c4bd234e130252cc37314b14a3e03784710b654a36396822701314a2e1568300a513150c25352878c2244542db528583d20ce2941c339066e28343809274a36307c48d8870c8d933a0409481230d921882940c2d1060146263f49188a177455485d527f86f6308293ec74122b549ee2f490b6a4f3037c19b4c898c3648d407e8f251cde32240435277906a20a415c527587a60f44037527383fa081c91a8aa0a4e30384037526f8eb6184c1c0885aa4db0dcc8d8526b842e0102155c2ab051949a61138358874f0eac1d3831106260ee41db8b5484e309c4773526783c20cd2782c72d1e0a1cc2932c84d111a2d341ee8a9b06b232d41b88a69009a2a0a931c225042e1d92930c8330d9d497e1e383c500dd497639c8098a4b70fac1ac4cc3911a301c661517f86c60ce475b405780ae45fa8d8c057236146f602b91bca36f015c8db400d80ae00324eec05713b9329e02b8ca68f8b015c3e247b380ae1eca809c05720252fd602b8bf49f27015c7c94f9580ae3e52751c0571d45005602b80148027015c009401780ae005a331c0570cc51f2602b87c89c9b015c7264cad80ae32b2605c05718152f3602b8bcc8cab015c32a4b8780ae2e1a5bfc05716fd2dde02b8b7680df015c03747b580ae1ed292cc2a522c5495e2c5858d16dd49560ea8b89054a0c9a929c73f0fee126c397525180ae02140098017002a010c397524f80ae194c327806ea49b0ce40f0803ea49705846d54d718bde35c2924c3752471347e36c8d1ea48f0acc0fc524586fe3c92816c057002e40b2921c54f0aa6344a920c05703de417c3858529236148fe6798847069d48f654f8207161148ee36786d30a46160a8ddc057237548e602b800d1b5548de15b82b5067948ce06f922f870e0cda8edc6770b1217b43198d0510e616946f3888f10ee) (ReplayFast.packedGroup 6 0x5c23953ff8e6a1ce439d93fb0c5a04bc9fb53fd8bde17a456153f7a7ce22347d5935927eb2aec3eb8abca7db104438193dd09ee4fbc1f883dd27da4fd49af876506f24fdc097862d27f7146c2208472a7ef0b9c9fb53c38bb64f0c2ec53f996564af45484c79911a31e49ac8ab90fb22af29fbd2ff01fa17841ae847d03fa4fdc5948b2312de2cb29fbd3591576267455c53f588221c0c9ee84f727de0fc41ee874b0e9a4fc49be8577114e1b4420481a7080a4e4c8df854d27e733bc31653f1994231042f053efa6d20dc428d833902b618b29f6d3dd252e4f6a9f5cabf145a2a429f4d27506754f9e5608a2d15254f965588a2d15054f8e3c28af0a7c32b4c5878b211bba2caa9efcabb0f0a2af29eec0931b164a929edc0fd0bc14f6630193c7a70a2e6e5cd8a2d255f2aec5568ab9157a2ebe6ee8ab497372a3c5458a7f150e3774546462b975e26ba208c86b10c618ac20884f7278e2e6c5b492aea7af33f453e52afa55e4f4630893cf88224efc6c5854126e94abe1f8841107ba4abc9ca93c509aa17f43ae52af87e210441ee93d1255e1d0c8418617277d4abe9ea93d70c5a4efc26a8767043e4abc65080c3011e10fc9e753d7888e362c2209083011e1d1c9e98a11046d4f5655d8ab1156a342455e53d386e24ec611b93b0a77f4efc31653d187e210441ee93c51b4e4a5c2fe8767043e4f3e6c28732a08b411454553c787ba2f4431593c7114e10448ba90830c5a056c30890d8a79b0dc450653c788224f1c5cdcb9b07f14f1e31584f707ba2f449e353cb91462eaa9e4c68f002e004c74b53c788220f742238eef278e4f242db84d52672420c1bd81c70c5a04bc446888f06724cac3f18abb16524d6454653c982b618b46c584412106023c06e93a4a78f1044223873f0e82420c316815b06f6283411b8abb156e29f467e930ea78b176c2ec8ca12787040c24f8042a783131c9dc53bf82b616da5cdcb6917354ef639f93be8823024c2084b9b8c56025404882e105ba362c3168b9b27794efe9dc8732a77b362c316815b0b6e185c26a875d0e6610fc2ff84a6a7770e1419b83af274d4ee621f84a6973718ac048815b0b6e13542f182d305ba0b8404a859507ba111c5cd869d0c1e17e49c988a70a421b1c23a801b087e04fc399814502ba1d8c5e78dc11ace4d2499c86f5004e0a8c99f88010f3e2aec546901d1ab92e6e26a85e307ba111c9a7883f2686100419b93b70e82223c4469339038e098c02285ff26561f8c5678b9b15e14ede11b8abb156e2b045318a7d276b1e2c98b53b396521f8c59153b195762adc6718abca75f0e2c19b534f89a614842c0462b90d618aa0fbc1f7057146363a2918c9c27004c00f4a1d8be22baa315c8631c264e7c9218cc109ee4d3c0c5862b2742135426b8a1d0aaa18ac2ec818b07f2056c9d7866b0e4a1d1c9d8835d018645dc88053b1a6760dc498282371cfe2abc67c8ab4943b005c0098a1d08f14ebe1fc83dd0e7e1d6403293af0aaa208436593a506e24a0a9d7cca1100e4d0c1ae534f99824d3a9d2c73f27494eb644e883ea677101c99d415b8182056a9cdc30b0b123bea98ed31d165d4406061815b0259384e16e82e10122490c1ee88630e66384c9cd9100a677101436a510197a24e7c9218cc10c5a4e8426a85d9111e4cec88093aba60a4ca47eb932a96cb2c6c5948b6516594e9e73f8874a737384c17082d3273e228c41f4e13a4860b74170873305a64e7c1ee844727361d743af84d509ae4e9c0e38263080e101436a93951c26223a9d4cfd716554e9e1ee9338a737490c16e82e10e660b4c048939f07ba4e6c9c98bd1198218b49d093a58eb24df29d1cacf0bea2b829d0c47708f6006c50e539b96d24e6a9cfc4d30a4211ea9cdd39b24860b74170873301223304316939d0eb20e1423b83370036056a9cec44707ba4e6c6e082e10ec6134c9a183352676071c37c539b85a60b8493a84010a4220fa9a8d1770d99490e263843f08ed13de43584f70822005416c808724861c0c0e2527195aa2ca45918af71ce22cb2208c19303161042921c867248602449a884d5003213dc6c58b6924e218b29a8c4f71b16024400e801926a211d29abce7f26ae2c6a9cccab7162e2a847a48b14a72f39fc37e8875156e0ed4544524390d6490a141c28303894d5e59487831659490e27b93570e06490c4338d8aa72b223c44693290fb24caa9abc01d08f233049529356a727229c41f534d962a385c5895243a4864a960c9818b0c59490e00a808705b2071227bc86b09ee4d3426a84d7098e11bc2358867012602541fc83dd248549c60ad85b6a487025404980190b6e056c9219381254a1a1c938937ca54b16dc9c0886324e24a943aa90f927234e149c3c237156e2ae47eb8abca54b4e1c3af5271842e0de495281df24e14e1e3ac937d114e45d29c0d36901ca079403752439a26490c2a6862c82b7056c09f534d812621ac04a83f909ee0f749a6870308e24da49bd93810d1e1a1c433938727131d243a89390a70f4e243a6937ca703219c049809507f24dec00c9381270e4e243a890f9272308dc5588ab9271f2ad47158abca71b2a2c541938b950e38ac54753898eca498c9bf837906ba042c08a85b6a70f0f743a6937d0aee229c36891770812153441f5385846e2b029c1cb3515a62bd42f58b0ea703)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c293862f07ba111c3a687350e924d0c7b7940b20a2503e30285d8a0a34cf475b8d3120a23574a06ca7b208a2d32a05d27528130e1c19a4f6f87ba4d0c326806f003a18bc173940510ee0ebc17e83f11edd34c65578aad1a62179c558540595ce2b5457b937d8bce346a9a1c67126fa45b60b39342880b07dc08b8405280a45b2a03c751046e2aec5608cc9157945b632385ad08de0f748b6940727ee12a42ec9394a7ef024c9fb54079b324e528b6c6470b621c0c1ee873b22da5002a02c117080a16c40fb86470e060f743a6873522da4df2a01d27525dd10160fb8703022e32bc7e484d7098e134c39c87530e96218c20253a5846e34c655793670b4910162938d31274a059c33885d9080a4e6c9fcd2750669101620284070da54e962ec916d273534c629393a502ce19c49b480e7017e06a469853dd838a02329d2c66b07e20fcc9d253a9955e28b454053a58c4a45b42aa90e7145a40e29a1c16906754ce61ba833883ef219c0fb505195822aac591905114f14aa62ec84d50a4e11ec2d685d883ef045c31181f69b7349d419e4b7385c24aa20fbc11716e619442d886470a4e18bc99c81f70eb64d0c1c483fba4ea0cda0fbd33927ba045c29390dd16e616b42ec8651249e191c3178475003a36e4148875705fa228c42c8c0f07f607da9a1c23715762adc6d78ac0a6734f7408b852721ba2dcc2d685d9249e16c432383dd088e4ce42309343272a4f543a3823724ea4e941fc91a1031e062c8b680c50e66079402053a5a7a60cda9a1cb732672134c08b85270ca2191c9ee85b10e7e1d649db9275274a0fe4049880726860cda9d2c52707ba4e9493a91c6a673045c29390dd16e616b42ec84470ca2191c9ee924f0b6218bc1ee908308ea0074447829127524d3c2c38093106e0fe49fc874126724cac0e382b9075e372c43b8b28a7f34f349db53a985220f74447862f27524fb699493070cee2c446ac8b06a7530f7417e8d8527da1554044874127521cca9eec1170a4e43745b985ad0bb2194492786470c5e111c04a82e105ba0b64169934f27ba118439993ed1b72228c28b53ed87ba1d7499c8517038e4fb29eec11716e6191c04a934f0a4e43742d685d9249e1944317844708ea135c16e82e101220fc49ee933f0a2e4d0c20691dea7ef02541fc53dd8e6637029e8cb110bda2bda5b9c86316e54f3e44c8c6aa7930bf49d6539d9a362b725b9c3dd17a22dca6dccdc526092dce22381170a4e3304921939f195211ec26a84d70c5e17645b9939d0eaa1d0c3358dc50aaa4c1400b81851b714e762ec862f26764e746e253a987e608a29cec3dd1b0a155400b8185031e4d0c0954b73822e149c23d9243088e18bc17082dd0e6637045b98755267f37145b24b73822e149c23d84d524861764223862f16e64cee5738af7165e49c62c485e90b492dce08b862f16e637169ab887296e7045c29382e124860b7439982d308f64e7c1ee8759107e229c9ce93a4822f219c08b498796322cbc9d48b20822f21ac08b44f79322372c4c3441193ca27a44c7933f130d045e43193dd08221c0c27b8b7308d211bc23881170e921cdc93883f9012a02346c58583095235049e48dc50d32183c452933b10b137166e285fd017e17729e4c737277e3fa49e2c60f271149c639b83f127e243e49c485fd27924f1208bc3dd17a2045a63ccabf164e4fe4597411788221c0c5b9847109ee11a49ee9271279e0fe40468d4108de02542c18d8b05a60b6416e83dd0c5a04bc09d93f700de1cec15c811718f20ffc20086d126654f3e1ee8bd107ba4f3c77793d127294f3e381847127e20fc423493dd07ba1cec9ba808f28024f3c2d793f7025e18b4062854d0a924b12a00c2371576399c55e527188222dcc38183dd0e9a1cd49388bd12801350693a8d40a8034f741fc80951b160f749df862d0b5e04bc8b691c0a4e30f745e89270a7e30dc40068334a7db100415c527188221cd43a68b7327ba1c0c1ee93ef27a24df2914cdcb15720c141da8fcd22892e563b683a296e7104438184f7172a2dcc3a487370ea21d3c9149271278e1a149cd5271a7ba0fe41c49270a7c74dbc2c493e2a7c32ca45558b231b4629e29e1c8770c662b8471a8ae2a4534f741fc80951882362c316815b22da48a49cdd3c327362a0a9e1cdc7145a2aec9b38efb15714e6e53e8a7b151a2a049cd8a8aa6ef2c9c9f08b2e96e710445ca8b6916e549c619a927508ce49c4046533f8b121722938c0d522d92e6e3c28cda96e74f741fc80951b160b4c16e870307ba18b4097815b22da4ffc9388b73022f1c0c5cd8753188217842ec8117022a098a5cdc765098e2e6a938cd8b0c5a04bc3a691c1911a41146e38d81189a4cfa6c0cab92382298a5cdc5d90c0a4df25cac3f127ba104438184f724e21d2439b87510e9e08ac9fd937717362e546c09388972b0df45ca8335067210040878baa97370fc4342868f13424a8c5cd53778e6e1d443a4866b06fa1d3c381862d02b60ce49bb901b27114dde31693f12786180c8df8cef0baa01ac2c385549b031a1c6c08a2d21cd4dd64018088a4e32da41f893dd08221c0c1ee93ef27da4ffca0093770c5a04bc5b9cb730ea631e49384b7387ba111c3b28b7309aa134c9ba537787ba111c6c5854127f613543a99376a8034ffc3a5874d26fa229c72f85210aee) (ReplayFast.packedGroup 6 0x33bc99085af04ba4f548a49357260e3a4c33b8b1125e74514543514987164eec19c8b1b28ae2ca212ec06b19de01b43ae85e10e4e1c8c25292f327764bc412e9351003204f4009828f22914d4609f92b501220a340e2425d84b6097421153218c5a16dc9df85db0182024c04893c10116200c10c87328c4f11dc3a384d508f201ac9218cc10c4e4c5426a939f2905189e31393158ce64c2e5ce9320a6134c349ab8b9d2611476e339945a99172c1c98a8b0c8c4f17643169395260a4c749ea8cef07be0f8c64089ab145627bc54d8a9923b62a7a26bd33f16ca0d5637a931083f713ec08b81fb0ece134c26384d50ebe111c1aa942d21b2135c3998627287e19cca29810d86c204341ac44d78ebe1d9c22394850ce61a24343948926e90d561aa81fb0ece131c26a875f29024d7c2ee86910d1e19cc3118ca10b6e51dc63e8e9e86ab1d9c0fd846b09a613543af8355285a436407280dd00de135c3928627287e1a1c40182db011a07940e246278a9a362a26bc4d3098e135450c935103ca18a4a2186cd083a322a1aac1fb0ece13541aa8623239d0d560fd8767098e13543af844726be473c2d8862706aa1f4c985888a86ab1ccc26b8a11018a0d549d844d789ae4ec6a29930ba6164ca226bcd13143107ee23c806d19524ec43e984d703f651fca408be5290d51fe3af8767098e13549af85dd0d221a3c9ba8ea128db03dc01f44d7a7621f4c23c8ca917ca01ac66087670c5a135c00c80c128fd4ec66548767098e1d7c223873328da4ec4a4386730d121a1c0449489844e514aa43c767290b134c26a948383521b329d8c4472761520611b93d4a6a3286474f93510d121a1c00a546d8ece1d7ca4080d5098e1ccc23c806b1952111c50c822528da135e66084d709aa18b48bb8cef070e04aaa40c75f0ece131c399947f037e45baa3fc387141913ee43384faa8fb0e1c211547b846e2adc9eb8bb5157151e61da83a8a8ef177405f8e96a8eb03d401f5473840e4292a38c15b0675342e6e38d0a84430d6c1ac803f0442328227dc86309f550761ef8a9889f7507427d84d5285a51be0d4913ea77b32841ad44fb89f6507408b8447277a51b2448d447112151b63399452a8d71fe417b9392a77b1a143438689277a1d8c6408db7194151a61138360a77b4ef4a2ec013194e02141b053bd8ff2089c9de541d89f619cc08b8447283a1354263873f0eb25174a2d54679542519699b8b4ca8c70f7c552546186d229caa2ec6230ce6111c5b193b7239e0dd4598835b06b203d4020935b197e031ca2e545f964e385c590545d8b5216245768af710022bc2a2bc1c7261d5076339844708ea1404a0e874128ae516ea2794599abe223aa2bc673248a51569c18dc11ace223c44593370df21bd401382a3276620045098abb15e22c745858fb51bce3b9aa0ec4470ce65074a29d44b111d514655685f71569512e6af944795820f7c5554d5fa88a0f7c6af541d88ee50742d793b706ea4ce41ac81bf141950763119446a32304b45089191025113ee27d8527195250b4a0e9449a76e510693a920289f7045c27d88a72882510e26a84d30d9513ee27d944309aa1d64a235443a88613ec223908308ea18b40358cef28921d04a25944f288a17fc9a4880115762bc46398b0aa89f2b045918b29155651363f18b4ca87351146288385075e50e46f68ab6a8973704316806b19de04bc03685b7277e176c06080910302022c14693490df2071c0e2825711920ebc9789439158237b45555439a88a37e4a1c5449a1063a04a2385af276e0e1c50891770245357e6af8ab6a88b51145505447a39e4eda6afcd5f157551165528ea71d0d510e27d943b09aa1d6423585b7276e2f549c080dd007d13ee223847908ee3304035873f0eb24d7c3168cef16624edc5ea93e109f6009c4e3930f139d13eea218801148e282c5508b1315ba2bb427d8b06a887293c5098aa515e22b8458e84fb16155106841847508ee1484308943f8c5a1b340c093bea87b29c455c804d151550ee84184750c5a01ac2908cef06c20d6c12b87631bd61c9c39282270082155409e8012a87337b455d54378c5a33bc6405435957e2aa41ef933ca867074c54954318ca232a2a17c013027d50b63238ca8822f21ac08b5429a8521f643eb8b1ca8572c7c5688af318ba2c92a14cb1f0fc62c92a13c6870aa950667f494190bb950963a4875508e90b6616c82d30571508ea118add15c6338c5705423a60e4e749388b2719c62caaa10ca970bee2a7aa0fcaa106ce2a22a0ec74d0eb211d2a0dcaf10cee2c2a985d30b0cee4c1aa0cc68f19413d967b28aeca82f2c9c5958cc9165d50560c78ca0a8272a943c28aa6822f219c08b5411a4e24f927e4c5ad1f9150166828ab0a8032afc6ae8a9083ef0da45b34117822e188c0fb53d98c9a01ba9a1cac515d62bc45778ddd15e53dbe573858915ed34c63428405a2da19c20fbc1f70e06045c293862f088e101421f846308d2218c7b78d310e6e1d44a05905127b21762698c8630e06149c317844728164d0c3b28d310bb217849ed818f27ee0fe4043811507220b4c1314d319a6250146ae937d951e332454653438c5e111c39d90510bc2063c9a191a127ee021c3995343888e18bc82883dd05ce5002828cd3127ca28b4540937d14fd3dbe202811710c607dc2348463087e)) (q (ReplayFast.packedGroup 6 0x49d46b2422f82b208bc23894c2845f056438193f50d3a165420e8e93045d107668593e71d6e533ca6887d7293641e497d422f88e235045c39275277e08bc97a85410d9a107419a425782b2095c86fc73b2989095e0ac93fb0e06111c9fa825727823a443398ef58c5a056c8b7425784ae3a4e3398e9084af111c38181590eca11cc29093fb0c5a056ca4b917f00323a4c68593a927ce4144a6794d104ae4ffca4d87850c7a1f5c83c888b13e62ab4531817f1de93a4e1c39282845f1b2c86f93be82b3056439c875308de11b4381940b2735045609e886703f6045c08a8159045e45243b2422f8e06045c1178103007e4dec6c593751d4228642eb85d5277e4d82117d4691f2a0d820acc739262a4d7a08ac86703f61c0c08b8159045e1ceca418379299a3a4c2db86111152044c07a811525d24dfca5954cd822e320411754a79576336455c5483a7f611cc0359429111650de3399436845f056409e886703f61c0c08b822f08e24fc49f294cf29a21f5ca418237294d520e43381fb022e1c0c09e8159045e11c49f894cf29a21f5c3b293e70b2a111c34e9483299a4deca4385b70bc6359c97d888d135e268c02689a6a9a32af45168a8ea5f71e1471a8cc90fae204c40881570a1a4beaa67cabb145a2a32a66c76526ea089ca5dc37b06b1520e1bd835aa887030c01f4d118c2216da117c765088e08bc9e0837117aa4fbc19c86990a9e3444a4353c1a7524f9c82882370c662ad2117c47300d64fec3b2822f19de18b4339868727824dd41138ca6845f01b4a348bd506024bc48934159827a219c0fd8703088e11bc39c875308da19ac9b493a927ce4fac9f292710c6650a4445867302b2061e11b8ab482b3134c26384d5022e061ca21862d0d9a1554a4b8159083a106420f8013018601bc1af82d70571061e26984d51b16152ca41413d90ce07ec38181870e961cd43a6813d08e239bc11794bb1b01499693294cba656518a932ccd90fc64d74445867724c908be34488a7034208ba146cabb156a2ae46de8ab0845f1844367413d8126362c048847300da0a34737822f038a022c09e862d0ce63604742888b28c61f8c55254c995822ad43198aae9963229c464418790ce024c6c586c903f6045c0c3846f19621cec25494c799022f4ca62d429293a2d34a52cabb155a2ae4a528abc8d9306443644cb190ce045c0fd818708de11c465894c3a9762aec5568ac1156a2e6c55e54bba88208daa55ca9f237319dc54d4cb1812611bc23885830c2246e212bca2d2955061e0498d8b01221c0c2238e6f030e1cec3a984a908e601b4290828d04ae32c4a149395293a0f7ca0254a79a0a2ad212bc09309521a240d091b90c5a178c097813d0312022c0e285e104ae095412c81230842031c1d7949d294e37b49b354a7a93a16a46f68aae99631a442f086c9831218b20c3ce6f0126362c0488703088e32c4239806d0a420a3418086c9115252ec0c394a6a97722a4048806d060218b40c094a7884e10a41c392f08d931d940b68689034246e4464862d0bc604bc09e81890116071439385e127ea1b24424936726de28b4a5383af08420e1ca55cfab2975529e6f694ab1c6a2a929facabf164e2cac7a48aa88d93359c3648d0b27524f9c75b93e52936522c85794a71f5628b49fa54a7a9762aec5568a63157a1e1477a46c9870e1b2419a80c7075e16a45578ded1531232634488c90c5932c673780931b16024438184d509a61ce4236822f237222a4a538cb10ce65306a3b888a996318b4658813d030201bc0458427054e0712a5fc6910bb15016a028ab4a97728b4a5d48c983021b42130c8c904c2109aa5ec3b529772d3453d54b981c216daa5bc0e1250d52d618583691e1952ce01f8041005552c655a8677156152be1b98334a95b0abc1ed54ab9582511c1d254a99ef64072a53c3af08de1d4c2369275275208dc9f389a9156946e634491b8a94b39c455854a3874605dc099429f902e0a7c40854a187520e941628276a93f2ac4a488d5ca93b2a5c5538aa3154a39c454d549b975a269a46bc15d11ad526612a8420a92f04fc035815908e6525626a84d30d9930360b28c0ca9273b54521549195d618cc56b548f8722108a0fdc86303f5523694d81d6a91716a40aa85a4a9130c2c5544a1981123a7c50c5487817e00fa748c88f1d220f7c55d8ce5157907ee43381faa90b18cc584547f956e2d345505477a8c61f645538e851579518e55c8e85154551760ef8262805b004c4d080a3002a00b2a2cc2150389515e5538a8f06ce0ca2a1dc1df03894e5e1c881288c4f04f404544fb8f2a451226bd35709ad09766db945c83f713ec08b844703f60974317852708ea1d1c6e0933e84bb189c12e93970e8e4c54a4253d5a8c62aea9ddc1eb06694ec634285d8a72f1a742ca844708ea14849d885e30b5e14049ab8d6726a64eec4398875272e055c01382a120394ec63ae9083287e19cc34486870d0a4dd49e09351843a329e63e873284bb189c12e84d5098e1d1c23585b726a217645cc86910d1e51dc05f8ca7042a038403781df04f607129a8d39527aa0f7c7498aa3288e49ae5508fd7154d3a4e6408cb5017e49aa12ec4471d260972990d1e128b24c32749c6730eba4c849ea91e11d254c863399453229303f4640425d88ea01ac223875d210622a4313943b0c5a) (ReplayFast.packedGroup 6 0x28b4544411b805e0d5430790d9059e50b41e794251142148436a811b10b10f3e01783550c1e0b3c1e78761114a446a1e7c02f06aa183c167942d09a60f3a1aac2cf005e11dc3aa875b0e860d549c8802f059e11dc26a939f19520f3e452877086ab00bc16784770e861d6c3aa84791952045c1e7844700da4c0443393571b82513c1aa8872a60333045f88fe10d9236cc9f78db98ce618a6433930a879f00bc167847709aa448a167c863005e1c0c1678471079e16c43148db89c632cb47a38aaa9b73191c3a4862f10ce501a314c3891b710f3e167802f0e9e1cdc3a48e3110ce18a42db9301079e038498a8fc8a6031cdc87e93888c531cdc2fe93c4879f0f3c3148fe8a03f0e249fc4f318b06024c2a293be9c6300bc38182cf239e16bc4298338859f00bc3a787510e6e1d243818117203e32bc9fd806b00da219c16792f11e624f1c71887370ea21d249cd4f318ea21cdc3a4837d06b24a0421188a51e4a4e22718c6030d0a3f22167c06d00d61d3c9fd8caf0ea21cdc3a4870307120cd419c8e311e62213c06a811d08520c0416782d127b93cc67988e931f9146e61ef93009f934fcc2ed4f319d023cc2718c3891e4a39bc9f78e311e3219cc999935b0b124d0a798c389181e10648ef86c902553c6630e91229c630e2419c8bf11cde043c9f791230ce628745ce9324943b3c645628a1d15ad37de08a8ade8ab3524457b41fb965a18cc5864115a90a2c8a017c863005e149c0fd8703022a1ce439d8caf0b62191c6fb81fb022a1cd40178739195e191c2d8873b1f92149c3178703088e4fa411b8aad156a2af4a2885651a8619cc33b8ab11c6212da08ac02f1f92149c0fd8703088e04543a5874d195e16c42ac4df7957e4fa411b45598c5e493c323855927d208dc55c88670c463cc455d4d3188fa26722acd3830526359c9f48237135e27cc5568ac1156a2ae455888771a0a300c33b87ed045f3f2c2ac4115805e149c0fd8115045e32bc2d887652806219c63c422f96422cac3ec8abf0e061d4c9f59369169a2aa208ac02f0c5e07ec08b8115195e1d94927864704660a4c45482f9291e0ebc43b8ac1143e296c5918b2d16222b543ec8d430aca19ec33e8817218e37da08acfc90a4e18bc3818447098e11bc3a98115045e17643398685046e2ae462ccc37157908be698935e822b502c08a413d955e49c45584115a8224ea2033cae724e22bda017c86303f6219c09e81150e961cd43a6802f00ce08bc62c92d322e308dc6c0422f845e1c8ea1a84739b02532c93287e319b22d3444591b926b908bea1a81591b024f841178b1d15462a2c1ef9228845f49944ce8dcb0fc60f7c4458a970ce645c2033c02f03f604543a687350e9604f44338703045e50d49fd847300d6019c99e86731b021c8c11b533da8c6385c932cabb14e652d455240678d0a18b46778066845f07ec08a874b005e1cd43a68867088e4ba41179383132e4cac9578d8119b207f4932422f90ce07ec08a87350e9a00bc11792e9964e29dc5908da3155108be0fd81150e961cd42398521027a229c72f86730d0e08ba017c1fb022a1cd43a6874b027a219c08b802f25d2316499e823715762ae43f1888b0ce63bba99ec86703f604543a587350e9a00bc08b813d25a64ba697486730d0a4bd497fc2371576385c55c52f586ea3c92974c47300d64fec9b0862d19de17841b084a9012a08aa017c1fb022a1cd43a6874b10ce1c0c08b802f08e24ba49c19369046e2aec5568ab515722ac424386770fc6426a974c7350e9a056420884470e961cd43a68159067e229c97485e306f606a436a883708514ba634e85951ace4ba44b9888f0c2206a433986ce92e750f449dc7e30dbe267466c888b00760b2429d817f119e25cc49d868307d2316c532804d14fd4ba66b389cf15762ca45788b1d14e62b3c5468f2906d6121c8a28d5d096e143ca5441598c22473a017c1fb022a1cd43a58867022e111c9fd847300d605649c189970ce64cac3168cef005e4aba4cbd38311164abc3f18b2315de2b7c4cb8b08a55f2ca45788b0b132e2b820acc1fb022a1d2c239852127f61cd43a6813d10ce1c0c08b8159114e397c3398687045e104655f825794ee4cf40268a90845f08bc17b8c7d272508be00a8013082100be3f186df005d056699c815b0c5a1a1c1b893bd05ee4e4c51e8ea1290e0d7a08ac13d10ce07ec08b811502b208bc12b8c5925a62e6e5cd873b21bd46962a784a8a1bf50a4a27888d26020f7c9574c598d0a17e49df8d8b0a92176212bc22f02b21c0c22393fb08e601ac280852104ae1cec8d288a926ee50a486f92f125fe0e4421182f317ca31648a4cb2d1646511c5e04c59a85219ac2df862d025e33bca1785db0a5e15542f1847d111a45249e18e452602359ca5e83bb1c7e31641f289f31ffd46962df869d0d0a18b4097815b19de176c8d285e10bc611f4254852f2293359ca14944f1d2222340bf868312ee452455e8aa7297a37b28a4d149133a1e148bfcab9228a2a2a8a4ca131576431c46f425784ae437c5cdd3e7046e533ca688aad17362ad286fce930e453bd671a8aa68e474fec77a42578eca11cc036806b27f61a14316815b19de525c2f080190e4e1c8c94b828f05c60b9412b93e7299e53446a0c7d7081f1e1440942578672103c19d422f82b2095c86f822e883b))) (q (q (ReplayFast.packedGroup 6 0x1d543a48447114611dc9cf872310a611cc1ad83590d92174c11580950d3111ce42985e3289e11cc94180c70c1609765cd946704ba20045f98af097372aec4008ab688e719cc23947239756303ca27823715762ab455c8ab7287a2aba23bc6730c2e21641c4886725fd11ce6e0888b268a4cda1aac22f035222843a48261273e187436a426191423b7212ecd9515c108be9b08117088e08bc433886304ba11cc130846308c24d7c26b42618882218c2398867003645dc22383550ece4d5c45482611c164d4a1aac4730882218c433886b0c5a006c8bb843f088e1c0c234846706aa178407e86c919622e6a1aac8a928164f0439d8261075e0d52239c01b088245dca4a84410c5a218c433886b003645dc21f844708e61c8c049809110064d5c9a98875075e11da391c15b1a224e8223bc7670eba1ccc6c6949888e7110400e886710d618b400d843f08d211cc23b80930122200c73792d688ef1c0c09f8cb1028a503c431873b27ce111c82893e527fe4ea49f585890c7617a48578bf7299a5344a678d6711121e1471a88131022427414e91f088e718b48bb876508e61b24a634473a16a503c3b294c506f2526465a425da6c208bc431886710d6045c223825d0e461d2c22f846126be1cfc3ac8dc128f6420c23b81c726324da423947238882218c00e886710d618b400d9177087e1c8c62687411d02357c04986c9269e2f4c9db8387250633840954d5f827e01a40fa8cb1276d313622388630c5a04bc8bb87631e3e1b245e98c812662516c9958d5f2872372c6858abb189a2a3278fd0b505fe3642391c44110c60074433886b0c5a10fc00d870308d21cd43a6841119620244364822b17a60d843914cb1a16a51c2208c43f088e08dc55f94c928a245c49ed93a484bb4d8400d8441045e45dc78f84d5045e4d8400d844122ee09742088f1f196218449cf4f1fa4c21b324b9c78b15751046316886b02b604fc9d08069250d0976223811726c2006c00e8441087e08bc433886b08c611a423387350e9a3c7c431862d025e45dc20880910d9208ac1b0869d114e097436792750bc647044448d671b022d344b98aa49e3f45dca07862d08220244364822b06c24ba434e88a704ba1b3c93a85e329b1104685a825da6f6229c41b8426845f218c4359361022e111c433822f082209748ed84612822135c34880171e3e1d1c339945327a649a278fc8670ce64c2478f51db888e19cc3ae93210ecd097620888670ce6111c3438689002e4cf412e8747299a476ca29425d90ce1d7c12e8e90a67b1a243438017082219cc21f875d26a21d9a208c4670e06219c33986290e7610428edc227132f0dd41ac4411a8165332117c86b26c24cf4117844710ce104439f875928f6118422f8673087e11dc5b191da88ef3704a2d9083038e4da2117d33d26c221ac4338411022e111c4338673087e08bc23b8741132e1a3c34894d49d270da454c4997a7064edc447944b1d260dc45ea80e9255e37e40318b1088ef219c3398763132e501c3488477002d517e56185f715b508be4338465045e51263a09448845f111c43386730ec608bc3478691002e36dca29422f888e19cc9c18bd128aa4cc411788770a2a21d299ed33d09aa51ba99ed36110d6219c20881170d0e1a2400b88670ce610fc22394d70ec611de6db945a882319cc08b84470e06118c23484670e6a1d34208945f267a4da497f441183521a24342869d0ce6534c93a8411111653649d187e308ed53664458d67111e50fc4b987e307be2ae2a6bc6730d0e535600b87f920c6514aa69c8a70d0e109c17b8016a99b534467294cea9871e0c66d54a99502074c533543fa87e2b3aa4bcb2719ca2caaa42cae326ee49c457954838fde26148244d9595ae2b0c6ca8adea8d317d4564543f95c22c7457893a31a5950f63c59220a86715142a9883ea85f2bb458b8e2b160d50b658e93dd15e1509653887e314e508be6e08d672692222c37a86f910020b343d08871004e284c5788acf045e2c2aa08c68f0d0e135aa03c6730d1e1a1c4cb53f591121c7a9f9c54f0aa61cca9f7c283044600529eecb251c562c2a9e2d43314f1135e26b8e92a6ff1f5c596537b914e397a9bbc1fb15c54d86435811a86770f0c90141218676048419a533196462bdc594934715a94c063198ae089af2cc426b86d9255d420e37c8e9396622c6c5769311273928469028b6085070a0c00a4477959a17bc5774355a6662cc44cb93291c6a4aba08dc863059e00bc08b8355023611dc3a1873d0e8a420c23a806d0a4e284430b85b710ce3a4c1ca80d726ae08dc748930115813a4e1be835b06b20894a434a118e86420c23a806b0a4e01b439e8745239e16bc4278853067228446d98fe110ce3a4c3169177027e10a40488300a65b336c58a53018ce64efc8bb80910602382c2104477805e0d5423b84a991463b7223bc11b005e0d54167811708ee420c23a806b0a4e4c0497884a90bfa219c99244a98ec20e4c2db8867264a3f24348868f005a12a417985dd02121082992d3331b264cb4998530188ea149c30b91ce88ef046c167802f0eb64e441aa846b005e1d6c167838924ea284423b85b1249e0cf40f290d9811a023c045802c8ee33f5c55b447789aa473c1aa411b805e0d54167942d0c1e046c3a1873d210611d42908867287e19cc87c8e90879f) (ReplayFast.packedGroup 6 0xe8a868c6e321a14096102902496d72dac195518d897a12fc285856aa2e31a04449516d8c8e0562284c3b707720e742848ee6a0a30ee41db89cb141e292c1ee83e311123b9c7808b09114e414288ccaef111a222c1ee83e107c64cac33f88a720a221dc43a862f0a2a1e4c4f0863d02b22b7a828c3af076e0ee419a842513c207c40d3850100dd3f86531836915292eb66c0905122322c74551830b06d20f7c1a58bad1f9a21d25d6cb1d15462d345078a4b061641441b4918523120f7c76f89cb07722eb466a8fe10c7618bc31b8adf02b248f288cd2651b461f8c4ce8cd91b9626ac5158a9718ba121424083e3153628a41898efb0b1a46746b550b58dfe00ba828ca7114e651345304bad9496283c4e58b1d15461e441859185169a462466a48dda1060cfc46e8a2714fa2a34545823702371a7408d48dda1060cfc85a82371aba451434e851520a22374511811b14e523761da8305009a3ca41b58dcb111a223c6038bad1ef6293c50988dca16b2ab455c8abb0fc626744458c5d08fa19cc9ed8ab0a10736048418a8d151629ec6d18a5ea107420c828ca7120a22c72841d2650fc648a45a6804d14c141460269228a05b50a4446501f8ce6525a7f0c87327c135fe56a8cfb958618cc5644cb195aa121c57b43f78ae220fa1fac3f707ea00524e4d24f0b7524ee24a844491930e1c93c46c1802640b226ac5891ae111d600a801700264a542f7898e88e719249ec44418c0a405a04bc0171942025a208c3eb257d10161f6847286ab191c2d942cf91aa247c17641c9839209761838201037908be0368cfa827b517c2f99468823724ec6e54117845e149c12e802f022e1cdc3a1873d0e8a272486e84750b62191c7f4801d10ce21aca4083891419045e431802f04ba08bc293862f088e219c435811b087e04f495482cf0c8e512408b42cf888e11ec39f935710e64cea09ec5270c5e111c38187350e721cec234813d2816414209ec43f0bb21cd4234873b0e06149c317813d22da1814338413da7ce534466494ce822f4fb41aa402f90c600ba033cadf24e22bba017c25d005e08bc293806708f611e409e935f0eb6232400e84d5022e21ac433930b19621044891939a827b019c117862f088e219c6e0933f005e08bc293806708f61d644338dc104ba4d7c4358447027a19c49db9083038e45b209ec067005e08bc293825d08f613549cf901680cf218c0338751045e149c01788c910d60b3c231843f003a1c0c12e8117027a219c20286710822407c3a8939a882322941be8bab06b21afc4da822a880b19348b68d7e827b36942ec867110a6059c0b4833d10ce35fa033c86310d60b3c231843f088200bc12e822f0a4e18bc08b844710ce10143b2866b0822019ca0b94290c9a04f403782f903520e4421486c10aaa2d34a4e8db71e3f39bc9de44118bc2176430280fd21bd1016433802f10d60b3c231870304ba08bc08b874d088e18bc208801d0a4e1014326806f1fc20ebc78f4fe185fa229c21382b90d860a4416d8516882310fc2ec8605080b149c20284109e6329a45778af126c62a6a78fc87726753a9656d85651585365636184269ad7299c1038a9897e32c9c9388ae097374dc438f8487159d16b62bb9426805f00bc11786470ca2097429385ad173643747f4886710d6046c23093248b5b12a4017c22f0b5a0974293802f173643742ec4bd3808600fc2ef402f845e191c328862f088e2e6c433886b005e1184998887326921e7c3c5941b28a92e6e234936093931cdc3a1847a91931d243aa847a8e472b2c9968b068c472ab45578d2d1571019e598931d00ce521466492ae8ba73a941b4942086ab4d5c439930c84bb188c117c11726c2006c00e8441087e08bc433886306aa18b4435825d0e4623245cd8bd30eb61d0c9af866b272232c44e480910ba52f4e9d0809301221b244018bd317e21d149858cb1a7564c4a5f8c76129022fc48c64b9b8e06118c233940b1afd2326435862d22ee44646d284d30a42160c9cf8093012a1c0c39b8751196208ac6b5939a8e470974220801d10d6006c8bb843f08d211847f484650e462e6c46449c9827e056c85a8069139123263b088c9012602443648803231a0df41ad48c98c5a04fc9df884f10a6235a391c60f1e621b3212ec441003a21ac316801b22ee10fc22387490eaa1d5c39e84a9274211ec9cf80910d9201b41158bd303ea0d8446487490eaa1d5c39e88a30e460e2419c80c704b936365608af715562b9c688c30b1ad9097650e825d289d1c8e978842510a61c8a464c8a111910d56435835526c2219c11781171a212fde9ab8bf7165935fe39b8751278d344668886731b1a35fc3a193149aff36543b08d7f1d2136363398737261534463398d111abe363478f85d31b2b1d1498545d39b2a4c1400e85d322e21d0c1158fe1270d45c6982935708f6520403681f51c1647ca78fc68f0d22005a6cac01d0ea21cdc11585d31fc24e226c6cd11087e007423484611b1a2e6c6c68d5f0ec24634770884f239e52026c6c6910bfa50626afc553100534463438689002d33863a18e80989b2a7c3198a9897ef2ca456a8cdb16212fce9808b0a97371d1499245d3887e00748c6930a88ef11dc7438a8c88ef3a1c7ae8a7286ab218c1aa447385ee109a1aac22f022e4d8400e844110ce0d54435873d0eae)) (q (ReplayFast.packedGroup 6 0x18f48c34c79914e15fc8268c790c021e0469086ca97e319f47d44bad95c241344e78a13149e22245f88bad0c7a17a48c3d15310ed439622b879f0de92fc657089cf1426293c4448719175a3f6c22b863b17e110de08d80bd0ec610dc5388b1321ca461c4e58a0f14960c5468f88011b5e339c0e8851102ae24c645d89311116223c3f38ee7077d439658990e5230f218c59150e58ce6272c5078a4b1a3e20046d78ce7054218bc288815700ba33544ac901f16f24624340867d15de2c24300857f114e1b2a80fc53922d510de08d80bd0ec61f8c80f84371116218c51189a314f2420e68f88011b5e339c4ce92051b960a8428881571fb510de6e084ad10c6372c4ce8bb90fc64294103888b210605fc29d8207040a00e404188d9127a25341f490df086e212a86fc53b0b8610e424650839456296c5bac3711bf110de18983a1145210dc5ba501f817a29bc08d901f0ec540de3068647239d407e3f18cd924e6222c33993131913229c640c1a919490e7e2bf86010d950976181884a8237218c05e811b143e296c5918b1b165229e49d98a9311164294102820704ba267208dc0bd0ec6046c1cf8b15151a29cc1b58a1510d62aea5cdc6730cee2c2c4538b558c8e45d212bc88b04ae1c621cfcdc1073e2e6c19f85951b8212b43f18b55268a347c5dc8daf19ce2de428882a102ae19044a0894712a2017403a916a84af11f4339825696ab1f8c5238a0b14de2a24445899d25d609766e5853b02fe013462f411b9b82046c5278a13139e2c5458e8a8d14e62b841b5912f03a61e043d0879f268a28544cf844f04ba2c2c63c8af11ada0c1c1848c7b16a931e62df8c790fa62eb212ec5f30c6639147be88d1119a246c459827904b931e6453857f0c021a1428b84730d952eb64458719210a223429d817f1f52313a08dcdc102360e7e5388a8b26822c4a08dcb9b067e37043f1886b02360e7c5d6411b8fc6370408d839f8f164d1468f8daf19ce1ddca5493d7073e166c77d411b9512046c55b88a70afe180434290e50d952eb63f189c7148e29bc5448add15da35b42c485e911160c245ff868119b226742448a2882371f8c4e38a6f160e4c44445867d25d6046c6e54b9b90d6420a12bc5fb0bb1046e43988771b5e1e445238935151102f6431886b10ce42d405e8abf0236095c3a99435145a2a4464d8b2f164e2cac3c28ae519f24c7458788dd86e232222adc4950085095e43180bd10ce046c43590b50eca31e480f81ef0e1a50d41b994af235e49b48d883d300ae147c3168cef02b60fcc640411b90ce02f44358abf0e9a1d2c974825706e22c8459387e3111a0f7446e40bd90c621ac43390b5023602f43a98b9b070a07bc8d8870d06720cd43e680570f02059428f855b10d6219c816930b07ba50da2adc55b0b6653142fc90de8ab7156c982944e9737046c05e875310c621ac433928306f24b5c4318867285240b41ee88dd16462c74545896fa57a2c7a05ed0b510c621ac08d886724ca1d9464d886310d6046c433926526021d942568371285240b498583dd02fe2f541ac80e903fa529c1f08b9b017a2c8c58e8785230d02f683c83e102fe25bc38d871f1426273c5948ae1108a211c37086e30d5241048c3879b01792e6e58f8cd91649046e3a5874d10c621ac43390b502362eb41b891b117364ecc81b9051a49e484281bc86710d642d43a6874b0236218c5d6837123622e6c99d934f1496283c4e58acd163a2b7c3f487e70bea40dc58488a708e64d449b0888f20a221dc43a863d0c761e4c773536196124d7e3398e5ea6a3229c1b8857d106e15dc93a92a308454d3e433886b10c62eb41b891b117364cec3f187ed149e284c4e793a315c240dc585934f05ce50fa81bc63319f2425471e8877076e40da9a7c67310ce2b845678371114e11cc1738af11cbe13542bb80e9267f4a8c1ad51b180da46c299ec57d00dd446655685f5155d2e6e433886b10c62eb41b8888d07ba2374591888d10ce21ac1ee835903fa529c46e8b1d1e4a446246ec35903fa219c66c8b9b1e4a2bc208dc86310d6219c46e8a5b16462ca45608a79270a52d408d533b95721f8c55d4bad975a513a998c3dd20594cb606e85baa64b2af45a68aa6a64318f431d8cd4a63b2bd45958b2716421b7c3ec8a571436275c4468fb5262b142471a501383de404c3865187a08241e443a8873102237bc1dc850d0d42461c4ad895d11aa264c5af530d8dc21c62980d429289e4c149805309a8260da453a878514e54c16a14930b205a2d3455289ef135628ac5538aa328261b7c71a8def0a114c0655c8a6315764d8c54a455b93e628bc5608aad15722af454a8aaf0fb233e4408888d111647a42ad83e71ae6313a97fc5e1099a176a6b9c5ef090e35cc70152d795822ab455c8abd157639c455882e7175d4a0e9419429289e52f477acb4d1dea2a9295fca7f06ce2a5a954ca8106ce2a62941d42913e628bc5608aad15722af455d8a951ce21e14408888b111a15942ad83e707ca313a932d4290eca53449f394cf21060cfc9328a2d046e2a2c85082e727524f9c9f28589111a3bec1cd8e34a4cb533ca688785285226bc5178ab914c629f436f8811111622340bf8e3519924bac2868934a4c3022c0468371277948f618581f6939303944e4518d91be25848c651db81d249ea8e0c3b5060a) (q (ReplayFast.packedGroup 6 0x41a2486c36712190a1e14381c4a7b718dc43953d9963e2c4c5918adf022a35629ebcc37162d05860af8161066d4f4e5718fd715cd4f065798fd715ed4efe05980d09b6f0fc46db53b7913a221c21581a318154e8630a91ce99ff3d0467f8b56a4ef11f4612427f84fe079493b4ee983263ba26ecc2f70fea37629cdc0c71a2d4d3e2c48a98a69b1f041eb8886a01f005c8075301a4be0fb42134f4d9e9a212a828c38503d6098a05bc863016d356e48a895305863372498cab1060a2a0a0d6cac50cee2b2205bc867035a02f49a681ad10ce4d5405e80b70eb206b4433886b1b82356c5258a0f13962b3458e8ab90f1622b490b8ce7228a0ee44984d5b817a02dc0d6886710d6370461a91811772485c886888b111e0bfc3e987e326760f7c527905119da3b9c5528a8d16160ee4453887526a2356a914c5911095486e70b8af0a42f1e8437b917f854221d2898c6d7186a223c4568ceca127028404d8a3b090e12fa828c305076a46046ae8833111e2e0c773891502aa052c19681cd294140de456884523e9367618e85a899db20cc6ce477b8c7a424a20ec57d243506b605e80b7035a2c645978867164e1e2c20e8a9110d6451455f441d965e0e146fc426f8b5616940668cec835b02f405b87590466219c6e081ad148e282c589933715962c5458d8cd9133a372c164853b0d5212040bf88d9122a254c5d98cdd036a083c1ef82c30f260a5c43a41ad90ce02f46e080b70eb208cc0d68a1f14b62c8c5948ad5276633644ce8dcb059214ec354848102fe236448a8953176633740da820f07be0b0c3c782950ded06b60d68867017a02dc6e08673005e09bc3c08829105621d443983af0c5e10743e7851f0c5a21ac2dd815b0316523a20ec78110ea10743bd886b206d1dee4358a8d076a2aea137c02f10d609bc828877b0f1640de8bf878b2272339c3f190831b961ddc1ce8a2e8ef71d6455d883305fe1dea419c7a1208509be3ac886b05260bec20e877b0f16347c67381c7075e0ae41378777208a2224914477b949e284c4e78b1d159e2aec5469181240a1dec6ae862f060a0ed48c089cf149e165434e9037203a20cc7bd814b06c60e941ee9130883b01b40f5841ca06f19cc45393930d961f4c2fc8c5b15e11dee9e9867b0cfa4c020d6c867017a370405b8759035a271c5238a0b16264cdc5658b1516362b7466c899d18ba372c164853b090205fc3548c4f122a254c3198cf910ee1e4c3c885090ef506b605e88671b8202dc3ac886b206e276c50f8a5b16462ca456a8ae715824d3c66c899d1b962e2c22a8ceb0bea1e3c0d650379b8208cc40493c1274237049e090e5062a40dc09e939b27a619ec33e9095239233e45f48a4f14262c743d08a10a06f0c549e08dc104661a7490b8d1f19ce36bc1509036a42f1a749e08dc1159e2e2c66381c70546485a9d0d3a1277e18cc5678a8d198e40349db53d396122c2c4e18a4321054efe3c59139198e28cc8418acc835b0b240d6853b1fb64efc5c15217862a37041199217206e4f0656f8ae1146e26dc8415037a06e44e46638a33159a420c56750378c7a43943c58871149e273c58e8acf157633544669037240a2e2c4898907207a075c18883a2a42f36bc6938acf15c24e8c1c28455242d4efe7cd948aa76f1e2c3cf8a4f139e2b3c57093a308aa18f45af93ab918625749d2c047234d4e866d78877159e2b849d18a8d1716115419285aaa7372ab455794c9157248849cd8876a42b071c90a539d83c235929cdc79f027a2ab455789af145e11542d5815324b14e1e4538bcea6c7011c2605361872206a4215534f96462b549108ae6a68b3914508534193ca18cc4cc4b7583d60ae205bc863016e219c05e8b19165e2c9c3c58a7716422dd469e8a9096eb2c845938da316ea2aa298ec7eb09161c6227cc4f912754c164408a7ca60339145b0502f802640ba15fc6ab12b615a2121cf87111a0afc1648242a4371eac08b921a80cf2b7c22b863b00cd4ba633d867d0be618cc46a8fff10ee256c0a792d78ad21ab295ec371093212549518e7904414a0e10287ed214949ce28a86f4a4371eac27891f78c9214b28c0c79f230247fa886c03b00721c7281bc6d721ca48145dc888902fe429438c80390a76499462740b790ce02da21bcadd1416291c4e385e924ca18ec9ce81cb8a2621ca08dc3bd23ed02de05e87631b82046c21b8b15039602dc0178c9a9a7318dc3cf887298f301745af8961168615a45f8c1730d552eb63068354805f111c69c802e816f29cc58e8b151b82218c05b42578552486a05bcae11652273c5098a4f062a43941a88b0b149e284c4e78c35111e222c3f6825715e2440c2f48d6d0b1205ec05b85cb068e020c518893d06220fa21a8c5f319f218cc6f3903f24b221da12bc68518f1072e21b8b1d017a2c5408d8dc10ec6218c594867314e6072c81b8b0b0cee2bc412b83691759095e3399037161619dc578825714e617ec1a88bad9dde2a921a8c2070e3a0d445cdc47d01d2177a12bc88904ae2e6c57841cba40a413433989cf1426293c57090e503960d8c1b48aa5175a301c932908915e12eb64e78a13149e0f744448f250e322bc429d926483972b848729205209a19cc4e78a13149e20245d68c0724ca2bc463c8b0b0cfa2fc404181cb0402248c88652658d0217a45a18b5f1f53) (ReplayFast.packedGroup 6 0x2a2a448d44b1e6200bc8988b29276650149978ee1112150166988fe8a26300bc3aa87490eae3cc4a25945328aa5124a028abb139e284c5278af1161619dc89854058fc600bc3a487571e62512ca299455280a516e11b83891bf151562fe8fe908fa267455d8dbb046d514e58a8ab728ce08dc60a85fd2626385aa25cf31005e1d24a258b1316122c7456f91c91645512e798802f0eaa512c5738ad5162217c4635932f1a5b34b457b544b805e1d24798875518d6505e9a59417289350d4a1ec1ad1115505e50e941728732bb49898d2ca82f505c5788b0b283319dc4f654178f161f8c6bc855910e54d2e56d8ad728423412798c02f0eae1d243aa90fd28323cc45388b13163a2b7c5778acd16461e2c89284551eba2a2a798d419005e1a743a494171e620df45d583590c0632ac0fe943721493cc6a0c802f0e9243f43ab87551e6244946d2847d26962ca453c8da315554d2ea1c8d3d269650f2a1ccdc1266e1c629a5c455269534f65708add14ce2a043c58d3c9e6350dc7985417805e42f401790fd0eae1d243aa93f718d6505aa0cc02f0e9243f43aa9419005e1d5c3a48755217a3704a1c8c5b28795076a0e8aaea82f3704a248ac515ee2bc456b941715d951261ee8dc128965124a0c544b87e20fcc4d080150026005c4f2898f12fa505c4c854499b8250e4446543d94ca2b3c6d18a96a87350d43f1848714e633cc55254378fc62bc2a1ac7e3159d50863f18ae0a833370458e941916454eee2f48ae2801b00349dd541996262b7c56694178f16331aa08c57d24e9502e1b28a90937303344dc540781d60d329ffc1f10e1946be0f791ae82bb057403752738a2249ca9f6ca890dae2a2a9a2ccc9163935fe9bb8d7f0ab237dc7389082a0270e148094e8f8dbe3a3a993ca2f22c54bee0c2818f0255443e0098015221e25f2974c0ed12194b661c283faa5734dbc45e8aa6a1cf0be42104d6b955e35ac7578a98879740e41da90e684ff0f2c13f526586d6285291bcae70bd22bda8f8ca4b212628ca8f2c015002e25f2839d073159545f62dd8a0d06720794927508397e62ca2839cb1315ba34b4576506f95722ac4556936719993c3e0d386d098f30e4421449c980d2272215ec7dd214a0af4409480b8fba202c8378b429373032c4dc49498f2e09ba3aec6d7171226e437a40bf85660abc13140bd8c360e2c06f81a51ca100be431802e816f18cc6ac4067a46e493a017c0b7017a019c0178b1716261f6405f9313111502fe05e802f016e2c5c58987d900ce1d743af888b111a19cc1ee80bf0bf645f205fcb1b160e2b7467c88671cfd00be03380b7017a261c3ae84ad005e02fc63c93271fae1e5452589cb16122a2c9958aef1116223c8a788731c8a40342f687e10c6e33544f0894902f617342e8858f091d31e605e80b70eba12b44c38067005e02fc63c93269c2b4cbc61b4c799fae1e549ec896990e618bc9d040bf94a6274c50b8b2d163e2c349948af30dae17b48c08de7242e4c749028c78805f02f405b875d130e019c01780bf1c2a3c3c7eb89689c2b182425686731b32385450f8a5b16462c445498aab0dae1f6433d867d0606429410688d9129a30ac86f884a9c2b3f5c5848a8b154619ec33e8d590c6e18e480691e913c102fe5868a8f163e2cb43148a1713a6294c33d867d230240349a2402f817e10dc0174351a77601ba017c02f186e4f62017cb2d161a2c7c36b8a1713a6294c18a9181005e0d448ce8ae2817f10dc9ec86090ce6366425680bf0fb23f5c9f640bf963e2c3490280be886f46749d092d9240502fe58f86d7165a285c4e98a53230200bc8ce93d3242e4ba2033c0b7017a019c58b8b130fb2222c03380bd016e1d7c3ae89871c2a2c4c58b908316361f6457683910c36012c0d4812d025602fc52389c70d3a10dc2ca92fb20e510de5448da10cfe19cc07384370c9a42743668557102d420e03380bd016e1d7c3ae89871c2a2bb45898b170fb20e148b681a90c36012c56e812d025617a42c480c701d216a493d844708fa223426d93ff07ba15e412a9275084138565898b170fb2222c5898b170fb23854841517d89a6176424a83791cf2483c86c5083951218042df8a0b148e1a741c881a900960b9c096812b1542507c06380fb06060ca41d7888d23d246141ee8c4f084214bc1798ca09c2b0e14300868516262c5c3ec888d07ba21aca3f85d91cf2126424a920f24c1134e435947e80cf02f405b875f09a61d744c380670c5125a658f88671739019e5918b1f0d3a12b4119908315de1a0433f87951396283c525887310ea055c70a87e111aa247c4b480670b2a18fc02d917c80cf2bbc33f8a4b141e1a044e5879510e621d470a87e111aa256c56f806724ca472e2b391e4a1070b9c5519083169a41a64358ab89c2b055c4098811111a0a7484e850d23e1134e05b9069165a1f64269888a975b30dc59644d3816e02f43ae86731c2a191c30681a90d9a134c5d64215842a4ae270ac0b727a641a459687d914b6287c4ed86d7017a1d743af82331856308c23e853b1c2a4f042c486810912501c8e553ff8c364ffa8e5c88d10960b240db91caa80f46a45b753ff870a06a4025812d09b6037c2ab8579102e01bc1729050a7db2aac5a6886b15814fae43393a6a0d302dc8348628a107219ca145069816e3f5c4e98a532106))))) (q (q (q (ReplayFast.packedGroup 6 0x7496a52eb8dbe4baa6f0c8a71bc13e561138f94a0a30be482841c98dc607223e0c7c12791519e1829478a8bf17e49d84f398c0a3ce27c9c2271f254d3644e934ca03f19442d945058a0a407aa2ac371194545ae282916a80af0adc02b4a4987222922a24c0cd0c6a455aa1bc7dd04121c6a9c5c6d710951f963f2820d26e14d0e05794a080bf218c02f4fbb8a3e1f2a7b0c8431cb21602655c4551559017e1ca8fbb00bd213ea1e81ef051b09b413482f30461017e006828d00be22945ed405f9ec24ccc4278f6119562bbc579938b1536017c4339342a7171f645a68ab09957213c7b0938b00be219c655538b9ec24e2ca1b8ab4a7173d849c5943716114e2e7b0938b0fb25122a27c1ef295d22ae2c888aaa87b07a48db538ba86e2c327b0c00d17460a32311c5270e0d0a36006828d176222947b0800d051a2ec44528623293e2a0a311c00d109e0a345d888a51b9e188c9c58a8a8c470034427828d176222946e7805f06fa216c2f18623287a37dc6ae543d90ce50a49ee944f1ce250f2a27cd05161950be43393c2851b0034830828c9ec32c8c9978e171ec10a36a178867051950de33b94771a093cf630f8f3c851b0a34a27943715dd513ea1494499a0a4c8aa17c867299650bca1ccab5156236f455d5437953650dc5a6542f909e50b611b88a317d5506630e93c6a7e3228430e93d3871e217a9e3c39710bd4e260e3833ca6e707a45be5061914a4182427c84f114a0034830532d9fae4dba97fd13115bd377642188410f5a201a427cddd25fe213a645cc8b16214bfe1c483932721213e4278ddd27b14af64338bf6a4774cbc445484f9bba213c91d8e14909f3774006885b0c0e213a91dcddd2872003470e5131a7a62b727ddc00d18d938c6159806e9bbb0e540068ba09b4b182c6674b6d90922db419b4d0d90ce2aea64dca9728322a6a5d7c52b0a46210a4b7cb0715921b5c8984891890e1594686400d90c60032429c237157100360068b23157222444298a8b10ce25bc58e48539122003455c8b1f005e219c58e94291e322c245a68d0915463eec57744f79942004c9b9400d801a214c01784f70ea222445d78da510ce11f4a688d47299d2ebe006802f09ee1d443a7889110ce4f1a429c02f09ee42d400688531c264e22429c00d005e13dc3a8874f1d0222444298baf114a18740d483952476024c8ef4baf9122003401784f70e9e1d4480d8853943a08dc9f28623956a19dc31144f7805e214c27b85fd1122219c3e39357022e16cc3178fbb10e638c456049c9822e219c3e34853993600bc44884f713923694433847d175e1dc44298aa10c262d32429d429185113de01788530eb6224443384f69937272401788530eb6224443384f70c0641d25d7cb1b0c4a30a227bc4f728522ebc58a8b17159639c45764bafa7823f5c98f8c289393224401788530eb6213e433884f26ee2fdc7eb931090a7224400694d127ce1dc47eb83ce909f4d5c4398bf68c4b1f6459646138fb22c5a27bcb2d16362b5457b87d91af104fe29587d0801b00bc5d7800d216a27243a88c9b1122219c309932d0b66214c42791b100de04fc28f870d03d213b44bc89e307be13da09fd1770c5a04fc048818b060210a2309c02f001a2ebc85a924f071246c2006c02f0c260e343ad8baf1122219c3e381171c2618948cf864f001a493a312cdc1285e50a4a248c5b2781184e5d7802f11221d8430988670f8e045c2d985b901ba0e243279275249e3704312833503ca4364222847d28521c6264dcbaf005e0ddc64d90b52362493c6bfc6170b65326e0178baf1122219c3e381171936219c3e381171c261d846bf8ddd2665384e323860f0b6535fe6bf8ddda33e193c92781eb27e135fea2f942e982b00547094baf90ce2ebc95e944e975f35fc433802f182a1d3c44892bd224a50a49928baf159e33ec6644bafa8524c9497f8baf28523774991cb4d153d4bfe55d8b4d15494af60178fbb1aff00bc4488d7f1e324cca6bfc867005e30543a788911afd364e2a085190b0535fe78c8cab995650b46bf8cc899572874579936f26524c8a60ac891005e30546558b2d16361f646c9875b10ce30a423e8da517ed364e6558b1b11222cb460a87d9005e1d8430385d908fa30a2655cc15005e16fc44887711b262c5c95e875b1596219c58a8ddd160e32ac89152bd912200bc3b088670c0e4bfca3385d9020a4af26c9c891005e364c3ad886726ae3f5c9e9922115a1364e44888671b263f5c5928a751b462a9a6c9c89110ce517c0174c15a8aa305457b8b1b11222cb401787d91af251bc56a4c15a8aa224401788670ee2364c4528c150eb64d2260ac76128ce186460a4d9390ce224401794710eb63f5c6c9547191225154017876128df186489154559122515470ace151659479600991e4a8ab2244017877110ce51523b8c771157950e650e946f159650e456e546fa7824f4c7eb8ad1265227b2a2ad46928aa517e1bb945ea8d32c5c58a8b071a122bb2a2fcfd71bf22c92a2acfd7265243a2448c86711214646071838f0c2e4642a29c335038e2e2aa25c1bf008150165588aaf155a506455a513194da2bac54f848719e543868708a689e6331cc5344221a5460882448c02f114600bc3a487571e62512c4488ab914e22c4c591913126563b84a3151318bfa21641b18c0f142a) (ReplayFast.packedGroup 6 0x47ee5708b0b23f62bc2a6fc017002a5252a6ecf73159d536e398872b05be200aa6cd2b3143150d63eb8ae0a8330e046f952e395ba2bb49898b3698ff1cc451e872a8a9b15342a4872a981b1cb42a88730943b497c21248a1a86a2b323a7c8a10eae506202fc629083a1a14435805e8d6b4b8c726877e883b18a442686b510d6287460688a50712218c63f874f083a5332a6bc6df0eed4876312888c8d6b18a442686b510d6287402f8c0d0ce6487420e94d595622ae455789ed1559534e71687c8a98b007479646b58c5221344358a1d00be1a1c3448c0d0d6a531420e8863299b2adc55c8abd1fae2b02a62c62900be1a24a6254c785e24c02a62d061072a06a430e91df0ea23a026e7c3950352373a0afc15f085552f6a5487070a3e01ba9a7d34f153536e66dc8aeea9531c2c15a87068d731ae455154a7872e39b24b7cb97088918a6314896f293f228c635496f90d625ba744ca8b15263a245445421a8422b7a5b0c9cf1426293c5b0549d938e282c5238b60a92f14ac3e65495808600fc2f04e0d8726228c7065481846209aa9c7c0fd07064e3c792547785ea51be10d826a9f472c8c7d18b1aa82f1d5c6d254058f162a329eec10519414f5e43b887521061e2c98853d38f921c1a9e0c4e109be14842c245998b320ca2703c3811c0d323607e8c8ca77b14a423d538f810e0d729a5c03f00820d72314c84d10d618a29a2c6d728a54cb64c587eea61b4bfc64585e51bee345a935c6131a0927e61ca89f8a37b0c3c4594dfb8f7637ea8ddc06b00d21f32898c06903e22dfa840d1bb237a0cdc0f880df00dd41d638681170e1141ce5c2848e891312249864fd99182335402481cf04953efe075920a9aab187c6aa49b587063efa3a7c6190e9e217a20ec05f0d121a1c35a8673083a26d4a314e7d88560b4c21249b590c626d26dcd3c115d926d674286b9a4d62aaa20ec05f0d121a1c35a867328c6017c34486870d6a10746dc46b58712229483a92a306b21ad44da93bc883b017c3438389114a1a243398e7d252a486c17b87f50d7210ac93a841d1c6539f602f8c7f0ce63a144f68a969b730e24452949505ee36e483a92a30d6a10a26dcc6731b71373e30e91de9b733a1454c4c0d80be19cc6068fad1115303602f86870d12303263fc75518fd326e4338ace98ff228430c93d2871b0e343a892408c5318a457a8b0f164236f47ec4bad8c6631fc14448018ea64902314cbad0c522114423886310022c2456f8aef022a2c8c2f2913b051233e458984470f021c1c3a48867268a2c7a400cbad0c52200436f8c9b210134b619a81f11191326e43393dc90032eb431488010dae34b464d8dcf10ce3702696d21d156d326e5d6862910021b5c90e88bd95da2a846398b06900318a454586df1cf918a602f8673117a518c314886316462b7c4518dcf17622c4c3aa8acd08aa200483848bda0e622f44b7cdb900bd22f645e9499280922f6451886300be19cc89888bd1b9e2ec45d587550bc6219ca0b8d2d15a922f602f8673265a4874898858917461d5c3aa896f117a326a996ce85153544c6433934aa0e7017c3398a7d292e30dc547506f9a4e2db2686cc0316212eb6a3b8673143a2b945908abf175a1a2434386c1005e520436b86df16322c9c6868f1d914e0bdc3d387f51075343661b8b2a975b3c7450ed477143a2eb48378ab90dbe3432837c6870d1219cc431907316460ed48378b1f1c6a41c2839d06f20e622945f58a2ca0e71b5c9eb4bad975a527a62cc757278d2eb6a3b8a1d0d0e1a243398bad062a303462c4bad90c651dc50e86870d1219cc18a8bad20e62bdc4f68ad50c323034312889320ea511a839c3150d121a1c5d6906f20e641849c78aed0ea24f92839c305265a212a837c315181b229483081a9072a1874a4c87571d02477c096812b01ea328407382f707e230325d6d49515ce2eb489893a91a7b1d448304bad975a2b743a49060975b0bdc45286eb175a41840d483950c3a1d5c2148e8107e2477a5d6c2f70eaa18646ff800f0fea34f250ed47720de218c50e8adf157204546ae8b22943b1b7c4318d0d0dae2874a4e8673294e2eb250ec315143a1d548394a1d8ce60c5450e874920e751bc11b4a1d943a41caa37c8a307260bfca374dd39082374c41d506fa0de527e56f8aef15724e3e2c48ed0a0df51dc339906f271e30dc579538fa0de4e3ca4f906f0ce6218c70a94a79f2230dc586549fa0de52763398c3715c541be339949d15622abc55a85e5293241baa4ec315292d52661ca8fbf8c3e3efaa4bc395114608dc17f875728df396c34c819328dd525600980172929263e0098017002a263aa4ac01513c952167be875ca8ef017c59094772909523e17c81ed1491521602f8ae5157e52061828d6d15e951ee30d8e8ca8f311b40374e558c3615fc72a54778dbe3f6278ecae51e3a2afaa38c0cd0c6a169aa37c19d085150de3cc81d517113c765878f911e39232e3f488caa35741048d5539780964e5a919c69d00a92f9e1e99232879b0f345f3503f9daa40fa9cbc615272d37d689c8df4912317c444850bb8bce42ea110c37104414c9e4d79326859f027c16753e38946503a880c189220100b600b802ca47f081c91f51178bca445a406c3151019443e37194369bb3005c88746b98d723762930c08f24c14f262ca93e2a5ab)) (q (ReplayFast.packedGroup 6 0x4b4427080d50a8e307c60e810681e71d1c1c8804b25b6030c079818f033a022c728849701be138426f8521021f49d4873806e81870e4402584d70e8e4b6c06180932afa55fc93a40c380960e4426b874705aa043c08986090c2a186c30f8ca10936030c93a8cbd2af60cf265ed2750e8e0b54650849b280632f4083801b194611e421584dd0aea22a2061c4d70e8e012c0619576aaff03ccab1808aaafb043c26b87470722012c96d8113067a55a465080f3031e022c21084972af709343985577893613462b684dc8187043c26b94030e8e0e4402592db0226185430d861f08be14a4293803f2aca03d40618ca3066e33043a383af078655dc135821d07f210a4454929d09a155de1798c91194253cc3165403a80611b46be4c91960a30c443b44d780960e4408795790c12185430d80e909ae324419e83af07aa55daabcd1af0ea6213aabbd2ff191626a40314c91872203a430d810f0c2a182426b81ef194655ca26bc1130722012c17f8759148a29240df956f24ea07840f786090c2a043c30d80e909ae00fcabb845f192255caabbc10f2aeb0e446514c9180961d642bd8c9109b9135e0f786090c2a043c30d861f01d20e4402580f5194655cc3ac857b1922135aab9cdb925fe3e7c64544d783c207bc26e84470a52328c26b82ff107a09ac16f823089af36e497f898709ae49c4433957198622c12ab7d56904d610841ab8230aad3025404882f304d6021c21052d18722012c72884e109be068c2908d19a4ea4b440374c918722012c68c80f70932125407d803f1922328268cc391009634641358a49037e3cf473780f504363284249956c9e7b08c404a80912ad1346623e80e91a32107c79e956e9a3303a468c956f85fe0e44651838b130e36e493d92ff24061054906556d807e041cab5c1e1042e09a2ab4c4ab0036041aab3c18f07f15596079819d1c45558e24b92deaac337cc10f8a4caa131ffc36c8daf19ce49cca84555f8e721c1aaaec5470aa61b4aaadc46f1cf5492e072838f0c2e492c09655598bb603ec688555780be2acaaaaca95228a29eaaa9cabf228a2a42aa7c5f715a14ba61f392e8aa931cec1c555198e764902a6fd54915c9305600b8c14a8471cec82f53218f221e4c4664991802e004c00a8990a2f31e6c8bc530995c217a45784c79833a31e295ccae715c6356456e51ab8e6a1caa7dbc7670e55334e58f8cd31625363655e8ab7158253246ac4d118026537a602d041264246aa4b5cab515822adc05b8abc8f0f0c2c9c5453186e21e1a245ca49037e08c215ecb310a6255142c48c05057a2a9c95c81fb14a62c345928a1713a6122caa988730b4a1e04aa79308857b2cc46028d11057a171c4b58b1c9a2334445854c059b1a2c8a245cfb716490af631988090b124d5ca1191570b8e546443d848b154a2c540a98679057a301422b82a116c1554e1858d6d0dca1b9c43b8873212a19e41db87911f854df654d8367150543365538367151d3ede31985890b4e00942e3937d10e63edc81d8aa706063df406687910f2635b446686e521993f0e4668cd511663f0c0758ee4aaa304cc1d4554f888e07bc387453195b614c457352b99b824ae233ac2a90515122e24586749a232c2436f8d10aa9b0c0c6b650b7843e4b327dbc03b006e42dc4ff47898f123eda7e1c8d516ae03ac7e146758cea2cda688caeb156a344454f554b807600dc93d89feaa932b4c22a8b1896932b6c5a48b06aa8f2abc2f98ab4aa8b2abc55a8ac11576171c55e5167892a470a4b5c589175a2ad4585896b153d363659486df1b193456185913a8fab2dfc0f6806e8cf319e48b3453195c22b7c51b89b715c61e143ea8cc927863a3c4098811091218dc31c829d0a6234520ebc90503ad4b265cb92c8a15f00dc6df45338c6616246f38b37220642bc35286a70a66551295cd2b9157955160b78a24940b0e0c502554396162c1c54390c914d93a967528ae2aa832b5c5718ac31ce22b7aa9fc2fd107554f62ba883c96b718545ad553b8096099aa9cc73f005d54de3e49090a8ef0dfc0259476a187289c8618a22aa6b29e43ca8a7498532c6c6148b22aa6707b41324e69872239a2a98c1e90e192e063208b8122d554be9ab887326a554b62218e94aa57144428586a4aa532ca436c8b1aaa4f125c2225525951a2a3c71a8a92aa47104c20c91de984f2b5457b8c27163554865758d79160d547e384901d038e0554196551d91aa4262871c61121c5546e17d81eb04d9546658e8daf1625545e740812283cf079c384551585f609b415a883c87170e2c92054ad884a52b4214551396362a4c8978a78aa2315346c58707237652f2a87c2f90842093c15c46ff8dfe045a979d2f3156954363c18810aa172d1c00b5509877a40726c8c19d1b21541e5938b190f162cbaa82c21d2599540e9dc8730aa03110c39554ff88661bd259dc0d70b71019e30b91cf01c60e3c0338617071e2cec08b885aa9fb185c88d51618ffa4582955c21f07024aaa42ac89710a93abe55e8eaf154d53ee1c78a049a2f2bc48418d16a9f3148c2c254f791462ec2a7accb7002953ce2a785530e5550d6a1a8ae2a9e31154a77c1d314c9537668f94dca9db2b443eb8acea9d71ca441e54e988aa3a1aa73c4a10889539663f808716ee1cb2a71c04100861cc25a3c4a1168d53865858d0515e1) (ReplayFast.packedGroup 6 0xaf6abd886b130e36e4146c867057908560258391042a03cc30f828d083e00bc13184ef010a319401644ef8186012c1c8812305e655a41988a48883f03cc30486150c36178cabd42638722012ca8d826300dd0a360258391042a03cc30486150c36178c08e95791a3255ec30d86090d32185430f804b005e098c96490d908be45dc29184dc84c70e4402582ff0af6291426e845f008103ce0618391009604a46428b971cd2031c07180d5033a03cc131841f042a13bc14686670ab618a401785408ccf0a3420f80c31cd2067402583910252038c3a3954905aa005c528455b8ab6150683f84df27821484a8d806e851b030c0258391025203541318e69033a107c10a84ef01e6038c0638b97190a010c24b84430a820a342adc75b27390a360618e6900960e4409480d5190a2e5c07180f304c6107c0ce821509de010c24b84430a82005c34f82f3018e41fc146826b109e07ac51e82d700de14942bd877f1d6636e464592ff261a179470b8d168a8318a40179177183241fa277c5df092a2f4a20fc2630186321c277826300960e44061812901aa038c7348b97190a107c314802f0a820be4037856d09d6138c29391768a8313bc061804b190a0e4409480e30c5200bc06a8b9704d629240df804103d6124c96f806e89df2e5c0258747093613842b6806f09af07ac17c8a48883f02540618e69033a0e4402584d70eb6381c7139523083e4cd4a4044d781e6030c02583910252038c0638c852739098e079804b04c63ab43a987590e8e1d6c01784cb960a2bf457d8fd71601098e0618e69033a012c1c8812901aa321434c82150ab6012c0618e69033a3214131421583c2085400a42638bba1a62079c04b0722030c09480d5241a43ac1ea8e69033a03cc249801705e6218c1318a4505ba3252255c3ed1e79098e0618e6900960e4409480d5241a43ac0ce8493002e1a7c24a8c8525a103ce0258391018604a406a8b97241a43ac1ea8c8501e601bc0f58d6481e7117c26f84db0eb225ba061c4ab01ee098c906803f092a470c06180f309ae1d6c01784ab172e098c07b920d007e12541ea80fb01fa012c2658ca10d2e0bcc44f9360899702542a2823109b6414422f806e84c7132c2a084ab01f603dc0618b9701fa0e44025866705e60b74131905103c201bc01f845f09de24ea333c86907f1150626580c309ae1d6c07984ab0ea610dc07d80f7005e1d641c8804b0f8e150401f866703c2111c9cf9243198208546508dc10cd61554345952f18622d922a0c0c3172e12ac07e843701e6135c3ad802f0ea6012c00e84950a82136c22f927500de07ac82882d904612e5e1c880df034639422a0d39f088a14642a084fe899712ac07d80f701860e4402584cb0cce125426d92dd01860e445cb8e51034634625cbc39101be04240874667807e078410a8ca10932136c2b693f8899712ac07d80fd01ee03cc1c8804b099604240d186671942346422f803f03c20852333c095249a007422f823120a201ba265c4ab086e135c3a99243088e1d6c07980fb005e1d6406183910096394406380df021e117ca4381ab03c2085465092ff130e132c4548c8b084a17cc1e185a91b1a21142c58b05140628fc4df8b0119fe4262265c68b28dd12ae07984d70eb600bc3ac875301860e4402584ab01f2199c26580c701be04247078b972afa399422392ff130e36e42f4956f0b5155f62b9857919420fc40874e6580960e4406184d70956199c26580df0212383c3ad87590ea603cc07484db08fa21fa707c3d5241a47cca4381eb04b601bc210845f2546124c7324b978996031c33380f309ae1d6c017939c94ab124c26d44cb8956199c07984d70eb600bc3ac8753018603a41c8804b1ca251540cb81a90995199e06186668957030c255866781c616e49d0852725b112ae07984d70eb600bc3ac8753018603a41c8804b0956477c0cb81a90212328c265cad9166255b45818ae924f611f45828c310512383c35644ab89ae1d6c3a9875901e6030c07483910096024c0c7819d0322394406f810f00da2e5c23e84cb0956110c52a8667116221fe97f898724f636e2333c87f10d62194333487f801a199c1ea887f084929560c781910d9a1b2452a83d50842096c6b24b97831e043c0638b97290e117c96e84daa73b2cc4abd4b97831e043c0c8875b0ea61d6400e920d28de2cc49ce84db172e148c364957b95b255ceab795710b4d4e76906801d198232a43648547273955be2c48ae8aadb2c345888b0718623562a37c57909b632a4366520d83c232461ea8d6494ab22a42128547875e324226bc0f301860e440258547012603ec07c819d109e483426b801d14a9135e2a380c3072206747289487009603cc06f84d709be110c04980fb20fe03e414681eb00de148c364818f066215e4628920d109e03a4ab992d190ca3cf67598cbd90c23a422a3c0f3018603a41c8804b0a8e394496895790352068c65e8ca10932124c2a1956d09c6006407a8ca3051a08c40f5826b00de0bfc2359572997b030c96880f30722012c1798a4904d6078410d8f3d01ee12542eb94948a8f03cc06183910096038c06a80df0212151ca4384d709be124c24a8ca1020e323e179946e8a8f00740f0943d191e0054ab6849914a1135ea43845f24ea01bc17c956e81e7030c1c8804b0e8e0b540798ca10936))) (q (q (ReplayFast.packedGroup 6 0x13842bf900f1cea17cc5cc89e49eab005400b8013008600f423a8e750afe1cfc2704df1805e37224c4c58f0dca212a4bdc017002a004c4478c030ce6525494a4361802a005c009897b1e7a0d847aa8967127e00cc71f8df10c6e18e45a1808316be26243d0887505420a745c48ce91a3e1fba1b0c7e1240a0d827aac7eb229e0d860518361182937c600a8017002636bc6f889909e7b1a740098015002e27949a0845510ee16942d583af018e167c0e3832525da40e21b0c013002a005c021808506c252543398ca686c3004c00b8015008632840429295180634141ee87d30e5e1cfc4c78f3d06c2278a79ecd0518060b3433b8013002a005c4b3893f00663a1471f89791dee403419d90389def3c046f38ffe9813180460447dd81d62dc438f871d0fba3d52732c5210a4e1b42711c6111fb9386632c8e189c3f03ec07b94f5007d383e2eb819118fd381ea798c7f032217726fbd28b084119b644c866c9b632c14ab88d589a2f3bdc660d1690e6132f664c8fa501f64a72643cb3d0946087c39d8c0d216e435ca718deb21564f7263cc6ff1c2519b630b924b00ce46748e785270cd93196034866c986321a45574c1990d22bc25e5cac708aa2bea5d1cac1173f21ac582496f92de2ad25cbc225149a0d625b2c86b15612d16a80854d1c3d2cee6268aaa967300747824a3d803a10fc89049e990ce4f5a4ccc869161525be4358af892d72bac2c48ada92771cf49f8482d9d4e2aaa412cafb160a1e2c57f466795aa115458d455b95f62b6457f94e9158d1506ab78ad889df1cf45d144d7840e12143ed871e89a32af455b8c2b1571133644c94fc8993185c59d44c58f2e36c2255c1f100dd123e10f8b9e89171ee48484331890212145a242d5a0120c1c3d1828d8dce212a131c46b0b7908c63a292aa842b110c2a684fc8243237c4a785891eb2172c6df8007091d03cea47947881cf307c59e83f316ed030e025839105aa026417f92e5149202140ce80c300d20ad415482b303da543c21592fb031e185409180e7228603cc39484c92a2903ce26e88251d35030e025809905fe0e449728a490432030c0ce806f03f203cca25849708c613740908c790856063c0b28122824320b4aaf40f38722034cab240c380d601b42bd81f908da1f24a7584dc81330e4402580c30cce04843a382d525b60854037809905fe4b9452480f3010a067409180d504c6125ca2540f38af655dc3fb852910790266090804b07221d1c16a823101aa559404c83310786012c090874707220b5411880d52aca004c14681c7280603cc30d80c3183618243e987fb29c251a46bb932486630e4411880d5066d08c6333821500de04841c8804b0e8e4b6c16a80f30c12186c118874708be023c19842318cce085403781210722012c3a392db05aa03cc304861b2aee08c4198c999011627a468392508463199c10a806f009604843a39562842b04843a384d6824303cc304861b0c3e030c10a833104620e44651802f07aa0e4408e812105e61a7c2558420824304741ea83910916048419a802f1d66096c21083ef1979048608e83d50722048412d8b530841122e8f98253179508c610a833107aa199c07986090c36030c1c8804b04620be4179806f2aea035490690eb0916048412684c507e60d7a262c86325a1124e7598e90846308541c88ca30cce29240f5806f03c20e44025826b042a0f5407980d5023a512cab4823109150cc61ea866701e6185430d839105fe1d644318c0b276e456c2918668842b03cc30f86090c2a186c2f180c30722012c10a80c72af2388c0cb8493098a0bfc1988a44898b08540638391018603cc2f1861f0c361854304804b2af2388c0cb8493051a071c2628b2316362b9c58886d70df24cbc2d186a6898b012c1c88215018e55e4079861b0186388c0cb86150c12178c97f8db9191618cc43993d924d61a9c3ca932889271d64017956d160a30c475986a68917117c00b849309a10cc619b8215018e0a3412680c30722388c3338d19009655e407986150c12186c1e183ff08322f5415e82df1c664bfc6dc8c8b0d7231cc4b5428d81860e44711833d082a292210ac0f30c12185430d85e30722012c10a847d051a55e419882ff148a07f42458aef184a2bb2245c48b15ba309456f448b8b12169c9718c251bed0cc697f8db9191616242d38b370c664cba146c0f3042a1314266847d0c12185430d861f0bc60e4402580d5023a13bc59c848b03c20cc40218493002e08c413582ff2af622a44c38db9084a0fbc1f9828c846309342a082308917182430a861b0bc60e440258269149207f417f8db9261a30949714215842a107e3a9838a842b03cc49d811d01aa199c2ad8215012a182430a861b0c3e178c1c8804b083e122c13582bd149206fc1988263115222d249dc6670ab6085404a80f30c12185430d861f0bc6030c1c8804b2af2388c20f848b057a2f541ff83368ccf030c1c880df0346388a2adc3911002030c0258391033a048c04880f30c12185430d861f0bc6107c2458a49057a0cc42a0c3f31b21122e20f82e505fe4bfc6dc8c8b0b124c342d484470b4e13749bb86330aae189440b42bd8722012c245826a842b03cc30486150c36187c2f180c30722012c10a80d5002655e468c82f30d3e0af420fc02f2af50af61358a3d057a15ec41e852909b9) (ReplayFast.packedGroup 6 0x1a9a01ec8a510bd00b61c48bc8802f14a42d940159d5a4f02009d1d31342007c817803d1c9626449da91e5005a028c00a80170026010ca6c873526e90f2e3c983bb10e9074631d81a58f2221ca01ec3cb23a6268401e83dd034a21a40099039002a005c9308399005a028c00f902f0086259c49f89911006448439a873f12fa263c6738daf1a3e1b64456815703a2458a0d2c1a5003e40bc00b8015002625e41e583dd009a0f7c81c926113c50f2e00b8013002a00b405180430fba2232110c04d1119025e195832702a60a948b2403d8026005c00a802d0146010c50c4033840e4c0a016c013002e00548cd801f205e06943608017002a004c04b89e5005a25e41e594b50442278a016c4f7005a385c855402d807a005400b8013012e279401681a50d82007c8178967127e00cc444817f210a213c2088369040e11e469b82670e2a211c37088df069e22cc4bb80ad0b4e18cc3414411802e00540098ca1010a1042427c015002e004c650808512e900f600a80170026025c4f2801f205e259c0198ca1010a00f41e5839909ee213c445817f10aa25d61f2841090ab24e446c83e9040e1c52427c015002e004c04b89e5007a0f2c27b89670066328404287eb0fda23641f384118822278a1e5c1a50d8240e408d801f205e0dac00b80150026259c019897907960134895888c807b005400b801312ce00cc427888d111e301c3f6867311b21a0401e484f803e40bc00b80150026259c01983dd24c2457c10383e507ce1c5446c44f79b9642aa04bc017002a004c04b84f706060c2c81c833b12f113de27b80968e2b30d43f5853b0e3d13de00f902f034a1b046d18991002e004c00a81f707be451a26fc847060e0c244598a2911b21fb438d4097802e004c00a89e3012e16540d286c1003e40bc4b3893f19420214110903906d6137c423841112f20f2c919804d26b23c5c6ae91450652051c77544df9da210444bc44799092211469b888903ed025e0098015002e25d404b84f686c32f5411b40978e22005400b80130086328470b899d0ce6170c94a8b99012d099e10383690e36211c1a7834b02f61b8438f90851ae603ac5188b5721464092044c2a704cd00f66889294803f007c807802d0026005c00a847921d6268426f915f070a08cc01e8099131e21544bc8b4d0e2a1f4c1b0899123ca25d40449013216a213a42ac4790132263c0098017002a43ac4d0801f201e00b45df833b1e7a25f238acb4d0fa61f8c04480a288f306943608017002a004c81c847906ce137c4f14479a072007c80784df22be0c0c0098015002e25d4435918508f20f7c4bc44df803e403c00b8015002652cc1ee897a88f30d2c1a68017002a004c4b38033111a300c60387d31d96022405c80a30e2a212a23ac503144a1a9a00fc01f252a2ff468841f98afe1d64270401f802e0054009801f2335016e17f87591bfd007e02d84ad0d3a005400b8013008600f4042886f08ea07e43a3872f12ea1f4c44586730d0219fc00f880305fe229c2bf89ad16aa210c2948478803f005c00a801312fa010c4b38033010a26c400f8dd91ab22044409850d0ace42745a841f9807a436417f88a70afe1d6413582671bba0e140fc447580b6392c3a98015002e004c4c884df05ca0bfc6a0801e80b71a7400a80170026010c042898f08ea25d443189a110aa1a0433f92b100b61d0417f84de80b708cc6508017002a004c6ec887500b6278c60d898d0795016e6ec8875002e0054009897d003e35640ab8967006647a45a188d512ca247c4e8863f00b615847fa49d19bb221d400b8015002625f4016801f1ab2055c2c491f513a126c63a089b093a3005c00a801312fa259c49f8033003e37648f4887524123dca42ac013002a005c021888b0fbb1f4c50c44759b92263c05181a5005a005c00a8013007a021401787dd182a0bfc23a47dd9f6a121c4b3893f00661f6461b8e030912223434087dd07ba52cc4f144f790ce264226fc017002a004c01e808508eb0e4413541a588ea0694634900e88eb069430e900e834b0054009801708ea007c0d292950cee274444541a58c16005c0d2447591463b7400a80170026010c73a873d29b100b600b8015002611d40168383269500b60168c150026005400b85e308ea3a5c94a803d2932373c4c785eb201d00b6741802d131e178c00b801500263a5c94a85eb201e229423a402d901213dc23a85e3002a005c0098043007a37c4741885109be4f0442a846f29c600b2741c4f71dba11d26f8c80908ea13dc50489fd23a600b227bc4750bc6005400b8013007a27946f892950bce263c74184f729f639d2741c39508e939d602f8dc89be3005c2f181a58026005474b412581c206940924bd38af23a0a23ac0150026005c2f18e970d8237c400a8013002e2f4c00f85e3008600f4650929508ea39d42f489e521ae40e47aa81a9205e04ac888837b018e03848af90510606137c26d832b0af2071c0e9806f23ca1ce47b580a326ca264286bd16d1b9142ae4348990a0a3111c23791dd12f93d562f18017002a004c01e8ca1190a39d26f8c3630bc6005400b8013008600f4650812b0bba06a473a4bd38d82178c00a80170026010c6508bd30bba3d525e9cdf10d82414400b80150026263c2fb900f08ea178c5fe8bd2a0a31b042f18015002e004c021803d1942)) (q (ReplayFast.packedGroup 6 0x2e7658d8863173a3fa49974b9d973a2cb27f4c863165a2c8c3398fe908fa30aa890cc1d1725375e5a8872e983b185c5fbc39722b9181e3038c1c9727017c7e88e0d00be1d14830805f10c621ac1188bf726ae375c4ab8cf91d822d3455a46198c322e4a7aacec11e374c8c55a4eebaa16022a6ebcdd71549255e4ab8aae9baf2a845538a9f29862a5a1c0c38122b9255e54c943516992256251872a912753cc34c48838fc20a7a401ca8f12ae2a223aac1b519b9057e0af886322422b620afc8030eaa2194430873d1e363704895815f1a16212a0afc803225622541c483d502be221c19b862f181e031c2f185a68eab22545d588830eaa0474a2a475590c2218c40187550e7a1d5c78d915b1106200c39e8f1b10c2370444a8bab06fa218c3aa875702260d740fe914291073bac401873d1e3621846e0889517560df443187550eae42d44418893179a0f549e78dd71d6615c47aa81fd22b6450e8a1871b1599456e8a188a09eab0d641ae83fd1ad2456a449c37d112a10941ee88031106221c3178eeb10c22eac2f1912b10c61d5439e8f1b279e3acc44988a123de4cda441c8831ea91afe35f8f76a2d3197c5e6515b822610a41ee88929baf375c00951478c3a303a8a1cafb14d62bf454284551a4544ae4319121279e1502334c06d00d219a49a65121912a3b72888c23715653ebe531830514bd0316062808a81ff3ebc544403f81fe00fa808caff0fc62bf278dc7491007225478d46078c0e1d0c24e90110aa6200a817d02f14f9255e53f90c5150109d613a891b12ae1412875c1a9114e10aa7cad23501fa39bc7ca4dfb8e9637ea157ca6b055e08dc4358a62a1b320f420b88389b0b29cc3c58a6e855f297c1b18eb7055e229c5168a6310d629aa153c42121d601a415383ad10d639bc93f80f502810abe0d48a5f1b0a4364214842521b20abc875d28106b143661f58a2d14c53dde7bb88b09b0b06a486c8d8508560bf48754d85835242d489080130aee436402b911107ba0ff46c29392a22306a48885121a1b206a41f98425222310a415790eb88e629aa86cc1a9216a39bc009857721b21b427bbc3d71eed43663438a6aa1af221c1fe9432a16b0bdc9734323864616a2855c1a9113a0e1c1ea842b17ce0bf460588b120a1428e0d4861b0da906de371884b036e1c7267bc65b19ed3306660872aa0a30f5481cc89f110d40be4358a84a01f19dc5414ff5803a4dca0afc3d5181620ac0af83369f77017c5824ea590123a944084f6b81be471a06cc0d90115130e26192fc9eab20ac2154beb91322faa79fc4ab06693cf6212842b05a60c026d2c7451b493c5e1bf92b69e1f30343988f0527725312392c01d0032512c39287088feb1fcc3fa80129dd7225c85e4e618e6e3c6a3fdc7fb1cc13a860c980129d2f03840b485b69d07185c1c780e3025139d630b839510b5392e0a78a249c1f0e545e44e0795a22b545658fd71599380e5808df19b622bea6eec3dd28313766a7c907e9b8729fc4f68a8281b7036c0454d658cfa54726afc7ed07c222326a0ca9f1d0a2ad260dc8a71e1d02260ef808928752f2e1118ea10e59280625185d90d16200e2ee8e0f0bb113fe88a928e8927152c27f425f8e121c1c0f8847100dd096e072865d0b6d09667508d5f100615442ec42559c0e1762126d4f318fd0106020825b0f02219c1264253a272271a126c3af011901061c293af01aa0104933808a808301049d780c717f2026412d887d0f660e1425184a106a2359415a87d1027e14943be8867049a1d1412f8bcb0bc64e0c0d48c850d9a06448ef424da2c21cb40098251049a364497d85e3179501061c280410ff6094c19a4041a75e03540638bf90132096c43e87b3277a0e143be872b0e661d1410e821904aa0964020849300264bec500819d0bc610ac454860517972b642a08bcb0b512f3e3fd87fd0025094e39582530e6529361f7801290fb01ac03483d301be4bbc3e8425b90fa218412d487d87aa0e1417f889d18162f3c0b193b684b721f412d4493843a09546c8801284b70e141ea8493043e306c94c9455295e0424526825b08553246037866905f24d82249cc910e760e141ea8ca3066a035415a81e104b6022c3e58fbb26c214a44328863088a4ad42494c9199220f541c288651a82370c21182f3049a373e3968c0d1005370e0c293f729c935062158425049a46843964d118326370a650c7d7165531a657d8aff1aee2c0260ac74105fe09925fcc0e317f10d469519298811b21d4582408b81160232047c3851d5249d41a8408d811e02340094bf9870a0cdc96c80570a5216ea4d8c1fd13611eae3f8806d0f5620f428c886917f21dfa5fed25f07de109a5fcc47f1e7d2f5e0d4861b1cd12ea610f87411e7d2dde1ca860b10bd2d5630e8b9296a31fe43fb8012943327742f049e5970645c45a149e3840e30924e8c89f179a10924d6c49b1d35264658f8aa728e629d24c7cab106162a6a07bcc830bb2176c07b80fb29ea4ad24bece850b8a3c224bdcbd71e1107e630d804b03f125e63a5813092eb06fc1144967a49e4e8249fd1cf233a149c91c442f915e3e6c21785a890ab42dc643821f167a2ddc0c7835c909f03ec5d447dd87021d44ab046c1806e00e490589ee89ef222c166888e88f31cf43a28a2c88230e1c1ea842481470e445fc40438bda) (q (ReplayFast.packedGroup 6 0x2726a7d810686ef0ddc5048c1d0c2e3b848608e810832354a42dd2e5155e185c42d8abd182e4b6242dd2ab10124b94557862f25b221bc5598617072a16cc5ee89c910b54b9e0df81f2a5cb1654972869d253b4a74a6452e5a19e2ad296fc49d27612e463a48b90a5b34b6496f4f038e92185c78152dfa5b612a4aab52dd9576219c55952db95721dc49554e0f8c3e383a96cd557072a185c559886722554b460e6924b20114b260d4837b08514ade9398ebca56b12942ec52ab95824a764318ab293bb48d47fb821b13b94a5661687b9179a3d8c44381ed11614a3e34680fb1811072e31d81cb24e128468c08a10a4df33d4439526782e60662930c67d02e61a9a928c73b01ce4782926c30901960caa925c84510923d32921c4632a4d417e5fc905ea00707c423688c883cf400c32d80e11fba1f1427f81e701ad48fe01f8135018948e630892278b6e3f7406b4e0586fe55822c1c5830a863812249c5f909463f7477c85d90cb2124a359c5f9241a1a2c34680130d6616cc2db847101b6030492f806f04fa0eb2359c659222a1ac435994c6a41b17e42ec85db094a510ca4381010b6e004c32c911504fa497c1d652099622159459651e58fae4c52625c5952ae521ee319887a82830c0ca0340dd8bee312a045c0dd011504d609a808a8207040c04540d381a6022a06bc0d70115035606a808a8183030404540ab8156022a00dc01b0281006600c8140a3a7126430485dea3230e148cf50a78f5e429a63ac0e10cba31d25a0c04b1681450e5808afd1c562ba2892ca85145a2aca869c869156543460d390d29f9f07a40e24533885614cc2124fb787ba109227cc46309f13bf661b867b218e3592775c811218e222c402888c827704ec04540d9a87a036419b4e838b1217a45ff414d8c361824586814d15e5391e0d4861b0d9938c642485f30b4d36fe42288730b361bd2697c52b084a108c0b182b100dd33ce34e9328988f34bc0a648fd81be51520a6c69d029a185459685bf15c6060c5959329078114ce169928a878317b427b8532829b060c59585ed0d3a16fc5298a1713a62b44310859511fa29d40fd836907822cb49948e851bca13dc55e8ef7029a0cec5478303039e0caa1e0c3c1067631cc55e43c190de29d40c18b2b06d20cfc2ca869d0b7e2a3c1819329046e0f0237fc36904ce48fc67980ed108a211c8688fbd1c8223620fdcad103062cac34e85bf14a6285c4e986ff163e4c7c0fd46ff954e19dc1bd8183165617b462380e91116174437f87d308fa3eda623cc21188e534237fc183165617b433b837b1116174458087d308fa1cac831888f1a261bfc1ee80f518422f54a6840f581f203d477548fd83061a742df86210cda23f455389339892478247ecc731b7e0cfc2df869d265216540c18b2b157a0cec547836706060f06974818316562a3c2f68a53142e13dc0a6945706560a8447e83c1125e24cc46a89011f9d23f60a781570085053627b85ed201623f40aa814d008523f606888e111ca235447e8fce9b7f16fc34e932915a2060c59585ed14a6285c4e98de71bca13dc7428f011ffe2af419d8a8f06ce0c0c5b8c3bb1c8e21d242ecbf9284519b6568931f03062cac58f869d0b7e294c50b89d303f74ca42f6869d0b7e333483685d1108a164461a871d272a13dc5b8817b1b7d060e0fd81832285181e74091728993038432985b683073b740c1860710ba07ec30b8e7510a25344434912b1601060e9138606820f038c1c78e812496041c0c1919108e236ac7188338830719b469d41079d060e3c30b8d53030613248ce81068ec3038c99c46079cea181c0fd89fd0ec22c024fec8671601181e0fd861f072a2c0402f89fd00ce181c55390f924de2f2443593908c0f2c040fd805f072a27f458b8067151e2c7c30f860706061b5c1b28efc8c0f355453a438381c216f20fdc607070607ec5798395114a2c342f585e515a2282457146c5a3a62af2303c607114a0e0a303c607224a47943628b16a3cb07ec303912515c62a3ca7d8ad115e6115468d91dd9602218c9bb5125951e21760338b008c0f181c42e4c6f90d22c925e3c07d00fe1fba42ec38311322cb40fd88a5161a2bcc57182890d8a2c5c22a8fd115a11b161c18899114a2b8c0fd8b0d165a2bcc39b8bac8c0f307418a919a870707ec579860707063b848f6885d15c62c5c56884551a5e2cb414490bd1619181e55381fb15e60e5476e91ed15c62c5c697885d15a21154303861d22464184547874514ea3a041b29173018e444a303cb2d15c60a2458641fb8c0e182c8ee8c0f178e3a043368d2f03f519b61c7860b239e19b43628d5283f72b4457191dd224a2c342f881fb0c162f1c48e8737162e11547408c0f071e16ac0638c6f025947766d2919aa3a721ac580519b960221aca684e798706182c6cc8b3f23a639e48cd51d38c162cfc2528d9903264e3a1abd2a107e61cc412683572525467e1e98420a3374ad42eb8deaa2ef064ca7246078e86181a8b8c60b294e456e4338b9ca287017c580512b90b61d24985867310d600327f4c1f106691d865ce87609f3b3e745844e138c2e003a5ced1211726218c3e3912b022e218c7098c8b26ae2e747f48db91a42467a895c39310c62e4c890912b1916333c7f48db8973b218c5ce512b9726183c42d4ccf8bfa333a7f4c6772615) (ReplayFast.packedGroup 6 0x39fc39f8e9b0936125c9a55321a6421af29a5c0f929ea51d274dc0f91cfe2d4474d53418f161e7c5098a4f139e33b455d52a38d221a3c0095267907639644034981930248ca5accb130f162c724c0ce7f1302505c81449818d3a0ff473f87570f02222c3e988a32389238e02f84ef10d62e4c32ec2370d790b5617e9114824b4a8c43787811cfe327483095070afe15f445391c510763a0417e806f05aa107432e8611024a064487142d5962a1e4c3c88a47138e05144688981205239fc2bf82350bde21bc0318cd51d0215f40d0816d114e282c4048589225a4c8c16a8b59156e0fbc92f88e3232a0c0c8a085ac96b30ed4182898916b20ca2896c38724ea037c8968424993b229c5a88c9d24cd4c864358824a54739fc3c088a72642129493392a301f64b0a990c7811cfe503c951c8a70d161a34933cb5100260bdc41d4fcb90de2092780c30d0519387e0f08c1493430dfc4d04d878946129470f4bdf96a220f24d0c0fd17bd22d62f783fd11fe223c27b85031e023f2c6f385ac89eb17bc1fe88ff2926379c78088b50a0613d247fd34b160d22d61fe85ef0a2a524c445863909ea1f9c60989cf162a1e8445d88ff24cd13d62f7888b09ee223c73f880910de16b471e817307ce05ec355882d0ba237a425988b5162a271c5898ab70f264c845af898d1766248427a8d84916b1e2c3d089cf290516b62848b150f422d82284c7930f16527207ac8a70aee509c343851709d603d21fec5bf0cee0ff21fbc8a723ee145c07ac06f08e6306a031d3570f020d8c0318d850b5a2684a838369105a14247378b5107ee2f54934835900260894a3a84a10e56209408b80f487ef14240318d851342541c1b4882d0b5a4d043c093570b5a14240318d851342541c1b4882d1cde2d449518d8707ee06241ee83632052223c60188250ce622d40d483fda6964c4a1fbd27507fa0fda45acdab116a4d8c17e857708e6397a6c3c0631b0a2684a838369105a16b428492a307ba4d5c7378b5106c61e044538401081a102c6d58d8726c61cfca9e5363883a40a42c48b311d02188409680c718062d242d44d8780c616b46c289a12a0e0da441693410a1316b40318d851342541c1b4882d06c64d5c3c0850925ea48d403281bf1b0e48d497a8065037e309c07e936307fa0cd29b1ce592866474c3b1534b8f162c2a284c06320524dd44d095071b8216b418a9363083a324caa585891d0645f49a5887122a649c49008513162a291c589933724b214246e5534b883a552c8148c9326ae21dc9eb862f0c7a06a49a5536380c62684a8383630b5a36141b4882d0ec236ac0e383af26c54dd61b180630b5a2684a838d8506d220b42f185ef0bd217b411a841d0ec236ac07183d124ea36cc23583590b7a0f7488a8f9d11194dce23585b8a6c7038c6e088770c5e4e842dd934926ab111c37c534ba4024d2491dc61b227d48063c587a1149e284458e517d8d024802814caf10f162bb24d0c5ad26ae526427789a1020e4cd24d0c8a309de42f47708629003621b22d6c0631b0a0d8c9ab932306d6541c4518ee300c64d5c6c2932306d6541c451836320524cd220ecae10f162b7211acacf0f162b2a031c36326ae54a458d8a7900c62a4c9e2836b2a0e52644518ad520522e2c573406394f24d5c031882d06d2541ca4c8107114613bc5738d3b0469018e594836326ae1e0420e95070b5a229c588806307ba300c4468af7160a3e549d9406396224bd457b93d1265e36f44458b230fa60d6c07480630ba22c14071847d0e56045c8be45ada6ae0d8c2d68c271a1a4cfc07c89a124d242d49d981a9247534361f883f30025309e95192f48b5b16b49ab87811a1a309c8e986730aa606249aa4d0d8b5a03f4613d357083a309c3e98553190248ea613d3570aea1e040c48839005e20922d6d35706c6309c9a08af71cde2d44a9487811a1a49a45ea8359002603a41129475094216b457380e3141916b62d68f9f162116b61b193570cea13a42d688249a1b2b5457b8e6f16a20d8c58d83dd254634342bb939307fa36aca298ae6a6833e544124c2796522c8c6138e379c6e4bd2613cb2306c62c6c53c823515ce1d8407181c7176a111c8be8824846b2c8c56a8c27046a3e8a20ec8a309de34ec770841d16094cd602f8824a64750145444675914e49d42128423034e0f3617e806e83131cfc2ba883880370f0c1e6837107d630841ac8019075a0b5c0e1867518a5006600d81890031006ea21818900354ad62fc92b4a62b335426281d50df9465e61a87eb232d4c363a3802ea60711542fa88450df2331c0e981d5039a3d044608cd50a1e4d8a97ec73b005d4bb63028b3ea5d317bc55852e586ce4b661819184976f1fac5db510b86060d9c71dc3bd1c7621da860c74105fe471441e88a71e75305e0d488a70145216e8ab85a51efa442a1bec17b111d00f61be803c8d7b4b9497492d90e862ab460b8aaf0d7a216c2f38c6b15611af660b8aaf25b21d0c5568737156e11548608abd108a1af4955485b982e2abc96c92e50e862ab439b8ab708aa216c2d252e9a5b21cdc55b90c1157a216c44c8d5915814b9695592e5156e430455e885b1ab14b9660b8aaf20c20e5455a8c6d175a2ac2937c8a31cc1430696c8ba18e7a0e545d04be38c1e2f8a60bd2d90c2e216c76e8395114622645ee926f1581))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x120c1fe83f711fe08d488693910e361c642428717240a19f4446878b0f4216b49a08a4f1c8a42543548c5f26462414810833b171610723b1c48307fa08d403d8dc1176e120c1fe83f711fe08d42fb8de70e2e01ec6e0910d18e2480424183fd10de0fdc47f8235111e38fc1ee817b105a37a41bd8f2520511c5e58a8793148e120c03d8dc118e24e445db933719b2267470b8dcb059212047ed86a9212a356a364c0d702511b1e24a846116b51526304804b28ee34cc0ce8d991d5a004a1fec4ad07ee23fc241807b1b8231c49c8910d244a0ff458a8a470f26385c66c8dcb133a19f41648fdb11be42544a78c5f21be0d161a2884a87fb0fdc47f8483244a12b463893911cfe20243c587a1149e0ff427e8173142218e40a7887687fb0fdc47f886f090648941fe902900f631c42f9841d086e4c8c72292011c7a38fc74d8881105913f6902922509fa19f450888d50c72256c96b44fd9bce13f21fec4ad07ee23fc241807b1b8231c49c88e7f101217b41fe8de7263a13dc6828ed50b5a4cdc0b987a109fb2e9c35544d3914e0bfc26944f58f26385c6e58fdb1339134e2bf8fe6890701ec5ac43f79cfe229c0d48483083a134c64083f721c60bf431784f51a4e4d8227ac07b109a39fc3c0876310ee20ec93383af05c2109a241c48309a721bc41286731cfe229c426807b0f0200bc344868700260bdc63e883a890706a473f88a7109a01ec3c0886f19023f2c017848300da0bf4933883b26021f4c1708e9b25922d3441644839f9608d42fa807b18e239fc23986d10d9e15f4302806f2052552c9a481450b123a0c8be920087ef4454871428b90d61af203dc86f00f6541c9908e7f10de01eca83828b16aa23fa145c86f1cfe01eca83898109de4c8a0e1c84f16a101ee437807b0fa6120c416886f104a2d3477b41258d1a297207ac1a1114e209c2be8bfc80f713f40b6809100f621bc241882d0e2239fc404878101ea23fc45391c5107220ec6c280630afe04942be82fd0f1601bc5098a4f07ee330c1ee83df1d36497c09b83ad0516070c39640f58d3a13f403d84831cfe1e04437882509a618bc319841d10d63a6c07a90290d2222546d384f52182152431644d390de209434e86c710d6134a363c4fd012601ec4378e7f0f02018c17f883d033a030c79d8581046a148c45a86c9254a40a43488895032a15266c4862689fb21bc41287811cfe01ec64e848310d63a6c07a902909ea39fc5a8872b094a21e400944d390de120c4168e9b06160f7c47f871109a513d64378483105a3a6c18583df11fe1c4403184d3a28213d207ac86f11fe31cc416407b90de120c41687111cfe20243c087410e7e3614031807b1f96045c1fb84fd0ce6134c5278b150a922d44009852f0d8e03d44b988ff10d64d022a4c4d3149e21bc241882d1cfe1cfc3a08d8500c63f2c1fb8711101205b44b983df1ded134e4378483105a39fc39f87411b0a018c7e583f727221e2c2a4816d0e2e16b43f384d28e2f21ac74d83df06160ee47e6454989fa19cc4378483105a39fc39f87411b0a018c03d8fcb07ee1e0408b939116a2004c29786c701ea16b447f90951ded13f64378483105a3f2c7428ef687ef45041f2830b111a3a6c3f484fc81eb15dc07a854907ed1b1e4378483105a39fc3c08de51c7e40a441288ff094a03d227ecb152282090c4248303038e1bcc99183c3070e0cec19e841d27461c5a03dc86f1cfe1d040318483105a1c449c88809057601ec1ee83ed180e3a6c18591850b5a013c1dc8fcd12e513d6603888f272239fc404867d0b5a013c84a8b8f12e501ee73f82f7012a21bc241882d0f0213d4814807b1c7e0f9c97288ff111e4c8c453946b0ce615f49f1882524ea13f4213886b0d8e1b0c0d38fc880f721bc73f82bb0e7e08d49c8893911fe01ec2d69095104a3bde4358e9b95762e3e3c58ab692e7284c661407b8bee01d403d867b171e222c77b87e70f422c5249cc86f1cfe0aec241882d27221e04a35857d12e624e42d649739cfe1e04a35857d10de120c4168c0721860f7c444882510d625cca3f44f590de39fc3a0806305761cfc11a8483105a4e443c084f51bca51ac2be8e9b0b5a19fc861ce7f114e0bdc742888b0fce2aec0d493009d3739fc27a8939a2164c8c1c38674890739fc3c0886f1d364d2c9b190290582018c9ce95070bde13d4241816d0d02223c0bd85d1104a11f407a90630025120e9d8886f1cfe3a6c9a593630582018c6c29029067e4e4427a91872646430c86584830b5a0ef49cf88770ce63dec62f888e89072134241867f180e3e6402683e911da24e28c3ce7f1d364d2c9b182c110de018c81484f527624e449c785ad06e21e0473f8e9b26964d8c160886f00c640a427a88a70bde39bc0d48c9d216a4d4400991870d0e20928c3c1a91cfe229c80b86d10c2218bc8c3841ca76321bc3c08e7f1d364d2c9b182c100c640a415d939d2a0e13d427b8673104a39bc0098c9d01ea15dc2a4811707ed4e7e73f88a7077a046c43b841d0c5e438a9cece7f0e7a53da9c7c86f271e20929c8c79f0f222c529c7ce8322da10729b1d38f26c639bc7c992c0a71f4a849b153838d161a3400953758e82087c397536381fa4d2c2f0886f20c64a8c412534b9cfe39bc5a84e9b9cfe08d474d89ad8fee26b274dc23506f63a6c686835a9d37) (ReplayFast.packedGroup 6 0x3c0c1e7411789f645143c081170e923b5c1da88770c5e0f3c182832d018e42f208bc3b510ee18bc8a285150f02391427d8809079e00f418283f70ed2266c57d89c7114644cc1518edf065a0f7c0638aa10b76045c5d8499ba28a0fdc3b483b510ee145472284fb079e00f4806899b137e234445d891b11ce27f40e98e1314d527f62ca83b5060a31c419644fb876a333c37584fb13fa4e9a667c3b510ee451428a8781079e165401e8305199e270c5838b0d1b4201543a8951e999f3d146679098a17b185c2db4ccf83060ed41e78e35199e41c68388afc999f01543a88ccf2286219c7158af0a1330ed485e4f45876a0f3c7a29099217b4fac57d509983060f3c1da91450f021cdc38481c7060a0cb401288770c7214542ca803d1c6a368484c88bb1226239c6384f45960e27a639b8e74879f0ed485e805f079e44144f48f9122e63d1458651739146398458349e9a17a1bac1e783b510de27a2882c3cf217a0ed44378adb220a1bac4f45105876a45143c0805f15ba1cdc38481c71a920d8c8f688a3285d0f3e85e805f079e13ec1ca88a510ae1cf40c143cf914a42f402f839523da0c54830873d0e8a0f3a85ed173217a22941ca906123da1cf457d84fb160142f68828afb15fa45cc45290bd20c22a743a48f47160145ce43795711ab9441657e83b5060a3f5c36b884b0a822b645809105282e29aa882c1d30b3e0cb283ac07d02653b168358a3e99c3219c51f4b91a40228fa01ec03d147d277e3a091c4807b00f44cdd14505cf219c1fb403d807a28dc1da8305147e451443b87810c5e0b9c2dd85b7088e178c2378d66923319dc35542e7818e0cb40e39074807b35742ca8633148628fc1738a5700be266c063861d007a291c5c894a7145900f630e8919144628541b18365145645cc670803c9337165402f807500e601c4029804f00a20ed41828329065a0d8c30e8bdd293a074c51189198e8a4182173ca3f0c66290c1da8305123216242ce8a3b06520b9c1b38a2a923324645118305076a45143c0884d147e18cc521884b1336032c194832d06ce071c3778a2b148e0b9c97e8a3b0e1e17a4762499b860a212c8a2807300e2013c4cd88f5122e04cc0dd946693370c144258a2313be266c02883b5120e3e146a4836714564a1445986e320124412942c6db0dc24416523925114953e16377910492334514426807300e2013c1da830506d6013419491c126b2032c2ce8133109623dc48c81ba886710cc7c2513585ee229c0d490eb0852015c5b9466f80da01a43374065a46a0194792502186d63df40e9900d10e6492c8109134a4031d04017518783fe0d3a8b8c60909b6138c24e802ea2cb4a14a3651238e0e52a43e6510d8e7200ba861c6dd209f0c444255029921207624a4c9491c714086424830721fe1692665c1d306d64594665829d223e3f6278fd2691e3d3f9e302848289eb1e4427a4e1da9f638727e6c9dd1625387602f8b0113f2017c7e644cb93f238743a1805f1c1e132a7e6cafb13ba2c1270ec3891c393f2e43493e69e5728b45424ef799922bc2775c57908da138a760c7c904bd3a6e4338eb29cff038c5fa42d185a210826bfc8a5046d318e04a80910d352e761ca8c6c8c3f060c6bf861f1cea50d230fc7d7173a39fc578861f18c60c5474d94ce98c735fc6318faa9cff1f5c2ca8e7f165250a46bf860b20c20e548418bdd1ab23d9a5cecb9d22e239525cec7d715e2187ca538b9d15fd187e2ca87d71cfe178c30f861d29da3b04841856513793a6e4358e549cff218c72a4d7f9afe218c57f8d7f10c63caa6bfcd7f0fae060a6bfcd7f219e2c2a6bfce5528521cdc7b38b290f8e045c34e8e7f0c5e35fc5f94e7f9ab22c92739c60f2245395658087d715fd365ea668b4d0d7132165a684d093ab2a7c7608b4c92671cdc383466d889e1be21afc7d713a907ee1bd81fb15e6327c777854f1a1a3c920fdc1fb06be2c34499866c86bf07ec5688183165617bc5298a1706f61a743088ca701d23214022888b09ee223c82783dd02f60d7c8c6821f263d329e5688b2b0bde37a458f8ca708fa1742653c21f194d07ee5808ad103062cac2f7837b067e29d474081fb161a06a4308916d025604b4a688a8f01d2031c1f582a706d617341d78849065102fe686801321ce086c05f4cbb8e8e32ea6c2c0fd09063bbc34f868b0025356e1ea8d338a660cd25fac33903e22fd419b4c7181a200149a14ba7993218245d34bfd9932182424e8ba7974a1ce407d85d90aa64aca5c7c21901112d66596918f165128e64348afe93bb3f5c57e4981991a27724b9c47d1a8d24e6170941491ff4ee438548b5aa822b82427ca8f109e2a243ca8875077239cc4198e89046e22d447f92df150923fe52f8a7f0b2a1a743ca8a27134e2a1480e945f0a22158423e86fd103208fc25d48b5951e2a243ca8875077239cc4198a2713d6269c540863b16be2a1477588671f55213e3028236905b03f42af8c991d01209e71f88ca8ec712642704717809655ac2bf861b1caa138c21f85ad81aa51d409444838d1a28e2165c71d05961c6220ec23705150ff62fe8dba87ef21bc11a950700f64cd44378e7f046a12a4a8342358ec61c5c29f848307fa0fdc47f82350bee01ec9c89337240a19f42d686391c8a425443b93231d36054c19d8d9708391c5e3b1807b1b82)) (q (ReplayFast.packedGroup 6 0x338451d85e50e7a3c0a2f2cb55148628ec2f28e75146d3c0e028807500a601cc027807116c234245294b5580a201d40298073009e01c46708b610a12027c0508b55102b294c30f88148bcb1794319903a933700f44cd450980ea01cc0388053009e1e04846850897630144029807100e601d40278bb1293a338476d8a5b16c2339c1d7940897633b6c52d916f00a201d40298073009e01c46708b611e0646dc1b18bb114a63c2e06f8b7e9e07027c050873514a61e1440c4edb87aa502272dc929148623d43b78a3b11ba28ca3b7c5f50edd333e04f80a10fa61fc440b8a52994f0e1c0d48d5284c749d432c826298e3027c05090f4925317cc2fb85ed146e24a45194c3b8bc6290ca4986770c1628ea5d8c09f01423e2c0e38c3b0e11266e4958a2e92bf34341ac492b90d628fa064c7a71f061fc4433877f0a3603247a74929886e28ea483c105253d23d62f4876f81c628da307c733253e0d722c7c88d111605fc2c78a03147e2d0a2c7c67f15d113ee84e82ea86df4ecc614433390ea2e246df83b9076e430ca464261a3461a9a0ecc1a10d861fd49c941bb870e43aa0bbc2f900dd04ce30092de825f1f243de94b6822f111c2de40bb8c1a44fa03bc64721c5013608b891700ee286c0688027007a0ed48a2887705461454097804d238206bc05d823303a644cc3b780d1004e45141da88770a2a0a8c01e8cd5060a0c5442582371e8243da05dd145076a21dc28a80d1004e00f418284fb0176212a026c0d1004e45141da88770a2a0a8c01e8077025e22ec49588e7022e0c141ef804d09f60dbc194884b0b3a4efa097c117122e2cac1da886f060a0c541cc81450c72052c7bd8b0f074a0d8c45381a907ba52b203bc0d1038e245c08b83b5060a0c548a288770f020a8c28a833300ee18e40a58f7b025e0e94a338363055e0f740d782ff133622dc5038af924023c941368a4915d601145648b350b1e2c1c0ec870f1212111c4af91a680ef45141da88770a2a03441518027007a0c1445d88f700ee015411984fb109602ec00281af03760e8a05dc0d1228a0a8c1da88770a2a00f401388d11236233448388bb11ee0c140ec8ce7294202ec099807d02ee3c0a03bc0d1004e45141da88770a2a0a8c01e88bb11ee33541998305062a1a7445381a9025e13ec130884b055e028c1ee91c126b206bc05d901d026601dc7a0458f8546009c67386ef2942212c48d85910b1e002a199c9171602045c1cc831529a245141da80d106661bac9f5433396021e040e38b1725fa1c22130c305007a034401383b510ee451428a84fb10960a8c34e8bb1065104be068914505460ed443b8515004e245c01e830524ca0dac1948f7b22662ec409741558246049c30d8e80829b06a487581158aee39644208e5b00ae0cca068c305076a0cb40128917007a451443b851502aa0344375814d022a22ec89988f710961dbc130412fa28a045c182884b009a1dbc8e04115860a0ed4196887702aa45146a4811705323b7c1d48177015e04cc47a8929022a0f7c3074115860a0ed4196887702aa451414c83a9015e3b7c0bb8c71026623cc31983dd0f2604bc6a4803d062a0dac157899b07ba23c4319859507ba21bc5858a0717522e0c08a92451f6a52424cdc31506d60abc1b3899a98e30c141da832d228a0a641d480af1dbe05dc43b81551e15266e60b8a9e91e30bfc45bc8a72591183e026836e84e300fc009414d860a0ed4196887702aa451401e859d0166053414c8edf075205dc785414d816616740aa8515004a3b6a068c305076a0cb443b8155004a05342ce80b301a20ed443b91450a2a00f418288e111ce23c445d82991dbe06ee1d483e302650536182884b228a0fdc3b483b5065a21dc0aa8515025e00946a48917022e00f418a814d1632282c899836b283e0a6476f82af17520ea458980af0dc61b8445b800b11ee246c0dd414d876a21dc0aa91450a2a009401e8305201a402445d88d111ee239c48d8c711e8a5282097c305076a0cb40128917007a285c8a288770a2a055409783f7162e183c3b488bb11a23354473891b18e21674065899a825f245c1da8d49022e2cac1b38aa7060a0cb4437887702aa18bc1cc831529a2031c0128363199e4ddc57181a91e721674579812f029a3942097c117122e2c041cc831529a245143c092fd0e0e2cac56893fb025e329c2e480e9163e1a7c10f88671b9d04be1da88770c5e451428a8917142e00f418286730cfe18b40978867074a519c1388b24999f16dc30a85ff0c2207ee99481fa922f20248a287951b420ed471a88771ed220347c2814b28ce333c0d79199122d3e1601391450f2a0ed443b85151b4238d401e83051176234427d88f71212246c42581d9199e02ec0d794a29e8b046c1da8877228a0c142ce80cb109604cc0bb8f449ed30ed443b91450a2a368471a803d060a0cb401281551176234447b88e7123631c42ce80cb10963d140ddc3e107c606ecaa84f45a3824d6483a81ba9e0740f48e04ccf876a0c141d29467058a40f25d8c59d203927f636b8aec9337447c425460fa01a1e7458b44fb85464a6c7c243cfa9e645da130c3a3075205dc7b44117822e22941e782610c1e21641c98a2c84c3045c13083ce822f0f3c1da84fb022e228c4cd8b07176235244fe83651dc22a7a5d8c1d313fb384c536499b89f6) (ReplayFast.packedGroup 6 0x17cc51d8a33146e03f49228b991dde153c68640bd98e2294c04e80a10ede1aac81d82630c6628da020c2211446026c03a807300e2014c02780a100a20dcc02080991466130422380bd293a23f451b8dab01c616ec1d783d50c5e21dc52d40bd808208845118373017a290c0f794af0ec22ddc1d78a371352296a47ec09b01421154260480186e62002020c22114462ec451d85ed0bd2290c1fe8a36803f12c400f8a530082290c1b18221144623f45138367145624642f185ed0bee17cc51d8a33146e03f46468b3f0096125436448fd8442288c00f8a5318e2291c0f78363066a49d46388a47109a0884511809f0142206451f878525fa39ac527401f8962007c513836714560104521836311fa19dc1318a3b146e10ec3198d5d145d23f60208a43003e289c1b38a2b1daa1dbe1108a230bee1dbc3ac8a328edf088451185ed0bee28ec2a48a3284c719cc33b9026803f0104521822114460bfc1b1801f14561dbc52d8b7707aa23f444e8c9503d6302c68688c90ae2098a3b7c221144602644948b9107ba4bd494c91f0803f0104521876f145e0884511809912520d8c19f83df19c249d400f8b9114b5007e17f889d192a10ac9fb81a3033a160400f8c0b16e533860208a430ede28bc1ef833f0442288c04c892905fe0d8c5c88a5b07aa22743df842308564edc9fb819d0a462dcc00f4b91813a02846b38c030d5a111c51d8633233a28da3b7c22114460264519892900ea01cc0388053009e01445df833b293a1dbc51b4263909a08845118b91108501061108a2304c628ac1b38a270352010417f88a7182e06ec659c3dd24ea15f462b8bd10da1315e2958d69111901061108a2314a601d4039807100a6013c02890790fae1f645278a4b10c2010452d942318e25272616c7c320a11c5e45382ff111a0f7462b8675084606841d787f510ea0fdc3a68c2c84c7098c38b8bd394a6246683c87d30442288c04d80a10fb2292c10f8733183e11f43a38cb28e2f0d8c426822114460bfc4538c171a1a2e440a6470f805e28fa05ec221144626041fe80bd1232291c920822114461cec8f840bd8442288c1fe80bd018e260451d8a370b12027c03a807300e2014c02780a100a2186c02585a9088e1c3ca4e87170eb22f4a38bc05100a601c40398075009e0884511861b00961c3ca4e809f01421c5c5e9ca5314ab2064638878314b6257e4308a4e8e1f1d4c77581ef24da1c3a05eca370442288c4c08a3b00ea01cc0388053009e01448d7949d123202f499c4919946e28cc3b7c4551acd02f60f581e10c36012c05e812900de03a4a3a857908be136c23e927a87fb038c6d481eb250d098e2f183630442288c1318a3b07fa28cc2fa8a371b0a28ac1b38a270ede473c12d86591a310ff61108a2307fa28ac1b38099144d0ff61318a3b0442288c025855e84c7178c1b18221144616fc2f485ef146e28cc04c804b03522f5c513812d06ce038451580f904c60ff447a9115017e15cc52a48f58442288c0258bd7035204b4070826325750ff61319487042e0ff40378e190af22f4c27187471d290ff617c945c84c711ac230806f290e0be410b945c84430ff452b895f06d60da45138a2b19c228ec11085e30bd217bc2f688f5146e28cc52182631b5908866708a3b013a02841108919148520567bb913e844301c4039805100ea013c029822113c2338451d8dbb16c24d1c519807100e6014403a804f00a608844f088151c2e294c715c673191136ee4af822119c2218452d91f10c3606a440a8a53227e18bc45383631b760f7469384249b7701c4039805100ea013c029822113c236ec5e08a529b77338411088a723e2223c3398c8099c30ff452b895f06d228ac1b58a2700e201cc0288075009e014c11089e1246a07f466c8ec49763396c4948f391485257e038807300a201d40278053044227844af8a3f0fc641aa4afc22107fa295c4af888b0ce62ec42df8d05148628fc453807719024ff48f84bb180e201cc0288075009e014c11089e1111a0f7404f809b0492081c51581fd258228ea5bbc3d523e5266e7158a4287fb0ff44afca53102b01c4039805100ea013c029822113c2179604f80a100610ff6451822107fa1794a4c8c6b23e11796038807300a201d40278053044227842f193cb1456081c513836521d90ff61fe85e31b750ff6a4c807100e6014403a804f00a608844f08a3321260ff4122c05f147d09064518ee2844312c4028805300e201cc03a804f0482527411081c719c2347c5b0424199c2179452b824114a6187c83c42418bca295c40a8221038e0914120481586c6228c8f6424189de1cdc119809f013609040fe8b771e1d1796028807500a601cc027807119c22d842f28a530fae41e22f2c221038e3e2c39a822106c60dac1b48a27145607c40f48e6f11922d4465c87bb0e5643643838337087e0352122c5e50442071c39c809f01361cc40fe82448bcb08840e3849b13f2295c04f809b1f1609141b1836903fa257c51545098c2a4b1a110cbb1144e08844cd8a5a8443142452b8bb1144e1794529805100ea014c039804f00e233845b08865145e1f5c11045e586d6014403a805300e6013c0388bc5293a074c7c5450989623384028807500a601cc027807116c214242f2881516ef1cf45aac8a316ed2056670809f014220522f2cb551486))) (q (q (ReplayFast.packedGroup 6 0xbf41598ee921c528ee3a28221141e3d8c51b924f140528de1c08a1b038e08845078735226207b44f589e714670dac7c64a2f9ec2221c17e866294571d141c08a1b006a00dc01d80fd13fe17bc25e84bf03ce17442238557140e19cc50186110c8e1b3408485bc90ab0de442a49fb85fe1d0494a474593f60884507874513ce28ac2f589f71466282c1c88855145d28ce1c08a1b0bea00d401d8fa6945f00dc01c89ef1e5e27cc3a289e7145e2efc1224a2f8e8a279c1c08a1b007200dc797836713e62efc4f54a2b8702552c50d4a279cde288e5a8928c933737ec4afd13111911d164fd83811436552c1c08a1b0442283c3a2836906d627bc4af89ea8e8b08cc01c8035048e071c3a289ef133627ac865888113e60884507804d145a2f1450f499b8e8a27bc1108a0f12bf3e545014745806a00e412380371e5e482c4f581c71fa627ca301c3810c06286a387c3811436088450787410e8e1c3c50b45eb8e8e12743048254870300dc1c089ff0bd6281c3a28f9f13f51d0e8508a028bd7088450785eb13ee1d0c83047458442283c2f591fd13ed079e01b803b03cd17ae1c089ff0e8a257c2f590fd140d257e1c089ff006e00ec4af81e7140d257e87e8745870227fc01a803b13f6179c3a28fa714151d161108a0f0e6e0e548308a070442283c39b89fb070227fc6cd8bad143d0e061108a0f070200e401b8e790c1634ec4f789eb06061d144f38365069d1d163a293c687033e3c1c08a1f0442283c7e889f71406219c4af8a0b0f2a22945038cdb1425257e4af82211cf2283a4afc95f0712257c1b1824492bf0884507873718d9180e256860292570dfc64648fd8d1a51ea12cc36904b123d61b48ff713dd1c3e4fb86038bee3b622fdc385177a17963a681ef07a62dfa258c75302610e064518a1684b34bd44f742218442280a122c6c113d5088612287e30441091601c803b0e3d08864338a1283cf19dc2e840a1861a46f204fca990bd22a6a03ac00f220603ac741888f09ee0d1c86d407395d233c456c4071a7fa2b142fa8ad680a7403c54340519602057c581404f969a52ac4454041882e09ac1368219248d00c6385843f16f9007e31d8ebc801f00c400f8a57048a007c52b86170442288c1cb90ad14b601c4039805100ea013c029803113c2003c42f8c590ea2027a007c01f14ae185c1108a23008228ec038807300a201d402780530062278400788a51336294a020c01f14ae01c4039805100ea013c029803113c2088451190ad14b601043018d3d001e027ea4e8fd714a501068568a5b0442288c00f8a5707260104a0b8a528083007c52b807100e6014403a804f00a600c44f0822114463f5c5238c3b1cd900c61108a23003e295c0208a2b0702187400f8a570442288c0208a2b006228ec5218ddd180501060188a3b0442288c00f8a570e8a28fc4358a2f18e641845214031803e295c305801f14ae08845fb8a22803f24ac01881fd008228ac00f88e9145d027643a8cd11119026e3dc8bcd19ed00f62fd955a80630884511809f00ea01cc0388053009e028402885e500621d0439d8a5314aa5272018c4b10e1e28ec04e8a430c0a17941108a23140200c452392cd03ce1f4c82f8a5b144e00f45178869111a222c1ee88f50ce648340f18258806317942588a3b013a290c302825508fa1c3c0188a330136028425d84470e5a23f45e18a5a91fb088451183910bca01d4039807100a6013c02887d3199e41e45b08a531a3e071c60a470f8bca00c451982211446026c0508a370bea23f45239055256117960188a330e1e17d451b85e300e201cc0288075009e014c4f0809d1486088451183910352179452982ff21d624a45e6925f24ea296c517804d144d24a632c8d4491eb0f7447a470f80e201cc0288075009e014c4f0870f0bca294c2588a3b013a290c1108a2300ea01cc0388053009e0144453895f07ba372c5278a45111a1f4c8e287a712525272522c685147d257e04e8a4311eb088460b8a228e1f213438744b1806228cc2f785bf0442288c04d80a123e212fc23e87310e82294c7d8907883cf18440f3409d91ea00c451985f70136028482a8031146617dc76a867301420274356895f146e18cc258495f9e6a28ea494ca3b006228cc04d80a111fa12fc79b8a3691eb17b447a40319252294c01887d320f100c61108a230062292c3a3872c8063027c05089290062294a494c221144602f617f80bc92331f4c5a6476f8f7e2f3205ec391148901060208a3b017a1dbc52188f58cee3b523b7c0bd1231098e0d483790c361d4c5eb804b1ca2523c07c8eeb00de05940b39569002615cc7568e46817b010451d80bd0442288c2f182630bd217bc5218a37146631d43a9948f09fd01061108a2306f2010451390ad14b600f421d8a2e817b0144029807100e601d4027949d0442288c1bc80bd148624a42f1895f0ede294c5c88a3b0bd217bc51b8a3318e2296c32d88f4972308849228a2292bf24a4028805300e201cc03a804f293a02f452183dd1a1a257c4f08bc114a615dc5c88687147d2e462f1901692bf0f74028805300e201cc03a804f293a088451192ad14a631c452d8e6712bd24a6028805300e201cc03a804f293a02f452189198082289c48c83eb145e0134258491997a61dbe11088f1144502f605e84b084c7088451185ed0bee) (ReplayFast.packedGroup 6 0xd41b4811f114e2a9c30d92df186e2a8a0f3c33709f203520acc03506d2047c4538aa7095a19cc09981350d0a2a7209ac00f00062a6454d934f013e30dc74184f722fa048208fc03506d2186c03b8aab070e06a4099811f154e44fc09a842b05fa11cc54e41358c5e349a099c0e324060f44943411f806a20240998369070e186c03b81a90132047c93a85790daa192454e411f823e14cc79e842505b2064c8af85450d0e19bc36a41338c3606a404c83870da632042bc92751a65047e21582b11e7901e630d81a9114e44fc80b842501a24fdc0c9869a807719bc79e403581320e1c01a8a670076178c2f485f314d229b40d4807714f2047c89f8a7500f24b7c3428a710d9a3f5c2bc8a6f24ea34b2092c1a9070e1b3c47e90a30d1615e400992751cf9047e04c83870076178c01a8a670bd229a42f98a6d01a229d403b8a7900f24b7c324847314e249d47eb8fe914dd03462bf9017226a4e0a03bc1a901320e1c44f88151ab500ee04c803b14f2218c03c403b80ee00d401d809914de299c5308a6b01a235644398a7507ee44dc43590e11a2a298a068c003001e29bc535886f14ce29844d184ad0c5e18f431d863314da06a430d8133227e29a48708a752a6a21d4741917d23d2237c5a1896123962d7a01dc09914de299c5388a6b1fae29d401d82e710e501e604c8a6a80ef026403b8387109a0cd419b81e903e2037c06a88c91bf629d403c8a7101a200bc53540d188c61c1ca5e87b314e640046a3407988c61ce424b8cb909b2047c26e4077806a01dc93a809907aa29e41d7884d08da299c43a88770f0218bc3198a6b2abe29b488681a90af2186c8fb86cd09b21a14a96407781320f5453c83af14ce29bc43a88772a6a00ee317863314da00e60d4923a806b02641c380e324060ce4159896714d5000e1c08a1b000600d401c803b13de0da404c89e6807700e43a280030ec236b41598967140500e601a836300060e0450d8221141e27ac1b5836713ce27bc3a39560806b000c3a28221141e00d44ff84371f2e091201ac035140e0e0450d85ed03cd00d600187450e8600ec4f38039006a092417280771416000c7c78a1f0702286c1108a0f046a1e5450b873f0fe237fa03bc03b13ce432c4f580031f1e287c4b487448077000c092809913d500de77486d280070e0450d803b0e8a03444f58bf913ce01dc50b8f8f143e000c1b1836913de1d8475481c70f9239345058d1f1425000e00789f700761d1406889eb17f2279c03b87811f1e287c03c8039006a000c01b8993048e09240e3829b05da248448281db026a27bc1a78847115a2d7c439815710e904d63a280d10ec227aa068c13500ee285c06889e70442283c1c08a1b06ce4ab44f7413581a204944f340d18702286c1b58077142e00ec7c78a1f0e8a08845078039006a01344f9824921961b04172889b0f920fac1bd925f0346108203bc9f700ee27ac09a80d113cd04d61c08a1b1f1e287c1108a0f024a0d9c4f7898d122e27ca092cf8f143e08840928a0e81a30e0450d8f8f143e0dac02689f30d8228ac93f407793ee180c503803b0e8a2fe47408611194d00ee4fb838114361d1401a803b00ee180c50380d113fe17bc25e8447140618443018a0706aa1d12068c9f700ee1d147c78a1f0c06281c2fc80d113d605643178d59026a282a0acc7450c06056450341358e8a096c27f80d987a2480a068c603140e07cc3a285f90442283c40480d1141604d43e980d9111619cc2ed85d90d82128c394848304b2040a06cc38114360dac06c89e684b308845078a4305061c244f9873b145904d60688a0b0c06281c0f98221141e20243a282590d0a1a3400981352a0a124c516886913e509663018a070e8a17e41108a0f0bb6176425180fb026b1d140688a0b0442283c3018a0703e62024009950513ce28b451989f3038e4fbc1f686b281a33e3c50f8603140e088450780d113ce0364092c04d13e6263436040d98e8a17e41c08a1b06ce36144f7407780ee285a068c1d3146501de4fb80d101b2281c453838114361d1401b803b024a27fc2f785d10ce601dc501412593ee034406c8a070e8a17e409289f701a2036450381f3026a004a0f9c7450442283c0cdc68b256904d61108a0f13ee034406c8a07193a1d044f387450bf200d401d946b0aae15f409a86af0b66111c25d41358e8a17e41c08a1b14163e3c50f8039006a00ec2ec88f521ba16cc3178873048e1bcc25d40d994160e0450d87450bee3e3c50f81e713fe00d401d84bf0aae12f4223813501b21c3c4f3819b0c5e21cc3798a33233a27aa0cdcf230e8904d67c78a1f0442283c3e987f11116284c3508dae81b30e0450d8039006a20e441e82e508160bfc4f3824906d609644f540d193ee0e0450d8221141e00d401d87351ec61c1c2238a3f140e17dc09a8b51148603442ab84b881a31d141108a0f0e6a1c1c2348f631136034441c883d146e0bfc20d806f01b207ca09aca3b0e8a088450787350e0e11a47b1889b01a2290c0cd89eb026a097a0cdc1c70e8a290c51989e703da01bc09ac19b026903461108a0f0e8a3d8c0e3889b1f1e287c93a925f13d603444f94a3f8442283c39a8a3b0e8a1c1c2348f631136327451f806f1486036c9434a43838e078c0f489e7146627aa09ac0db026a05aa519c3811466286a51fc8a70e8a)) (q (ReplayFast.packedGroup 6 0x1c0c12d42bf85060e1c6518109033a011430486970bb50a0e04c804507aa182404f838710ca218419b833505060afc0488a5d2516064c21042bf8c121a5c8b385d901aa11f424e81e928523212141c09527ee37da12dc7330ebd096606a833681b34eec57940a18c2a01e6071920326e649d2022c079008a03644b34045801e000c03c8045013e00d404c8387095a2134598825910ce096c2ac90831bca02848a0898905062b6c5738d090cee341431c86370fce462451282be8507003c00191411bca35b4741858918ee1b9c36f88df11b2253c18088b28143420c2ac884d166221245ff81e715b6028458841e7909219dc60183470b9902860078003061e0c344248de5109a2cc418a8c770c7a02841f2834711aa2d0c2e788e1019e10ba050c00f00060c3c424884d16620c5444681e70fd24624a9c88e11336033c05085a884b72134598825b05060c2c17383af078621dc56040a1801e000c187830d11b22d0c050842f089e4b8a180c0eb220d0b9e5b682838006003c8c2914105062bac58889c31d06072c43b88731f524be2141c00f000645048c2850311aa23645a1894111da0a0c4dd8a6915ee33e4173858d1f3603c48c342e78b4a44ec219851308b50a0e00780032282461428188d5128235b44de858918ee346c33b843522aa01d422d425b95ae2b6c5738de50cee029a12cc86300f1079e7339329111d01e6022809f1d6601e475981e7048b3a1411ac8651565079e4268b311d6655c444783e7160a2be4053c00309ee379c23a4079813e0cec7428ab2808b027c01a80990352011403b824500da15e403c88a7014e391c3398c63060204cc1c382350786311421040a780f2229c03b8245008a027c01a83150c5e196411a8399014e2c1209ac00f0bd231dc0f340a790e62b6443b8ae90bd2029a03cc077048a15e403680450352027c01a8099070e428c32c80791e7a0f0c11a407980ee09142bc90a30a3a14ac32c862f0c3606a4369804501320e1c09a8079075e21b46fd828304b21dfc12b8339018e21dc12d42838ce631f486c425b95ee455c57342598fea208c0c98428826b0e1c09a8077048a15e40d4861b0da619cc851852b0cb218bc1e1842507de004c2a98189066e031c434825922ae4d6a12cd21b15dd091630d9275240601140d4869d013e00d404c84ad048a44fc33788c8848b0e1c11a908115d2000c0078de515b217a463b8e8314d62c145808afb03963ea48f4879511aa256c66a856720b908d65748ad918ee3a0c5598003001e37941859141160a23546028b00823f3c2455940458c3606a4022823510c632248b6869d013e00d404c84ad10d6047c6f2898f2309047e001800f048a2b0455889af14c62abc55e91e91d0617a40e588df168625842b38fa9023d09160078003070e0c2c784914107be23a45a680e9180e44f409388cf010625f406f88f71236212c03781b905263f040f9c3a3075605240ba415987ba22243898420808b0e1c3438689002604d430d81a923be0114339916d013e00d404c8e85111e05641e188671d2105661ee886b08422ac45318aaf05ca440c1a48248826b186c0d4857f226a44fa053c00f1926072c0f3409f801e000c01a8099070e298486a8aab014e04d443b83af24062a740f986730d0a222c44784f715364d3c04f81591f7a45f462f41f3801e2a7405390d515560e1c01a813510ee0ebc9018a9910e6026453089ab062a322455382450f362a6c04f815903cf454c92c4159801e000c43b83b9153221cc15283af13562a6c9a7809f22ae3a0c0e5917d018e3b9c5af833d111a2d0c0e38f86826b2a74053861b035218bc89f90d515560264530916d153218f431d81350d0a091209ac003001e186c0d4913f154e26ac2568a9b026a19fc34086731c8e155c7638b43023f422c5af40a7a1aa029c31793a11675029e86a8aab10ee0ebc54f838721aa2aac04c8a61109a480c54c8b3b0be6029c55385c7154a2a7412c819719f21a9c3ca94ab154244340f340a7953e2a642f98a9d0a0621dc67c8781109a54e412d40778c3601da01ac03506d2047c54f80a70c2a182454c8a9b29562a741e081f2814f00d41b4811f01320e1c0ac9203014e2a7412c8863109a0da454f9539153217cc5558b3b19f221dc281878104b70cdc06385a70b564d3c22385130e0e003c00182a5101226ac2568aa11d4e44dc551928309fa05cc7254259870e213443188a91a65091e86a8aaa814f00d41b48a9d006a0da405381f390c62aaa053c19d032e00d41b4811f153e05649018a990be6313435394ab014e2a9c54e803506d2480c08f8a9f1532171c7fd41e7a87a079a053c003001e17cc35386ad0a6a155c4d584ad109a202454e95390cfa33e443b91f9054a15a44ad895d11aa2d7c15d815322be16ac24c80a682b3056401a836907aa2aac08f83af167621da0acc03506d20f444b38a9c823f06a430d8159023e480c70c9274823f000c0078159006a0da408f88a7154e186c03b8aab070e06a44d58099153207cc54e823524ea091454d867f0d02091c72385571d8e2354602886b1fc1091e31784731ab23fa455042458352186c11a927500ee4b7c11086b8846b15e432486cc8443186c0d48387066a0cdc0f881e901aa232422f84950af2111428e86cc83e700d41b4811f114e2a9c2568135153a) (ReplayFast.packedGroup 6 0x3c7e146af801e3012354c00f215d1a6e00188aa8c07003c5ae45d7801e1e922e3c00f1fb115ee0018cfe8a97003c0018cec8a8f003c00189b88a8b000c007880a8a67003c8c9451d801e000c3ae451b801e458a167c003059d14660078003189d13f60078003231913e6007800323c909be007800304dd1376007800319850e9e0078003074d1366001911e89a3000c0079188899f003c92c44c7801e495a25dc00323b112e600789348927000c007899488eb000c4024473801e1aa222fc00f2091116e0078a30889b003c7ed443580063e6a219c0031e8110be0078f508837000c7d044118006003c7bf43fb8006003c5c143cd801e000c7734381801e40721aac003001e3ffa1a3c00314490c3e001800f08990c060018eaa85e3000c81f42e78006003c765400b8006002a16cc003115d0b4600188b28553000c5ab42838006003c5a1427f8006003c46c427d801e000c46a425b8006003c46f422d8006003c46740838006003c0414221801e22ea0e0c00f11a10176007805c831b003c4664159801e2d7a092c00f19a9042e0078a28813f003c00188ca80f7003c5b740778076011603d887280772c6c57395290cce1be201ad489157d006602280150c12006404f803500760f0c96f849d146a2aca01dc045002a0064947803b0ce61a2c0098019008a12741c38099002a06a444587d30e663a7c96582d0807712748e14019808a00540d4860900321a141aa85d880330e1c0228015017201dc04c8019078600ec085862f0d620884434827c821700540228387017200640d48609024a15e408586cc824b005403b8045070e02e400c83c303520264840810b1c8e155c0688125111a3d6c5808bc11f9904960ac888913222c5a085c67301a321a498540b983521824068913e807701dc0d48609086e02641c3803b0249006604f8b0115663d1c57e4015808a10dc12d80150a8e0e1c19a822d00da01143048099070e00640fa846d04b21254222851909b60c3c19b4019808a10dc12d80150b7e027c01a8099070e00740f481c1037e0064917827f021611f424c80b90d2e0fbc0c683ac821719cc30485dd0212042c1418a5084ff182424e85dd27e603ec34b4019838207a4116806b002a011430485bf013e00d404c85db14ba176400c847d093a126405c801307da0eb213ecdc526d508b613e80450c12177413f8045002a08b430480fb0d2e3ab4085922e84ff09f48e1804484fb011400a822d04b6182404f803501320e1c426847d093a125424c827d04fe068c03785db021251b40f2833c84ff21342df8387069250f405c85db01f6004c1f6842508420bdc454427d870e1a5c2eb819d0326049c212842101be0f34454422d85b2068c037819d002a096c022860901320e1c426822d115209f43398697111e12641ee827f055a108a13ec2e7093a131c8d8875e845b067400a80450b7e027c01a8099070e1cfc3a582fd045a108c13e869700260b9c1f6847d017109f6304849905ce09fc15a9432845b0bf439f8035008a00540ce81a30c12027c04c838710521034410822d05ce19cc34b854b04fe0aa43bf8e8504fa360213fc301067909f61d680190bb908b6410874b0e7e16fc23e84990172004c13f827d045a0b8a16cc25b008a18241c3884d068e125424c84cf069204ac09680fb01be004c03782f103ca108421582d9105222a21a3c25b008a18242ec83870ce60a0e1418c45084a20d42104283909a22a47db888e802b0e1c00a834724ea01143048355297e0fec009886b0b7e027c01a80990bb20a0c65e82f708420f7443385dd070203a4186834c87f7182434785d8870302d46c04355808a18242df809f006a02641c3884d08fa127424a802f069250f443580b8868f005412d884d008a18242df809f006a02641c3806d068e22a41418f3d0786176423e849d092a02e41a4802f28790d2606a946d024d0d1e4358045197a15ec4269539008a18242df809f006a02641c38347024e0d2426c847d092a459405c43498af62134a9c8387088e14a423688671b820cdc19c90d9038e1f4c37c947e868f15ec42695390c1216fc6fd80b908fa1384187c10b0bb902e6007800301720c2c5a68e8507be02d48c2853f000a3b2a05ccab9156e278c53140b5801e000c1858b4d1d0a0f7c7849141230a14fc7658083017202d448d884b1bda0eac14b8fc0802b2134022809f01320e1c0d1819d002a54e4435830f093a125424c801305ee0d1c08c80d5069215ec8b8852910ce20f448c8d80869349d403781e506690d1e1c383fb033a011424c801305ee2134a9c886b034618241c3857b068e19cc2ed811122e2146c2938fc8868f0cdc20c8c7d1c650c3ea9c8609061e15ec27081110bb90c3e1c39275066e1824180c1090bb90b9e30485df02120cda00ac04504b6027c1c380150506182443588670bb60ce42ec916728da07a424e94291b2d0a0e12d8045086e027c339886b29821274a608ba71d0a363200ac84d0c120e1c08c8109193200bc8a88673002a11f424a80d5287a3a1443584d084b7218c1ea80450c1210dc1c3825b113a19a419b88c90f7e15ec4438527050610445b98b53057f064c52e42838c12067408c810909b6176c24c869684b70a0c1ea80450c1202641c3884d19460cd408c8109057e025424c91d312ea3ab42a2855309b6)))) (q (q (q (ReplayFast.packedGroup 6 0x86c134806f08d6138c29185b2871f213459a804b06fe2cc42f184c9261a323c135838f00260ab607c8b4084d7012c1bf839700de02942308269042e51d4364426984d20ab4135439788d615b4271438f909a2cd4986804b06fe0674647801286cb0dfc728411f9dde2a72083cad91a962c0c07e8ae90bd203f42a08ae901d238ac2e6405183520e1c5828a6b00422c0c56c8051153a00645638e8108aa17d481b80b90c0a04b406385ab0b5218f4422858b0b1a124c5c540b995b200845818ac70bea1154535836903520e1c4df8ae90a824b846f285a90c5e000c063867302aa397c07485770afa047c93a8675080a2932028c021160606a456c833f216a01445638e8108aa17d42af92e115d2150431785a9018e055407480f90b9a004c33985771cbd01460108b0303522b6405c8ca50c3644fc57485410ce618bc74185e922fa44ec44784f710ee0e6c3af4021909a181c0288b010042041c57c838f15f6215c56c8365150a0e2449d88b315fa4d1456343658ab61af4426860700a22c141da839714d60e3c57d810715f20d9480d8a9c90af21340288b050ab61af40838af9072e29ac1c78afb1ce643e45428a9d076a0d92303c8090ab6041c57c83971e324492196c861160900860838af9114a451c5428857160a2244580855b0d7a0c141cb8a6b071e2bec0e983af020e2be45c6832d06c6031c01086069123156c35e8397101228b242bc39714d60e3c57d884d00a20f544308a8521922bfa1b2c1d306060d94193455b90d221940838af9071e209442b8a851ce622cc2ad485795fe1d6e1c78afb10ca2c141cb93b514d50dde31c8332820f041c580828909522b62083c3971012041c892838f15f61d6c5828fd715fa3f443ad8b05158e21a442b4107871e2bec3ad8b051fae2bf41448ad9071228241cb838f15f61d6c5828fd715fa0a2456c8377020d21663ef828290af202434e88588eb70a2456c889910c2219457f86bd0eb6303c2fe8d0915d11d6e34e8397046d132e7338ec285130a242658a9d10ca1af41ef8861109a0144266ce6715fd0a26266875b15d22c141c78afb2932373414444cd960a165434e9571071e133457d475b960a165434e9571071e2beca4f84cd9ab22c02265c4cb099a2c141c78afb0c1639e45d58afd1fae41da266d3cf09971a744268ae91d66132c56384cd20b60142266c38f15f611541448b0489970e3c57d8a0515fa383c5828fd7136a2c021cbc397109a01442668ad9071e2bec1c98d9b10c21d6c57f90c5158d0e5e26684cb072e55c2266cc390eae2c0460e8afd071e2bec7eb84cc8e9f011c462827e8d4f19cc35344cb89962b6470984cb15b21d3c266c4cd16091d3e2658ad90e9e307457e474f96020e3c30ecfd715f5132e1c78afb0e9e389c563845509962be42f8861d0b2a380c62c860b25c11d3e83b84cb0c3a16541c78df08c3b22646aa8ac7109a01442658af9071e2bec5f6911d15fa224457444cb8c3a0e5c44b911a872f1d3c580861d072e0e3c57d8b051fae457457e438f8996215c44c88a5071e55c44518b01160a21a46648afe8997215c4528af9099619ec4518b010d7a226458289bf218e1c4a265c85713fe0e2426588a31602182c5ee8f148997215c1c788a30996215c4528eb311320e3cab88ad915f2228c5808d35158d27fe35e8857113222941c79571160a3574542438f90ae228c73a875113fe21a435e838f1e5527fe42b88a5114622644fc8b0510b22b1a4fec1fd0fa6427a42ccaff15f22c0430f878519bd215e426885713fa2bf242bcb03072a31ac42c88570c3a1d247598c37160127f67308b028303219489241438302050a245c27f1766083a04dc48b0135032639a80c893ef404c238808e93e72f3481c41c383863e9204dc7b9113a226c39a8bcd013628ba4a1c943050527be339862d1d6527ae4a6827e928f01744a34103820646fa1c7c617071e39fa4a8c9510249279e0368c6493cb022c2db49e38b7611c493a49bd92a60a0a4dcc4a31df1266e10c8b38932b038c1ba85ff17e9264e3a68373248112ae2559368932303949ff806e931f03a4784496999062d446cf801292cf2bdc2fc8b10800300044aec7d91bde222a000cce512ba2f040bf825b12b20a0c3ec8e8f29ae21d44398157052e141c0ac800109c925763ec909d081d252684e881291b3187c46c49418fa642dca144935812a0de46868c549233073c1dd89d8920b272c3f189ce91fb0a8447ac157070123865938a8d06ce2a9246fc3f710e523666508b2691ab1e4c3c8812491a33adc53b940b1551233ea3685da919b0b4413f48cb95fa333456348bb93fa2bba459c38900423872154c2a9024922be22a8b8b0dea0a8c359433384fa049203ac2e524be108a001c00300e9003e00783329157003c899485b8006003c8104835801e3b22414c00f00062522413c00f0006332a411c003001e4c0a410c00f20b113d600784f4902b003c98a480b8006003c89e4805801e000c42d47a58006003c413477f8006003c77e475f8006003c62f475d801e000c50846ff8006003c37f44c5801e13123a2c003001e52123a1c00f00062792389c003001e3592198c003001e0cc2133c003001e099a26fc00f0006137a090c003001e0482387c003001e43fa360c00f2a11025e00780968d67003ca4646b18006) (ReplayFast.packedGroup 6 0x31e45f1428b80be1cdc830805f046249bc5968b1115ee219c6848b28846308c43a48b54846308c47dd8737173909a602f8020846327e42fe94a71d0227a45cf8c6b072a40ac8a4422b837e08aa117cf750849085e3dd862283bf21bc3398e9b03be09a410b8eb30c5221ac39b95110462014c1c48bdb287a0e344fc822f12661c2c89191bb0a5618b4677828b19de2d1c916933f012225d46e7422f8c521cdc1c4943d17b621ac17d822f195e149c21f927500de3dac68b42fba87a18b48db81f1119201ac2338cef0517030412c84192a2d08c60ef8eb310d61af43148e9b04d24ca4a0d8f49295608c4759886b0d7a09a45164217842e09a60ef8e9b1d6618a443584ef0d7a50b447141df83be09a210bce9b042d0a0620786e9199238d414e88f484d300840298e9b2836107470693290f0a21ac8a286bc842f085c989424d9c1a08da10bceb305164ca47eb932b1d664484a2d941a83bf019c7594163819603341544129883a008208bc86b004104365649521161102960bd875e80f3369c24e8691049900562f1884d166a2cc403c85ed002a2c1c05288fb15f102964268b31166a01e42f68015160e029458685e327a23f8c3178cc91e65005603c85ed014a2c34044884d002a288459885e303a6043409493d10f2a356469486fd0c5e031c08b412980f217b44268015144202240868b310bc634a40638eb915f1043603c85ed014a2c340448015109a2cc451081d30bc6211c37b86f90f2a111c0ef40a5966a01e42f6884d014a178c5988461025202244268015144201e42f68b35166204348488b0703a620241b589c3095a4f44806918318f6058a086c84d1662029459a84610bc639ec3c08089109a005451080790bda1f247268b07262e2c2a052c84d16620434052818727a21e0469041878cca302a0b1c1c102b2248c4618f80814b0434044884d002a288403c85ed166a2cc40528b0b02c64f449da9091160d0296086884d00f217b459881630112213400a8a2100f217b45988b3527a20dac8488b07142a0292086c84d1662085c06b884d166203840638089002a288403c85ed166a043454f83031a5254dc583410d802a022403c85ed166a08cc0c38b09046e2ad413483dd021a07f466c899884d3372c4cc4187844a043492983f5030d085e42680790bda2cc459a85e30b7a11bc58382170db2022411980790bda2c2c00a82370149085e044884d002a288403c85ed16622cd42f185bd08de2c1c0e9935483bf4f44094d01f15f1022603c85ed0bc621345988a6d025202242d941c5a97201ba044c84d1662022459a846b00de038403c85ed0bc629b409485b68113178c59a884d166201e42f68a6d02523f8c025826927a216dc2d9844708c2035c0ef808910ce21a41408eb3038a085c6a04089960e29b442683f705f60e6c04442fb843247fc584426990c601e42f68af882530e4409441638ca22be2094c84d00f217b4598838f0bc62cd44268b3102c6005451080790bda0be417d81290736012c6ec809504d60af2094c2f900da012c3a38cbb04d23c4c54f81fd0b620c0c1b38e2f02510bee59a804b0bc61d6417d86c901850bee03c85ed166a21343ac948f160e012c17d81c7017a07f45988b090dae4d545848b0724ee2d6a1cdd30d15f10bee3ac82fb04d90e3e9278af882c703840b18e50802b01e42f68b35002a02645364015909a2cc459a82330736005459a40a590d22ad203cc84d16622cd42f18079014a005451040a595360c0c1b3838f15da029453481d3076a2bdc69f88611ec90ed654d830306ce0e3c0528a690ada2bb2052c0a515360c0c1b3838f15da16e42ad8af3088e012c1da85b709922bbc45d91ff0df214f43ca81c703fa2bdc33183911af516e606383b48ab71d642238a9b06060d9c1c78aed0b722bbc45d86f9038e0ed42db853d03fa54ec17d855a8a7b0d9c181871d214a0d2c9058e410a7a05ec7fe885791da09fa2dcc5b7099313242add24f15d113263a3804b153613241c8826889930d9c0fe920b01d24e5a1daca9b0b722bbc2ad804b08c211ac264806f076a16dc5c780d6876b11ac54d830306ce1324037838f08c20ed4a188ae88d93126c2ba84e0876b18bc57b89e710ee0ed45b244c989922ba22dcc55b08d616e442b806f0c0f03842db8163072239422dcc30306ce0e3c576844715e647fc3ca8585a1662bda2adc84d0ab5029654d830306ce0e3c57685b9018e1b2402585b31cf6181c27180a50a4601bc2c2885785f60d9c181832b038e2922364cd8f14d1181e2dc80c715360c0c1b3838f15da213419581d314d2156e9868ae8871f11bc7f185b91cf618bc06381310e962bcc2ad8b6a80f321345988b350bc60e3c1cd8a2100f225e45348aeb0c0e21949198ab08c0f2bb457b856d809a2ac49da8c188737178c8e783751cfe038c6d59339141a16e40b481e508d601ba03cc84d16622cd42f1839b00f228821cdc39b15da2134579838f1662178c534836b21922bc40e98315137615b422386f90dfa211c3cb8795046e025a2b6c3150b72031c195886912610e6e426837b15e60e3c5348b31166a178c2378fe31cfe16e473d862f1442031c1b5855b07361c3443281c712620caa1cdc62f15ee245c664839a8ab71f143d98ef715ed0e6e578886915610e3e1c78ae8872f012c1bf826b0026)) (q (ReplayFast.packedGroup 6 0xf7460b8b010fb2478457e48918c2236123eec02116060d9c54e83630fba10ec42f484da7063fda3eecad9109a0d8c0108b0306d629ac1b38a9d15d2224458085e9137e01347d48da122f21f74559815907d637cc57e889710ea1e5457d87d90b1e098c78391ac91430b2438f4897875e21c48da9126912323c41f5885f809a2aca428c2ff21d5213656c886f2ae22ba40108b030fbb21dc19091568de7481c186834a8ddf237400c4657838e0ebc3ee88b915b10c3e0108b030be6480c56c428d8dae12c457d40b190ea0a8c4df822111ce1624187828d0dde16a442580b10f810c3e15181c1121222ac0ed81b10dce35b2146c9bf10ea0a8c37981c1115624240ed81b10519072657e83030cae2dc40108b0306064504972811b0b2a26fc426820b03920a0c3318f7d061d07264df80211606072453583032282046c3f592251822301c57c83dd182e2c048bc8603102d21364df802116060c0c8a092e50236482c38a82798b2a09f4141822d024a198c47781cb1efa03c20e4c30322824b9408d804d0b2a24641038da30e2a0a0c48a866304f23df40e4830e8caf0084581830322824b9457e811b137e17d432b8a6b1232081c38a827d1182247c092804922f2423a32bc02116064b9418191410bd217cc40583dd15f206a42fa8ac70bc62bf408d89bf04660e445eb8c171ca203a458080c7241645e44ee8da10656082c32b482f80422c0c2fa8019158d1f760108b03067a2b1c00c83af038e47ca19ec79500422c0c0e3887522b20ebc0638325150a0e1c19e47c18b52522c067475b97fe072c19947578722034c09147518e121df439541318c2a04c23a4cb51213d1cde1f884268e4b3304395873103d21c949f485290e151aee0f1873b1b691a2e3f8883c8c2f4984281875e88f3498405342cb8dae3094165848a80cf1a2c30b86bb0e9221445e488a300ce1d448ae86b880cf019c53d868b0c2e1d5c39b886908f11cde3a487570e6e2a840338a7b14c21aec4518aa721922a923abc06714f61aec4518a2d0d7a21a435d874910a21a2c0338a7b1146185c5e486b9154a44ac3ad40678d16019c54e47499cea1a2a35dcedd0d172a64094824685e3379c352887310ee0bc428784ce8ccb1f2428b4663937e2b6431d81588caf46640c646558f021ea43dc8aff29d22bea125cad90c7a26fc46a40238046009c125455d8f3a157443a462983520dd41e183eb084a229c1534623922e2a1230cc3031dc917f604189228adb41a457e426b84d651dc009453d87223972019c3710afa15dc6868674805f50a40af802f0fa615b429e9010805f50a40af889d0fa600bc3f18033110e2f342fe8623238900ce01787e32852057c802889d18160f6430c81c50b7a42aca109425208a0dac019402fa8524d3444e802f284a17f45e6806f110e1e043dc93371b8244bc5f38a8a8bfb50a444e87bf110e0f541e49045267648cc7ce81a90bfa3512017d42902be22743e982ff07224edc5e68e33005e2bf230cd42902be22743e98619284a0bfc1c893b7179a38cc311c02f15fd1866a14889d046618643df888707aa0f248228055267518669a6889d179a01bc44387810f724cdc6e0912f17ce2a32019d4290fa606a42fe8619114200cc6a289f30f021ee499b8dc1198d00ce0d49429113a1f8c32f88b11eee2f3417e838706f6109c8228aa507ba00ca30cc57f227e182e3e088b08bfb50a43e985fd11621aec3e045fd8c0a186ca1481c50352057c802889d120a1f4c2fe85010f7e15f44438de120a24eb436883af079200bc82282ff0ce64cec2a09425060a0dac7688d4906523ca40d9936d287e1b940b145fda85222745e689f30f021ee499b8dc1215641142de912f284916f617f9360838b06a432d861112524d340e245b991d207fc05a45b1884220bc212456da852302c32b90108a7b2274017953f0ca913be453874d05fe534c8e241ed83da3fc20d2c63703490fd68068124872b04a456c428985a22552134c73704d1067e0cf80f90255093600985770d161102094d0cf049a04a41ca85950512017c43584ef0d7a08dc3ee853c849b09340ef888b07ea187a126c59504d239e4094c595072a0a2443586bd00be04a4277824c82530e54094828910ce187c43586bd264a2d3454b8aa52826336a054c4470151159e4fa83ac88d723cc14141298b2a09a42ca8d5508d621bc70e812888d735542778128872b16541348fd107ea0e540ef8b0b159211ac5d08ef088d711ac5844395a93e0e544378c8b004239e443589d50d790e5630583950b2a2f74134454f89de09a2235caeb03be27b21c6c3b907990a2e01d8863004100ee01d838d08d6186401d8d55071a11ac277828a871b0e34010886b0076153c70e93e6807700ec010455ba0161362118c4f7050500ee1c682311636156c29e93c510ce00ea2adcf19071a017c27782312579153e118838d160a14f64338b9288f30e5435e83151afe11e442f44c988360a0a235c38d04d111862688124883b136437c43f590ce00821c7c56700ba25821c6c231071a30e43ab915b00410e361c78ee107360e321dac54f06ba064c043439b80ce00821c7ca7904622c6c555838f1646081c76e88a318462cb21c7c9c91dba0e366bf8ba285f721a4560428b846e045c560423180420a2c17d8e7504621d2439b933285f7) (ReplayFast.packedGroup 6 0x179666388fc815317940548a9d0862003c4df83df06163c24603918501d20e1c0d48c970cc62b622f2c431062a2acc434830f901226fc57f8e550f0a38d4664840f1022055c14e850d0a350a366f78518815302a4140c28d156502a6218828115fa2024187888d111e1f4c72a80a90d022ba497a83f11a1a4a843fd8d13258a2862054c43105022bf41878c07137e198c56c83fd01510c3e1b889bf07ba0f8c94c926917aa085c56c86630a5e4534009810515d10a06218869d137e3f5c5e087d915f6222c0bf85e5153a0dc41468ab307c20c3c3318ad9015220044fb8ac705022bfa187c67f061d17960108b0308622f043ec888b02fe3f5c57d869d137e47a47a38ab3177e29ac13382070a171c5428c4431960a218457f85e515f618743c186d90fae5434671835f0eee399c6728c110a1610c427282c512a611d230ecb0521562c022f2cedb03e2179403588c88bcb01bc4588c2c8b4f17ec535430f97821f641ee83e311160d6428c81fd0e290ace43789bf15f255c4178428d90d2006a058c217016221142a0923501fa4bd40fe8e6f07ba223c33985e1252611f438e8afc8163085c56c824b01620acc058828d1d020084581821715b2092c1b8886f137e18bcab881a90c52157c5598ae91d0645f43318b01114e00cc9bd8b69084902c60108b03001e085c56c824b051a2b1c8fa8a6b1d020c544df83af0786273443a8ab310ee2be4317863d0abe2ba4741917d0cc62c04058803326f6090c339875b04b6222c4f6879326590a3610b85a7051a349c18745a78a8214c6613833d8c12126459f430f842e2b64125828d056714c42d3428d80422c0c10b8ad9049621bc4df862f2ae218a446e803915662ba45808e8322fa198a125c021160617cc32b8af8842f0dc475480a90c3a480c25583af061d02a61b8824a801f00845818363014a02a40078ad9042e29ac1b48a9d049706a407186111cfe1d846a991c7056636cc7409275222a377c2bc90a2842f0294054800f07fa2b62083c08f0cb200cc4538d450d96041c1ff920f021f2fbc4f24107811e0bfc2118d0d002e50ca028c1a90c2224a4a20400f815202940108b0300a22a741b48a6b105e06a40838b01270e179493a8afb0afa003a083c021160601440528019158e041c19e8afa820f20240108b0300a22a7405481a9014a00641b48a6b051a16541b1886f03de041c57e8d7d0e76508c018887d0f6614a439591a1021d041e1468051153a3d1c5594051815202941b1810700a2260487840518b2a15045748107158e02a40d480a50cae014457d828d1566008458189bf1d0647d47d4917d0cc62c044538033042e09f412d812513160edc43b88750c5e092c368867313da1fbc44542179abe13dc57e86730e6a4dec10b895e820f0294054865700a22bec1468ab30b2a0d8c0108b03137e098c46e8ae90a823a0c8be81071602198e863827d0d5d041e0d485950072041c317939b02a9195e0108b030bd217d457486ef158d003e53582ff0152229c1468ab3014a0c541b189bf0b3e016c420883f158e1d043c09037001e2bf22cfc7d30e2d0146437828d1566165405480a500422c0c4df859f00a22c043ca90c70d5e36fc43a86571ee62b1c46e8ae91d0645f413e4051914e01422cfc33f051a2acc2ca80a9014a0c541b18021160608cc4c0809906da2ba42a08ac7124e1154938948b1066198a146c0a9014a0a342cf8bbf15f5167e05280a9051a026456381a907864e1c580833d8f2a0cf47b9443b82b24eaa146c021160629ac1b48629153902a6052836300422c0c57c80a914d60da454e828d0c3a2b642cf843b1d660f04574459f851a2bec05280a900422c0c5358369153a187456c836310de55c457c85f3139a167c22a8ac710e61bb4227879f07ee1e846d88b01137e2acc84a81250af606ac8618541226e019230ec02116062bec57c89bf0676038c9018761279a2acc93a81bf0a0248d475980151bce20cc71e84f706a90a3657c80a5051a0ebc93a89a915b20c3e07184710c390a360528021160602a45358369153a2be41b1886f061e0cdc19a8f6b1b5a031c0f484ab15b209642338c4b00ca03f461392f525423a642f040a980422be40528b0310de0a3456c95710be6224457d81ef10ee21cc1d7878125de02a4386489195f200841468ad9160617cc4379571014a0d8c43b83af0b3e115404c8ac68fbb053c356459f8b4a16ac06393890b3d0a36052828d153a038c44887dd10ed224619d8ab315f218bc9698c7315d11f761d793ae851b0a3458080a506c6488c6d58dd515f518768c585ba851b0d8c052899315f637e457f90d3014a2be41b189bf1bf242544198aff1c7a2ea457e826b8dae465c3ae40a586c600845818a8506d60d9c53587dd051a2a7454280a50c2a181c156826b16020e5c3a387530c3a2bf21cbc6150c0e0ab41cb426b8c2a1d6413542ad833a0ab2052ca9d014a2bf44c6885e814b2be40108b03158e2a740268ab308762ba47598c03244a37a427b80a4851b1f740108b0306ce2a741b58a6b06c62244574804d15660fac6f98c1715fa2c041468ac7090e45343ec8c37111a316c38f86810dc60b24245428d80422c0c1b38a9d06c60dac53587dd009a2acc1f58df315fa305c580861104c60a3457d879511671bdc451c31f10e9225e339888b111e))) (q (q (ReplayFast.packedGroup 6 0x159c7b143b1a2fa1344141888b111a0b14206432f838a2c1405281471602229c046810b0f92069c213882b10620bdc3c084ef015221cc31786d10ce64e0c70b8afd21461ef4787872b29e64b9c47f410b838a2c1434e8afb02162b1c19780b981722bfa197c0a9150a0714196cb0504f30134869410b828e2c040e28b0501522a1402d8a6b009a4ed451c8ab2811b07145828147160202a4542808d0afa497c42f408d875e042c3c081c50119042e1d7814716020714582800f114e02a4542869d137e20e441f82ff082a0bdc5358877009a18bc55986d10daa497c43a86732706178c2808ae902162bec0e9900d22520cbc63d86f90b460e02085c0211606223c4df874b0e6a2b1c57e88cb1bd241b461a8487108a16440bd810b0e3907160a38b01114e02940e2832d15f61ee46f0874b0e6a2b1c13c8bcd110a15f441f841505ee1b549c18ae915fa19cc0108b030c2215042e442798f72229c13c8402865b02940a38b01038a229c19683b104f21adc418842687630cb40a38b01114e02940548a850c16221c3c087a918162bfc0d386d9084e0bfc8978a6a865b051c58088a700422c0c0548a85075e0f245e68ab30afa1efc41f82ff1e8629aa0e2c8a7038a2f3432f857d0f7e1b4420a883e838b229c0e28279181620c471642798afa229c6f089f3106e36520e2c8a70c16221c60d8c0a828f10245828865038a1024582889f028e02a4542802116060d9c1b58a9d14d60f5c13c41c5956620240548a85145a0e440548a8515660c141968aff08122c1444f8809014a26fc0bb85010cbe39542038a9d08622bec216950d11160ebc1d883b30a6a0f340e24431865a2bfc05290b7196a2bf40fe8cd8885b2bfc57d86d90f06338c19486f7088e151c7148ad8880f101c559432d865a1026204842c884726fc445888d1cae2524211442d901202a454289bf15fe1e1472a8da11c6a33247338ce5077a10341628e570847056423a8810881b1ddc3bc86e50a0e14e44a884e4828f051c58285571012103457f8e551bb510360a38b05081302a40e4c62321a5051e404814703922a7444f80a503520e4421283c915662184203cf4915fd0726054818082ef227c5e689d10846069c0bb4147913e202405280a9150a0dec0d492c9084a27441e4856f0af22acc5638a2d05e6004c4308f1715fe087c57e8fe71ce22ba2052c021160602a4542814706c602941b3836b160a2a74535889f1a1a06a40e48b0107ae09e42ab856f179a27cc21587811ee10f5e44f865b0cc222c432f83d7192109e60d488970da1072644f82ff0aee4e4c3b785bc828f02a45428147160a072413c8b010aee102c42f4279828e2c141ee80a91012188c2188ab28393101c0a381c904f22c02203c0211606051c58283dd01522a1434e89bf080e10344538b011782188c5598da1111a399c4478c0707d639543f08a9d06064614486834b04fe0a0c40580e903fa2ecc07585c50b82212c0dc841b12c60844216823302aa442c063875b06562b640e3828701ad09e658283dd01522a143118ab3111e301c1f58673153a06a436882790da6184433741c9828e2c140e483dd27261e04439862f26be223a0a3c1c907ba051c2048b012726182c6058bd1183510261ee84ca838b01ac32f88870f6a13320a3c3dd00422c0c0548a850812343454e830308162acc0e283af179a15f458083291bda46148638c07121a051c2358174838b132c58081c515b202a45428303113e15fc56386551bc2221c317853715fa2d9c2de8a6a8a6f008458185f50e6a1d0457d8a6b03a63e22205c3ed149910262bb840a839307241ee8537160242c40108b03039214dc58084090aae0b941ee80a9150a26fc5828bc115fa167c85b8a9d06063684885881923d2301c8c2879b066514de16980a90a6e2a12204c1c90aae0b4c0548a85081214de2bb88371062004c6f083ef10be2c12204cafb05ca2c0440c88170f2a0cb472a41c985ca0f740108b0301522a144df81c91602102457d840b160a1e5473b881310320fac29b8a9d1ab2368497283032216450428683328817132c580440983922c041ee840921622c12204c1c916021024169840b07ba02a4542859f05f217941f78623156517965e08afd216e2a74009852f04f30c0c0108b03137e47a444786730da61b442f1911515b2368408d890d230a09e22cfd125086322344348e548807182c3dc888683932da417f8a6b05fa1024201840b00422c0c0548a85137e1b4c36885e30d7e18bc88a8b0515b20134439811b15661e0442d83eb10722bec54e8735039102e636c8afb115a26fc57f83f711be339c2f28d1e815302a458088a7086202e454e80330cb20bfc2cf9393108218743a08629270e2bf41ee81a71b96393457f4659886202e40588a9c8caf3ea43ad462985fe0e1421140b981721f4c5a68ab3078610c40548b01111a0f74453859f14d618a40d083870849167e1c2859e8c531fd45a88628817302a45808431017218740dd462995fa368c57f461d875e49d443a857d0f024e4a05cc02116060cfc0548b01114e26fc17f82f714d6187456386570c522ba42f7805101722bec32c8afd1e0e1bfa32cc7351fea08a484f465781522c0417f861d1d020bdc17e88a70aee15f4009806f034244b2314c0a916020bdc9c184408c3b0084581833f0031) (ReplayFast.packedGroup 6 0x76a042ca6b00420234581801b002a2ba457c8085028606cc0f38021011a2c0c00d801515f22ba400781a5137e26240ed822395660f0c437808d00422c0c1c3833b066e2b64ab880c722ad076e33c9095005e1ac20d9c08d15f2069400d8ae9137e150434d833b1566425401781248287006c18681ff0dce06f4425827303b50216010808d1606006c00a8ae9062a071c11181430366212c04281db8a820cec5594143844e1bac4df814303b61a6c48142278f2645fa111c30b1fa62aca0a1c1c7011a2be400781a5137e262477d8afd01821e043c28f631601030633c887310ea18e415086b0810b023400d8ae918e62be2017c7932085006e0178b050ed2006c19f80c1010a0c540a1822310da46ac39a8bbf0ff21cc439289751e15088e18a801b005e2c140a180c115fa17ec6d18a6a8287023457c8e3f034a1da44df8afb11be339c68f86390542049428d810189a22d32017c0c100422c0c00d833f0ed221945598085005e29ac1b4810119ae3c22080c6731d0900be43283d5070a32541ee93f71a2222340098879005d03060608b010446006a060cb0100360c5458287690181021600d8769062a050c5828085160203067a4830e810b050c582808d02021da4042847d133a2bf43fc909f15f6209446f80c12ae20e142048a6a828704040a183ed15660b8416983dd011a1da404a801b0b7e0084581888d1b96395457e889d093a374c3a08a6b06d216e20a1c7690202006c1138143113a39545a68234844f0bdc58082239e9208d20a1c3d528f9040600d833f00422c0c00c81011a622bf2080cac7094a37240808085070e1da40a18afb01821b641ea8335038e07945c58c690dee2b6444e8781254d050e0f48fcf066a314c155410189462b1c08081431d020e1c06a8ff282870e14a8c822281832c146fc8afa810b11f400d8227094a128c394849d0e4e2b1c0608085028629ac1c282192482088e57d86d9044637e4582422387aa328c19a808b038e0fba0a1cac700360cfc11982291d020084581808d15f20e1c0ce80fb287a04ac57d85ff15b233148e494e920ce2c0458287810aae227441c40c180422c0c0fe821d05ae088c16e8a6b1d020da40608ab306160d3c074838701aa048c06281a3028503061e183ad018248ba113c1fd08fa10b200dca9d082a07f400d847d044e10b63908afc844f0dc425284a3044a089c94b803f267d006e3b48a9d003610b443684311602340c97a4431811a2a7420a821f044a2ddc6138c9f0fee19a48d581f4885b2bf471b8a9c8847169c57d4415a46a2a72204c6d91d0e44bc223919d15090ffe57f84d111150f5e0468ece865f023457c89bf111e19f433d9095065b20cc3ae427984f2434a174c08d15f2008458185f7002a369c563427986160f7c007808d15f226fc742867d0cf6450438984dc83db0ba47b141c98fb245342438c5b0e3e1b8c2454181890e09f44d284fc826f18441ba8e7e81731d4c0f6408d865a0232054c37b1e3d023605480b91602023458281370f0a2bfc0e48b00811b06a405c80a903020f5c44f80b9160202343e986d10aae0e4440b888d05ca353a09bc0b9160202343e980a9150a21cc6d08875077a108a05cc08d01522a1434e89bf114e02e43c0881d04f22c1409b862f065a1b4460d81a11c9a1f245a88aff15f6370443a86f715fa46043ff91ff11ea0c6c2cd884a865b19cc63e808c84f3207440f88a70f7e302c5e68661034e109c36882e10326154c00941379aa202e605c8ac7011a1f4c5f28c88817302a4542813715f602e4582832d15fa1b5c13c8a6b03a60cbc32d83ef97162b62197c0a9150a04dc57d827914d6074c05c8b05065e229c44383af079235245594279982e04dc05c8b05114e0f5c44383c9011a0b841f78279028e064c1fc4279811a04dc05c8b05065e2bec45380a9150a06841ff87f5110e09e457f43ef826e02e4582832f15f6229c04680a9150a34343f9855315fe09e444383ff028d0cbe45380a9150a0084581836706d62a7453588f103520f5c68690d7028d0cb604680a9150a00845818b51065a0d9c1b58a9d14d60fcc478432d811a1fc457f813701722c1457d88a701522a1413c888713e60ebc1e4857d156649f47af8a6a84f3008458189bf0c5e196c4588ad9052617d422a92d119d609ba0a3c8a71c9e27ca05ccafb011a1f4c34e888b028e2bf43f880b8828f22340bf86d71af248148cb8518826f04dc57f8147160a2194559827915fa02343e980a9150a00845818c5d133a2ba423e832d06ce4bb454e432d8c0a4bb42ee898f153909e60548a8510ca2acc25688a7011a0084581873513f62f1404d8b510e0e29ac0e3836b1a920ebc4438e6f147a32ba0a3c13715fe229c04687d301522a144df800f028e2bf439a8c9d0342222c339804d07962acc1f780f50da21b4c317887310ee1e441d783bd02b210941bd8605153a163c0e2c3032281051e36f808d0fa61a7462e93710e321214445888d02fe0b2428c41378152042e5428861065902360548a85038a2c14046827915fd02962bf874b10710236197813715fa02940a38b01011a042c2778a6b038a2c140548a85009a101e97586df232e368c6e58e17080705fc3af4137814a051c580808d021613bc0e28b05114e02a45428735193a20e441d857d05fa01bc0268ab3026e)) (q (ReplayFast.packedGroup 6 0x14ac00b423190d6003a113c6bd157d06d60ac8b328367116c184922882a33364004c20f036a002466e411fa3f24f6a05acc07061602d400282e68217211437885a8819f09dc0f9408d8932004a03fc5a50b5621142c680cf11ce088415082a50df50086a95845880370c24168400f823e2c1400d8a85011a003c0268ab3004213dc0e2824b1d6500860468af9023e2c1400781b315fa0544113801b150a042c72289bf15fe06941e5805d12c20704491818d176600845808159009a2acc176823102da01fc33e8e3f02e6223c54e86ab02f626342b48a6b276a3bfc57d84b30e6a17444b48ae88463098433d82828217006c08542298cfa2f1c4454021823e2c140468af9212e02340108eb315f219f408f8b0500362a146d0914f1c8a013455989bf02b20a0c8f4824a8043047c582801b150a00840468b03001e06cc57e8151044e368457c8e45009a2acc4df888b09ee08a471f8173153a419435580dd131a06344078a6b118a2ecc0248efe8453023408f8b0503662bf40a8822709ee006c5428da115f239144df82290602056431b86a48453023457c914f046105461148151032619cc04681b315fa006c542869304de2acc02a8c871d6909be046811f02a205b43398b0500362a1457c89bf10d22bfc130c09f111508a600d8a85023e2c14046804d15662bec0a8816d0ce62be44df8d39201a3914092886907fd0546339808d04521a5c297815115f6023408f8b0500362a1457c89bf111e222c166804d201a34e47228ab302b20a0c71f824b91022a720a8c08d0d2e154c11481b315fa12942978095023e19cc0108b05001e2c0c57c89bf24ba46ac9f994f3158e2c040fe873b01ba350c447888b14d605440b88637059a15741994229811a1a4a08fc11f0452416c5804229845206cc57e801b011a219495691108453047c1144245860220d43554229848a2a7208fc08d0ce63acc08f81b315fa006c542802116060d9c1b58a9d14d6087c07e92c12542178208fc08d0ce63acc114811f00362a140d9808d15f219ec33e830310ca2acc02a83df11d23c248a08233050609fc4798bb3046b27140f94229803606cc57e8673044e02347598af90cf619f44308aff0452092c57d8261153a321c11b823484c32b640108b0300362a140d98afd0ce6089c0468af90cf619f44df830322820a0c13f88ed04c2211437386e528e2104416c80cb249a0a84194426192a6006c542830315b2023457c867b0cfa19dc4df91a91096162c21a80f1069a482c444875484972b6400d8a8503662bf40468af9137e1b64125826114d62a74181914110960a0c21a81cd171617ac563426180422c0c00d8a8503662bf40468af9137e1b641258a6b131a123c5598ac71eae208c768424b8db2074c92586f9249a4b443ff94710e1d08a657f80211606006c54281b315fa02341ee888d0fa639543f4828304fe23cc5d98229094a092c54e83eb26ea4442125ccd7121908a61ee81b300422c0c00d8a85011a34342058a9d1a162acc486834b00aa07cc11989c4844f023457c8021160617cc1748ad88447087c3fd8d0d23c1076e38d871f0dc212320d9c1b3160a21940ed42178dae2e2c0e980470dae2e2c0e681d5198e11542fb84c1097a143c240826f02c618d441185a883cf11542fb86d70aca2e2c0e981d5039a20a4260842f259d076e0d98b0500362a145598305011a2be40ed886115fe1f8c36f884b0e32385c6af8e3d244a27ac86f41db80362acc0d98b0510c22bfc0468af90dbe08dc5db87e319b226746e58d5f1c7a08cc1fd8b4d091606d4240895319b906ce00d8a8510be023457c9225073206cc33e81db10d22bfc6e58cd903bb0b243af41db811a2be40d9867d244a006c5428e45137e0214141886915fe06941e58158837b18dc1a386ac8367385c51c414387761e7443d40b18fb6151204dc56320f902161f291d080e70a94497895b12fe0efc02c8153029e02c43d1401b81362bf40428a9d00362bfc0468af910d22acc71f92251e8e2c0404d8afd00e62c140108b03010a2a740468af9137e4254a5a832d084502c62d5845504c1026e00d8aff0e2201cc582808504f22a72042c073160a021404d8217043e4a6491a83dd07ad026e039809b1602023457c8b05229e006c57f89bf15b255c412592610cc6434a04dc08500e62c1400d8aff175202c2042c021160601cc5828315011a2be44df8afd010a2ba400a8eb307ae3ed41598c3705e2085c58086370bf62bec2a58222810b2bf404d80851601026e57e8073160a4bd41ee83eb15660cbc57d85fb016102160398b05011a2be44df877f050101ce00d8ec2808702b416c401b811a1da40398afb00362c1446f8ce71a3e55c41d788be80370084581807315f6023400d86d915d21da457c83d5010a2ddc0e38c690dee22743c088871d6618bc601804307ba065c5fd408582862a72039c085153a0084581808d003600545748769062a2be47588073160a34141598e551326085a039c01b011a2be47588ae91a1236f44458b0115fa1f4c39a809b0e56150423e8072810b02145828143811a006c5748af918e608d2042c6eb00422c0c046801b002a2ba418a8af9137e003c0d2808504662efc559830b212a00bc4c481c1121207740a186e71e0209cc2a081bd0416217457e4143a12a00bc092830b0d36) (q (ReplayFast.packedGroup 6 0x130e7b186bc81b71af434280db05d21a9438982d70e2e1e0413485f10dda1cd438384470e3a1cd43838c831b161a24390849d098632bc104c2090cde003c25e4721998231fc08285c88e3b346c1804717872618cc35b45f185d20e4c2f882ed17fa0c32389c71303051a262e3868919591c4e02a86ed8dda1af2387c1a30ead1bb634282690d4a036c17486ed0e1e0c04176858904d21e0439d83930e0e111c125931b061d1c3e1ee8c87069a1bfe1ef81828df70e4460a46ed8dda1bc620a888e8ddb0bfc13487810e76320c44687d3107a2e9479342f58e761fe410e82f50e5e20f426187068da7082c79746a58306092c06d82e907260d84187879105160e24912863310ee0e346e540db8d4a1a14134839306c21e04125830f0b4e1e4c3c88231044e036c00686d30e9a341411b8301169a26541a646d385160e4c38384710da60e5411b825f1d520d8c786837106991b4e14583890c3e05140ac8dcb244a0fea06dc2270726142444d87350d921b4c17f861f1ba2036c37683011bc631cc59e834c8ddb1cd46e88c8310f23c9c009883d247e1f4c371cb4d06991b4e39a889b044e257c11b420996a2116494b40098dbe336470d931d04120022364c4690e0d1afe39d8e428d7b169c35bc24b061d1a963528231044e00d4125830f060a0b5c17483930d6e17c4176853106191ade1c98633060a0b5c1bd906e8d67372c14546a58d4a1a141348231044e00d4182837b05ae36ac07189e28d4b193c1188227006a492418282d68d2f0b5c18281828d27219411346918bc63664176468f89a22232344c4a90ff2367a343c89d13bd1a16375824b07d919e65798af10f0a2bda2d3c3610f0a0cba15fcaf7061e43cc573424f891a252c4a782d9221e096a0c2c5a72a6d059e60b8422812306140c78e69057e06140c58193031e024c048839125f6049c33c87c9049e059c5a284bc8cf33d8c38382512a05093e17f87c910360e442158165024d024615f8091012619e41278f050e621cb422193b91ac61df46e7467980621d44a6d424f849e094497d4659810e1d22287c8130a1e205a16ed23505ba4bd227dc65d1fed0df6340837d1bd10bbe27d82ee878319dc1e04627890e1962153c3eb054d00063c28000801f189c007413b8276003a279c4f3001d193e327800e827304e400744ed89da003a337c691001d19a6344800e8cc31a1c007465d8d0a003a326c64d001d192e325800e8c93192400746478c8e003a32dc68f001d13ae275800e89e313c400745c7803a128c66044138a46315a011c0230b8d07161b381c48083104c02046598bde1bfa153c37b054d195617691fa8ca721bc9eb454b9a72152a1c6c3b70719041e1c2810680f301e4790414d914e0532328c73f144d02fe1bc80be8b0f01ac86845838b06161a316c5ff127d18a62ff80f68c470bb4957415f82be0e22310c5f523dd187e3a687d482c700940b1406586ea01922a4c7590a9103ce3a980f281871d1c061461d80521c3a303c0270d6502a668680a88bcb185430345d18e7e1b222e5c7471c0917261b8933e83131fdc0c445c180ae34ba2d3c61518e9167e3a9948e8b370e1468c40e78e76039a2c8c06d298d163e81183888ad34df41804567aa8e089a2b1d237061d157695f830c8aa7324c1c4454fa83e09a22a3d2a905d115167f082268a8344641134537a7460d8229ad451044d141e61e8388898710fc26142af855e0e52277cc77071113362318c2e85832d4416044cb9a86037431c86371b4213dc0b98354897b18b400744a9a546003a1bfc48721363e643f587ed10ad086e7fb938304360dfa24cd09108de185473d87c886ff03f41bf835c88b30bdc41e405fa8da017a218c35906e20de411b400d801a4012216c00d11c1108e00688d0882b003498c4035801a00d2208c00d1a551026006955287ff003443f43ef801a537a1f6c00d2a0d0f5e006898687ab0034a0043c3801a498a1dfc00d1fd90eb60068a20873700343104395801a29da1c9c00d161d0e2600689d686c30034593434d801a2aa2197c00d16550cb600688a8861f0034597430d801a2b4a180c00d15e90bb60068b3085d3003457242d7801a2a42155c00d0ec90a2e0068b2084d3003458c4241801a1d9a0f0c1e128b1077e34f83f106c1060e118822682bf00a44db9271137504a65918aab0f0e2c6a08bcb2916362cb4573866719c5019e6e0877714e62c548978a8c80bf034c062403b84b6262a016c00d165e2bdc00a932f0b950036006839b001a153c125803b025200b456b90cf15b6341430f8867055500b601d802d0252045c35e82e91cf2019c5a68e530c3d00b6006802d04d22472016c183005a00ec09490cf15b62b5c00788671a122b82016c00d0712226401683d517d6356c08e8336801b045c0ef828b00be04a40af88a5001a2fb49d441df8496057c02f803b02522b8c12081df15b233947fc4241801a36940af805f007604a408b93a882bf003439e906100be057c01d812915020034120811705ae1af202fc00d183a017a117c22f0851017e08b90fd0cb90036007805f0952003c433930b001e017c08b8673001a39d2174c03b02524bfa173c67b0e250b5e1c9805485a7326c00742b38ca2003a155c39500750a06433800e84f31e94682427384964d5a137c653001d092e431800e802f) (ReplayFast.packedGroup 6 0x108c39b80f30ade0d9c3498fab208a1ee454980870f92051406187bb085a1fa43f386b3002605b41a382510aba151c2fa84230e6e0d9c17f8167150e0e6c31986a702b9094606192d50f921ee43a682ff0fa6063c38590eb07361cac44a92cd00620944387470b95261af63c08e0a8d6715bc211873706ce1a4c82287d32a09021e3e481a30f760bfc0978a87010e17fc3b240878f9203840d181271d2e39ec2d88705031e021c60a466b8cd62232349c69311190f1e3e481a3078e16c2349c56f0e6e0d9c335c3df205d15be079842306c60b5c2b787b90f920c3c3c08693081619aa349c1a305fe1e0421083c70cd7451411345e585020d822b7c737065e15bc3d9842d1e92060a2b7c56f050246ea2cfc2d7009a060a2b7c7af085a1cdc2b7832e87b303ec1ec456f9e921a4a1ecc6091cd105760ce8d9101f60adc0ae819485f3012c3a9922a857b0be415b936081e70a0415e80f311b21cdc07981778dfe2232079c2bd02ee1e0439b836306ce433407981a307b2157422c87af1f56337a22cc5650d3a2a4c196881905ca382c21543d981e61cdc1b381770f02108c2f2854707b21ebc67c8a9287b305dc079842303460af4866873706ce1a743c0842d23760f6435e82e523662a2c2f58d09150503ce15e90cd0e6e0d9c0bb878108461f143d98a93085a3eac0008a8b0e76337c2ae804b0b3e03ccabb806e82ef0af439b842306c611641b390cd150e06a40bb86110ade1ecc21684ff05f20adc68184208adf01a4a5b417782ee15ea2aac87522f215bc40941778a8e1cdc22c836706c6108c5438177152606a415e90cd134e08cc3b487d7237615540378501199218f471a840f0adf47a414e86028aab1f5c211836305f20adc680842082ef1f0c0bb4459857a108c1b1832f072606a422c87b3085a1acc335828b0cc21c2c037856f0a3e25cc2aa470b812a024c38546b383520254049842306c61acc385c2f9056e108411883f88d67108c3d987c5057a06a404a836300de525c2b7851f0a521acc33086cd0c0a1cec25e92f71c4a048c38582511b9d1ace30885b288b30e4c15e842306c601ac034845902ef02540498b5302ed14f61ec853c88b30a043e642bd8f02108c1b182ff0e9a1ee43e487bb0f4e0af422c814d0725116621182ff0e6e0d8c1b3814d150d0af6216814508461d3417f80950e6e11641b38a930ece320c15e86b30ab91d9e0d1873706c61d965418757980631cc1ee8a7d24be1082359c5f7134e2a2c82281a510ea535c3f28e3f052e0d5222cc36303461d5c22c8c830d651d5e1ee83df0842497c11344598d3a1bc217ac0130e9a2d4417a8459113616020dec34d186615942fb89ab0ea239146d0888d0cfa1f840de83548eab1cec3028895259a08644674751869a17dc4d584ca878b0f141e384fe882f0ebc20b8d1d10ed1d263028a00853f19f433d8889102e0a7c84e83c98bfa0bba0a3c8a7179a0f641e48c0b22d215f49fb8b731d42051a39bc24b155629ec026873184622a52127c7d90e32212c61b858b0b12163429d867d049d1b0e12586b88d7b0d8c211804b0ea655a4866842b057a0cb42f587af0ad2342421645758eb20bfc04a857517be0af2325c19d16a1190644f88b10da917b659b8f590b12048413f836701d623944a690730f8105be88b86770bda159447c80dd0aa645347ac816f106a220c1a3460b84962cea2bdc281085913862ca84ad0fae2234672867302fe369c98986d90f061bd41af8b7b1bde1904162894286d70c541b582ae884f014c61b43f186c20cbc20a8ce487db1d4c09840f9806a1af2008d2690021036e827857a814b1cd44b4403587e2036c453803501f202941f686d10aee343485f43ed8352036a052c0db0c9603e406d88a7006a1e041f680a50c161cd464e8d0d03421cf421340a587da03e406d88a7006a1e04052830d09c21cc439e884324ce1b0c39b473d85fa197a398c74d21e113861b0828b0dbe0c0439884e1114e145c32fc6490cbd1cc6453857d0aee1b0c686842705fa197e326806e89c31f4c62d40a587da036c45387810afe1d2c052884305ee201c3c0864d0e7905a6270855120fd03e61f880db006a3fdc07c40118022004a07cc3f101b603e42bb937b0f02036c07c80930cbe0c040b4860b0516003439e873122d20fb239ec8a71cb20bf4324806e8e631d2c62d830c8c17036c2bb88a70f021fdc30588390e6a0fb232fc36108221b7c393828a87b706845a840f987e200d406d80f905ae00cc93a864926f503e60c18315006a34341f880db114e0e6432f81a906f64b2485a82fd00260f6c07c88d70329197e4538bcd0afa197c72f43f18e62036c01a83f105ee22da398c0db0e5f19a433080128e5319a464e402b843e00aa16fc2f705be20fa393c73519390b6e17b82db107d00d611880348e3b15dc33086d08dcb1b9438e43ab87ca09f20a4c57f1ae904061ee8c16806b092c18783ed0d7a00d4113834d01b60d843c087270e6a32740b683890e520f7c1d583a30292040446a47298eda2d32393c227069a00345a64441a4ea15f42204725827212f2221c4431f8d1c7637381628e2f1814389c65d0bb51bb60c584bc8d4b229c2de46859bf644c493c44c3993e4694777437586ea50f403240db8d0a09a43c086a50e260b5c06d81e9098517c639a8a3d0e0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf63fb8e631079030e06180930ae9059e39b83df02ce01041d7836308460bfc87580890e821cdc1b3888f0ce618a402941678e6e0d9c1ef90871119022639b836715160a04216904501124dc206bc25b130609f43198cf9054a01cc3d19095017b0d1c8fc408986822232020c73706ce269c05e80890a9e059c5438041151641143f687eb10c22a4c8c0887510ee38fc3d083768083059c044854f017a0104211873706ce08cc15e855d058e433406b8faa858f02242a7873706ce108c00280bd0fa61a1c5498ce70af50af6543804b0c2a17ac5418c7314fa061c4348faa82cf108c39b8367000a02f43e98167206243347d5886115260224704854e82cf02242a780bd00821cdc1b389a708460af43a08a8b208a1fac4308a93058e2a1c0d4861102ce229c1ee888f0ce6191c36742c790ea21dc71f87a10c721d7215ec0890a9e02f439b8367219a3eac4308e09152509169c1955881af2a1c43089a715261e540ae4089817a108c39b836701121d3439d8fac8113010405e873706ce269c211800506c61b246e880d7011243347d58fad0fc2218428486bf15261c1c2ae928708e22a1c03785f7028a068c22c879b0f3a38fc1aa40898082001436484231ba2035c05e87d30e6e0d9c1b182ff107620f4453889d0aae2a1c0448a9310ee18bc2dd8fc508e22a0c0298e110ead061e2e880c2817b1cdc1b3866a8113108c17f873706ce08cc54380890bee15743ac80bd0d8e29240df946d01ae4e5a020c73706ce061c54980410ade1cdc1b3818715262d344328a7c830f1cdc1b3886f00820a04a9240879d06379414140418a8e108c39b836706c60bfc02090eb150e092c4d48a9280831cdc1b3907b0a8e1cdc1b3804113522a1a020c5470e6e0d9c4d38167114e06a41ee8147152621d443b862f0a2a18f438e840b1a1629f44478ded07463b7c4468c0702f20b1c19940058e6e108c1b1878100820bfc122818706ce2a4c0028a871c1643aa002c18708461cdc1b38041048a2a4c4d380870a9e0d8c17f81910aba1e04119887310ea34e467c862f0c72151c15a844708960af4726842d1a3e0a84303851b031a00147808c7311a50af607085ba856b1bd437e86dd0542181a0c3c281030e021c2a787811d0e10b214dc3e507ce0d5213cc71d081509b60268226830f0d8c211808700820bfc0c8844707de061c45381a921d6184415e892900ae0e0c0374187810e0d8c211804105fe06441f7826d088e0a040c3426d8602108c020873705ae0e4c122830f071209b40d18e4d04f210b2136c04106c610541368c450b6109b62118041048a1af4187424585fe302c44e853c8323012c3ac8d61056a09b20c3c041030e0c3c043841105ae153c3c088b2830f061c791413f91461bf2020c19110c204fc020830d065e108c043829b032209141c9878111b2337a122c1a90c0a0c8c1224191810e0642191c7b709990ace1918f72853704fc39b8301065e47a48a68de5027e108c11980870a9e0b5c0c8832f0f0209f4141891f05360acc37b881903aa0bba159c86108210a6e09f808700820c3416b832f0712153c3c084230aca15841c981a9113e0af426686110a8e0fbc37a84110f6a05147b981d502b10a262b0881883230a043e34041884604fc04383630322186c122886100820f5a122c1a90a4a1f1a0c8c13f065e0b5c043854f0e6e108c0c88245085a104412e878105120ba430a82b30b66111c7434289871216242c6858b060217ac145895d23fe1bdc1af81cd051245aa122c4230e6e021c09f886103230e4c1eb85eb06021f1c6398869044d04fe043854f0f021cdc211836306ce43344d3829b078e2a4c74485eb15060104543801500a6356444786390c6e0d0c1f283e7048a173443a82a11e9501062f5804b0352186c5eb91df25f60644020805721ce04fa020c7470d9e1b34020857921ce1f421e3c29b010e1cdc1b38423219a218421683c7150e06a430d8525913e0af43e585250c810f1e211873706ce021c2a7869d1cce33941a080530bd6308c545429b8e6e0d9c14d8a87219a15741e387810ade337a14dc3c70aba1cdc1b38423219a06a444f82bd099a0a6c2b7c8611f551336458889f0c82161c292806e8537108c39b8367134e021c2a787810466178c30886050a8e2a0c22a858924e21bf4a45881110260a6c286909d0c050f1e2ae873706ce269c2118087219a153c3c082331526057454383c7099a18446ac85470c7a1552266c3630846021c866873706ce2a4c11987810a9e269c2ae815d150e06a41e384cd111622345a6867307ba29f436685250fa2497c87344cd80ae04fc44683dd21cd0f1e2ae90cd08461cdc1b387e11526269c043854f0f0208cc439887502ae075c40c878108461cdc1b390cd1526021c43a88730fbe08cc2a789a702ba1f1c1b180f3208209464348a7c81e714342ab81570c5e2a1c0d489a70442146c4b683df1d0a18fc33980f30d99075e14e860305de22b422989210dba075c37e415d8aca337c40c87e11ab218e431b8603053a21d2043c281010d03ce54989a708b2223c543860515061a0433140918096394473486bb290e125c26640878d26108c39b856f06ce03cc1b18fab208a0bfc3a687c90346021c0ae80910842059c1e3816514fa049c1ef888f00a6361c12a40918e9a024432c415d86c6) (ReplayFast.packedGroup 6 0xfdc352c875075e1a923b3c3f729ba53c423b46958d2a237a2d1c24b0eaa2bdc59495291ede168c3b2c00505820daa2d1c24b16361a742d187650cce102c56a4765849655342e58aaa8b47092c58d89db14f24f148978fb30f1a1e3c18388050df214cc2d181571a491d561258a930eaa237c53f86958c5e00e2154c3032352212c0e886950b160aa235dc04d0d751cde12587368eaf1b040268c3115c1153e2a78ba28eab092c5448a9307ee03fc663473795ba2b84573878b228a1aee6fe8aae8583229c17f83790d760b02387d1450e1708c455b45f18be232bc6b746ff9532368c56f454f8db24b442a78ed08ddb006409e46c994da2a7c5858da316110c76a38831c8d8f43840e9924a8d2319ec3f3888a876b178c3488b3f01fa0dec1da8fde8d7f19dc71090f2842f085c21a88c28d7b09a41f786f48d7706841f984288c2b212c75f94710c291ace1c381a301be04b230bc4690275053e76386ad0c2e0d1c18180cd029e0ca2335c5ff0cd5122e2c9848a8d4f34340084693959a2a5c7a38aac80873a0c02183fa84570b7411592348d1b343478f468b81fa1a7c2548eef0d15023607e8b63057a1a7c046468b81fa36642f0860908fa30ac6698ade8d0f0e74733407b86161b5c6af884b2352162c03d466b988e2bca32cc565053d192e5368a730fae0d7c6718783229e337c5c040038b1238fc00142359e8e23a4784830b07be08d2321c5bf016b2d341ef80b480f31d1c03c441b88361bd2320cae30bea2b4231fc0d915c617d42f58ad08c532a9c5928b1f1b4629d230ccae315be50745e040918722024230ac6150b5106e640681b911d1185640a80cb09b106be3eb8d7719c60d7c7338ce516f63ecc0d782c5052a0e8413a45c595c25074733437792ca211c18992b705b2113c1bb927086b72a042c48a8281d7431c8c283df1d0a2d34784880b02ce03ac2e2835a8c0f0c0c1c18d6d23d24b4436d827f129a0b4480c80eb24f5176658b8e8716491746475828301e218622ccc3732a31163e3f8909e8b0f2a642f98a9e8b071b5c91292d1109610d4141457b9c7a02d22a3c0d506710c762a387ff0db24b4418e45758ade0b74254431d8866212c184861d0b520c7498744c789ee17cc2c4917d1f3e212c3af83130d510d1626383448adf48d407e81fd24ee17822a3cceb0a8d00a60148025004e47344d345698b1e269a277c4ef13751576671916b06bd15562cc884a8a9f33ac3ff8f57086604922a3c7ff024914f633088068a5b450426e45258c021274266438fa2aa0e3a236c3a119b9112e2bc846d089513c61f1851883bb05fc0ee44cd8cba1762216c42d099a1ff49c144cd885a241c604442d893a418c21644c5957a274c5538eaf06164614263884a837306e410843cf8a1e0f3a22bc28304fa0564262845723fd112e278852c885b4e0c5a54421889e233220ac6db02c5102e4258d9d17150f662b085151031010e2fa858920da3d647bc90c300850f5e2c48002879f0e3c40b43c788aa1884260948b0ac2190a1c1c68101da440a1bbd48b0c8500ee01d87ee86cf0c2c8c2880a86b7106c4254331952e2a9c55290c515310b5639d899a80370c1c00d427988fa0b2a0ecc31305b106c60d8860682ef14842c1410f86b629640828013241e043c04585af0baa30020b6c1a90c2224a20a6c03905aa4b220a3d3291cce2bc2020c6490cbe49d417e87ad03b210aa002c737008200140a3841502d9051e020826506c6108c42881a9182e051c18782d7029a497c136414d914e192413c92f080f701ec13f8f2f11da03c2002c2810009028e7a787ab1dda1a2a002c231084600141328177008200d4113814d13be192c051414d85ae22748a2830e81470d8c211800504ca05dc0a6874106620bfc4ef88431ec2028c5a88f3b0a460d060c986ec829b1d0417f8c17206205345a889390d1a4b0a0bbc04102ee1cda198c42304ca0104002873701860a040bbc00d02ed0af60ce83d8841b386c38d8719041a0cc2132c041057a099217ac60504890bae8f4888b08ea2232132c04102ee1cda0f1c1e304320992143c1e304320a1a172c92112e20bac03e80810d050b1e5cd871e857b0a0446c416d8dfe223a0b3c7e110b103ce8f48e3f10b2222a044c88b0fc21f7c71f834680ff2d4439540418e6e0d9c81784230e6e0d9c04483df008215742f58a8300fe300c543407f8e6e0d9c2118089008215742f58a83009601fc86681670a8e092c54989a706c606a430d91df02da3a0c3314041858e0b9403f90cd02ce151c39b836704962a4c02083b707be0d8c15e888f0c6621c440c8def01e50b1e03f90cd02ce151c020873706ce092c54983b9076e108c04483af134e08cc1b182bd0c7618cc4388a8703521084163855d0aaa1f843ef860301e62062163c04b0bd6186c97d91de812306a430d8090857b01fc86681670a8e010439b836704962a4c1dc83b708460f7c04489a7111e3564339854f22f222348f481590fa60b9c0438a870eaa15a203fc1670a8e010439b836704962a4c1dc842301120ebc4d3800506c60bfc8758a870be618cc061855d057a153c22a8621108a439403f42bd81121cdc1b3842304962a4c0b3854700820ebc1b182ff21d6001406182c70e820af417a8d91079e062c6b793fb1a22128c191ccaf09790b1e54383c11505)) (q (ReplayFast.packedGroup 6 0x2b9a0afc04d155d000e001800500b2057c544836b0a92061e1258aed160e12ec58d415f80b2000c002818706d6057c2a482ec82bf01640018005030e0dac2e583f500060164002818706d602340018059030e00141b585cb03120c64319815f0866046c93087450f4248943ae44338c662bbc2c4913a863318cc18c8e308313270c58485490dae25ac0c48aea87eb092c19f8b230dae15249978f6f15ee3a0c4478ed1240a0e568be875e8007000c54082810e6d000e1258059030e000c58d9311160e0c9e7c88ab7063b21a446f400380b2061c00181f90be62c2412586d70be6270c58882ed083a29b42a4900d0236465c2c392d90eb907e60fc801fa01a0c74a4d801f0cd90c764238849089907e612589db16462c4436b92d1240a07e42c1884b24aa19f40b992610866419431a812483f3092c182830303f22b04154c8811555000e1258059030e000c17685f30bd62c44085c9c3083a29b2001c24b00b2061c1ca949b0216000c08d900d003e212c18e9137091e237c62690830b3a0aa200fc8450dba007a18ec24b1ada15640b1c28111bd000e1ca810b00b2526c38884ad0bd6092c588932f1ede2bdc27b80031d0645f4090410b80b2526c0c384ad0046042c89b83f7083a0c72085d00d25a21704363801f8db6007c0b1810b0655008e125949b162229e49e292d11a520c9c7a6924b249a033436d8ebf09b2008c14e8162872b01641ca43ef84962b044c68aaa872b061c0fc913705a10c7667c8a6c85a3092c424884700521134588831d165107e612583031092211c226932f16222bdc0eac88f1d06131a0c3c24b15262a1c67c824b152618cc2f9850310ee2a243d0878b07ee49844d3880907822a0c89b8a8b240a1d7413e909500e5016602c82e903aa061c1b1800503f20c342f383010547229c0d490b51099061e0ea805904d2061c0fc83ef05d20c342f3830105161b5c16b88a70546348c1ca85bd075e1552151c3050606089c440834c83f307e402c818703aa09a414586d705d20a8c2cb884a8547061c02c826905160b5c69183950322134a0fcc0590d2d075602c8269030e0a2c36b82e905ae0a8c18683ef07ea0754002884b0b1213ec18041d584960a2c36b830f071207e42c6858b0c022e2c0e682d10df207543aa863b03191be631e85aa8c03092c18781f90b1648843d0879f25a2058a28ec3170df10fd636b82e91092102a151c18700b20a2c17482d704d20fd4002851d2716162415183008a3b0a2c125831706120c1c36b82e9061e1be4300861d0f421472300c24b02360c3a0c8c2ff072206421fac059030e0ba416b826907ea18023aac58d0c3a16aa300c24b0602162414586d7089a0c3a271c99d19b2372c164845a889b4b44425900d0236113202cc05915022b741258ae7136e1a743ab4189a40a465c425900922fa0c0c184845b0d52173a02cc05904ba06221fac65d191109761258b1b02d30134385405990121a740c3818902d20fd402c86d704f2310c27185c10bc617d408d900d18861b5c8cb875d25ca097454b44e3a5a2001424ac21b06d501664e58acd0bea115402c88450dba1b6c7bc9037201a058a1fac24b0d3a20244ed8ad50cce2c8c36b80598bea2e2c0e981cd0816208c21980591182256c9d2427980e209e41fa86d70236310c2e090090b12208c56243f595de272c566858908aa046c3108f790c76032c20584d907e909e61258f6f15aa199c59181f98dae102a0b4c187031205a413c8601030e4b44621900d0236107424a86d7230248148cb81c1024a1d74487843325ca083c4258c2508fa07e47d7888114c1125630d857f14e21d6402581f909c61254654803884f3092c591824b0dae276c2df860125a2465c13c884b0b1a10d432e908915564b942e842798496186c181825d155505a60c48601030e05a413c466da5a217020b4c61b0afe4b44621841d0cda1b5c2e085e902d229a2336c61b0afe29c40b4c759009605a402d4279831209e4300c36306d6214401c805709a509e6125818716461b5c57b8f6f0ac60624968884b263a45f41818601046609e40fc460184961b5c4ed8a79278a19b426f45c1a01a046c87281250866212c226c3090c3a367437c4189830e0622151c60104b90626140818883631be48ff82a3036106261258a8915162a4c902918127da269c1fb904511be2e2443a888d11161c6431e82a10899061e0c382e905ae062427d8005069a0c0c30285c10ede0e522e0c28104d20b5c0e984111e99097607e871283130a040c3841105d20b5c0c4841101f21af20c4c3010b12062412e834c83130c042c48ed1044e229c01c837b01520fac2e081888d2b092ca948ed11581061e125869d030e26dc5408add0eae2b9a20ec1d325a2403408d9183249a049430e841c8a9f092c58d8ad50cce4b4428ac24b14f24f148898f5d17163e246c190530a2a0a940b143b1a2fa1d6a0c3c28104961d541d885e30bea061c65e8ad5159614dc1fb86d9225e1dbc5324187849617a42f180712612158c5768f650f1644bc534804b030d0ec63aa87650a9e0fdc38787550eca0ec42a786050ede1a543b3454f8496153c594476f8e82168e12a8d870e25153e1258b1b13b6153a1d8c5a307ee1d543b789c7162a2bb42c481cb10ea0eec1de8e8302b204941d888de8edf168c3aa86950ece) (ReplayFast.packedGroup 6 0x3d63a0878107ee1fc481840cd84960bfc3a088a72062210c3e98b5101ea2d3456040bb914e1cfc01c857f200e4452011c191019a08cc1258a7b1512269c5498711004621cc43a815701fe2a1c31b8195106640ba02dc0bb07b6016a0cac1590a36242c18583df11d2450437982108323008c06c80ff84962a4c544887510e6269c001859501fd050e1ef91850a5903361258a891526000c2ca80cd1ab2050c0c4c24b15261e5443a89a7131a29f4863818905ce453c2a5888e8313092c4c68a7d218e2a4c1db823302ae1e544d388211032172c0eb8a7e8287033406c824b00061654549810b934e2a246ac879510ea03fe34e80b1050203fa066ca8f255a033406cc2311d1503361258a8f1526000c01188730c5e00e474080bf914e0dec0d48611216a1c740cf80128163055c37b927305420e02057c2f70025008e125813f1525007e00781948007092c001859f061d000e125800300464bfc1258003004602bc00f8b1b26222c1c5448b17162617cc0a1811b22f2092c58b8b1b10e6271c0ac80b1129649ac9308bc1229e5274164909d016f40540ed401f8006008c05780b7017e007c002824b06d6322c1fa83c1011a36e200fc24b016e007c2f98c8a817f092c00180af016e008c4ed8b11165a2c8c0f386d715aa50dc193800506d602346dc8f6f2892402442583090c3a1472011c24b00462b9c5408003015e01346fe8d8c8047000c05780231512092c58d8b071f2208c46c640238496000c05780b7004602fc002836b131a01346c640bf8046000c05780b7003e0bb409e85f30bd6042a011c003015e02dc011800506d626842e582b28047092c00180af016e4b4458885f3165a276c8a780bf00462aac1818e3f23d20a0c21a8615019a199a011c24b017e000c05780b7162217cc11184ad091e008c9f3886905a102fe1258003015e2c442f980b703220f5c10b40b784962a4c54380b7151d02be057824b031102be125869d000602bc06c80bf04ca271c58d8acb162e2c4c2fa8613186e046c0268da122f222340c6805d038205640bf88c512ee24f413c83e908e611d4a4e84bf09ae011a13cc88d02fe0204164871f090e1a0a132c0bf01b202bc0018279068a125413240bf8496000c06c80af0d3a12b405f8345138e2c6c58b8b13009a046c6d091790c262f040ac888b02fe24dc0b283e908e611d4043871f102e081c1724165810242741e740bf8496000c06c80af000a0dac30d81a9011a0ab45eb804b06ca36e407480c70b1217a41ff85a908fa111c26d85730af2004c05f806f02ca24d21a2c24b18860c9c00f804d0bd253346dc88810d720c0c08d900d083a4b948a0826b163e1e548bc81590c06059c40943278496310c7ad8b2d164642944468c2911161b5ca1b920502fe14ec22b83451eae1d7a06cc0d904ba02ba09fc28107ed036606c80af00060c9c132836b131a2684159804d19ea32ac09f42b3849601c456a8667165a3dbc1598f79081640243cb879908290c9e00180d9015e045c00f804d04a308c42a0411784960a0408b4223867e085c111801f009a22042a042238496000c968811715aa199c11185f50a29085e1258003005201c400f8ad50cce2cb42a78f6f15ee0fbc2d4840b1d0645f486380cb0991036612580af000606bc06c8b1b162e0944550811b04962c6c4e38da122f247a40ac8087042d09462568711067e09442f4903484a3092c58b8b1b138e12b434e804d0236368455b898d14de07e410bc52515d907e62c48e83071e3b1c1d841af800a172c1b540d98a4a0362066c24b095a276c5968aab060617ac4258a79278a28b482989111a524934066882681b3092c0d785e90006158c06c8d590b420a0498341af815e14940c8c003095a1c440c8801f049613bc5968af715563a0c3034191803e092c0018b2d1ede06bc59485cb1f9502be12580031d122a4c4d38a89151e1e540c88a7f08aa356431d863d1006331c8ac8f7310ea1b7436d82a1056a0564092851b0466124c48990c7109e02bc05682771506440c93d8473074d064612584ad15122a4c0018a8f0f2a269c34e8d590c7618f46df819114f6149454185e923d221d41c18e83076209f414e895b23d506461258a931512000c54787951b7e06442f48f971505064612589a7152606bc546842d15063a0c8be866304a101660fc82e88007000c02c821705d1030e2e581910185085e125830f03f30e4c0c3c63302c5000e1258189049601640fc800500062c6c544804d030e220455b400380b207e40028003027a0c9c1b58217255a0fd609e82790236013462183170c660c6489d882311022ab218bc8811569085e0fc8059000604f4002832706d64ab41258b230dae2b5458889db1f46073418b821710950c9e1258a93134e2a1c53f863308aa18848e49261108a2a3471c90e50b5621dc3d0850302a6146c3ae823717522a2a0fcc24b00b207e458d9311160e0c9c54441f980b2000c09e83f503f20164001813d07ea007c1258059000604f41fa8b110a9e10cc5558e3f07ae11363218ba287af092c5888e3f13b64cbc1eb8af68867092c4d08ba9131a3dbc34a43f584962a4c4d38a8714fe18cc67c84550c4249841fb87a10f3e21dc42288490b1a162c5c585ab0a06054c3ae815909262a2c1418a5f22822ea453d40038496000c0c4ca810d76))) (q (q (ReplayFast.packedGroup 6 0xb4118824b1646025c4249255240a1b5c8cb8b11158238f4116808311ee246c05d8aab288e23a47848dcb0183082c06740bb84962c8c36b9197240a2c4471e822d012e16fc1198595067e164c75d82ca815f092c591919704fe2ecc12d895916524ecc0a8409784962c8c36b8ed110962b041818aab06f2496c0fe90a510d24eca016c24b16222bdc6de90a88053092c00d8b230012481436b8a9313b64f14a898237270a3fac289809710920c1c18480290496276c57b8015005a45f422d4009850200241fb801b1b821a740018595015e21cc6218b8924e623f443a40af8012006c001859513962a2c58e869d0d81008e2fc84cc8013092c00d8b230dae2a4c01182330d3a4814140824b1646465c4ed93b316520dbc445888d02fe11cc4a98519232e09fc5d980090365008e140802280f3229c3fa8839107615dc057406790920c4c8be845b04b60a0c4ac82d909ce10f2011c02300361a74001859500ce0fdc6e0912f13461b04539406787ee006c5458a8d14be4114852888b00ce081410091ff13e221d45bc888d073a09d202dcc890072053488a8d0d0f5a0bf4a1940238496006c59186d714f22a4c34e9513240a465c02d8023165a20347ad8bc11a6e100c445402384961da45918a79278a2ed42898a9310120bec12589db00463ca42eb405b84962c8c36b9197240a276c9d9836f11162234842817f0366146201bc60d0e7e15fc01c80bb222a0adc158884116a2068401b402387663d0a00dc023018605a400180230036030c060805b046616543ca8d59009a094c6d08875077a01e407a8d3902ba07040ac8aad124626341778a9710321a8407940f59b421e5411992f3104226348778819153e1f843ef82ef25ca17f203cc79510ea0ef46d082330b2a12b43a38079002a03d469c81c1031a05640928923128a0bbc6fa88191026073435087d302ce223c0798c1f02f62a6c34d85cc81eb1e54058882115d621148778819229a45f43f083c880b70a0434e80c10186006c40480230006165402d89c71ece092c404935710e620442868da111ea4e9a02dc24b10124d5c1198d59009a094c6d093a7016223d436088470a1a43bc40c805b0fc21f7c17791850bf9030600d8809004628b438580f701ea008c00d80c31b42202451680030b2a1e546ac80c1227221d447a83bd031a05644a280ff042e17dc66f81670cfa132a07fc0c1000616542568df510d233f207bc24b01ea008c00d80c31b422024001859526ae550c46f82531c8a18dc0c6805d128a256407b8b1509c21c8a07bd14f1c8a3684325855d03a6090c6fa8b610aca17dc33e8bf081eb030c00d80230d3a0a041258da11012000c2ca9357274e237c12983bd11ea2084288881108ee3d9a066c24b1d8e276c4408aab060646144ec8c3f0506054c0ac809720b9030e00d80ab8502092c58d880916524d4c5ac835f19ca399c16285390a0a05fc4de40a39562263454d405b95762634552402187be25ec447401b8496008c001802100362c6c58b874105fe016c05581c301461c3a055c24b162e016c58392ad15422c6c4e38aed2626005409f88751bce0eec4398c030c6e0a6a02dc24b163603d4387401b8042008c07f810100b6000c3a082ff0036070c05180c3000616fc95687410b2a403469c8e4501ee0c0c71f81c52936049413e867b11161f4c44a8d890156136442594ff11b5030e11892f280374ab402d80030b2a00542b4900d027e21d41de80cd1a72030c0e38a9b00362a5a0e3ce3f038a0d52066c05b002a013409f887510e6403495685690e22000c2ca8a9f15d623d40e2851101862b2436080b122f62c2c422847d1362033207fc24b0042008c02d8b2d01fe4ab45558b11049638fc22640ff84964ab4555932f1d0a2e8a02dc0ff00b6040602686c481ff016c07a86a481ef08c4aaa40cda27245f45ff84dd05061d7c7df841a80b7092c0018647165a1d04956805b155603343c081c525ca03fc32e85f901ed03fe1258ad515560c0c4ed82330e222bdc2f780ff03fa481c37d8211038e242c4878d8306560b64041867f201503fe1258aab02020d2a010c02300420972030c2811649008607f8237004600840f38003027e21cc31782230dfa1bdc223884700c1088e1188cfc842f53bc6fa41e7849608dc01193c503ce544c140952883cf092c56089db05022ca43c680970053092c18182a8804303fc01187110006165400a81e7201a04fc439887502ae008401480c111ea049400d898514d2074c9da824304520d52060cd39230629b200dc87510e6055c80688f5024a063433b906d0036030437b855b065503066828c03059a073434d80c122fa12e2010c01510ea21cc0ab900d0052008453481d32306251c6fa402190ea21cc0ab900d00421bf47ae86f5039a0c6c53688450db634e46018d0522fa1ac416684b88043055c28888f5031a19dc4a28b850041079e12580ff002a08dc0118711278a2bdc997888b09ee223c0f39513108a1b648be8bff0075079e12589db05022ca43c687e7012e2124181839481ff008c07f919a8323197487140ff8006191c2ca803901fe04fc439900d00521a740c8887511ea114c140847683231b0416940ff8496191c01c8e81278a092c4538647035202fc871871d155619cc33489d91d0a004c1d784051581028e3c080a307ed) (ReplayFast.packedGroup 6 0xa0411880b9281a29f205cc04d15722ab4558933b18ba2aea04ed1452676027203cc2ff0c8e0de40d488a70e3a343421440358f4e01e2003c007050200d435b82310811001e0038e9d150e01344b7400781720c74003813904021cd410a91091c7a098435f858484c3190c9288246827302e40038201063a226c39a861f255a0a04137824702721614639821584624aaa09ccc8310f212a40098139097a08c410a8a35255502e611880b8834b2b841e08af0817306941528237063a001c74589af06520e5405c8e6f01490696118831d000e0a941948237064a142439a880914c63a2c4d78aad1c8a02e455d81a507960564490838f29622ac47878261111e13dc0fe817302f6423c72486aa871f1cd405283570d1204143378deb0bb63cb400785af01890ca606489f51ed90c9628482c3846214d2152c007063a0a0411882c314fa425492882a4858718ac92880b8854b15a405c8a7d14f62a3471e8b4d005e069423040b9809a2a5404f8aba800f02e411b8007030508061188200800f02e411b8007156a21a41614007817208dc0038201029a3b3491288690651001e00380b9046e0e3c18e86eb101208c42f9863310ee33e4152850324c22fa411b8a6310a629f42038e451156144c8fc85a50b562114192899f068d0e3e56f8aaf14ce101c70040b9800e02e4174823107261adc31983d482bf057c88440b9846202e41c74395955e4aac1e08ab0871f2a1c74e82f1809a2ad205cc007050202e44d38a8120f62a2c53e8a8d0c6617cc67c82f1005e1e4433d909506bf0f346e540b9846602e4026814d02d2079c36f8e3d1abe2d3405740b9a53a4aac2b389af15722aec930809f04c219ec0ee4007800e0b5c145839306be02e418088691b7a0d8205cc35f05160e4c1c486b711020d344348361244a38fc1938e45034a02e204fce45013d0d7e1af839286cb36f42f2435f844e0a2c1408361001a385c5a683be85872c24585840714d9001e003823705850ca60b48da303b90b0e1188296813f0f2c0d2809f02490a5e5318ab90183101c96e403d829a083c70b8168800f001c543803d150634141409044807b001c5458a8720f60a5c53d803d14fe48940428e3f0106096c116891b12b223dc060839905022a3482286df19b226740d2848109ca33743ba87930585030653d8a8b20f629f4685940d07be23a478487691dbe030201ec03d06390a5e543907b041b269c4408a7d212a489471e8d5f0506412c059c02f034a0562003c2ff063a1d341af814d000e083c00a8e17111605a43e987a71f0620f484884470aae03fc17d84b6800f0d7c0a68e9d17b20c741b2824706060e3c1ef81c707ce0f9401e80ff10d205a40f386df0d221c6c425820d0106096c00380b31236256466e8329052e0b0a1c7cdcb07030a040b4436586ca11a423784c286cb1d341b2436f84de0dba1b2c5ff06c90d7e1af8231009a0a046e389af15722ad454a8abb2676222c9128e3b034a19f419380b98796049201ed047007a1f2405c836f8c9e01ba1afc23106bd0d9673d93d286bf0cfc0268ab9156a489496e81dd9b96385c0ee8cd886970fac0d4816d06f628720c8c64703210d160c18e85046e4ab41a6432d8462025a193c4d123ce09f204fce3f013e222c446867b07550c76004828101f208c400484090d6d092e1258458857f092c15f431b849619e2187c24b1e2104a612581288613092c70a43078496259a17dc24b19610b96125912280ef092c03b42d384962d62031c24b00c50b46125884e859b092c9bf42cb84963d6a162c24b24390ade12592088567092c70342b18496199a156c24b1edd0aa61258db88543092ca94427984964ae213ac24b185109961258d8c84bb092caa2424384965442114c24b25fd088e1258c8a8443092c2b142178496420a108c24b27b1083e125932e8403092c9c241e784964eca0e9c24b27c107361258558838f092ca2341c38496188a0dac24b27cd06ce12592f0831b092c85c416984962ca20a8c24b065905361258b2281ff092c56a40f7849619c207ac24b0f9d030e1258b1a8177092c3e3409784960b5c136830e8053191c45381908013092c0048b1b02d22a22004c24b003600a474480091646013411894cc8013092c00480290036481436b91971d12322c05d8625165a222c4468c290cfa09f412d891f129e025c1cc875f060634dc4258fe521bd025e1258009003600a436b9197240a322c00185951d1202ec312888b0cfa08b433b871b111a4e14a668233012e0f7c24540bb8496310c645804d201a3914a66826b0cfa0342014c0290176030c02686d7242e006c6218009000616548c09197240a03d4722826b031a088433e81731c7e23945d9894d111e385c0bd80f70b7e03fc0a692dd0b2621a410783f7184a47fc21c848d095e17dc355414d90924efc69440ff8006002400d8c430dae485c8c0919701ea3914135867d02e6223c0bd80f71096223c1ee82311fbe342a07bce171012005435581b51bd243ea07ac04d0b2a1b044cc8ab481e71b5c8cb9181150e485c02983ad1506379c135805d02e60df44b091d68187002454380bb0036310c01480c3212a18e418e8a7c81872a1c36b921704d619f471e888b14fa21a482240bb8052006c024ca8b009a15b2016c5f7009100a612580090036000c5498b230052)) (q (ReplayFast.packedGroup 6 0x30c82b830f0d16083a02dc007063a0a044a0805b110200f4985932b26520004a70405b867e08cc0038037029a05a495590570dbe2f041f083e3015d015e9ca888b265605fc99481ad0cb22bac0e48055890e228201bc233000e00dc0268abd156a2ae45568bc10cb230da01bc753072e02340764007800e001402d80550582229c1b180790352000c85a80370c2205b4740812d033e03845a8801300de15dc17e85170daa015c875405580be001c02d800506c6020439a8055044e02a493f8b970fee51d425091aa80ab017c003805b000a4ab402a82d68103017c003805b000a0e4c19f8003077e0d1202fc00700b60014956836b01b1016e02f805b06020204145830d090e0a044ce8360810303cc040805f00b60c0414582d7030a0ba42c48097044e00d41b086df1da1025e04b80f2810303cc453805b05ae1adc003800500060d2c136405b822a41ec02f8a831516269c079869d000e001419f8809020a0abc02d808106b62a042f48fb51f5208c48be8a7d1abe0a0c47981490ce6322453f848723ea135427e81590d5205d411d83b706264fd41d24149822a2a2c079805f1116370c01a90448103001c4538005067e061453f81490101016e07988a70006016c0a4c673036d016e08a80031516001c079805f1506001419f808114fe016c822888a810317bc040405b914e016a08ac0f3000e0dac082c8a705fe001c0028c170b7a06a468681150aee1d3400186112aba1b5402b939281e7017c079828b06020d941c940f380be04145458a83150e403c00a8007000a0cfc079808114fd03ce40480f315122a1c24c8a8320f60f0454040f3a0f6269c079413b95d62c245648b0b1f3a3172082c05f050200f4140823100be0414097c04d15710416026943881db0134069c3951569032e00a820f0b0a053404080fe8127005455894b1155a02061be837e80bf017c003800506c60a8a02fc05f000e00141b18281001a2f84446405f8126001c002836301fa220404080cb00be3a2a065c007000a220407e808101260d8c1b5805f92560bfc3a680fd095217847928d0d0aa2127c2a1883d0f9204ec02f40938126000a05cd0951c7a09aa049c007000a03f4777888109520206002869f03be0dac53e407d963a273c5788aa5159e189c53940798582229c0d4837b216a01e404980a880f31cd45a880130e5a46ac2bb8225094220e4a3a87c901a60552014ca95009a29ea00fd2e91559002e43988770772357c27a40078462001c1138079000f08c401480070016007c53e831d01722a34541907b134e0c74082812f00e22a041ad802f03963a0c7d4917d0eb60f347a9400b8052002c003401f863a1cd430285a2801701f418e801f0b0a02e49558081221204bc07f8221055a0c140b48bd90d3a002c76689891da23d5c79486e7232a0524317853308a205042d4824701963c2447482d901da080c1414149a2ae346c22886e482830dec0d488a70e3a1a32005d2ab063a02e40b4858517b2229c3758233255a16f412381c7075e050418289891e0235241d1800b052a40a2097c57f114e322401c86690c9a197c5a8866481030c743238509114e1cd40d490e3025e388c91c871d0cd23d8c25381bf1bad01f60a4801f063a02e4026815f09de046c55d9367156207441e585e9024a0ec403e80810fd20c9c446888b152a0f7433982c1114e1cd464481a906f64b24787842505fa4b9c20b88311ec5052618e81058c8e229c39a90e3025e1ca200fc149003e4aaa052c65f0979007e18e801f048e3c240748716803f1cd4641865d058202946868689034204146f5801e82930c7434e85250cba1cd4453819102be052464185bf009a07441e5811b0c561504556812502b23fdc54a92e5064e0714268880b1822222c1ee8473182e12dc22382f5196e3cb20dbc64721c5052618e80b902d2013455d40b98e6a03243d38f1d03d900a61188028812f229c64481a900721984334865f0b22004a014c029012d02765a691851c82202a014c029000e02740a48071063a02e483d814d221203fc2c282ad25560bec85d8f57017e27b48ca868125562f646af820105063b347948158817301c434e88090172269c5408a8b14fa2a0c1ad8a7f1f52357c0e584871f6a45f46b8822d0506096c1d881b711ee25841db81750ad621d425b8299089207641d4414985c2001a01ac8a70e9615fc3d380350292068433482fd05490b8618e88a70afe322401c86730c9a197c44587c90fa6145a152c65f0da102762df80070d3a0c741408139013a2a2c53e8a7f208a2a340e9c6df0e321214152409d863a001c09c8281013a05340f381690dbe1c6c0fe82e11d02157c0e942e1914e19743a682ff035218141c886cf2a66197a152c88b111a357c278409d85020274130c04d1572298c2038aba813b001c453831d05fe09843c087c9034e0272130c2ff063a1d3400388a7238a499c1708c168273229c32e839f027219343e442018f4e229c3a682ff238a00d43e981a1111a0f740e38379085104e6453865d073e1cf40a440bf829a03fc2c281e718ba05a2014c2310052025a03cc6b7009a0b5a014c31d000e00a40c28079029a0bec4ce838080f3001c0148647063a061403c8e81046204e44d38a8b150629fc52f8627017e29ea09cc18501730a0405c4079800e00a418e818500f2) (q (ReplayFast.packedGroup 6 0x14d42b284cb1d8e19f404640278012009c4d08004804f002400d8855004e2a1c53d8007151e08cc2df87110bd629fc2fb85651c7e453c8f4827d04fe23044a68047092102366d08e4500ab453c141909702b10126aa78b0c804f002400d8855009a009c01285eb046600b497281c522163684024805512dd02066d0808080ab453c1aa8347023d01262f582c2805b2a7c54b85650ea20a7c0de40278012006c42a8025009a001c5868aa7005a2af2004c08d0732001c013905720f601241b58ecd029a2f6400482cb111619cc05b8585229a099c0ee8054816f18144408247040e0b1c905408d800e009c02481b480ab21a40b440498462009c9558055009216140039057029a00240468097838e2f02046c233067e098c01b80fe80ab009c0248585029a030c36b907b060a001c165884b04ea170c44540498012001c0139057029a086c7a38246804f009c024403786fa357c0e44027804e025c0424027846200dc04280050012001c00087d9004e023487d8c370d0219fc1b5833f009a098c4468aad00aa1d7a046c04d0ee1009e0468004804b00940138c66810345e404d8167010100de1188036813736848bc811b02b100de01b80851516025e000904a806f02140048097006e01343158ab914c62ac404d8a950fb2099a04dc69d067e02da01bc233012e0214004869d017a04bc6858037016e38ec6d0862b1f6a461404d87d923d20f2428740bd8d3a0cfc09780b7809a36843158ab1229a1f645e0888b0d021d7c84e82c90e361c7c42384871c760f3a04bc0970502098204dc7d923d2020204bc2330b7e0214004869d011a04bc01bcd0b000e38ec0268da10c562a548f494c125ca1f6401b408d89f60022042c00702022a3a03cc60d096101d634083e3111d017611881b4806f02043cd828c805b027c6374029800e466a004c029005a00dc123907b06d600247668007029a415c9b28169214e0c0c103834f01d207dc0bd8e9d17b20b2c91291e91116386c69b871f050619cc10786e108fa0b642ef80ad0c1230fc1558ed6806f00a4003802d059606d44458881041d00b60148037000e08dc01689c31da62c245868a9f14da4d744458bc104ce05fc1f2850a805b001c01689a71f5a2a2c53d8a8f14be34144458bc1040e19f433d83e504fe0a0c4a68fb9013601d40ed81590aca18e43ee8876805b108c01680790fb2341402e4079954629c418191e91c76246471f914f212e278202ec7d91782222c33e867b1c8a368404d80750ad20d5402e909d0592253c05b40758cf619f43ec85f70d46355c14f827f0ebe081c4a681da805b108c0038b1f13a62a9c53a8303040e07dc48c8e3b07ce0f9438a827f068e0a0c16788c502b20924016811e8097013455e40378052001c11b803706d62a2c5478a7d1102109a01bc007005208dc19f8037150e270c7698b09161a0c5c536888b17822bac340867f0ebe3b1c10290251b42122438f84b309be38ec0b24037800e00dc440804b2719016e00391dd265211e2025c0071102005472280290096368402d932b01a1016e8a787d9186e341404d867d137629a41aa805d1d8e08144a7856503b5012e0038084806f001c01494d110a61f645e08d0507ba3f7c9f24029806e00140048233000e00a40258bd9059641ec74e814d20ae01e41238bc101fe0c0c1f383e511161d4c33d813105060a7c70d8dfd0d421a8c7be824f0dc20b62025c03700520e640038005001208cc02589a71f5a2a1c5458a8f1a0a222c02d8bc11506026c14f86590aae1a8453f82f910e621dc30484b1088e133c0a985ab1501012e01b8029000e054400283910466012c4e18ed316122c3454f8bc106060f941ee8e3b1b42020428080750a1d02060ac860305d6205a025c0370052001402d85691c8a012c0468dfd078233e4319808115361e6c9308da123d20d52046c037000e00a4025800500b615a4004823307da0234042d32901a1012e002805b0ad208cc025808d010202146fe408d9c8a36848a7808d154647a471f8347023e2782046c7d9178230dc04d865905362a5a042c005001216540038e450ad21bac58f8ad1154e48941818e3f010a09fc13e8347118a2514023808d023e0d5422e83bb0d4221da046c47908be18bc1dd8fd48097001402d8e450ad200243a9804b0c1212c415e8dfd0c6621dc93083bb010245e41aa883505761ab400985570ec50206002863310ee0eec281926119f239142b480090dd6001c58f8aa7013e021405e88aa80b7002411980070bc617cc2fb8dfd09622b3456887d91782222c351829e8053001c02d802900bf071c162814c80b7001c5458a7b151e3d1c53e4029800e00a47698f1a8053342c003800500b600a4026856915722af43ec8bc11c76026c6d0829a80b7001c00280090bc617cc2fb805b09620134556405b8b0e159c8198b4c806f001c0408037150e2a2c547820d084d00de0408007067e08cc02f80370732220402d89c31da62bac5848b0d186e015c340867f095a0fb46d093951bfa1d7c08d816480b7020401b888100be016c003833f0466023402b88692851023600a84ad07da37f418c8633000e0f0457989bb15de21dc127832124610206003823300f203fc046820f061d01e60a6800720ae3a7415b82c5053e0c3a01bc03700bf001c02f804d04624b6a02fc0070446) (ReplayFast.packedGroup 6 0xc1b98ab7005737e496e4029862a000a013ce670701009658587851619007e27494e6803719243d8844a80130c041c486b7000f01d48a686628007000c19640058502169a001c009000e000c83d9057003600141b592510155006e003800300ba002400d8003000e415c83d871124a2091c181801f0b0a00948848d6d07063a0c8f48083121e06e410a402580120234013401f80060024013801b000e415c928824723d241ec97285bf0d3a202c11881c68007007c002804900962a0c0158029004a000a014c007000a0d8c013800900a600a40484053804e1654003810b151d013633085731c8d00ae5418009009a000c54080e7167a00ac23e91da809b002492885950012001c5478a8903123562025c01f000a01240038027001206bc1b5898d035202240258281000e01349d38ab715760c7c6bb40298c2206a41e282a6803f014c004801b0092001c00f89a7151e2a0c8a6802514f647a46f2827d00522a04357902e8053001c00f8a8f00922a0c029914d0012006c0128a7b1bca47a4141891511e6009c30886470b6e48e407081ab09fe0a4c1188a7b000e2a3c6858a7d07be3d240678f08804b001c547914d134e009c004837b046229f403a866301222a0200fc0530092001c516809b005202146d08025013e47a4885801f00e208c400393e527524d9c1d8401f800e027c88591e925ca00946d08a2d004e184432385b70b66031c2238c3f0462001c9f28a63155a007c8a6828302b21e6c2b0921f1031027e0038a2d0e61021601380530012012434e8231000e02149f2402980a600a204dc00700a628b4004801b0092009c34e833f06f608c4a6893e514c626bc6d08085155a007c04893a926ce026c08d917d11d6059c1d8888d213a355c1648249096a12cc2d485cf015a03ba048c00729a2191c91c822505020d6468194ce810b001ca688a2d14c636844d7801b095a14249d485e9023607e2029c00700a62a3c00480490036009c0d48091011229ec54191e9229a379411688f704fe2ecc1198235205d014e02480850012006c01381a901220224119808d009a15a41188052811b024432382d52471022639d8007131a087c85b80e7167a3c5c7828c0d087e2f3c00982e5036624d2042c007020102067d483b08093001c013800900920d8c002808106d6220401682d114f90206004802710aa000c02dc19b0d4d014e54a8aaf25ca47a488580808093009c30280490012006c2df84cd0e26128c252946d048a016c0298a5f14f616e481740538092001c01380090a4a006c30284cd09461c4ca3684a5048a016c01281a900a60aec0748085145a0224398823125ca482c5568a632752026c0b3828311160bac3228239102d02260d4852500a6094202dc3910e760bcc0f140538cba18143238f2302ee1b32024c0090036009c016c8551059009e004802d000a006c0138247000e415c74e907b009216141078de5229e47a413f894d00a603fc06e88f90111014e2c28711095a142488482bf20325532024c5bf000e00240168005004e091c82b8e9d20f61c4402480ff0bee0adc8a791e91c7e09fc462894d0922011c74e8e3f229e47a413f88ed050616fc02991090c86016c7be814f01e2243202dd2ab229e2f642178631039e0332029c5ff00420852024cbfd003500b60138e9d000e415c01680ff056e00248a78d570092161410788f9180603740b883468093001c4d08881036900b6013907b001206bc00480271d3a006c7cb85090e72161435f9108804f009c0248053000e2a3c54389a7005a0d8c02d8a7f1a86037444786370c72065c0b888350f3a092a02dc02700922a0c543802d000a001c0048d051f56172c4348e8a809300b4002800906d626341788009005a00141b5898d035e009c00a80a3009a02a2016c027002a001c004801b005a269c5438a8f00a62a0c6f384f707822a042848a7f01ba05cc02a879d10ea0a74674402d804e00540038009003600b404f802500922c3454f8a6d15d6368418191e925ca442c8a6822d0506239c04d815915b61e6c28488731592144428683d9098208fc11c832b2432482a024c0250036016c2848049011a02f202dc01500b6023405bca9b07822a6204fc04d12de001c0048151004e006c00a802d013e01340518231015326bc06840a3800e07ec02d409f86f6142439c80ed07d630840549269172e51d4117846302260444abb8f12805b009c003804d0012006c11980b7014600940168b0d153e2b245758da1060647a4972914d1c76020c141892302b20bbc3cd8288805b009c004801b009a028c01280b70466027c046802c81a30054a5884cb1559027e0138015000e002400d804d01460094553805b157a4ca45798de5013e19ac0538b250c5e0a1c91340a3867e263485b80a31a0e2ad205bc027000e002400d85090b9603b46fe8025016e2c3454f8aeb013647a404340b7804e0054004801b0b96009428480ed1bfa013402d83c10c66026c8a780a324c23df42e84027804e08dc05b800506d64c1205bc027046e02dc817408da3d24b9404640b7804e08dc004801b016e00945fe8049017a47a4972808d12dd02f654f8a61152e15943a881bd1d8e05fc0464049800e2c34553804914ea391418189191c7e45041aa8637023e140c1a340b7800e0024440831729a2298c4d78f97155a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c47518b8724ea0bf415c827b020e15dc00986691d19041e45385170a7a1b2a081c10101e61f240818105800611c423487030135040e00186470e1a16ec4c8808b0afa13b438041018006191c0d383d301ca05ac2dd91d50c2d03ce760800281e322345a683cd005e2a92027c0030122002c01185fb00e6013ca6587e301de0a0403e40ef80060064005c0030046002c453803301d21f24255864926f619cc33086691116343400987d305ee0b7c16d82e281d3000c453837100d6069c32686750e3a3432005c023012201cc07080e7050203a4277813b078218cc0d2800b15dd03b60018371287a1acc3e484ab0e0e119c2d640e995ae2b6ca108d0481cf000c1b8874b0d09038600183711d5212ac06ec47101b7193c90840d7876e049445580b3871a1a3a057cadf283a35aa048c5bf00e602bc34e809d016613ec0488aa70002035a059c0730b7e02bc34e809d004604e427d8091152e02cc06bc281154902ce3f181d2815f01cc05780b30006006414080a28173000c1b8806907a60584a278f3c8167000c97a83dd050240b2057c0af00e6008c40480b90166272c5848adf28c62a8c84a8e3d19f219ec1858b4d228209f446a803a8167000c057802300e602e42fd85bf0502357c36490951c7a489414180b5135602cc55240d1800649d479f40b9800602e42fd80cf003b1eec001806b05ba309c11580651cde12a4275870d003a353419140cf800649d47b584aa8173000c2fd874b06e902be04280228153000c1b88ea9287a12ac08191bf0c9e3f7427685d51df1028e8dc902c807b000c1c281ef06724da44fb864f2662043a01ac003155e2ac42f48fa9072a2ad44d78ab90bf600f45318293080e197c55d8035155a53543138673152a00cc9bd407380462ae40398abd00024b7204dc08b27d1021600183870bfe39fa039c0030bf60a5a01ec029000626bc28d887515721bac40485fb1156101c531402b861625f442540238056030c0a686d7004616149558bd9007a4424156822100cf212c86186d7263a0c4c8be92b71abe138c2108066807b000c011802b02660a0401e402b8006008c015807316262adc55088bd06160f7c0fb8bc114de2c5c17f88a726c249d474286490afa19cc9bd4073810a00ac011807313962ae45518aef15be0e0c18583df078235b407586d90a5901ce042802b00461b5c6219217240a465c039869d0136022403a875d07721dec43b80a31531026e5588a95019a4d9c55783830cad01ce90286d7242e310c011807301720202042c00302660212044c09d1535021601580230112532c011804f10662ee43f1828101722c2a015c02300562c4c55b8aed138e021456e85e90b121dec6af83b1005e026a042c003005604cc042409b85022c52042c02315da2c1c6828281266d00ae015800306e237e4838402b988600ac36b92170172460404d408195d60bb456d896b010100ae00183710055008e01180850b7e4aac05782470d3a0272011c0850b7e02a434e8023156e2a8404ec3df06160272011c0a90d3a02142df802301232ae455183df0616518c8a08c07019d008e054869d010a008c2df86d71fae4604902919701ae036404884c507be1b0a048c69d18864604068809081b32a64a0e836681af00a436b9217188602a401192db155e034443988750c7a146a068c3f70006197445381a9070e181402086ce819b000c00c85408153000c014808500461bb40548b13160e2adc4e38aa128fe2b749888d5f1c7e1dfc91287e301ae21da054c0850046033455c8b0915462b7c4198633212a38fc69c8503061602a2066c085004616fc36b8bb9240a485c8cb807301722a7c6a0830b019d021627d808481831e041fb87f5107d026e09f80918dae485c439887523fe0ee447a844f024a36fc06d4085810a4aac0a6809b0185021601180852622058a042cc43004601cc0428833012202e41408f9c810b2c240c38ade80e700a496d8ab9155e2ad494e8ab70ace20249028cf9244a21dc6d7807324c209f2011c085019a008c0a692ab1d9a030412381c7247903062fc86470b6e03042d940cd810a008c0a680c30dae4aac34e85bf1abe465c066824706163a14067d1850a31033600185f9020e02ae0559056804702142fc86470b6e16cc01180c10bf2191c2d9844705020fdc6e094450dea5192060c65d090613340ad84bd0502362c2758442804702142fc86470b66197496d88a71382008c8ba8c40810b16fc04280af013e030462180cd162629bca5a8aa0819b20cc0638b091546518c69c90951c7a0c2c8a0867b0665031e41980b914da52d454f40c18006310c55c8a9514c62ad455b904d1c7e48943ae863910ee02f61d79202815f4aac74e8247038e15ec44640ad8c9e084a054d14113c1028e0a58dec813f000c07192d304de193c2cd4089957226bc54a8ab5156e1b5c90b91971c7e1d7431c8162810b02140a680c31d3a1b5c902808900b9026e048828103cd0246852888d011f07f4046c3dd086102269558e3d067e08cc14080ae810b012402e404b80960a5a02ec00304561d82025c00318860dc414083f71b82237c025887516262c1c58a83b9076e465c31b835e80a7030453140498092000c6218373011e140414083f71b82012c43a8b13162a0ee41db919706bd012e0018df9163a2c2c90b80b88093) (ReplayFast.packedGroup 6 0x59c5d988f3122a08d408a81f280db1f5c6728e671d4a337c6f783e31386198a012c0c9004200940368873253a47743058f490502085a036c02501920a047aa93df282631cc71e80b4804b000c02680c9008a002c010813d02a202e414084ab0a020094439887517e64a7467d91dd0fae33947338cdf1bde270c1c6402580060dc434680951cde054405c84ab00da508c140802527be4f0c71e83af10e2029c8e383351e7a19dc0f48109023a0c6c94b85dc8043000c09980208137000c2dd85b70e062e1a045c79b0f222c92010c00301160324022800b004221cc43a83af0c5e041400181350a5211a4382809a826b4844001408b80060324022800b004221cc43a83af0c5e04d4045810583d222e2045c003020a4842010c0030f020a0409a808b03d254c423893e9170e4e047aa8e91282619dc18d802127bd022e0018781020a1c340f881371eaa3a4433b831b01160dbc2dd408b8006022c4c884ed137104de00181510172036c255413580061c2438381f1020711c446440c9808a013400580c90206000c05b87c907a61cd4080865f01ca3a0405941038192040c09b887282070134064800b008a1cd404487810e0e03b40838447038602b401787930f22040c43b813507be3c245a68e850772301c3f4817d066504d60148aaf026a2ac2081c08902064a7205bc7350e0e4fec05b4137808a0134005929d01da182c47489fd1699041e00180ed0e6a1c1c9fd8ff501ca320c39085c70be23c9c10441038f021cd438393fb016e2fcc43880ed0c160f7c5a6830b17290046001837119060d5c00840ed80060dc40728e810e6a03b43468c83073502de39a87070202229c3938669034202dc732806e81cb000c39a838a8193002c02280bd8006226c93a8735020201bc072922e81131cd408080c908fe163a022c045050202f402680810d3a4e9c00d83b707ee094c439862f02ae0ebc0058711026e01c409c82410206041c0a1895727324314044414380060dc43468e6f0a9a198425e815b066d04e6001823301d62d34446812f07ba4a62075c02907ee3d9ca1a94ed206e03aa09bc69d0b7e027427d812e8263000c1b8835d17aa17841f98f92825f0cc49cc4123a18e0b9a058c3f7162a2c94567815d1615011605e804d050204bc00d83f710ea0ebc00580450c5e3a0405880b38006229c1c381bb03520bdc17e871d084a004c0c7866902464dec06f933c81630fdc43a83b70772094c9888cfb042e1b6466380b124e61a4471e80b3024904be00587411c0a000c0058385046602f414083f7009a1c4400d8875075e0ee41db885100520fdc43a825310e6085c305931119f63a1c2298194825b0ebc9018002823736b400140bd80060a041fb80bd10e9006e1fb825311be21d40ab8abb156e1b64939801a822b07fc13b41139776094a088c7f10e820bfc81887ab107a3bb47a7410f99ea00a4439887502ae2af45568aaf156e45e4075c455056902260448075021e45343318add15320c2c075410f81762a9a027c003070e18140d49101009d02ee1858142812f3c24553404d8006013404b800b0502006400180bb0e721e041b88b970486490c43a83af04b1041e1db8157020e042e3eb8ce51cce0e74206410795c22bc40fc8a7282072c5c571936f164a17647d990c306261872040c8df274e099498891dd17e61a1c8c7404d80160a0402680030e72557c8018708809b000c00c800b070e1a3419e809702060fdc9d388730c5e01cc12983b7009a4774a488bf3218e3424040410380060e1c346849b1cde026428492030ec20ebc1e88db30c1e4e9a080d131000503a6099800281bb0ff400140b78cbe19a439240ad816e2a7a01fc0030e7e0dc45cb8f4f135a288c24b803f0b9102a6001873f06e22e5c24e848f0006320c39040978006002c3288018812318bc46f408f8006038c65f93cc80e7000c55b8df91575008e00183870c59006e0148ab7242e146a005c00b2556053400d82cb20ae008c4458bc107ba071c1f0803d09f61614156822117fe1d0c244895307021b7c2368efa807b3f7c1074023800604cc005801b20ae053401180970006054416580b90956222c107803d015a0aac054401b8006002c955814d004617ec766801b296a091a00dc0030046002c9558073011e053401980e701d213ec07f84ab00e21614156801a811f000c0a685fb1d9a52d4123814d0502079c0b4888d011e3362039c003029a17ec76680e1048e368c1c04069800649d4909404f800606a41c386050255006e32485b526f5002e005807300360a04a14804f075e3bd2027c02300e6002c00d8003242640b431483df15460004552401b8006013c00580230036069c1e9944f0502000c0348371205a0f748cf9281132d006e001802300e60244005804f01ba12ac280801b005e0a04078d429285622d4985902d20821dec1e68e83063637ba00dc579003603be324930b0ce6391a06ec137000502be001825f0e1a07bc155404f80160244039939507be013ca5594c0809f000c048800b02a201cc01180b90956013c017807d85024c2c995932900021dfc585404f81ba000a017c4ef136d002e00180230bf60244039800b009e1a7404480ef020202bc2a980710ef63a0c1408589039601d403e80f1005e1fa43ad41018006229c323828102021f24081953103d2)) (q (ReplayFast.packedGroup 6 0x17600583630066000c19f8011029a002c1b192ab00ba032c91a81fd19b20e0202ec0030032039c0198003029a030c36b8019067e3a7402e91090aea48942c2820f098e300a02ec0030132006402e92030ec2083c1e88db3011a223a008c00300ee0044453800b06c6022400c81a91d02023e04590eb196610a2045c00305ee0bf4397865f016650449bd40898022002c1b18033800600cc45381a9216a1cbc36886490cbe49d417e81ba80ef000c008800b06c6305c42883dd24ea19242be8bd126f5013609580fb049a0bdc215842924ea0f742098d44806b000c30281a9182e214401a819307f249d42be91351a8900d6001844110a100464048011006a022403b86eb002a002c00f85451c7a4254a658d5f244a0d1c08f836301160a04026408b8006038c19c81f106de000c04d833707a603ca03bc00b2996151403b8c4306d2031c5504089800600d40088809046617ec03bc003002a00640298b09160e2a7c6a08aeb159204349028de50a7e0602029c0030052532c9128015001600646218049212a357c71e827d068e249408f836d06aa0c2c1ef8ede8093002ca588ab101262ab444783431bd100d600180110092014c07080e707363a0437588090d660a042558501006a04ec026c02f002a425471e80770cee19eca48804c80ef11e44458633284101b6419826a80a7012c024c003002217ec0248b09160e2ad44e18aeb106601d4135877b003a2b6a024c0030bf60044022c02904660cfc00a800b06da2494493892d1202310c00e83951c7a42540cc8c13023e09f40ac8d5f10662c4a00ec0031b5a0ebc09f88748023002c00e80490022007e5368369153d004600f8049003a002c0118c610022425402286eb101238f4020867b0502014c439804d0f225184552405397e618cc37f8a66809b21cc06b8876808b012400e80111886011458480c7160d011600e801f00460112024c0030052027c2fd8233003a00442df8019188601245848adb160e2d245648a9f1a821b5c8cb91810ef601ec0d888af07be05f410583528093000c00f85fb003a027c022c011004f010433d8026808311e4742860a804f0a04013401d80060114008805d05ba48d407e8c2704560cf425481fd0a5e178423e8281008200749b44045800617ec00880490057000c6db84a9005614bc91a80fd03fa178423e8281008337040138b4e8057000c9ee85c8804f0fdc84a88df10ea18cc5f98637076e38f44db803a803f000c005801f004e00642e940278006027c376401f803e000c21b83b4803f000c022813c8023000c55c80110bf6014a008c2810035002e00f801120ae0134015801f0022415c02080ff001601b42c2914d00ee0f74013407780064aac03a83710b323b3482b8bd917aa265c9348225050205a41668d090f121ba46728e9d007619cc0a284ab19de192425e84ed09d609c2036c28102d2340c7ef4041803e004482b8041009b071c01340418006002c0158739003e004482b828102d2090c166888b0ce6399c1ee803d17aa265c1b88225236e490c0f89443014900fe061905702d20a841698e670742212a015c01f0156004600f800b005602240b492ab0022091c0e3830b17b2039405e8ecd2212301c5a69141230a23a4784822d050607fc47b843503e61dcc4254011801600ac00f8735020202f488480110b0a1afc74e865f028100c6107888e8057007c955800b009a00fc061910901fe17d415888090e2200c434e8041048e027405d86d90055010600188a706e20504020862f0c9201dc2d59275242900c688480ff1d3a38f402180310c86091a021ce9d01862f642c2820f0086300a018c0fd006100fe00f804d2556002c88480c317b200fc34e82810a4a05a4150858504420ab46b683111d0601d41bb83fb1ea60a0a01fd10901863a7471e803f048e190c1eb403f9d3a0cfc01f82a10152161410781d4809b000c00f800b009e013402880030186223c107828102d23a1c223919c809f000c1ee81c723c2013a026c00300a2007c40492ab00161c4474e8e3d009a091c0e3830b169a02ec7848c0722821db423581f2809b000c00f8e9d00164ab4026858518060f74027c997011e2f52026c003008b0dc4316403b824a0f34347403183be12a4098402d84aa07bc018402583521974302804f0d9a364c25e4021aa92000a00fc01f0192008401d887510e6055c140806d076e025c01289cf1e9226aa012c0c90042013400f803b10e621d40ab828100da0edc04b80250d3a431c2e2808b005a011404e8aa4812f274c5928ae3264a025c5538e910c761f9c0be8327024900ee00f80c90016009434e80210e220a049ef94131d222d34185809d1bca00ac33f94351c82154c3b58663007501162c483b0805b4ff404e80d90bea2a5a00fc04500160094140802d10ea21cc1d7862f003d022e0ab810a803f000c1b8833503d207c4346814311920964381801e80db00a455e8aaf157607443eb91e3264d00b6026804501920084012800b01164f7c016806d0f0a1e7486389cf15c21dec27d831b279201d43ad402d93a62c9457187930ef604940ac800306e200b4346831b0a5e01d41fd868e80db19043c28536804b03240268021008a0544012878110ea21cc94e8cfb23ba0edc863806d042e1ecc05c860b1d0a2d344748f0907be0c2c6f7817d04fe) (ReplayFast.packedGroup 6 0xdb4492892d118e011c01380172555009e007810f002f01c444687d30e6611f400b90c704fa01d45628aed1f4e2b5a00bcad1162e3e9c5714001802e0004007805e8003004400b801b0062009c34e82330002003c017804f006e2c7c5778adf15461abc8638de5229a09f201bc00f00e2013c6af80530d263d1c01b8a9a80a72b44992936f15e61fac8be8180809f003c55c8abd15622a5455687d91ae62232000c00b0022005c00d803106c6013c00794290c325304816932522f24f5400087851c6a272c55c8def0719013e001860503de06a403487b10e1a148429384670d9a151c9c1828503c100c6001801b002e004434e8233001e4b6c361822901320acc2fa805f00620116621877b008a00a458f8b1322f211543ca82b510e901160148b4d1d0a0f7c3bd8d5f0c26202c36b918102fa1b4c457401b81ba004200bc0030466003c19f801b008a005c0a692ab20ae161401b880101fd005e0018045002e006ca27927510020126280800f050200bc07894a4808b13ec00840178006006ca27927507a60ebc19f80110d3a08cc007807908e2005c057878110ea053495580ff060e00dc82b401b8022003c005801b25b500d60a680c30dae019a018cfa9003b310c74180750cc62c7c0368b168037000c014833f0466026427d83fd06da0aa4114892d0aa6006c0a682cb05f609d200dce8300ea020c3318d5f163d0046008802104660074022803500620a040078f552732003c69c827300363a441299095106638f433d803b01610116001800f006a0074119809f0dda09940228e9d038e442407f82b120ae0adc71e8c07218e1d3c2604045801e027c01540358006007400c402b8502020200ec0030052003c008859906a214bc94c83dd067e08cc00589a106da24b4447820f29624ca498990c71ab2007404180750399009e20f8002802f11c400b80ae8023000c007823301320044013802b2446017c056939529960f7c024402b801e088c0298030804f000c00780990022009c911805f0502028c12e40278b7e004400792db04461b0c1ef888f0cf619f404f822918860844446807b0c250046001800f013208cc19f8011004e513c91183af0196015c76989a92065009e0018011067e003c04c8223008a032a008c003001e002c1b18c271e4a03f449583dd013e223c33985e1111a127c16580d5235e00ac96d400f8006013c005800f003200440d488a71d020d8c0474011801e013c0058089002215140138035009b007c04480ad06d23cc201ac0bd00160a04031812d10e9003e008800b06c6003c009c003114e0bfc3a08c1710a249d42be8e33175e2d440c9937a801f013c013801101ca00d401882ff00160d8c007839b009a004c3e98b51111a0f746c883af0ca5004e00880e5006a003c0058363009e009c1cd804d011a01bc00993bd0a3e025c037801101ca00d4007800b06c6013c013839b009a004c28f93bd0136000c0378011006a003c0058363009e009c1cd80130a56147c17f87411c66023406a809d25ee01fa04ec003024e10649d7407f912612f2009c06f05fe00443a0883d0a42148c03f80352182002c1b1808d009e009c007839b009a01ac0728013012f067404b809b800600c40058363088a11f432a88df1bf24c4204bc00301aa3bcc09340138e82004c34c821d1bae4a2491684bc80df000c00880e5009e009c01a800b06c6003c1cd804d011a1d0493a806f031a03d42cd80f703d6546c37d8119043a16c41fc8b45068101be001927505fe20f42c0809527ee0a4462881a316ea01ba026c00305fe1d040888e4d01be068c8c8812722c2559a007c003009e004401a800b06c6023417f874117f2013441e800f16a100c60e38030801f025c001800f08ca036a007c00301c63bcc00740978006067407192750b3636440c5826f02d5013600180e3009a166c2c081a327ee4642026c0030a46148490840358006013c00c40278006013c0058363006a00647408027114e06a4302804c804f000c02780190022009c39a8101010a23243dd8106804f000c005804f006a007c044854501261bb401340938006002c1b1862c81133b341b4824680ff1fdc2b8883c806b0044027800b06c600d43a0808901f6361c03f408980160d8c044808d8006086470f408980060bfc04c87410112002c1b1808d16a2004c44a8dd322c2087406a8c15066e07ac200828f2295023604684a30cde1782046c00301aa003e00780c481131d04641404f80160d8c0198011009e022407380ec8113013c0088089011a4aac8848651008603fa046c04f0022022400583630ca200bc046888f00064ab43288e8107361acc34687f71cde024c9bc8d4d13de024614080908127000c3598e6f0d1a4f34001867301aa056c25084f3252203dc4f7408d8006002c1b1868d07ba265c5ea822528ea1284297800b06c613cc222847b05021404039838d0ca5013e001801100160d8c754804f113612aa027c0110112002c046820f009e223a046c003255a0d8c754868d1cde038c6d68761279a0ebc12b822526f20d7435a806310e90226008800b06c601de0018f251cde48d407e83dd111e19cc949405d8fea393441f401180060044955814d00160d8c02e8247038e0da476685fb018601dc0288035055a04a203bcbd91d3a4894447820f0cee19f404f807b2211))) (q (q (ReplayFast.packedGroup 5 0x1a7400780010022002c00d85450112006400b802906d22a644d58aa7000e2a6a00ec0750cc5005e001800f0002006c00c82411d02002c1b18017002a06a430287490692000c3028025099a197c25281e517960bd200dc01509f6003c008801b25560ab4140803e8037004400a84fb001e000400e802f002e002c1b1868d0a5e006c010802722f200ac3bd90410cc60f3403a8e6721f500ae0058363050201ca013c011001e00bc55e8ad1162e4dbc579877b206e20cc8be803b00c1008657182810041006e04a81a90c3615cc00d402194ce2b743ca8ae1286a103c11e8d0e803b005c00583630d1a005427d801100e215cc2f180950352006e39780910d99005e00180150d3a0044000800f00164b6c1148017055213ec37780890d860acc1b48044802f08a42a985e90b1200d43bd801c802b004400782650002002c1b18017002a013419f801b0e221a3429780211d3a442482b820f0086161471e90c702410086008800f0055006e11182a9045219dc1e0830e802f004400780010016005c0158088802f003c00880170002090400583631e4a0f74447888d0ce61f4c00d92a10e55006e001800f00160d8c79283dd111a08442b78612802f000c29880188023000c000800f00160d8c07180111d02006c00b833903e2008401380888043000c00583630002003c0088e810036005c071833903e202140138545003e38f40109095218e410402a85071365009e0018103026d006e00181a91481005e001800f0002002c1b180110482038c049801701120c2400d814c802f000c007800100160d8c00880930482038c00b801b0a8a007c84a8e3d0042044c863904100a9008667990e88037000c5cb93cc802f024c007800104464b6c154804b18e61b0a008c0a100050006001801b002e0004008869d0466003c04c8021004e01c401692ab048e071c061910920ae03fc1568585111e3a0c3408b4d23d2059c13f8965118a011c1e340278006003c04c8001003600840138116805b003c005810f005300a4038802f005a4104863803122f21dec0e08159125a0db41ef8e85010e202c5628aed02f211543ca82b51bd900c601490c7208209e45618add0f2a21d41dc81d710422062016cad1162e2b8c22a903710661dec21d40278006026400d800100221814013873b0059009e001800f0132006c00b8233004e043c01882810b8a04bc9d3877b01d62d32018c0030036026400780270466043c0008ae30ef60a0409c93a6804f000c000801b001e18fc00b80cd01320a042e285370bea3d2454b4017800600a400d800106a214bc94c83dd043e166419f80110466003c005809909f6) (ReplayFast.packedGroup 4 0x9413480110502006c1b0402780020e22012c0010d6d005600e8025002a268411281f4800701440014025932a000a00fc1bb000500763b08002803737e400140198676000a00bd2750005005691a800280230dc4001400f87a6000a005c3d10005001e1c38002800308c4001800700220004007800b06c600542a280890032005c00d801f20821dec8bc90c7004a00bc0ac802706d22a6c741801c804f29840438a68804b000c7408605004a1acc32480d0803f3a4c533401b8006022400f86ed008231840914017954e0da453a4015800e0044000800f00160d8c067806b002a4aac00b868d1cde009c1b1868d0a5e1c4482b91091d3a01dc2f98585041e05bc27b80750bd9005e0078015000e033c00d84fb0502005c05f401b829a0c3c16283dd0079005600380cf00d600040058363002a1a34737801b004f06a4010c0210c92198427584bc8043056c67781548037002c1b180150d1a14bc00380cf0022003c03b801b001e140400880d3005e410414080210ef6198c1e68075028e223a010cadb15ae50d4682401b95c62c341e08af2802f15e400b4015800e033c00a801109f601242bc800f002f0a040774015800e0044000800f00160d8c00a802f00fa034a00ac0031e4a48d407e8c2700ca0dd41ee83c317a2474a003c003002a)) (q (ReplayFast.packedGroup 3 0x2c006800701ca1cd4080865f00263a0405b87c9001e02ca009c015001700041c98001004a000c174828101f233e2003c0250002002c4538003001a001c00980151d02022c00f800f002e15f4324937b0cd2030402e84110d790056003857f191200e489a872e8017009400080590007003405e800100160d3400c822707be000c01186f0801700040018393001a046c00e92ad001636cc00a94bb18920c02006c23100020034145828106c203e4113802b072600a4a26834c801b0004140800d0036089c07086e2805700040128cf905d100a60088032803708c400d8001044e0d341ef828b0502372c1b0401b8002) (q (ReplayFast.packedGroup 2 0x240034013800a004403b400f85020004001800f01d20fc2007c281000a00040018007004a004413488d900b61a9c1c9865b1b4e3fbc186400d850200041b0400b9e920d32002c2310002000c0128027000e001414083610516257436f822709f240b2002c003004a000400240078006000419740038006) (ReplayFast.packedGroup 1 0x40c1800700020034005823100060a04000800911b2004c1808d05072600140089251019e39bc34681a900d60082004c001044e003c17480130002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472829 : (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) p2472829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h52 h58 h59 h63 h64 h76 h96 h122 h125 h188 h191
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2854 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z902,Z3960,Z902,Z902⟩,(R u96 Z1617 96),Z2254⟩,⟨⟨(R u7 Z297 7),(R u125 Z3192 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,Z1749,(R u63 Z2401 63)⟩,⟨⟨Z513,Z3473,Z513,Z513⟩,⟨Z1212,(R Z4136 u45 45),Z1212,Z1212⟩,Z1905,Z2580⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,Z2059,Z2753⟩⟩,⟨⟨⟨Z35,Z2890,Z35,Z35⟩,⟨Z935,Z3976,Z935,Z935⟩,(R u96 Z1634 96),Z2270⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3307,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4070,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,Z2437⟩,⟨⟨(R u76 Z569 76),Z3546,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1281,Z4155,Z1281,Z1281⟩,(R u70 Z1944 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u96 Z775 96),Z3902,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1439,Z2128,Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z972 u148 148),(R Z3998 u45 45),(R Z972 u148 148),(R Z972 u148 148)⟩,(R u65 Z1673 65),(R Z2352 u45 45)⟩,⟨⟨(R u65 Z399 65),Z3351,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z4088,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1825 u52 52) u164 164),Z2475⟩,⟨⟨(R Z628 u69 69),Z3632,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1327,(R u71 Z1988 71),Z2680⟩,⟨⟨(R u65 Z824 65),(R Z3922 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1505 u32 32),Z2177,Z2794⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z4033,Z995,Z995⟩,Z1721,Z2371⟩,⟨⟨(R u76 Z460 76),Z3412,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u71 Z1156 71),Z4118,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1374 u89 89) u123 123),Z2023,Z2696⟩,⟨⟨Z873,Z3940,Z873,Z873⟩,(R u63 Z1549 63),(R (R Z2222 u105 105) u123 123),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z3964,Z911,Z911⟩,(R u96 Z1621 96),(R u76 Z2258 76)⟩,⟨⟨(R u71 Z303 71),(R u63 Z3231 63),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4056,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,Z2412⟩,⟨⟨(R u76 Z554 76),Z3495,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u57 Z1226 57),Z4141,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1414 96),(R u57 Z2067 57),Z2757⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2896,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3984,Z945,Z945⟩,(R u96 Z1638 96),(R u125 Z2316 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3311 u127 127),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4074,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1795,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u76 Z577 76),Z3583,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4160,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u70 Z1950 70),Z2639⟩,⟨⟨(R u96 (R u76 Z784 76) 96),Z3908,(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2141 u58 58) u170 170),Z2781⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u57 Z2928 57),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z976 u52 52) u148 148),Z4002,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1695,Z2357⟩,⟨⟨Z428,Z3372,Z428,Z428⟩,⟨(R u7 Z1127 7),Z4105,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1830,Z2480⟩,⟨⟨(R u6 Z641 6),Z3642,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1339,(R u71 Z1997 71),Z2684⟩,⟨⟨Z847,Z3926,Z847,Z847⟩,(R u96 Z1511 96),Z2188,Z2801⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 (R u121 Z3149 121) 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4038,Z1001,Z1001⟩,Z1727,Z2377⟩,⟨⟨Z474,Z3422,Z474,Z474⟩,⟨Z1176,(R Z4123 u45 45),Z1176,Z1176⟩,Z1879,Z2511⟩,⟨⟨(R u70 Z679 70),Z3742,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1384,Z2034,Z2700⟩,⟨⟨Z880,Z3946,Z880,Z880⟩,(R Z1555 u32 32),Z2226,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z3968,Z921,Z921⟩,(R u96 Z1625 96),(R u76 Z2262 76)⟩,⟨⟨(R u71 Z311 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z4060,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1772,Z2421⟩,⟨⟨(R u76 Z558 76),Z3506,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R u57 Z1234 57),Z4145,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),Z2594⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 (R u76 Z1418 76) 96),(R u57 Z2080 57),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2901,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3988,Z950,Z950⟩,(R u1 Z1647 1),Z2340⟩,⟨⟨(R u1 Z376 1),Z3320,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1099 70),Z4080,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1803,Z2464⟩,⟨⟨Z586,Z3602,Z586,Z586⟩,Z1312,(R u7 Z1962 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z800 1),Z3912,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,Z2161,Z2785⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3096,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4006,Z980,Z980⟩,Z1704,Z2361⟩,⟨⟨(R Z443 u12 12),Z3378,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u71 Z1142 71),Z4109,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,Z2485⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2003 71),Z2688⟩,⟨⟨Z858,Z3930,Z858,Z858⟩,(R u96 Z1518 96),(R (R Z2195 u59 59) u171 171),Z2805⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3178,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4042,Z1013,Z1013⟩,Z1736,Z2381⟩,⟨⟨(R Z496 u12 12),Z3441,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u96 Z1191 96),Z4127,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1886,Z2551⟩,⟨⟨(R u7 Z694 7),Z3752,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1402 96),Z2040,Z2712⟩,⟨⟨Z889,Z3950,Z889,Z889⟩,(R u96 Z1565 96),Z2234,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3972,Z928,Z928⟩,(R u96 Z1629 96),Z2266⟩,⟨⟨Z315,(R u96 Z3303 96),Z315,Z315⟩,⟨(R u6 Z1067 6),Z4066,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1777,(R Z2433 u127 127)⟩,⟨⟨(R u76 Z564 76),Z3522,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1272,Z4150,Z1272,Z1272⟩,(R u70 Z1935 70),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3898,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1428,Z2121,Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z3994,Z957,Z957⟩,(R u1 Z1655 1),Z2345⟩,⟨⟨(R u1 Z383 1),Z3324,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,(R Z1821 u164 164),Z2471⟩,⟨⟨Z610,Z3609,Z610,Z610⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1973 7),Z2676⟩,⟨⟨(R u1 Z808 1),Z3918,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R (R Z2167 u105 105) u122 122),Z2790⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3101 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z4010,Z987,Z987⟩,Z1715,Z2366⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u71 Z1150 71),(R Z4114 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1846,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1370 u89 89) u123 123),Z2016,Z2692⟩,⟨⟨Z868,Z3934,Z868,Z868⟩,(R u96 Z1523 96),(R (R Z2217 u105 105) u123 123),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1028 u5 5),Z4046,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1744,Z2389⟩,⟨⟨(R u76 Z506 76),Z3469,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u96 Z1200 96),(R Z4132 u45 45),(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1895,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3767,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1406 96),Z2048,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z896,Z3956,Z896,Z896⟩,(R Z1586 u127 127),Z2250,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2856 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z903,(R Z3961 u45 45),Z903,Z903⟩,(R u96 Z1618 96),Z2255⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3193 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4053,Z1041,Z1041⟩,Z1751,(R Z2404 u45 45)⟩,⟨⟨Z516,Z3488,Z516,Z516⟩,⟨(R u57 Z1220 57),(R Z4137 u45 45),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1909 6),Z2583⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u76 Z1411 76),Z2060,Z2754⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2892,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3981,Z937,Z937⟩,(R u96 Z1635 96),(R u125 Z2305 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u96 Z3308 96),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4071,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1786,Z2440⟩,⟨⟨(R u76 Z574 76),Z3550,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1283,Z4156,Z1283,Z1283⟩,(R u70 Z1946 70),Z2626⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z3905,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,(R (R Z1450 u61 61) u157 157),Z2135,Z2776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z973 u52 52) u148 148),Z3999,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u65 Z1679 65),(R Z2353 u45 45)⟩,⟨⟨(R u65 Z405 65),Z3352,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4102,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1826,Z2476⟩,⟨⟨(R Z630 u69 69),Z3633,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1328,(R u71 Z1991 71),Z2681⟩,⟨⟨(R u65 Z830 65),Z3923,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1508 96),Z2181,Z2796⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 (R u121 Z3137 121) 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4034,Z998,Z998⟩,Z1722,Z2372⟩,⟨⟨(R u76 Z463 76),Z3413,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1158,Z4119,Z1158,Z1158⟩,Z1851,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z674 70),Z3697,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1375,Z2025,Z2697⟩,⟨⟨Z875,Z3941,Z875,Z875⟩,(R u63 Z1550 63),Z2223,(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3965,Z913,Z913⟩,(R u96 Z1622 96),(R u76 Z2259 76)⟩,⟨⟨(R u71 Z308 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4057,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,Z2413⟩,⟨⟨(R u76 Z555 76),Z3500,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R u57 Z1229 57),Z4142,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1918 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3825,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u76 Z1415 76),(R u57 Z2072 57),Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2898,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3985,Z947,Z947⟩,(R u96 Z1639 96),(R u125 Z2318 125)⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4075,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1798,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u76 Z578 76),Z3585,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4162,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u70 Z1951 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z792,Z3909,Z792,Z792⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2143 u58 58) u170 170),Z2782⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z977 u52 52) u148 148),Z4003,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1696,Z2358⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨(R u7 Z1129 7),Z4106,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1831,Z2482⟩,⟨⟨(R u6 Z642 6),Z3644,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1999 71),Z2685⟩,⟨⟨Z849,Z3927,Z849,Z849⟩,Z1512,(R (R Z2191 u59 59) u171 171),Z2802⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 (R u121 Z3150 121) 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,(R Z4039 u45 45),Z1002,Z1002⟩,Z1730,Z2378⟩,⟨⟨Z490,Z3424,Z490,Z490⟩,⟨(R Z1184 u32 32),Z4124,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1880,Z2541⟩,⟨⟨Z682,Z3743,Z682,Z682⟩,Z1390,Z2035,Z2701⟩,⟨⟨Z882,Z3947,Z882,Z882⟩,(R u96 Z1561 96),Z2228,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z3969,Z924,Z924⟩,(R u96 Z1626 96),Z2263⟩,⟨⟨(R u71 Z312 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4061,Z1057,Z1057⟩,Z1773,(R Z2429 u127 127)⟩,⟨⟨(R u76 Z560 76),Z3517,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R u57 Z1235 57),Z4147,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),Z2606⟩,⟨⟨(R u71 Z732 71),Z3895,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1419 96),(R Z2086 u45 45),Z2762⟩⟩,⟨⟨⟨Z88,Z2902,Z88,Z88⟩,⟨Z951,Z3991,Z951,Z951⟩,(R u1 Z1649 1),Z2341⟩,⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),(R Z4081 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1806,Z2465⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3603,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1316 u89 89),(R u7 Z1965 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3915,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R (R Z2164 u105 105) u122 122),Z2786⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3098,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4007,Z981,Z981⟩,Z1705,Z2362⟩,⟨⟨(R u76 Z448 76),Z3380,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u71 Z1144 71),Z4110,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,Z2486⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2004 71),Z2689⟩,⟨⟨Z860,Z3931,Z860,Z860⟩,(R u96 Z1519 96),Z2203,Z2806⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1741,Z2382⟩,⟨⟨(R u76 Z501 76),Z3443,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u96 Z1194 96),Z4128,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1889,Z2560⟩,⟨⟨(R u7 Z695 7),Z3754,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,Z2042,Z2713⟩,⟨⟨Z892,Z3951,Z892,Z892⟩,(R u96 Z1566 96),Z2235,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2887,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3973,Z929,Z929⟩,(R u96 Z1631 96),(R u76 Z2267 76)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3304,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4067,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,(R Z2434 u127 127)⟩,⟨⟨(R u76 Z565 76),Z3524,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1274,Z4151,Z1274,Z1274⟩,(R u70 Z1938 70),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z768 96),Z3899,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1429,Z2122,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z959,Z3995,Z959,Z959⟩,(R u1 Z1656 1),Z2346⟩,⟨⟨(R u1 Z386 1),Z3325,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,Z4085,Z1110,Z1110⟩,(R (R Z1822 u52 52) u164 164),Z2472⟩,⟨⟨Z613,Z3610,Z613,Z613⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1976 7),Z2677⟩,⟨⟨(R u1 Z811 1),Z3919,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R (R Z2168 u105 105) u122 122),Z2791⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3102 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z4011,Z990,Z990⟩,Z1716,Z2367⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u71 Z1152 71),Z4115,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1847,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1371 u89 89) u123 123),Z2017,Z2693⟩,⟨⟨Z870,Z3935,Z870,Z870⟩,Z1532,(R (R Z2219 u105 105) u123 123),Z2812⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1031,Z4048,Z1031,Z1031⟩,Z1745,(R u63 Z2390 63)⟩,⟨⟨(R u76 Z507 76),Z3470,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1202,(R Z4133 u45 45),Z1202,Z1202⟩,(R Z1900 u69 69),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3769,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 (R u76 Z1407 76) 96),Z2049,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z897,Z3957,Z897,Z897⟩,(R u96 Z1614 96),Z2251,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2857 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,(R Z3962 u45 45),Z905,Z905⟩,(R u96 Z1619 96),(R u76 Z2256 76)⟩,⟨⟨(R u71 Z301 71),(R u125 Z3194 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,(R Z4054 u45 45),Z1043,Z1043⟩,Z1752,Z2409⟩,⟨⟨Z519,Z3489,Z519,Z519⟩,⟨(R u57 Z1223 57),(R Z4138 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),Z2586⟩,⟨⟨(R u71 Z720 71),Z3818,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1412 96),Z2061,Z2755⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2893,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3982,Z939,Z939⟩,(R u96 Z1636 96),(R u125 Z2310 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z3309 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z4072,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1789,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u76 Z575 76),Z3581,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1286,Z4158,Z1286,Z1286⟩,(R u70 Z1947 70),Z2627⟩,⟨⟨(R u76 Z778 76),Z3906,(R u76 Z778 76),(R u76 Z778 76)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2138 u58 58) u170 170),Z2777⟩⟩,⟨⟨⟨Z141,(R u57 Z2926 57),Z141,Z141⟩,⟨(R (R Z974 u52 52) u148 148),Z4000,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R (R Z1687 u105 105) u113 113),(R Z2354 u45 45)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3353,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1124 7),Z4103,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1827,Z2477⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,Z1333,(R u71 Z1993 71),Z2682⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3924,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1509 96),Z2183,Z2797⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 (R u121 Z3138 121) 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z4036,Z999,Z999⟩,Z1724,Z2374⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨Z1163,Z4120,Z1163,Z1163⟩,(R (R Z1874 u5 5) u45 45),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z676 70),Z3701,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1377,Z2028,Z2698⟩,⟨⟨Z876,Z3942,Z876,Z876⟩,(R u63 Z1552 63),Z2224,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z3966,Z916,Z916⟩,(R u96 Z1623 96),Z2260⟩,⟨⟨(R u71 Z309 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z4058,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1768,Z2415⟩,⟨⟨(R u76 Z556 76),Z3501,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u57 Z1231 57),Z4143,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1920 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,(R u57 Z2074 57),Z2759⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2899,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z3986,Z948,Z948⟩,Z1640,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4078,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u76 Z579 76),Z3586,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4163,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1952,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3910,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1475 u89 89),Z2154,Z2783⟩⟩,⟨⟨⟨Z190,Z3052,Z190,Z190⟩,⟨Z978,Z4004,Z978,Z978⟩,Z1698,Z2359⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4107,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1833,Z2483⟩,⟨⟨(R u6 Z644 6),Z3645,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2000 71),Z2686⟩,⟨⟨Z854,Z3928,Z854,Z854⟩,Z1513,(R (R Z2193 u59 59) u171 171),Z2803⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u125 Z3155 125) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4040,Z1003,Z1003⟩,Z1731,Z2379⟩,⟨⟨Z493,Z3425,Z493,Z493⟩,⟨(R Z1187 u32 32),Z4125,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1883,Z2547⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,(R (R Z1396 u12 12) u32 32),Z2038,Z2704⟩,⟨⟨Z884,Z3948,Z884,Z884⟩,(R u96 Z1562 96),Z2229,(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2883 u64 64) u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3970,Z925,Z925⟩,(R u96 Z1627 96),(R u76 Z2264 76)⟩,⟨⟨(R u71 Z313 71),Z3301,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4063,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,(R Z2431 u127 127)⟩,⟨⟨(R u76 Z562 76),Z3519,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨Z1269,Z4148,Z1269,Z1269⟩,(R u6 Z1925 6),Z2607⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,(R u96 (R u76 Z1420 76) 96),Z2117,Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z3992,Z953,Z953⟩,(R u1 Z1650 1),Z2342⟩,⟨⟨(R u1 Z379 1),Z3322,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z4082,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1812,Z2468⟩,⟨⟨Z607,Z3606,Z607,Z607⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1967 7),Z2674⟩,⟨⟨(R u1 Z804 1),Z3916,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R Z2165 u105 105),Z2787⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3099 u122 122) u123 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z984,Z4008,Z984,Z984⟩,Z1707,Z2363⟩,⟨⟨(R u76 Z450 76),Z3382,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u71 Z1146 71),Z4111,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2487⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1356,Z2005,Z2690⟩,⟨⟨Z863,Z3932,Z863,Z863⟩,(R u96 Z1520 96),Z2205,Z2807⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4044,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1742,Z2387⟩,⟨⟨(R u76 Z503 76),Z3445,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1196,Z4129,Z1196,Z1196⟩,Z1890,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z697 7),Z3756,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u76 Z1404 76),Z2043,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z894,Z3952,Z894,Z894⟩,Z1571,Z2237,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2888,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3974,Z931,Z931⟩,(R u96 Z1632 96),(R u76 Z2268 76)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z3305 96),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),(R Z4068 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,Z2435⟩,⟨⟨(R u76 Z566 76),Z3525,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1277,Z4153,Z1277,Z1277⟩,(R u70 Z1940 70),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z3900,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,Z1430,Z2124,Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z962,Z3996,Z962,Z962⟩,(R Z1661 u161 161),Z2348⟩,⟨⟨(R Z391 u137 137),Z3326,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1116 7),Z4086,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1823 u52 52) u164 164),Z2473⟩,⟨⟨Z619,Z3611,Z619,Z619⟩,(R Z1321 u122 122),(R u7 Z1977 7),Z2678⟩,⟨⟨(R Z814 u145 145),Z3920,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1500,(R Z2169 u122 122),Z2792⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3103 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z4012,Z992,Z992⟩,Z1718,Z2368⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨(R u71 Z1153 71),Z4116,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1372 u89 89) u123 123),Z2019,Z2694⟩,⟨⟨Z871,Z3936,Z871,Z871⟩,Z1534,(R (R Z2220 u105 105) u123 123),Z2813⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 Z3186 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z4049,Z1032,Z1032⟩,Z1746,(R u63 Z2392 63)⟩,⟨⟨(R u76 Z510 76),Z3471,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u96 Z1204 96),(R Z4134 u45 45),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R Z1901 u69 69),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3773,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1408 96),Z2051,(R u125 Z2728 125)⟩,⟨⟨Z898,Z3958,Z898,Z898⟩,(R u96 Z1615 96),Z2252,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2858 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z3963,Z907,Z907⟩,(R u96 Z1620 96),Z2257⟩,⟨⟨(R u71 Z302 71),(R Z3210 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z4055,Z1048,Z1048⟩,Z1754,Z2410⟩,⟨⟨Z526,Z3491,Z526,Z526⟩,⟨(R u57 Z1225 57),Z4140,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1914 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 (R u76 Z1413 76) 96),Z2063,Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2895,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3983,Z942,Z942⟩,(R u96 Z1637 96),(R u125 Z2312 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u96 Z3310 96),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4073,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1794,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u76 Z576 76),Z3582,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4159,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u70 Z1949 70),Z2630⟩,⟨⟨(R u96 Z781 96),Z3907,(R u96 Z781 96),(R u96 Z781 96)⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2140 u58 58) u170 170),Z2780⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u57 Z2927 57),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z975 u52 52) u148 148),Z4001,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1693,Z2356⟩,⟨⟨Z421,Z3357,Z421,Z421⟩,⟨(R u7 Z1126 7),(R Z4104 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1828,Z2479⟩,⟨⟨(R u6 Z638 6),Z3641,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1334,(R u71 Z1994 71),Z2683⟩,⟨⟨Z845,Z3925,Z845,Z845⟩,(R u96 Z1510 96),Z2185,Z2800⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 (R u121 Z3148 121) 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z4037,Z1000,Z1000⟩,Z1725,Z2376⟩,⟨⟨Z472,Z3417,Z472,Z472⟩,⟨Z1170,Z4121,Z1170,Z1170⟩,(R (R Z1876 u5 5) u45 45),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z677 70),Z3703,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1379,Z2033,Z2699⟩,⟨⟨Z878,Z3945,Z878,Z878⟩,(R u63 Z1553 63),Z2225,(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2869,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,Z3967,Z919,Z919⟩,(R u96 Z1624 96),Z2261⟩,⟨⟨(R u71 Z310 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1055 u69 69),Z4059,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1769,Z2419⟩,⟨⟨(R u76 Z557 76),Z3505,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R u57 Z1232 57),Z4144,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1921 6),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3866,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u76 Z1417 76),(R u57 Z2078 57),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2900,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z3987,Z949,Z949⟩,(R u1 Z1644 1),Z2329⟩,⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,Z2463⟩,⟨⟨Z580,Z3598,Z580,Z580⟩,⟨(R (R Z1295 u58 58) u154 154),Z4165,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1958,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,Z2158,Z2784⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3095,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4005,Z979,Z979⟩,Z1701,Z2360⟩,⟨⟨(R Z442 u12 12),Z3376,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u71 Z1139 71),Z4108,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1835,Z2484⟩,⟨⟨(R u6 Z647 6),Z3651,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2002 71),Z2687⟩,⟨⟨Z856,Z3929,Z856,Z856⟩,Z1514,(R (R Z2194 u59 59) u171 171),Z2804⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3158,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z4041,Z1004,Z1004⟩,Z1733,Z2380⟩,⟨⟨(R Z495 u12 12),Z3427,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R Z1189 u32 32),Z4126,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1884,Z2548⟩,⟨⟨(R u7 Z691 7),Z3749,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1400 u12 12) u32 32),Z2039,Z2707⟩,⟨⟨Z886,Z3949,Z886,Z886⟩,(R u96 Z1563 96),Z2231,Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3971,Z926,Z926⟩,(R u96 Z1628 96),(R u76 Z2265 76)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3302,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4065,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1775,(R Z2432 u127 127)⟩,⟨⟨(R u76 Z563 76),Z3521,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1271,Z4149,Z1271,Z1271⟩,(R Z1926 u166 166),Z2613⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,(R u76 Z1421 76),Z2119,Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z3993,Z954,Z954⟩,(R u1 Z1653 1),Z2343⟩,⟨⟨(R u1 Z382 1),Z3323,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1820 u52 52) u164 164),Z2470⟩,⟨⟨Z609,Z3608,Z609,Z609⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1968 7),Z2675⟩,⟨⟨(R u1 Z806 1),Z3917,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R Z2166 u105 105) u122 122),Z2788⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3100 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z4009,Z986,Z986⟩,Z1710,Z2365⟩,⟨⟨(R u76 Z451 76),Z3384,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u71 Z1148 71),Z4113,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1841,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3668,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1365,Z2011,Z2691⟩,⟨⟨Z866,Z3933,Z866,Z866⟩,(R u96 Z1522 96),Z2214,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z4045,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1743,(R u63 Z2388 63)⟩,⟨⟨(R u76 Z504 76),Z3446,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u96 Z1198 96),Z4130,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1892,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3757,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,Z2045,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z895,Z3955,Z895,Z895⟩,Z1572,Z2240,Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2889,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z3975,Z933,Z933⟩,(R u96 Z1633 96),(R u76 Z2269 76)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z3306 96),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4069,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1783,Z2436⟩,⟨⟨(R u76 Z568 76),Z3545,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1280,Z4154,Z1280,Z1280⟩,(R u70 Z1941 70),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u76 Z772 76),Z3901,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1433,Z2126,Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,(R Z3997 u45 45),Z963,Z963⟩,(R u65 Z1670 65),(R Z2351 u45 45)⟩,⟨⟨(R u65 Z396 65),Z3328,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z4087,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1824 u52 52) u164 164),Z2474⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,(R u7 Z1978 7),Z2679⟩,⟨⟨(R u65 Z821 65),(R Z3921 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1502 u32 32),Z2170,Z2793⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3104 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z4032,Z993,Z993⟩,Z1720,Z2369⟩,⟨⟨(R u76 Z459 76),Z3390,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u71 Z1155 71),Z4117,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z670 70),Z3694,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1373 u123 123),Z2022,Z2695⟩,⟨⟨Z872,Z3939,Z872,Z872⟩,(R u63 Z1547 63),(R Z2221 u123 123),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 Z3187 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,Z1748,(R u63 Z2399 63)⟩,⟨⟨Z512,Z3472,Z512,Z512⟩,⟨(R u96 Z1207 96),(R Z4135 u45 45),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R Z1902 u69 69),Z2579⟩,⟨⟨(R u7 Z706 7),Z3810,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u76 Z1409 76),Z2054,(R Z2749 u113 113)⟩,⟨⟨Z900,Z3959,Z900,Z900⟩,(R u96 Z1616 96),(R u76 Z2253 76),(R Z2853 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472829 ok2472829)
