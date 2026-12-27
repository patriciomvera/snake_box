import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2476231 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 15302008932) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 53332690051161)) (node (node (lf 647215) (lf 3195197) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 138552693194836) (lf 97318390292645) (lf 97318390292645)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 10671562903) (lf 3359079) (lf 10671562903) (lf 10671562903)) (lf 11363464594523139899412) (lf 46734814781461) (lf 8523735143)) (node (node (lf 6375612447) (lf 12885426181) (lf 6375612447) (lf 6375612447)) (lf 95509714816837451367415836) (lf 14967070923) (lf 210015244632158))) (node (node (node (lf 1597603) (lf 3490077) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 125354526933016) (lf 56628003266595) (lf 56628003266595)) (lf 11953868503918561476612) (lf 123710025212113)) (node (node (lf 663569) (lf 3293509) (lf 663569) (lf 663569)) (node (lf 4228243499) (lf 139653278580836) (lf 4228243499) (lf 4228243499)) (lf 14832771277) (lf 15638241449)) (node (node (lf 101715094462613) (lf 3506545) (lf 101715094462613) (lf 101715094462613)) (lf 170428463366166) (lf 14966907031) (lf 7315529777)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401632412) (lf 68725987057693) (lf 141304358969537))) (node (node (node (lf 1122439) (lf 3424553) (lf 1122439) (lf 1122439)) (node (lf 1333088032240467976) (lf 102266661453876) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1695943) (lf 6778806339)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 14027448523) (lf 893029)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120665752) (lf 1843417) (lf 25233924184)) (node (node (lf 123708011454623) (lf 14228185172) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705567) (lf 139103053717661) (lf 3227907))) (node (node (node (lf 630829) (lf 3424565) (lf 630829) (lf 630829)) (node (lf 3959775267) (lf 136351925076026) (lf 3959775267) (lf 3959775267)) (lf 1044949476048404616) (lf 130307766132933)) (node (node (lf 99516339626131) (lf 3211615) (lf 99516339626131) (lf 99516339626131)) (lf 434227) (lf 12396644407632502292496) (lf 139104127590605)) (node (node (lf 4093878293) (lf 57349) (lf 4093878293) (lf 4093878293)) (lf 35738222026781) (lf 1794139) (lf 2072701)) (node (node (lf 11208532131) (lf 10201735192) (lf 11208532131) (lf 11208532131)) (lf 1441187619047702560) (lf 12913288357932668928030) (lf 3178765)))) (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 16644186232) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 53332690018337)) (node (node (lf 1695889) (lf 3277119) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 126458467762266) (lf 12685025453) (lf 12685025453)) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 18143619768341) (lf 3506535) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 12544200349672429731908) (lf 8523735087)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 106115557187741) (lf 53332555817037) (lf 1720444884026638398))) (node (node (node (lf 172037) (lf 3359011) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 139648178307096) (lf 96218610196643) (lf 96218610196643)) (lf 15369543875) (lf 141302345490641)) (node (node (lf 1712273) (lf 3227975) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 15906611405) (lf 7449976875)) (node (node (lf 88520954912905) (lf 3424627) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184565) (lf 14497136790) (lf 1657385143260282928)) (node (node (lf 35736342749209) (lf 1187975) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244527) (lf 105181121531399715726917660) (lf 141304224555201))) (node (node (node (lf 9739988966106397196292) (lf 3195179) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 123157382692916) (lf 128104447402149) (lf 128104447402149)) (lf 15503777987) (lf 6913024035)) (node (node (lf 29138736029715) (lf 3391829) (lf 29138736029715) (lf 29138736029715)) (lf 3288719401) (lf 13893198023) (lf 8389501029)) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064487979) (lf 1777817) (lf 140754200363192)) (node (node (lf 7084274890716363292816) (lf 15033491552) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405487) (lf 9298167940976811278492) (lf 3318163))) (node (node (node (lf 1679505) (lf 3359031) (lf 1679505) (lf 1679505)) (node (lf 102266125508770) (lf 119859653066816) (lf 102266125508770) (lf 102266125508770)) (lf 1663051) (lf 129757943210148)) (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (lf 483379) (lf 1008921229322190992) (lf 130307430383788)) (node (node (lf 10805813403) (lf 139269) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 51133398278219) (lf 208915598639164)) (node (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 106115691421881) (lf 15101321423) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 17046839422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277955) (lf 53332555735073)) (node (node (lf 1433759) (lf 3408193) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 125359358771296) (lf 15906349229) (lf 15906349229)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 18143619751945) (lf 3441003) (lf 18143619751945) (lf 18143619751945)) (lf 4228276263) (lf 12544200349672429617172) (lf 140203773452463)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 139100906021045) (lf 68725718605909) (lf 141304358887647))) (node (node (node (lf 1220741) (lf 3227941) (lf 1220741) (lf 1220741)) (node (lf 783718705347707014) (lf 116559507521576) (lf 783718705347707014) (lf 783718705347707014)) (lf 15369609413) (lf 123709890896033)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 6376005711) (lf 7449894955)) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288604825) (lf 66526963769429) (lf 811059)) (node (node (lf 53328528777241) (lf 11275395112) (lf 53328528777241) (lf 53328528777241)) (lf 4362592287) (lf 139103053766869) (lf 9482770506747171569856))) (node (node (node (lf 237585) (lf 3522861) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 138550545711156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15638077639) (lf 59930162520133)) (node (node (lf 29139004497941) (lf 3359067) (lf 29139004497941) (lf 29139004497941)) (lf 4362477613) (lf 16040714439) (lf 8389500973)) (node (node (lf 837756402579759250) (lf 3539325) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051482) (lf 123709622493337) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (lf 140200686117023) (lf 53332690034767) (lf 3449251))) (node (node (node (lf 1417373) (lf 3506487) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 136352327729216) (lf 7315234859) (lf 7315234859)) (lf 6107537483) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 6107586627) (lf 1040495)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 35738221977629) (lf 50033349713947) (lf 17249050861)) (node (node (lf 55528894275619) (lf 12886089792) (lf 55528894275619) (lf 55528894275619)) (lf 141300197728417) (lf 140202833862815) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 105563317338136) (lf 56627600613411) (lf 56627600613411)) (lf 46734412128323) (lf 12986944728738600452128)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (lf 14027432139) (lf 136904835915945)) (node (node (lf 10330573015638421454856) (lf 3408241) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1396149972701069334) (lf 120960776315028) (lf 139654017433774)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 53332555767885) (lf 141304359002361))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 126455112319016) (lf 26940786663461) (lf 26940786663461)) (lf 1630279) (lf 9445746397715736690848)) (node (node (lf 3422773267) (lf 3391821) (lf 3422773267) (lf 3422773267)) (lf 12819226791) (lf 7449731147) (lf 1630363545496010794)) (node (node (lf 7969822190145161560200) (lf 3449251) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864792845361676440) (lf 15101272277) (lf 25233924184)) (node (node (lf 87046200935750735069642768) (lf 12483354682) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341807) (lf 123709890928797) (lf 3162371))) (node (node (node (lf 368645) (lf 3244337) (lf 368645) (lf 368645)) (node (lf 8560118009301034107016) (lf 119859250413626) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15638143173) (lf 1603340847750594596)) (node (node (lf 83417800140907063963435012) (lf 3178845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783081) (lf 53331750412365) (lf 8389501005)) (node (node (lf 6241361947) (lf 3441023) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 16711950553) (lf 2089179)) (node (node (lf 2886000675) (lf 16912539772) (lf 2886000675) (lf 2886000675)) (lf 1581121) (lf 69825498701855) (lf 3383707))) (node (node (node (lf 253969) (lf 3440955) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 123159530176596) (lf 4094009381) (lf 4094009381)) (lf 12175256455500821782594) (lf 1612349146651181094)) (node (node (lf 2080563219) (lf 3424613) (lf 2080563219) (lf 2080563219)) (lf 29140480991253) (lf 48933972369477) (lf 7449927759)) (node (node (lf 1302559) (lf 12080021509) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 12765561280206010400794) (lf 141304224522429)) (node (node (lf 55528894341157) (lf 14630920282) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595480224) (lf 17114587343) (lf 3391763))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 15435874321) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 53332690051153)) (node (node (lf 9961593105864873607174) (lf 3277117) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 139652204838996) (lf 11879686315) (lf 11879686315)) (lf 5436448843) (lf 131407277777063)) (node (node (lf 10671546515) (lf 3408231) (lf 10671546515) (lf 10671546515)) (lf 1387141674136010772) (lf 51133264076869) (lf 7449927759)) (node (node (lf 2080595991) (lf 12885991488) (lf 2080595991) (lf 2080595991)) (lf 95509714830349899516968988) (lf 999920078253801626) (lf 210015244632126))) (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912532515) (lf 126454038577176) (lf 6912532515) (lf 6912532515)) (lf 11953940561512599404548) (lf 141302345490653)) (node (node (lf 1187977) (lf 3342661) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (lf 15906513101) (lf 16712016041)) (node (node (lf 119307280507029) (lf 3539313) (lf 119307280507029) (lf 119307280507029)) (lf 1396149972701069334) (lf 14899937478) (lf 202317522370640)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298010295745849426076) (lf 68725718556749) (lf 141304358772929))) (node (node (node (lf 1237127) (lf 3457321) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508168) (lf 105565196386356) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 15503843527) (lf 6778806307)) (node (node (lf 10403111059) (lf 3162451) (lf 10403111059) (lf 10403111059)) (lf 26941189365801) (lf 14027448519) (lf 1024109)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 16711950553) (lf 141303956185273)) (node (node (lf 106113677893785) (lf 14630469639) (lf 106113677893785) (lf 106113677893785)) (lf 8523341871) (lf 9298167940976811344076) (lf 3252619))) (node (node (node (lf 9887797121271134814212) (lf 3473717) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 138550948364346) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1044953874094915720) (lf 128108474179749)) (node (node (lf 117110136283283) (lf 3277151) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 14027448525) (lf 139104127590573)) (node (node (lf 6241361941) (lf 1105925) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 52233044189267) (lf 68726792364093)) (node (node (lf 11476967587) (lf 11274616849) (lf 11476967587) (lf 11476967587)) (lf 11806208975238779502624) (lf 12913288357382577569822) (lf 3195149)))) (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 16912449553) (lf 125905692598437) (lf 125905692598437)) (lf 5570617411) (lf 53332689952801)) (node (node (lf 1302663) (lf 3309887) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 136354072559706) (lf 15906250925) (lf 15906250925)) (lf 5436448837) (lf 127558852591782)) (node (node (lf 13745439023113) (lf 3539303) (lf 13745439023113) (lf 13745439023113)) (lf 101167217803412) (lf 12544200349672429731860) (lf 69826438291535)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 139101174472891) (lf 68725987057755) (lf 1720444884026638398))) (node (node (node (lf 303109) (lf 3457315) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 98967321215016) (lf 127004935774371) (lf 127004935774371)) (lf 117111747289283) (lf 123710025113761)) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 139654620758136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1695823) (lf 7315677259)) (node (node (lf 119307817394325) (lf 3473779) (lf 119307817394325) (lf 119307817394325)) (lf 101716973658265) (lf 122060287819926) (lf 202317522141232)) (node (node (lf 53328528793625) (lf 10200743943) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 123709890978005) (lf 141303956119745))) (node (node (node (lf 9740061023700435124228) (lf 3244331) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121824393) (lf 125356405981236) (lf 97318121824393) (lf 97318121824393)) (lf 14027382981) (lf 811075)) (node (node (lf 46730922074131) (lf 3424597) (lf 46730922074131) (lf 46730922074131)) (lf 4362477615) (lf 14966972619) (lf 7315693645)) (node (node (lf 87421711769747) (lf 3441021) (lf 87421711769747) (lf 87421711769747)) (lf 34638576115755) (lf 16711884953) (lf 140754200232120)) (node (node (lf 8264866511433774596240) (lf 15301640199) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405471) (lf 9298154428528259072156) (lf 3326211))) (node (node (node (lf 1286277) (lf 3408183) (lf 1286277) (lf 1286277)) (node (lf 3288703019) (lf 123158187999296) (lf 3288703019) (lf 3288703019)) (lf 43435877294147) (lf 127558718357668)) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (lf 417827) (lf 6107603027) (lf 138554371571884)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 51133398278171) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 12482723857) (lf 29139809902627) (lf 29139809902627)) (lf 106115691389089) (lf 17114603743) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3473689) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 92369177608216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624713411) (lf 53332287299617)) (node (node (lf 1695903) (lf 3440961) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 126458870415456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497029) (lf 15638257893)) (node (node (lf 10330320810210796666888) (lf 3457387) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4228276247) (lf 121510599237781) (lf 139654017630414)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 51133398294557) (lf 141304358756543))) (node (node (node (lf 1351813) (lf 3309861) (lf 1351813) (lf 1351813)) (node (lf 1035920284480454790) (lf 119858042454056) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15369674949) (lf 9445746397716005191888)) (node (node (lf 5570207763) (lf 3244363) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 7449747535) (lf 6644391979)) (node (node (lf 7969822190145161576596) (lf 3375481) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184553) (lf 53332287332377) (lf 679987)) (node (node (lf 53330676293661) (lf 12080021511) (lf 53330676293661) (lf 53330676293661)) (lf 8523358271) (lf 121510733455517) (lf 1157564759124213952))) (node (node (node (lf 368657) (lf 3440943) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 139650057355316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15638143175) (lf 59930162520101)) (node (node (lf 46731190542357) (lf 3391835) (lf 46731190542357) (lf 46731190542357)) (lf 4362477609) (lf 16040845519) (lf 8389501029)) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (lf 11584834534455803985946) (lf 16711885013) (lf 2089213)) (node (node (lf 2885984291) (lf 16643981319) (lf 2885984291) (lf 2885984291)) (lf 1144019871287689390) (lf 69825498701915) (lf 3482023))) (node (node (node (lf 1679517) (lf 3522871) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 138551351017536) (lf 3288703013) (lf 3288703013)) (lf 5302214723) (lf 61029808365607)) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 6107586579) (lf 909391)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 68723839311925) (lf 12765570287955625001034) (lf 17249050845)) (node (node (lf 29140078370853) (lf 14227767313) (lf 29140078370853) (lf 29140078370853)) (lf 7121298999747529801888) (lf 14967070927) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3195163) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 116558433779736) (lf 3154452519) (lf 3154452519)) (lf 55530505150531) (lf 12986944728738332016672)) (node (node (lf 139273) (lf 3178821) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 13758980293) (lf 15638257833)) (node (node (lf 10330573015638421438472) (lf 3441009) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 170428463464486) (lf 118761551593620) (lf 7449976913)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 68725987057749) (lf 141304359002337))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 136350717116456) (lf 26940786647049) (lf 26940786647049)) (lf 1468216364241534982) (lf 9445746396616225063072)) (node (node (lf 5570256915) (lf 3178833) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 6375989319) (lf 1630362445313294378)) (node (node (lf 1269787) (lf 3473785) (lf 1269787) (lf 1269787)) (lf 1116998273120764072) (lf 1777877) (lf 3080313)) (node (node (lf 87046201075363972919820304) (lf 12885426183) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4228341791) (lf 139103322218701) (lf 3187075))) (node (node (node (lf 630789) (lf 3309873) (lf 630789) (lf 630789)) (node (lf 3154485291) (lf 123157785346106) (lf 3154485291) (lf 3154485291)) (lf 15637979273) (lf 1603336999258325028)) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766697) (lf 5436465229) (lf 8389500973)) (node (node (lf 2214830101) (lf 3473791) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 15101272217) (lf 2089147)) (node (node (lf 3422871587) (lf 17046683655) (lf 3422871587) (lf 3422871587)) (lf 35738356162593) (lf 69825364451407) (lf 3178761))) (node (node (node (lf 385041) (lf 3506491) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 125358553464916) (lf 7315234853) (lf 7315234853)) (lf 113813212455107) (lf 13208364209366475784230)) (node (node (lf 10256524826167014998022) (lf 3457381) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1387141674136125476) (lf 48933972369429) (lf 7449927727)) (node (node (lf 2214846491) (lf 12080685108) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 12765570287405265141786) (lf 1153060608667254972)) (node (node (lf 88253503491431971867082756) (lf 15033171985) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9445602264933327044768) (lf 17114587295) (lf 3424531))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 15436226662) (lf 99517413499043) (lf 99517413499043)) (lf 5570601027) (lf 53332690051105)) (node (node (lf 1302673) (lf 3309885) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 5167996997) (lf 130857454854342)) (node (node (lf 711652314142883974) (lf 3424615) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996881045) (lf 51133264076821) (lf 7449927727)) (node (node (lf 4228112411) (lf 14227767301) (lf 4228112411) (lf 4228112411)) (lf 106115557187765) (lf 1810525) (lf 210015244501054))) (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 136349643374616) (lf 6912598055) (lf 6912598055)) (lf 13758931139) (lf 123710025212065)) (node (node (lf 1319057) (lf 3162439) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 138553901154406) (lf 4228243495) (lf 4228243495)) (lf 14832738501) (lf 1117020816129425576)) (node (node (lf 101715631349911) (lf 3359091) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703145) (lf 122060287819926) (lf 202317522370608)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 68725718556701) (lf 141304224751841))) (node (node (node (lf 1368199) (lf 3522857) (lf 1368199) (lf 1368199)) (node (lf 1333091880732491784) (lf 116560312827956) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1892551) (lf 843875)) (node (node (lf 84672462880915) (lf 3227987) (lf 84672462880915) (lf 84672462880915)) (lf 3288719405) (lf 14966989007) (lf 893005)) (node (node (lf 50031738707987) (lf 3375485) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399019) (lf 15101272217) (lf 141303956054201)) (node (node (lf 123708011454621) (lf 14630838362) (lf 123708011454621) (lf 123708011454621)) (lf 8523341855) (lf 8265136760400524181660) (lf 3260675))) (node (node (node (lf 1286289) (lf 3506485) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 139650460008506) (lf 102816082649251) (lf 102816082649251)) (lf 1044953874766020744) (lf 130307497435301)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 15101206735) (lf 138554371768524)) (node (node (lf 6241624093) (lf 1089543) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 52233044189259) (lf 208915598770268)) (node (node (lf 11476983971) (lf 11275477032) (lf 11476983971) (lf 11476983971)) (lf 1441187619047604256) (lf 15101321435) (lf 3244301)))) (node (node (node (node (lf 548899) (lf 3375385) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 16912621692) (lf 125906229469349) (lf 125906229469349)) (lf 5570650179) (lf 53332555800657)) (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 138553095848026) (lf 12684992677) (lf 12684992677)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 48929945346069) (lf 3359083) (lf 48929945346069) (lf 48929945346069)) (lf 103366241058964) (lf 12544182333624451366932) (lf 69826438291503)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 53332555816989) (lf 17249067247))) (node (node (node (lf 565253) (lf 3178789) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (lf 125908377182403) (lf 141302345490593)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 139654889193596) (lf 11879702699) (lf 11879702699)) (lf 5436465227) (lf 7315677227)) (node (node (lf 101715094446217) (lf 3506547) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280873) (lf 14899789974) (lf 202317387923504)) (node (node (lf 53330676293663) (lf 10201653272) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 139103322218715) (lf 1157564759124410592))) (node (node (node (lf 11342651529) (lf 3260715) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335497) (lf 126455917625396) (lf 101716168335497) (lf 101716168335497)) (lf 15637995717) (lf 811043)) (node (node (lf 46731190509587) (lf 3490133) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 16040714443) (lf 7315693613)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (lf 34638576115739) (lf 15101272277) (lf 136904768684216)) (node (node (lf 8265006124671624773776) (lf 15301927012) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117051) (lf 9298167940976408625308) (lf 3350935))) (node (node (node (lf 1417349) (lf 3424567) (lf 1417349) (lf 1417349)) (node (lf 3020251173) (lf 125357211287616) (lf 3020251173) (lf 3020251173)) (lf 50033081294923) (lf 129757741613220)) (node (node (lf 6641530511650192507012) (lf 3440993) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417811) (lf 5704933443) (lf 1957999)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 68723570860061) (lf 52232909905995) (lf 1711436585126035516)) (node (node (lf 55528088969251) (lf 12483436602) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744825) (lf 15101321375) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 111063963566275) (lf 12986944728738600517712)) (node (node (lf 1695919) (lf 3473729) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 10330573015638421454868) (lf 3285391) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3422871575) (lf 121510330671253) (lf 139654017630382)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 68725718605901) (lf 17114718431))) (node (node (node (lf 1613957) (lf 3326245) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 123156577386536) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377247941) (lf 8302034753247350751392)) (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 5302214727) (lf 1630363545496207434)) (node (node (lf 7969822186296669536392) (lf 3408249) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184537) (lf 66526426865689) (lf 203416228479026)) (node (node (lf 53330676293657) (lf 12080701492) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956079) (lf 123709890928845) (lf 1157564758855778496))) (node (node (node (lf 630801) (lf 3522863) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 105565599039546) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15637995657) (lf 55531981545509)) (node (node (lf 46732801155093) (lf 3440987) (lf 46732801155093) (lf 46732801155093)) (lf 91880723694654925561987088) (lf 8781650092566125297862) (lf 7315693645)) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 14564368537) (lf 2072795)) (node (node (lf 3422855203) (lf 16644104312) (lf 3422855203) (lf 3422855203)) (lf 1144019871287689374) (lf 53332690034719) (lf 3514795))) (node (node (node (lf 1679533) (lf 3359035) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 139650862661696) (lf 4094042157) (lf 4094042157)) (lf 6107553867) (lf 56631493189671)) (node (node (lf 1677910035) (lf 3375461) (lf 1677910035) (lf 1677910035)) (lf 33538661834789) (lf 12470404363979179180050) (lf 909359)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 68723839311917) (lf 12765570287955625000986) (lf 141304224653533)) (node (node (lf 55528357437477) (lf 14228267092) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933595545776) (lf 17114587355) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 119856968712216) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 12986944727638820388896)) (node (node (lf 270353) (lf 3195205) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 14832738507) (lf 16712016101)) (node (node (lf 88520954929301) (lf 3457393) (lf 88520954929301) (lf 88520954929301)) (lf 170428463464470) (lf 120960574849172) (lf 7449976881)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 53332555767837) (lf 141304359002305))) (node (node (node (lf 319495) (lf 3375401) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 138549740404776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1630403) (lf 6913040483)) (node (node (lf 82814444134824463330082835) (lf 3211601) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 7449731143) (lf 1630363544824922154)) (node (node (lf 50029859676187) (lf 3506553) (lf 50029859676187) (lf 50029859676187)) (lf 1116998273120764056) (lf 16711885013) (lf 25233924184)) (node (node (lf 106113677910169) (lf 12886007872) (lf 106113677910169) (lf 106113677910169)) (lf 8523341883) (lf 139103322218653) (lf 3195139))) (node (node (node (lf 368669) (lf 3375413) (lf 368669) (lf 368669)) (node (lf 3959791659) (lf 125356808634426) (lf 3959791659) (lf 3959791659)) (lf 1044953874766020804) (lf 13134568224772871192612)) (node (node (lf 99516071190675) (lf 3342685) (lf 99516071190675) (lf 99516071190675)) (lf 797232803100295312) (lf 6510223439) (lf 68726792429645)) (node (node (lf 4093911069) (lf 3506559) (lf 4093911069) (lf 4093911069)) (lf 35738222026805) (lf 136904298930329) (lf 1794235)) (node (node (lf 6644097059) (lf 17046757502) (lf 6644097059) (lf 6644097059)) (lf 35738221944865) (lf 69825364451359) (lf 3211529))) (node (node (node (lf 647185) (lf 3522875) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 126458065109076) (lf 7315365933) (lf 7315365933)) (lf 113263389532354) (lf 1612345298024710182)) (node (node (lf 87421443301523) (lf 3506533) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136125460) (lf 51132995625029) (lf 8523735119)) (node (node (lf 2214846487) (lf 12482723845) (lf 2214846487) (lf 2214846487)) (lf 95507501207548606221221916) (lf 14967087323) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 15033573472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602263833815416992) (lf 9371954918371161129118) (lf 3522835))))) (node (node (node (node (node (lf 548871) (lf 3162391) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 16643981329) (lf 125906229436579) (lf 125906229436579)) (lf 6644342851) (lf 53332690018385)) (node (node (lf 1433745) (lf 3211583) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 125358956118106) (lf 11879686309) (lf 11879686309)) (lf 6241755211) (lf 130857454854310)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 51132995510293) (lf 8523735119)) (node (node (lf 6375596059) (lf 14228168788) (lf 6375596059) (lf 6375596059)) (lf 106115557187757) (lf 53332555817045) (lf 1720444884026638398))) (node (node (node (lf 73733) (lf 3277089) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 138548666662936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14295802051) (lf 123710025179345)) (node (node (lf 1450129) (lf 3211591) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 139653412798566) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 7449976907)) (node (node (lf 101715094462601) (lf 3391859) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703129) (lf 14899937430) (lf 1657385143260282928)) (node (node (lf 53328528793629) (lf 1105937) (lf 53328528793629) (lf 53328528793629)) (lf 4362592315) (lf 105180088500219139439820828) (lf 141304224751809))) (node (node (node (lf 1630343) (lf 3162411) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (lf 13893165251) (lf 6913024067)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 16040730831) (lf 892973)) (node (node (lf 10404224882845128286226) (lf 3391869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399003) (lf 2040025) (lf 140754200363224)) (node (node (lf 123708011454617) (lf 15033171975) (lf 123708011454617) (lf 123708011454617)) (lf 96114251527134608856825886) (lf 9298167940976811344028) (lf 3293443))) (node (node (node (lf 1417361) (lf 3522869) (lf 1417361) (lf 1417361)) (node (lf 95669055742114) (lf 116561118134336) (lf 95669055742114) (lf 95669055742114)) (lf 1044953874766004360) (lf 129757943210180)) (node (node (lf 117108525703317) (lf 3342687) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 15101206733) (lf 138554371768492)) (node (node (lf 85837127663781805736280084) (lf 1106053) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 52233044189211) (lf 208915598770236)) (node (node (lf 93469629776035) (lf 12080021521) (lf 93469629776035) (lf 93469629776035)) (lf 1441187618913386528) (lf 140202833862875) (lf 3260685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 17046683665) (lf 125906229502117) (lf 125906229502117)) (lf 6644392003) (lf 53332555800609)) (node (node (lf 1695879) (lf 3375425) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 139652607492186) (lf 15906218149) (lf 15906218149)) (lf 7315529805) (lf 130857387475110)) (node (node (lf 48930482233367) (lf 3391851) (lf 48930482233367) (lf 48930482233367)) (lf 846777897163456660) (lf 12544200348022960848916) (lf 140203773452495)) (node (node (lf 10805829787) (lf 15033475168) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 51133398294605) (lf 17249067231))) (node (node (node (lf 1122437) (lf 3195173) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 105564391079976) (lf 127005338427555) (lf 127005338427555)) (lf 14295867589) (lf 141302345474257)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 5436465223) (lf 7449894987)) (node (node (lf 6789122479188201341064) (lf 3539315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 1777753) (lf 811091)) (node (node (lf 35736342732825) (lf 11274616839) (lf 35736342732825) (lf 35736342732825)) (lf 4362592303) (lf 121510733455565) (lf 1157564759124410560))) (node (node (node (lf 6198790635083801870468) (lf 3309867) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 136351522422836) (lf 128104984289445) (lf 128104984289445)) (lf 13356277897) (lf 1876069)) (node (node (lf 46732801122323) (lf 3539285) (lf 46732801122323) (lf 46732801122323)) (lf 3288703017) (lf 14966972615) (lf 8389501005)) (node (node (lf 120409073885339) (lf 3506557) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051498) (lf 136904298930389) (lf 1153058409375531192)) (node (node (lf 1335331) (lf 15435874311) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 1826911) (lf 3416479))) (node (node (node (lf 1679493) (lf 3473719) (lf 1679493) (lf 1679493)) (node (lf 4094009387) (lf 126456722931776) (lf 4094009387) (lf 4094009387)) (lf 50032947060803) (lf 1062977070777794724)) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 5704933395) (lf 909415)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 35738221977645) (lf 52232909905947) (lf 1711436585126035516)) (node (node (lf 55528357404707) (lf 12885426193) (lf 55528357404707) (lf 55528357404707)) (lf 141300197728441) (lf 140202833862863) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 102264782405656) (lf 2751782947) (lf 2751782947)) (lf 1613893) (lf 12986944728738600517664)) (node (node (lf 927837191354318982) (lf 3522881) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 138553498501216) (lf 3288719403) (lf 3288719403)) (lf 100344827939109294114947140) (lf 16712016103)) (node (node (lf 10330573011789929414664) (lf 3375473) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4228177943) (lf 120960776315076) (lf 131407076245678)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 68725718605853) (lf 1153061708313116862))) (node (node (node (lf 1105927) (lf 3162407) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 125355600674856) (lf 1384489) (lf 1384489)) (lf 8412670172895966150788) (lf 9445746397716005191840)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 6375989323) (lf 1630363545496207402)) (node (node (lf 7969822190145161576584) (lf 3424633) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 66526963769369) (lf 2039929)) (node (node (lf 87045020344130017658339344) (lf 12482723847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956063) (lf 139103322218709) (lf 1157563659344150720))) (node (node (node (lf 237573) (lf 3211569) (lf 237573) (lf 237573)) (node (lf 8560118009301034123400) (lf 116560715481146) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15638077637) (lf 1603340847750594628)) (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 1712209) (lf 7315693613)) (node (node (lf 4093878299) (lf 3408255) (lf 4093878299) (lf 4093878299)) (lf 11584834533905444192282) (lf 136903762026649) (lf 2072763)) (node (node (lf 6644080675) (lf 16912449543) (lf 6644080675) (lf 6644080675)) (lf 1144019321196232862) (lf 69825498701903) (lf 3547567))) (node (node (node (lf 918828892453732484) (lf 3391803) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 119860995244116) (lf 7315267629) (lf 7315267629)) (lf 6107521091) (lf 1612349146651181126)) (node (node (lf 2080579607) (lf 3391845) (lf 2080579607) (lf 2080579607)) (lf 33538661834773) (lf 1744981) (lf 8523735143)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 68723839311901) (lf 12765570287955624935450) (lf 141304224653501)) (node (node (lf 55528894308389) (lf 14630469649) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595545760) (lf 14967070879) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 123155503644696) (lf 6912548903) (lf 6912548903)) (lf 55531042086981) (lf 123710025212121)) (node (node (lf 401425) (lf 3227973) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 138553766936676) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (lf 170427658059798) (lf 990910679573102740) (lf 7449747505)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 68725987057741) (lf 141304358969569))) (node (node (node (lf 581639) (lf 3408169) (lf 581639) (lf 581639)) (node (lf 1333091880732508196) (lf 139649252048936) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 15503777987) (lf 827491)) (node (node (lf 10134659219) (lf 3244369) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 7449862223) (lf 1941613)) (node (node (lf 32437539397651) (lf 3539321) (lf 32437539397651) (lf 32437539397651)) (lf 1116994424494424216) (lf 14564368537) (lf 25233924184)) (node (node (lf 123705863954585) (lf 14227767303) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705583) (lf 139103053717709) (lf 3219847))) (node (node (node (lf 630813) (lf 3391797) (lf 630813) (lf 630813)) (node (lf 3959808043) (lf 126456320278586) (lf 3959808043) (lf 3959808043)) (lf 972891882010476680) (lf 1603340847750348836)) (node (node (lf 117108257235091) (lf 3162463) (lf 117108257235091) (lf 117108257235091)) (lf 864788446778294416) (lf 6510223437) (lf 68726792429613)) (node (node (lf 6241394717) (lf 3539327) (lf 6241394717) (lf 6241394717)) (lf 35738222026797) (lf 16711884953) (lf 139654889947322)) (node (node (lf 87650737709102135901454371) (lf 10200743953) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441187619047702576) (lf 12913153249393756454942) (lf 3227913))) (node (node (node (lf 385055) (lf 3178813) (lf 385055) (lf 385055)) (node (lf 90673421238059478307651620) (lf 136353669906516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119860593524939) (lf 1612349146650951718)) (node (node (lf 10268893331) (lf 3539301) (lf 10268893331) (lf 10268893331)) (lf 1387137825643986964) (lf 51132995624981) (lf 8523735087)) (node (node (lf 4228128799) (lf 12483338298) (lf 4228128799) (lf 4228128799)) (lf 95509714830349899919622172) (lf 14832853195) (lf 69826438225983)) (node (node (lf 95119098552483) (lf 15301640209) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 1843297) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p2476231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c4be81471032206c3dd87bf10461fbc0dd80830e16175c1408be392f20bfc42e87d912a61e02140c329070a0fcc1ac830705020ab40f1826697c300ac01480270f421d644c48bc117bf25d45ef897905fe217c3e7883f04812f7e3d0802b004e0ca43a5853d048226144228b270fae233a5e0c33317412e5e0d280f3036a26341d98bc11341068e563810f0f862664591897501e6060c5e78313133200ac0148b97130226641d281a5064a068c2ff8bdf13420ef44be838507ee1d5c3d64bdf874a1d644c48bd3068e2f1a5eec4c908f92f4e19281a517aa0fdc1cb8bd297b71d043b48bd9926a2f5e4a4894697ab1e745e9c73d133a24d45e8c58b0f9e251c3b441a393020e940d2813b12d6258c02b8969000225844c681bb10461eec3f68819028e0ef41dc89a1010617ac3d184ab03460fec16c8096979f0ecc1d38bc713412f2e2a18bb18f561d1a563cac713321f0c08780f317612f2629e874c978b14f43a54bc18a861e7c2f586390a5611443a34b9f8e162e7a593c02d00522c9a5ddc4450a552ec65dd8979176225d45e08995178a26845e4831b0e621ccc5e58981065200b40158029004e090441f87cf119223dc286865b130a264429e8bcd8d221d325e5c02d005600a401382d3047a20f441f87d90f9e254c464850d130a2c142e78784979300ac01388690fb220f41204bc5978a20f43ec886906360ba45e3c75b12f92f16015802704812f0e1948748978300b40158029004e090441e883f0fb21f3c434890111920c6c39887330cfa143421c89850a7a14a25dfc5470e8d2ec65dd89791762265434c8bbd8a8e2dea5ddc02b00520b8417f831b17732b2442e4bb1976226340da8981176f0ccc5dac6a316f92ec6016802b0a862eb44d08bb10e620b844bc8b7b0d3e264432d86f711ee19e45d9c7cf12052ec60158029063621a43ec885d05fe25e45d7c6a316f52eb62a1879f17571a8c3a34ac78f86043c0798ac69753174c3c24ba7836a26343c28539174b173c2934b638a722dc2563cac712ea2c8e0158027164609025a9cb5310852b1e56387310e660b84174897916bb25f45d28981064a0e145ae8b62974b06d44c6873d171b00b40148933126a1f643e78953119214344c285390a4e173c2f58b8c958f0c6c563886897471f644a9878297431a8c3a44b9f8e1a020a5cec7d710cd2e6e2868b9997222322583c959160e1f444944b9792f22e5617f8b9390be2e463e78b8f926a1cf21ccc39900ed2e363c289a096eb24d459bc94910be0bfa3e1cb3712ea0854087818301e60c5418b87c313321a8c5ba4b8b8faa23325c4c7a70e952e1e21c8528970b0bfc5c1c8cd11e221925bacb7513022e061998b7c96ff25244644b7d8a8e1d325bacb7516392dee196874c96f30dcc5814b7791f6218a5bac1b5131a150c3a68747065a1e943cf8979133a26841b98b738dee2c0c3c14b198fb2254c59447c38f8608540da898d163226542a08b6f13422dc62f5852696df1bdc5b6c7410f062dae4998b6992aa254a3e1c98112ea085401580290f8625f458c89950e7e2cd449a89910f9e217c17f897916cf0c945b2c38511511f0e4c08975042a00ac01487c31632265439f8933126a1f643e7887510be0d3c17f835b12f20c9459a8b639152264259ac63d16b922a6106830690771b4c4c847c392d200140018961053e2cd404187f10f8620ec45482270c8a1bbc21d8b618e8219dc5afcb0f12652d76016802b16b7196c5accaf10e7d2d4649b893912352cd6563895312022cd45a889890c8a1c0c33b8439097614b43c585f513412d5e2c5876896ab18f432d4b53923e24ea5a8c7030c8a2404492867708722c945838984969f2b1c4a94b4d926220ea5a5c74916930ca45a3c2ff12f12d161a78b438fb221d25a0c2e3167f00ac01482fe967b261459dc44516492c8e42187d316452cd610a8b3496731a443a34b3781e6043c10a821f166b2c644ca4b2392761cfa58cc02d005600a458c8445126a2c943e78985119223dc286872f0cb62c8a599c5530e8d2cc649c8958965f11143454b2d926222a2595c6450e692ca63808782964f13ac2864b258a7614a2591c99116431a4c3454b1f8f4615042f5863895df2bbc42f4b1d962e265258dc39707f92c6639f8999162f111434b868a909b016402b80030002051c131881f122a213258ac2e306d20bea589c2e1043e0bfc33e8b1190ba2c3e4aa8900961b18f432c4b0b8f3e15743a54b098db21b6c0314b0789d61cd2582c53d0a4d2c0e170895312b21f643e8885d111e21b417e83e102120c72580c29704c52bfe457894111352bd62688af495fb18fc36086b695f718fc36486b495f3251457bc95512192bd615e809695e71bbc5494af191ee2bbe4a4893495db287c06a8a4895d70c6c33c8ae990de2b9e48f890695cb088c1128ab99572003a571c0c705fd23ee3e988fa95c3087c18d4adf8f9e217c17e4acf801e07e45674add8fde2b6e0318ad98f7e1f8a56bc6ef0cf12b563dd80cf15a71ee40074ad1801e2b3e03187b912821f82566c31b159724cc564c95510d12b0e04184e115861fb2563c7d9158b24cc39c4ac3928222ea560c3bd0f052afe3698abd86e61d9a55dc4450a452ae604187bd12861fba55bc7ef01052ad63b28ab38fa2252a558c92512aa24ca557c4330a2d) (q (ReplayFast.packedGroup 6 0x2d26015802916921d2a616c5471861306e60d89a1182e30cc4cc4c1b8a5e30b42978215183e2c5c3a789950666306a609c52f181d21360d180f3109a304a625c94911ed304e0148027023620343ec886906360ba44be8c130eb62682426cc09030603cc2978c371332213460b89a0986f00ac013874b06520ccc4bc897505c2090418d8ac9107930260d1818301e600a40138c371812046c40688150fb21f544a9893d1896263462689a10f422ffa626c05712d200044b087850f06175c2e982a71815312e3d58bfe981330245cf89850a5e149c2e7878512a61f644998c490e762662624cb25088a265410f8975183e0ccc3a64c37834603cc0148027186e304c4d087a11332311e39e8c45823624f4620c8f1102930f629e8bae982700b401480270236203440788150fb21f3c3ea886912a6232449e8c12986f060c079884d181326843d08c1713312136297884c973f14d42998b9e978f2cc43c1484d80ae000429385290b9e10e42228785132a25643e8886d120a0c6c39882e9109a30240a34b9f931a1eac4cc484d92d225845cf8680862b068c0798bc7062a2f3c4268c3d0a5e30dc4c28535133230463a587470d2e30445948994986f14bc61b8c2d985a266261ec9a11877305c4cc852f0056009c3a386a312ea2fc612082d310862fc41f24c37960a1d2c2e78785182300ac013895312b21f643e8883d10da090418d897505c20cb44bc4b3d8a662cf2426c52f109a266461d899d186e25f460889a1187a2614621895312b21f643e88c4110da1ccc18d4c4396521e144ca85cf177531060168029118e143c2c88c3f8eba262261ecc11134221344cc852f160a173c2948785087225643e8886d120a0c6c3988c3d088a265261ec7010d013046426899918762674608879f07c2263444885330f9e26144a38b050bea2d5c4c44c3b982a1e944d0898d0a6626145928b05087211142e789950f0a1bdc4ac87d110da241458ec31b0e621a02426c52f07b21cdc29a8c17163a1ec44c2884d134130e62178516986f0ba41b1831b07c230d64348955111d2136016802b164a149c22285cf0c4626543c2851712a610cc3ec899111ea2d5218acbc70346060c0798315062e2132619c52f18631d1c60fc215162e307a617c7d1126d30b629385cf1847309c3c24c1987c20f941b9897905a6306260ec893181b1f4449b873a9033250440c4b1d982a268429785350a6e261460e898c909b14bc6068c2313422c744264c2b8dee30a63c18c2792a61f64612c9330e752d1e49b893911252c7610a852f07b230944cc874b168e1f644a987830dee2c725a3c02b005220f442e8b46984b14bc083896b0a6a14dc4c2898d0b6e145c28c8b250a4e112c2f6863b02da0722611c52f005600a460b89990ea6267460883e11122224c3e787d110be210418189790e96300c1968974983f26543518c1b843e25d2606c52f1836268460f8999181a21364ce884d111e30863ec8953174a1e12426c05712d200044b083e107ca0d8c14c897d028e213440d87bf0eba1fbc29389890106173c38384750f0a255c3e788d3121e1af435c872f0ec615ca606cc1b1342085429787a5131a14cc4c28b17160a26542e7821f0f0a25d44a986a30fb22dec447897907c20d746064c1f9836268429783d90e6e14d429b8985131a1ebc60ec02d005616dc28b843313221cec4998935126e1f643e787d112a623dc44987830cbe1c741f24c1b842a14bc0158029182a267460883e111221f3c42f830312f2305c4cc8b17132a087c60ccbaf12e9305e29a8537130a2d8c4c64c158f361e644c6853713312f1e0d18029004e2f1c08d4c0f888a14a2600c75513112f1e40a87d5127a203c3e788c9101a1f644a9886901e600b40148c01181e267460a88110fa2224c60883e1074e2f1a60ac9a10766304e3c2831b0e7a173c39989990a1a2c144c24c1186c62f1a607c75313420ecc18d82e9181b1d5c4be4c0183060c5418b8c01133a20443e88893101a1f644a9805712d200044b083e107ca0d8c14c897d028e206c3df875b0fde26840418c058e0e1e0a600c8150faa24f440887d1112620343ec895300ae25a4000896118021d4c4d0873d133230142a1898d07ca1e143c18299097e174c605c083029230263f78c079286206a602c8130fa6210c40787cf10be00ac014874b168f300c4ba832d168d300e015802705a60912600c3e50532300c60089a09807015c4b4800112c21e143c184bf01061fbc3df881b0292174c4c687a517fd30063cc8bff8e7a26625fec6d316192fde17f8bf710b92fee380878097f31cf45b5878497ef1f644a9878497eb08f44ba4305860a19b25f9c24112e92fbe015802906e60c0c42e885f17de21825f8c7d311292fbe3ec87cf0fa2254c448894b0f060f7c38e876697db24ec573867897d710d403b4be186c61da25efc7d310852e5e39a885d12aa2492563c69d0e8d1f0e215851685031b8c03b41a3958e068c5cb8981074a1f0c08781a5030604ec02b8969005600a4000896106262f844ca8bdf13420ef41e1897d028e0a0440c881b12f21eec3df82ff10461fbc42e81bb01061f642eb895317cd2fa62cd851097cf1bf43c04bdf805600a4013875913122f7c3d0869917cb0ccc3a44be193020e940d2813b00ae25a40158029000225845f089a1077a) (ReplayFast.packedGroup 6 0x261429c8b9e974f00ac01383a5062e0ef44be838507f20fdc160832517e92e363eb893e9693111429647f79282237a3c9c029004e1cf449a893d0f9e1f544648815023606d44c6879313421ebe2a08b488f27009c014873d127a1f5440a811b036a263449a87cf119224cc3ec895310d20ecc5c68ba70e66261459387f680b70c4c4cc8b3d01e6016c4c08793133a1e743d489a1131a1ebc39e4bd5967626523d7c029004e24cc49a893d0fb21f3c3ea89531192205408d85a90cb91e4e4c08313133225e459e80f312d6258c01480270e7a24d449e87cf0faa232440a811b034a1ebc4d087a3131a2fa44c2853b164a110429384450f2617d42fd89951312025c4268bd512ea0d6c19282d907e52fa6016802917d12c8e59a8991109a25d4192820d16462d744be835118030d6c1834b5d870a0c1a591c84d12ea1cc439982e916b9213610f8b228f5f009c014831313322cf439e893d0faa205408d89330fb2254c07b80f300ae25a43d7898d0376208c3dd87ed109a23663c08541174921364b4896110991ebe3be83130ec217fc3d645a9805a00a42e786050a22261429d852680b70c4c4cc80f7167a03cc3d7899d00b6015c4b4802d0052009c4b0873d126624d449e87d90f9e1f544a988c9102a046c0da898d0f3626841d987850f0612fc37f80830fda2e9c3dd898511b2144459385a88f5f266401480270e7a24f43ea8815023606d44c685410f5d1fde4b4896107661e0c3c2831b097e177c15388e70f9b020c3e687f68f5f009c01489990e7a24f43ea8815023606d44c689350f9e23243b083d90f5e2d265b18c4d130923365fb878090271f644a9865d8de21e02189c547062619744c08c5112f20b8446687d310c62d2232ec313167a03cc0168029004e204c4c2865d13422dc44c681b50236203c3e788c90a22166c58ec753133919760798b3d06260ecc40989850cba26845b8898d005a00a401381b50236203c3e788c90a22166c2c38c011339204e0148027119a1f4c409811b036a26345b189a107661972466c747108630b45f9465d8e8e1a5c351899512ea087c60843138a8e19741d28b3d01e600b40158029004e2c744c087ab0f4e26344ce8c15130a166c28888c9119623343e787d10faa203c41f894b10ca046c3b48765034a0d6c369899106261d341f9869f058209144ba4313805600a4194897906260bfa60ac7a113422c1429484390b9e111460a8994963b2cf4079802d0052009c58e89a10f3e1e644c6899d036a046c40788110f9e1f4446488ed182e2c145f48984982f173c2fa86170b16262258ec3b30cbb2cf4079865d13021eac3d387a1131a26744d08547005a00ac0148b1d130a166c28888cb119a1f443ea894b10ca1d9436989910d3a1d34194897905c20bfa58ecb05164a173c22289950dee1e144ac87d110da241458e465d8a8e2cf401480270cba26843cf8799131a26740da811b10221f444498c188cbb2cf4079865d130a305c4c68c4d1886231a60bc029004e06d408d8c211019197659e80f3160a14a42e7802d005600a40138445132a1e144a987d9101a23d408d81b5131a1e94311899d0a2e10cc4c8863d0da619725e7cc4718d12cf659e899901e6305c4d08535130a14bc5cfcb25187e111437b8994908b1f5c4224b3d8a5e03cc5e78981167a31444bc82e1173e0c5c62a883f0f9e217c5a44b9f8a5e03cc59e8c1b186d2cf629787ab0f422e7c4c689a1130a2cf45928b05132a10e42e78c158dee1e044ac87d1120a312433f4b1d964a10e46248b1c98271c2c3c04841927221025fbcb6911e92fbe351874c979f2fbc5e7810f01e62fdc4d08c3318752fde616852f18212fbe08780f3179e2fba5f8cc650ed12fbe297802b00522fbc4d08c13182a26544ce8bf112ea2ebc4bc837307c2068c1814bf18056009c10f8bf097df31b44bc82e117ee26343d28bef13392fde01580290a66261458285cf17ed31b62978c6d12ea0b4c1f2888f18871f644a98c4298db14bc5d74c6b8bae1e22634c02d00562d52633c4330ccd3196559886098c72acc4654c618dee317e31e867698bb18f433e4c5b8c8a19e262cc63d18af1bdc33c43158fde0c52623cc4b107d2f9e222868497c72da44744b4b8572025a59bc7d111d9213637e83158dfe020a0d1cc4f112100060d1818301e600a401383151302213418b831317ce2cdc4cc8001188d206e2eb861b04cb12cc3c04001874a04ec02b89690002258429a8537182e26144c689a107860ef44be814710361efc3f78083095614bc4b58963005600a45928527088a10f42e785ed132a025c3858be312c600941c2835904ca008c07180c4966f26040148027166e046c40788130f9e1f4c42f884317e62d2a59bc981005600a42978c5112f2315459b883e98ab14bc3a38bf38056009c3518bf298a30ca43a54be78052009c5f3899918a2311a629c8150faa24f439e4c5180ae25a400089610a5e305c4d083c3077a051c40d87bf0fde020c37e8c3e96eb2dd439d4c4f9292217a61fc5271813173c5ffcc270f012f9e02b8969000225843d587a70f4226344ce89a107860ef44be814710361efc3f780830bae13745f389530fb223a430c858b187d21360d180f30052009c604884d1836046c40a87d5127a30b45ff4b4b805600a45a54c4d964e2624618c5e50a4d))) (q (ReplayFast.packedGroup 6 0x1cec5044cef865e0ca44f089f1198314cc6604ceb8dee1e044ac87d1120a254c3ec893310ba029c05182e10e76282449285470e8e1e9c4f88ce9042a087c4f2833704a627840f48ce381aa0bfa492c69d0d4628044f2863d190d187e50889f50b9e187c31185e513f213ac4928a090e961d1c66c8a0519c627a434e8ceb19db1a8c4f24ceb940a280431e86f705c22ece10f87350cf22ecc4934ce98766237c673c31b19cb2564436c93910d9338e628832d13e22794671869d1401338e10f83b30f0f18f437b87870cf233864ac8cdf9272241266cc6970e8d249650885e513f227d427585cf0b0a33644f482e10e7624cc3ec892499bb2e642854c718a6a31c2492c8d1124a254c2b987350d5e1e0266cc62319b2335266dc0a7014a021c04283d707f1336650885cf014e029461287d912a6237c3c289f1074a0e5c1fc4cd78a6a1cf266ac06900ca17342f285ca99a70d741a84cd19266333e1708bf58fb2249439a48c997ea2322666c41708bd2cde0da873d0c2e2cdc49b4ccb86b61da2664c6971409331e1d98320998b087c661c2d3048533060da8616997f0b4c39248cd8c7e1b0437888cd0cb132f65fb865899770cb43a44c8995e21962558c73515621cfa5accc890a5e2d6465cc6c10f7632de31f8658996b1d5c3aa89ed13f232ce1d68ba8912f2d6432c47d78fae225a658c7010ced32be2af89e08f771eec6444ca785d20c725c8c2390e492ace55988f88f7714bc5c887ba99170c6c11c83de91ef11dc2bd47e1874e0c723ddc549128e14ec4fa87bb141a1b242a087d593fa1efe2cd87648f7723dc3df89e503ea07b429d89f513c22324297806512de1f5406380ef0156322c40a89a512d60264653841d001e1ee43dd87e100c6167428584eb195d329e6538587195f1d544fc47d58f7e27940fb89e90a8e1f540f4830d195b0e5c1a04cab843e19f23eac7bf13ca07dc4f4894703d21f5450686c90a7627d4183835b0eda15042cd89fc8fab1f542a489e0995313b42778ad08fab1efc4f28547141207dc4f481e90a5e0c1c1ad839713e21f54063830a902b18fc365841f0cad1f5664581b50e8224dc49e87d10faa224c40a83e70476046a653c63f0cae144428486cb09da328a406c86912aa2032652c6c90ecd328e4d2896b0132032c0698ad099430ecc64fc31b178e21b23dfc7bf11ee327631f8c9b8d82195a3dfc7bf082e326c50247bd92861ef264dc0a901461a6c2228460993306d41f34add95ba020a645c54113f91f2613c827307cd1efe31f86c10dde08dc47b81e90a5e26944b580a70146026432b854714121ce44998937127a1f643e887d51202246c40a86790cee1c8c392821503a2100424584af04e6094464c89e903f60cac416882f106627843dd87bf0f92322c3dc87dd1142003c02584210196045a64cc8c910be26944b580990e7224cc49b87d90fa2240448d86770e46100424584af19321efc3de87e3113a003c031842105ce033427782fd02ca142a64cc9a5114e10ea64bc2e10639325635e86b7091211e2649c1ad07620f92648c32d04b1323e06882fc991b0d741f04c8b934a25ac04c80f501ee2b92644c5471411321e10f8678990b0b8c1ae82fa99071c045ca4c818fc2018a63fcbd90e7931f639e8c7b8d8631e655a893698ef0f341fc4c7581aa142a569c7bb15a531ce364876498e31ce406a893d1716142a637c3730ed131b606a82fc98ab097413085750ae605040a2847708e22b42629c3ad0f0d22be4a088ae989b104c24d843698931da44a28c438fb2254c560439987360e6261fc4a3093e199a61dc22f0d1530de0e285bd0c6d30ce2528436985b14f45414c218ea61d545558c1f8ba62a2a486c76d128a1f6448689250d6a15b439a4c1b8662071c09b4c19872e0c2260bc4430d09305629f8528982324ec39d4b8d81d21544099486790ce2e3439d4c03876630aa5fac7cf11d6185a5f9c9350e752f56114825497a730bc39c4bcf809a04da5d3c2150d1d2e7e5bf8934972b0ecc3c14b3d865e1d2a591c765109b2da44a248438d3a1a5c3e9483f9332210c00089710a961d2c0008971109a25e40158029066a0cdc4c0897505c20bfc42f87cf107e300a58ec6bf0e5125a634e874c908726644b4800112e2152c3a68c1f108525a600089710a9621344bc80f3005600a419a8337130225d417082ff10ba217c43087d90f9e1f444a98891129625a44c687a50f3e26744d0837305a60ecc1ef49698a4e173c46f89a10f3217d44ce898906e62d5a46fc3b30f0922262af87509103157c3a64875961e23d2421c69d0d2e210c5f947d38fa62652426c00112e20cbc2a5874d0056009c5d78c1f0d3a1a5c4ba8241108726545e789908fa731a44c847af8fe624544444793928622022d4c36306271b0c3b3400180020c4c4cc8b3d04cb00ac01482e11729016e1b1835080af12c4132400181e62cf4189899912f203dc02d800100ae268458e85a9131a1cf449a87cf11921eba2d4c02700521e4c4c08c530236069439e8933126a1f643e7887511922fa44c28bd5109a2c8c4ba83a5064a0fdc1ad8bd30eb2262202bc97900b6009c014831313322cf407980f70f262604629811b034a015c4b4873d126624d449d87d90f9e1f4c4a988c910862e9c3c18785097e16a44c681bb10461eec46f85df164e) (q (ReplayFast.packedGroup 6 0x1f8c4178b0903fa034417f4d018d422df453f875b15062d9452282e101e61cec49a893b126e24cc4a4891f12722554493890712b221a418e831f078a0b844f98985137e1bdc3ae8a770c8a19dc595865d1a0212ec2058ae49bf329ec5da8a7f0eb62a0c6fc873b126a24ec4a4891f128e24743ab8a810dee37ee36987250ece0b041ad83f49bf329ec5da875b14fe2a0c39d89371272256449d891f120e1bdc63084390eae2a043b087ad0f0215046fbc5cf0a4537d62c58d269be710c403b4df1882e37be26b845e9bdb1b4c6f449178e46240648b89008e9f1a8c3a74deb8e0229f26f4c7250ece379e5eb89189bcb10c43334de3870a0fca6f0c0830fda1f6a373c6bf0e591b9637280750dcd22964a088a49bbf196432f86410841377649c89050cf1376e17483bd06a1376603980710dd10f56221868a87a70f5404883d29baf252c47685a10ed2057430b4d239a462b026eac67f178f2f1c4824dd3946a2a6452d82d3075a0f7a6e8caef05f5373e2e085bf00ed37362dd85bd00ed372e39d8b5f0cf93726185830702e603ba6e3c7591b8b1d745324dc3951e37063ad8a589b7f0ba46dec3a7063536ee49387349b73087c575c64515d536a610f8da90ced2d2e0228b4a9b6f00c401a851a9b6b14f428c447d83ee11f467d47ed92821fb223ecb7705f5104e209847c9b67154c54548758cee21d432b4db1806200d428e4daf8d9231e26d6c9370e7936ae17182fa9b532ba418d4da785a61cb255ac657156a23e26d2c94b0ec9359e2a98d669a9b1d946318508919724e44654811927223e23ecc9391021173666487550b991f46437891f120e1bdc33f45cd8fb21f44504806500d214f42a185cc8fb3283466485850fb235344f44da38f421d2a6cec3b31b3135363ae89ed1b460da43788c488fb333246ce85ab13fa1f44504861f0a4e161468d8d4d13c2146c3ec8da38eb228423ecc7d9077a36863ae89ec92a70f8461a831c8fb32834378878312a6255444787d906520cb44f889e51b3f06d416983e48fb31d3418587d90cc628026cec61f0fa2282450680a9014a019403485850b9a18e43cf87ab142227c41d98d9b8de2343c3c14d9985c2362c6374d978f661d2a66ac63d19a936563698c611b27341c3b24d918a762aea6c7c3a51a8136363228701190d362e4a5886d063921ce44c88729ac703542884d538e3e0f923e8cd53141a1f4439d4d5d874a1e0a6a9c7551993187c05480a500ca01a46a98cc90b8a172c31c8d5d1ac61ea45088a0913e236261d98d098de230a2664c61f1aa6332455d8a049993187c6a98d091402332450485230872341631e873b1276247c4838d049b0f07dc17f4d858e72360e5b587809b031cec6b9c937127225645fd4cc99ae633246bfc753142135ee6b28894999335ec6b985b713fa34245008d5313f2187c2e98747199219744ac8939120a318421c85229afb18f4598c6f70e6a1e0459889289af735cc2db89fd1a1228046a989f90c3e1e643d38a1113e2174c1d98523087233d46308ce10f0935e62e9865c9aef33843c04d758d2e1d326b9c61f0152354c052806500d2172431c8a0d1a1228042c28d7314121e7c50885230da610e43b2894b127224146308cf49ae734245008a0d1ae316146934d099aa6342403280690b9628342c28d67141235be63d873a9adb25544a98d6b8de21e0a6b4cd1517c1359e34e8d609a131dcc6a989f90c3e02a4052806500d218e42e28d611a121a4c5024d098152029431c89fd0ea6284437b80a90146174c3c0895912722414219845f087234226b2c91f1239358e3d286389ac310cc05480a308cd2e7e39c8b9f0a11357e34986669abb1e6c31c4d538a82354a6adc20d1ab31a543354d57875a1e0a6aac6c1196d2c6e05380a506522c6a3f8c7f1010531e663c87389aa70194034853b0b8935465f186169a9f339418e48ef91e223ba6a6c085135203a407181048f9f1f3c4a38d0c9a971cf45044d498d8219626a3caf90d6d35165ec876e9a8710fc20a4d4181e60c7269fcd150ed134f636986569a3702940518553065e346a69dc6c30e4934e62978ac69a6f16143b447d1926e1f444a58d2e9a6b155409c4d3393c203a419381389a630da43b44d2f8b0a3432696c7cf128e31ba695c7cf128e1d92694c6451409349e39d86d318f134963c08ce10cfd1f664a987d9128a31ca68fc63d1955341e5878944824302144d48121017e041230fcd070c3e173c2c28d1e9a471c8c690c953122f255448b4d1f9422344450648138eca204c4a24d1d874a0d6c1f94d1b81d204e268cc84d0ed1345e3b2884d0f013456606894a9a2733dc39d4d118cba343e4a987d9128a343636187648c3f187c04480850b6216dc2fe4d0b8dde342632286769a0f17ac03280690bea1d4c2e44d058dde19da5c3c0f3170d340e17082fa99fb031c67e4b378a6e2cda680c2e709e61cd267fc33b01d20d0267ec4170a3533ee0fb8b0c8c3f01a4032861f0bd617d42e24cd583ee196a492c54b1679187e30f89fd19aa161450889f50b9e249267cc6bf0cad24964928a090a621cf467bc813126524964928cf5940a33ce05480a319d7111434b854708c9249637b878112a625643ec87d1126624146758cef141224945be4cef8a621ce2675c6f70f02254c3ec88e9126633ac4f48cef19e3) (ReplayFast.packedGroup 6 0x230e4c588c2812f25bc04b48b992de22e245ac96d116901060178040806f259401b488d804a2232027c02f009d012604d80488097026c025404980720122025c0390095025e4b380968037006c04b40198032025a00bc017012d008e4e08022925b26f4011492b93b2008a494c9c90045247e4ea8022922b277401148f1936a008a472c9ad0045235e4e8802291a7273401148d19362008a462c9b90045230e4e28022917326a401148b5934e008a046c08d0045022e0458022808f011c0114045808a008a020c041004500de01b8022911b258c011408f811e008a021c0430045018e4468062801f22340074835911a20d2041c8e501051f1e47287c69163239445a48ab91ca22aa3f3c9150fcd1f2e48a87ca8f8b24543e247fb92621fea3e0c9310f8120c64988830901724c440548039262200a3efc9310fbd22664a188b09093250c424482f928620ba400c943100113d64a084f4908f25044234837928220da403c941100d208649c88208fe724e43f9487d929236ea24bc949092d02f64a480bc90ef25244694855929221da3fac9550fe9214e4aa88d085572264155427f913209fa3f5c8990fd5214644c887c902f226440b416791e2059a415c8f111ad077e48f81de8e6b24bc39a4829925a1cd2410c9290e691ff6495873489eb230c27a47fb918a13d224bc8b9092d0aae42a82aa8ff3214c155427f90a209fa0efc82b03bd1fd641481de82cf20840b340bd8ff202f23f9c7fb01791fae3fe80bc81071fd404147e78fe6020a031c7eb00c51f963f280628f971f9c031400f8f96003a3e3c7c7001d1f163e2800e8f831f0400747af8dee1eba43ac63d10e92b9601e8ae4928f00ac4a34dcb8c7a372a66dc39719b537ce19b8df29c5f1a7c5f24c378f5230da07dc03b01f506de04e81b6837702740dd41b9813a06e206dc02901b50b5604f82d483f700ac0fd41fd805607f2113c03d044d10ee01f843a884700b42114421805a1082270c0a109c1012601380488097009c02540d980520362716c69d16f934061948b5c96371e9c58d4c33806a30ca274c0a909d103b601880ec81df00c407740f1806203c216ec0a705b90b7e05382de839302940e4404f8082013a580c26b1601072e05281ca95eb011c57a410580860412118c0450461084e0198212839b02940e64233808a08ca11ac045046910de01a8436842300cc108449b80623402209c49b082538ae6e38dc2989b00d46264bf98d3e1d324a3c63d0c8e19243dcc00f03fa1ee44a0882c923b1cc417581fb0cb124160da83e09143174c5fc424b9142092a47ccd210f0522864508bc091b31a2c10a8c9e91432284125c24b079a2a0c1d28d0914fd228612583ed11b229f412583cd15061bdc4508a7f074a30a2450ca7d04960fb41e68a83074a0f6411b89f3130a1e9c54086f70f0625644ab895b1272252448f88f9120a251c48e88a114f61a7c5be48a18dee316431e86d3161a318411286570ece09e44504913923e244a714c4450a8211726d6c9390a5e36b270fc3c30f052c26026813890c324e4430490f926a1fbe4a4890e8fc7388c38380830fde250c3f18b091c3d389e218866e9c4b1cf4316c62d12691fb63f680829c471684710c37b0ed1387e3b3876506f60de42cf80629c3b0aa4153831a9c370f1470cc5d90f09385e068837b05f938560b182fc9c27303448d47e980c623943f44e1182ea18d2707c58b14ed24de18b8114924f03cc18f424b924e29f42228e0f04960ccc53f875b15061cec49b893912b21d743c08a770b9e174c291854114f12cae31e8a7a924f383c125833314fe0c94522875b15060b8439d89351292251c4938937127225643ae87570f0229dc5408d0d0ac62caa450c4011141383e3ad86f115051ef63de800e91431c9439182d50916216c21088e51141382e07984390a55380e2c58d0c95b30b540318ad910ad380603184210fca227e498889e9bfb0a6c14c831a9bf70d6c6fcc0c705f922764a1889c9be71a8c4444d01818205ac0784b65809a04ba483c38b0f5921a6142826690bf162c3b2468d9272218417d462d9292251c3b3424b90be29f4222869b04962d945be868b0d0a291453f82150dda0b8439d893312aa21a418f80f30a5214b4297875b1c062a0a125c24b174229fc3ad8a8314f61d5c540873b126a24ec4a4891f128e24743788dfa849718b453d885f14fa236453f875b0e7624ec48f891d0eae0b0434d844515021eb436985410e4a1cb437684d70d1a092c232462d94f61d6c42f8a7d088a236453f87570e7624d44a4894715021eb436985410ece0d6c1f9862d0a45236634d8b7c90bf08dc4f98985137e27d44c38d011bf2193c3508b6516fa291453f82e111b21d6c541873b126a24ec4a4891f128e217c48e8e0b07ea0fdc16082db0dee1cac26b8df31436380439d893b123e241c37b8e0d126e24e44ac891d126a252442f82e10f060f141e18dfc9c1b088c32486789be71a842a4804d038637cc2334e0b93ea261c1ad838b07120e1c17d8a8100ee07a421887671c131afc33748d98d422df453f873b126e24e44ac875b16fa1d5c46c4e078b9e197246cca830dee23643d647af8df21bec04187af078d38162e98d849c07173c6c24e018eae2a026ffc4a308bd34066808df89bfb1bdc392872b0db6015c04187ef1286)))) (q (q (ReplayFast.packedGroup 6 0x15cc0a081450286103c4ab887712be3154326847108ea1aac3de8ad319022adc1b281f3058609fa645cc8b0ba63b3a645cc8b1d9f29dc7678ed9950e3b5e2a38ac69dab13b42778ad29d9f0b8c31f8ece9cd3152c7344ecf83ee25644ab887d10c2204473fc65b0a020bfa645c8cd12b2232c645854705c61d1c3a58e7f09d6161c5988c751d720cd4510869114453ae6536869114dd39fe53d86911d2a29f2645c95f0fae2564436886105c6322a6c0c4eb0b0e315247bca330ba628c42c384eb11ed31d62998c7491ef26bc4ba89e305c627144ac89571042215443b8eb70c9a31542ba8573028205140a1847108ea1f043f287f106ca0efc1a740b39b0202cc51a8a91149207dc17188f7152a1cec49a863f1d7123de29e82e3146a07dc54c863f19fa21ac4ab89c5077a0c74365c5cf01e62c12059cd811cfe02cc5258a470ba628ac7678a4f0e7618fc4f389b312f213dc49a893318962da43c2878107820efc38387f1113e23dc00681ed0cb2196c365842091ef21dc769873305e20d3447b87c09da73adc43e8ed189e61f02767c5d30a7a19744ac886d05d20ef418e8e4301e6087c294844514993b3625c8adc9d97313c17f80c710ee146467e85850e5e15d2763c2391c8502ce73f8d81016628dc51985d31d8e28ec29e8ecb19b228e2765c53d0c7e0b8c380878112b221b466f8677087214a4764c0f31d153b1e2e98ec19d0a1cea059ce7f1b020b8c0598ec10b9e174c5438a8b0c7e07dc29e8523087233f44818cb11d8b36445444ec181663b04466c1f711993b0e50189cf15b93b0654e853d0e8e1a5c27ace95153502ce17184f71a26174c543898913ee18fc0fb873b126a312c627887d0cb2196c17d82ff01661b2c366840506ce13d46404ebb83ee33f273fcd811cfe2a3a75cc53b19f939fe5298a3f15423ae4555853d0e8e0b8c0fb863f19fa240c34b8e7e99fb312c627865b19fa0bfa75cc2e3154228fc0fb8a0f134213dc39d89351896313c17d836706ca18fc75b86590cb61b2c7004d819d4a36042e78ebb1532271c4c689fb146a2a1454a8a490bb617746c88eb915253aee6c085cf1d4a3aec2e98a8b1b222a2475fc7011d7b1cec62189329d7736042e78ea5155626844ed8a0f147e2a3c52985d10baa36445538eb98e7624d40ef893a9d6f192c757c4f110f9077e57382e30c8a21f427984f11d5e19e438287f10f8209840f581de9d5f087410c8ab89b033a946c089a314222ab45298eaf15561cec49a8c4f05c628444d184330a76146c33080c71b9e0bfc3718eb383d219b2755c53f0a2d36067528eab152a3acc6c08a929d573a947558aa91d6636045524eb38d26309c75b4eab9d56293c7598d8114993ace34989c512b230bc39e852f0a6e28542198b3b088a146c08f84629d5f10cc29d85171b9e1b8c3334eab9d562fec4ac8c2f0e763a5451d4eab9d563abc7588eb29d6f1e0475ac6ed17cd3ace2978db705c6281432e895910c210cc28b851b1b9e031c37182ff03d219ba757ceab0cba25646178eaf1d63364459d8be709a6067c2fe4eaf8e7a2a8a756ce8f14753aae32e8959185e1a4c39d8aa28cc3198428c4ea986ca07cc17d4ea785a63262752c53d158d3a8e7388a749d4313cc27881431571198628b80c70cc20bf41ad877a9d3f0ef47214e9d8a1a0bfc74dc41703d219aa74cce9515493a5e3eb895e9d2b27141de821f1d2733947214e91949a087c7214e8f85a60f7a746c3350ea13a2e1de831c966319145984e898d221a12743c73d1d0b24cc5b489c499170eb41ae8c8b1b553a0e1e083bf15b93a0606d87c5100939f673e89c49cff2a9c10f8ad69cfb256417488209cf705145684e798aae39a273bc8030fc939d6050809d0c3539ce170887c93f327e400d80170032230a72cce59126939c61ae8e6f85a624c2736c645153539ae211800f114539a619a874a9ccf256431f88209ccb214c57b8c550d6d398e72481469cc31f0440e4e5f90161fc272dc87d12ad395e72d8e569cbb06dc3e588269cb70b8c72cc63f10f9395e4ab89c49cab0b8c5bf8c4f10fa0bfc6d586410c86035c067836515a63204729c5991ca3107c2844e4f8c8a21f2726c823036d392e42e863f17e939266038ab69c8f21f435785729c8b185c40d859915b9250e1ae89429843308454a4e4385d20c6a720ca950b162a2a71fc4c5099e119271ec3a706c60f7a71dc4df09ba2b7271cc0eb072a0c2271bca990b162a3a117c22f0d1d132e26784cb082938d6037806b0b9236c2719c047008614a2718c9c5142d36ee0da861898af191462b49cd938a27324eac9d51a3f1b2455049dd954e276637786b493ab272455049d18c7e34f24e6c8df14a9272631f8656938b0ef43c249c1877a0d3a4decaa1147e347c55349b9885e117a4daca910a6e28824d8c51b02ea145a4d6c8c30b1624a24b1c01d12c526a669887650da6292a4d3c3690da6259c4cfcc650ecd25be02380450d1d259e0fb8b1492c7038c4aac30b06120a3410849498aa635d24a1c2e303ee0bea4a0c3a707bd24e62a9896892630ba41d3821f063630d41ef492f83ea2c3248ec2e11239008e4c38022925b260c496492b933e24aa494c98f1251247e4cd891e922b268c48a48f192f623c2472c97311c9235e4cb88d691a7264c46948d192ee2342462c97f1189) (q (ReplayFast.packedGroup 6 0x3c9c53983ad06ba3ce44a18a9f0a961d1c3488e6f15493ce66278f378a960c52793c561147a08f47348aa8862b21ac4ab831d0f0a0a9e0798ba4847b282c4eb85310e7a24d4627823d14e60eb418a8c84847b267450583d913ae041c15383bd04790a9e298873d126a313c7548efd127a23bc4998b6903d60c5479383c1077e1dfc1534f358eaa02ca799c35d1e093c862af8ac69dc70b4c4a04e4597ea23d432c4c0f8a92303a153c5311e4206dc722423d85c614c439e8935189e0bfc06a80cf1d523bf459f893d11de24cc5b4893b17be21543c187850bb2175c11e87ed156e208c6408ee7036e3b8a11ec29d05460a9c11e8357029220743ef80489e63026c04f82449e5f1bdc5514f2d853a0a9c11f4f2b85462b72770cf27062a0f041df8707080f14c439e893516fe3b8218ac5310e7a24cc5b487850bae17643c18935189e3bf442a8b7f03d600ac171840703e600ac7738314880f3c9479584ed0a12101c43e4f2b8f8a1f0440f87f102920a8c1ab4f298a223b5420f8c809e4f14c439e8935189e3bf44998b6916fe1e043c185d90bae0efc770c7ed0fe22adc6408ee708323c943e04e55989e312c29882e303ee3b8472a4f2589de033c66e441989da10642844e5f863a387472f80fa9e4715242934f21904620943f68ee71e3f015c30a4f1d8dee29ba78dce6912e53c661ae8e8e9e2f03ec18e4f1599b22a6a789c4df0c313c460c1831c91130cd44444f0f8abe3362786c54708cd3c2e3928723059238ea784c3df1d8e36aa783c4ed0c962082782c0d5120a068c17e446b875a11ac3c24f038a8e3362780c35d035a0f8224bc215162d11ae4ac88611dfa255c42a82e3075a0d747248351069e36ac17e80af03a6052440e881f10621f043e581fd083a166423586d509be125a77ec2e306ce3af606b82fc9c93257c3eb895710aa256443082e3075a0d741a8834f05fa0f7c0578149052e39225dcc0b317721d5475e8aac9dd7006c00b80449d7b3bf42e78eeb1d793bfe17e815506a13bae54087011dd53af675e8aa89dfb3b045544efb88661472775cd911549399e36a84df0e45219e0fb88671b55392e0fb865e9a73218461782fd0e7a031c2978518977302cc3aa8a81147a2ab469c85cf0bb2175c29e8b33160a03cc7258bb9153e1a4472ccedd15492ee64ce8a0b13ae0b8c0fb8bb914e639e451383bd15820c744358c4f19fa0bfc320864301921ef418a4bb985c62ee2725c2e312b221b47454d399a722a7c7528a809a73233451e434d8546302a161c9591de102ce05982c314a629145248d39149e14c439e8a451492291c2c384eb0ba624d4499887716d215d42b987850f020d34357887c9a7329145248a471a723b5c5254d3985d2174c4e284eb1ccd0b0e05982c31a722a544338e4a9caf24fc39d4e4b94f228d45428e4b152213ac4fd898d138e2a641718e571dd6176c2ee8e5905fe07a439d893512762dfc0ef850f15263be620b8ef78d2619aa72cca8514f213ac4fd898d138e0b8c0678c0d12b21cec49a8e5910f93bd63238649157139662ee85db1d6e19343de8e589dd7344c54c4e57946a3aa44fd898d138e2a642c7859315b61cec4998e5716d2176c2ee8e599db62ada72bc9fb138e2a644998b690f0a1e041e083bf0e0e2ada725c4eb05c6396439d4d3981660b0c53c8a8509d628d454c82e31cae392c5488e71143e035469c8eeb10ba2fd43228a930d222efa775c4eb1dd6142c4638ef396d23bc63788ac09dd70b8c17e83670bba176c2c785671dd539c62a587470e961a4419a8a931ce229aa775c9fb131a271c17182ff03e62b6c55b83bf04be1c241ab87831dcb21444af4e4b946a0b8c72581f705c60bfc4a180d514d639a450f4e57946a0b8c72b8a911dd6287c06a89c512b2218469c8ee49ddf1a44776c6f715253b9617f81e91dc93bae2a587470d223a545494ee596622a4c32e869112b219ac46584170a190b0e17180b3058626844ed8a0f147e2a0c54784eb0b0e3b9455585310e7a24d449d893d16fe313c43b887d1aca23bc63a850b0a123aa406b80cf080e3bac2e885d51dda2a847778c850c9a1f145698827190206dc245861c9ddf105c50789db134207a40f5866d15a61f0435f8c810fe2122c37a87229ddb07dc72a4eeb880e15cc2428c810c9a2b4a772ca830b0e13ac51f8ee51dae2a82774c2c10e553a8e2a587470e961a4419a8ea3154d3b9617181f7081e28a42a5874b066a29d447bc3a712860d7462788911d1d0b0e17180b311ee0b0c76085d30bb2175c53b8989138627dc298873d126a24cc49e8b7f189e2da44778edb156e1fc43f688231dca21f47548ee718ea1424285840701ae033c56d87c10916075c30e8c85036d3b9e2ce859915b53aa61718ea89dcb29dc29889f71386262417184ed09de1f040f58c8505fe36ac06b80d509fe0d940db8adb1dc7137c30e4ee185fe3b6639785010cb5322e0f0823085870b0c4e285d314ee2a2c6458ed89dbf152c3a3869115123b7637b8ac09db70efc767c7090f0532a60f581f31951322e2e985cf05c6322c50e854b0e96149c19a80f314d22ee61de831d1772250a645c1f701aa0bfc4318ae70a8e33642918a89087231825c2cb830a21103e06a8b8518e90b0e4ab887712b20b8c6458a7f1332274c5038a8b09d6161c2e988210aea) (ReplayFast.packedGroup 6 0x2aac1b48d31168a218c47d8a830aa6161428b8417155e33645508cd5154d2d162c282e31eea0bf246dca8305c60da44338aa11f120da44338aa1150634c42c28f6306d22a0c4338aa105c63da2003cf4f0ac202cc0038a35077a27ec4c689c705c60da446d894b128a21845a18b6905fa0d443c18785180a05540578709030e302a46dc2e306d234c43b38495168a169c0ac816306a20bf443088788b4f169c3e588da91bb29e4171836910ce2a4446e8f899296218461782fd0e7a3e1e0638f838a5e3db246eca7906d2219c54889fb131a0b8c69887670b0a23740b182fd1ec72e7449f8f630e79237624a85a711ba1b4403140079e9e158405983bd000e3e0c5184f85803223427c1c97513c60b8c1b48eff1f061e144ac895710c22f5c42a8dab1a620d3c13681d30b3e1f944188ca503f93e0e77f89af13c60b8c1b485d90bae3e0c4a5894510c22d0c5b482fd06a20d3c3c180af06993e0e2eb85d90b9e3bfc4d7897513c60da469887670b0a167c3008f2b0e7a28ec7b5c53d1666145c79bc44d0a453cae17189351266313c42a8b691b560d3c3c1827b1e551fee00c891e800f3cdc2b082e306d23bfc7888adf129625144308b4316d22cfc17e896706a20d3c3c18785015e17640a4881d1006036c38086b110421fec0038f7f13fe280c3488b3295bf34c42c282e306d214f46da8315018e2b7a77fc2e306d23bfa788c56105c60da4788894b128a21846178b4316d22cfc17e8351069e1e0c3c280af0bb2052440e880301b61ac441087fb000e3dfc5038f5d8a6e1cf2788c56105c60da469885850b3e3dac7c1878512b2255c430886d10aa2cfc1a88f111eb93e0e6988f830c0209944cc4f839a6218047bc8f7d0e7a274a79bcf7b05c60da479b8eff9c46252c4a2886116863bfa79bc9f3130a158417183691e6e1e144ac895710c221b45eb8855063a34c41a881830b3e3d7279bc9bf13e626142b082e31efa3dfc5eb8f3714353e067118c651c2d3dfe2eb85d905c60da47be894b128a21845a18b6905fa0d441a7878301920d327bec5d70bb20b8c1b48d310ece167c5a28adb156e1c243c1895912ae218442a8f5d06a12d161718b449cef39dc06d4f7b93e626142b08a7f0e763de61718369126a24cc5eb8c4f10aa2da46988e2306a21e142cf85d91eb93dde4a788ef0c2d3dc656d8f71156d3dd60638db49ee71c1c3f64f718bae106402b859f1cba186a000c029004e000408b4f6f886619ba7b6c4330a353dae1718369140e27cc43389ff1ec61cf449a8c4f1ed30bf47b3c0c71df53d964328c41022d3d8e2978aae9ec307ac5684f5d85c63aa417e87cb015e207c0a44b9397263aa27a7c0b31e9e2a6451f8ea38b3634c44a58c2f10c20b8c1b48cef05fa259c55580d515423a8c5144f558d3a19aa7a7c0b3077a3d3c51a8f5d1eaa0b8c1b48f610f0a39c44ac4f6185c60da40c3835110f239c643082fd12ce39c27aaca350ac23d844fd898d05c60da43848f550f053d8651a89fb131a271c2b082e306d23d7c6028f5592b2255c4308bd710aa3bf47548d3106a2168c7aa881919013d7e17183690fce1fb440f8f5f1a621d9c2d185a519022d167548271168a21727afc2e3129625144308b431eaa0d427aec2e306d23d6449a893317ae21545b487671eb70d3c35487829eb31cec54a4f4f85c60da42cd8d31128a2d0c5b48351069e1e0c3c282a31e3e3d3c4a5836910c20b8c17e84fb0d6220827a7c59b1a6225145b487850bae17643c1836905c62d0c1a782a306a2253c477894b10c2232c5eb856117d23d4c7a789e3135e1f9c55b881f0292035c180850b03a63cfa7abc0d706013d3e4658f530f0a17643c182a310c20b8c6d58efd1d520bf40f580d51e6e3d3a78fc5d70bb2166c698894b185e3c7c6778a3a9e3f166c698894b10c215841b48f1f0a62274c5038ab7180e3d561718efd05fa033c0a44f5389de033c2854f1f8b3634c44a588cb17d2253c477894516d230bc43082e306d233bc6d58efd1d520bf44e98a0703d6033c78f4f5195ce1ff27a7c9df13563c7a7a6c2e306d224d44998bd7189e34c43b38ea91b563bf417e849503d6033c7a5c4ff0fca1f047a4c64b17e93c7e11e84198bae3c7a11ec7ed08322ada059c0b3047a1d545284f478dee29326b6cd6d111d3d162988f43877a3cd279dc0ad06393cd639e8d6d12653b8629887ed156e3b9c7708f3f19b93b8606980cb0833320420c87bc9d27190c32087bc847b02cc11e8755152d39c654880d51ce2287a473c7cd11ce177a5dcc18b063908f60598bb91e6a28f4556823d144e3b8455480d5133a282c4eb82e31d260bf442e886516862da45c58f3b03d607cc4e285d90bae3d0455b83bf069e0a8c3c14f419dce31d479fc4ed09de1ef279dc0d505c615847708aa91d260bf44328c4110ba2da45a185331416275c1de8351069e1e143c181870546173c2eb8ab7180e3cec79ec11501e6151c2934f3b830e06c4302814909de103a749cf3b077a07dc54f8bbf0d222a9437b821f1d261e0a79dc0d505c60bfc4328b8b10ba2da4564836506ce14cc4ce8a0b13ae0ef43c287830bb2175c18e831b1c3a03d410b8f278fda2adc3f887c119023b9c20c4ee181aa14cc4ce8a0b13ae0b8c2b0873d126a313c77e8ea905fe07ac770423d947a0b8c2b0823d1552))) (q (q (ReplayFast.packedGroup 6 0x3ae606a8861167e26ec4f788cb0a660bfc7d2841703ee29b40f48fa90cd62cc475c4eff94de39062a38aba9a830eb40594c0b9c82350454685d31af2256443682e3077a0c7474a80f3181535063d880071a82257c3eb8eff1e170eb478c4eff8f4e256443682e314d2174c1de831d1d2a03cc59d8a6e9c9b036c3ff8eb715a535063d882e31c9a0eb41ae82d30f0a0f7c2e78893160a21b46a04e4d800e1ec43d38e4c9df30eb43c24ec1898613a2726cd7914d139061de87551ad6256443682e3063a0c6c079821f18172cec5524bdd8d7e3c2a46ec553155d104629e8db50a2e3dac07684110b0601cc5ee47b1800e3b043b087b111ba2a541b482e31c820ef453f8c0b0b3634c44a28b4316d20d441a787831e221e12720ca0713a6266454a8a3b07b20da41718ef9151639042e98c1f1a620f041df894b128a253c430885316d223bc58a82fd1d52259c0f580c7153a3bfc7c18e4c9dff031c7af48dd9d823bfc4e3898d13f628d478f88dd14f23d347ac4f1f877a3d8a46ec4f70ac22372788c2a31e3d3bfe6138ec11e2226bc4ba89e3077a1e1460285d90e763bfc1b4893517ae34c43b3859f1e553c467608f331e220ef460f8f7b14ed3cce2cd8cef17b234c2788cec1138a174c77c83bd0e7626244fb8f789df30ef477f84f7077a3c42760cef112b230bc7ac8ef112b221847608c2714fe3bf451d8ea910da0b8c7cf85d91df228947d183bd1e660c6a77cca0713a626644ad8d6512b2218446580d50a663be417f8aa303d207dc7d286f7153a105c78586bf0cd93e7e51d8fa71f3d3ea665484fd09be18527d3ca3b14fe25644308efd05c63be4512895910da0b8c7d14ef9940e274c4cc895910c2232c06a853305fe07a40fb8a9d1df23e96288850d0b3232a2760cec10ba63e64554875515153e8e7648c0e9f2316347c84fa18c7e2a727cfce951545361e0638d869f3b0eb47cdc35d12093e666138ef09f2f1cec5544ec19de23b0451d895910da0b8c1de8e95063a2a8c7cac0f316753e4e325887c9f2305042ba4f8f8e022a927bec1b70fce209a7bac61b091a185a7b5c16b018203b2799c21f15452b2e10f873b1596390a358c0b7016a21f435883569c2b0b8c70a4e718d262f9a1a6c2e305fa0d441a780cf030e0d3270ac3671c2938de1ab835104de0a8c7738ab6991f125456d447385c60d9c64740b385c63cca02dc73d15de3bf2003c0b3000e294c5158a491c6e291402d8a470b1611cc7ba895912ae21b47b54473949e309c7ba405b800e02cc5298e37148a279c4d98979149228ac2b08f7d1ce225644ab886d17ae21543f78f6b0b3e168417483bd04e22b6c640881900b60c7472180f701ea2d1410b821b06a22b4c55b87630c961c1c23986b480b70ba41de8271142a155c02d427186d61d9c138834e80b728541de85a10b3e279c4bc8c8110321d2c1748335063a290c5a2805a9f1b0f041df8ab69ed72f5c59983bd1c86087c5268691135139c600380b314a638dc5228f7d1ce227142c285cf1ed539c671b8a451ce2252c4368f8d138924be36f892e9f1b173c58280f31d170ba47454f8b875a3bba738c9c51ce22b027bec0071efa2564617873b149d3df600380b31efa294a7c4c785077e0f043b487650c2a10641b58f81891e2b721a9c34f06a60bc40a44f7f8aaa2aba7beca4f1c6e29144e28a2b0b9e0ba41de8d91149a2b3610f8acd0e753dd65238a491d47174c4e24e718ed21d941b5836d1ce138de71b8a4f077a3a8c5eb82e90a8e0c52777c36312093a8e5248a2b1c6e293c1de859b13ce26cc4bc87690eca0dac1b68ea30a663bbc3c2895912ba232c43688ef0c2e18542478c8105d20c747218109042e3b542854f6993d2005c00d801911e13bbe5248a2b1c6e293c75185330b361da41b6836b0eca0ef44f389b312f217642eb82e91ce21e0c4ac88cb10da0c7472180f5042e086c11e4e719492175c2ec89e7136625e47384ea3942a166c5f08e69148538de524859b13ce26cc4bc8cef0a6224d4499893d17ae2da447787690eca10641b5836d1c6e1e0c3c285d91ce31c2456f4e3793ce26cc4bc83c1077e2b7e55b86cf15b5001e059800715be28fc7388a831c6e34c44a5886112ce2a8446d8ea5155539c67518a989c1f166c7074adf800e02cc56f8a3514660ef460f4adf800e0b8c059836915be2a141de8e7110ba2e745a18b6912a20d443c285671a6139c61de8f631ce229e4171836905fa259c0638a911ed225145b487831dde2cca7b4cd310b0a36d2738ca8505c60da42c88d311ce2252a7b1ca85152a34541b482e31a621cec76fc935126621545b483510ace1e1266ac4330cd52b7e00380b3077a3bfc60f8989138627dc7bc873b15162b7c42e8b9d16d225447be878495bf307c4fb89c313123bfc66a8967150e3b7c50e8f7f0f0a255c5eb8ade9dbf307c56f894516d23b7a726ce750832185c3f6815b1c993d7e7c080c91f06174c20c8615156e2b6c3de848309e215ca7a7c171027133561718369077a307c4c489c313ee29dc2cd8d31128a2d0c5b4834f0f061e1460282a30bb23d7a60fc58b0ba634c442687849817166c698894b128a30bc5b48cef183e1e125a2c183016a0522003cf4f000e28fc17180b306d2236c5558b451296218417e89671542031c54185531ed92d165418a3f11b6) (ReplayFast.packedGroup 6 0x71c2ad865d12b220444308fc914fe3f4c54584eb10422b545988aa31ce21114349868b05761c642f484e50c713f4e2d685e50c6d3f46270806311813f3e2bd8573028a05042c78ad095ab281c4e98999153a07dc32086431f9a2b527abc2e306ce3d5a56ac2e31d523bf417f8ad519013f3620f86d51c953f2e4ab865c8d7b0b8c02d81071a26282402786bd0f0a256440888610a823f2453f80d505fe07dc54e8755151613ac5988aa31ce21114349868b08ca0aec27287188d7b344c50389d313320b8c378878112b2255c408886110ee3aa42398fc914fe31b41a383450eaa2a2c27586bd0aea121c23a8e829f9316dc7e28fab1ed62a727e3c58f0a113ab602d8ead1d230ef4378878312b2257c61787d71d213f162a085b7155d3eee533894314f53bce5348943150d3ab63d48ef31f2d2aee2a08aba9d231cec538835d1d59016e7a2805b14a628ac74885cf1f753f0e7db8fbf19023f062cf86d90ec93efe2d08fbd86da1da27ddc5470a4610e42228a4d0dee0ef47a64e9180b63d145298e9114553ee644f87e49f6f0dac7dac6db0ecd3a461de878512b221b474884971c852e4662c86d317222c327d9c27b0ecd3dfe1b587669e9b1e0c4ac8cdf1e9938de29882e9063a397c27780ad016a38dc66e4f4580b6293c5248f7f148a3d145294ef39de624ca7d8c649043219e27d2c2cf1f471b1c3924f7f80b6293c39d805b14a624cc5b48f7f0b9e364476e8a4c9eef22747bb8ada9eff19745294f7783ea377a763c3ad120904463498c6680b71ec402d8a3f0222269c5504111947e04445558a991d8e2e744a88d310b0a166c46e8a829d8f28fc0888aab06d22a641718b151eee2a0c2cd8c6d1a6228a44a5895110da1f5c71683351d8e29d27bbcb1503d228fc08888db15553b1e4a083a71d8d3d2e7bb8d309d9723bc30c48db8d3a3352088ca991e66236a02dc7b1000e2ab4088805a9cab1f7c3f24111947e1e9c53a82d306ba0b8c4a0889310da0e9c18d8931042a2c5c553405b8f6228fc50789db13422a64555811115061cec49a805b1caa2a825c9c6150302187202dc7b102222a64555873b126624d46278b7f1506016c003486789be124c39144ff8a922aea02dcaad147e14c402d8b93141e276c4d082e30ee2219c06784ff1d962fd42848645082e357c5534ecb89d635b2433c2ff03d23e9420b866c89ff13fc433864d17e9219e2cc8f4a82231ec4556886702213ace079852690cf1ec455587b11532173c3aa8a8f0ba217547d141118f622aac51f873b126a313c55684f713b62684171811114523acc55081f710ce0bfc1b38755151e15547658cfd028a19043218e809d671ec4514873b126a313c17180071efe1dd42aa84330a36031c75982fe9eff1ec47bf8a2883bf031c28e41118f6228fc555873b126a313c754893d11de24ec5ef89db13422a64171853708e6077c55081f705fe3ec42c286170c2a06ac0888c0b059209127d8c73b126a313c17181f705fe031c625851d1ed7105c64e41df8f622a6451f8aab0e7614dc2198a11020e013c49e88ef1ed6077c0d586171f5f16147d541df9342283c49d893d11de24d421989db1f5a161430a84d709ba14ec22f844503bd3eb62198fab8a76145a0efc1df154d3ea631e8aa69f4728fc39d893b126a283c4ed89a11f453e9e29f85189f47077c6c88aa69f3f155428d4ecb989e07dc17f80c71ef63b2c5474f7b8b6214627bcc3bb156d1af63f788770af61cbc35e4f6b955a35b63aa8a8e8f6311ac00387b11ada3a6454b4f6390c20bf27afc55f12d1374e36c87229adb0d0c3d38a6b075a0d746b68dd288d711ac74cc3bd1d3235aa79ccbd710d531966328d309d330da44ab8e4d97ae0c4a724cc6505f937e65eb83149b030b3c36d872488232c146da80bf082133a61b483129817028471d4bdd9bf21462235c7b105c6001c5ee8a3d13c626bc3d38a2f075a0d746058a3108d6173c2e985d70166284c2a5852701e60c5418e8c4f10aa21cc77e834d12be1e0a235c7a7145e0d741d689af12ea278c171878512ae215443b834f08d63604519446b945e26bc4ba89e30ac20b8c1ae83ad0f0a255c42a834f12be1f5c4ac88611b563c04136846a98172f7451e8c0b0ba61d545194c0b89ee2f7400387b1147a1e9c51783ad135e25d43c2895912ae257c43087d71f3a1d5451982e306ba0eb442a8351028a05041a78ce905fa07647264bdd8f620b8c0038c0b17ba275c5058a811d3229cc1d6835d0166289c78485d30bb2175c79c854b1dfa3924560831510aa0d32784c3ad06ba1e144ac895f10c221b43eb8f089d333bc44ac8cdf1d32173c2a385230872111455286f71e9b087c33f4e999e9a289c74c8f59866a3c7a7a6c95910c2232c4ce8a0b13ae0b8c06a853308e60bfc0f481f71f4a2a7c788c4171ea93b2634b8be697bb1e9c5ee4eb9875a0d741698d6d07bd2f765ee8eb912be1f5c785895910da0b8c50c8f110b9e152c76485269e230ef47884f2b914e10ea78fc55f1ae93c464ac886d05c63a5418d849714dd3bfe79f887c9d7319742e78eb9075a35aa75ccac10dee3bfa5eec2e31de225644ad895d12be232c4308d6511de1f5c7548473167e3e7453389ef1376035429982ff03d207ac0fb8fa51e8229b420b8eb90bb2175c55b86ff137627bc34e8bdd0cdd)) (q (ReplayFast.packedGroup 6 0x41761e18e1d0f05416e00a8013002216142cd8db1004541662d8851c821f06940798031005e14bc087813112e5415e1d9831a8ca32f5c3288764a0ab13f443e45078a0e0bfa328cb7f10fa1944284505383ee18fc32c88f511fe23ec5fa8b9d12760bfc27d873ea0a31f74024504f888a265a826c1f71913322439d4953806200bc09c8135034a03cc4a9504b8f563142824ced5105a07ea823c06b006200bc81750458c82190c5695043866e1d2a820c2d3047d40fe37b8de8a07b17ec2fc83cf012d267e4cf82fca07715643a35035a06a13d281cc697132d40de3d5855918a140d634f86992067264c818cb9111ad40be09c813503220732760c035005e01bc2318ec108cd1c5e0498716a05b0aa456e502b883e1074568502985a62342813cbf5128906560ca81cca04b0e743bd828f060d408e29c8518a04307e465b501f865e40760748308a0370e741cf8076a03313ac2c38c74a02f031c28c501594ea0e9c5324cfb85c218f467d847d043e23d41b98b0f159219e418f831b03121eba809ca75147e40461b18e6e9c27384c391500f853e0764131500d841a19a2805c2d30e5540261b981f71ffd362e1d982e11b162af2803c63f0de2195c802ccbf189624627ecc63f1fb235527bbc4e11eee22f2801c377035e0f9a800c7670eca0ddc1ba848d1fa13ffe40888611ffb1964690c73105f5314e6298d21197d3fee24284209ff33f6432b4ff393fa006400b8928959f07c45674d9586f21b7c3b34c698c860b9443e4b918da618f437b8b910f0231a433b88751b2a240c66f802d0922312c5eb891b161a1d9c7e4872302ca09e403180570c0623042704c698dee2e443c187810c7a1b4c01f84bb1fe6246c48c881119be2f5c586865718d231643b284011e5612440e8889d0f7a1084277831110413fd601f8ff49fe71bdc5c88781097600fc3c18ff3031a18f43698fc90e461fb43e688bb115a3fe432b88fb129a1d94246860309c13fe625d8ff7880210ea5c8c6f70c7a1b4c4ac895712b6204466f8bd71aca2c3432b8c6918b22e443b287671f921c9413c81d109220a640b28adb0fd2215c41982d5157a07ea7facadb1fd53fce37b86d3054a0a6c62c89010e493fc65648bf5063a0c6c32380f501ee2b925c1c3690b220bf45c1850a9fdf0c9c5ae4fed8f4239a20cbc19702093fae25d8fe9831a2ada7f3c31d054a0c7a7f1c0c905ce0bf25f5c5190a3605dc5f54ad78c8a2b5a7f0c42f1f553f6e00c801b00853eee0e381389ecb176c6094f5b806200d428f4f17882e145a78ac2ff16ee2d52779c5db0f013ae627585749d3302fc0764e7f85fa141439e4d878a6a035439e8aef95de0bf26a7c1d703f92e8e5d18944907f21e44ac8f5a804f00a4013883f167e3d944b84ac78c8e2082144c28905b913d674c84f492871b4c39148518b2a165c7414807928a214c2b9466190a2254227ac05b0d7a13d451e86610ab2201a411cb8b1051201e17186f1077a1e0c4ac886d054f0a9c18e466185c6198451783ad06ba1e144ac8861100e15742a78a1318da28c2403c661145e0d741d682e30f0a255c42a835112be1f5c4ac886d10c217fc17e83e1018e0554057817b1d2228c406a81b91046201c78b46618a8619744ac886d10c2204417183bd17960c740798c311466198451884eb1662208451c863f0d2228da330c5b70cc2145c7b58a3689eb1af402d84f51cfe250c75c8a72928715643aa894310c6313c47d88911e162b1c6aa8a6c92871e941718ef30bb617745638d871f7613ac6a783ad06ba250c78c82fd18da272c4ff8893111e033c4368b691cbe1e0a6a7c2e3167e27bc4dd8a6d03ee3f6c17f8809156e3e3406a80cf01f6353c76d4d8785c6361c1ae82fd018e3a426c3ca6d1b0e3a42563c7a5158d3c261d68f190dee2e8c44746618f4a19845994ef394d23bcc1d68f191672223c58c8a889d2b16ac28c4e7f8ab23f4c1de8ef112b220444368e43043e35543d58f1489eb1af402d84f51cfe3c245394e7f8ab21e9473f46618b6e198273fccd91e123a5453744f58d7a13d402d48cd9cfe21f227ac7ab0ab233647e988cd09e93f4e3d58ac38ab22b1a35ec6bd14762b0c51783ad1a112b0e35e8a3d00b628ec4d789e305c617fc7f085cf0a821d5451985db0bba3f4c51b8fe3146213ac378863f0d8221f45fa891912ae23d43918edb102a2b0a7f2c8bb09c13f8e3d485b70c66135c37886c11a453f4e2a08fc5146213ac2918439088a3f4c51c4fe185c6016c7f08a311fc628dc32e863f12b2255c43e8811185e327427c87389fc715043aa8a3309d62cc451c8e71088a1a4c34582bb0e3217a42914fe18b6e3f147d58a37082e3f7e64e8fdd97ee19727edc1f705c63aa477e82ff15b6033c7e68e931fb323ec3fe4fd79aca1c8a7eac039007a272c0fb82409f93028404f872a85031b841404f979e6207dc4ff461f8c3e3e5a756c031006a261c2db851e8c3f0294054861f0c753a462db85188d7b3a4475682e300b61af42e78f9915523f5454e81f70eaa2a2c7e48a7f09d618fc3608e449f9315042db8fc90c661bc43608c4b09ae24643914fd58a823f143aa8a7f1516148c2758439088a2a8c7e9c6450ffa2b9c6584f97814a02a431c498b8eaa262a6aac1f71aa91af675686bd15ab33dc7cb46bd85c6016c35e8d13144a) (ReplayFast.packedGroup 6 0x4c012801101aa03240118147053e20fc461872f09e236c46db904d0cb62b4c2c285b70a5e09f424982170fea263c20c8adb06360a8455b4c49878a0c740c58784983f1b747258b8389221d92268c4d11a4d262e057814689a307dc170873b126a313c17d876308d718fc826406d87de268c23584d100d920fe1708965004a21f4634864115a603d406487ea8d7b0de47da4505878a03dc18e44d1802a004c008806f0a82134434d86a12065134601a802f002a004c008803308ce118c26b844511ae2e4437b89931c12384a037d05b131d01b62358d2713261d84036803500de00cc35086eb0cdd11ae0038011002600541a6c75712550a7e01a803120b1043629d851a800f0fbc4bf810d000e0a7c4b989a3002a004c008891f125641fc478834d08d6263c0e38031005e151409c83310d7911ae1de896d12ca0094298873d126a24cc42a8b69159241b43c18c051c6d0d360098011002a41fc47889a3077a0ba4018802f00460a8c4c7846b06620d3418e80f30a7e04d21a6c873127e1cf42978db68547004400a801300461544756429f802a004c008891f12560a8c011829f131e14e475642a38022004c00a892b20fe00540098011123e14d447889a3077a00d40198b6f05461af44cb8d5913250a8e06a8535077a0ba44b68965004a1cf449a8933189e2da456482ff138a1e0c602831d063607440c58e1d01ea2adc7498efe853f268c01a8031002a004c0088f5d12662da44e285d309a1060e29e8db6800f151c0098011002a0434495907f0f4e0fbc4d1818312fe1d2c1998006830725fc1de82e90306150c0098011002a1e9c14f887d10d60c6c10a874b0666234458b821f11ad0a7e3d3863f0c8a264c59c899684e30cd41514183830613ac4c54183802a004c00880230a9e3ab2086c97f07de0a7c086897b030641dc4cd418387de04344bd89a303061cf449a8c2f17ae09c2153c5a30ec909c617483bd006200cc186835b107e1d9a0c1cc250a5e0ef41748b6915920a9c4e2410d8bfe268c1de82e912da259400a8013004a00441b48b83123e0d3408682fd10ba21845b48ac91686252c3c189c5180a0c7470e835104e234c43b3818b0fda12540ac8c80821b0da41de82e912da25942828d311892252c4a2886d16d22d0c18e8c0506a202b408681831cbd14162978015002600442c285051eb6008a1a6c369077a0ba44b68965004a389439e893512662f5c627885516d234c41388783138a301476f8e15092a0d342d34b838a861eac17989a317060ccc27a4b838ea20bcc4d180150026004481a42a3806200bc7dd429f87de268c4bf83bd05d225b44b28015002600444c7829f11e2307c1b4905b1a6231244a5894510c221b45b48b431c3630141a8834f05462adc60382fd063a05545a2429f87de268c4bf83bd05d225b44b28031002a004c0128011006641dc185830d123e0c9c1ad88e50a6e1cf449a893317ae21545b48ac90ed23efc138834f1c36301418d859f19020a7c3f643ef87de40f45c143e986160fa41864ccb880611e25c1c015002600441f787531706247c3ad875912fe17ac6654f1b90e60c7a665c01100260054495898f1c6a26b466589869707004400980150b9e01b403587a120ee1d6c478897f07461d6417085eb0022005400988c320ee23c4495898f1c6a26b44c38f1b210625cc19a83f7034a3d2a268d05911850fbe2688015002600441f7875312550fbe5c1898f0ec2422c3cb83cd12fe004c008801507de23c4035806f0eb2230c846891f211e25cc0e39066a11f0b8483e89870a6a420e2759082a11b1d842a1806b006a00c4037851b0e96172c1f58636a10f0cd45854b83a0b617fc3b0908b0f2e0f344bf8013002200541f788f105c236b44cd8759118638d44c38b831e3714cc78d4b8389d62e0c06a8f1a9b5b17fc00a80130022332c8438023129636b46db508b8026004400a83ef11e21e8c3ce87a11256247c39d893517ae421c844c75b1189421e4c78015002600447998d31004616146d843ef806200cc185830d07de0fa43cb50858b3636ba441c7cb11060df21f7c03100660c2c1f7830ca0eb166c686478d8aaa04c2268d075002a004c00887530eb61e343ac892b12fe230c17484d1131e38d44d689871996266c78d853320ee23c4841c0d5170541de018803320ed332e018803319de3ccc49a897b17ae332c18644d189a207048415067a0ce172c2a88db6a1071d643a987950f1a01ac037907d0b96150431b5075802a004c00887530eb241d4461507d8a7236da38bc0910e2d134683e84d0a1032b9c6084bed843e2fb439d507d802a0044009871111ae1d4c3ac88c320fa41d6275802320ea36da83ec75b12fe0ba40088013002a41f4839891ea0ff00c4019907b872e0c3283bc3290615134604b80130e1e005400888d709a2134c83d899b20ee41f63d0875b12fe0ba48378bc112ed41ee04b80150026004438788d709a2134c83b875b12fe41e61749072a0ef005400980110ea61d6446184eb0046148c83ac5391c6941ce322907197ea3092837c6ef0c8a2eca780c6a10cd50eae1d58f00a0db0f0470c45ad802a004c00885850b5a230c275850a98d71bf4635504f8dee413a835c3e502ba0f7a834c6fd0bae1e02833c55b0c6d419606782fca0c71cec48f506183f20dbc17d505f956e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc09881950a4d009601a8973002a004c0088025174a008a012c00713060c644d183b30546263c01a897305c225b44b28015002600940088c8d0a5e152c635891f0e7a24cc49f8b6915921f5c70d87850f0630143028e1d07c22adc1b78ee6991b001c4c1831913460ecc151806b039a00d44b982e1006200bc09880f3063a21b44ac87850f06173c4d1904f0a4531ae4b982e112da259400a8013002214bc2a5891f0e7a3c944998b691592386c3c18c051cbd2e9629f8db692ff20c40fe4953897619da359c54902610c6600382a300d607344c7803512e60b844c18031005e005400980110ea61d6c3ac8e35125625fc4c383730b36254c6d68c6f1336252c4a8854b10c221b43eb904702620bec1ef833701e6234411c831885471acc4d182a312a7001c4c18015002600441d3908885470b8400389830022004c00a82a312560dcc01a89730a8a254c35989a30bd62e940798125063a366443588730b0a313c49f8f5b0c6e261c3cf8e7f123d2e961b98545006200bc00a8013002204c45b18c31034a261c46183e10b222d1e69688908d67001c4c1801100260054151892b06e600d44b9854505c225b44b28031005e0ecc359831d01e604c40d283e11126223c4308b6905fa1e0c6028c49015a397a359c37312da2594012886b10da2f5c627889312b22af463782fb11e20f843c28783180a09ec24a815f053a060456e42a38ea6268c008801500262d1c2f288c3006a25cc15184eb0b9e001c4c183b30a8a0b844b68965004a1d5c4bf835d062a313c42a88771d6e21f46d5834f0c9a09b43598fce968f0b843a989a3000e260c1d98b4701e60c7443689591ad52d1e01a89730a8a149a0eec96d12ca24d4499887d16d22b243c18c050636312433987f103ba2d34113499390e6395a49bc37307660b844ac895f10c221b43eb82fb063623ce11c88f186e60f7a474c1f31ec120fe1b88ebc84e31cf45a383e0847b0e9c64641838c821f02037c5cf09ae18ca036c6990e9900d6036898f00de161400880150026001c4c182e1006a247c138892b030608f23fac41d0f8109c600880150026001c4c18035123e01b44c7806f0b0a20fc13843ef8f0a3014473427185c2005400980111b0e08f6011854d1eb501be00a8013002200d448f806f130e035429a823d118613ac66e423d8022004c00a800713060b8401a891f00de261c0c187551255060e1b98d8680df01b483e898e80db00540098011006a247c1798007020e0cf41708983005e00cc29b81b50e7a24cc49f8ac90fae01b418d83e5042a0b04128902880db0044009801500da24ac00387f5130501b600a8013002200d448f8537000e260c39e893f0fae24f44778935189e2f5c0da85ff05c20dcc70b82fb120a1f241d783b100de06d429b896d12ca009459b876f0c3a12c47c0403585c2001c4c1801500260044036898f006a24ac138809786e603542cd83ee806b151c003898300da263c0c18987126e0b8401a8f0506e20dbc3cc89a30a6603540da88f101e603dc07a8097047a2e9430b423d85c2001c4c1896d12ca009447688e911e6232c430886d16d21f5c17f831b18d60f940e882cb0479025e4b68965002a004c01280110b0e3b9c46185290a4e133c2e785f7012e0a5471d8ab70c362f8c6354035800e041c01a4937800e260c00a801300221fd61d387f491e301b44c78011002a004c0c189870a6603540038983036a0b8408a880f189e0bf441fc35d0fe901b62a18db7130e035408382e1000e260c179883f05fa313c036899310ca1e7c4d183b3062921963a587470d3e0ce241fc015002600441b9835d12561fd63ab88c480db150c179800713060054009801110c2252c0368abf125501b6083800700d90fbe17e8861129631ba1a6c6d30edd00d6179803480db1e9401ac74b0e8e1a8c19c4007800e00440098015069a004c008801500da266c01a82718306008a01ac06d13360fbc4d18271002a0044009852f006a00bc41f89930fea118c2229030907f1a745e58ec084e301b44cd8271107e264a406c117101a0c7a41fc03500663d52268c3351c5909c6036899b07de268c26889730abe09c476087f5972240e2268c01300220054019800700da266c68088f107de268c1ec8b91132e1fd446886c905c203540fb82ff10ba2b242828861129621946208b6912da259401284d11b2a267c3b2821b06f6166c2d187cb15b6209c55b81bb126e30123fac0d505c225b44b2802f004a00cc199869904aa0854369899f06f60de426882ff03e21fd43b2894b11963ca428547f58b36263c3d585590ea1134600a8013002221744308ac912960c7c3b280f30b3616444c788c30a8630c2036c007006200cc036897b070a0c3214fc6f115f901b600383ef13460054009801100da234414f8993006a00cc2688ef7132d134639d893b15ce363214fc34309a20a7c43f81f705c20f6439d89351896313c17f82fb02c20dfc13e9020853f00440098015125607dc170896d12ca009439d89351266313c43b8b6915920bfc17d8c490fea25cc41f904d0e5e190c3208ad3015e033c056802305463f9c14f898f0fda230c2e98781097215ea41fc16107b225b4012827d06fe221436a87e88feb0b840fb873b126a313c17f82fb02c224cc5b48ac9189224f44778c4b127e20644b68965002a) (q (ReplayFast.packedGroup 6 0x281437b8d0f0f0140b63cd8a0d0b9a021c04280890a8242244fc86d3206106164f085350b9a1e6c50689a50152029404c8087010a25ac04485410c6a173c2f585e5142227e42c884eb0e7a337449a893301a62dfc5eb887716d2142408787651d7215cc3c08785090a09f40c284b9205942561b18766a1270dd41ef508d896212fc391479ba11e1e94504879b2119424616983e6a11f150430f508d8f5227c46c48a10a1170ecc61450898152029483fc5e50c6941f606a89e0a0ef1b0444b5067861602fc6e450638356185a82dc27707bd416637786c110e9413e2d88cc8a08f1bbc5f6503d8d92196281cc6a104b140d636488969ae735cc39c46a78ae61a9c3c045e7810e0214044859b0b2227f42f389f8a06716446864c7b98f633ba55ac6d3156935363618d4ca06316443b2502999be19da6a4c7bb1a91409601983e0a0371e943cf8a0d1722284263bc0a7014a31da7f4c5430c3d3f6e1fd83cd07453f5e1b9899e9f770f0c37f878885570f0c37f82c904360aaa7dcc0e90a313ed632d873105fd378e05380a51bc53e0636086b49ec336345324f5b803e03ba7a0c30b060e05cc7a04f55860e0e3e1c6838f00ed3d2e18583070cd219ac0b984a71e830a4403b4ecf85363b3a794c69916f53c163b287690db20db46404eff865a0cbc0274ef7809e1182775c2bd07ae024c38c4ed18a7a145a731c4f11da105a62c1875d031e05a40a841598af615cc0c281591cc519963bd851d0cca0c3276fcd911676067c0824ed39da61da4138c6050c0209c2769c94b12a230bc3eb873d0c120f82760c783180a0c6414e8ab69b7b29cc6de8a629d7b00b4015865e9d5b00c4742c2eb0f812bc639d8af1193939fe1de8ac106361bb45d348e593c2006400d801711c9395e170831a9c6f06cc2ce86169c6b28ac5268a431cde2902719c2d115b9001e003901a9c2b001c7ed4281800e0a025f5c00717d538260038eea811b001c046408b800e022a021c0070085023e003808e808b001c0224dfd800e38ca023c007008d25be003896e9b9f001c6e74dcd800e37326e4c0071b910e66003839880ef001c03b4def934a02644b5830381aa06d45d2830302363d046e8c7dd009536c65eb887d0eca388c202859f0b363802696cfd712752f965e988928c4b1914410428b85161e743d486248a2705d42e285150a26117a312c0070116010c023808f0eaa17f4296428b800e0e5c046808f0c4a2f941948325064e247c16e88e500e20a2c143877b0ea61d5c18689150e32231407783bd12de16dc46b89290a6e2dba5f2c625072e2f940038047011a010445c830706120a1c0ba82dd1b9e01dc127820d186612842304be5800e18941cb808d0ef640943a982dd060e24541278be5041a247c69688d28c4b001c312808b011a1d4c6d84db7872e0fac0b683088c4b0e5c1fa83f906520c9c48f88e50c4a1d540e288c312521d5c3a98537118a24543a085d31d0918960038397011622e40e586250502234c6968753122918960038043008e1dec312852c9b631d5c1eb4dad82e2072a6ccc2e11ba21cea6acc4b11fd134b637886bf006e22d4446863f1a5a19743c1818d0e76384c49a893b00ae312c3f78d650cb2195c35a8afd0e4a074c245840305421f340418ab70fe222dc42787bd08f22c041788ed29a5b001c023804112b2256c4088c2f1aca195c39c8723082e14bc6f74c8d86ae07641134c6b86e61dba567c41f083a2b3a632c7a9068130c60fa81ed15a12e960f882e505fd2c5e2ac8cd8934717ac6c8499b98ca2c524cbc6df131f0dd43b349878f4a40ea181c36f03f20c0a23ec35d05c611f24c1c5dd0f0925ee21080d11f7125de3d683f692e71b043964965836a0452468c59b012e16b63998c748a4b0edc56e43918f4e1d2218cc17f03021e12151c2d306e637a20eec3df03831d9c019cbd7112100be0e383f2804b070431a40158dde1c92008c2a50021004e0ed81d105f5004614c83de800f0054009801103ba247c18c802f0a5e001c4c1873d127e1f5c01283e1005e001c4c18015002600442a4854111ca06d44c7403185da13bc43e4025804a25ec0188033054507762a3802f8022004c00a802512f600bc17488c503ba24ac018803306160c341ad8313000e260c1c889a3076600944bd894b12a230bc3eb873b07be266c169832d12ed0e46017801100260054174908883bb00c40198391061900be00a80130022077401743198022005400981dd800e260c1d388c507661d6c4d1402f804a25ec0038983006200540098011006600bc4368873112624fc39d8319133500be00a8013002200bc4498c2f20c60c6c10a802512f600c400a8013002200cc185832d11a2087c58b8996821f16443b4402f805e25944cd402f8e6e0c7418d821501e600944bd8007130600c4017801500260044019830b061a0d6c1f083df034a043c1608dfd02621d044728341126a04240da823704a62dfc4c78db7130e25cc49585ad1b6e261c00a80130022149446184eb03ba1d4c4d145258bca1494228863492e7263c0088015002625b461888c292db13ac2c8850a92cb00944bd8007130600c400a8013002200cc18cc30b061a0cb41ad8e8f11a10a8e1ad830c832b0dbc17d806b84e60f7a01ac0cf0fd5009601a89730a92001c01a897305460094080806b0062) (ReplayFast.packedGroup 6 0x22404380850f763da40908a09030a27f404c896b036e278429b85e713ca07dc0c1872f0e6641345ad82fb05fe338c13e8493080a25ea5a6c8a30841060e0448087010a1eec7b485e713ca048450490af141a060c39886c92099060e4b580990112021c04287bb1ed206144fe81b713c234cc49a8bd7215e28346ca8e231896179c4f28c1f0fca31a40fb8c4f134a0bfc43e80c90305206e3ab89ec8bcf179c699881b12662da476e481b830a27f4699893316d2179c40d81b713c224d46278089010e02143dd8f6908e641b41718237159221544d28099077a2714560831d1c86174c70e8ab70fe2301c5a68b451919206e0c289fd0bae27122f3c18513fa34cc4998b6913da41a40448087010a1eec7b4818513fa06dc4f08d33126a2f5c3ab8a0d1b2a388c4998ac916d202644b5881b0dba2b6c2f34d1d8e1a1e0c152909c8bcf269404c85e6903706144fe8e23134a02644b587650b3e2b6c2f3c2e10a0a417a0dbc5e713e2022404380850f763da480b8d1d05c227d40838d33127a23bc4998ac916d224d46278c4b030a27f44d2809912d6386c6fd833113ca07dc17f80d7019e3b6443e8e931012209407d81b71fce206c55b4dfb824228240448087010a1eec7b485e713e20b846998933159224d462780a7014a028c85a81e903ee2794128821506360c7c1d280f307e637ec0974d1d8aaa347285ac2e1014e02940518d9905fe0d6c06383f31b1e04ba68ecd3312662b2449a8c4f0112021c04287bb1ed2179c4f885cd1a39405e6998933159224d46278089010e02143dd8f69024228242f389f1030a27f429785310b9a27d468ec2e11a3a0cc44f281f7202e0bfa68ec0a7014a028c09b813901e6406c68e831c9a67048467847bb824228242f389f1216a27d46998b8f215e2834364863f216a27d485b85851896179c4f88121141234cc44b86570f763c5a85bcbd7215e31cc5064d33830a27f405280a30a5e14dc69950b5824228240c289fd0a6242bc8428a0ca15f0484504818513fa42bc4fa85310e7a24cc5b487571de227b2859c327203942be5ac85cd0a2e105c85750b19896195a66dc7570ee2336a857c18513fa021c04280890eaa27e42e98fde9623007c0764121962227d42e685e713e2154c6798a05172228343d38b331b6a3b443a58121089a2c9258dcce10f112c4667a85e713e2021c04280890dee2e445068b1b1ed242bc199833513ca278410f82e103ee2c42857c77d0112021c04285e713e22e445068b1b1ed21e9c05380a507fa0e2c4f687490d4613d2588cce316224272856cd190f0542ae13b827d07cd42a624a848f0c39427e2e78d90a13b18f433c508f8b0e185a844c6c90c7e329432c835b03d20c1a83fc58b18e5179e2f389e50de22e645028cf3211628226f7c6d719012e661d9863d043e2f1c33c48f98de223e465f42c7858e1fb24f4c5d311bd179e2f38a090e7624cc5b483b30f061bb437b8a050d362f9a2f3c5e713d2278419b854b175e428a4f4c5e713ea0ecc0c289fd134a02644b58533036a2e642eb85d91bde224c47683e107ca09d41658ab71dce187471d837113d137be43087d9119606144fe8533046e37bc4f4c6a30a8e2dec4f44b99830a27f40da8533046e0ecc04c896b11be25644ae895f102221b447787d71c6e186c1f083e509be137413a8721213e1f94282883112391e6e37f872a8bcf17341ec877d030a021404485530d461d1c3a687b31b6a048458287550bf906163cd8a0d030a27d484785e714121e7c6b38a1114022e4467a45e7830a27d42a685e7014a02a431a8b991422173c689502d82be0f8280dc0c705fa03a44f44ecd86e6333617082fc973306144fa85392139187e2cb859515b5179e0c289f50b5633220c2c5e7030a02a40528087010a022427585cd13f2151483f45e7830a156c66690a9203627c42f38a11030a1e6c50680a9014a028c04380850112187c3d58a090b9a18d484485cf13f216445cc850b018e3b3409c4ccda152406c4f8879b141a179c5088185015202940438085011214bc30f87ab1412173431a90890b9e27e42c884eb1d9a333446388cb16d2252c3c0902d0dda1bdc5008e7114093b364d28099010e02144b58089064e1cec7b4893512660b845eb887716d22b2462487690d7a15cc3c08fbb06f63b32666c0a9014a028c09c8137018e1484666850ea1531e6c50685e7142202a405285a321521d944a5894511962da442990ab0a5e17347038634a1571e6c50685a3030a02a40528087010a02242e685450c6a173c2f289f909d615cc2428508a1531e6c3678a0ca03706142ad901aa14f0ddc852c5a50ed1406e2f38a11015202942e686350b9e237c80d8c271411406e05281850aba1e6c50684f70bce28442e680a90c6a173c852832f0c3e31f4502901b12d22802852c087010a02247b490a3066e279449b88dea14702940518065027204dc05f80f098fb0cbc78f45e7830a1e6c50680a9014a31f42c285e72143156c31a509f934a02644b58e33859638ca84dc6db05a21c9263ed09b213e1e7c504879b18fa283284fc52f213b02a405285cd0bd618d284dc1850ab6187a328c6510845426637f8e1ea12f1b6c3b382750e493fa6103830c830b1e6c50680a9014a021c04280890b9a061450485431fd218d43cf85cf0bca28444fc859119e6))) (q (ReplayFast.packedGroup 6 0x28222e6c5cd02423eb45004069917227c40908a0100d2199c77d8121140222e44f880690cd2081c80689e51db2021c042808904621cfc49a893b15ce2cbc502821f18ae28443ac875b13f227b427582e91c9d01a603380690dd61d4c66d48b99db23c044ac8c2f1a963b647808959185e3c4466f8cf3140a151c45c89e5043e02a405184650872191433e4f118242280434e8d4a9e0334e45068cb5830a27f43a98cb514213bee21989f49db30484500818513fa3b645048d6713ea14cc4f08ee3865e38b276cc18513fa14dc76c89e0802b1afc00a4e7986e6340a69cc6c304051e6e767879a81db00740764c778a92119a3d8c79d071631da101c2030f6204845008d39141232be1948e2c8fab061467789fc8407080c4fa818513fa1f544a58c2f195e33bc5044caf8f6206144fe89f10faa25145b489510fae22e44f28bd7010e02140448e79142227a41d989f90eba27b417483631d8e32bc18a4e798eb632344f64da195b635623d8cd39141239e40448087010a3da410189f5030a27f42cd87b10a5e14cc4f090a31b420cd44a58c6b13e139e6465894b0fa91ec610189f5030a27f42cd87b11b491f5610189f5030a1f523d8c7b113da022404380851ed2080c4fa8da101aa25b45bb4da190da218469c8a090112021c0428f690406029405189e10a960b848518337066a27944f8837305fa031c09880f3063e087c67a47b19a7228240448087010a3da410189f5030a27f42cd80a501460da4171876d1296232c430886d05fa031c06a89e11cf2368427589f90a9604e43ac83370f62284273cc9e1014a028c2978131027203cc19b8cf3063e279410f8a049b432c540f4818513fa166c0908a011e22142269cc20313ea06144fe8d358a62166c63c4c9186d2267a646c3631dc5259e1978880840704845008203191922e60908a010d3e029c0518c90840706144fe8087010a022473c8f690406278429b873d126a2f5c42f89f91afe3682216c5d71825080e21689670242280469c82031172037c69a4d398112021c0428e791ed2259c0908a01014e028c69c9039066227c439d837305c224d4627901a9a73259c69acd35066227c40448087010a39e47b482e106e63bec4a585cd1a713bee0908a011b563bea69ac0a5014634d276ec0e906560c2a73cc121140210cc0908a0112ce0834780442d8242280421685cd1f5536ae2c28764992308346484d7f86d21d9a695c20d1a370c941834ced8766395a646cd6714112d6613c8275047d259e4b38a0916b228144f2873b030a27f404c8087010a25ac0448935127624cc5eb8ae716d21d9c3b2859f0b42162c4fc87590eba28444f68c5706d61914380821d0cee1e047fa878296ef1d744fc4b598ec20484500806700d21bac088497b8d261a1a4b3c1211ace2802316c67f05c23c6c485446b8f4239e2090c087010a02240908a1112f6278423586c112ce1e643d08a0d13e2323468d8f690c5a252c5bb846b16b225ec4f08cb9866e2fba316c089010e02144bd89e108d6323468d8f69024228444b387a10c5a27c2646c46b16b225ec4f08c8d065e1d3465c8cec99e323ec4a68c72997311ac64681211422259c3cc8a0d030a27f44fa859b0d8232e46958918997311ac0908a1112ce1e844f88b5912f62784197874d0d8232fc34b86ef140932360908a1108d6259c3cc8a0d030a27f44fa859b16b21e844f886c112f62784043808501123da48518c6b066e252c5bbd00913c9259e0448087010a259c7b48c8d141a1b0423585cd12f627845ac8b771cf214644f882e1018e3f5a5bbcc8d141a11ac5ac8089010e02144b38f690d8225ec4f0818513fa27d4851859b066a0cdc4f889e506e631ac0fb8fff1295259e235897b124a27823dbc1f71c962ddc6d5462d8f322afc506446b824228443a98967141225ec4f08185010e02140448a0d0da61edc6bf8f690c5a0cc423589e48c5b259c0c287b7141a1b4c0908a11014e029465c83cd07e60d6c3168cf09973022404380851afe3da450686d3141227b41b48cb89aff259c0c287b7141a1b4c504897b13c23b641938739126a2f5c6bf4de3879a378a71dc0e90a39259e504897b13c2029c0528c8d141a1b244b38ed91c760c9c1fe835b1c4938ee4bd89e11db227c471d87409db306144fe852f0a6217347dc89f49c771b2449a8bd7212a27b4090875b142137ee074830c9aff25ec4f0818513fa1d9c3b2835b0b3640744fa4967941a1b24043808501123da44b389f11a930dcc65cc62d0e75259e0908a110112021c0428f69141a25ec4f08cb9066227944b38bf29973029c052806700ca3f6c1fe4967989e2f5c36481211422259c65c87669a6700740784ca7874e329a4bdcc8d141a1b240c289fd12f623ec4a681211422021c04280890eca162c3ac89f89993105c7d5497b92f6281431e8c8d141a1b4c32b841717fa06144fe81211422269404c8087010a25ac044875b0eb227b46a489f919921bbc28b858b13ea1d9429984eb129625344a28e651196359448985d512da1c943918afd01a609cc12f8e3a92630d8c4984cb993da0d6c63b4ba1865a2e82646c1211afd25ee0c289fd19e628247ae8935189611147b580a9014632e422f47bb804210da2f3c2e1063d1016170894b10da0c7a0dbc64303a219620c1c63f20ed04866998935189e) (q (ReplayFast.packedGroup 6 0x290c52083631c6928063698a5c93fb035464849f59486285452089f1874e3bba4f6c015002e38524f2c63d0cad27863778a4c934b383c53c85911509266e07f80f1027125ae260849909d125960808526924f3d4468548c98a6606d44648c74920f03544b248d7802a006400d8017125522e62318465093e10da40dc04d04b1205e15d8065802a0192407ce0f0ec91f561748e7e8f631b4c67d44f5846e13d238ac6c1200d0cee3be833a8e271b3481045c78e26025438a45c38b8601cc2e3479d81423dda359c4eb1f9d17363988eac89eb1df427a43a3805630c219ec02b159d0cee17984f483d70b8c84141df813a3df20cbc9951d85061631f8f80825f1914658412181423562061c03f1fd502a629c8e90814f100c7fd40a58186065a051c0150032005c00d88d68113005400c8017003624b2043cc17010b005400b801b003225ba034c0151695019600c8e08802b01940908a0100d21a7435086931412279450282d30e7624ec6b28bdf002a087c11f81e90cda105c2198459025d01a60c2806913ea152405140698112021c04280691ed202a450481850a5e1cf449a8c4f05c202945068121140210cc827866b03d2077c17f40a380ca0f6403480a9067a27840448087010a3da450481850a5e1cf449a8c4f05c2048450080a70146035467181e90cd6096420b88b913c9061605481211402358403280a5141a28240c289fd13ea14c439e893316d232d2097c0650112021c04280691ed228240c289fd13ea14c439e893507b2279419d88b9214641f2054c06500d2048450080a90146359c09781e90cd207ac4f0855f2146119419b843913ca0b4c1d18a05002a240468543a383d627840908a010abe04bc0f48669014a28343b88b3883d7151c0f54203902e233a0f5c1070242280409781e90cd201940528a0d00d20f643b88864825f06144fe8121140202945068089010e02146b389f5040607ac09742038112021c04280691ed201944308d0306ba206a097c12f030a27f4032812114020224043808500d23da46b389f511da080c4f080d5036a0e8c30b880f0b9e3cf2101c069024228046b380a5141a157c851833713ca33d403282d30112021c04280691ed20b8410f823f0ea620f45088ac920ad04be0c289fd00ca048450080a5141a359c4fa80a9014614bc299846513c210e42228e2d140a3c8419b879913ca284410f83b30e023752052c0650112021c04280691ed20484500818513fa080c1b986bf025e19a44fa81e90b362fc468140658112021c04280691ed2048450080651412359c4fa869d13e206144fe80a5066a2784170853301aa173450682030b361afc334866703d2105c5c28ce28b9b019450489f1024228042d6c69d0f4e2efa052c065141204847168a0081330ccc716406580ca17344fa4065830a27f44f8806513ca02645068089010e021405281eb8b0e1d544fc40a5830a27f40908a010d4214c40448087010a01a47b480a701461cf449a893316fe2b2405281e904b219ac19884171ac62782052cc4f0112021c04280691ed20b8405380a507460bfc17d89e1018e0d6c1988b651b1e0fca04cc18513fa14c40908a010d420224043808500d23da405380a50146080c2cd86bf0faa24d44998b7f189e2b24170809913c20cc412c825703d2085417f80c7124e2d9204cc089010e02140348f690242280406a8ce30a2207a420b866e80cb019404c81eb14190e8e6278b7f0112021c04280691ed206144fe85ad19c507ae0c289fd04061afc09789f50b3614c40448087010a01a47b48121140219a433381e9082e266c4f6873d126a2dfc28484eb16ed04be0908c671401026611b809913da1d4c0348737030a3d1204cc9f10f6204845008089010e336c38c8e7080cf19145f6406580d208dc39b818500ca3d144f68d390eae2832032c065024228040448087010a01a47b48693140a1cec4998ac9126a313c11b873713e2029c05280a3067e087c170831f063603cc1d28067141a1e741fc835b05fa031c3594067824228040448087010a01a47b48693140a06144fe873b12662b24170821f063e0c6c0c4877d12762b9c49a8c4f17ae269404c896b04061b6c03386d90f5e2fb433f86471c46018c56d88ad110e10ec04083c680cf0224043808500d23da41718121140206144fe83691a623ccc17e85851ece27d2032c9f1120e04845008089010e02140348f690d26281439d8933159224d462789a5014e0294051809900ce01944b5821f05c20c7c18d80f3074a06241f983fb06b61e7417e82fb141a0e8c06380ad03e607ac1018343025e1b643d789e117da385c3238ad0920f048450080690d2628140c2873b12662da411b873714223d1437b89ed1aba061405380a507e6241c1fd48b9989e2dfc0448087010a01a47b4818513fa269404c896b0a1a144439985990b3a32a417f40698242280445c89f1195e22e44f88ed90242280405280a3141201a4350869313ca28143a08933159233cc2e689f50ea6283410f8adf13c2152419381371bc603cc4f68ca385d20c7a56fc2030db61b640c289fd0b361d0449e88ef12762b9c56f8fb117da1cbc3238ca319b92b7e10186db030a27f42cd89a5013225ac37c86fb0e36185430e818103622b7a679c12114021a4c35089e51412336e5028a110dee34a45f6406980d2) (ReplayFast.packedGroup 6 0x14dc51480e9224d44b62c1816b0a3144ae15e844d045d44a636186c1153d449e3aa8dc715562ab452983691b3143b6550863f21d94496209858282a31d740a851238b9e4486736910b22321e144ac88111935447e555911d95e22a8288dcaa1155618fc8655119946e2a6c88bcb2919c2363288ac71514dd442e51f8aad154e275410f88f5161e2b5a0a8d0f902a2198c209910aa21f016c39d8a60a21b298452b8d87142d43be27a8a4e842728fc5538acd1555054687c844d08b2008420b8437189a4434039910b00ea00740a88583221e084a875ca3f155a2a845538a6514ea0b4c37783631bd9084e2e78019057a07a41d28755045e39b41e990ef0d46084c62887ab21d6196c47a88fb16d2253432e8aad202f405c54150ef803208bc73685cf03d2179486e90f521962a8454886f10a6243ba875ca37154243ac54d50cb8b9e196c5ad88f516d21e148658a82a1eb43d4555511391ea23ec5b4893b0f0a444639d8aaaa21f00740a885f50b05442e885910d834206642c1510b803201a415a81e6a213024c04a83d6a1f743ec02d8a6514ba2e4452f416b82d6054287dc05b14c510462088f7c96332c6402d8a6096331ce487d805b12662c6452f510788b21462882cc9d153d1ede1b487b6a2072a4c52f8a6f149a3e6c51151018c8a29f287fcaa9147a2a9487ec6ef00cd3ab67568a349e6f116479b50fb80b6371a87cc75d012a024c3ac83d6a1c7438c53d50f7953a274455450f5953a2a8c5548b2917ee2742879ce6d21de43c45ad8f2ea1e31c0454d50ef8f0625644088c2f0cb61ce454e50ed95562d6c55050eb843e35da3d8ca0f13b628fc5508aa70f62294a736c63f1cd943a65568d771549439e4ad8d650de21c92872c183153d438e2cd8a90a1c30c1c186832b01dd437e31f8b5aa1bb29ec7ef8a82a1b7355451850d985c241ba86bca4f21ab2bc45254ff1891a169a6aecd5d0c693bd67f88bf507863bd2869c6dd04fa2b72868cb9111a5433e552859115114336840909ca19714c42f28a989ef30ee47bc50c9841a0c9418750c78356185c0c58118a18b17b42f4891580322452861c49f094a18ea493c645124d3e0603b83931f012e161008b84a183345455f50bf894a0e4a85ec54d20f942ee1788bf48a7f14fc7dc50b98a7e42d40748519094a373c00390b784120c3a85ac0e91f3d39ee0a08e7a9fb711147ed50af857208c2841c5fb2105428e6c88b3b0bf617e44f650838bf2019283ec6931ac140166aa86c1200941de3308350a0bf109c28b505b8a763562827c2d904a140f61b983e0a07306d454c5021902e1a2a48ac0170036245280dc36d15b1405e70a8a98a01320c43f2500785a637a25e8c3631dde2f444484ffb80ee10d428b4dc99b9203bc03882109fd70a1c16e4fdb8d361a227ebc5511b1e1462387c70f0e2227b27e7c41715693d061078f410cd93ec6220852a9f0b2a9c51f8a531ab62a827b9c7091ee53e060728308872b16442bc4393872a0e4c03b4c8f8a5e17fc4da85170a3210bc0738076906f0dcc00883df05f6065411c8227106e07f2478c3731126252c4ac88f107c22af463782771d82057c64741a387be068c17d4f7d8a7a148a7bbcc93181535de3808d7718ad3c061b183ad17c242541f083df0b2a165c7aa8adb1d8121464ac89570fde20841a486b68c3f24d44998bd716d23b6c30f88510dfa3bca428c3c11f6e21443f68f048c3f24cc5b48edb126a2f5c7db8785180a17743f68ab70c3e3c121c4c6451e010e1e1c4838700ed021e34980869ed711c456e4f678c7e32943648d469eab09f482d406b84f201aa10bc2eb042e415a77fca950b0e2a2a00ac0151dfd3d0600a8f409ea300547aa4ef7802a3bda7a5c0151e95001e00a8006850300541404beb802a2faa00cc0150031005e00a80168037005400d4dcf802a373a6e6c0151b990e6600a8398809f00540274af5802a2bd203bc01500ed3d1613e88829e7b13b42778ae48b87188c2e145b3802a16cc2d780769e370c2c10080429e2305bc80e4f0185c641c26b6c7531ad93bee31f903c8ff7005400d87fa9db30054106900d0cd6129c7a04ec38e620c7a756c21f15250e864c5873a871f342c574831c851b00541c74177851a05dc1d04e7f85220a3c1874e358066425270ac59b18e5383e291852d0a920412704c01500363e126f3cde70e45378e05f81049bab0aec1184b718a862dc26c7c0150b6a16e403b4d6799c2427258dcb1b18b1358e00a8019002e006c4624801900220226b0c01508662abc333866b136212a414780768fd71a64343413f95b61ef4066813f0fd52cbe34d8b2e9abb05b40e44d598882148a6a5c363021d34e626e8722906f20dc4164d298872342a67dc37505a20f7a4c5c93517ae16a20c3c5790ae6061c4c54cf58c7e2ac2679c3bd0f15336e1748ab0996b040c0454cb1866e2c22654c87d062930c64ab8ac086470ef41748322982f355c4269094970b08ac12a4b778a86148a5b2c87d12ae1e2a0b3c59b18e625344898afd15f625144298d65129620444a786c90c7e2ad440a86590e461c9420e81d304da137414b8c0b156e212444c8f3f0f7a2c0423c8145019a3e441b6860b02cd2d2e3788a5295bf1c045cc4acf85d22902508d0270ec9283652e8a2d14be27ac4db87b0941329740fb8a2c940b)))) (q (q (ReplayFast.packedGroup 6 0x3024351917922560ca41c98963018214542d9830f040a079e046808f01163ea2060d11302d210bc1c98c090652116420980c10a323ee40758077060e0a1414383f303ce072a89ecaa5153e28f456f8a72a2672e4452e5113a2563024351901322f2105c88989cd0b9e3cda889c1ff12b2204466f8f6113a24602809d0131559104e60486970825339e32e8959102244f44e48c438676292a209cc0922f244ac20b86a3082616043dbcaa114ca2ab451f87b714a511f651f8a5308fa29d2209c1691812153c8258c0902d2153c74a917922663ee435184572256105c87591291cda1bc420991130b9e1e044ac881119be3d8432b918082d345e48958c090d461a5c0b4914921f51606567858119ce28320b4cc0922f21a5c351912b02d2105c89191291cda07fc378916f0eca45a48718657188623d28c0c3bd223145be4a5894519be45ba891caa1155a2a9c5418a990c7a166c55a4169981245e434b86a308b2113422b912b018205a422c904a82d3105c21b910b00ea0b7c2e381ff02d2173c891818f831e19720b4cc3302d218d26aecd071a1916065678a63154a28f487c821f0dee1602673c33b149a28ac10f86f7077a16066738ac08827104c2c0809309823572809ca6520262a9a506ca0d14811ede36987b69e7336fc79c8be0a2ff1bbc65f517d874e29ba23ec6d308f945ee1698deca2f31a74604517794fa454e8a98aa4a2eb1bdc6ab4dbf843e36fa8b9c769222a29046378a54a2e344548af8a409cb33a5c6ab41ff83fe338472c511f9b1a33845604c09a256447c34986a122da1bc488b8c091e6d445e53083bd222d45be5b48ac11ec145b65558aa721fa28fa8b5cb5f1ec145a65318a5b0b36295a8b3ca5f075a29ba8b2ca65155a16a453a5163a29e1e0213bc72b04ee1c8a8b0ca1b14623a9c533509194de424451c515f86e629521aac35106aa0e9c1dc83bb04c226044dd8ab89ceb39d44fd501194c228ec551901114e144368868a40a2bb2d6c32b86d722b740240fd50eda1da28da4b7c085045e25ba88fc755223d2bbe577873aa2b302fc0215157874e299a8aac34112a9454e2cd8a92a2a32b0452e514f8dee43464e28a5e9f53005c8684d3d95423ea469e50d191ae028c00c90d112294536388914b845a1a3a5fbc209060d063e5fb818ea293179479b511fa256105c79b8df78b9e37dc88f5147876629520f3c0eb01c60e4c03b81e70115451629480bf1bf9450e6708d56959f0b845675141843e28ea6fbcdf714c22a7455486c9138a2fdc4e44df79bee1cec87c89351896063a89fca95144a14cc53f50f9877a298a0c7c3bd031d33c65508aad19e243e272cce5914c5063e4e88a5c82d310dc62680750b0605a426a818f003a005c1198269057d44f652e8a090c7e196a889c5830c6a063c889513b94ba0eb4536513993a243c4560513794c60eb4539513583ee2942899c5ab18652b2e5318a73074e2b2a898c3a714d9441e6399106a25f27d452442b586520c22149c2b505620a4a69ecaa11a7a2ab288bcaab1476445c551512d8d861bbc151512b8bea3cda502ca0514a1432602d8a648afb2a645418a5314ea232451440c19e6e15f406043ed872643221f5c3eb07da18e2892c2e920dd44561b4836314852b2e5318aa515522b2c51e510794ba2f845364e698d1e39b258cc7a71cd120de51c911515350fa6146830c87af2a745558aa917222a8a109cce1165103063ae80c08333004c41b40c183321a7406041ff954a363451e415194ca441c55640c18eb244940cc83a50182173c0a886930bca1a84109805b05c229020a8c151033244943318459089a10a46fe8529017e0fa2060c1ff07ae02542098663074a160c06083e90d261a842268b189ec3297c7b08a2c963314b429180a50a5e151458c50ef94c22aac8778a3aa237298c5568a3d09ea2942883cce914a543de54990cb146925c61c9830c800300044b84cd385c6334a5a0cb4112f943d65948a6e83331d743aa819903fe05443ac83d721ea07fc1eb910721ee36d2504ca091481444e2c180c10a31441e2e783a5082e37da87bc44d084e2c9405f808c83ff024c0ff50f58332025404884130b06030488350f394ba2bc453050dd86560c22865c21f15ad06663ae81989e6721b464b4df7a22643e43c28959185e1cec87b41999bee3ccc3ac819907ad3cce3ac8df7189a160c0d083d682d7327455040c1818205aa6fbc2b9057a11341d287590eaa1a3c6fb84171e6e173c35191209937326c54f4df78eaa113415c82bd0d1e1d641588457074a105c352845908b6449487a90cb03d2094419283ed07d61cec31d89331e662da46fb8784a19739b41d290f50a46173c88d90cb21ba43cc2f28531152144963ac83d2a21f2a046778a969e671d543ac8dc715062ab45298f33153143e64ea8aac82a31d740a84b6b94da0dcc52541e7840a0a4a0a8d0f902a207fc00c843303cd084e109878516d6443a0ffc1a1033244920f3c759056a0ae4048815121f2007420b84132256116489681e703d207fc35187552216173c73683a5224f1e144ac88110cb64462876c2d314d907fe0a8809105720ad422c81e7003a43e4209912d22561d6420b81fe991f204432d41ff8a320e943aa90f503d2173c73685e521da1e144ac88110cb62a448798c8f03fe4462876ca9921da) (q (ReplayFast.packedGroup 6 0x16146d7434d871a445c5508aad0da60f5c53a834d1a92294a1a6c38d136a2a6488b8aa1155a2a9c31e83d70d4a08dc6418a291eba24d46258cf91eba24d46258bd7036a1b4c4c7893d11de310449d8d650a6e18f44d08a0f0ac21fdc541853b0a363eac063858502360d34796804b06ee39523fbc5370da6166c85391ad166e32043f2908d0fee1f7c2f1804b218d320e1c689b51532445c5508aad07ae1a941958c83126a33bc73f8a8299071b4c553863d18962f5c67c90b50f7e2a0a4dad11707ae1cec88b838d15422a9c31e893518962ab45fe8d3d0bfe1b4c4d08a0f0ac226d452981f917ae1d9c3b2837b05ea124482a85a6936b445c1c68aad15422a9c6258bfd0c7a34f436989db1342283c17989b507b2452454191ad17ae1d9c3b282790b4a220c8e78c80936b445c1c68aa1155a2f5c3698a75212a37121c6cda1222e0e345488c8307ae1a944da8a4b0e762a7c54d86f7139627fc4c883d9046e24d449d893317ae35945b486bd1c461e0483485d9209e3b3c69d504f8106302c42d9198936b368488b838d1522320c1eb904f0e7233bc4da90bf14f5413e88b838d15361bdc8274e7f8a7e03a485a8e7f0b653b8654b8537144d360e17c865a871b445c35283d7190636841c68d131b06275c5058aa5152e294431e86f70bae176417090cd0e76089449a893b0fe22b9c5968c611b0b102c43e4d8397222a4c52685d70bb21cec69389351266167c2d08bd716d2365484c8196871b0c941c68d83217e3b845528a97144e1bdc29b8d849dc314ec5c886d31526288c29b87391b5e24d42c28bd70a32145c3b380eb085e0d6c5fbcbf700ed360e8a986f71722360c887438da31e3b845c8838d152e289c4ac853717a53b865528a9314461b4c2eb85d90a6e1ce46d789351276180c2cf85a117ae359439687230ece0a7413a8196871b0c9417982370c7a1bdc5c8899d13ae282c54b8a270bae176429b8739126a24ec6258b7f1aca2b9c67c8e6718c231645608ee114c62a0429d838d0b66145a770c5370c7a38341128ee10fe20174596915d083a10ea8c7d0bf22a6463c4ac8c2f1722443a8c7c6f717222b043ae8a62a17f42d429f90bf2165368688b83d71b42463a827c93316d2413a8c7cc2715361bdc827c75d22a1368688b91c307ae344c39d8aa50da626544e78a03126a24ec4998bd71aca2da43b287670de2059439287230f0609d4767848d1b4108a6114904ea29345248c751d78b3e1d928a9ca9b154a29f454991530a6236ba8eac3b311e1470e88b83d70e7618f42ff8561127624cc5738b690cfa2e4450586f718c231643c191c30f0145d6539917514c505be0b6816f0611320e3ae911707ae1cec4998b690de2320a8e9cb91150147462d88faa9cff39fc06050bb9daa42ec56951cf883a13f443e82f105de2b4a8e6c2e317e93fce00d8ff2919b312c62788cc81df007407751cb864a082412851c994b60b8c52451c78142027430e51c58e262acc6ca518d8b3e1b743b24e838bae17647df8e83190246343c1438d871a2fda7bfc6df1efd470e15284bb031a239a8e0c331038e0ff28dfca5f17c229ba494c0230b3624a2292c3b50a4946ee49786df237546f636e91ad23772acc3df51b9809209128dbc09d013e0f928dac05b14b9382600b8e08a36712bc33b4e839f7e3a0a796c93d11de24d462581b50a6e42a430e848b13c90a6e796878305360a9411f51b18bae176455b8adb0b420ddc3b451af843a1c3484e5093892a195a816c93f0fae24d45eb8377205a1da25c1cbd718961b745c189e48cfb00fc01e867c859b0b3484950a586f642928c7c54d231d33e620b8cf9018114968538524a35b107c36e8656a3573b9c0d9861ca35312dc665508998962f5c844440b8976102c21d51a5843e43328b6c1f71df5445e350916d0eba469488b485192ae214472651a7887a011a7a0c0751e814696350875d233d445e350911699072b0464151a39226256a8d0c5a50b463202803c363200d467e3788f992335467684684bb1236337c097519b94be019c51644538a5a114c293519985aa1caa8cbc36905c60d3a8c1c78523061e028c2d1851555465610f8d8d05c22ba482b5081a1022b5a591cb230f05464e21e8414a3231cec726893487e318cc1f886349f030c9c7c047fb802e1fea8c7c5ab0a2d463638687eca247083c1f451219a2a1d92209c41315413ee65388373149d39e61de90149907299452f8c8314a937de10f8a3099cf218473c4837808e010c29547b7954e28fc53a8a6521962ba46df45f5926a24cc6258b690cba05aa22cc39307f103063aa80c11e6d063e2ab8fb8818317d43ae85cf018237dc20b842708b210a43518697224644840c781fe88b3105c21484590d461a5c2e78837209644a467387b6a217134c38c4837a21620dc7d4918b972244f26fbcf370eaa17d46fb5131a26229726fbc0c10eba10a420b8df6a31329140fb8a30a30f109403b5185876629c28c1c701223145e66438a3681831d7406050e7a1ce19728b7c4cf09a61a3a89dd0d9147d351e3618d47062544d689a8a3ca2571bc45565119876629ba889c7ef0d6d42161b983129f5329b41d9911898130e1485949638a624212060c7550181104e89d91188183302434b80c082d304741f940c1882645e48958c090d4643ec8898169085e) (ReplayFast.packedGroup 6 0x2f5c84251ff8f323c82740cd0305fa07c474051fd894613a28fcc2db0416206a8e5c9130ff906fe2ad81bf0c6d4196640906515a546a606b859d0a1545d606b850a99071b5c0fc8b0c8fc700ac64147098e121f8a428c6c310a13c167db8f0491f31b0447c50b9865642e21cac4eb072900d61738034827f3cfc09f479d9d7a1e721aac2e906a9400605090009d83027c7604ddf9d7a377a48ecebd12394126015904889eb0bcc27a42218c9208823f0c2e10fc100d62778034a18b0b6c8e54e79868639e2844c4852351404e2f590c4999712146654f4d95b6320455b822115a5206e198881a9dcb027404f83e69c4f06b430b42218df6088433c49fd8df22ada440c3b50e1a1e22382c705044a316a40cc3ad1aae3b9466947778eee389c003462d866e22022c0c3391c5911f65148a53016629d20f3c75503cd096640c814883cf079c12c8b770a861d645e584390e9a149c079847d065a404c378858123a62b022c0ca5f14aa28b41d98f4c88fb09642a1852701e6079c3a68bcb0eb22b3c23e83372026160488d447d88fa298c5528a7314a22ab489b8a27211245d223ecacf08fa16062c08a5514821b0c6c545818de243d456091ff12b111f65418a5314ca28a436189fc84b3096423e832906661d646d485470a4e148c07984390b02432402d86f7145a087c31651eb95d219fa87ac3bd21ea474e6728e8a88fb079c2a387470eb21eca12cce2d08f909567a5820d04b2095416c82349b7f36fc51a4f4b840e3d2a3a4c7a10e9132c62af8cb0a3772a9c37891baa287450c63751bd981618728a1c625129544ce19b8f5e88fb079c23e913317961d645bb8439153e2a945318a73155a464c8a18c60a0771e7c81d513388fa079c5e587592266474c54d91bd14d944ce52f91331b8d474e23e81e723a629bc369903b0f3e2a9c3788c16a3a711f42a1852701e6474c3cf8b910da629d484a82e923fe252a8e9c47d0a86079c3a34e8d8f56157474651bd9542462c8ddc6c3182d41563cf87469ddf29ec52289a714613a0e8f58d9e90e3298c5288a9715020e9c059447d8eb247f487d8eef21f645dc4388a6315022ab4539913720aa11f47418a50a0ab0cb489e4871a1f645dc8f8887108fa0cdc5678d41172247e2438c32d065e21c482a5177952e2a445498b91153143ee194833321f532461718c909f17474c53d4eef954a2a9c8bb9167237e3bbc5eb854b065e3ce656783149d0702cc19b8a2690e3166c4388a751e7228fa438c59b10e22f844a5895110da1f5c7c58dbf142521c61de859b14da26044f789bb143228bc31e85332376087c8de8e4310d621c44368bd711de25647df8e82a3ff21b43f04f639ec623c28fcca8314ea47e452951fd83ce2df28fdce8b147d47e604b8a289ddf297c5528aa7152629bc8b38a23237e00cc777505595022a0c8ab8a1b14ce415461a8f8aa3e71b04525508986ba2c0a6a0ca6d14ba292c5508a7b152235045104e979d2e3e726d4c05b14bd079e3aa81e68aff2a4454c8a3515be29aa0f3c7590afe079c5538a5f069a42246d48a4ca1130d3435181e7154a2a6c3698aa7069a297c51c86f1200e29bc1949089186136a6351833a83cf0d3434e81e68b671b0c8f9458180b629020f3c759069a1a8c0f3834d0b662b3c5bb84390b022a7c51e8aad21f2464c31e8da88b0316048f84c43928a1db22c0c581154228fc4d38a5288fb446c8f88c4308fa2a82621cb911885464e37b8aaca3171bdc550515196d243aa7c4ca6315022ab454b8a2714e6294489b80b29627035458945b383ce43ea2bfc69d0699079e1a6869d069a1a8c3ac81e688270ca46d141e79f120d342a986e50182145c28d80e308260ca42d78413072616cc2bf8307040a464c0f350eba2a22a82209d0eb2316104a8fac5ab0a9e145a7c4c34d0d3a0d3435191f5153e1d6455686f714c60d3451e854708a6148c079843918be242c4398f88a3eb1d641a691f123ea1a8c3ac9181154147de8ac8954a3eb0d34351834d23ea40dc5c890eaa3eb0d342a3852308722e4454c8a83137a341c70a4de79bce1d928f9ca31200e299a8f8d13314c947be4ac91ed99be321a827c017209d47ae61a8dbea3d307840224f89843e0c8a741ce831f11479e00f8104a3cb0ef452b51e39e8e294a8f0ccdf0cfd395606b8e54a0ef0ba41b19095074e41da8efc2cb0df637b28eec20f0cd9476e37791d9945a32fc52a51cf94ce290c6718a18920f296c52b8a4114aa241c50b51c394f629f43778184a1271244849519b949618f45265199887a383a8c7d19b0dde297a4ecc64513b145768949120a2a729741d08a6c9b43368416a51498b0a448288bc2db07e50d363ac834ca0ab295c6fb8e42a05340a44a5504f8032006c4695035946e36fc536492d918a2f844964f2d81fe010a73fcae71aca1bec84e82990e492e4e37d871b17262ada72ac0cf067934f669e84e09b8b05f40dc4db1862221f21a6c75506993686458885a9a9322640904d3d917633e6452843a980314dc29a8a78936b06c408d438d949214dc50a434d871a44441c6911715422ab4553863d136a2a64352834d1802294c36989a1141e24d46258d3d17fa07e4641cbd70ece0bd46d84c0195322a8455686d3154e18f41eb832512c62a0c85f8a290a6e3d7481a893503d22f5c60087668fef))) (q (q (ReplayFast.packedGroup 6 0x4a1e40d81e104694a168948c789643006c59048ab915620ca7d1c2d11f454a0e377822521394a060f4823ea4ff0ba467a5199803e466293eca570a62296a93dccef17b241d293cca5b074e29aa93bc35f15b546e616991b89643005c00c804700ca36bc590904ea4eb21ac2f34c99952228848768c9914d940a6369863d20521d92939ca9f18be2a92938c9d915492f3e1988bcea4df081c3364cf98802108467c889a95f31ad457c8312a4db1b0c4a6891313b1497e92f8a5e889f06ac6054253889e094a57fc0a715fe332a935d12918962f5c3b29104a4d312442458614a4cf18fc54f4ef78d4a3bda932c73306a1498e7db803319f549861958ed8a4bf29341b48aa4a4bb28f465f8a729a5b1b046968738a4b73924524525983660f8292bc3731b5139261b98c6b05c239220e6c81117f905b60e6816d02e2146292ad1291cda48bc5524bab8aa62eaa6e4c7a50e8d1a266e48954808b011c022808d0e321a228b0d16114f1346668c8780a4a70ecc5394ced94a233b45394627899e134c34242b78c4e18a43a342b385660adc3435241a4822a7a928c69703cd493e65f8a3ea49b1eac58b524b8de22a8249bc9370f053a3e53a8e8f147d2bd640b806915ea1a1a923c6f10d8218fc8d1c6b523461e0a921c01b003236fa914c2e11495482e8028aa0a3c31a2c34282bb0e3125be810896ea36b1bc454c48178d16205c34244cd81221c62264c4cd09921a12585c32f1615079e05985e50eba079a824d049144d44ee5ca913aa303191435b4ce1954a2ab45398a3d172a33848655167954a2ab45288a3d23260b8410f8c9ea2772e4453750fb843e1bdc64f50f594ba297c5328b9114c543a689d8a52a093288c5c88a209eeb482c5374f4d86320f82730c66b051e199a5cac6f1172936a6170923481671d643ae81e70b9e02cc6d48e6d0eaa3e2c8bb912921f62ed47304da981661d740f385f30b9e36a2741d18114b936a62a38e2d09a21a7419483331b52432402d804f0dee458c5168d6312b2087c21c91e09ceb29345298a511722292a730cdf70b36204c3b28aa7147e252c37791ec9bef2a9451e821f21d1376e4c889cb13fe2b726dfc047008614b25bcca5105c229446718a26968b08d412b4787843e28ba2bfca5b1b7e29aa05dca1b15022de452240b38eba02cc05d8b450afe1e1c5329015154e29d451f8e8314511e1e0598b4501761d740f385cf229e25644af886d0fae1e1c37b8b99206a2e443aa9228968b02cc3ae87b7016602ec027875d03ce17dc2f985cf229e256c4ae895f1aca23bc3eb87870a8e1a745a283bd1ac610e41094d6388ca118c24f84e8968b1bdc52b8d6314b6295414a92468f0f2a4c53791671472367c51140bb81661d743db854b01661d740f385cf01762d14197874d05e6453c4af87d712ae1fbc4ac8cdf10da20446ed86f7173237dc1de903518c21e1c31e803f0d822bf490488f9161a06dc12e90491cf937de8f28a7b1bee1e1a6edca6f22ce28e452f82d31d160f9407981a50a52115409b4b9994aa28b45cc8a5c968b490c8da805b1b520d9656f8a2c81771d740f385cf229e256466f80b31dc6016c6d490cb145902ce3ae81e70b9e151c5d78acf242a11f48a7895912be21844368cdf0fae13ec05d80b31a8102ee3ae8547175e485423e81e70b9e02ea059cacf06ca02cc63084390a5203cc30dc31d1d16451a23eca65202a2a0c23e8a9881772b3c8a7895910c202ec27dca5b14f229ac50f8a4906ba31b205dd14f12be1f5c4ae88ef12ae21544ac864f046e15843788365017602ca1b2d1e514ce286c5228f9b14ad02ee4308acf017614cc50b8a19142a0d7459884fb05f902ee3ec800110c22b3c05d861b14aa26ec52190f5239e0ef464f8f0718da03d41118ad306ca241e41681fc8c37486473a87d9000221b456781b51eea186c26e8907077a3e741f289b30a0a38ca483c1b50c3613747ba92191cea1f640008cdf10da218456789b71482241c6718f070c8a0ecc28280f500d63d3205dc7d9000221b45678a17143228544d583bd06ba376c72187e11c6e3c1c5988b450176088c730514fa29e27148a38788816702cc5375249992e2912923c97d136e28b450b82d3197e367c0da853324321cac8559245876e302a921c05b14a902ce8b38a23149a02cc52f43038a660c0a920ca5114e6401451e523f8de2460c4ac895b19be359462f923b14dd48f633b8a9a8427084c097523b947248e63608cbe8cdf082c337480d81aa203291bc901219548d672487689047208c63a523394a2436451e523185c22cc23fac8cb1042142417682eb0fe948be3778a73240e28f2916c2ed0f8148969128aa68aff15fc549522b9f522a827c5cf8b14f948a689e8aaca44f01cc03886eaa44b29d45568a3f0d86488e37790cb2443240465f4f51851a3d44184820f01ca01da90fcc0b243b0ebc16583e4848b1f6c640804903e6091290dc2e118d925a619b8968a43316748d5c1b10c2d0f6e476891b0e560b2c1ed85d90bae2adc8d58e3287b7256448d88ed0c361e241ed872aa2f3337c8bc430391961f644308302a42f0b2c39252158abe32e2909c43908b948461708a10a41f0ff415883f69f173e2c541520d8ab225a2905cb9114d948268658a2ea40f32fc4808c86a40b0cec3a7c3330e9d480e1708820a403) (ReplayFast.packedGroup 6 0x9fe12e827e9dff39e47214e8f86c61daa101c203023537962f5863297a72ab48c98780933f32448af899e89131d943b4848902ae3d12582c8df07663ccc4ac4773955a2a5c5138a5114e6298c3658f9c8cdf29d45298ecd1559040e29e8bab0f321e94351874d0c5a040c33746cb911e2da4449886d139a1b2c30d466f8ee610cc33747758de237bc4ac886d1bc919be3518bab1da2373c3ba866e8ee72eac58287731da12c16351862d0a7a2dec5d587990f4a1e9c5e98b25160a10e42e78e6d0eae3a3c4e686f112b2257c66f87d71b7e19dc9474e8f882e2a8482c8aa69b7f29746308a5e97a703cc351853d16f62eac3d287a70f321d5c5678bd30de236fc6f7cac1228e1e0a6f2cacf0c3536fe4ac886d0c352f4e53a8a9914a6299480a87e1186a2f4a626c5851da1040e76f8b3b1b2202fc0818f7b0bfa38fc269824d1fb5306e36a8dee97ab2a9c10f85e697a729d41ae8f9b1d1e4854514496b83ee1b4c7ff491f8d2e1a745538aa103ee2ff241bc86124362a0a085c2e111ea23fc5648845173a179c120810b05fd1de62c691aa89c72c3439281b704e608e48ad44d5953214dc95144cf9dfe29fa23fc9a5151a2a5c2c38a8088af17a47d8444385ca10fe326887c85270dcc7b14257a03e03a43bc8007085e147a11ad24b21d508a649a89570f121cf4555413580ee0a046f240438a92010a07fc92b123e234c4d68dae81fb0cc4026928704ad010e0218331009a04d45e780dd037a03f411480ff0a5610f441b422981fa010c7d840fd81fa010c0268331026a03a40638c1b045238fc26784c50d421a6c351834d08be105c2fc83d71f1645dc2988b9b09d62a3c5468a89045b2e44543422980862f3c0de804d066204d406e80ff234e010c29440ff840208a400c40fd80860134198813501ba03a45e98c1b072e10fc145843d01fa01dc10490e081fb109422f896b0829010e2a490bf01fe04045e98293087e010c21e8e0f0a9203f411686a3069a42fc5e9829301fe10fc021843d0ea60e5c080804d046a27b42fe82d90f52470211ac095098a08d422f90c5230d0a4e2218549045a1a8c07e86a1217e040407f834d0662013437282930086138c100841708ae1134626822913da11fc7368f8b07ae171c26a85e922ee33bc49a8c4b24d6269464d447f8bf2148a149c54917a603f411686a3069a0134010843d08fe117c212839300ee0824862829304692f4e19880e5168b070c584447f88ae105424c84c108fd110e08080ff0a920cc4026844309c610f422f8b45093210525c2cad715452d162a48331168a2c240e190b6968b0cc4072811d222d138e0218201045227b4220845f09c60e4c1834443820203fc07e8331009a110c08e81c3168a27b485b8425008608041144b45812a3c6c0108425046a431403b4443a17e08b4350844d082e1a8c07e810101fe0d342a48331009a2c2406380e5222e10948ac81cf040208a44f68b451f160f5c22187ad22ee0fdc2988cef070a2e6c9218bd312661cbc27584ed12962a344e189f7131242ec7e144438bd2110a5a2c5f91c1d127e54a8a97152226946d7444389ce117c6198634887f08041cb90e0845b04042a4822d255210fc22089ec887f152495482d91036080407f843d0a4236fa116c0fd0a920cc402680e901ca047421f9159045a10f4231443f804208047a58bd50032110445c422da2b210941c9807705b62d1207ec5490662013434d822d01fa27b42218465098e2f9a07ec69b066201345c2854901fa06740de808b161210fc072846508c6127c88bc393222e01da116c22d05b2095a955c2470d150fb61f684311ab509563508254968b2d14034c09501220b6412b806907e54aa6198804d1612119423181c3093e42de1c990b700ed4a9e17380c905fd46f66258efb03e21c4c5eb863f18e6329484982f506f621f43f28e630b4d2b46058816115a13c46075832f0aae3c4409c457d89d62a3a23ec33706660cb42be875d08fa15f46d4c1e70f93179455d457d865a294c5418337145203541998a75151e15f454c8dc9155a0dcc2c88da88afb2a0c2758a5305c229d45148a8313b626842ff81b50b0e4064299857d081e233c5bf85d5173a1f5c475883f243a1f248de490f8ec2243a952c33d0a1935261b982d3168e0f7a479c373076631bc478895110c221b43eb82fb11e6415a56ac86d11e1243e27b8ad50eb215843aa8aad22522a7c378890f1a26352454b8af10e76384c49a84b115761fbc57f92709a93181c709490f8eb22ab43788a9f24ce44a44eb85610e72243c6968935126612b462587ef16d2441435b865d0f06332c1508d48921f1d044878184a5431d64950417d82fe05f418e52a38a7e28a2950c5f3088a478241ac1d3095a13840fd883511812b562e787590eaa2b54556529f841e19a2806c69520194a764278262a537285c90d8a40854f1b641535299a002369a4bdc21512f50e861d08a56a52f44545204b5f8e762d7c685529594ae0e845334eef9dde295a673cce7129500ce1b18c8d00661daa2d9c5b3150135ee6bd8d9ea4db49b483a5293950236bc53d4d31954a34c45264c019802286c2988a1ea5230404791528fa2fa440a2bfc57f1525490e52e8a6322d236ba8d0c01724853c167db91a11e094a3653c8a67148a3e6c50d528b882e2e7a944c21f0485)) (q (ReplayFast.packedGroup 6 0x19741898aac964314bc2228689a03e148a147c52f088a14a4291819f051e129e3498b28851f0a3c29784450a52148c0cf84a70d362ca2253c01d06821a22147c01d0a5e11142948523033e2c840278b290d260a3c59b84a71bfd2cde05f8970851f0a3c1084b298c4e205a590c325048e1b9434a8ed893f31d9455649ed95422a442e98a868d0f3af44c8424f849e4aaa124c68504921a3a1eac3cb002d091e1cb83250ee20c1c3a987570d3627b44fc83f505b2091c34383d50e3127e60c9910915e927b61fe83f7048e3bac34349ad8c7e08d2046c183150d022e045808c811f0c9471c839317ed0236047808d002d25be5418591151d24b6222914d214524ae10f8dca92532aa468c8aaa922b17e42fd84452296005a141c28305b9239628b8519085e03ac03b48d99e2e2bc246bc54d155d234e37688d88d4f24cc5b4893510ee1a9a462c5eb0f2d056617582ed0f8211dc0ac48c381d2154474848b589d62842446c5eb157500260f88009174a0bec0b08e7690d31a8493047fb807600f42f346738d3e1d220f1c1f70b6e3a4428b80c7082e3c5207fc69d127210cc752801508ce18bc46e40a393be278c6f98a06810b1c741f3404786522e22022c4a70a2d00de0f18868804714f422286971b22006e71f8d6280331b0453d40178046413c01b80a30036005c00c80470d2625ba011c085122a006400b801b0eb227e46fe87fb1b2e27b4327873f126a2f5c02288d701fe31cc2c88b63004501160228085810a1df438c4085806e0214051440f843e3a7a145cc130e1612ec33f40898e661cbc643877f159900de6cb8dfd0ff600dc704873912762b9c86540658806108a020c4eb0c8a2ac201bc041122a1d644fc80371bfa1fec6cb801b0032005c03288d70e7a24d45eb8089004616443ad892c811337f43fd806511ae010448a8759006e022400c801b002e011c4f68b63182a3fcc4d691a111ca02de2e78b3680cb0104022c75312290106020893316d200dc04483b316421a6c3be80190036005c02240419bfa1fec6cb873c806f006c00c801700ca3fcc0208915006e231405b85d30eba230a05bc01b0032005c05b8037118a2d9c4698385081e01947f98dfd0ff6010448a8d970516235c39e893316d20c943c28929074a38e40e58976806f37f43fd80651fe6010448a8d97002e006c00c80b70516235c39e893316d2386c564893517ae22d4446803705d22b0470e86730fda3f0a207c043016f3da405b801b002e00640328ff3008224542078dfd0ff6365c39e893316d224d45eb88c315920b84282892a96432ca4051492b8036006400b88b5111a00dc3aa875d11ae23143848ac0816f3da46fe87fb008224546cb873d12662da417080170032006c20788c315921d7462480b7077a2312339c0410dfa245205bcdfd0ff6365c39e893315920c6c18e8b69126a006c00c8017116a00dc3c18c050dda397c04280b7014619cc43e440f80ca3fcc6fe87fb008224546cb873d12662da46bc42558b0e13ac20740419bfa1fec6cb87390eb227e40328ff30032006c00b89350082028c8218b2112560a2c7b482e110fa13ac12a8edf00452c866fe87fb1b2e162c59042558032006c00b804713da13ac60a80228083383c338893516fe27b43ac89f900ca3fcc6fe8d970032006c00b80470082423c4728b25004640647b4828b064a095407f508f93da2f3e2a48bce9c1f01940d2893d11de1d644fc8ff31b2e006400d8017008e27b47078b250b9e423c01140659bfa1fec6cb80190036005c02389ed00ca150429585cf20262cbc6b980a2a087006400d8017008e019434586950c7e234a671c2e119c53dee10f8783193e256439891ec9bfb151c00d8017003237f2149c3b305c20a4a70ac86d11260f924dcc4e71371365e00c8017003614bc6fe49298bfe005c00c801b116a223401b8023125214c46cb87851c360f0c6778935127a30bc5eb88ef1bae1efc3b4841921a5365e4ab8bd71c2933b634b8b7c88db11b43b98b03a16e079a3b9ca9708fe3dea236c46d216e3382236c46d065a365a236c46d0f662192236c46d154a1a643d9874688db11b43d9904288db2a7c31e8a5114e62a5c5138773068633b411182250eba0b8455683b31416275c4ce8a8d17c627a418a887d160a2c0c43b80b71cc603dc1b78371103a1fc43f281470b1211b42bb4ced94e62ab41d98ced10da2564594477394a20b843b94bbb8a822eea862cd63098e119285bc7b31e0542ae541859b155936f66de82e914c54166290819f102d407e3138817033e14a280ac0d30a153ec67f583f29c6b11146758ec9098e47826eace351c7907266ea868a82e318cc31c817103913c3671680151e1935166a28cee9f27031c074850b15051c0e23a87030d6919463d585590e9d110e4fb8759141d002e5eb8b7f09d6043c3b2850904fa05842498c810f96018c40288a30016036417b8f930885002e00580b10ca1110e5bf8f5308862b4a7cec36124ed2f8e55685d3151925565f189e88d13255405f86889f372da44f442c792b2255c4ae895f11962f5c47787d717d2429c3b286170c3a471c1f2848f2156174c2eb85d91902270c1638a329ef7289c5398a81155a2a340da85330ba635444f44e79a02a39e48a34d1f9a3e2ab27b1ca870d922a32799c3b314d13c6e539859114cd) (ReplayFast.packedGroup 6 0x1114820862916ed367e37b8a2d05a60f644be89b70f0225644ad895d12be337c6b288ef0fae46bc8ec872b0ef2367c36b9244a5d72e2420991f114c54ba652e8a6309d6296c2c58509082e1d9435f8666a5cf17b40808bba99bb034c66e4525a14e0a9c64085251ee61e0a56ecb831a3a2b727fec6d706de07e47fe52e58dfe4b8e1da8782a5c3176418c8616a0c71764831400b96fe002c4b652df98e6297296ec2e7019e0bfa96dc72f0e6623328cbce930cb2195c0f88f688cc335fc3309196a51f14ec6b052438c9a1ada078c4450a822e92062c0f1018948be4ec85650ec9080e101850a89c7018427152198c7a48ba903d28f14bd3fce31e8ff295a300a45684d45a4fa490a381c63d240d135626a8aaa89f7166c6a2414da39213ea0a5c6450e05038e29992188117038c0454105829a022a078c14b0115037e06f808a81bb037404540ab8156022a00fc01f01e1007600e81048b6729f452b86ef0b654b66519859114614b5e78d8a68a5ab11042a4852aa5a7069431a52d1955a464c92987829c4f161c71352cf89d6163c2458b9e97a72f8c5e952cd96f22a02965ce9b0a1d4b2651990fb1511494e9298aac99cf291c5468a6919ce31aa963ca9714e606d451352c59296210466152c3874e2f42960ca8114ee295c50d8a6717a229e295fca350ba628ca95eca1f0ba62872958d0cf14f90ac61fe82b107ed4a1e1d283f6a15742ac54c4b6d955a464c5b64b3980da4a1c59c50ef8eb243bc787d2b11e1d43be3ac90eea57712bc33f50a1838e4282353c5d30d4d4ae62988cdca56f1ccc298850a89fb1cbc3b284fd0cad4ad6038828104161a8433442b185623faa656c58b19593aee170863d1d7508ce0f0823295ab2b5472b52b386c62d5a958cf590f654abe17081f71c891d4619a855f0d2e1d42930c69724c12fc65f882fa8d1b23c41b9868ca15b1a5c7818be720aa1e6485652ad8d2e11144698be695eb068457a529b82064a6a955c89b1146211c3f68ad300c62c042ea92a989e63e4248fc6a31cea247c51f52a39272079a817c0e9205d4a7e5498701153110463aa87c9253e1b948fa80c10b56153c2f2862d16f6104294fc7590eaa1f24351929b8a7a2ccc94bc74d250f0ccc3d9527794860ecc5294d1f94ea294c68f8abca4d7155c19b806ca4c343145f347c9976e079c3e4875503ce1d6485b4f298ab23ca2925cac114b547de0278d62a3db1e9458b51e5a0de28aa8bdca4305c241bc51751038dee32827bdc671148628ac5298f4707663dea479c2e111e5436655f837312d6252a7bacf7514e5412694b8a2b22f6292a81fd04914513abe36d8375207d21c65398871144d38be86c8a34992b3abc541477583b23252097c75723ca37f4717869f0c5a261c6cb87991cf247a42a387751ad603cc4ac895f0a52337c3eb8439025e440a8f4cd970f3239da115c22b165d479622290c51d11442e52c8a57142e40645205083a106442a7b5c4751ed546ce2dd8398a3572a242758a7ca34f2a1c2758a7aa34328cc2758a30a2bf067c6f1851aa29b47945415147948e13ac522513f8ba639f288bca69075a2962062c0c50115438694d8a56a1a729941718a528afb15f454150c58a8e1a5c2228e4109a62c82856c5471e061a5c22287b30f221d34295870f02020ce2847c3b311f122c625b8263109e22c404185dd211104ee5eb88770ed215d41ad813b06b11a160e3855b0c7507260e486848d070d5c3418578889f185c22786149f9721dc7e55059872e413e3d4877a9fa312b47e8504384c239ea7a7c0e51e9d410600d85229ac7151c34e8ceb088a39c42638d62a03f1a7c65d40e181c2022a2f8c6e3253d17be2f785f09ff70cbc2ae8bcc9c5f1e9c71742dd87ee0ff415882dc90f71a7409a45f18be2005a341c82b10f50086010801d23d21a0c3344807900e1d927f9c6f923661c8a7e1c783215a255c2c88bd7194a2a1a7b4c7bd08362b6a78bcbfd188e410278ac33512713bae52985ff1dbf39dc34b8c7d0a8e111402790c50d093abe2c38a8e9cef39dc0818a829cef1a8c27b847d976a151c23e4e398c7a10740168cdf09d6316437b88210cfa1e040ed895712b621dc3f78d651d723f2405c87c110961b048738afd18aa2c02707c1db0c7a163c2c984e32056383c32d44e399061b5c2714e0f83b60b848ad4e098f32365a6ffca471bfb0cb45da4dcb8bf6005a3f5c3b316d22b243c18e570dda1bdc10a87eb1525365e3518bbe995b174c68b4bd397a62a92631d03118c625b20b7c16f03950efe38683bf0f0531962c5880710bd30ce4e28a5a9803191c75740258bda00925fbc449174b148c2f48b218a524164291462b9b1e3fea2dcc1910c69133605f852f20f90d0607585b90a31024e04984cc817f0a3c222852f0a52148c0cf85e50bd602fc082428f980244fa05fcb210d36013c29784450a4614a40cf801f051e007425385cf017e2a745128a7f151614cc54a8341174a18ac65691f6974b2aac5548b378da61644409462b8ef631948fb43419866188422f40bf96421a6c2978445003e007439d893512662f5c5b48b37017d0ae600b823122dd02fe294804f0a46067c00f80bf003a129c8fb830d0682084403a8287086e117c26284e90c5218ac00b83f905720af43474b378a4614a40cf84a70b9e0d6c8fb8341072e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29148188a46989b312c5eb86570eca105c6264c1b9136029a364c6c90845002e2c8800a982717dc82d9291002d2e5e195902e9653165c69f48a1876e3862403c3b71e991abe81287688d4f03048fa45f78bf2372a2f9c5971c41132e1708b972435111e2fb85f3002d10fe06a82028797016c01a42b985d610fa142c5290a46040459442318da21b246ed415988fe02fc118828502b20ae439e86c315022a3454b84eb0d4d056623f81590e7a281c4e9899915162a5453f8aa9144a0f0c1e284eb18c632b42e9876501961c1c403894b0fe211dc3578e851041056623f8935126624f45eb887716d2310447787650002275c50590f915022a3454b834307860f142758be308321fc40ac8e470f010a1605f823108fe05a4142876515522a344508a96850b0a1415cc6c315510a1605f8f35046311fc5568aab150631ec54c4169929625146178b690e7a1e1454585d31529048e0b483c90796005c1e683a5070a1d5c1848b5d22b2378c0f4901d0246039422385230b9e134c2f484cb08fe105c8c3820f041208c415c8e69224e33c20b4c38506b20c245ae9159050a099c04882ad02d2479a4a9cc81183607e432f470b98261c2c4a94bd98e722f648524d5185c2312266cc2791df5319e2ee83b70f092ec63868e1e97330b848384b7386e6043a59ec93517ae41fa283c6550a0d28362a38f03088a1eac820804f066601b2504ce2d1ac60ccc0274035a4c200d248bc54f176121963cf8b168abb0ec40d483e48987154c66c41e38aba2cf2085c4450bca148a01ac0350216295c0f38a590d3a078c2c8858714c6261c52d41e38a8e042c52b84c3142e078c52d853303ce296450488ed119623ac5eb886514aa06d448b8a65006a1a7432787470f324ba2504c10b03ce296443281e314b6295c2618a170a6629540da891714ca00d434e897d136e151c30b861d0e8e17543cc8a631412233c46587d71296429c0878375243d282608581e714b2078c52d886514aa130c50b81b514ae14cc30e84d7006a1a74275910b0a12105c78649178ba6354497a41e390ca00d434e8a5f0ab2415453286f703c639e46f7895910da337c48b8baf1459245e5708731190d078e43285590986078a432c0350d3a2f2c1ec84c3142e00d434e810b03ce297c4f589b714b621941948333159e442c516804f118e087c5878ac9063e2b8407b854720821ebc21c867e90cb38b401a44c3806a48545168a5f0d3a042c52b81e714b213ac4b38acf20dd078e01a8a1714be290443287a50f3e078c8b88a62821700d408589170aa624e4219869d002a118e2338463098647f46334917821600d42b3c54f01fd042e52f810b145a00d4520856714ca1bdc8ca8a551412013c2a98ea508661a743d384671ec2298c26b86c3122d282678a80348acf290456780350eb2296450487990f421e7c5318a5b22e2159a504cea500691fd6532897d13d626dc52a8e7915a9042e085832d1482040c531833322e200d434f8b33159e0cdc50b8a5f03c61d643cf8a5914b6159e2c58bf106cb07a446d41e394aa299473c8b72821724e401ac36514aa042c0f1803514ba159c3cc92f3187a29022b3c0351756042a1b2c10b03c600d43d08baa8217042c97d8a5e8217297c52e8a2d03c600d43d0846b142e154c6288a411412355410f810a83c7297c8f88a6303c61d5452c41e394be47c45318a650dee0d9429781e314b6174c3fa87810f4e256466f85668feb299452f91f114c6078c52d803525ea256c6b28a6523e2298c37b8a5d02061b048ec436594be47c4531836514b6078e52f803503c61e942a7874714be1a8c97d41e38a9e29748258a41159e2e2419981e314590d965328a5f23e2298c37b80350ba61e044ac8cdf06ca1e9c2a985678e9e3d821b2ca650ba6297c8f88a63006a297452a8365142e040c6cf436594be299437b9215173100d68ed8a1703ce28345328a5f14ae29642758a5d0c7a1fd401a852f06ca29045678bf510ba338c8708a090ca21a8c8b88dc914c50d968258baf06ca295201aca5f03ce29645068a6523b6297452b8a170fea00d450b8a6514ae13ac52e863d12fa27ac4db86f71e6e29546f78adf12b2255c4ad88111196337c41080311aca31647068e0f0a16142406984e3205500d652f84eb0c7a27ac4db8a41159e418c06a882117ea1cd42c98959118e217467192a522c603d42b380349e6f156479b506394822b3c06a8bf5118e142a3faca5b0ba6297c31e897d136e458c29985d30b0e13ac4ac895712ba1fd443b803111de207475c80e320c6051a8edca0d14ca297c52e92f914aa48541b24a0d8ea6298c8ed85470f4231443a78a0ca3b7079c52c8a570ea6298c2c88a5f14ba4bf45009107129a35942a38baf23b54bf652a92f314814bee52a86ef14ba1b043818a2ca5f30cd42af91f11712298a97bc5570e994bd62e9914ea5e70bcc52f864f14c628048f88373157e43648ef894b129a2544516881110c2337c6b287d725e6296c90a8c8306e60bcc4be89eb136e285c4828fe3159e0ec470b8ff3232e2ada979c79f1be62eac87052db83e24b6c63452f1a0e6297a977c2791bbd4bb625f829d0fd94bae2758ab09eef35943eb8da720063dda79bc32925d52dc62a3903b16e217ac3cf8b771e6e114428d86390322378a922c547175e013c7818ceb0d2e) (q (ReplayFast.packedGroup 6 0x482c53a4c3b8eae011c3db41cb94a61e9c5538a83185a432c4818ebb1d4a2a820c9c7a706520e5c1fa83fd032636dc0e54b8b9966356461d8d5d11fb23f427b857d1cee2a9c5c58bc38eae1eda5c5c7a7178643a247ec13109ee15f454c8c9511fa2a8473b91f70abe3c7c7388d63088a049c8f084d30a5523f654c8e77147e3b7c5298d55200a23f453a8b8b163231d45144d5d953241d45564c3b99662a6483a8c3a9ab313dc9288cb30d3a2a843608a9909ee15f44078aad0d4628fc34b8aa7224a33b63ab8034996713dc6598c3b155a15f44c38ced0eae1a5c35187b69a630ba401a4ced979633b43518aa10c7e1b0451f92af0ab2412c5294ced8d221a7c553903721d132ce361876109ee1d942c88a8f03ce1d74926916498771d643aa8aac98530cd497b4bd1888a151c00d8e4095bf1b0c019413182621bb476448898f321d1a098c6f1161604c456f8ae90f322efa098c6f116160f443ac8adf0ec230a437781310eb61e843a4803513c2497c698894b10c22224511921b166629f2444c6f116162b7c09887a111112bce7369210826304c43788b0b0eb21bbc36183d118522bcc51c8c3b1d1e2f4261dc6f1161625443eb8c8d17a31d6c52f4af38dde2b7c3168a2302621bc4585875915120f44579875b006a45f45e84c2995e6162c3778a888f9f1f3c4754beb922a36425d6c64514212dde2758e4e8e930ca43a44b719d2e32ca57ac10920792b7e3788adf0ea62bd2098c6ef14dd037e2ab816d01be04c20d1c1f705a60d740d14b4b8a9e412a589ca690b1629ca588c32f0aae3c448174b0b8dde2a9a57ac69d22521a5c57486f10d461bbc37a8aa7153628e43ac83d115122bcc83f894b129a25444088d650fae45b477d89e103ea2bd457cc54708252bd651c89cf132a29bc1698da71926302c0d9837721212ba63778aa495bf1bbc34b8aa693fb464c552498b8e7624cc5b490f521d61cec49d8d651f9224cc5b48ae7126a2f5c6258ac113422ab4553898b1a4e3edc369863d2506424c3928767190e406a480c93b12662b9c5b489bd158236fa47bca99236a2b023fac6f103091dce1bc8fb31a410ac61cb82b1060d19b663387ed1ee63bca2e0c30b041e2fac18444d98e461cb4139829d15b11016219869d0aa6118a1cec6fd0bb62ffa114c6f11bdd07966e7839d1b9e083c1868dcf041e170414085150cd9067636b8658833717442c484d90c29049622281250d261a2c0e4821503ca11bc0cd8abb1b2214b407980a5003a067411487590eb61d4c438847f080a45ca114c05b24ea1dcc3ae87f50eaa3e220cdc46f0d261a2c0e481e5187639c486286ed0b9e17dc31384a7088e2bd459085ed033614bc29d805b0ee624d4114873d23091dce5bf87732216296a3b9cbd706b21d5c1ad877308fe1da2237cc0f0a9211ba092c125118b303c2a4844508df39c434981010a46134c81042cd85021dea092c125149e0b3456f8a531e8e2312166c125149e290c51589e712f226cc47b890113fa294439d8935126624fc5eb887716d21f5c56f8a5324ee085c78088df13d2319c602902d059a173c5248bbb01e60c74190873305da086c3f38ab7103e2b6c3de81470b2a11bc2bc4adf9486049452788f7120227f4528873b127e1f5c49a8bd70eb629048979171194e043c0798b63148927f63a98125149e294c4b5cb4b118924060928993149d23de5238125149e1d6452988c50eb22d2a092c33919da0ce47168a4d067228545218a2b0a8e292c10f897913661d2c1698adf14a61d640928799148e2924528907f1e2e1b4c4a6895103ea39fc7bb48c58efa49dc614486595d22b822f7c77d0bdd1e7e89692d90d86191489691a124211e5e5568a751542436451f40ed962203b48a2476da27631344ab4717a44a1bc433092d925ae4ac41698d3b12023632330cd9b22320ecc6ae92088c670b841d98df9157917be7bd8a4c88a3494c8b343d18ab2049434e905485f71fbc2b489d8857b1bec4fe417191ee00d2092c5590bd635642f585590a4e2eb481d86970f3e156417d874b0bd61bb41e88717002e0af43a98e6d0eb644a45bb80350872114431986390b0a04940b8903716e2372c2f79135154a28f45138b13150117be1b4876d1296337c4b58c5f14710bee17d855920aa2c2c825879f0ab217ac3cb8b770a4e11440ce817087d71b4c84a42fb8ea62eb42ac879f0bde21943ad83d10eb239b4894866105f6293452891e507d6367c8a34661947217ac293879701e60e942918439071d0bee3ad81f70cb217ac47f8797173a0e94293852305f603cc21c838f24bd17be3ad8ace87d7290c4f0904887a31e7c1e888c50cc21e7c2ac874b066628dc70f92290dda1d645438a4b0eb61d4c01a8a9f0d860da458b8a9b1cda321c4818bd70fde393c3b685690d690f4633083cf0bde0f4400b85590f3e1d2c27283ea8cc319843a98a9e8cc3387c5368b6b0eb600d489886610d8637548768699207519863ad80351c3e292c3ac8a871536498c4c889cb13fe1b0c73686ef15f2198483b847708e2410a70fc75b0ea62a7c2ac904b14da1e7c3a5832d146e00d41b18e6f162e2a6a70ccaa50ec24ac46864e0f943a035453b4dcb8ab21e7c3cb8711149a1d6c567875314a21b0c3ac80350dda41543518a2b23ca401c8a38a431b3f421c5b84cf18eba) (ReplayFast.packedGroup 6 0x3f442b943b5a35e1c341da8bc6872b0b7c7c58151073e3dd40f385ff0ace16048678a391512265450189cf153617742ed86d308fa252c4a68945119635944298cbf1b4e1bfc3f68ab71176138420f8483072a46ac228458185be05441cf8f750dee2e4451b83b3043e1e0c88189590e6245e22b3c2df02a244f41cfd037073d11f65c886d3219e1d92228cab50a1e02bc749439f82a20b7c1cf869703ce064c1e9847f22ee3e2c8948813153e2a345528bd31fbe38e44ac43d3a2ee27b42e98be317222a220c9c3290f4e2c640c9839705620c1c0b780911fd50e7e1948b7c85bf08cc6578233073e079c3ae82df00690e7e0628451009e159c062839f15022a3455284eb24650e7e06282331dae1eac23f845102a21bc41e9839f148e1ec452443d394ee1e5c53c439f8de21cdc68787810f064af40c683c305c20e7c54284eb03950e7e06a923506f60de429985d3004e270c60586c31bcd0b7e02d8543162d0afe534879f15110ad64269030846708cc02782b50ace079a15ac0c50466013c2b3871719c109a63d98ed684671144062c151018a1d5407085ad0b02189c2f7823314724afc8d09230846711f45338a4507660b848ca92ad14f9038634e8986818b1a7406280e10cd1031634e80c50852199c34e80e18ee22efa062c7570d3a17c4103826910f60e7c77180e1056a0b7c4c383d3009e1a742a390411ac6110411985c7057e005c65a80c4839b073483f48378942117a0e6c1cd1295170607485c08cdf0abc1f946619d76240a2a1c7ab00b5114622884f70cc219bc268845109ee157c34e91330a86079c38b466f8abe2a340f3875d18fa32e488d44518abe1a7433788371d1a234454080ff12720cdc83e845091a31a7433788371d1a0544468855f123f1a746b048db87662e8c84248d18262299c36183b3182e1e0c01a895717ae2af47718cf0906f2c0453c466f82a204c42ff8b010cde2a043cb8a768cc3054427586610bfe174c2c388371e1e34449188aa48cc3054446885910c4e157c65c84d10cc12346771815109ee13ac09885610d3a2a5c5288e8d05c2494c3c1895717ae393c9568e18906f04c477187b194a21e5e3618cac8cdf157c39b81e70eba31f459c90ee88fb08dc3aa81511e421e9c23e8f3305c24ab4964447d8eaa3c843d3847d02a204c431385870ba613ac8c1895912ae257c4308cdf10ee1f5c2b990cb132a280c4e7911914de0b8464f82d30436324c0ca883f1ed5189e2af869d0a872f342228e3523c2049c31392d488fb08dc0a88a8514d613ac7178a9305c20ecc95641cb9c5e2a4a0a8c151129620443d88a5308fa1d5473b8a3f1aaa2a8434e8987039511f646887b102a2252c430881108fa2ab42a187ab17962c5c561891e8a87294c55685430d8629d41b98797175619bc68180c703d236d428d88db0c46105c5508d9113ca2a9a3cbca75155a28fc3cb912d217a2a9a23ec8d10a862ab43d88a5302a2252c5418da9151e15f42c8847d106e2a844b484d1024a489241bcaad0d8618fc908447d955a294c4088a2908fa2a846aa8a3f0ca229d41b9883688fb2b0c906847d0f560ce2468c8d1147e1a8c94d88d1147e11f6351847c91a31ec452981511296337c46588111aaa2a845808a8315322ab45048a750f6623447908a28941313448658a09154d2c067528b0109a21eca3d8c151129e23bc4a28853129a244c6b2894b0fb2204450789a113b604c46fe8a3f0f622a843608afd030a2f0c5568b8b1df6275419481e903da07d420184851a0200d412f9037153234ec391823b09ba30a427b8aff2556029a614ca99155a18fc3608a0f1342276c54190ab02ce30a43a6869703ce2a3c2be85d51cc930a6297855f218e28a25e1cbc30eae37f42ac91ed18512f0e6fe82f31532151c0238eeb17852e2e65f8a748f6337f451f81511296337c3d888fda1962a9a3d8cdfd1dc6013c2b3c69d1c69072e47e81ca82a31ec45c58a8302a2153c8258c3d185a2ab453a856706260dd455086c10eca059431f81510bfe2e2c50789a113b604c451f924f1236246440887ef1df6424c57d81ed1902169c23b856915a60bb441047b18ace30b45568aa117162a0c0a8854f14a6421453a87ab0e960ccc51f89a7162e1ec2616c56715421b045c58a8302a230b4529854f0f4a16dc3a587571a6200d47488517018e105c4e488ff173a0bf417f835d03ee29d41998a3e985b2e2c54181510a9e1e9482587570e960cb48f687b68acf2e2c54181510ace1e947524c29a0961eda2b3c151155a159c52990851fa629d22b3cb8b1506159c0a8418f865a2fe20a8cb8b1506072c0c7815116033a9449c87b30666013c20241519716072c55686c315322a0c50789a102622a84372907f18e62a3c2c285a10b3e104451f85530a2e105c06089c911ea312c57b891915f62bf46c08d3b0e4632fc3f4806309ba29d442788b708f20034580834302a20ca43a6418f9716072c541818f1d4a1a7461487b2831f30b45c58a8303962ab43618aa118e616140c78a531a3e35fc7ac87b0985b2e2c0e58aad15322a0c19b89391542104483f8a8e83972a0c93081cb185a39dc51f4c2d82622a9c58c8a75185a04b455086c10e0504b634e8433179204b47cf4c2d94ea2c4452984052415072e5419261026239dc51f8c2d009e30ec52981cb080a))) (q (ReplayFast.packedGroup 6 0x69c1ffc58d0b3a2a3c4878a82834f1ce449d8d650e460dfc14e805d126a312c32c81e9127a23bc5bf83d9141e26844ed861d0c2a06c40d3908d1452020c55b885b05aa41340f68a53072e0c9c18780e91f263cfc541410d95561ce449a8c4b0cb2195c49e88ef12662b2449d8d6500220f6454c8a0f1342276c08680610922106c2458e6724d218741bf908d03020a740ef87f10106216c16a81ed04721f04176838381ea0c7a086caab0e7224d46258657082e19640f4893d188224ec6b28b7f04fe00441ec8a99141e26844ed838303ee07c40fc8a3f09b232043f284d709ba22943ef804b021a2a0c20e8e551daa142c308843b07fe2a9c34d844508c2013408d8a2887ff2b9c68541ab8a92117c2338445069904364d08a0f0fca227c20b873912762b9c27b84210802043406381ab145209442aa82db1b9e145a128c331009a206c128869b042a317455341ab8e7224f4620893b1342276c08b811b01e606ac6058e7f16762a9a1c1caab0e7224d4625865903d2195c49d8ae70c9e09fc0088a53072e0e0c2b383ff08020c34859830701160c944de85819b222cec0cf801c8acf13dc50789a10ace0c9451f81f51c01159e0f48397060d0e0e13f8a5300220e5c5558739126a312c32c81e9070607d468d8a3e87071ce449a8c4b0cae2a0c20e8a530cb207a449d8d6510aa1d841ec8a99141e26844ed8c810fca1fa456d88850706159c43e84ef1daa0e8c0e98a3f09b20c9426e8b5d14ca3de41a745679342276c2e6427f955a09fc3699111126a2f5c2b390ab13f1159e13f8011222224d46258aab0ace160455686d30a7618fc32b84170fee145a2c0caab153214dc85f8a288acf13dc008827f222224ec6b28935189e2f5c6258aad0da62aac54c8a0f1342294c2e385810ace28fc725904d0c821dcc60f8e008b032ab43698bd714a613dc6258aab141e26842e281f90b01171e1bd85a10edd171644b865f0eca1d9c32085a10b3e0de4700458198962ab4369864f141e05ac77d863f0fc5159e11b8aad0da62f5c5298c4b07b2283c4d087651c463bec2cf860d09b109fe55686c304fd147629d90b51f56146c4d8804f011601dc21e883684ff09fc5569121155509fe8558aa104fe3eba1bfc73905df2d44396427f84fe10cc855427f955a2aac6d28433185e2a646778a8280232aac00882ef04fe0dfc550851d086642ac63f89f88a3b2ab4555873d126a2f5c3b285851f5642aa1bfc01104fe2ab4555837f1b5e42ac280c58519910dfe5568aab0e7a24d4625864f13a909fe5568aab153214bc29b853114522a0c13f8aa106fe35c429f437f94ea4304529427f94ea10cc55790b50b0a09fc52942ef80221b0c556427f86e634fa11fc1e51c7502de3bd866501d60a02008c01105e61d5c5328a750f6a2aac54c89a113b61d5454780b715420c145418c950afa14c41bf823f0b8a054c177928b154e2a8413f86bf1abd0bbe2988cef0c8a1bbc5cf893b12662fd45b08d6505de0bc420088671cd509fe2988aa11342276c5538f850d260b4c39d866b127624f449f81e91aca23bc65f8da70a021bd4605835f04fd08fe0038aa1060a2a0c53a877b0d7e1ce449a893b16fe35945ef850b018e0c340f4820d147e0b4c8bf8cbf047e2a9c376897a86ff14c455089a113b6120437084311abe2a9c5858cef0c8a2d845cf893317ea100417782f11cd50c1621981e50a3a03ac14083050ef502de3aa801114ea2aac1bf80b711f6304205bca830c9e2aac54c816b082e02dc29b90b5145102de327816b082e2a0c5558a8f15321ce41c48935127621dc3f78567216a3eac6c88a290b0a02da2b3cae71aca18fc3608a0f1342276c5538b0b13ba316c73f8e6715fa3e8c3928403014e06dc955437f95561d5c5328755151e2a642988cef0b0e13ac49a8b9f16fe0dfc28545018baa389a27ac43b096a12ec2b9446d8c860ea61778bf4871313743798d2c86ff140493f40118eae299453a8aab14a61cec49a8c4f190a07a43ab8a9914a6432455590d300222a0c5328a7506ba0dfc5508af115de105c063810c86ff08dc3278755151e0dfc34a8cd486ff0d744d089db154e2c2c39d8389126a24ec27984f1189e35945738fa318b6004c3dc4011846e299453a835d155626844ed8cef126a24ec6278d6515ce321417e80cf06fe004455383a916160e247d18ed5120d0ea60e88ad68023299453a835d126a313c17e80cf12662b2400883a903a23bfa1d4cac91342276c27a846c802324fc3eb8c2f059600441d486f504be1fe227ac7bd1e7e3d22236c671046e20e41138efe86ff29d45328aab19de24d46278efd190a312c50789db0c9e0cf40b542458c7e1fa43f2884f0f82100c0c286bb0dea098a0c3c7cb0fca207c3e08403030d06760fb837f033a09d4822824486ff1fa43f288850fbe46e41bf415d82ba058408d43959466291c27a8a58858f0e7c16f8151072a1ecc2b3847f0a8e3c0c492846d1eea3e2c8bb83d3207e460c1d98533036a0b1a2b3c39f16060e561ca845198fa49121cac5ff073e0b7c0a881e71eea3e2c1ca86f10f0225644ab895b19be2f5c43b8d6508a226744eb8a0b147a2a7c5468aa524e60b4c65f83b50e561b5436b84af09c222ec45e87ed15b6164c09e8eb888a3429c153847d13fe2a1c54d899121da469c2c88eaf0e56) (q (ReplayFast.packedGroup 6 0x19f2177c231135e00f401c803f05de271c3d5832993760c4637b867f1216211466142ef8ce20bbc4e181e706221d0c9514311807a00ec01f8bc9065226ec1d987d106410bbe2e9803d007e1bdc6924231846237f44d94231825e275c11889db0ce20bbc4df81e713861644188809913750c4609789d700763672177c12f13ae00ec29e85130ff626ec1708d9d10d60dcc2c28c4f17b908c634f862d135604bc4eb803900761d6481d87a11386271c4dd858b036a37f44d98c6f1296232c3ec9019022604647c389be83971fec4d9411b9ede082c6e740a3807e2d7a050c693088a2f9c22e84c71641027e175922c813b100c44e86c88137072c524407d8e02084c20491a280f7295c531810f14b101e655292b1237d01562d18e5080a730f473a405180a60144503811b13c60154196833713ce277c03c8a0b0206079c4fb831113f61e946cb40798236278c0288a0700aa0cb44f382e1066e277c03c89ef06e608c4449889110c22f5c17e8c6d018e27cc69b8db480f3046c4f18051176e281a029c05300ab046c4f18051176a281a029c0530236278c0288a07013e0274196833313ce27bc1d983e5112621b424b8e5680a7046c4f18051140e1a64507844307a227ec0298a0b0f3237cc65d89df13ce2ccc188405380a627bc5078051140e0f444fd84430b1601540288a070236278c19689e7168e08c202ac44300a2281c50783d113f6162c08d89e30d322f9c0288a0707a227ec08d89e3013e028437686c30e52248447791c70a5e01b2029ca0f00a2281c3d08051140e046c4f186991976279c50783d113f6110c5d5831101450146029805500f201ec03e80510136376c39d893b1aca027c0508972813701e403d805300fa014402a862b0236278c177900d13ce026c04e811113e623144ef85350e7a035462246e78dda39c2177c6bf013e0284177462b8c56065a370c6ef1c251b5e29d8433136119963608e128c571cec49d8d650dde3f22073cfd701ce18aa21fc6e120b107060748edd04123f5a08dc1c1140e1cec49d8bdf02350c4604d809d13e613ac2c38533087d070638b81c1123508c61b98ee48383210408dc07900f6014c03e805100aa046c0cb809f01364a2208dc1c1140e046c0f486648383014c02a807900f601f402881c11bb6046c0f4809f01423cc4420891b02621b0439341c18236111434982370ee6281c744868b0576322a08dc11b13ce070450383110d2608c2188c6d7046301f403d807900aa01440298ddb1f2e311c6aa41c18382282c08d89e70e2e246c4088d5513fe1a44335823708663c0c3cc82de8383046c4f38231038227ec04f80a102621ca448c8bd708c2380c4f5875d13ed070611881c113de027c05081310e52246c4088d5513fe1a445e541c186e60704772423180fa01ec03c805500a21afc11886910cd1046e1888a0702360c2c186832906b627bc77288951aca1c5a08dc311140e031c37389df023614bc3b883291ae91dc638b89230fae246c42087d9013e026c04e89ef022646dc18b824282370c44503811b0e2f04c47e4411b8dce277c063809b013a246c3ec811a8dcf0c4463e8a0686230c445058717013e0284361837e859b03ac0f282cc86231b9c063871700a601f402a807b00a201e404f809b013a1dc46ed863f0e7224ec49e893f17be31043eb82430236277c07489f30f3e0c1c19389ef236e0c441d992eb08851e7e1ad83971dca27ba3b8c0c70136027439e893d1882046c4ef80e505021a4c33446e78e2e1b9c505907b061a27bc1ad8be51dc91b9e38b86e70e791c5e39b805300fa015403d805100f2027c04d809d0e2e031c3b88a0b0f3e376c31f873b126a24ec49e893f17be31043eb82430f62277c05f8f9502251ec6297809f013a03a44f9853113f6042c4fb84eb10fa0ba418889eb07ca3fbc4f7479f899a1a4c07285f102691dc638b80c70a5e1dc407489f30a6227ec08589f70ef316446b747738d261b5a3b8c737013602744ef80bf16761cec079893d1882044a3b7c5ed1bc51c5e38b8a0b061a0d6c1cb89ef183a3b9238bc73b0dcf24d45eb830d06b60c4a36bc09f0142199439d81e9127619a46b286e685df0bbc39d46658e762d4c79846539d9e0b52313c46117e5184654c8531150517361928b5c8b9701dc6c78c388b8b274c4cc8ab8883709ec804841a8acf2b8410f91ea8a270ccc5fc4507a3a62712230cbd719d1106e3298d4e80e301d403885ca87ff11140e442f782a22aaa128c2f7256d06c626e85d10c2906ae3988506834f1b04086caab0e7224d4625864f04fe004454c86590cae07a420b810d034e135c26e83ff0356294c1cb8251036214ec20d41b195561ce449e88ef1532004413f839704a228a40d886170b9e310449d8ae70c9e2a0c0698461060e0c9408a8ef709b303cc5a444618872111418383251379106e1838325009e117c23384450d49094619383068357105c0f48aab0e7224f4620893516fe2a6450789a113b607dc0f88a3f04a213dc20e8e550a163d4c3de857d0fba012c4da8a29009a06aa128ca3f05e6054c20b8739127a23bc620893b15ce2a6450789db1506106c2b0853b1f56146c6e785bf018e0b6c1288a291d3206c43bc8b3b0baa046c553804b1cfe3782128c251009a10e4289441ba3a22a3a1ffcaab0c9e0ffa0d3caab0c9e) (ReplayFast.packedGroup 6 0x32ac8d0411d840e42fc263801b08fe152402187370a461114072d15d21fd037606e85490a52047400d812901ca152408085fd1c7e047c1938308823b03742a4852281bb006c09480e5098e152402183270e6e10e4222843d088204cc06e81c300ee149c08e8f2d040a0c3a06ec737064e041c06e8f4b0a0e149c0808017079225da099c3270bfa06f40d0897681cb0c9c09b85f7079e03940e1807705ae0a1a072c5f7079e17e42a490bf00860c9c1f982d709d201dc0728133061e148422e83fd1e9610a406e43fd8f76084209bc549217e0c9c29192912332149c2208f2d1e9610dc2748467023e0c22094c043064e1cdc09481c300ee04dc1fe81c300ee0c9c2fb82d7079e0a1e3c783f4826f06f400d84c70a92010c19387370e7624cc5b4827f0f5a0ff42e785fd0f0a11041d28137050e0fd21fec46f088a11347a086a4826f0c3c08e85288253131c2a483270e6e04a42208455026e04e408080e5002e01dc16b83f307fa0f3c3d64129898e152439d893316d2148c19385cf025217dc1e7878f07ed04a639b827f0f5a4a1c3c2401b803615241a681290a450d363ac854900860c9c08387370872111421e834d01ba3d2c3ae850681bb037479681328a0f1cec49a893b12662b9c5b48ac9137a12fc52f8a5d125628b225fc051005e21541748ac1138a0ef47458c49097e1ac472f446f8a9214ac08e8308803706f43ac84c7064e1cdc13f801b025215243ac875d0a4e0c2c29191991e5a081c22286f1131504a626387370eb209fc85f85cf0eba04a422287370eb209fc2a4812908de14a46a280f30a0d04a6613916280371d6439b827f217e15241938129023a303c1a68f230b9e006c21c843d01ba3d2c7c591770e7614c449d8e8715ce1d746df44c78eaa17b41cb854900860c9c39b8c19060e04a408e862b012a110496a8c8b1c7e1314269845f0cc6131a315c5ed064e306408e81bd0ea615242fe85268bdb010c3a983970a920c9c3ab8309060e17b4315809112ca3fac0d083f28c5715242fe91990a46037421c8445040e1cec48086f1161517b604a91091f61131e34786a4855b03741844283855a0a0a212cbd710fa1da49334329891a1382121ca8f155a2a0c55082418b22349a0e5c3a50efe3ba41f941bf89d6161c95c41178ab6071c19383070612083c10380dd1f02109421e84e7082a127431a40a380e20b7201fc1c7064e18dc0df86850bd2139c00b8393241d00f63d185eb0c6d00ee2f485ed002d00e60e38043064e1ea4158402f8652274c05189bb005e045c4998ac90072271c120803b0a6e26ac85f81ca80770144017803f139e36442e78243088a00ec4eb8039138e045c4998b6912762f7c49a8bd7185e028c01e896110be270c3ac844713b61d943b387810f0a375c2cf86ed229626bc7ea8b59077a220a01cc02f007e273c2a6907d0072090601d86c313ad00e608b893b17be131c4d78fd5136624d45eb803b13ae00bc01c89ab1b5614fa01cc4c7135e045c49d8bdf007200f412081e9005e3f544d9854d014626ec01f89cf020e013c2228b3b1b2226e42f683931bc60c32263c03f139e1a6c017854d007e273c191c4451749090e017803f139e08c6349928e80771d5c4db832913a600f401d875313b6264c1914117865208c2051c32913a6264c01e803b0642329c1d989b70eb6276a017c32913a6028c4ed802f137626fc12189ab0a6a1cf44998ac9007a00ec663402f937e0ca44e98243135614d401789af0146276c01e803900761ce4499893d1592310419187fb022e26dc4d980c7070a0c941844243807e273c0178285135d00be19489d30e7600e401e893b17be090412182c1127a31044998ac90146276c4df832913a600fc4e7803b0646179c19089b713660e941d989bb070a131c29880bf138e0c9c01744c783d226dc4dd8385007200ec1868fef018e045c4d540a3807e273c33e803f139e11144df862b1366131c0518759138613ac19489d30a6219ec4e586930392081c945866a8c571fec194899313a5028e4df832913a600fc4e7803d007200ec31589b30d92271c2988285014626aa364c03f111a273a315c03f139e18ac33ec88d138d18ae01f89cf0c56105c6ad89cb0cf70ca44e98759138626fc3a989d7167a33ba315c03f139e111434d867b137e131c3ac89c309d618ac28442858d3611142a482848cf70ca401f89cf0a5e0a1405f462b918e2b2401e803b0eb6328c4db44c78eb2270c2c8875313ad125e34b8f591419110e3738782865300fc93089ce81470b84406403f8c8a00fc33e890b10e61fea01fc0a3007e365c4d9867d121626bc0518873108a00f401c803b063e090417481e9006a340466189ba837f17b40df43118a763db201fc03f0147028c4e942ef926a2f5c70142318e76274a01fc03f13b608c44e5803d17221bdc62c89d715ce1e9c3ab895b1376355c4db403f8462272c31e803d007e1d643cc83d11386275c4e3907f1296337c098867a846300f401c8231135e0bbc4d9831113b61d643cc83d10f42270c4eb89c71376162c9628c6e862308c4338803d007e1df419483110f56271c37b867f15ce256c3c085d313862c040f34311935e26ec01e8039007e0c42194c231135e00f401c803f0f4e0ca2177c231135e00f401c803b05de276c3d089bb198620f45878ac91d86)))) (q (q (ReplayFast.packedGroup 6 0x2e4451b409f85820e1c1fa402f805e027a028c0510b89106e028841a8e87014472e424580a200bc122419d80a200bc0ce4727805e01448ea471780a23fc2005c02f00a2002a384c05112a50fbe017805107dd19b601780510cd90af6017805105791b9e017805125551b26028802f1ed51ace028802f232d1ac6028802f25d91a96028802f15b91a3e017805115a91a36028802f0d1919f6017805111e5149601780510a4919ee01780511161138e02884e28cdf01447ce466380a200bc7b4400980a20022227c02f089d18ae028802f11d118a6017805115a1188e017805120550a4e01780510525122602884888c43014401791bc8c3f01448ad45fb805e014479345f980a23c122f6c02f00a241922e1c02f1d01169e0178e6a8a43014456c43db80a200bc1ed4303805e01441814507805e014471944ff805e42ea264c051005e3952263c02f00a22e4a253c0511105127e02887e28933014401788e688fb014401791b086ab01441aa446f80a200bc7bc445d805e014473d445980a200bc4784437805e4112217c02f00a23dca212c02f00a23bd2203c051005e187a0b3c051005e059a09fc02f00a204fa1fec0511e890fc60288f3c87db00bc0288e64879f00bc73143a3805e3b021a6c02f00a20e8a19ec02f00a20cf2090c02f0241030e02880c2868f00bc02886b2861f01447fa42dd805e3cfa16bc02f1da90abe0288ee6855b00bc7494287805e01442034283805e01447c6424380a2169a117c02f00a23dc20efc02f03bd08460178c0a840f00bc3e3400f805e003a0f0c02f0f89072e01787bc837b00bc0288ea0834f00bc3e041a1805e2b4a0c3c02f00a22ada0acc02f00a21fc209dc051005e1fb209bc02f00a21f32099c02f00a21f9a041c02f00a2020a091c0510f95047e02887e880c70144031411d80a21f9208bc05115b504360288c80821700bc4a340e5805e01443d740dd80a200bc38440a5805e014462a40a380a22b92050cd8f0a9a2392049c2e914c101ee8688aa680e32a9c550863d02190096012844500361d642f585f70bf61d4c38884a7122a01c401285f7088a1c4434782af079e17ec2f5801b167614ec6f185190a3636b4217878f08b101c68948737017e11fc038873f252624d45eb8765151a2a7c175803e804b00946c88445003601ec3498e7101260c9476c40938e221a4c34581c919160084335843112e203bc3a9922680e30144017873f127a3104000893510ee2f5c625873708fe127c89492930eca2a3451e8a9f21ca499c5138c9b00e213ac0df81f500622054069818680f700943ac8abb00361cdc6c880bf0eb61d4c23f91291a8a4a4c63c8071951a2a7c174803f89d633d2012cabb00361cdc6c880bf088a01c401f869b064a14b4052801d1bc60fb460c873d04fe00944998b69102e2f9c26486ed0b061d743c18585046a36bc87c40258e6e09fc39e893316d202940918024807f2d2400d8abb1b221cdc049801b1b221cdc05f8071003a11140e48abb0d2603cc39f893315922da439b8235007e0094745807a80e3006c55d8d910e6e01c4049c75d0eae0562038cd9100361cdc05f8abb012639c439e893316d208d401f802500e22b0403dc7551a8901c632e877f1ad500963788024807f18fc0d34025a49638145608a588037152400d8025088a00e42f585228073006c2a4802502164b9c01c90bf007e0d6c1c9838509ce01c45dd83f101e6161425280a104861cec69f893314c62b2474540718216111425382430e7624d44998bd716d22b243ea807a807f006c2a48025021600e422292e7217e13fc2e785e9094e005c1218025088a0c9c021801b038e2ffc376868f045e42bc33740258036071c2a480250bca0d342914025803600e40218071070a00fc01285850c46045c39b80e4804b006c01c832700e20e1401f87a3038e42fc2a480430146139c01286350e76173c2f489351266005c5b483c91c0e0fcc5478aad0afa25bc141813a8147006c01c832700e20e1401f87a3038e42fc7a882431f161cec49a893b12662f5c6b28b691c0e428426b865d03961e0c4fe8c2b08fa2a6a038c01b007242fc2a48043020e04741c980710e7624cc56480dd022e00fc3d1824321ea141c7058e8a807f00e40e38549217e010c19380a3007d03762a486210c5200fa038d0bf003600e40e38b1f01ba0474021873b0266047c2e790a100e23e02099c73b126a2f5c06e8d3f00f625bc75f92b0823b006c01c81c7217e152402184e7163e037408e86350b9e1cec499811f16d234fc8b1896e823f24d4499887716d2458c51f8a8f14ca2a9c2be896f0aea0ba41a38acc823b42fc00d8039038e139c58f80dd00ea1cdc2a48043064e041c2c284a51a7e0d6c16e85c3022e1a94909850681bb298c5528ebf1559006e2a490bf0086131c00d80dd06b60e4c1c28481023e193c21880a1005e11fc39d8d3f126a2a344ce8a81152e298c55281bf09d614c41748c0110fa2e7c08e8649015a39aa08fc35b0e7624d45eb807b05d20d6c23f873b1a7e24d45468a8109d6109208ec73b126a24cc5eb8ac90ed20c7c51e821f15490376193830701ba01d42a48043064e04741088431055a10f420a849908be0c2408f8528823b42fc263801b08fe010c39b820703c204740728549088a14a48b7868f02021e542fe41298e5e) (q (ReplayFast.packedGroup 6 0x382411641db80da47b4116406d845a1a8c4c38a89045a3824116833714d2054437b806d11ea2da46ab8cec80db0544542806d14ee485450e833714d2076c0948a87046e26246ff86f70a6616642ce8303190625641ed810d09ba180c3c28881076e04ea19bc22d06661a8c1c8422d80da076c23f865100da076c23f822d15120cdc7948a46866f29a403681db08fe0f440a88a8d14ee04a41b98f3302623f0a116c06d03b611fc1e88151151a04a4116406d975601b461e8a4680db076c2c281030a7a3b446da8a8d082e031c0368a8902522a1c3698b9113ca054447d87a1129a2afc534406d80da0ccc5348ecd10c2252c84241db88c629dc0ed8baa85970cdc97b41db88c629dc0ed81031519076e094855d148e118c53b8a8713121b4c0ed8a8924d61a6450e836512a21f5c1658a8507a2245c0a88a691e660a4c57a8d8a8597118c53b82cb14d20ccc31742cb88c629dc2ae8a470252076c544836512a21f5c4a788ef129a244c4a5886124d6287454386d30ec226241ec8373036a24141f382cb05a204c4673863f1a8e2bec17089f1076207c41318e170422213c6dd84b70105076e0948a870da61574523846314ee1cdc4c48b9102a20f443d08a8514d20dcc635894b129a2544408886119be35943eb8c8317fa27940ed81f11b6632e450e8ecd1fc62414068866307623fcc0c3462f8e6e36cc5f745c58a7a3b444d885c88abb118c61e8a7688c7118c90a8a1c88c7118c6ff44679ace1e0a231c98901aa118c2998a850d460f44328898702a229a41498a8c88c71a8c2318a8d08ce0ccc1c8446794d2118c54686a302522a1c11b8989130e47a45428303036a3ccc44988ed12b218746a9878288c70354231850b0e662ed4199923506e629a2231c8cb12960d960948c73150d04a60948a69176e3b5c0948a69057e1e8416f42bf9dae04a453487ab0f4e1e8458041298e6e09a40a883d1057e291c34e8ee306ca013c0948db30866118a094ced704d205441b282bf148e3b8c027869d0f3238b43a28129082e119a094c9891dae09a40a88799151a0f4454282bf148e3b8c50e8365146611fc53b85331c5a17143a282d3009e06d434e85090a22358c82080d3151210e409489031212242c5eb88ef0fae15743b445c585a606d44678b7f0fae23ac75390030abb157490e861d06ea0842233ce610cce119c61f86ea86cb37fc15fc26902a20f4476b879906ca2874546854b12d204b41ec9261057d0d96134815107a22a1476b8799151a0b8404b8a7706e642144a5886106ca340a134c13107b23b5c3e8877d0f661a342e282690d1a28cc3e88a8d07b23fec5238f33126d09a63468ed707b21df4027826904661a742a9843308ce18bc76845c595121bdc5198f33043e4b242e2878284d31f443be83d904d11a363e88a8d07b2262490a87dd148e3ccc17082930d1a0d9470747dd8d3e2ef23eac12f0466079446e47d18efa0f643e6c12f01c208ca3e5c6b102191f1e1cc904e8d93097c12e86c88f8b154c48f4673866619ca3e0cb2d02b11ef61698a4d13c248dc69d45c18aae0cbc2e046d7915e043225ac6f70ea60542241c8652195095e2a982571249038608180e1080a04b402742998f323a92140c2990a41046e35086d70502046a1c7c117023a229c0d3843b01ea0e3a204c409096a359437b8723090634f22c6c21f0b191e2619480068df7022c28c412d825a1012368c397048e1dec2df808e8c1b22640c3458d93d2339482b435788ba0d5a075c0eb23ba01da2b2c13b1fc90ca62df8fe085e31d5c52c42138a722a5a002c00500fb191437b919d0f0225644ab8cdf0fde19dc25a89d8800b1bdc03e82130cba001448889130fde30bc4a689190e721d943918607065100161788c2b031a04dc45b81870dee27648c08d150ece1d940b2826f090e159408b800508f1084e4ac895712b630bc5eb87ef1aca1ce43b289d90e46121c30684e080fb0bc437b88bb17fe1914452813b031a084c03e843a85e3191437b858d12b635ac76782a105e234ea2c6c6f71aca2b9c392829918ad15ee0f983791b31080610085cc89eb059412144cf95562a848668aa683b71bec90b415381262fd2088c6d10d9e043205cca8b0fde2bf454e885516fe17fc4cc87570ea630845308aab01722a8c2bd84df02221afc14086b702a61cc4325864d03b6439c13a89c083b711740ed4111951617fc0888d5f14fe133c20b84eb09ea14222bdc5ff18421d4c55580b915461fbc57e8a9d0f02256c4ae8d6511de1c8c35f8111099e185427ac8c5051d0bc6889891883b704341de81a10f120bc44ab885506ad07662bd8577079e163408e40b9952a2fec4ac8cdf1a1610e44ad8d6512ae1fbc43b8d770ce21bc43be8a8b03b62a741eb86c10fea2bf47338ff321ce11dc0ec826b0f7a148c29d80b883b72fec4ac8cdf1a1635dc05c928f0d42450205ccbfb12ae21dc545899914fe133c75c84eb0ae62cc423b80b903b613d400788ac8f7b173c54a89990eaa1d5c5458a610876229c0e592a9022d09660d981ad04b204323ddcebb10d51ee658082de83c3078440f410b95c2042a3d8c37124b11ebe0d08c1a8f3f2cac53e4795966e2a6a244c8d5129625642ba8573138a12223c7c651058d1dce0d0810c8ee304ec08645c592b21cc46ee43f5823a03240d343879472) (ReplayFast.packedGroup 6 0x4c473681db02a2176c29588f510ba1c4c4e48b0d082e07c432d91892342205420e920310fa0e3c48889031dfa1fd457e87050cf5196e2db8ed08a572bdc5fa856d0fe910268f685590eaa372434e86a3008e0f4c2418757159d0f4e54d8a39149a0b840fb8d551fb223fc8d58269973a2b8c748420387a247b42ac8dc90d461a740a885ff0eae00d473c81310406173c13483d3153623e451c43d39cf209a473c8d5712b23a0c4368cdf18c210e447c852b01e647ea134ca6f145e0ba424142038f1625644ab895b19be1fbc101920914dd080e6b28e83247648fc3fa86c1081103060608a8104d22a7c1018aad0cb62a5c37e8aa503ce2f4c1e9867d03b611fc4ac82c7226a204471c8b548dfb125c85b467d8a8e2ebc52882e10406196c54b80c1150209a454f8aa503ce2f4c31e8b0703b5196e2a3865b175e294432880c11502080c6d481db09d609a454f8aad24a60b8433e92ad154919f631e8e5b25a1196e0608a81040636a40ed84eb04d22a7c51e82c714a20b8432d8aa513fa198631e8bb28cb7080c5568f03255a1eac92943b5876a06e210dc6ff0436327a15bc4370cb5030693080c08047008c6c88ceb0d2e0ada1dac133104d030610182690aa60ed433e8a3d153e2a944fe80c116961982060c20304d219f451e80c1153e2a9431e89fd152e47bc5e943b58cfa28f41018269153e2a940608a7303b627f41da86fd18bd0ed65568aa5076a0b4c4fe8ae719be256c48d8bd31eca319c65f872b02761b547f246fd84062ab413485530cfa28f453989fd0872148c2e7878112b635948948cbe8d1b138403188c08cfb080c1348a9f154a27f40ff855300a6494c968895910da337c64b8b8718bd07fe199855317dd03061018553018207fc5d586a3252d198652885138c7a198464341ff81822a5c1018aad0a2607fa060c203155a09a48fa867d0dca030448b913c8cfb09a4208466785c21eec570451384061d745f18df684d31a742a38d6104063b5c2a383f70f6629cc34e8b7d0c9e2ab44ce8a8105be08dc899832d24a629441708da904d2199c27585930b1e144c447885d032a2de408e883103fa075c65446678d3a2df410182df065a29445568a812266289c06a854707ee29cc13484eb0a26231c42e850f1d362de2289caad24a62da496887831d6a2a921fbc69d1796144c3dc42038d1a19f42a38d610d1a3b5c3d08a730a8e0f441fb8cb91bfa289c963820314a10fde34686671dc61d640368a8109d60fdc9198aa48ccf1a3476b87a114e628f416983f7154a087c1e892c70eb6199a34cc23d186a329a346c5470d1a289c54f83f7154a19f41e88a970eb201b44ce87470e9a04c489487a114e64b1c34c832d14a2080c17084f7080213c427984f705c22a7c894863d133a1bac62587ef19fa326c4ec8afd03a61eba375c9031232317c7068ff303963caa200c63d10fa1ff449388291ff2240c48c89131cfe10044158e0d1fe63e8c11d469987ee19f43a387a124a91a3633e855f242a1d1c3a681310f420cbc92043f78d1a31f478187a1242a198c1fb468da48a3c0c3d083d1258e289c5398a510a8e1a3410190ac8d1b11141e88f7d2146008c3c8914b009d19f634e91290d2e2a9454f86a3147a432c4818c4b1aaa294457c92188ccf29cc01a8dbd074e38521fbc13124810a2614483f68cc713442af90ac840708dc1e88a970eb201b423f8a810a6613ac46480d5203217442ea8203119e012c3eb87db243a04ea317caa9154619143778d468abb21240c344638d8624444a5922e87b7033c06b8772876f39b4508439f946a488487b4395a54236421c8c00f16990d961988b44866f18845f9432b809a0cac7a78b96859307dc5ba424d83e21eba11dc6ef13b2460473387250dce029a116c4b3200101b60ed806d02531d4c546406d82522a1c36981db07a22a140368a33026218fc1168a69197e24645eb8c4d101d08b61168a47026204a454386d303b60f443b08a8500da28cc4c484130a5e093453b847f101e059c4a5894d129e20443ec8d6511de157c77d8d3b143a08ec863424d83b608b452384130e6e36ca116c129150e1b4c0ed877d00da28cc6aa88fb129a35fc71541db83b62a1412682c9169608b2126c24d02a201b41ca42c9849a05440368395049a05440368a3302522a1c1cf8a69222e23e20eec6d305a60772126c75703b62a141268a47059229a45a5878e859304a4543863f0eae3d8c546834303b605440368a33131204c41698715197e37b448d891906ea0ddc4088bd70fde3bec3b281ed212613d40188244849b04a45438757151a0d0c0a8806d146626243788d55238a23d447d8c4b15ee253448c8afd0fea34341898d3b1286121c1bd82c9095a043442388af04c6003423c41db832629dc2ff815102522a1c1268a8d17222a240ed87b30985076e0a88129150e09340ed8a8c86071bf40c3424d832629dc39b822d0f4e1d5c01a824d1b663142126c5ff00da016a116c06d02a228cc5348129211e2a1a0c9c151045a09343ab8035077a17fc0368a3302522a1c47c819314d109360a8822d00da1d5c1ca422d82a22a3427b85ff08fe01b45198989045a29a433e8a4709ee01b4163422d82a22a340948a8703b72e4424b8a8880db08b40ed806d0d32151c5da84450a524104291819f049a17f42698fda845b))) (q (q (ReplayFast.packedGroup 6 0x25346b2894b1196204463280790a6614bc04b82f312ce210c0e681f3035a07bc4a186190e5a141c14e81de83e7166c0e6848509be143c6f3872d01b20a744018158839b12b425c8de6835b025c19780270eb201b41cf84f7101e2534489894b1196104c17982f509d6166c0d6850f01b21ffc402813b02460b140e641ef80f20e7c30980270eb201b42758c65095a137c01a859b09ee203c4a288530aea050c0a28f911296204404b852f08263af40f7810d042210dc37a83ec83df009c3ac806d073e13dc407894b10223af432789510fae0bd41b581ef03262c34283917d07c507be13981311bd101e601a839f012e0bcc013875900da13ac2cd84f700f2041c3e786150362137c0f9880f18ca252c4a689451022232c489885317d2142c28485751f22100c0a2814301b206b43ff8805086e068409181ef0cb107ce1cf859b0c2a025c19780271fda152c17a86d30e4207367af8cb914da2a6c4988a3680f3025c0138af9006a0e7c013875900da13ac2cd87cf0c2a06c426f8079129625344a288cb1226214c5f485090ae615d47c88145028606b4369813109d6166c4a288530aea05144a588cb0a123e445f481cd0c46190c1f641cd89d6166c4a288531296232c5f4836b014a3d9a0d6c4030846169c44d88a30276018c37a825b0db6490a03cc39f09be135c01a809705ea009c3ac806d0b3613dc3b08d4b00f21d947df91071f6e260438d81171bfa0ba42a3869d08de013c51784650872159a0aaca13258628ba04bc2f5012e055401381ad0a963fb44b4844f148506b61cf809705ea29344bc81550c9e009c3ac806d09d6166c50a85331a1a19149368d4d128a2fd4238847705d60bb42d3409782aa009c32d809702aa009c3ac806d09d60e7c2cd8e2d035a0ce411b82e1039a252c6378e230eca260450c882304aa1b6420d41cd85c2009c3ac806d09d618920d6d13305c2450c8bd409782aa0bd41cf859b132a07341708a6f18de0dcc92b8097129a25445f880d7144635943eb81e90a9625a451c90911a920b4c0f981ad075e084434e866902622c720e6c1550cb6009a0aac39f004e1d6403682f50b1a0edc3d0815509d6166c331899514de0b8483f86d3039a436492b80970cfa252c4a78bf11472031c06b80cf1446190c320881110da23bc0fc8cb10d660f6c0d286731e25198e1cf80270eb201b417a858d076e1e8433181548cfb009c3ac806d09d60e7c2cd86d314210556275859b153626449148a6d02aa495c04b894b128a2544067886d1042214c3eb86470c92072c0d38809103a19cc2ba867d02fa0ec481e467d81f61f840a34673901217442ea818701f63f9a1dbcd97076e1634013875900da13ac331922920de28da331c0270eb201b4275839f0b3618f43699210876f163417a80270eb201b4275839f0b362a6c17086d3076d163617a80270eb201b41cf8a4d12f2466c525855f89d6166c83f86d317ae284455a82ed083a1bbc375444f8f7a28aa17ac02705ea10c67818547088a148c3c8891485eb0bd4204c04f0d2e2f4217ac02718fa157c17a828521590bd63d08750839b0dcc5b58a6f03261b4c31e82f51421064e53681cd14dd055642f87690da62daa0a3c0af02aa051a013c39f03264984013427b88ee00ba013c15109ee079c03685d30ec2166c39b82df058e39d41708027020e0e1c3ca8b910dee087c2c68d17132234643c08c9f0db61b641bd895d07860f143a182111d95009e3b082e10ba613ac2cd903f0a66035463a802704aa318c91a88c716fe09ec1bd8b6911d610220c9c39f0b36343c1cf815103261d746bc806c832710c41cf81510ec213dc01a846112ae113c2e987c90325113e0a886fd22c510c627b87c90d462e040369215073e05442cd8dfd0ba62854521895519810e4e4548d5b08620e4a204cfbb089d0e7e27b898d0cfa0e7c524866302a20b7c8998aed052610245354663873e292433e84f70eb226943318673226629ac57692568cc71d6403684eb073e026c361867d073e198c3ac84f7134a0e7c524867d15da196c7248a6a873f19f47718745009e358c3a2867d0d3a1c543a48a6b02621b0c1cf47458fba19f238ac67d09ee1d84163901f08121eca33ec74509ee19f434b81e700da13ac5488a93134a1d848bb8af90e291d1627b867d0d2e079c03684eb15222a4c31e86a3146a1b4c9578a488cfb2a4436984f70ec219f40f38a9322ee01b44d2863d09d61c543a487a114924abc5e08a348e2b18f4369898d14d61d9455a8a111296253420e841f05d60bb4017881119be35940d088bf1fe620b42708da70e5a0b4448e467d952213dc33e89a50da61d8478186fd0f422df43b28a6b026225346b28cbf146a0a141968aed24b519f63b087590df910262048a990cb71e8476b440989ee1df404c82de87a70d6c695438f85c6355c40c895912ae20843f785710fe90cd623b847104ba1dca101c8c710ba3a720f1c0c10f4a47b42ac8dc90e961a8c10181e3066a0f440a885ef07a2054419d8cec840703040edc3d102a2076c3ab83bd0069076e8f685590eaa0f446e4869d0d46080c02383d3026239b40ed8151081225d45158a3714260b84360838f0f162d9458d895912ae13c42798225044621b43f781cb0a0a052c0c3438f8ab2372434e86a3146e1b0451582e112ea47b43aa83d107a6) (ReplayFast.packedGroup 6 0x100e2018a8887270c941c9440380da009454542cd8d861cec37086ef126a24ec8908bed17ae3594573848d0ece3edc392870502ca1482039ca8d1ada2a340398a870d8218fc0368a8b0de20b343a08d2d126a24cc62587ef16d232743fa86b71ad6197402b848b080611e4150889902410b365468073150e01b4545852f0a5a29dc2db88d880e71ea42ff806d15161d5c6b682cd041e10fc0398f81058a3092166c757072e01b4545907b060e0b341938a77143a0b144998cd6887f01dc6e6843e8b73364459d876f20450b1652c8ac916d20b14174905c8b1b139c342457d8f861bea2bac5210e49159e76d813b0bf10cae0218555065614fa2afc3b1030d06de0db82eb0635136e3698d0d1df6272431f86f50922043442388af19961aec0e98262832b0584253415b80da2a2c298853714ee42cc50e41498e4a219c29040af874e0d740368a8b08ae24fc3eb83e105c624d462782fd02b63c641ef8195190a21544c4834f19a6074c0bd80af052e052440e881f1062048c09981fd09b61bcc33245338c92069a296c06d151614d400d8a1c8973107432a802f17e91216065850c88af01b439d8a8a889f1df47154447950e1d64550420394a6080c17086931ce2111434582150576111c29680f3063e1d544358dc708c22ab2101ca53046228a4547857d0d2608c45418151155614d417080d5040639c4222868b042a0aec18f80f318e2161c54c90131775080e564820283d74b044388027051e2b3c8b881eb221a1cf449a8bd708c2043c52342b3804e0302133c3590566099a0cfc19f0b7110163b081e308090f9e0f883e393b2052c23b823a876f1cf4554423f886a08fa1cfcb7714fd0dfe11283af06350dae49f87d712662b241d8817d07c10bee38e82bd02ff0f7c0bf83e685eb25fc08e42c783720f9a01ec545038e00f20f5ca2514c229fc54581eb149d0b1650e8a59077a0ba428283ee857f25644af8c2f0fae1cf430783e0817702ec0f1425b84b629f40138aa505331e6476b425b85322a9401387c514f9066e1708fe680c301840cd8e670daa137c2c4837f0c2a187414e85d5036a0b5412ac08310b507ce49e88ef12662da497041ef92662b245b484bf1269064e537812714d61d840f78a750eb201b458981f314da064c83f863d0da62ad40fc81f103ee252c20b8a2f10c201b43b08a6b1626009c5338981242a28641708e1714220f3c2e28481023907ce0f980270aa6299a0f9c1ef14ea049c0f980270866299a0f9c02714ce0b843ac876114d62c4c179851b018e48d43ad917083df1d840138a67024e1df45808f7483bf2b9c66f895b08c61972093c0bb05c2025c2a783d102a21d847ba86c3024e0afc74a875d018e267a093cf1d14de260409386c30cba2cc468b82fb12ad049e32285cf0bba176c231852319be208421c868109e213cc05140bb87a2054437888da812f009c53e8097004e299c05d802714ce009c8968a3081770f440a8869f0dee009c179876107661e0c31680ba812f009c3b083d11f1500ce0d388b2803f007c796402789ee009c0198da900d900ce2c88d0d004e0f440a8876109ee025c34e855905be0fdc0198591242a049c275894b119621840ef82e1076628648e780d52595077e4a28b69129621843c287830b9e1bdc55d8a6f14460dcc90d4127a4ee34344a28b690f0a1e0c2e78abb1e8d025e04b8035004e15643b084f707a2054401981270f56194419d80d8824f009c1e88097006a05440ef833b012e077c01384f71b5201b43b083d10ab200cc8b8810f128a2da44a58861024e0f440a88abb050a173c90d8e3083bf009c27b8da900da1d841e885590066025c8b88151021e2f5c01a8a43075a3ce20d6c0350676054206cc3d1162e39d204bc76109ee009c03c875d00da16441e88151012e194406c8e751eea31bc1b9894b10c2049e90a921b207d036635180f0812f1d8427b802700f21d74036859109d60f44361809715e639d204bc55907a21a5c222924d16fa2fdc8f083391172049c22b40798ab20f44019cbaf058d009e019839f012e0bd4013875900da151c5d7841300f229bc4c08a2f00ca087c5368ee30d3a013c8208439026219fc66f846280f3025c0138547082600cc5d7839f0eb201b42ea85d105ea13ac2cd80d90ed2252c4a888cb19be1f5c0e680791dc61a740279041087204c40d68a23036a42420d6c6c309d6166c93684770c8a284434082ed014501e61cf859b004e1d6403684eb01b21da44a588cb039a25443eb8841012e151c2098033175e0bd40d6850b018e01e464c8a9b21da28dc197821f25020c2a03cc59b09d61da44a588cb039a25346b280790c16166c3b484eb1296232c0e689510fae019484841cd805a00a428741ad8b361da44a887d7129a3594304860700f243b41f340798da6369c03c40d9804e0d8c3ad803480f3019451c403380661d6c01340658c7a157a019c39f012e0bcc17a80270eb201b42cd803500f214bc299841300661b4c36d86d9035a259c0328ee3220d0196275894b128a20444658853108615cc2ba8f91028a048c08e8805113e0364032850e835b14bc5118a19175e0d8c7378a128067025c01380790a5e104c1cf8533006a166c0d68a19175e00cc50941ad804e1d64036803509d60e7c2cd84f7101e25144298575028605147c8894f11de)) (q (ReplayFast.packedGroup 6 0xa341f4808d03d228cc22b83cd1a7e24d449d893306ea2f5c5ef8b6905363f0423e40af80da2a2c0398a85010e02bc29b80b583de1cea057c0af004a29a40368a8b00e62a14043873d126a24cc49e893f03e62da456488ef0fae355c05a84be82530eb41d183dd180e045c1358352816b009453483ad00e62a144c481b51d8e0f9430e835f06c20a7410840af8b0a0094534806d151601cc54280af148e021c1d680b50f0a25646178cef0e7a29dc29b8612816b0094534806d151601cc54280b506c20d7c2c283ad1312173c2ec85d70c02181439e8935126624fc6258b690fae355c1f2829d0d62061c08682af092a124453b8fad150e279476240b5875a0afc1388ef8810f38ac0bc8d6d151a04a45438087148e01b45458073150a0094534898906c6096450e80e91f061cf471280b5092a35a212cc53717ca27c20bccd6d151a01b45458073150a00945348a7708fe33bc49a8bd717c238aa05ac2e9074e24d4499893f10aa2b243eb8ca7069e0d441f083df04d602d412c41498e5e19545cd4129804a29a46b68a8d025201b45458d6d151a1cec49a8bd70c9e3d8c3b3412986c6370a046c0e921b9021e0128a69015e38aa012c073150a01b45458025148e04a45448287151a021c162873d126a312c5eb86c30d7a203c1188a87011a171431f849e810f021c0a48a8e810f0a1c04381790b9e01cc5468025148e2a144c48457126a24cc5eb8b6901ba1e02043c5cf00e6052454785fd0956021c543806d00e60a1c5468a8b004a291c542898908ae0f345ff893512660aa45eb8b691b2a463471181171c36061a043c073029217f4269812915120254043414982522a242fb87111ce20a1c5468025148e0b3454385f7052a01b40398287151a2a2c0128a4707b22a144c4873b0da624d449d8c4b17ae1fbc6b285c70b8a45b48e281490de6136a143c753151e1bc43a98a8f050e01b45ff8a8a850f04a454485cf1b221d4c5478a7700da2a2c0128a4702522a242e782c50e7a24cc5648b69126a313c5bf8073150a175c2ec898905c241740c38159101610fc397864d0c9646a414381cb019e4b7413c82fc887f22640128a4705c229dc3f78c4f00e62a142eb85d90b9e2624018887d09da0b7421f810701f60c742f3877f0ee910fe53b8129151200945238a1d1692338c07981d10bcd0b160398a8500da2a2c2988566843319e433f8647087504a610c8a8d0eae0094523806d151604a454383d90c7a1bbc162440b8266238a094c40b043204a2205c43f14ee00945238a5905c601b45458073150a2a3c38086450a6233bc5588b6112662da45fd83bf20da10b43e0840a887f296410c8a8d004a01cc7d6811b0ea6016a10cc025148e08641668a5885e30de436d84fa843b1be42634219843208dc10e428189be374a10ec06d1516009452380730e7624ec5738d65126a2f5c1ec8a8513122b5c377815b1a761af47118280843301b45458025148e01cc39d893b1aca24d43f78bd706862a144c48a3305e2086410e86ef02b61b0c7d291811c46047c94e42f180da4204545415b8b3e1b3c8904025804a01cc542839702b635b4273893316d23bc4178402580e62a140368a8b05e60f6454686c308ae448449a893b0b36312c5eb87ef15ce0c4c1ad843f151e009454486e12196342c4ec84af14662bfc19288a90b8910fe22b893316d23bc421f46138a7e2872307cb4f158117164e88a8687ab1cec900893480e70f5454485c50ea62a3c37b806d151601cc8458a688b8b01b4545807314d22a3439d893517ae0f5454486c3212a29642e2875b151d0f561ea8aba8c13360c5cd45d1905e07f22e2c06d15163ccc61545679b2229da296d05f0df5139e036873d15150f562e785eb151e33dc22b43cd80da308c545419986e61a3c1708198858b1cec49a8c4b190624ec5738d650fde35543608af10d6a1c947f98e7f1b42332a133c6d92119095612a8652834b3a2c28280f501450456170905c80e701cc546875700e62a3408a8753151d045652c83bd09cd01ce0368a8b00e6291c4c486c3034a115c378893512662f5c3f78b690d7a0c4c6868d6b0cba0dec13382a1058a168c53b85850a9a0452162c1170242384a133c6b70d72192c24384b70dae11e20d2c073148e115c49a84611c550456361806d15160b140398a470bfe262422b86f1000a24d4499893d15122f5c5b48c411a1a19742e78635034a071c08a84f70e2e19941334115943a01b45458a771c1e14d47598114858b0b141e68a8f00da2a2c54684d70de21b0c70943cd858a2a340398a4708ae24d42308dc0858b1d4c1e68a8f058a113c0368a8b0f52135c1ea83f9038a18c403b877b0dc61bc43328a86858b135c16243cd80da2a2c1e68a8f074a34221f7cc491c3a0fba273c06d1a122a2a227c4e707310f562dd84a30ef50f261e483d4879b0f3452c875300e6291c54682cd88c224d422b42c5858201b4545873b12763594378872a84cf08c45434105820a099a039c07305e60f641668a8f087e01b45458073059a2a3c39d893315922da449a8bd70bfe26241a183bd05d23a2c1628c05189203cc19381c7171a159c53b443f80da2a2c39d893b1aca24d45eb89890de21b0c1898d0d1a76384c0b28275091a129a201d08d09310b3622782cd0c8a100a166c06d151601cc4c483d9059a) (ReplayFast.packedGroup 6 0x3c27584511cda014c01a82e90e6a21cc5fa88f51042246c098804f206a249c36087230cae10e42a38df08167114400a8053006a1d64059875502a230f42a980c10d8639e4174831517ae1c0464f90950f0d003e6fe8053006a0ba42288e6d004604bc5178975146e0e9c09886c115d6088c20084f109e6003c37588a318961fbc32b80a7030904be10f8053006a0ba40a683a7226204c484e812f0d82240c27884f310aa1fbc0c28afd029615c41a28354829b014c01a82e908a22b844378ae71cda04c4643412f94da19845174127802a014c01a80c108fe009c533836317c225443eb8bb522c104260748557065e4bdc00a8b1100a6116c80e830b02ee147a07fc1d90b1215da05dc6b70d921ad204dc0c10046162c029803515be055203cc0150f662efa011c053006a0ba400a8079146a008c0b48a92804700540118107081201e65da8079018238240118107065a014c00a80790182040c0a6885d14d629243f5815080f300540298035065a2924230889110d6026c548802314d61b4c11e80791921026e011801514d6014c01a812f0d3e0304013836314f214f45bd91c9149211844358891047a42144a5886105fa01e608487e08047005450f9215002a287c05d8a79004603fc3ac802509d6152c03c809a81ff0054011805307950316449895920d60f946028c670769008e00a80bb143e008c062801500a600d40118a35143e29ac4928a910f3205441d688f88177008c00a8a1f04ae005450f8557146a008c5358053006a1cdc52480bb15263c2417b879924f2199c7528a908177005450f855700f3005451a802300a600d403c8a910d22222402d4079802a29ac524805302e1008e00a8a6b018201e40118891146a014c646803480f3005490a8a1e8047005450f802714f229ac029803517ae118452485c107d62a4200ac1e3004e00540118079148a3ca42ac81e3004e1d841e8818f1f1501e60f18027002a02ec533402383c6009c00a8053006a299c5188023148a0f440a8846111223c2a011c01503c61d8403c40158a9e014c0f183d102a2005461e91711cf22b3c7268314802b078c3b083d102a203fc00a89491eea014c01a8363075a0e1c0ee82d315360f7c8c58e58802b014c01a812705d2005407f81e30ec20f440a880230d963dd46468386824f03fc0f183d102a2014c01a9171035a28ac5218a4b075a077207fc54f03c60f440a880ff0462049c2f74169a4f2120a095c33317110366095816e812f1574131405385361d6c04b86c302d2036402992611cda05443b6922a82d303640988053012e49841548a7d146229ec53380190e0503663ab809724c2030401380d90eb63e2a06cc0970dca0304098805324c239b40bc83d1122e2d2c3d586a702a2036401282e1070e07bc54d8d55050e05a20f7ce6d03bf077c6434179812e1d6c0f780d18eba0092029c09724c2034429e810300a6104401281790666368c0f7417982f2498404b80d100a614f41088baf1491084606881030182025c2088025026205e436184f724c2217c4a5894d128a204466f8d651226214c108897914962934521928313ca426c70683e2842330f406841ef82620304361926103dd05e606881030182498404b80530d8614f40988411004a05e41998da303df07bc0a84179812e104401280d102060304179926100a61b0c3ad82ae80a7040c06083d10ca2049c02940d1812e498415480d107a2078c3b08f8a81a30aa41258a67012e29ec9308a7d130a1d740128a79026200642a38baf148a0b8420084f109e61bac62587ef13ca2c3412691c2812f1f1404b80d1049604bc15940d1812e0344013821081a3034404b87c50eba00949308a7d1462432c4818bd702f208462d680c082f3380c53c40d18f8a1d74012926107a2078c0a8802714fa28c40ef8d8c812f0afc3e2875d004a4984166812f1bfa03040138985220229145338a1b012e0b841b9847f14f20c4c5f88179036a04c44a780d10d5e351c36188ef07620ebc136890d042236ea166ce2d057e1f143ae802524c20ce43ab80790182009c53e8a3114f20b167018d0721950afe26887c50a9625a49308ee3018a03040138a7d146229148968a66818b47fc06242afa4c2054429e82af0c66064a157d1e3195a2922154c02705371d5c06042878a5623d213aca67148a49243d880b1120a036c138c80101f509660be83b10d5d0116254804483df32b48bb4179a4ae064a0b4cfdd22d902be01a8a60810f11dc238877280e71bd490b406d8df234e2012c025010e115c4998b6900da3ccc3c1406d810e01b43808a8880db021c0128f33010e01b4523845712662da43c285cf1592136464b406d80da2a2c0398a8502f2287429b8ac5004a021c5b48f3300e62a140128a69010e22840bc8a1d015e1e143c1816903de2a320b4c02514d201cc54281b500da2a2c29b808713121cf47698169127a24fc1ba88ef0fae0f9414e847d2152475a0f7c02514d201cc54281b500da2a2c29b82f30ec21cf449e893f11de1f5c1f283e10d6209d443f838102ca1c7c30e4179815e29643ab8178816302c479d417980da2a2c0128a69010e3ccc0398a8513122a340bc8a7708fe14c4677816903e624cc3b48b6906ea3014292417980da2a2c0398a85004a29a40438f33151a02bc52c898901d214fc85a8585094a))))) (q (q (q (ReplayFast.packedGroup 6 0x24d45eb803d00f21d4c0cf403d820600f439d419f94a20304686403d8ea624d45eb807914a217ac68685850b2200f4522902316c614e42918fab1bc6112c0cf435f89d6409c08742e589624b3c24c426b8e4a123c395405d852e09aa02cc05d00b1000e1728002800b1b0c00243558ac217221a9c5610ebd00962d78024829f053c012433f8b62009219cc5e500490cce2d58024865f1d54012426b84d61b9a02cc05909c502e63aa80b880132db4093400380060022196c761250902ce059812684370f0c10d410b8e62042a18acebd0d650c2e1ca8eb085bf1cec08442cd9a8a02ba165d0e5024d0afe8a980d28567447417b42af8a9a172a154c02907b50276249809c853700ac3154299805a188a14ac02b0c3d0a3e01685a6851b443c09342898056106a143c2bb210509fe35091f884eb3b84093426584ca053212dd27d015d09661c6810284af2cd40a642538b060092007c00f1e5d093600783b6847b003c1cf4233801e133a05cc00f0171054e00781528423003c8aa41ff801e18ba008c00f002107be007827e8127003c0494051801e0142038c00f00e107ae0078fa083cf003c49440bf801e02fa0f1c00f09990776007828e83b7003c26a41d9801e2e120d6c00f2309068e0078fb88327003c1eb418f801e2b2a0bcc00f21e505de007901082e3003c87f416f801e435a0b6c00f184105a60078cfe82ab003c51d4151801e2a520a6c00f133104c60078a70825f003c3da412d801e0cfa095c00f0f59049e0078aa88213003c53f4103801e293a070c00f1449037e0078aa281a7003c54e40c194a2162c5244035806a14fa05bc0a318b902ce5528a9f0c7a336a04dc00f19be30bc39d8b848133003c5548a9d14762a545278e03156645b2029c4172161011e29a85090a16034c3114035a16a12940468edd21720a340bb40278e760bda011c757155900660f280b6802b0a241fd400f802a00640118035001e1e842a38c510d461d4c0298027018100d600787a1177d009e0138eee8047003c32d8019802a006416f8099001d006600a800f092e151c029803500322c64095804703b6016a00cc0c1004e3e2a00ac019001e026c0118553008e2d2c58080c102a2014c01a82e9077a005454d86d3062a39b4626401582a2014c01a83bd05d2003c01185530136011c5a58b010182005487d83868137005401185530136003c1fb8e7502a202cc00780530a8600d2059c00f00a6481401a409b80a600d43b0810303c6016a011c00f249a3c0c3d386fc8033154c0078759004a11ac2098053159e1e843a78ea50986006473681310e8e00d40118975146e1b0404d8417089a27947fc852911ea13cc27880f3161e2bdc564831d18b6052c1dd80a28137154c00787a10e9e104c5158ea5146e1d64012846b00a62b3c2618019026200d44d8851b01da10e462f87531206118406040238aa6003c3ac802508d6104c0298acf0f421d3c75284c3003239b40988747006a321c10f890312162f5c439831f01e62c942268fab0b0a1d4c4d480c0803304c40298035132a2a6c5118a4d147207dc6aa88f511fe2bdc5ce818515fa3aa417f847308ee11c413083f4802b07fc007c00f00a62b3c01a80b324c203841d3809b1dae00545268a9b034628e200ac00f016649840708053006a0e9c5678015090628aa00ac1090a8e005400c800f0166026c5e28339182602440b6829524c2038401181071dae2ccc0298035074e13dc3ac8025159e0d747378975146e18f409380f3182a10e422a843d0f1a037c06381cf05fa218c42e8ae716862fd462f83510df206f2093c63d06ba0e9c64b869910d606cc627887d180213cc2e1409b801e02cc00c810924c203840298035074e1d640128547159e008c00a87990182026c50291710b1648d40968d49018e28e451b851b0c7a3f3a070c0b3145e003c52181090a8e29bc0c980c101c229b425a8512821300640848a67004e049a084c0b300321d640128109024f1d4c060410980a600d41d3800f0046009c2c58a451a9228c2059c053006a00643ac80250efa003c567802323d2030401391710b162d5c4a5895110c221b43eb80b322ae291453382fd04b209d2059c02300a600643be91e9001e03048b88759004a2d5c4a887d7129621b443086a30862151c5678035059627d458a819305fa07a41d38e570fc238f4063821501e60b0428d825316490066007801500a600d402d8019002a1a8c94d401980a639e400a800f006a016c90a80b303ce00640f587cd1a8102ce007805302a239e456792ac8033014c00a800f02a200d473c8acf0046079c01285d3229e257c3eb9207251a1bdc31e84eb16c9003e007801904ae042200cc00f08a20cbc7af89251cda008c029803503ce009400c802709d603043cc913f02a1006622881e7004a003c19792151ebe2494098802300a600d453385b3003228c43cc81510ba6314a03cc7590049003e03c800f0d3a11441968c3d174222a410681e70eee049a03cc079009e003c0598405053208ca059c02300a600d406080b30eb20094162815481670054580823280f3003c34e845104b61f5403c400f88a2008c0298035001e29bc54d8a2322fa37f451c81311af648e2007c0b3004a003c01380c1026213ac2288e6d00a600d4174882112b204bc5d0879915820542097c0b3004a) (q (ReplayFast.packedGroup 6 0xf840d481ae800f1e243a980070ec205b40748555015202346fd801903d208fc19f8dcf040a146c20b842704223cb459d82090782008c3db43c19cda2ea47d48c8f12b108463ab8e7882db08440548019047e05b46e74211847e145419f8211000e00441e086f101b608221e0c53b088a013c34d8688847f08447d58417065e006400380110782174c68942118eae001c7e285b71f56105c88e812f9cf2342200cc12f003102d654c80b514b505b6186820502d9082654c8a6b253e422a0b6c30d04120842003c00700bb1d4c17b4007800e04c41d98d6b12b2204402e85b71186004c06985390a2e105c4f285b901bd017600380d302620ecc27b81510de235ac4ab87ef15fa21dc4ac886d1022004c923814d065e05b4238847508ee272487381b700ba1082003c75305ee04c41d98d6b12be1f5c7e2877d026205443ab812f015e00641ad80071d8e08fc07041af835e141a06dc5d317fd02c605880da875f0ebc2af43c195e22a42053ce6d029a0544069801301be1bbc053439f8e7624d449d8c4b15ce195c91e43358026053435a83350d6d0e2e08484eb002605343fe882116ca244c46a83c10d6e02ec2c980a486b34abc0aa420b84161ea42dd858c8417054410585d3065d082e0a880df0de2082c0848013029a1e044ab88770fde460419784eb0b0e02941eb420b8b7e0e7a0a7c69307fd00de17b8693088a1a2c73882bb0dda054400980370852049c20d895919162b043c08783041602bc2e983a5035a04d41c5814f06b1106e34984450d1623140708e710576106a214c693088a1a2c46280e11ce20aec0a887bf1296106e43081e91916338c10681028827049c0df8a9688231aec35b870708f110262c888b4880b0f0c386822508cd025604a801687f713ac6be404d8a9201344cd8bce87b71ea40b991b3089e1a121e6c59910ce14421abc5512186145a181c3cf158e069a16dd0990f0204843c142d590ae238416a807f0102177a160c6ff06050a4684c8e1b06061e020b9c7a923821dec16d8dcc82730f3400b41018cae197c3218279052903f61e183c5045d007e0e3801f0dc900ce0a684ef09da0a1406f807d0dd6312c3f789e50cb21fd40f88033199501a6170887d17ea1ff47fc891912ae23d448987250cba2b0432c87130d6e1fd476781f10cf5007e3d480fd0dd2128c1ab40178a9201345e781010272005c00f817300d104060808bce84a701343508c7681fb0b6c14891c0812b013404a82850882152406f80fd1612119471f82c10936135c260872904a608f448c43cd809a1a84272855b161238fc70842558bb2175c3bf872b04ee3b3c12a439b873604d21d4c5551ac10e3637b853119de2d845588d73127613b427784bb0bb22b9c110401f9a66007a1abc7a91b9a18ea027c53b1f5642d42228d91009e117c25084c509d10d4649a8c4b060e294c0f7801102d60e5c20b90b30a762cec8af8d90860f24cc5b482c3a13e1972107c433046229347d5858503ca083c8908aa4842f0ccc46b420f8d862a920a0c6a1251d03be1d484fe80270f3400940b9878604ea009c013012602bc1ed81090172053435f838d0d86049c36386c50ea60cbc17b86f1077a050482c83970b0a37342dd85bd042e083c2f8897112b20c1c3c583270b9e03bc7ad915908a50506057801301721b0c093875305ee0ef41ed8109065e13ac3d486c50d8e024c0a68103058621740a042c396864734325864d0d5a0d5a0a0c3bd0d8a1b1c35f8efd07a205041ad877b0b0a0b0c10bc4eb1e0e208432686ad0d561174341414189d60bf406781411e0e0fec410414190f225640a04013812602bc1ed8109029a04c41d3821702060d7436181270d8e1b143a982f70de235ac64f895910c23c1c77e80130bd9085e10b838c82830d441a7814302821aa412f810d0f16176c09d4217815e04c41d3809307b6042405c85ff0d7e1b0c09386c70d8a1d4c17b8d6b12b2255c4af886d1e0e1f5c10b900d01be100611e832e842f02bc09883a7012605340aa82d3042e186c4a0906b07ca19bc0868825034203d46e243fb8c9a06821edc38d01721b0c7e281268237161c2758822817302e41ed82f68173046c08483cd015e0fec0a886c30de2049c0b6832f09d602e44ab8cf281730cbc0a68877014a02e21fdc1510b36161c1978126879723140ee4105874a1a54214813507360ef408280ae8237046c1e543f788c230c21ddc3bd1b71025e150809682371d5c08d83bb1f5a034a08dc0af0776034c0f2877d0236016a1fac23101bd0fa63ad809287c714ec2198fab24de26c40f2851d00ea0d521eec75701250f6e3a983ca87af1d5c05743d18d8e1b1408643cd8eae0f2e36181268777193c1c643b78b9e2d221dac59d20290ec66668102873f155461c439590ee21547c8814124c90e3636080d2870f030452485eb1576067a1c0c0f302020c7c3878ba68183040c2ff80790ea603045288d271496067c1188c7b1489088621d88a7115a072c110813686c33454652419f949a00f4521810312f227843a98a5106c21b0c322819f0e761b84890837706ea24d449d848d0fde3594573811f0d6e01cc706929c86c31d4c528803d222a067e5289191020500f6081803d0e75029e68588751206337c62588770fde246c32c86b515fa052c733872508ee029c0e9805c807b) (ReplayFast.packedGroup 6 0xee0378007040a14bc3d492b50d42342409a839b074a071461b83f905b200ea00fc5b7000e1ea40e3801f06ae1f1a037c179040a14bc00387a90de201bc0da82710e7624ec4998d6516d205cc0e38bff07e2173c8d9863682e71cec49a8c4b1cda05cc1d6853514462fb45094271836a01bc10280070f521d5c1ed8172848f0c9c15841b5840a14bc0038395040a01bc3ab81738e760eac499853516d23bc450b406f82f21bc4102852f0eae05cc8c7833b00de2b3c13883bb145501be2db80070f52416435f8e1300de2ffa0b9c2050a5e16dc28b8417015205e43788e6d000e011419483990f8e05cc35f8dd901da10e41cf40458b6e001c82c8045011d05e6123820502f20f7439d893316d21d5c77881b487e31bc432e8d6b0b9e0e9431c83f909ae3ba21d6c3ad14f50f7600387a9017e0f6e19381c7056105e612382050a5e16dc3ab8517082e0d740bc833b21a90d762db853f071d091e102824706ba1d5c1978acf075613ac39d8935126621f45b489ac8757309c1d541b594ba29040bc8a570e7613e40da4173800e007c0b9435d840a14bc2db8517082e1cec84f85f4848f001c3d483970da2091c05f420586ba1d5c19783db040a2a0c5328aa709d6191466d4205840a0f6c378832f0eae0d741ee84eb07e20ffc567860f25e10ffe00383971a550fc67a1918e87bb29f48a68c2a87b7074410243d785d213ac0a280f5019602f21e0c6f1030632743fa8d6b0cba2bf467a81d3054209b41a5867a840b0814550835d15060cbc3ab84eb24fe2992078c69b01e101ce0c684bb00e50ec6275832e875b291412590da846b2ac40c3813b02b20ab438484b925b908163ab8205169e08d2102c35d0eae1d044998b6907560cbc32e85dd0409091e1238172840b17fc37886c1213208121d5d14d1ad50e5600f83da836b1b040da435d9f8a16dc29c8517082e1d5c1ae438f8b6e16e21aec741223a2bc449986f122a10c868e586b681f719240e580fa85f3072c0cdc0fb02fb17540be861681f720240c380fb03350a1e39e893516fe08cc625828718d22ac417382990c110ace17c8b9a81ff2dfc1198b2700b1000e2b1856b0ad2424c00180fe853b3004299887c850f1cc439e8935189e2dfc0d7906118d219040a4c2a902920bfa132d22301bd08a653e8a312202411a003c753000d07865bf8f5316fe13ac284841d18d207840a341f580b602ba0a3c4eb16fe051a02ccc4b00b21c4c5bf863f25b60b5c43e82e70532143417c90de815718fc36680aa828f21dc28581471d7102ae0fa865880e70fc46d84059902a0aca015c933159213647454029805a00a40158fb512f100461328978800f08a414e822900b20044378800706ba2564436895b1aca004c0988cbf02aa2cbc73881ad042a0a1c26c8320800f016400882290de2004c003813103d6034c1ae895912ae256c4ae88111aca23bc91c81550fde1ad423486b7021205444e486591f4601cc3918417083a074c2568d43050a08ac05581dd00a20a642ec8e3684531cec3ab8059002224cc5b4822886bb01643ab822900210c8e6c48a6685671c4c086423389d6164c8ba40598466016414ec0df035a0bdc0038d6b12ae0f74200405983a20162138ca5f0676293211fca7d149a361c511423380b207443ab8e79000e0cbc6848a83154e2994108c4eb20f107462a08693064506ce13581b280b3001c3ab805902620bdc37880d303d602bc0e88103071e0cba0e8c0070eae016417b8131015e07ac06986f10212004c2ff82f3075a355c92388f912b2255c4ad88110fde359440a81d10cb101661088a7515062a8453286c10c7e08cc02c90d314a60d7488e8c8909922bba02cca7505e62a8488e80590e76199420b893b09ae359471492390d3628fa119ca750bfe1bb458586f3046628fc550863f0d82268488e873b1912107420f893b126635940f6823f1b4d08ce2228232847f138427f88ba8467452c01d8aba84231bc46138dee83a32bf43918fa3106901665538b0b154218fc36082f70e76322488e8233126a24ec0e88c4b1aca2b9c02c92390cee3fcc0fd88ab1fed08260d68782840b384c5788057083e15920dac935127624cc62587ef18d235945b4871302d906ce346872a835f13ac20f8fc68353164c66e416d8cba35ac378908d031a05b2056ca6d172a2a82003c0ad000e04c411880df002605049118154825f2bbc0638310800f1d4c00340db908e0432003c1a9000e04bc05680110eae050437885ef0676296c06d832e835308c405640bb829a004c37780ba82530a140aa407f80fe1bd405d40ad8ea602b2058c40b0bc102b6056812f002102b63ab812f000e13dc0588151015a0cba058cc27000e04bc3ab832f139a173c2e98d91239229ac5488a5b149204a4549863d0e7624d442a887d0ade334a056c5d3026202bc1d6810306ba27340d48b7112b2255c4af8b0510da0e543eb80ad01620eac1384129825229aa0d4c13107623e6c42e416f949647cc4e4412f8ea616dc0038fab1f5a105c0b782b30eae04bc73c81a9065d04be2db8fad1f56105c88e8757025d06a606980130de207ac9238fdf0ada01a20b6c09715f904a654c83ad14b5023649a8933127a24fc42a8b6918821f5c00083df07c2023481c8a28811b1e143c18c0506320a7424c81b5036604a450b401987be))) (q (ReplayFast.packedGroup 6 0x312c5eb8c4f25b636548528c1f25ba043414c82b6803f0ce4293400786722aea001c023000e00dc3d48045060a007c00181550eae024c01d4045806e008c7e280030206000c01b8023003e05543ab80af05c600ee197810909d641bc0e880de8047001c01b801f00760e5c00181550ea60bdc01190b30eae02bc04983bd09060e3c06f403b806e007c01d85b70eae000c0aa810301a602bc0fb82e3065e35547ec88f511fe2da457b8b9d00ba408c37887f5018e2bf42b68301068a1e2a01dc00301a6042408181eb0006004c1d8801f06b100de01d8753003e00dc3ab8003015e055417b80451de100de3a9832f000607ac069801302a2007c0aa803b006e0bdc2e9865d21ce256465e8cdf047207647ef8417009d00ee3a9832f0006042427581510b0e1d5c057801f02aa053417b85d3007601a473e895712be05140a1864b0c9a21dc2b980a508ea0aac02840698b0e174c7e58eb880b300e40ee404592b2337c86583f4806f1d4c001801f0eae07d2019c6430cb1009e275873f18e224d42c9858f189e338c90d827905e9007e003801f072e34ac00f80450047000c0f5875305ee04243ab80af01263bc44ac83b11041007e00182370206008c3a982f7003e193c3ab832f00261bc405782e31f8a0424275802701be1914410873507160c844888b9d0bb61774130825f04ba02ec0c385d11ead007e00f802781e2008a00fc003003e042406f80230ea60bdc0f586f10026034c081814d05c21004435890325063164706854100de0384282832f09d60c844108ff90996244420e826f029627640d2867b012e2d9200fc00301be008c3a982f70de2004c06980070b6e14e4054801f0a2e105c43a832908721f1c6ec80ec80471d4c011800305ee1bc40098103000e0b8401380330d4200dc198820b0a9209fc03b81c306ca05d404a40378006054406f864502120b8403640338006042417082f70de2001c34a822b165e085401b8c9f0cd619a43718104804f0504011c00301a60bdc3788151004e04240f5801302060534170807f01be008c202807d00d200cc27784ed01c21bac02c92db0bb2014203fc00305c204240a8828500db038408d832e80b319747ef895712ba233447780e30679009e27b800301a607ac17b86f10026040c0138069065e004c06f807d02a2053405385d309e613c421d8d77114e088c0e540278d360c2a011c5d307f5005e1568117019207e417f40038ea60cbc09a8023147e016400b86110e7224ec5738027000623f4003839715322a0c0df80c71fd2053a02cc0270006005c09a81e507fe28fc0ed874112762b9c17990cb041d009e02c8017026a009c3088a831542008c51f873b127a23bc4998ac9126a312c0018a991342001c00d8a29223a18fc0c18389102a10740f6875714ca0ba493f803105ba0d34470846f01c62ee42f14059802e04d4013861115062a840118a3f0e7624d45bf80031532001c2758587037e06bc5cf801b083a28a41da80cb069a060a013c135004628fc39d893b15ce23f400b873b00060bcc1a84023865e000c0038325026a005c54c8023150606fc0638c1880470114001c32f004e041c09a8a530006005c02c8023147e1cec49d8ae7219608c4553405985c22a644d08a830c2213ac0df85870e7a033c49a8933127a3adc15c8ac911de072c0d8819a804f04d40018017153228a47ae893b15ce009c51f90cb04062a9a013c017026a2a645298a291eba24ec5738d65126a313c5bf85370006193c4d0823700462a0c90d80d519c609e41018aa7161638341e681fd105a20cc16b91a9023d008e0a08003826a2a845298017004e24d449d8933127a312c6b28ac911de44743608d55147e01640018611050a01c2001caa118961b0465b81f11aaa28fc20b87130c7e1fbc43b8c4f05c22a644d0876109ee000c297851b0a2e008c063833f14ca0a1417e8eb706ce2a9c03f806d0475000e27b8107082e2684001833f1d55000e1c48c4b0d8232dc0f887130c7e21dc62782e11d6e33d4279800305f1016609a8a531542005c013893518961b0465b81f11aaa24f46208c4f16fe2a644d08a290a6e06d4541921b00b246a40ae82dd1ba106d609a8a2914a62a8400b8027126a312c3608cb703e244746aa893d11de24ec6b282e11532268427b832f00c314dc75b806119ea13cc1c8417982b20f3c24c416b82d628aa0a3c53112662da449a85d3028d05ce39d893315922da46a882e1213224d46278b7f1896176c0d7823309d608d20a3c5871c360a44603814682d73d1c5f68a4c80573a1c2e7802a826b1cec4998b69065e005c3ab803a808b001c194808e807719742e988f714b5005e00382050a5e00ec02287571f8a0cbc54184eb0a6a28a40e3801b118a434c5538b0b0c8a249c72784391206148c33c85e9043e28fc1988016808b00ec102852f008a2a0c29a8a2900de28fc003801b14a60b8455086c120a501be1ca8006808b00ec0228a3f000e1ea43ab8a651542081429782e9026a071c0378a531aaa07dc13488fe826b00ec0228a3f000e16dc102852f0a32145c19484170f8e05ac6ec88f5161e432c553835d1d322cea022c007007616dc102852f003e146428b80450652105c3e3816b1bb223d474c80ed161e2cec21c8d0b154d01be1238006807700ec037875703a2467a00bc6a1002d) (q (ReplayFast.packedGroup 6 0x1cec49a8c4b0fa61882053c6df0ece09e432c40a58e7624cc5b4893b15ce24d403b836d165101de5eb8f7f0c7a1c2c35283bd130501be0018023154a18f45568a510bfe1cec49d893315ce2da468e8003154a2ab439d893316d224ec573870b126a26747c78bff0f0606340ac849905c23834037402986ee2ca2011c003004601e40148a9f00ee2a4402dc58b1add00a6011838700f2005c27b873b126a312c5eb8c4f0052016c030d07f0c41016e001873b126a312c627802900460e1c00b84f700ee2a5c02d8003046e1cec49e88ef1276359449a8c4b00f244a493391050cb233440f8873300c20a14513405b80061cec49a8c4b00b6008a04bc0032251016e02d838680ef008c4d180168047005c01180771542000c556873b126a13dc4d081ef0bfe188204ac003153e441414f87f50cba35ac15084b721120634306407f8db216548904077802e01ce183873a80df0f3c43e405b9aaa28f202ac3b3033100ce633842f25c619b2011c0030ce2005c27b8a5112f2292c5298055046e008c1ec896a804701bc69386d30e7624d45eb876702ca24cc5b490991276359462580330b3e386c02d802304f222746ef406f9a4e1b4c39d893517ae1d9c0b2893316d2426449d8d650b2a01bc08b805b18ce008a037c73b126a312c66c405b8e7624cc5648b69126a312c08b84a710720ba41de8e9f20ba06dc11340558006294c525897914a2005c27b8a2b0e7624d449d893317ae35945b486d31a4e01443b3816500aa265c6d388df0c061c5a02ac00314a2349c515873b126a2f5c369876702ca25e4529805112662da484c8c4b006617fc2cf90691c36016c0ac84a7113e4bba019c6d30c7e00ca028cd270da61cec49a8bd70ece05944998b69073a101c83f859500a2129c08692e518ce04ea028c73b1276359449a8c4b059e1e74396403382ca196484982790485005e001801701a600cc0c98003024e042403c80df0c7a1b4c081800300aa049a019c003002e01cc0a8810901a6049c369859b0eca252c465810300a201e480c8003024e0b8403680e10da605442cd8765129600ec019812880a3000c00b82f701a6049c3698073021205442cd8765128a2da44a68d651296232c4088103029a00ec1708e1b00dd00ce430881103ee00cc0284073802e042408180070006034c09386d305c207ac204406fa13201b40118117062a168c20f84ef019e143a028c1f71c964b7414c403b86f207e47ff4023830e0b0402b8942802f000c0118017007629e453d8a811f1637d403c403b8006005c011803b13222a7c8718a9114962a6c2988cef05e22f6449a8b7f17ae3d4c3b482a704a2047402e807900a10176275829c80a3000c49e88ef153e24d45eb87651322045c10e88a712662da449d8ae7154207cc5b790691bb60a9410c403b802e008c02e800300a2090401d80790a6245da02ec0030046014400b828d126a000c54b805d00f201ca00bc003002e2a0453d8a452182299c011873b126a312c23083ad0599005e0118017000601da00bc0170046014401d81dd0a620a1403740178006008c1468935152e014402e8079002d017629880fe802f000c0118051051a24d496d893316d2313c5bf8a970a6226740f7906905c2386c84c818705ba394c8d4887d002e025a028c00314a2258c5244023804629ec0018a81148a26142ff83368047000c011805113222a7c5258a6d16d634fc39d8591185e1c9c22340518046014402e8079070e0904001873b126601e42758aa50c7a333a02ec0031cea01cc8608f7514e901460118095070e0144001807909d629cc39d89351266312c6278ac91ffa0a1c29a8a270bd611145dd82e10701014600190c11a4e3c6c0034023804601440018a9f00f21644894800322422a7a028c02300f20e1c120800324ce0172011c003014a01fc1ec85ff0e76008c49a893b1266264454f8aa115362f5c6b28ae716d2429435e82a7231630ac08b8781031a014406181211bb619fc3958f65043e0b52028c0811d9e06ca011c3d90e7624d462587d300e60144170873b126a2f5c8528d9512662b245b4893b1aca008c6a8905d0da60a9c08b852105821c92039c0030e7624d462587d312662da449d8ae713fa2ab455290cd0f0649cc3c0863d00e50296001807f012a2a7c550922900da1cec0018a9f132224d44998bd716d22b2435e82a72132354408b8ddb05821e042ed8006812b01fc04a8535000e13ac1208097800626745568a270e760b841428935127624cc5fa8a3d226a0cec6258c4f17be34847e682c925ba035c0ce409580fe1cf449a8bd7000e40cc001873d126a2dfc5938233035e13ac4998ac916d2313c6258aad02e60e7408a8d5105c23a1c0f0813b156206ac384407f94a6000c5288a4b0da61cec49a8bd7189613f43f789331a4e01fc281816e80ff2da41e0405585c2102201dc73d126a2dfc6278bd71b2a0154625802900750156398805480ef2a7c8718c7b152100ee01d873c80df26340118a3480ab1cbc321864100aa0522036c37b0b4a035c91a406986f634fc0b18aee80bb01e42758b9880a32a9c31e89a10e7624d46258bd725b646b46ca90a5021a0b5c739403b926a4b6c01d40458c7a1c2c352403b8e7224d45eb8d9518962f648d6810d05ae2ac4173829905662d6a01bd1cd1885008e0fb873b126a) (ReplayFast.packedGroup 6 0x1a45eb8ae715920c7c07b80f501ca321c7068647034e047436c8765091a384a008c0b9013e00444bc80c1149a096450a8a5314561cec6b9816b043e24cc2ec85d70e5e1cc45648383084900461ec80b900b607bc06e815b0a6e3d7437b8d731856004449a893b05c217642eb83c317ae359403481870d7a0a0408b40b9813e01843278237017201e401e80fd131a2a4c50f873b00fe0b8449a893b126630040348bd7189e2b9c56486bd0473047c08e8117106604640fe92a7034d04661118e0d063e03dc15e40fd80b602e611b809f07b207bc05c8f471492293412c8a1517fe1cec61583c50786175c49d8933127a04ec0ac8d6515ce2da462087db165a095402582190c1603ee18b8118817307bc11b83d9017226347768a9317fe1cec61582e1031a24d449d8933078601a45eb8d6516d21af413886d900fe100a05cc1ef07b202e40f7823701fa09447ae8011047224d449d893314be2f5c6b28b690dee2ec471186bd050209c204fc0fb013e08be07890fd024103ee04f810707b203743be8079007a03ec4c68a93146a3ab439d807f0af60b845668627126a24ec499806918022b9c564811f00c60c7c44588ad031203941e3867f010210ea07dc09f07b2041c06e805b80b601e206ec1ef01ba29244c68eed152628d47568bff0e7630ac170857b031a24ec49983c300d22b9c5b4867f05160c3c03f849881bb03747a38a4d14562ffc39d8c2b043e17642eb893b0786056457380fa81bb03740adca3905c21cec10d8069126615ec5b48e1b20d2056c0cb40dd8e761bdc6158935127624cc49e8bff17ae35945738b6911de17642eb8e230d7a0a0412d8011045e018c15280dc84b7175c2ec86f70c0e1e6c12a8159043e03ee596821881bb22b410c409f813e00f406e80610236096c090873b127a23bc4998ac9126a01e41708c01028a041c134812909d6161c792887d036205f407d42698282018212dc53104a7050409440dd813e1d6c04f803d01ba189c52d40dd80f20374177873c81bb0184298814101ba2fca04fc061046e041c1ec81ef01fa027c0a281f9026e046c0908c2b0e760b841e283c317fe24ec49986a10bae35945738b690752061c12a8e0d0496180c3038f25071a191c0e5409f87b2041c07e834303de018411b809f12f23d1c5248a4d17fe1cec12d8c2b126a24ec4998b7f17ae35945b4828104aa135c30182530eca2f6c0a0841707fa05842888a44813f0f6408380fd025607bc198823704d226347768a9318561cec17083c3074a24d449d893300d22f5c6b28b690d7a09c4240809f04d509c608b852105b61caa134c1ef07b2041c07e80b98172096e03085310282092a07ec1ef04b603f40b9825f9856048212dca4d1d7e290207ec1ef01fa3bb41fb8a5a81fb2b3c0f782510472004439e8a5f126a24ec499893d0dee30ac5eb8d6516d223bc03482810d7a03f2128c1ef00c214c40a0825b1bd60fda126cbd71f7e41b402242478b1629e206ec0dd1489090e15a878084831afc890423b88c2255c43582e3077a0fbc1fb423988c22e3a11ac111021a16543b240b98e7a004405c42339b1a284a06ec12908c2295a05cc93512662f5c5b48e230d7a3f0405c409980c20bdc01d85ff0206034c093814d002e13dc31089570586064a01dc06101a6040c06e8079002e00ec06f892d013100ee09386d302a201e483f894b00762514429894d12263594408814d09ee39fc5fe83e713c902e605c810c81bb0184081801701a605440c9812705ee07ac16191c50da625644ab8cbd1022127c4e440b99c3603743c087830bae02e2001c003082508ae0018352844f000c1aa421d800643d2109c00304e902ce00180b28133000c04c420f800609320ffc00303fd082e001821283df000c0f74205800644aa0fcc00313f907de0018ae883eb000c8554009800600220f9c0032599079e001925283cb000c7ba41e18006079a0e2c0031e35070e001925e837f000c93341b5800649c20d9c003059906ae00182ca833b000c92e419b80063e2a0ccc00322ed064e0018192831f000c8824183800645a20bfc003031d05d6001916482e7000c87c4171800644da0b7c0032235057600181708293000c6de414580062672095c0030255049e00181268287000c53941378006294209ac003144d04a60018a808243000c552411b80062a5a082c003155903fe0018a9e81e3000c51e40ed8006298a071c17f058d018600180e300c22a7c525873b126a11843ad8a5c81c7000c0308a9f0046035e54d8005154101be0018a9f10be2a42030c003004601bc06b807900c22a946fa8a9280c3000c06b838700f201bc011801709ee018454b80030e7624d46258c830fa624ec6b287ef10ee18f489491051cfe0f9c644406180461cec49a8c4b0fa6035c1c38079002e13dc5eb806081af000c037802322ee39d439d893517ae035c552846120fe034487a40d7800601bc0f780230e7624cc5b4893b15ce347431e870b126a39d48bb80d723262ffc93985d9026e22b41708d8481af000c0f7873b12662da449d8ae7126a312c3e98bd722ee365471180450e7624cc5b48e1a81931b742cf912081531684686406f802e008c03783870152030e39d893b15ce02ee2f585391a52148a054c0030bfe13dc5528995066d01be0018023002e01bc73a84f70bfe)))) (q (q (ReplayFast.packedGroup 6 0x68c098814d00f200f402d83430d8607fc55e86450dde252c4108de919be026c27982d11c1a403c181884a80b700540938009028205da01ec011033e005417080df024e00240d18131029a01e401d80d316c618f43698abf01e6252c4a6886d19be3ffc4108d65192e07c427984f11fe6072c1d740158022016c03c803d025213ac00a873a807b016c01e8011033e048439d893b15ce0b8403c893518021fbc0a2805d06de0dc40fb80151c1a13cc04381a107a206d202ec011033e0b84097806080b700440cf83d5007b00240a18a6f0e7624d43f78011033e118449d8ae717ae1af44c082e100d201e403f810d108e1bbc36191810e0a383413140378c7a409c1f5401592762b9c0908011033e07dc6858c5b0cea3342008c0090022049c081813101be0bdc37b88da80230024030864f002204145298aa7134229d439d837305c224d449d8933127e0dac69f8d9900d22f5c6b28ae715921f5c35e8abd06fe1b6401e811d022e3834418818703fa087c95d900a802300540088037180626546068726806f002401b8014807b021417d815f022d00de0028a6e802b00240f3825e802300245269277185500260048011002a016c01b810902060b84093875b015e0da436180790b221dac4a5886105fa035401e4037806e016e0088009002a005c093875b015e040c06989a7125a055201ec8c501c100de11880158012037c008801500f2002408181270eb602bc361846106d2191448180bb021213ac2c88036802b002406f801100f2049c0a8858b002a0424275810300b6049a00ac03d0029016e36182e1175900f6004815101be004403c8127058a008e0a08154802b002406f80110206005c01d80150eb602ba00ac12708c2240c05d4011813200440e880148023002406f803d00b60024011810901be0054081801101c2034427580d5046e0bdc37b85ff029a049c1ec82e100da01742ed85dd00fa04cc0ac8187104e1f7c05c81bb0096252c4a287d9084a03d4089407d844a0f0c64f40118012008c0c9801100290176093859109d601b417b86f7029a1e040f0824312b2255c1bc86d910c2208408e828925ba017202dc00905ee037c37b8103024e0fdc05740238012037c011803d82aa005417b86f70bfe040c09382e1043e086c64f83c50d86026c03e8d7708c61262011c0090282064a00ac00905ee1bc4093810305ee0fdc05781510d8632b406840098012008c0e8805b00f200240118015026e046c0608213026a083c49a8b7f0079016e00a80090182084c107893315922da449a8b7f026a07bc011813705c2046c118805b025205bc80c80d0807b40641188128802b002400a803d0182008c11881dd0e7a24cc564801d8d2639c422287110d1617dc00e408190be022200ec21509b2179a00ac0090046030400a873d0462077200ac93316d203040048023010204ac0f786931ce21114376868b0f061e0415d83a50b9e04b40a780151692064400e40c1801223140114089a06229e2040c00903de008c0408a49050a096439e893512662dfc5eb8b69159241a484c8a491c36285412c89790462016c522873305d60bb43df83b50db617ea040c009004607bc040873d04620f2a040c009004624cc5b48ac905c2016e5978e71042a1bb418f878101e60eda02bc39d00fe1dc2026c6bd01720a9c1608270801303043ad805b001203c40908137009a04d439d893316d224ec573814503f204145ff8783031a2b245b482e1043e022414585e701ea1092004c0c1046e016c0908137009a1cec4998ac916d224ec5738d65126a313c03080090bfe0f643ad81f9020a045470681410f0604dc09a8bff031a01843278145025207cc29a921b004e09e424c81fd00ae20c442c80808183016c09b80ed05c6030403c805b02421cec49d8ae7001217ac6859073087213ac29185390251030602d809f8e7624cc5b481f9020a05cc3c1404d80b60134117408184ee194c395405b813e016c060875b01022a9c170873b00fe0e74034893512662f5c5b48ac90d7a42646a881968103002402d875b01820d0c1ec873b00fe24d449d893317ae2b9c56486bd0be6037407d8a3f17aa268410f811705c20c6c44388a703120f1c0728081043103ee39d893517ae17cc35e893316d2313c03f86f7073a1e042ee82e117622cfc3b840dd8e7624d45eb85f30d7a24cc564893b15ce313c03f875b00c2193c11b800513420b8460080dd1452050400840dd85c208e2060c0d100b502e635e82a7214a045a02dc05b013f29340cf800514a5016e02d873b126a11848c7405b80c2002411b805b159e027c0e18141002208fa04fcacf07b21cec03f8069126a24ec5eb8c4f1aca2b9c35e8b410e0a1b0c377857480b708dc00485ff07b201e402d8aa70476297a02dcacf00f21cec0348935127624cc5eb8c4f08c235945b48ac90d7a2d04532909922c6354437b849904ce09c2026c00900c209a4008c331038e1a8409c804c8013027c008812104261ce449d8ae70012432c0784009802204dc04f82130e7224d45bf813500c2046c1ec8237001201e480c82528013048439c893d188224cc5b4893b15ce359408d81ef03f200246b983c5078610b412a81590c161f7c596804b01f60862008c09f07b202e40088a49131a2a4c51a8ead143e1cec17086270af62b3449a893b1266) (q (ReplayFast.packedGroup 6 0x279202dcbd71c0601e2021c043009a016c004886902fd016e021804d0016046c076807900b60024195817e80870134021800b00f21cec49a893317ae2b24701857e80bb002407485551ed90156361808080870024005807900860cac43481b30e7624d45eb91070b220152020c0410251016e09484eb0a6202ca02cc2e91c860c7407b80a280ab299c9598a78809b006c00440478d861cec89089350b162f5c53585a914b5011649a8bd7010100ee1b6876a802b004452e80a7094d002e0058015024204140b88c2a802b002c00a873b126a2f5c0ba40158016001452f91bb14dd002e04f803b14ca002c553873b126a1fbc5eb86c316161d943b3918113b219141a4856920e1002e01d8a65154e1cec49a8bd700160114541801513423edc153811d022e17e41748933159224ec5738b7f0c9e002444f89a1003628a429a811905ae41c43238423090a069a022c21703dd00ee7cc803a807300e4004401d801210cc7d6801d062100f60048fad09520f8a01dc00514bd007607585850481005e004854d0a5900562d28fbc8017027c0058e79002a2a6c6158aa0802b027c005801514ca29d41b18360802b027c0058e79002a087400b899514de013453e4017813e087439d8935127624cc6258bd715ce2da456487d31efe0114126801c8017005400b85ff00162a6c5508a5d132229ec01d893512662da45648045003900ee004873d0a6a00e4510401d877a0ba45b48ac900762712005c0170bfe005401e80170bfe005400e899514be29f402c873d126a24cc5bf8bd700aa3dfc023800a80b3002453e85350072288a02aca5f077a0ba45b48ac900f600ee82e8c0500a9007600b873b126a2e0c01d85ff0e7624d462587d31706007201dc011189618f45eb80a70fa60f6400a8a570d8644843b385a5094d009e008810f032a25b200bc009002a016439e893316d2005c54d8aa10e0243aa00bc73d126a2f5c00a90170e7a24f4477893315922da449a8bd7002a005c52f8a9314fa3dfc2cd8fbf1c36032420c82e90075005e39e893315922da449d8ae7126a2f5c62580150c7a095c68e80a70e16005c013824d18660ba402acc49093100f65538a83134200f2026c3630e7635a449a8933127e40b42d18bd716d21f5c7bf8ef91aae201c3e583de803b0294361801c808f14d4275859112da11b40658046807b2994361863d0e7624d462591ad2242164400ec73b126a312c31e8bd7014e24cc890876713ca0db427a841d021a13f407740178e7624d45eb818325bd005600a80170242041407f863d01da05142ff873b126a24ec4998ae716d22b241df870b05d2271474f8c4910fa088c0bc4017802a14e400b8aa7003a2a8200bc73b126a312c3e980150a7200f42038016808b3d941748e9f097e30040d2403d94be297400ec73b126a2f5c00e8d2f0a2d007639d89351896105c36189e4802f005410e85390666145c20b873b126a24cc6258b6913aa14e41998517082e44e200ac09f002a1cec49d8ae7002e01147b040178e7624d462587d312662b2449d8ae717ae005c00e8aa71532111c51f89bd0c7a0ba40648fbf125e321c5708117097a11ba00ec73b126a312c3e9893315922da449d8ae7003a2a6c2078a36803b2f5c7bf801d152601ec0648fbf20da0ba482e85d70ee100765eb8f7f049a103c51a4017a2d61cea00ac015043a0d8c00b800906c60f6473c873b1ad224d4499893f205a16146258bd716d21f5c29f87d3212a0f7c1f08f55092a045c04683a303b5005600e8015007a011639d893316d201145508ea31521011639d893518961f4c4998b6917ae009c83f8a98804f029454985d300f500560048a6f14da29d400a89810a7e0ba42c2802706da34fa01ec009011e00960128fe0807741740cb40278e7624d45eb8f7f12662b245b4893b15ce3124022401d94be25f45328a5b14ba18f439d8935127624cc6258bd715ce2da4053870b1c3602a435240178e7634fc49a893b1266162c2cb8ae716d22a4c4c68a9900ee2a4200aca6f130229b452a8a7514d628647ae8935127624cc5eb8ae716d23dfc126401185e6002600e8009002a042408181270262009c17b80790b22495c06a80e1002e23140084015802a005e00e803b002e009c17b89a30021009e3be801d001204c4081814d024e004433881ad01320b8414984590c9e218443680551122223c5eb8b69157a31bc35e92e5180a312436c81630ee1007600e838714a600244b5401d8012007401e812902860b8439d8935189e20fc4998ac9009a041403c84eb10fa00440a280610c9e1a4c22288c50d1604d40f982150a6a31c40eb864b0bce163c01380f50535013600e800902860ecc00880610e7624cc5b48442803b0134030873b002224cc56488c5003a080a026c011009a01843498e71088a1bb4345821505c23282026c0090e7624d45eb803d00b6002439d893517ae260401e8a6712662b245b4893b1aca0b840348061002201e453a90991aa2013411b812480b70714686403d80c2005611880118012004403c819f002a049c0a681310346037c170803d002e04243278b730b220d7c4a5894d12a2495c5f886470c9221b46b287d7019e06840e5882d00b6192403681fd02160174151406d99f6426c02ec6f9075d016e36c86db055100f6008819f002a0b8406f81270012) (ReplayFast.packedGroup 6 0x13402291210e7616142c885950b2e071449a893b126624fc4c28a3117ae35945b487d705a632fc6d3876709ae12cc1ba8117004e0ebc2f592d307c900ae02188c50055009e0268a67130a009c541402b80061d6c001804d002a010c0688107007e01140288d3f0e7624ec5ef803d09d624d45bf81cd127e1f5c43b827d0bfe1b6401a8377023a048c3ef8827009200ec90e802b154e331451f402b8e7624cc5b4802a806b013401a8a74807b09f45338985146229f41bb86d9007a3312028c04d002a17fc08385910b2a165c0e28763130a28c439d86db05a624fc09187d7104e038a022c099008700542ff804d008a017404b804322421cec2c881c5126a24ec4c28a3117ae35946d3822d197d010e142805d008a00542ff804d012e448439d8591038a010c49a893b130a29ec53e8bd71aca2b9c0284043809a16442ca8597038a261453d82df0f3e29f449a893b126632246258bd71aca2b9c56480a71fe6045c03e83af036d009e63383772132015a00ac043118a009c02e8015012e448202ec0d10005009e013873a80a33fcc94c40438086014439d893b04522b9c93d90f680870264021405180ba010e0228043008a01e40cd81990b3614c41964045812e0112008c01100a1013e00881008013013c004409f81d6002204ec0d90011026e2be8008813321a4004409584020022047c5cd0011023605080088117022c0044089817e0022042c1e300110206047800880fb004414a407b8022129a03bcc09001101ce00883fc80db419c004406996ce0022030cd5b0011017e00881fa80b70c240044059870a002202ac20d0011011e1928008808b002407491491f4d010e3618d15010100fe004854501d242d40738435224500ee0dc818102f63ae201ac011126a2f5c818810f04fa13ac2c88b7f039a24cc5b48877185e000c1a18a6f006a12245d88f6500be17740c3879306f900d6008827d00060d0c5338a6f094e13ac5d88f65091205840ab85dd0a1e15e404e8186804f24d45eb800901d234bc7d3402196fe2f5c013400b806a0022001c009000600fc01d8079001603b40a288c504621a4c2228e71026a078c094868b0dda1cf4275821505d224d449d8933057221dc75b83d71aca2b240e581491c860e4c0e4846f01e2008423a8fa50d7e42341a3403f801603fc39d893501da000c01d82e9008600fc0048c4b00f2002c001804509d604a44d1805b009d011607682e9037e21f201fc079125a00fc09440438012312c02181bf031e21f420b84f9216a04a2021c0090426268c05f403b80160414076800300761a4c0b982e9088a234c738403b8076002c39d893316d224d408280ed008604a427587ef01fe06fc14f8d6b069621f2021c0030016010639d893316d20b0c082403b80161cec4998b69126a1fbc6258039812a0412015cc6700ad006e2cb803a802f20ec34340158b22091a005c0170d86002c03c8015224216441d081c4802f002c03c80150006268c023400b84561b0c00a8003000e07bc00b800b0646041c69a80b4802f01cc00140158006005c0158009003602fc03c86c3111a0052015c0090006006c39d893517ae002429d85811a5e14b200bc009000600e400b80bf0e7a24d449e8bd71882000401590331506101c52b402b802e00e4005c009000602fc003800a802f000c3618039001214ec2c091490a590056022873c80171cf449a8bd7000634340fa802b0305000e00a8017026a03b40908003001601e40208043042204a2021c0090bd61504291834108720abc0218141062210cc0b48f408087341407f4041824201e402181290a6a0ba40204043801217ac2a0812116c6148c07984390142342c03a890b011e21cc078821f1945005e00480030016005409080ed009a01e4174801702521cec0bf84eb126a21a443e863d01fd005e00481c102fd00560058079002a005c3bc9294807b045c82840178016005400b80790e7624d45eb9033001208a41e98312802f00540058079002e1cec49a8bd7220e16440e28a5707d629ea00bc0150006002c39d893517ae1e8c03c8541012e34342c285911bca29f426b86e0802b005439d893517ae34bc7d64015801601e400a873b126a2f5c88385970b2a161462587d312762b9c6b280030bfe005c0e782bf007a3edc1f5811d14de0f3c31e82e920e100f600887d314be297452a8a010c7a3fcc5fe80a725320a5200ac003002a0076004801d00ea028200ac0090e7624d462587d317ae002c00183d909ee01e400d807f002a3edc01e8a9b14461b4c69382e90ece16142cb835b002e043408e81cf113e0f3c6ef907103d2190421b830d08ba03d406380bc807b002c0618002802b002c03c807f0e7624d462587d317ae297c52e8a010c7a349c3b385970029000e02a800b01da010c09a821302421d0449e88ef12662b2449a811b028a01e401e812909d6161c00181b101960ba4600829d02fa01641dc8158807b018403c843302823eb429d803d1362089a030c1210e8224f44778933159224ec5738935189601e405982e909e613c407f811b028a01e429d805b0a2e16140d8817d044202da02dc417031d0156021800b00f2016c0ee873d00aa24d202dc05b001601e40a0803d0039016e00580790e7624d402d805597ae015202dc00b0e7624d4625805b15262a443698d270a02))) (q (q (ReplayFast.packedGroup 6 0x40018005032601e406986d3001e04c406f80af01260fac1b183a720ee00dc4a5894d128a477c4088cdf1aca2d0c5868ff3069e074c0de400f8002037c007801500021bbc3228079003a00440aa8c87043e240c485887300361ccc11e8b630eb603cc65180ae803b0004001864502a200441628154803700041f4906e802b000c000801502aa034c06f86ef0c8a1b0c0078079190e240c3ad8c4b17ae1fbc0578efb003644940f684f3066900560008003046e034c06f86ef0c8a1b0c0078079002a1d6c0578093003a042411e84eb1206054c1908e451ff238344a2825d083e006c03e401d810201d404640158002001400181510b1601946f39029156a137426f8cf8801f000400180df05ee1bdc0c9800f0c8a00440ef81548023000400186c300d205040498010801f000400780df0326085c2a0801500aa0264023806d003d005600082f70dee055488f8016801f000c00080df05ee1bdc0a887970002054406f82f7002a000c00086f70d86003c00bc0d1015d00560008003032610cc06f8141004a3eac1888155013e161410f86bf1b260762009c001002500462048108801f000400280030c8a04242cd87bf164625344a2891316d21adc216826106960a0c16e8a10801b25644ab85970ad220845eb82b905da265c043400b8002000c17b8013001e305a002c0010299000e093800180061d6c0058001026a041400281290a6a1cfc4998b69002e002c0008135000a04a429a873f12662da40829099127635940a2800d00060d0c03480f100ba0e740a3802d002a04ec0c382050cba0f447d2872305ca045a002c00d046200040828121000a079c615400580020034001806901e204840fc806680030034005873b126a2f5c002808500ba0044000903315050006005873b127a3104000801d0052002c39d893d188200044998b69126a2f5c01982350222263a00ec07f0e7624ec6b2893517ae000c1a183131a1a1bc40b2909700f50046002823100190016002873b12762b9c6b289350fde2f5c001834313422a9c3618b0b22421d9c56b918113b2425c0b2900f090e036a002c73b12662da449a8bd716fe003400183431ad600141ec806900ba004400e80270b2213ac0879031005a07343678072803b0034001873b12662da46b5800500d224ec573805d1af2007487b4005800a4462008c93b15ce002c5148233144500360108079001a03fc0088129001604d429a8739126a2dfc0d7893d11de310449d8d650fde312c49984eb028a000c1a1802d012e06ac0c78cf503aa107425c82ed048a06841a688bf04e61f6c02587250e5a1bcc37a84e102b2161c863402d89d614d40d44021801a04140058135002204a429a80ff00060d0c0d58739126a24cc62587ef16d2063c14f87f50cba35ac150826d03a619ea008c0030eb60034008873b12662da4082801783ce35aa008c0030eb600440068040802300e40068021000604140fc80110bfe082c00b802b812a02042da809a8043003401a4017801a03c409091a501fd0046006800b0426381408d400d80061d6c016800b0022022439c893518962f5c00b800d1a1a01742c88a83005629ea006c237001600b400880890e7224d45eb80211a1a00340e285911b122a0a006c00b005a00440448739126a2f5c686831318961fbc0064021846e002c016801101121ce449a8c4b0fde2f5c00183d9049600841898d0d001b001c00640118062017436184f7005a002c39d9121126a16142c58c4b002e16e40f78a3500222a42018c23700ba1b0c016800300621cec8909191126a24cc2c285970b1616546258b69015a013c20b8517007614e454c403b8e7624cc5b482c3005900c602c8047012a0204047805b011610ac2248415049e092423d849d07921c6404d83f3012214e404e400d82ca1b0c34381f521c63bec31f82792126043403e88af001a074c208402d80061d6c016800306861b0c73680d72322448439d8165126a24ec4998c4b17ae1fbc6b28b690fa6029c32b909300f6043445780310de21974019908915f500c651f917f154d00b601c8031046e00b43618e6d004e035c01d873b23224484644837706ea24d449985a300fa312c5eb81d509fa2fd201dc1e514e9008639c893517ae16440108764805b0f640018031049639b4361800306861cec89089350b4a168c6258bd70fde1f4c3b3807b014e09bc54d8aa121e24602010c4eb0b22000c1a1873917b62e7c49a827d005a124c0104031806200e63ad800280631b0c73680310e7624cc5b480d7007214bc29c913b00e100c673686c300060254040808f03d200c40124039a2421cec2c2893500a6145a018d1210e76161449a809b18962f5c29c865900dd00562ee83c50f09002e00a8031001623140ae40318132002e00a804d02861cec49d8933127e30bc6b28b690fae002c0788097033a369c259804d002a050c1698107000600c43ad8143020a079c97289e9018900c60a18079020a079c97288df07ca0c6430584988017025c01c8237009a005439d893f0fae24ec5738d65126624d407f8143028a002c09484eb00620a140904031989618f47f98b0d13ca2fd4018841d05d6081c0e58833075e01ac02f4039802a00d639d893316d224d43f78c4b00f200e2015c0111461009e53e80051505005600180150a8a010c068802b007e) (ReplayFast.packedGroup 4 0x272420b8009800e002c4d18beb001100460008003001e034c83f8151000e268c005400f80f2001a006c77d000f002c000801300060bdc3788007195a05440e880010026000c00282f7000e1bc400681090486176c2c88b23078617740ac9031129a244c06981eb030a09ec204400d801608c400080130006001400382f70de2034c0f5800f026206b41048b23001a491a007c0010006004c00780af01a60bdc3788007195a05442a6802b02aa00444a5894d128a20446b2891316d202ac77d81ed02d90046001800b0002004c00780af05ee1bc40038cad02a201dc0698c730b0a16e2007c0010026000c0f580d3000e0bdc3788ef1077a21445918569248d001e06880030026000400582f70de202bc1de8b23001e04242cd800702a1003e00582310002005c0018005002600040f580d305ee1bc477883bd12ae2144591924717ae103424383131efe0db403188b708f212b4691400b8002000c002801b02120044327800f0262037c36180150c8a055404c80e1001601e4275859108121d9417682eb129625344a888cb12261f5c0a589d908ee11c40e5828f075e143c67d86290031002e001800101be1bbc361801b0212003c09882f7035a002c59180af0b22034200dc0010022008c00ac00300021b0c00782650261004600081930eb6)) (q (ReplayFast.packedGroup 3 0x3c00881eb01a6002408484eb0b2234346f38ab512962534245841d102235944898efb1a762bf40c2829704e600340e984750686098c427884b005e020c08f820701f204f406687f2801b000c0078013001a001400080d3001204242c88d0d1296204477d8011129a359469d827312262bf414b81eb156a10746f3848b12a2251427580af07da4234130801509c202c445e818b012604fa00ac003000a003c2ea81668013001c00590a30e220022008c00f0006001c0008013002204240f584090eb600040494009800e002c0008003001e07ac06980091346105c0a8858b1569004600080130022252c40886ed01a6) (ReplayFast.packedGroup 1 0x800f000e000c0058005046204242c884eb0d2623147388445010a1c443458d4d082e0184645866a800b004c0018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476231 : (runProg 6 (evenMask 217) (s2476231,get4 s2476231 0) p2476231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h52 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476231 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z4002,Z873,Z873⟩,(R u1 Z1644 1),Z2436⟩,⟨⟨(R u7 Z297 7),Z3599,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1084,Z4121,Z1084,Z1084⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨(R u107 Z507 107),Z3784,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1294 u58 58),Z2126,(R u53 Z2817 53)⟩,⟨⟨(R u7 Z695 7),Z3913,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1506,(R u125 Z2316 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z4025,Z911,Z911⟩,(R Z1715 u36 36),Z2463⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3639,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1124 7),Z4152,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1946 70),(R u100 Z2689 100)⟩,⟨⟨Z556,Z3831,Z556,Z556⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u107 Z2214 107),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1531,Z2345,Z3297⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3510,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z4049,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u107 (R u100 Z1777 100) 107),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u71 Z1988 71),(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨Z590,Z3866,Z590,Z590⟩,(R Z1426 u91 91),(R u107 (R u100 Z2254 100) 107),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z775,Z3958,Z775,Z775⟩,Z1550,Z2374,Z3321⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3566,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u53 Z1022 53),Z4087,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u100 Z1848 100),Z2579⟩,⟨⟨Z453,Z3752,Z453,Z453⟩,(R u57 (R u27 Z1220 27) 57),(R Z2033 u36 36),Z2796⟩,⟨⟨(R u6 Z650 6),Z3895,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1484,Z2276,Z3158⟩,⟨⟨(R u65 Z821 65),Z3980,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1610 u28 28) u64 64),(R Z2407 u43 43),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z4010,Z882,Z882⟩,(R u1 Z1653 1),Z2442⟩,⟨⟨(R u71 Z303 71),Z3610,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z4134,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1915 6),(R Z2643 u113 113)⟩,⟨⟨Z528,Z3791,Z528,Z528⟩,(R (R Z1318 u89 89) u122 122),(R Z2138 u58 58),(R u53 Z2821 53)⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1510,Z2331,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3477,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z4031,Z925,Z925⟩,(R u100 Z1722 100),Z2469⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3645,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1951 70),(R u53 Z2704 53)⟩,⟨⟨Z564,Z3837,Z564,Z564⟩,Z1414,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z745,Z3942,Z745,Z745⟩,Z1536,Z2353,Z3306⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3519,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z981,Z4055,Z981,Z981⟩,(R u107 Z1786 107),(R u57 Z2503 57)⟩,⟨⟨Z424,Z3708,Z424,Z424⟩,(R u56 Z1170 56),(R u71 Z1997 71),(R u53 Z2758 53)⟩,⟨⟨(R Z602 u5 5),Z3875,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1433,(R u107 (R u100 Z2258 100) 107),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z786,Z3964,Z786,Z786⟩,Z1562,Z2379,Z3326⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3572,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4093,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1852,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z463,Z3758,Z463,Z463⟩,(R u57 (R u27 Z1229 27) 57),(R Z2061 u120 120),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u70 Z661 70),Z3899,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,Z2281,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z3984,Z845,Z845⟩,Z1614,(R u107 Z2413 107),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4014,Z894,Z894⟩,(R u65 Z1670 65),Z2450⟩,⟨⟨(R u71 Z311 71),Z3615,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),Z4140,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨Z538,Z3805,Z538,Z538⟩,(R u27 Z1333 27),(R Z2143 u58 58),Z2850⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1514,Z2335,Z3245⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3491,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z945 u91 91),Z4037,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u100 Z1731 100),Z2476⟩,⟨⟨(R u1 Z376 1),Z3663,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R u53 Z2713 53)⟩,⟨⟨Z575,Z3854,Z575,Z575⟩,Z1418,Z2235,(R u57 Z2927 57)⟩,⟨⟨Z752,Z3946,Z752,Z752⟩,(R u27 Z1540 27),Z2361,Z3313⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3534,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z4061,Z998,Z998⟩,(R u100 Z1831 100),Z2547⟩,⟨⟨Z433,Z3733,Z433,Z433⟩,(R u56 Z1178 56),(R u71 Z2003 71),(R u53 Z2762 53)⟩,⟨⟨(R Z627 u69 69),Z3879,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u61 61),Z2262,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3968,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1570,Z2384,Z3333⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3578,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4099,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u53 Z1860 53),Z2594⟩,⟨⟨Z472,Z3763,Z472,Z472⟩,(R u57 Z1235 57),(R u57 Z2081 57),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1493,Z2294,(R u125 Z3186 125)⟩,⟨⟨Z854,Z3990,Z854,Z854⟩,Z1629,Z2418,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z4019,Z902,Z902⟩,Z1698,(R Z2459 u64 64)⟩,⟨⟨Z315,Z3620,Z315,Z315⟩,⟨(R u7 Z1116 7),Z4146,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1935 70),Z2682⟩,⟨⟨(R Z552 u28 28),Z3827,(R Z552 u28 28),(R Z552 u28 28)⟩,(R (R u27 Z1343 27) u28 28),(R (R Z2166 u105 105) u122 122),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1522,Z2340,Z3291⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4042,Z952,Z952⟩,Z1746,Z2486⟩,⟨⟨(R u1 Z385 1),Z3672,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1153 71),(R u7 Z1974 7),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z579,Z3861,Z579,Z579⟩,(R Z1422 u91 91),(R u107 Z2250 107),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z761,Z3952,Z761,Z761⟩,(R u27 Z1545 27),Z2368,Z3317⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3547,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1003,Z4081,Z1003,Z1003⟩,(R u100 Z1839 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z442,Z3742,Z442,Z442⟩,Z1194,Z2013,(R u56 Z2767 56)⟩,⟨⟨(R u6 Z642 6),Z3883,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1475 u89 89),(R u100 Z2266 100),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u1 Z804 1),Z3976,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1587,Z2392,Z3341⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3593,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4115,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1874 u5 5),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u27 Z486 27),Z3778,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1277,Z2119,(R u56 Z2812 56)⟩,⟨⟨Z686,Z3907,Z686,Z686⟩,Z1499,(R Z2301 u61 61),Z3200⟩,⟨⟨Z863,Z3998,Z863,Z863⟩,Z1637,(R u107 Z2425 107),Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z4003,Z875,Z875⟩,(R u1 Z1647 1),Z2437⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3602,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4122,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1909 6),Z2627⟩,⟨⟨(R u107 Z513 107),Z3786,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R Z1295 u28 28) u58 58),Z2128,(R u53 Z2818 53)⟩,⟨⟨(R u7 Z697 7),Z3914,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1507,(R Z2324 u105 105),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z913 27),Z4026,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1716 u36 36),Z2464⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3641,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1126 7),Z4155,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1947 70),(R u100 Z2693 100)⟩,⟨⟨Z557,Z3832,Z557,Z557⟩,(R (R u27 Z1348 27) u59 59),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,Z1532,Z2346,Z3300⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3512,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z4050,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u100 Z1778 100),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z405 65),Z3697,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1164,(R u71 Z1991 71),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,Z1428,(R u107 Z2255 107),Z3096⟩,⟨⟨Z777,Z3961,Z777,Z777⟩,(R u27 Z1552 27),Z2376,Z3322⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3568,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4088,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1849 100),Z2583⟩,⟨⟨Z457,Z3754,Z457,Z457⟩,(R u57 Z1223 57),(R u100 Z2038 100),Z2797⟩,⟨⟨(R u6 Z651 6),Z3896,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2277,Z3178⟩,⟨⟨(R u65 Z824 65),Z3981,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1611 u64 64),(R Z2408 u43 43),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z4011,Z884,Z884⟩,(R u1 Z1655 1),Z2444⟩,⟨⟨(R u71 Z308 71),Z3611,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z4137,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1918 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z529,Z3792,Z529,Z529⟩,(R (R Z1319 u89 89) u122 122),(R Z2140 u58 58),Z2823⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1511,Z2332,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3483,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z4032,Z928,Z928⟩,Z1724,Z2470⟩,⟨⟨Z368,Z3649,Z368,Z368⟩,⟨Z1132,Z4166,Z1132,Z1132⟩,Z1958,(R u53 Z2706 53)⟩,⟨⟨Z566,Z3839,Z566,Z566⟩,Z1415,(R (R u107 Z2221 107) u123 123),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z746,Z3943,Z746,Z746⟩,Z1537,Z2356,Z3309⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3521,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z983,Z4056,Z983,Z983⟩,(R u100 Z1826 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z425,Z3710,Z425,Z425⟩,(R u56 Z1172 56),(R u71 Z1999 71),(R u53 Z2759 53)⟩,⟨⟨Z607,Z3876,Z607,Z607⟩,Z1439,(R u107 Z2259 107),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z787,Z3965,Z787,Z787⟩,Z1563,Z2380,Z3327⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3574,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1060 6),Z4094,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1853,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z466,Z3759,Z466,Z466⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2070 57),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,Z2283,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z847,Z3987,Z847,Z847⟩,Z1619,(R u107 Z2414 107),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3436,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4015,Z897,Z897⟩,(R u65 Z1673 65),Z2453⟩,⟨⟨(R u71 Z312 71),Z3616,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z4141,Z1105,Z1105⟩,(R u6 Z1924 6),(R u100 Z2676 100)⟩,⟨⟨(R Z548 u28 28),Z3806,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u27 Z1334 27),Z2156,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1518,Z2336,Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3495,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z948 u91 91),Z4039,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u100 Z1733 100),Z2482⟩,⟨⟨(R u1 Z377 1),Z3665,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u7 Z1968 7),(R u53 Z2719 53)⟩,⟨⟨Z576,Z3858,Z576,Z576⟩,Z1419,Z2236,(R u57 Z2928 57)⟩,⟨⟨Z755,Z3947,Z755,Z755⟩,(R u27 Z1541 27),Z2362,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3539,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4062,Z1000,Z1000⟩,(R u100 Z1833 100),Z2548⟩,⟨⟨Z434,Z3735,Z434,Z434⟩,(R u56 Z1181 56),(R u71 Z2004 71),(R u56 Z2764 56)⟩,⟨⟨Z633,Z3880,Z633,Z633⟩,(R Z1452 u61 61),(R u100 Z2263 100),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u1 Z798 1),Z3973,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1582 u91 91),Z2385,Z3335⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3579,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4100,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u53 Z1864 53),Z2607⟩,⟨⟨Z474,Z3764,Z474,Z474⟩,Z1269,(R u57 Z2083 57),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1494,(R Z2297 u61 61),(R u125 Z3187 125)⟩,⟨⟨Z856,Z3993,Z856,Z856⟩,Z1634,(R u107 Z2419 107),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3443,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z903 27),Z4021,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1699,(R Z2460 u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3632,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z4147,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1938 70),(R u100 Z2683 100)⟩,⟨⟨(R Z553 u28 28),Z3828,(R Z553 u28 28),(R Z553 u28 28)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2167 u105 105) u122 122),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1523,Z2341,Z3293⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z963,Z4045,Z963,Z963⟩,(R (R Z1768 u36 36) u43 43),Z2487⟩,⟨⟨(R u1 Z386 1),Z3689,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),(R u7 Z1976 7),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z580,Z3862,Z580,Z580⟩,(R Z1423 u91 91),(R u107 (R u100 Z2251 100) 107),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z763,Z3953,Z763,Z763⟩,(R u27 Z1546 27),Z2369,Z3318⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3550,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u53 Z1008 53),Z4082,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u100 Z1841 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z443,Z3746,Z443,Z443⟩,Z1200,(R u56 Z2014 56),(R u56 Z2768 56)⟩,⟨⟨(R u6 Z644 6),Z3884,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,(R u100 Z2267 100),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u1 Z806 1),Z3977,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1595,Z2396,Z3351⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3595,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4116,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1879,(R Z2617 u52 52)⟩,⟨⟨(R Z496 u43 43),Z3780,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1291 u28 28) u58 58),Z2121,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z688 7),Z3908,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,(R Z2302 u61 61),(R Z3210 u122 122)⟩,⟨⟨Z866,Z3999,Z866,Z866⟩,Z1638,(R u107 Z2427 107),Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z876,Z4004,Z876,Z876⟩,(R u1 Z1649 1),Z2439⟩,⟨⟨(R u71 Z301 71),Z3603,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1912 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z521 u91 91),Z3787,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1312,Z2130,(R u53 Z2819 53)⟩,⟨⟨(R u7 Z700 7),Z3917,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1508,Z2329,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨(R u27 Z916 27),Z4029,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u100 Z1720 100),Z2465⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3642,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1127 7),Z4156,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1949 70),(R Z2695 u120 120)⟩,⟨⟨Z559,Z3833,Z559,Z559⟩,Z1412,(R u107 (R Z2218 u105 105) 107),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,Z1534,Z2348,Z3302⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3515,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z977 u28 28) u52 52),Z4052,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u107 (R u100 Z1780 100) 107),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3701,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u56 Z1167 56),(R u71 Z1993 71),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z599,Z3873,Z599,Z599⟩,Z1430,(R u107 Z2256 107),Z3097⟩,⟨⟨Z781,Z3962,Z781,Z781⟩,(R u27 Z1553 27),Z2377,Z3323⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3569,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4089,Z1041,Z1041⟩,(R u100 Z1850 100),Z2586⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,(R u57 Z1225 57),(R u100 Z2042 100),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u6 Z653 6),Z3897,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2278,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3982,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1612 u28 28) u64 64),(R u107 Z2409 107),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3432,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z4012,Z886,Z886⟩,(R u1 Z1658 1),Z2446⟩,⟨⟨(R u71 Z309 71),Z3613,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z4138,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1920 6),(R Z2645 u123 123)⟩,⟨⟨Z531,Z3801,Z531,Z531⟩,(R (R Z1320 u89 89) u122 122),(R Z2141 u58 58),Z2824⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1512,Z2333,(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3488,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4034,Z931,Z931⟩,Z1727,Z2471⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4167,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1962 7),(R u53 Z2707 53)⟩,⟨⟨Z567,Z3840,Z567,Z567⟩,Z1416,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z749,Z3944,Z749,Z749⟩,Z1538,Z2358,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3522,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z985,Z4057,Z985,Z985⟩,(R u100 Z1828 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z428,Z3713,Z428,Z428⟩,Z1174,(R u71 Z2000 71),(R u53 Z2760 53)⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,Z1440,(R u100 Z2260 100),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z789,Z3966,Z789,Z789⟩,Z1564,Z2381,Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3575,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1063 6),Z4095,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1854,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z468,Z3760,Z468,Z468⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2072 57),Z2806⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1491,Z2287,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z849,Z3988,Z849,Z849⟩,Z1620,(R u107 Z2415 107),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4016,Z898,Z898⟩,(R (R Z1687 u105 105) u113 113),(R Z2456 u64 64)⟩,⟨⟨(R u71 Z313 71),Z3617,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z4144,Z1110,Z1110⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨(R Z550 u28 28),Z3823,(R Z550 u28 28),(R Z550 u28 28)⟩,(R u27 Z1336 27),Z2161,(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1519,Z2337,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3496,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z950 u91 91),Z4040,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1736,Z2483⟩,⟨⟨(R u1 Z379 1),Z3668,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u7 Z1971 7),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z577,Z3859,Z577,Z577⟩,Z1420,Z2239,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z758,Z3948,Z758,Z758⟩,Z1543,Z2366,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3543,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4077,Z1001,Z1001⟩,(R u100 Z1835 100),Z2551⟩,⟨⟨Z437,Z3737,Z437,Z437⟩,Z1184,Z2005,(R u56 Z2765 56)⟩,⟨⟨(R u6 Z638 6),Z3881,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),(R u100 Z2264 100),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z800 1),Z3974,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1583 u91 91),Z2386,Z3337⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3589,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z4101,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u53 Z1866 53),Z2610⟩,⟨⟨(R u27 Z477 27),Z3775,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1274,(R Z2086 u43 43),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1496,(R Z2299 u61 61),Z3198⟩,⟨⟨Z858,Z3994,Z858,Z858⟩,Z1635,(R u107 Z2420 107),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z4023,Z905,Z905⟩,Z1701,(R Z2461 u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3633,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1940 70),(R u100 Z2687 100)⟩,⟨⟨Z554,Z3829,Z554,Z554⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2168 u105 105) u122 122),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,Z2342,Z3294⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3508,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z972 u28 28),Z4046,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u107 (R u100 Z1774 100) 107),(R u57 Z2490 57)⟩,⟨⟨Z391,Z3690,Z391,Z391⟩,(R u71 Z1156 71),(R u7 Z1977 7),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z584,Z3863,Z584,Z584⟩,(R Z1424 u91 91),(R u107 Z2252 107),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z771,Z3954,Z771,Z771⟩,(R u27 Z1547 27),Z2371,Z3319⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3563,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u53 Z1013 53),Z4083,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1846 100),(R Z2566 u58 58)⟩,⟨⟨Z450,Z3749,Z450,Z450⟩,(R Z1212 u120 120),(R u56 Z2019 56),Z2770⟩,⟨⟨(R u6 Z647 6),Z3885,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1482,Z2268,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u1 Z808 1),Z3978,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1601,Z2398,Z3352⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3596,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4117,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1901 u69 69) u117 117),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z501,Z3782,Z501,Z501⟩,(R (R Z1292 u28 28) u58 58),Z2122,(R u56 Z2814 56)⟩,⟨⟨(R u7 Z691 7),Z3911,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1502,(R u125 Z2305 125),Z3211⟩,⟨⟨Z868,Z4000,Z868,Z868⟩,Z1639,Z2432,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z880,Z4009,Z880,Z880⟩,(R u1 Z1650 1),Z2440⟩,⟨⟨(R u71 Z302 71),Z3608,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z4133,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1914 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z527,Z3789,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),Z2135,(R u53 Z2820 53)⟩,⟨⟨(R u7 Z701 7),Z3918,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1509,Z2330,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3472,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z4030,Z921,Z921⟩,(R u100 Z1721 100),Z2466⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3644,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1129 7),Z4157,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),(R u53 Z2703 53)⟩,⟨⟨Z561,Z3835,Z561,Z561⟩,Z1413,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z743,Z3941,Z743,Z743⟩,(R u27 Z1535 27),Z2351,Z3303⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4054,Z978,Z978⟩,(R u107 Z1783 107),(R u57 Z2502 57)⟩,⟨⟨Z421,Z3707,Z421,Z421⟩,Z1168,(R u71 Z1994 71),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨(R Z601 u5 5),Z3874,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1431,(R u107 (R u100 Z2257 100) 107),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z784,Z3963,Z784,Z784⟩,Z1558,Z2378,Z3325⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3570,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4091,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1851 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z460,Z3757,Z460,Z460⟩,(R u57 Z1226 57),(R u100 Z2048 100),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z656,Z3898,Z656,Z656⟩,Z1487,Z2280,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3983,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1613 u28 28) u64 64),Z2411,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3433,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z4013,Z889,Z889⟩,(R u1 Z1659 1),Z2448⟩,⟨⟨(R u71 Z310 71),Z3614,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z4139,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z534,Z3803,Z534,Z534⟩,(R Z1321 u122 122),(R Z2142 u58 58),Z2849⟩,⟨⟨(R u71 Z714 71),Z3924,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1513,Z2334,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3489,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z4035,Z937,Z937⟩,(R u100 Z1730 100),Z2475⟩,⟨⟨(R u1 Z373 1),Z3661,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),(R u7 Z1965 7),(R u53 Z2712 53)⟩,⟨⟨Z574,Z3841,Z574,Z574⟩,Z1417,Z2223,(R u57 Z2926 57)⟩,⟨⟨Z751,Z3945,Z751,Z751⟩,(R u27 Z1539 27),Z2360,(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z188,Z3524,Z188,Z188⟩,⟨Z990,Z4060,Z990,Z990⟩,(R u100 Z1829 100),Z2541⟩,⟨⟨Z431,Z3715,Z431,Z431⟩,(R u56 Z1176 56),(R u71 Z2002 71),(R u53 Z2761 53)⟩,⟨⟨Z616,Z3878,Z616,Z616⟩,(R Z1450 u61 61),Z2261,(R Z3103 u123 123)⟩,⟨⟨Z792,Z3967,Z792,Z792⟩,Z1569,Z2382,Z3331⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3577,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1065 6),Z4096,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1857,(R Z2593 u122 122)⟩,⟨⟨Z469,Z3762,Z469,Z469⟩,(R u57 Z1234 57),(R u57 Z2074 57),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1492,Z2289,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z852,Z3989,Z852,Z852⟩,Z1626,Z2416,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z900 27),Z4018,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1693,(R Z2458 u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3619,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1113 7),Z4145,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1926,(R u100 Z2681 100)⟩,⟨⟨(R Z551 u28 28),Z3826,(R Z551 u28 28),(R Z551 u28 28)⟩,(R u27 Z1339 27),(R (R Z2164 u105 105) u122 122),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1520,Z2339,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z88,Z3498,Z88,Z88⟩,⟨Z951,Z4041,Z951,Z951⟩,Z1744,Z2484⟩,⟨⟨(R u1 Z383 1),Z3670,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1152 71),(R u7 Z1973 7),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z578,Z3860,Z578,Z578⟩,Z1421,Z2242,Z3052⟩,⟨⟨Z760,Z3951,Z760,Z760⟩,Z1544,Z2367,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3546,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1002,Z4079,Z1002,Z1002⟩,(R u100 Z1837 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z440,Z3739,Z440,Z440⟩,Z1191,Z2011,(R u56 Z2766 56)⟩,⟨⟨(R u6 Z641 6),Z3882,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1454 u61 61),Z2265,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z802 1),Z3975,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1586 u91 91),Z2390,Z3339⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3591,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4114,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u53 Z1869 53),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u27 Z480 27),Z3776,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1275,Z2117,(R u56 Z2811 56)⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1497,(R Z2300 u61 61),Z3199⟩,⟨⟨Z860,Z3997,Z860,Z860⟩,Z1636,(R u107 Z2421 107),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z907 27),Z4024,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1710,Z2462⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3635,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),Z4151,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨Z555,Z3830,Z555,Z555⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2169 u122 122),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2343,Z3296⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3509,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z4047,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u100 Z1775 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u65 Z396 65),Z3691,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u7 Z1978 7),Z2753⟩,⟨⟨Z586,Z3864,Z586,Z586⟩,(R Z1425 u91 91),(R u107 Z2253 107),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨Z772,Z3957,Z772,Z772⟩,Z1549,Z2372,Z3320⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3564,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u53 Z1019 53),Z4084,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1847 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z451,Z3750,Z451,Z451⟩,(R Z1215 u120 120),(R u56 Z2025 56),Z2771⟩,⟨⟨(R u6 Z648 6),Z3886,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1483,(R u100 Z2269 100),(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z814,Z3979,Z814,Z814⟩,(R (R Z1609 u28 28) u64 64),(R Z2404 u43 43),Z3353⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3598,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1079,Z4120,Z1079,Z1079⟩,(R (R Z1902 u69 69) u117 117),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u107 Z504 107),Z3783,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1293 u28 28) u58 58),Z2124,(R u56 Z2815 56)⟩,⟨⟨(R u7 Z694 7),Z3912,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1505,(R u125 Z2310 125),Z3231⟩,⟨⟨Z872,Z4001,Z872,Z872⟩,Z1640,Z2435,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476231 ok2476231)
