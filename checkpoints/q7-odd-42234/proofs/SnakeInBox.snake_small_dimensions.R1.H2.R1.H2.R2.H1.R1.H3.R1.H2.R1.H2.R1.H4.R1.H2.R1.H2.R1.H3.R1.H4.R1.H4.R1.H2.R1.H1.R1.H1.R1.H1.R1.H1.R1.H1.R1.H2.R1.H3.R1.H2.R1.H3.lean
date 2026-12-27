import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2471313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114734831) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (lf 279256166205636634) (lf 132505178595529)) (node (node (lf 253959) (lf 141303956185305) (lf 253959) (lf 253959)) (node (lf 3837174995301750308872) (lf 15301640209) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200686117023) (lf 122060489179290)) (node (node (lf 7822122132367603810436) (lf 3244301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (lf 97926681115941660810297348) (lf 468429893160960036)) (node (node (lf 837756402579759250) (lf 3293509) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366442524836) (lf 50033081294923) (lf 132506789388489))) (node (node (node (lf 873787397950718084) (lf 62129856946257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 10200743943) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 1744981)) (node (node (lf 927837191354318982) (lf 16980476092) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 12886147096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421857) (lf 8523604059)) (node (node (lf 711652314142883974) (lf 3227927) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695688745) (lf 17047224446) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172896167501956) (lf 61029808365639)) (node (node (lf 10805813397) (lf 3277149) (lf 10805813397) (lf 10805813397)) (lf 279253416822489110) (lf 1679437) (lf 16040960171))) (node (node (node (lf 1237127) (lf 141303419363537) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 14630469639) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138605) (lf 118761551593620)) (node (node (lf 3422740499) (lf 17249067261) (lf 3422740499) (lf 3422740499)) (node (lf 11745452195) (lf 119858042454056) (lf 11745452195) (lf 11745452195)) (lf 141300197630113) (lf 17248805081)) (node (node (lf 101715631349909) (lf 3227943) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 125358956118106) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1035941177416278150) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (lf 66524279119913) (lf 15906513101) (lf 13429788193594314358828))) (node (node (node (lf 630789) (lf 9445818463007429755056) (lf 630789) (lf 630789)) (node (lf 127005875298467) (lf 11274616849) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705591) (lf 16711885001)) (node (node (lf 46732801155093) (lf 9482770506747171700928) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 136351522422836) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 6778806339)) (node (node (lf 50029859659795) (lf 3277113) (lf 50029859659795) (lf 50029859659795)) (node (lf 33538661834789) (lf 138554572243056) (lf 33538661834789) (lf 33538661834789)) (lf 128106595147913) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 11274616837) (lf 106113677893785) (lf 106113677893785)) (lf 136901614280873) (lf 16040730831) (lf 139104396091565)))) (node (node (node (node (lf 548883) (lf 132507192058063) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 16174948557)) (node (node (lf 647199) (lf 2072701) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 16107044881) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866543) (lf 68725718605909)) (node (node (lf 30238247673875) (lf 3162383) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 131953878499386) (lf 11879702699) (lf 11879702699)) (lf 125907571876035) (lf 130307766132901)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (lf 846777897163456660) (lf 1486237360290619458) (lf 128108474212521))) (node (node (node (lf 303109) (lf 508967238281003088) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 12080021511) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810909) (lf 51132995510293)) (node (node (lf 401425) (lf 8523726942) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 125354526933016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 8523604047)) (node (node (lf 1253401) (lf 3244315) (lf 1253401) (lf 1253401)) (node (lf 11216124826914660876304) (lf 126457259802696) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 5302198343) (lf 495453140528414790)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (lf 105015642742935) (lf 7315497035) (lf 15973843114))) (node (node (node (lf 40134926082057) (lf 132507057856689) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 15435874311) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472861) (lf 6375923735)) (node (node (lf 3025491222364862709779) (lf 141304358904001) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 17248805025)) (node (node (lf 119309428007061) (lf 3195179) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 138553095848026) (lf 3557187619) (lf 3557187619)) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 11511308765289750265880) (lf 5436465223) (lf 16980517101))) (node (node (node (lf 9887797121271134814212) (lf 6577340466) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 12214255633) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216672799) (lf 1117012018828214424)) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906250925) (lf 12886392886) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 13060754226330580041762)) (node (node (lf 10404368998033204142098) (lf 3277117) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286613) (lf 139654889193596) (lf 33538930286613) (lf 33538930286613)) (lf 128107668906181) (lf 66527500509225)) (node (node (lf 7084274890716363292816) (lf 12214255621) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 136902151184537) (lf 14966972615) (lf 1957999)))) (node (node (node (node (lf 1335429) (lf 17114718439) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 16912449541) (lf 29140078370853) (lf 29140078370853)) (lf 104466222637226) (lf 6107603027)) (node (node (lf 1433745) (lf 8389361724) (lf 1433745) (lf 1433745)) (node (lf 101716705222821) (lf 16912449553) (lf 101716705222821) (lf 101716705222821)) (lf 7084410014100092207262) (lf 68725718556749)) (node (node (lf 3691192343) (lf 3293455) (lf 3691192343) (lf 3691192343)) (node (lf 11745452199) (lf 13423345736) (lf 11745452199) (lf 11745452199)) (lf 117111747322053) (lf 129757943210148)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (lf 34638307680295) (lf 120410282221763) (lf 136904835670185))) (node (node (node (lf 1351813) (lf 508966138500743216) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 12482723847) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187757) (lf 414377900465750036)) (node (node (lf 1450129) (lf 69826371108926) (lf 1450129) (lf 1450129)) (node (lf 1342104577880981547) (lf 138548666662936) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 106115557171361) (lf 17114587355)) (node (node (lf 144128933447761928) (lf 3244321) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 106114751783081) (lf 139651399532616) (lf 106114751783081) (lf 106114751783081)) (lf 6912860231) (lf 495452590436827174)) (node (node (lf 2080595991) (lf 3342691) (lf 2080595991) (lf 2080595991)) (lf 1515577) (lf 6241755205) (lf 1941613))) (node (node (node (lf 110512261243017) (lf 141303419314385) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 16643981319) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697964) (lf 6308806678)) (node (node (lf 84672462880915) (lf 141304224751809) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 17248690337)) (node (node (lf 7969822190145161576596) (lf 3178801) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405331) (lf 136354743648356) (lf 3691405331) (lf 3691405331)) (lf 468414498119122952) (lf 62129454243881)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719529) (lf 7449731147) (lf 15906676941))) (node (node (node (lf 1679493) (lf 2089191) (lf 1679493) (lf 1679493)) (node (lf 22542605918217) (lf 1572881) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405495) (lf 52232909905947)) (node (node (lf 99516339626131) (lf 3326211) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 125356540198966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505150531) (lf 59930162520101)) (node (node (lf 120407194837147) (lf 3244351) (lf 120407194837147) (lf 120407194837147)) (lf 252230719546621972) (lf 128107132035209) (lf 128108608659625)) (node (node (lf 3422855203) (lf 1572869) (lf 3422855203) (lf 3422855203)) (lf 9150449853405433594008) (lf 1712209) (lf 69826572574799)))) (node (node (node (node (lf 1597575) (lf 17114718383) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 139271) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 104466155389082) (lf 680003)) (node (node (lf 1695879) (lf 17181941996) (lf 1695879) (lf 1695879)) (node (lf 101716705222793) (lf 92369177608216) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588483047582) (lf 12839492372788972978204)) (node (node (lf 87421443301523) (lf 3227925) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 15436611686) (lf 16040452263) (lf 16040452263)) (lf 7822338331541218279556) (lf 1062977070777794724)) (node (node (lf 6241624093) (lf 3342673) (lf 6241624093) (lf 6241624093)) (lf 279253966913945638) (lf 13893198019) (lf 9150634525732254580904))) (node (node (node (lf 188423) (lf 132507192107185) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 13422362631) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665309) (lf 118761551593620)) (node (node (lf 1812111379) (lf 17114718399) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 102265856147496) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 140202699612367)) (node (node (lf 252219172996677640) (lf 3195173) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 132503030833321) (lf 131955623329876) (lf 132503030833321) (lf 132503030833321)) (lf 127007486189767) (lf 16040911047)) (node (node (lf 6375596055) (lf 3309933) (lf 6375596055) (lf 6375596055)) (lf 31339772715033) (lf 14027432139) (lf 68727060930637))) (node (node (node (lf 237585) (lf 9445818464107210014896) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 17046683655) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808193998979228) (lf 14564368537)) (node (node (lf 46731190509587) (lf 17249018097) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234853) (lf 119858847760436) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 140752388227232)) (node (node (lf 1269787) (lf 3162419) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (lf 110514274869385) (lf 66528037642341)) (node (node (lf 10805829789) (lf 1089553) (lf 10805829789) (lf 10805829789)) (lf 106115288703145) (lf 4058707078566841499718) (lf 139104396091621))) (node (node (node (lf 918828892453732484) (lf 2039929) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786647049) (lf 14227767313) (lf 26940786647049) (lf 26940786647049)) (lf 106115691372719) (lf 423388398255423514)) (node (node (lf 117108525703317) (lf 3227913) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 138550679928886) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 57731139018789)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 6644097059) (lf 14227767301) (lf 6644097059) (lf 6644097059)) (lf 34638710399003) (lf 12396716465226540220432) (lf 13503521126143398363182))))) (node (node (node (node (node (lf 286725) (lf 16175194319) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 279256166205571098) (lf 16174948559)) (node (node (lf 385031) (lf 141303956185273) (lf 385031) (lf 385031)) (node (lf 97318121824421) (lf 15302008932) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309487) (lf 14698496154)) (node (node (lf 7822230218758660702340) (lf 3260685) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 97926681115943859833552900) (lf 486444291670442020)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442524820) (lf 50033081278531) (lf 132506789388457))) (node (node (node (lf 1089541) (lf 62129856946225) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 10201653272) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 51132995625029)) (node (node (lf 1187857) (lf 140754468831420) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 109961363914776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744829) (lf 6376087583)) (node (node (lf 819738705199775878) (lf 3277079) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 62125695672361) (lf 116561655005256) (lf 62125695672361) (lf 62125695672361)) (lf 1630279) (lf 61029808365607)) (node (node (lf 12684894365) (lf 3342685) (lf 12684894365) (lf 12684894365)) (lf 12819308727) (lf 5436448843) (lf 15906463915))) (node (node (node (lf 1368199) (lf 132507191877809) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 14630838362) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138589) (lf 6376022087)) (node (node (lf 5570224147) (lf 141304359002305) (lf 5570224147) (lf 5570224147)) (node (lf 12550791339) (lf 125355600674856) (lf 12550791339) (lf 12550791339)) (lf 7121298999747529801888) (lf 14967054497)) (node (node (lf 119307817394325) (lf 3309863) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497320592) (lf 126458467762266) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1035941177349128326) (lf 1908841)) (node (node (lf 14966595743) (lf 3309935) (lf 14966595743) (lf 14966595743)) (lf 66524279119897) (lf 15906480325) (lf 13429734148748914294828))) (node (node (node (lf 368669) (lf 811091) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 11275477032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705583) (lf 14564270233)) (node (node (lf 46732801187861) (lf 3162371) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 138550545711156) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 6778806307)) (node (node (lf 50031738740763) (lf 3309881) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834773) (lf 139654083887216) (lf 33538661834773) (lf 33538661834773)) (lf 119311039013061) (lf 57731139051561)) (node (node (lf 10805813401) (lf 11275378728) (lf 10805813401) (lf 10805813401)) (lf 136901614280857) (lf 13893198023) (lf 139104127590605)))) (node (node (node (node (lf 548899) (lf 132507192058031) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 16107217008) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559963) (lf 16174948553)) (node (node (lf 647215) (lf 68726792364093) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 16107315312) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866527) (lf 51133398294557)) (node (node (lf 1677910035) (lf 3211535) (lf 1677910035) (lf 1677910035)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 128108474179749)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (lf 1499191) (lf 113813212455107) (lf 136905372803273))) (node (node (node (lf 565253) (lf 508967238281003056) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 11658617006051033448476) (lf 50583239802948)) (node (node (lf 663569) (lf 8523726910) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 126454038577176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744817) (lf 8523603999)) (node (node (lf 13745439023113) (lf 3277083) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526761) (lf 131954818023496) (lf 97318524526761) (lf 97318524526761)) (lf 56630151028807) (lf 495453140528414758)) (node (node (lf 2214846487) (lf 3195235) (lf 2214846487) (lf 2214846487)) (lf 12819292311) (lf 5436448837) (lf 130857723052202))) (node (node (node (lf 79790579942186610048679940) (lf 141303419347153) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 15436144742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971885) (lf 6308905030)) (node (node (lf 10134659219) (lf 17249067201) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 138549740404776) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 17248755921)) (node (node (lf 101715631349897) (lf 3244331) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 139652607492186) (lf 3557187603) (lf 3557187603)) (lf 44535120437257) (lf 57731273498665)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 106115288719541) (lf 6376005711) (lf 16175177933))) (node (node (node (lf 1286289) (lf 2089209) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 12215001142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11732412989545260630046) (lf 1794139)) (node (node (lf 86321931657363) (lf 3227907) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 109963377180726) (lf 12684992677) (lf 12684992677)) (lf 46734143692867) (lf 1876069)) (node (node (lf 10404369013426501156891) (lf 3309885) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538661720085) (lf 128106595131529) (lf 132506789404901)) (node (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (lf 136901614182553) (lf 16040714439) (lf 69826572574823)))) (node (node (node (node (lf 1597573) (lf 16040911055) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 16912523388) (lf 55528357437477) (lf 55528357437477)) (lf 104466222637210) (lf 5704933443)) (node (node (lf 1695889) (lf 68726725247036) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 16912621692) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548590) (lf 68725718556701)) (node (node (lf 3691175955) (lf 3326223) (lf 3691175955) (lf 3691175955)) (node (lf 12819226795) (lf 14228652116) (lf 12819226795) (lf 12819226795)) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 6241394717) (lf 3178833) (lf 6241394717) (lf 6241394717)) (lf 34638307680279) (lf 13758980291) (lf 9150666052579048063176))) (node (node (node (lf 1613957) (lf 132507192107241) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 12483354682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187741) (lf 50583239688212)) (node (node (lf 1712273) (lf 17249067247) (lf 1712273) (lf 1712273)) (node (lf 1342104577746755618) (lf 139648178307096) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 141300197728441) (lf 14967070879)) (node (node (lf 252219172996694036) (lf 3277089) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 132503030849705) (lf 119860995244116) (lf 132503030849705) (lf 132503030849705)) (lf 98531217785703672605851654) (lf 16040927463)) (node (node (lf 4228112411) (lf 3178861) (lf 4228112411) (lf 4228112411)) (lf 31339772813353) (lf 7315497029) (lf 68727060930661))) (node (node (node (lf 6198790635083801870468) (lf 141303419314353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 16644104312) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697948) (lf 51682550005782)) (node (node (lf 1220629) (lf 17249050865) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 12886376500) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 140752388292816)) (node (node (lf 7969822186296669536392) (lf 3211569) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 138553766936676) (lf 3959840803) (lf 3959840803)) (lf 468418346611163144) (lf 66527500755017)) (node (node (lf 1318945) (lf 1106053) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 6375989319) (lf 15906676909))) (node (node (node (lf 1417373) (lf 2089143) (lf 1417373) (lf 1417373)) (node (lf 26940786663433) (lf 1573009) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405487) (lf 423388948615282762)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 55531042021443) (lf 55531981545509)) (node (node (lf 102814874558611) (lf 3277119) (lf 102814874558611) (lf 102814874558611)) (lf 270245118056103956) (lf 8560262142083443769540) (lf 136905372803303)) (node (node (lf 6644080675) (lf 1572997) (lf 6644080675) (lf 6644080675)) (lf 9150418326558640242840) (lf 62127843434569) (lf 69826572574767)))) (node (node (node (node (lf 1335443) (lf 9372026984762097385646) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1187847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1548349) (lf 679955)) (node (node (lf 1433759) (lf 140754468831420) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 98966247473176) (lf 128105521225897) (lf 128105521225897)) (lf 9371806279240076607646) (lf 12839492372788570325020)) (node (node (lf 100615582834835) (lf 3277077) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 16107700336) (lf 16040583343) (lf 16040583343)) (lf 8412634141899923931268) (lf 1892455)) (node (node (lf 10805813403) (lf 3178845) (lf 10805813403) (lf 10805813403)) (lf 279253966913945622) (lf 14698537163) (lf 9150666052579047833768))) (node (node (node (lf 319495) (lf 141303419363561) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 13422878792) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 14497259668)) (node (node (lf 3422724115) (lf 17114587327) (lf 3422724115) (lf 3422724115)) (node (lf 11611234467) (lf 12886278184) (lf 11611234467) (lf 11611234467)) (lf 106115288670369) (lf 140202699612319)) (node (node (lf 88520954929301) (lf 3227941) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 136353669906516) (lf 132504104607917) (lf 132504104607917)) (lf 127007486173379) (lf 16040911015)) (node (node (lf 6375858207) (lf 3342701) (lf 6375858207) (lf 6375858207)) (lf 66524279136297) (lf 13758980293) (lf 68727060930605))) (node (node (node (lf 368657) (lf 8892402629997261095088) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 17046757502) (lf 127005875314855) (lf 127005875314855)) (lf 1564735) (lf 136903762026697)) (node (node (lf 46732801122323) (lf 141303956250817) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 125356405981236) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 1153043564894748832)) (node (node (lf 32437539397651) (lf 3309875) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538930286643) (lf 138553901154406) (lf 33538930286643) (lf 33538930286643)) (lf 119311039013063) (lf 62129454227529)) (node (node (lf 106113677910169) (lf 1187973) (lf 106113677910169) (lf 106113677910169)) (lf 106115288703129) (lf 14027448523) (lf 132507057823949))) (node (node (node (lf 253969) (lf 17249018089) (lf 253969) (lf 253969)) (node (lf 3837174995301750325284) (lf 14228267092) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691372703) (lf 122610245001371)) (node (node (lf 117110136316053) (lf 3326217) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 139650191573046) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 3422904355) (lf 14228168788) (lf 3422904355) (lf 3422904355)) (lf 33539064487963) (lf 114912858317001) (lf 13503584177088541343790))))) (node (node (node (node (node (lf 286727) (lf 16175194287) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 270248416591036442) (lf 14027432137)) (node (node (lf 647175) (lf 136904835801273) (lf 647175) (lf 647175)) (node (lf 101716168335525) (lf 15435874321) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 7822230220957683957892) (lf 3293453) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 486445941139210276)) (node (node (lf 981886983952621714) (lf 3211591) (lf 981886983952621714) (lf 981886983952621714)) (lf 101167217803412) (lf 1486230763086635074) (lf 136904835899593))) (node (node (node (lf 73733) (lf 62129856716849) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 11274616839) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 51132995624981)) (node (node (lf 139273) (lf 2089087) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 116558433779736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 69825364451407)) (node (node (lf 819742003801809030) (lf 3162395) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11215841098488869093392) (lf 119860189937736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 4899528771) (lf 56631493189671)) (node (node (lf 12684861589) (lf 3162463) (lf 12684861589) (lf 12684861589)) (lf 12416639143) (lf 5167996997) (lf 16040681643))) (node (node (node (lf 1630343) (lf 141303419347177) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 15301640199) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472885) (lf 6376022039)) (node (node (lf 3422773267) (lf 141304358969537) (lf 3422773267) (lf 3422773267)) (node (lf 12550758563) (lf 126455112319016) (lf 12550758563) (lf 12550758563)) (lf 9445602264933595545776) (lf 17248805073)) (node (node (lf 101715094446217) (lf 3326247) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691421747) (lf 131956025983066) (lf 3691421747) (lf 3691421747)) (lf 1646665) (lf 62129454243941)) (node (node (lf 10671579287) (lf 3342703) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 1062963875027697860) (lf 13429788193594314162220))) (node (node (node (lf 630813) (lf 811059) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 12080021521) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705567) (lf 16711884953)) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 139650057355316) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 6913024067)) (node (node (lf 50031738707987) (lf 3178813) (lf 50031738707987) (lf 50031738707987)) (node (lf 29140480991253) (lf 138555109113976) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035269) (lf 66528037642313)) (node (node (lf 12953329821) (lf 12080021509) (lf 12953329821) (lf 12953329821)) (lf 106115288604825) (lf 14966972619) (lf 139104127590573)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203907735759) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 16643981317) (lf 55528088969251) (lf 55528088969251)) (lf 103916399583387) (lf 8855378520966094717072)) (node (node (lf 9961593105864873607174) (lf 8389492828) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 16643981329) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833775) (lf 68725718605901)) (node (node (lf 30238650343447) (lf 3244303) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 138550948364346) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (lf 34638441930791) (lf 120410416455883) (lf 136905372803241))) (node (node (node (lf 1122437) (lf 508967238280806448) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 12214255623) (lf 125905692598437) (lf 125905692598437)) (lf 11658900734477227884572) (lf 50583239802900)) (node (node (lf 1187977) (lf 8523595838) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (lf 141300197744801) (lf 12913288357382577569822)) (node (node (lf 31337759301653) (lf 3178785) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751783085) (lf 136352864600136) (lf 106114751783085) (lf 106114751783085)) (lf 6912811079) (lf 468430992672604198)) (node (node (lf 4228128799) (lf 3228003) (lf 4228128799) (lf 4228128799)) (lf 12282290327) (lf 6241787981) (lf 15839346858))) (node (node (node (lf 79791760533807327459983364) (lf 141303419347121) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 16107044871) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971869) (lf 6308904982)) (node (node (lf 10403094675) (lf 141304224751857) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 139649252048936) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 14564335777)) (node (node (lf 6789122479188201341064) (lf 3260715) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (lf 468418346611163204) (lf 66528037642343)) (node (node (lf 14966579351) (lf 57349) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 7449747535) (lf 16175177901))) (node (node (node (lf 1417361) (lf 2040039) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 12482723857) (lf 1384489) (lf 1384489)) (lf 11732696719070832541726) (lf 52233044189211)) (node (node (lf 99516071190675) (lf 3260675) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 116560447045686) (lf 15906218149) (lf 15906218149)) (lf 55530236715075) (lf 57731139264549)) (node (node (lf 87421711769747) (lf 3162431) (lf 87421711769747) (lf 87421711769747)) (lf 270246767524986916) (lf 128107668971721) (lf 136904835916005)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 7084382990303170461848) (lf 16040845519) (lf 62129856897103)))) (node (node (node (node (lf 1204359) (lf 16040911023) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 17046683653) (lf 55528894308389) (lf 55528894308389)) (lf 855787295844155546) (lf 5704933395)) (node (node (lf 1302663) (lf 68726725247036) (lf 1302663) (lf 1302663)) (node (lf 101716168319113) (lf 17046683665) (lf 101716168319113) (lf 101716168319113)) (lf 9371810785588751548574) (lf 12839352759550854397980)) (node (node (lf 3691241495) (lf 3178773) (lf 3691241495) (lf 3691241495)) (node (lf 16040452267) (lf 14631305306) (lf 16040452267) (lf 16040452267)) (lf 125908377215173) (lf 127558718357668)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (lf 30239992635415) (lf 14698520779) (lf 9150666052579048063144))) (node (node (node (lf 1105927) (lf 141303419363565) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1572871) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472891) (lf 119311307415701)) (node (node (lf 1204243) (lf 17249067231) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 98967321215016) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 17114587343)) (node (node (lf 252215324504653832) (lf 3326241) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 132504104607919) (lf 125358553464916) (lf 132504104607919) (lf 132504104607919)) (lf 113812943986883) (lf 15638257863)) (node (node (lf 6375596059) (lf 3195245) (lf 6375596059) (lf 6375596059)) (lf 31339772813337) (lf 7315628109) (lf 62129722662989))) (node (node (node (lf 7379382255801213173892) (lf 132506789224625) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 16912449543) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401632412) (lf 14564368585)) (node (node (lf 29138736029715) (lf 141304224686273) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 109963242962996) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 122060287901856)) (node (node (lf 7969822190145161576584) (lf 3244337) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 139653278580836) (lf 3959840787) (lf 3959840787)) (lf 468418346611146760) (lf 66527500754985)) (node (node (lf 1297054836638056464) (lf 139269) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 136902151184567) (lf 7449731143) (lf 16980484301))) (node (node (node (lf 1679517) (lf 1892535) (lf 1679517) (lf 1679517)) (node (lf 31338833174537) (lf 13422362641) (lf 31338833174537) (lf 31338833174537)) (lf 106115691405471) (lf 423388948615282714)) (node (node (lf 117110136283283) (lf 3178761) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 131953610063926) (lf 3288719403) (lf 3288719403)) (lf 46734412161093) (lf 59930430971973)) (node (node (lf 120407060603027) (lf 3309887) (lf 120407060603027) (lf 120407060603027)) (lf 270246767524872212) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 2886000675) (lf 13422362629) (lf 2886000675) (lf 2886000675)) (lf 9150449853405433495704) (lf 62127843418185) (lf 69826438291535)))) (node (node (node (node (lf 1597587) (lf 1974385) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1105937) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 33539064504365) (lf 6107586627)) (node (node (lf 1695903) (lf 17181941948) (lf 1695903) (lf 1695903)) (node (lf 128104984289417) (lf 100065759117336) (lf 128104984289417) (lf 128104984289417)) (lf 106115691421881) (lf 1826911)) (node (node (lf 100615985504407) (lf 3162391) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 16644571256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670170696942895236) (lf 57731273482279)) (node (node (lf 10537361557) (lf 3195229) (lf 10537361557) (lf 10537361557)) (lf 252231819058266134) (lf 14698504387) (lf 9150666052578913616040))) (node (node (node (lf 581639) (lf 132507192074449) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 14227767303) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 118761551593620)) (node (node (lf 5570207763) (lf 140203773386943) (lf 5570207763) (lf 5570207763)) (node (lf 12550774955) (lf 109962437656616) (lf 12550774955) (lf 12550774955)) (lf 141300197695665) (lf 1144036915530023070)) (node (node (lf 119307280507029) (lf 3309861) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607913) (lf 138552693194836) (lf 132504104607913) (lf 132504104607913)) (lf 927851487757353094) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3162479) (lf 10805829787) (lf 10805829787)) (lf 66524279136281) (lf 15906480331) (lf 68726792429645))) (node (node (node (lf 630801) (lf 9445818464107209818288) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 10200743953) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148527) (lf 119311307448473)) (node (node (lf 29139004497941) (lf 17249018049) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 140751985574048)) (node (node (lf 50031738724379) (lf 3211577) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 139653412798566) (lf 31339638579237) (lf 31339638579237)) (lf 114912455614601) (lf 62129454227497)) (node (node (lf 10805829785) (lf 10200743941) (lf 10805829785) (lf 10805829785)) (lf 136902151184565) (lf 14027448519) (lf 132507057823917))) (node (node (node (lf 385041) (lf 16712016089) (lf 385041) (lf 385041)) (node (lf 3837174991453258285064) (lf 14630469649) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200686117047) (lf 14899962058)) (node (node (lf 117110136348821) (lf 3178765) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 12886425658) (lf 4228243499) (lf 4228243499)) (lf 97926090784102505085681668) (lf 486445941139456068)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 6644129827) (lf 14630469637) (lf 6644129827) (lf 6644129827)) (lf 34638576115739) (lf 14027448525) (lf 13503584176538181550126))))) (node (node (node (node (node (lf 286739) (lf 140203907735783) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 15436128358) (lf 93469629776035) (lf 93469629776035)) (lf 279255615845777434) (lf 132505178579145)) (node (node (lf 385055) (lf 1153058409375531192) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 15436226662) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866551) (lf 51133398294605)) (node (node (lf 1237015) (lf 3326221) (lf 1237015) (lf 1237015)) (node (lf 4058562945784431853606) (lf 126456320278586) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 117111478853827) (lf 130307766132933)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (lf 103366241058964) (lf 1486237360290627659) (lf 136904835899561))) (node (node (node (lf 172037) (lf 62129722499121) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810925) (lf 46734814781461)) (node (node (lf 270353) (lf 69826438225983) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 119856968712216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 69825364451359)) (node (node (lf 819742003734659206) (lf 3195163) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11216124826914795126800) (lf 125357748158536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 56629748359235) (lf 61029808136231)) (node (node (lf 846764701413228692) (lf 3318163) (lf 846764701413228692) (lf 846764701413228692)) (lf 12416639127) (lf 6241755211) (lf 15973843146))) (node (node (node (lf 1122313) (lf 132507057856721) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 15301927012) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472877) (lf 5570617367)) (node (node (lf 5570256915) (lf 17249067249) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 131952670539816) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545760) (lf 14966988961)) (node (node (lf 119307280490633) (lf 3162411) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 136354072559706) (lf 3959857203) (lf 3959857203)) (lf 44535120453701) (lf 66527500755045)) (node (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (lf 11511025036863824265240) (lf 1695823) (lf 16175177957))) (node (node (node (lf 630829) (lf 679987) (lf 630829) (lf 630829)) (node (lf 8486322021408760414342) (lf 12080783412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216672815) (lf 136903761928345)) (node (node (lf 83418980732527781374738436) (lf 3195139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 102266795671606) (lf 12685025453) (lf 12685025453)) (lf 111063963566275) (lf 6913024035)) (node (node (lf 10404224882845128286226) (lf 3195197) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 139654620758136) (lf 33538930286629) (lf 33538930286629)) (lf 114912455598217) (lf 66528037642281)) (node (node (lf 12953329817) (lf 12080685108) (lf 12953329817) (lf 12953329817)) (lf 136902151184553) (lf 16040714443) (lf 9298240007367613317292)))) (node (node (node (node (lf 1204357) (lf 140203907735727) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 16644087928) (lf 55528894275619) (lf 55528894275619)) (lf 105015911211163) (lf 696403)) (node (node (lf 1302673) (lf 8389492796) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 16644186232) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833759) (lf 68725718605853)) (node (node (lf 2080579607) (lf 3260687) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 139650460008506) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 129757943210180)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (lf 34638441930775) (lf 13893214411) (lf 132506789159081))) (node (node (node (lf 1220741) (lf 508967238012370992) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 12214919222) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187765) (lf 46734747664404)) (node (node (lf 1319057) (lf 69826371108926) (lf 1319057) (lf 1319057)) (node (lf 1342097980676988962) (lf 136349643374616) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115557171377) (lf 14967070927)) (node (node (lf 31337759301641) (lf 3211553) (lf 31337759301641) (lf 31337759301641)) (node (lf 132503030849709) (lf 138551887888456) (lf 132503030849709) (lf 132503030849709)) (lf 6912794691) (lf 495453140528185382)) (node (node (lf 6375612447) (lf 3309923) (lf 6375612447) (lf 6375612447)) (lf 855785096552431766) (lf 7315529805) (lf 15973564586))) (node (node (node (lf 79791760605864921497911300) (lf 132507057660081) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 16107233392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7084401006900703232156) (lf 5503500310)) (node (node (lf 10403111059) (lf 17249050873) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 100067638165556) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 17248755873)) (node (node (lf 7969714099905612644488) (lf 3309867) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405347) (lf 131956697071716) (lf 3691405347) (lf 3691405347)) (lf 360328107062231048) (lf 62129454243913)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 6375989323) (lf 16980484325))) (node (node (node (lf 1679505) (lf 2039991) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 12483436602) (lf 26940786663461) (lf 26940786663461)) (lf 11732696719070832476190) (lf 51133398278171)) (node (node (lf 117108257235091) (lf 3293443) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 119858981978166) (lf 15906349229) (lf 15906349229)) (lf 46734412128323) (lf 59930162520133)) (node (node (lf 102815008792731) (lf 3211583) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524986900) (lf 119311039013001) (lf 128108608659657)) (node (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 9150449853405433594024) (lf 8781650092566125297862) (lf 62129856897071)))) (node (node (node (node (lf 1335431) (lf 17114718415) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 17046741118) (lf 55528894341157) (lf 55528894341157)) (lf 103366643761306) (lf 745555)) (node (node (lf 1433735) (lf 141304224653501) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 17046839422) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751483038) (lf 12839492372788973043740)) (node (node (lf 84022336846697872777953286) (lf 3195157) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 15302393956) (lf 12819226791) (lf 12819226791)) (lf 125908377247941) (lf 129757741613220)) (node (node (lf 6241361941) (lf 3293521) (lf 6241361941) (lf 6241361941)) (lf 34638307581975) (lf 120410416439491) (lf 8855486620552901755048))) (node (node (node (lf 73735) (lf 132507192107217) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 1572999) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 14497259716)) (node (node (lf 1543675923) (lf 141304358887647) (lf 1543675923) (lf 1543675923)) (node (lf 11745468587) (lf 100066832859176) (lf 11745468587) (lf 11745468587)) (lf 141300197728433) (lf 17114587295)) (node (node (lf 252219172996694024) (lf 3178789) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 106114751766697) (lf 126458065109076) (lf 106114751766697) (lf 106114751766697)) (lf 127007083520195) (lf 15638257831)) (node (node (lf 4228112407) (lf 3244397) (lf 4228112407) (lf 4228112407)) (lf 66524279136309) (lf 3984911095072614334532) (lf 62129722662957))) (node (node (node (lf 7379454313395251101828) (lf 9445818464107210014928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 16912539772) (lf 100617059377319) (lf 100617059377319)) (lf 9298010295745849426076) (lf 16711885013)) (node (node (lf 46730922074131) (lf 17249050817) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 116560312827956) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 140752388292768)) (node (node (lf 7969822190145161560200) (lf 3309873) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 92484965266054652776169490) (lf 131956831289446) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 114912455614661) (lf 57731273269289)) (node (node (lf 106113677910173) (lf 1187845) (lf 106113677910173) (lf 106113677910173)) (lf 101717107875993) (lf 7449862223) (lf 16980484269))) (node (node (node (lf 1679533) (lf 139654621610166) (lf 1679533) (lf 1679533)) (node (lf 31339370061861) (lf 13422960712) (lf 31339370061861) (lf 31339370061861)) (lf 140200686117051) (lf 414381199000682522)) (node (node (lf 99516339658901) (lf 3211529) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 136351656640566) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 59930430971941)) (node (node (lf 120409073885339) (lf 3350935) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447589) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 3422871587) (lf 13422862408) (lf 3422871587) (lf 3422871587)) (lf 1531963) (lf 12396576851988690042896) (lf 69826438291503)))) (node (node (node (node (lf 1597603) (lf 62129856946281) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 1187975) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 6107586579)) (node (node (lf 1695919) (lf 140754468831420) (lf 1695919) (lf 1695919)) (node (lf 128105521160329) (lf 102264782405656) (lf 128105521160329) (lf 128105521160329)) (lf 106115691421873) (lf 6376087631)) (node (node (lf 100615985488019) (lf 3211543) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 16913006716) (lf 1450033) (lf 1450033)) (lf 8412670172895966150788) (lf 61029942616103)) (node (node (lf 12684861595) (lf 3244381) (lf 12684861595) (lf 12684861595)) (lf 279253966913847318) (lf 981897982156300482) (lf 16040960203))) (node (node (node (lf 1122439) (lf 132507192074417) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 14228185172) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 14295793812)) (node (node (lf 1812127763) (lf 1153061708313116862) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 116559507521576) (lf 102816082649251) (lf 102816082649251)) (lf 141300197695649) (lf 14967054545)) (node (node (lf 119307817394327) (lf 3211559) (lf 119307817394327) (lf 119307817394327)) (node (lf 7084346957107568115856) (lf 139652204838996) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1035937878814244998) (lf 15503777959)) (node (node (lf 10805829783) (lf 3244399) (lf 10805829783) (lf 10805829783)) (lf 31339638497305) (lf 14027432133) (lf 68726792429613))) (node (node (node (lf 237573) (lf 9445818464106941382832) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 10201735192) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148511) (lf 136903762026649)) (node (node (lf 46731190542357) (lf 17248952513) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 131953475846196) (lf 11611234469) (lf 11611234469)) (lf 3615931174303144902723) (lf 6913040483)) (node (node (lf 32437673615379) (lf 3227961) (lf 32437673615379) (lf 32437673615379)) (node (lf 31339638579221) (lf 136355548954736) (lf 31339638579221) (lf 31339638579221)) (lf 128107668906183) (lf 66527500738633)) (node (node (lf 12953329823) (lf 10201636888) (lf 12953329823) (lf 12953329823)) (lf 101716973658265) (lf 14966989007) (lf 139104396091597))) (node (node (node (lf 647185) (lf 16712016057) (lf 647185) (lf 647185)) (node (lf 3837174995301750325256) (lf 14630920282) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200686117039) (lf 14899962010)) (node (node (lf 6641530511650192507012) (lf 3195149) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 109963645616186) (lf 7449468971) (lf 7449468971)) (lf 97926681079912863791333380) (lf 486445941139456036)) (node (node (lf 120409073868947) (lf 3260741) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 1663051) (lf 136905372803301)) (node (node (lf 3615787041520735256611) (lf 14630821978) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279256166205636650) (lf 14027448521) (lf 16175194343))))))
set_option maxRecDepth 524288 in
private def p2471313 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec444d4d1781a6344268ac0f5070d344e1f780fb07e93446274863c9a1f08545f14d0d842a1c02685c7e9115134263d886fc97e72fcc0464d078fd622a2682c0e106e1340e122872a9a0308541b64cff8fd21e9a67ec7c911352fbe05880af17dd33ee3078cb099f3055452f4cf794be2ee44398a6a99eb116c4564cf388362242678c21506e933be34e8ced820e33ae307864c99d31ac436c4ce78c1e18aa672c3d514d5338e2228a7299c3106c4504cdf8c1e18b265cc0b1015a0ec41de8cb899bb044452f4cdb8a5a1cb266cc45b08c2132421a8a6e99af0f2c2664cd589ee1bf2669c4ed0a4a1542668c61911c9333e4698898999b13a431f4ccb8f6222825dac2450e59239e4e588e691d323a42798bb497472e8c0464cc98222193a663c111073933161a2839a998703741b74cc181c230925cdc52317361bf265fc69d0cfd32f647e806899771a7436c46f98df218ba65cc2a904b629aa65bc60f195d32d63af8caa97032e0447f4b9b89d215da472c8e5173532ce22d841b099132c6296864a995f03843164cad81c20dba655c4f90df932a604687f91222269c4e1498b9392262a229c4e30b76147a228c45300e611423f0c8d50fc1329e3ef889898ab182462a4ca587a2096c1544c0d88923032651c5c10b7e1c3a64fcc9f19431f8c44c4c9f983e226264ec1e50dad326e5e6859e992f202c42f47e591321f8c3f28c9699331c5450147e191321f843ef8c9780f2112444e4c95877e324e024813899231d243a58abc991f0f940f38154991b198c36d4c8b888a0e0a644c0fb0cb20542643c33d098931c6430830f10ad314e3d8870e98a3138431b4c178a2a1902609cc6b13d12de66388a0480bf3144506811113d2017c1e283c313c227944f883b110ea28145bc841b182d017e62989e50222043c4f48875140a21cc50a805f13aa00a4013802506e22ffc09c886503aa24b4472890912da304c2358301060a1cc432488a8990b02342358c59921e27044b94c5398a2044408789f113d20f2c43a8a0510e628545068107004e0094614813913f2314c6428a0911be074c4f883cb00be27540ea892d11ca2424609845b18b2132c19e89e0990b041c3f58c0b1152116c32483af04761cba641c22f0f061c424b3c9cb12cd2e965d2899c99031f2444c4c7f8a5a1ca263ec029004e31aa63dc22f0f0631e63e38710987b172c61e4c7787b230aa60ac3d9182926964e489a498eb0cc42614c73885e0e0260bc381182e08bc638cc031401244e1ec833d098523ce04688f3122531be210840098db05fc3424c6b868a0dc2634c43b1141319e0bf841898cb1f6c03c4c63888a227262fc7f511512de61d88b7918bd3186222838098bf275c0118c2913f2300c500822f070211042218079088a145c5088c5d8e2e316e3d8888e96f31d4c61489f516f227e262cc029004a0f2c1d78875047628143aa827c98af14543874c558fb6218261dc7df1875314e3a98b7913e931460888c4f90de27a2626c7eb18971b7c3944c498a5a311e36f872c988b30a44fc4c438dbe1fac3a2872a890f121c2094c178e8e305a620c317014130fe2918728987b17344544c3b8fc201e25bcc7430e8e1d545008b7913c130e62888636924b27244924c37839e126261ac8ad0bae22aa619c08d02d2242c493c9cb124d30c63d9874517c530be32585d5115130b63f888a898570cf42654c298056009c6124c27901a180c42e4c258c1e18ba611c59b0d0930862858636983f1f9403c4c1d8d3a22a25f6c02b004e2fb260dc69d1159306623b8b8a982727544e688ad1156175c6094c179812280260ac33d0999304e3fb808c98230f9c607c33d05513036223807898171fac4554c038dbe300a604c22f0701301e2848020980b1ecc5004c03805600a43804c01938e25025ffc34717fb00a4013837097f71e045fcc5150af92fde3e7889a97eb14c432585d70e512fce4868987938e261a5f8c6170d3e14c43254bef87962faa5f6c6110c5d2fae22284cc929b27044a64be9868e10841b64be7868a0ecc1b84be589f21c025f1c6df0dfd2f863dc87bb00d12f7e220807897bb1c5438885c30fba01e25edc7150e22170c28c4bd9858a1eba5ebc7ff0f5d2f560bb817f02fa2f5401082b9057e01e42c680a097ab05dc0be85910b2e01e415a80a097a71674162802097a316f41718078979f16f43414bcd8b7a22625e5c11502262e125e4c0d30c592f1e1048716978b104c0e7867e978705fc33f4bc188ea104a5dfc11107352ef627c862a977709141cc4bb9822219325dbc6bb0d7202825dac8e700192ece06d862c97631c5c387878704652e56006821717292ebe2448418975b10fc5c74bab8f521ebc17785bd00f12ea618b8206974f206440b80a0974b272c4974ba392162e860348b9f91d223fa5cec8e501b62e6e471800c973316743d64b97801a2e5603488e3139223f25c9c7590dfd2e4648489c913252e3e3eb87d500f12e362cd86b90cf92e2e2178412971311844554b878b2e139a5c2c24704922e0e006808d11ce272c4854b8191d22dfe485808c96fb138c3d34b7b87ae05525bcc515045e1c525bbcadd0e9a2b7a5bacb370e9a2ce25b9cae916e30edc5694b6f96da2d445ac874516bd2db65b68b4d0e9a2d3a5b6c7470eb22d5a5b5c02f019a06740c0808f00f1) (ReplayFast.packedGroup 6 0x20ac41787b91c2d38c62e688309c5f384439381bb0ca138b610284109c0f381c0104e2b80a2199c0aa4e2582222a926ffc04700a22a9408883bd026d35de1d68a3f1c4a37fc1d68789147e29ec4fd8d771c5310cc2188e2780f2144c3e8870e9c4b0eb451f8dff166a37d451f83ad1c4a2cf44fd87b31c4e04940df8df10985389e028866303ce055c2618ded819637b2712c4351aef130c6bb81bf024d37fe25b8d771bfe049a711c7b3167938864658b3e9c3f08ec1ce4e1d8d92130a70dc89b1679386612386e70e55384e53d89fb083610d4219843106da384c59e4e17967e29e451e88a9115630f42fb81bb08ce2e42389c5130e25385630286d49c2701e41048513111e1ec43894e118fda1fbc62cc08d18b211ba707c7eb1bd62cf421a84c51a330c7c68c882a9c1b165433e4b9197220232705c8d71679382616284109c0f03342094e05867a2ce2701c41b1c0308241b64dff838a104a6fcc5090e1d378620d84b71bc137ae3d9882b111e0c7c20d84c49bc30db410482a297ab2f5433e4dd58dbe1bfc415872b04120c7c636c23b05410eb653d89fb07a221d44378b3716760eb43a18b750e8e1d4c6ea833d166a37845914c078c1607946ef43ad87a20eb41d7823b10e62cfc43a8b37180e2cd46368b230a5a1cbc3f487eb16721f1c19e87831bbb237c42c4c6d980e2cd41e883ad075e094c12b8873167e21d459b878918da1fa43f58b39067a3792636c3af047628fc53d872b11521cbc34e86a10a462ccc63680a103be05f40e84c6d947e27ec6f5859b18da00826e2c05103ce198c0aa4c0787a20eb41d7823b10ea2cdc36f8c0719b62c8a603c875166e1b7c1e883ad075e08ec4398b3f1b8a1cac59c87e917a70cf43c78de4875b0f444378b3b10ea2cdc08383ad17a61d0c5ba87470ea6375419e8b351646074c1548ddd00a2011c56b8aa5078604da5e9c3d114f627ec6038df917a62ce419e87831bef132c26281a30862315403c4bd3820e21cc59f8875166e1fac5e98df7164637ee2968de69bf3301c1d6810707a221bc43a8b37147e29ec4fd8b351bf22ce419e84cb098a06fc0d1842f086201e46fd8b231b7a1a743048dfd83ce19a43694dfb8f1e0aa41518051046e006c0904df990ea2cdc36f8873167e1fac5e98df718fe2c8a5e9c7eb147e27ec454869d0d422f4c5994df7980e0f444fd811b00a2079c33184c71bda055a603cc071beb237c59c4df38336104a603c3ad020e0f444398b3f10ea2cdc51f89fb0fd637cc59a88a90d3a1a845998de70a4614b45918c0717a72f4c51f8a7b1be9301e3318c069beb048406784190d0a0b0c2cd80a0980f1e2408d8051054e15e41118c069bcf379c3944df390e62cfc43a8b370fd60f4436f88a911ae313459e86430f6621a437f888f04120d846398ad69be3106c4474def8f66223a6f6c42f086604126f5c6df166a14242cc84e69bd3185c5994de790c6193a6f2c8df0c16217a6f1ca7b13f6132c26188d5083610cc2188b3d111e01e43d8860710b537860f288df0c16377e63288609bbb0f446edc42f18112f4e0be811f08322f4c3424dd98b1e166403c80210866375e0b984129bab2cdc53d89fb0e862dd43a387550ea62cd455f8b23067a130c219843118ca01e46e9c5130e1d374620c8411033e2eaa6e7c3b1076e2b5c6e6c42f0985372e3d888309b931ec43d44c658fba31926e3c6ff0e0a1b8427e4dc58dbe1fac3954dc3869a11842004dc197122ba26dfc89d092b19fc33e82ef033e2f3403c4493892a026c2494dbd8a5a19426ddc1110ca136e62348db78d5622b26dac297052a15f26d9c5c90c9536c603a8077089d36be3a3872c9b5b0e141c081a502012f6e5ed8dab80661c526d4c6df1955369e27c8b249b4b088c3884c41808631026d1c333101e217a6d0c02f006618f26cfca37014136761a3834515cd366e0cf86829b3327244844d97805e00cc31f49bd939226f26cac08d022e243c4e089229b270d1c1b64d9189f2153269fc0b3015a148c2968d3e9b1f1d1437e4d8d8c92154a5f3c21517cd343636f874b1a19362e05980b10f621ffc42e4d89996622aa6c3c22f0541361607086329b071b7c3d98caa9b031fa43d44d7f89f218ca6bec3e5098535ee6b48a869af3130c22d88aa9aef033c2094d379a6e0dc2672c0b3015a287c049857b0afa141c2a14cd9816202bc22d8cd919ca132a66cc0b1015e33626bac3451ae7185c6b8c6df10d135be2cf87a69adb053c52f4d6b8ffe216a6b4c7eb0e5135866b08a8a9acf012413e4d658fd222aa6b1ca8f11ba29ca6b0c8df14e52fe605980ad17f1357e46b8a729abb1dbc62b4d5b8f02315a6acc22f1aaf1dc438a4ce399c6299a5f5c0b1015e0f745f54d558f0221826a9c3970e5d3546486808c9a9f200445f4d4d8222352e296864e9a931dac3874bef877a0f0c5398a6b17de299a6a3c107029935163c18a629a8713642c24d418c2e193265cc3c51972298a69fc57514ed34f64658a729a770b1420c4d398f661bf269bc21514c534d608386509a67185c5dc4d318f621c42695cd2b14c534be21088909a5b041c3264d2b994a2a1a692c0b301623492694c2450739349e3ba8781150e1b7c5414d259002217a691c7b311192ed636f8bb49a43206c3d34d1f81f6055a68ec7b11119346e1f28a729a33)) (q (ReplayFast.packedGroup 6 0x399e11682bd05e124361d68aed0ef62cec1368a7913f228f44658b3f121a235c59e8db9115622a423386a9011a242c48489cb139223fc4a88e670f662f8459a8ddb15ae39ae1a283b717ab10a472e8890921b0eb4576877b1676250459188cb167e2f5453c89f9147a29ec4fd87e90fe61fc446b8b3d1b72023448589cb11fe2674486831f066e39ac3d887b317c21e9c59a81871bb601e456b85bb068a0edc2148e6d9c021c62735ca7913f2223c418888d033217d434a80690d42185c16b84270c962b5c2a38ddb0e0a2cd2486ca790fe228f43f983ad15da1dec59d89411b72023448589cb11fe1fac4fc890d03ce130c6e7841b085e223c4488ad717c20d1472ec19706dd24361368a3f14f228f453d89fb154a015408883bd0552243411d8e539772219c1ce4e0b9ca602825eacbd51c15394e72e841297ab232c59f877b075a28fc53d89fb10ee1c6c3b88b350f66223c20d84130822394c454869d0d422f52729c77b16761ecc1d68aed12822c8c447888d0332106c6dc826d14f227e451e87f30fe20234485890f1396270447f893303aa398455281e709860c7c149883118e617d456b842700d124163dd889106da0dbc10d8197127a24145f04b9f911e20a47298429084e17d45cf4e6980d224164d389049ccf223c41582d3064939963508e638c2e192a730c111077a04dc48686510c9a152472fc8630df939760bc80209cab1ec438b477b94f627ec1f388dd0ef621ac59f8e5516720cf426284cb086610c403c833d07ce221c72c87e911521a743508b330d9a19f42de88609cb71b344304e5990b2170442f4e579bb62b5a72aca7910d62cfc4fd8a7b07ce237462c8b3d10da2cdc3f583ad15da1dec4a08b230a5a22a43548a3d1156119c6dc808d121227244a8890b139623fc3508b330d3a09b44fc8c4d166a376c56b8e530f622f843888187045a383403c4e539056223c21383249ca313a42a6477b92822c8c3c3877b0f1a2cd459b8b390a5a21ac6268b3e9c831fac4368b369c2f0d1408883b50739316621a889c97ab2f54599494192820f9455283d915ae0eb457683451c2e09b42a283b118b22cfc088839b073a08ec51e89f914f2119c2348e4b1c8222a2725c6a9011a243c48489c1139224cc47a804f026a04dc06e81d49c83392c7208b369c9f07942644e4d8dbe2cd2725c7e90fd62f4c59c4c59868a0fdc53c89f9147a22947148111073a0e6c1808871166e38646f385310a5e392c0d68c589c9704dc099804f01aa23dc473c8e7001926064d389809c531fa445f88710d3a2cdc088839d0e4e194270bc3ad15da25041ec8ad7068a0f9c1f28aa5076215141fb826d14f228f4088839d07360c044658b3f08d238bc45486a911be235c0468b39167a242471489c90f761ee44a88e17064a20ba724c0d5019138a659e88291c522232723c2c3063939160b784129c5f08ec7178b3f10ee39063be8e3a9c5f29e451e88a5119221c459c8e2f166d38f61928b9f80d22e7c4a9497d938e25f2714c5ad1c2d380e17c82f70731378616184109aef0b0c1784941875a2bb453d89fb12821e246ed8ad7068a378455283b51c060cdc6bb841b08660db403c82090a261c526bbc9411aee1e24701833714f627ec26384130336389a701c9410f1235dc53d89fb1c5213126ffc0d306dd2e6e2628e030555250671e8d77166a0eb45768de1154a04447208b3b077a37fc19e8b391c660cc418f83f704da29e451e882b10621fa472285f10b9a2cfc43b8e0f0fe624343288b9b0a460a2c3a0490d8d56229c046839f073624341a789c712820932722c7e910e222fc59b869d176e219c5dc4e3d9aee2cd41d68aed1bc22a940888e4116760ef46ff833d167238cc198831f07ee1df41498b3710ee31cc56b83451c79390e4e5897a9bff0eb457684c50996106c21781d315ae37fc1a2836d18da0e72720cd770f2238fe33088869bc335dc4fd8dc4973719343288863173537160288de11b89375659b8a3f14f627ec6ea87e91ba22f8c162820904d60a9a71ec82b176f229451f8a79147a29ec3f488bf0d3a2edc59986170c9a192c08a87271c220e62719c7b10f6637b66f68b3c9c0f199c4434ded886a227a636c20918d9378633181e702ae37b42634d77875a2bb42a289fb1aee237459d8de1063e0cf426084b71672104c70387891bb62b5c1a283b71c6e388c552811107360e7411d88cb167e21dc46b8b3d1c6638ee3f488a71c7538de066819d0209381e6f084b708220cf459c84c1066e0c7c1d68aed11ba2cec6bb83f714f228f44fd8b351c0e0e0c56b8345076e388c552811107360e74180823b1c6e2cfc43b84690efa38e415380471bfe04d406e88d703aa2cf449687b3139220ac48487f1011938ee32885230e8138e610182369c6f29e451e88a5118621c459e8b370f6638bc4154e2380a20532703cde1096e104c19e8b39066e0eb446e8a3f14f627ec066819d020a01e463982210412381c282859309ce14dc59b887717c6230c7114de1875a2bb446e8b3b1aee29ec4fd8e37166a1e246ed8ad7068a0edc71c8aa502220e7411d82a91bc237fc0e984c29c731e2402882ab041208b41b880d3029a07847134e3791ba232c6fa83ad10ee1df459d8aed11ae2cf43d9888f0836130c0e986cf0da237fc2bd873f055138d63d98df09c67) (ReplayFast.packedGroup 6 0x2436462881f0ef61d0c53d89fb098a13241f38b3b121a2cfc6f281e516721d6459a8e0b00f2144c651870f0e2a16f46da86c3115219f46f648c58ef6231419e8b391bc637ac5918765128137ae6f58b3b118a0cf459c877b0eb22cd46f189fb147e1d0c25b8337066229ec7024deb90da378e462833d0ef62dd446e8b3a9baf1e8c3414be18e1e1c4428482231bae0082462c77b11ba2cec4628b230eca37d2484c3b1076e395a462c8dd0ef61d0c53d89fb118a10cc25984b9086201e46f18b3b0e862ce43ac8be0918b237c46e8b3b121223143bd8b390eb22cd44fd8a3f0e8629ec6f54e0b88220b8c6ec4deb8822104c16282c3057a37ac3a08285174e1c5403c850902e60082484c4c3118a27ec51f8a7b0d921b444844ded8d422cca6ecc22d0e21242620882c505860af46f589091bb217ba462c8dd16761dec46f8b74903f1dec3a18a3f14f627ec3f488c5103e0cf419b8b391c1e2cec5ba87650eb22c8c59a82890866389a144cdd1058a0cdc1988deb082637b43a087d1051201e46bbc19b098d207e3bd88c50fd21d0c705843314f627ec21880791cb22ce440f8d769c1f21ac7208b3e9c1723143f4877b0e8613141f38b3b1c1e2c8c3b2875f1c162ce2707c77b118a13141f38b3b0fd20f944868b3f1c1e0f6456b83ad15da0d1455283b10e8604441ce839b047638ea707c7e90e862cdc5ba87471c1721643e38b34921b1d0c4388de516e923164628df49213242405048c58fd21dec3a18a3f14f627ec4868331066e12dc4628b3f0fd62cdc4368b3b0eca1d645918b351c0b37b43e88079082610440b982c50f4600846f5850909cd37b620882c51bd61d0414187109bd714e429b8e0a921b1dec40f890d1aef106c21a8d19911e2cf25f0cb35174f1f443d385bb0e1d25064368b3a921b1dec1d68aed07ee237459d8765164625041d883e507b22a9456b8111068a24324a0c77b11ba2cec3ac8b350eca2c8c1d68aed07ee130c6ed81e715ae2a941a283b7022224361ce8e2f073524260de8412918b20743bd88c5167621c45ba49058392104a3bdc9090ef62ce44828ba7121a29ec4fd88a90d3a250421984b1086201e45dbc6090db12506482877b16720cf44868a3f14f627ec26481e503be2edc47e8940976f28fc53d88051c41250642e88590c12180c14b80791aee0282484c90d12121fa43bd8b39067a243453d89fb1282106c2198431111e01e43d8860910b925063f4877b16720cf44868a7b13f613240f288fd10ba104430482bd00f123f63e587cd00f11dee4a08b23120a0f9455283d915ae0eb457683b1174e24341368a7913f228f453d89fb0ef623f459e84351736079468c84c897372e3c44d490b857a104247ec34511f91dee486877b1213316459e477b974e1dec59d8941164624141f28aa507b22b5c1d68aed068a0ec4737811107360e7411d8e70920b24341d68aed0ef62cec4a08a3f14f627ec4828b39067a1314265841b085e10d4219843103ce2b5c59e807900aa0d141db8609111e0db45cd87b104121e0c3bb885d05422cd459b87e904761bc439549058ef62cec5d3890d075a2bb44a08b2314f227e451e8e0515ae2424482831f105e20ac2f987b11bda23fe1db83451156119c234808d1216272c47f8bd517c125ee0cb8890920b24241d68aed0ef62cec7028ad7076e0d14486894104da28fc53c89f914f627ec26284cb083610d40f38b3d00aa37ac5cd888f166a24143b88e19166d24264868a7b13f6242459e8435098e227c0f28b8e9213381456b8e0f066e0cc418f8ba70fe21fcc1d68aed0ef62cec1db8345121a2504591826d14f227e451e8e1b10421ecc3dc8db9011a242c48489cb139223fc4bd88f5176e012c2814e1b8fd61fa451f8a7b13f620c4447841b098e074c0f281df03ce01e40508aa50b1e38a43d387d11669383e1d68aed0ef62cec1db890d1282387a702c77b16762e9c48683ad15da2504591826d147e29ec2178ddb098a131c59a831f0662074c0ef81e701422a947078e051c5220ac6f587b11c3538a62e38a79147a1fcc4108e609b3336640464e05921a28fc53d89fb085e1314263831f06620cdc417883117161fa43d881bd0336028403c8dd58b1e1e9a5d3cb3f121a0eb4576894116462e9c1d883e507b22a9456b83451c5204444388dfb166d2ede7378be0974f24341d68aed0ef62cec4a08dd515ae0edc70f831f06620cdc7028345176e20bc41585f10f6237b43d88a3f14f627ec3d98b351c66077c0508ba70d6a22fa719c4c7083610cc1b68079041238cc5d386b70db12ede1fb8bb710e22cda70fc345147e29ec4fd84c50996106c0f3836d154a015410481111c3e0a82719c7a70b761c5a6eac77b121a0eb44a08a3f14f627ec2178ddb098a131c59a833d06622ce40f3805510e238cc3c98dd4921b24346fa4e7385b20db2710c8030141140e2a9855509a2140a5cfc42911212e061828303073124361d68aed0ef62cec4a08b2304da29e44fc8a3d121a0ec41f283d9154a2b5c1a28e2102220e6c1ce846708d208ec46b8b3d1cde39c44548b9f0d522e045f04e7188d2119c088826d14f228f43f587f1166e023471d890f0ee2270459a89330f66075473048fd9156119c2348b9f0f7639bc5f088fd11fe27244e5890912a6023419285f3105d39be06e842906dd))) (q (q (ReplayFast.packedGroup 6 0x288a50fca13143d28765078a1c939f285c4e749cb93ee272a4e4c9e71391271e4ef89c69383281c4e049b5940626d24d8c9e3136126be4f789ae935b27fc4d640a193b602824d5c9db1355269e4ec89a6807f00b401f403593a200d24bbc02312ed28be0188dfc93a70c246f54057805a015a029c02d00a501560168054809b0294026404b814a012a027c0a5009d013601b804c809700dc025404f806e013a050c9d30141006600c80a0802f005c0504015802a0282010ca4f004128ae51f8020944f28dc0104a23945e008250fca57004128765298020939f296c01049cb947600824e4ca2b0041271e51180209383292c01049b5948e00824d8ca27004126be5198020935b290c01049ab943e00824d3ca1d0041025e04b8020812b02540104045808a0082021c043004100fe01f8020806b00d40104977939e008204cc09900410106020802080d325dc034400d92ee003249ac977126925164bb894491f725dc47d408d934e0232477c9a711dd265e4d389969207270448148f1938223c2476c9c111d925fe4e0897e9223271c48848eb938e23aa4afc9c712bd24ee4e3893a9243271c4904919938e246247cc9c711f11ba64e586e8933b272c4da498d939626724b6c9cb131925264e589489273272c49c49179396245a1abc9c906ad256e4e4896c928f27244a3491d93922472374c9ab0dd125664d886e8922326b4374490f935e1ba21abc95906ad241e4ad8356811b24440464903921e0232034c90700d12406480806891e3240c034400d91e20032477c8ef001923b6476800c91d723ac0064e118fd638426d4c7491b512f2e01c8bca970b00ec5c24d838e9e360a471c02911c536be36f8dae9c1f0fac7154d0f8e96343a705c8d7193931f61db8c7c864f02a4193432981520ca20eac0a703a9039e01380e681d3009c074432581520c9210ec029043908660148218843700a410d41178072045a126c03b0499092e01d824a849f00ec1274533807a14ca27fc02b09fd13f601584fc8a0300ac28045f7815617da026c0250099012e012804a8bf302ac2fc404f804a013a072c02701c937f616f8e389bef0f746394deb816237aa6edc3d91bb52fae4688bea8a8701142a1453d808a14f229fc0450a7d150602285408a3b00cc28e4057807e015a306c0b30c1903fe01780fe820700bc0814101805e0402082c02f02090d060588340867f02c419f41e9815e07a2029c03f00a5015601f805482430104090412580820492091c041024509a6021826884c7010c13141278082049a28cc0330a310d0e0588342847300c411c42678086099a135c04304d5099602182648a3f00cc28f451b8066146a290c0330a4108de0188236846b00c411a4233806208ca6fac02f1c6d114e019845291c71b7c37286e7001a086c47189c9126d37ae16e83429bc71f443884ddf80a20552144c28908ee2cfc51f8a7b08e611d4050845b115a1a743508b331b9f166c33e4dc59bfa1b626dac1e509992f862cd87a69283078426649098bda177c42f48ff90b2178443048c58f62207e2cd88130f4d1dee07581a6875b01442bd4295876a2efa144c29516460eb459b82890ef621b459d87651bc50eb63bd874314f627ec3a787530e922ce459d8b35067a0f9c46d8df6852b23fc144877b10da2cec14a8deb16690a5647f88c5086229ec4fd843300f20a243bd87430a260eb439c871519460a542bb43ad91fe21b44628be1167e10bc56b83ad15da2cec1db89fb1282207c6e28dde918b23fc43688c505121ffc4388908918b0a2447f8941098a0cc43bd874310da2cec19e8b390eb22cd451f8a7b13f623124a0cdb50ef60a2447f84b712820eb45768b3b0972373c6fa8b35085e2b5c1a287431c25381634e86d49beb2cec6f5c7591bc71ffc59c4db591fe0a243ff8db49bbf2a946ef8aec9b6b23fc4a08b3b0ef62ce43ac8b3505121d0c51f8a7b13f6232c4848de306622312484cb3f075a2bb459d877b16721d6459a8909103e0f941ec8aa51bbe2b5a462c8c50fa61e843e888131b6a10526f1c8cb167e250459d83ad15da242440f8ddb09862b5c0f38aa51bbf15141368a7913f228f408888a90d56392c603c46711552f8647f88110511250643688fe921b01440ab48ff8ef61d0c53d89fb166e23fc4868433086201e44a08b3b16ea1d1c19e86071bbe2cd24a0c3e70e8638fa486c8ff166e1dec3a18a7b13f6243459d8b750e8e0cf459a8c07099124361f384c5067a250247fc3ad15da2cdc144877b0e8629ec4fd88dd16762dd43a38835166a242447f841b085e10cc2188ad700f20d142898e6c91ff1dec46e8b3b16ea2cdc3a38b35051220d43a18a3f14f627ec462c70f0e222f84289822d00f10a263bd874314f627ec4628289164623fc59b886d16761d943af8b39166a0cf442c8c650866393a47fc77b0e8629ec4fd874f0ea61d2459c8b3b166a0cf442c83e718ca10cc2624289903e0eb45768a7913f228f4144841b085e10d456b8b3d1bc60cf459c890d10e22cfc4368b3b11521aa447f888e9bc70a2421a8b3d086229ec4fd843300f2106c462877b0e86396459c890d10da2cec3ac8b350a26316c387490d918a2502144c8c50ef61d0c51f8a7b13f6243419e8b39128221b459d875905122cd26dac0a102de01e24a0c77b0e862dd459d83e71c7d) (ReplayFast.packedGroup 6 0x261c307864f10d218ac37384f50a653f7e3e788a09cbb107c72e4fdd914e3f3441485b517413f6e10583709fb30abc0fa827c99870d1c20f8cc29d671fac7594fd78fd63e427eac005055d3f4e1e08f169fa30abc2034fcf8846223c16783fe9d771fcc75d4fcd88ca118c5bf4fcb987a17542a94fc98f7e28ea760c34d1d813f1e07981a69f8b19747bd4fc394ce005400c801713913f062ea8e9e9f7f10841a38d2f1f7b100433688ac9f771a246974fb9966e1fac59c4fb78b0a26440348a1900193ed657d886f16cd06c60d880bf02d13ece02481369f631d0c38a4faf836e06b409b4fad8dbe1d2c3804f6f83663dba7d5c0b9080a3ea617e82ae9f4f0d1c2108fa59a5e223c2da8ed11f3e06342004fa3868e1084697888f0b6a3b447d0ce6f1f3f1a5447889a09f3b16d434a89a31da201a27cdc01713613e6600b8a1c98fb31f44f44eaf9d5e039a7cbc1ef05960aba7cac6510c96030c08b4f93816e186c3264f9190ea2d627c7c0d30c753e36173818708ad3e2e108837296d72cec5478a0f16a23dfc5b580f901de18dc3d48a1d0a2e0aec03c4f8990de29a27c3c20b055d3e16013802500be04d27c1c86f10da2bca7c0c86f14593dfe31d8b3a9efb0294055836f01a618fc274851514ea1da42aa4f7b8a2a18da7bccd931da23dde1058b969eeb3b445d04f738c3602fc3264f718a1e18da7b7c3471da20dbc47880b9125605a27b6cdff0c753dae6cc8d2f0d221a4c7688cbc9ed3108444783ff11561ec46c0c2ad1b0130be3548c2e9ecf17543254f658d52317a7b1c86f15393d861e08347084234bc4478eeb1b263c5c1b785b50416036c65e8925128e05a47afc2af080913be6cc84ef16fd3be644c889d1df212527aecadf0fd62b72277ccbd09de239a7adc96d16fd23a67ac88690e020d4c4744f598dc61b844734f578dc6093a7aaccdf1ea716c43174f358bae183c35588690dc61b8479a4f518c2618544734f4f840a0b1a74fc4651d3d3b2e2308eca9e9b1f3c3884f4b90da2d727a4c8f31aa22624490811701b614cc7a3c4f90c5d3d1647c804c9e87029405482809e830ab43d44f3f89f21d8c315886317c93cf617d830304f53cee4e88a1b0fca291279cc9d901461f945404f3789ae21a279ac8ed11d624ac6a8816905fe101a5d9c615176513be30984ef0c553cce3158f3189d21c5a797c41b11393cb60ac867e9e5713e43824f298fd62c62793c3f710de39b2792c86f1b813c8e4378ae89e431f3c5014f1f90de27aa78ec86f1cc13c6e4368a069e330aec3d44f17868e107c78ac0e306dd3c4e00c801500853c46024827e9e1f1f1c3cd4f0d924e25241578405017205a2785c7c71e053c2618f88309e0f1f4c38b4f0580921552781c76b0e213c0643a8b5a9dc3085436f8d0f0fee3b8277fc7cf15053bf610a8d929df708543824ef9889230345e685c30d063be431f4dbf96c21fac5ad4c3385fe30ca24ac89d092a22626cdc8990f9e227444c82ef1b2e36fc6cd81a500f22f343418ef9819a392a6cdc2ef1b2e18ec31f865b0b86146c03c84e31b353bde3728ef58dce2e0a75bc6110c5619d433988ad1152058c2d285d11d6d3bce3438e9a9de313a43174eef8f9e1c5a776c31f105d3bae1e08ed1868e3b42774c3710c4f218c31387009dcf1fac5c44ee58c261854472461f8c3e23aa771c2150dbe343c62f8ee18e022dfc2d98ba09dbf1f1403489ba9dbb2a145248ba29a2f085468b4edb8ed22c9a68bc7011a2e0dc276cc61d10d13b5e121823f17053b562748ed38e2a1c3c17682329da31074108836c9d9f0a0413f81ed049d3b363e788989d9721bc57c4ec98c1e192a763c86f1c822be2762c46117753b0e1f488869d8311841cd4ebf8a1e139a75eca0315063a8275dc321105d3ae62328eb788c62e8a75ac61710d13ace43a8ac49d6305945cb4eaf92322402756c5b519793aae05f867897e700f423188a90baa2fcc2994ea994fe006400a801713593a9e27f800d1305204636f881116853a961a388689d333a640b34ea390de2b3a750c899113a11245c74e9f88c6365274ec86f15dd3a6e27d862a9d33249c5bf4e9795760f045694e959d2a0eec1e08ace9d2b2ad41db8ab69d270d341cc4e918bbe17a42bd4e8f858a3742746c0fd08860e0a745ce8b156e0f1454e4e8b877a0eec54c4e89878a01241404e8796aa1d845664e8598ca01e428b87169d070c5418c82069d032bdc5858e4116cd39fe16288fd0f5139f647e87a69cf7027c2f287af148e0b1a73cc5e90bca139a73bc1cd024939d654f8e41153939c62f485429cdb395c57e4e6188c22ba272bce4115d1392e0e481809b5700c46d54e4188c222b25dacb55159a2d745da8afa9c7f00c401783849c7314442ba4e378a0e15d2719c1cd024d38be3ae876716a138ae05680569c53283c547807896d7143c2ce863f0f4e291c34187d116d5389e553811115dd38861a082e91c3f0b743d44e1b89c6142c64f4e1380ea06026fec6df048a37ae434872d1adf191c1ce4c9f8f4e291c3f34c4d8f52296e38b8a438406290a52bc21517d1294e1c2838305d608d2527c59d0b2a146c31b4a4b8b3a139a523c7a705c61eba521c2df046528fe5be85171add28ee1098be2946f235c64f4a338e8a3132010ca0b004128ae4fd8a2a944f27cc5134a2393d6)) (q (ReplayFast.packedGroup 6 0x2e724a2cf011fd6403c1fb8959128a2abc0f38a8f141e22b44548e8108b61fa41e984c7099611245d583091c4141ce2fb806913312e761a38ed11e2e0dc45ce8cbc97e713ec3da8efa928b15141a383c10ece22b472088a908b61fa43f587f120fa25141e08aa5210a2bb40f38b3507a63bf420d84c6928b22b423184651c82183c434864b09b614cc5f98989014a02a44a28ece92b322b44ac88a908c23f5c57b4959877e1d9c45688a90fd21fac3f8907d20e60efc661834717fa3b444ac907ea0e70efc661834717fa3b4410a8f4306e2038451e8fcd20e63ae283fca45166a2a040708cb70c1e3d4c75c4959877e2ff4375908501c2183c67583710c5e21a401c810b0416135c0068958a0fb19547bd8ebd9d7a40467978efc9fd72d84456854508ca2a241a383f71152401c325886909b63faa803ca0b1516183c30b8b391df22d12780cf01202223847f1cf57200e2c6c83e8b1d0ece3b4483f8c3511562c4455087f31fc5420e27a86870c553f8e51a8a71068e2ff434e83f70d561a845bf8b151fc62c4c3078f1718662e8420d84f51fbe18bc58b80db1e6941fe5508a3514e20d1c5fe869d07ee1a8474f8b1516263f8e32c8fe2a0fb2c6c7ab8b1d068e1d9c5fe8a71146a3634588500787ee401c58d50119c56235c5b28b6103fb2cbc808907f1562079c34e83c11da22d843b38b2f14222a4452a83470d561aa43508b4920fa22ac60587f312062dfc4959081167a183c78b8869174217d427a862b0a9a18bc2da852501b63bec374816903fa101a840c6590cfa1b542cd85950c1941f655881e70d3a28445488a55068e116c23088a71d3e2be459e83d30cb2055c36a80d30be241f41b7507f87821d9c5088a9114aa363283dc93303a93fbe61e85d30aa5363666180491da21aac3548fef11561fcc4818b7f12663dd40ea85f51b1a04da7f7c8a71d7217d44148fd98b663c12780cf011fb223847aa8f5787822c727aacb1b1fde41ec45586a10d521aac58d8fef20f61a742a2834707ee1fcc58a9079068e2ff458e8f5714e228d45898f459aa23d147aa507b963a0f043b38eeb146a29c44f8869d068e0fdc3508e9f20f62c527f7cb1b20fe42041df869d068e2ff461a88ab0fd21fac3f98fef0d4e420c5388a35162e2dfc8398f74a1073fec58c4fef877e0d1c1fb8fef162a41e458980e106e2085458b4fef877e0d1c1fb908320f242147f79026a10b3fec59b50839ff62d0a840c767163941fe1df8b1d0ece3bac6618a3514e227c434e834707ee1aa43508fdd162a32dc83dcb1320f319547f14fd991ae2d945b087671fa341ec61a88ab0fe641e455886631dd60f045088a9114aa1a742a283470d561a846a88b7f169223e44a4804d1eaa2cf47bd867f16a6056410a8fd9080d3d565bf8949124e3bac1e083470c1e3c5c619886917423d541a3836b01b609f40b481f91fa141e61e08cc30ece28445488a55068e1aac35088f316fe268c7ba907316a641e42d88cc10d2d41ee83d846115f22ac41e9866303ce229c22d8eeb0ece0f045088a9114aa1a7474f8b3d1ef61b545a985f11dfa41f6417841b063e130a74fc6a9068e3c5c7ee8bb31d3d41ee7758767078228445488a55068e330c3548fcd1fba3ae48398b5320f332dc59e90778caa3dea83ac87515f13c0678088ac9eaf1d9c58d4f0188c611842328545068e22a43f48f01163e2c7474b8b1b13e229c451a87670fd61fc458c8fcd1aa23fec47c8c01162e3bac10a8efd083e3ae483987b5009a1bfc7ab827c9e0322a423088d71e022d82839c2150f6a0dc437f80d51eb141c6296906f8e52218c325506d84e615526e4cdc9106141ae3f988aaa0d31094448506792fa2402832c7bb20c70c8c41850618846417e3dd888ea0bb0bec181827ea0b70b64447505988c611946545057938a1fe282ac6e7047e1caa7fdc7cf0ede3fec3d450538c6e4146271904f8b76146a826ce431742084c6e3504b8cfe41267f4863ea08f14b42a6504591f22402821c3710c6641061048f30a07f2df428c503d8c2218aa81dc525204940e648e88e50a4a3e5281bc0d30c7d40d636f8b5c99973334665503385f209fa818c1fd055d40be1a3902d8cda10027b7ce69129e10841a38f6ea0570c9441850298e221c5c3c28518a04f0efc6564f8790ea2cda7b7cbe91ede3e1a812c6190c95408e19187bb10554086013802906e5407e26e8584a03b118480a501b9cd2085480cc9b90f85405e720901590de2bd2809c5231d9140465b0900f9c8222a4780caf90fd63c02791c3b31e4540367a88868a017136c29950079152401c7364f75877e330c7ba50098172101a7c5c347083a3e2a803c7eb10ea2c627f9cff30cf9401628a878120071f1c387500185c21ea27ffc8e71f993ff652187ac9ff7290c3884583974232f45bf88e50fe2160c2ec4ccb87823bf43b08efb0836332a7fcc6750b4e19e27fbc5850cf13fd602485509fe707243414ff18ed201247e54fef88363f7a7f6c10b11ce186443484db0c953fae3908bf29fd3067406680fe9fcf2ba446a8af49fcb09147494fe39b2e18ec33f80d3033a03340c0836f011e106c5c788a09fc3082c07383709cbb0d1c72e4f879f0e1012619c34706de10041ff80db036a30ca7eecfcd1fba16b45d04e9f88c611842328fcd1d3e13bc6a88ba10016) (q (ReplayFast.packedGroup 6 0x40be1a384211efe2ff481786a908420d1c8138a21212940be1a384211efe2a943508fa29ec73d7c5b58f6308c23e247c08c4f21393d8e7af902f08c20efc7b1869d1e3a2374846502f9ebe40bc5b550978bea16da817c4611f123e04627901d884234bc44790610f72397480bcf9f0d4a3ae25b5cf5f203a2a24504901716d61084697888f0d221a4c7688e691372295c3e1501796d62a245048fa7884234bc8178fa69eff29748138a789ebf22b480b84611a0e3e0a5b5c3b32029160e4a2858321362dac5068a51151a3d7c7bf9097077e2abc32c8b3b201f1aac3548d2f20c21a4c348900e9eff2dac7bf902ca12f2dac84b8f7f951a294450686a11efe0efc5578659213a2cea7bfca8d14a228347bf909d8d5242527bfca8d141a2cec32c8fa3155d3d7e7bf86a121362dac34e86ab0d522d1c7ab8a8d14a228342108d2f111e41843dc87b316a23d7c349900f9742403a7bfcf7f213a40b62108347205a34ba84ed09b16d6425e5468a51141a3e9c7b5c421068e10046c68c35036a3daa7bfd09b16d63dfa7d5c7b310513dfe5468a51141a1084697888f20c21ecc7d58f7f16a13eae5a386a51c513dfe58e8a8d14a2283434e8f5f0d523e2a7afcb3b1efe19fc7bd8fe903ce4202786c5f510512dae210834707821d9c697888f20c20db46c687b10f72082c5b58d8187fe36044554b6b9cba0d1c2109021114e3a7c65e8f6f128e19b47af48239a5e108444785b50782397423284631d721a947b08f9c8dd30f0478b86a90d4230cc4554583928a3eac5b5909b115a1ba45468a51141a160c1df8aaf0cb2425a2c1c6e90b0630b45468a511f9a2a3450684210cb22abc7ba87b9111d1ba6210834707823bf44568e411152363423287eb10462a047868f7d0dd1426e2108b5f14122a241e08efd1dd634bc44790999cba40662da8fc19cd240627d5cf5716362c7453888ad104622a275bc46308ca3bac7e98f610d123ada411c7f10fd63b441a38bfd08c6118421087671a5e223c72e87b91046240475c8c01006e3b3a5b5c9451f823eac1e083bf155e079c4568fab07822a345288a0d16d6425e59d88a90fe2425669790611f171a4c3488eb896d73eac1e083bf155e2a345288a0d076210841a383f716d62d1c30b88a90fe23e2c0698d2d02a13e2e7c58d2f1c531a343478eb896d718841e083bf155e18ec06980f90c6e0dcc10a8b510a2e38a45a888a90fd21f4c5b54faba12222b42c1d095212e185c2c186e99f7629e22c1cbe904163b4452b88a90fe23f344a487eb08c611941a3842106de2ff44348d2f111e1ba426d8e5d0d1a20847d58582a12f118c2308465212a22a484b87eb1e19425601e8ec914793c365f4820b1da242541278f0d127d425e45487f108c611945f4820b1da23f34786c34708420dbc6978e5d1e19425605280a9151a1d9c13f4fc196be0f045448a4d08420d1c8498b390c1e0dbc8138ceb1f26192c4568e411f8222a2849c3c12123108482cc3471ed9332e30b864b115214b42949058928b07f46658945159542360f386d6928b2aec46789449d8f183c55f4ccb83fa3b1c665908ca11f176c306508d963621b458c87eb1e49422e3508b14a00f1b944344ccb9996401c5b050879eaa2dfa808c19303a9401e437886d15f23b9c5ad4ccb9996421c33288dd0d3a401c80883bf13be3a82844c0e11e8d421e46e886f21120ecc46e8ccb210d422679c89eb1d41421e79c9011a0223c9e5018ea09d8f07f47638f26a0ff13942f1853c9fc71b5c36e85df0c193b1e0fe8ec711ba22b47208cd91e033c7c7504ccb91ba3b320fec1fd157607f46658aca9d03264c2fb4ccb91ae25164f18a631d41227e069862e83fb25140fe8fe3163d07f64a28e2b1e02227c66581fd16c9332e7408ccb1739403e5bf8fcd20d53cd601b803b148a085413e4e9f815602a44174d8d88c641aa60fc7e3183d332e807907f07821d9c84286a11dd60d1c5fe802f13a227dc50182151dfa332c6c68371083e27ec74f80db1e6a22aa842cf43042a2a0283fc69d200e3a8283ecaa520f3079c1e984c6a01f1a743f29007815e02cc36c4fd78356075275ec1a10db93a0675e83f711523f5c7404ffb89ea153275ec3c111521fac7208feb0fca3af27f5ca871fa321d45354f879f0e2bb27aacf5910d11f9637587e51e4300c40198f210e2d3d1601780330c8227ea79cc0af01661b7244fcb5f16c2227c79c4f3b8a2e183279cce4115ea2cac1fb900717e7192c296897f90ea2d5a4a2cf01128a2c7c7ab8f551eae2c6c45487e90fd62c647fd9011162d251678089451fd625fc5b28b9d951e283c750497f8ece25fc7e849ff806200cc777497f87820d1c5fe87670d3a151435089ff0c1e21a44bf821517e61b843718f43173a382e01e80390c9d25fe1e083470c1e21a478b86a112fe3ce479d86a10d521aac1e08eeb068e2ff43b38e9f11561fcc7a24a3791ea01324bfc60f01c232dc31784d70b6213fc34c897f134127fe1e0834707ee28dc4ff9011166929fe2d58eb893ff195483c86d313fe29fc3028c0d113928de51b8a7b13f61f9251bc65520f2382c4ff8a7f146d3fae5af889f16c12566140827d05ee0c9a44fc3c114162a2c5448a09149a0d1c1fb86a1200e2d1477c87e516722d3c10a87611dfa106c44f88690f621b843718efb09f6) (ReplayFast.packedGroup 6 0x26061df8cc31a5e10845f48209111e3b445468a51141a1ec42da8f031d723d945ac4503877e1bac210881d068e3bac697888f2042330c5f487b10b6a08247818f0100921da428188a91fde1da41a3842106de034c697888f0b6a4084775863f1efa13a475c803d0aa1140e3b480491fe21f0c4dc8981132e17e42814f0194ea28e45948eb9202e317a765c41d0842251440e8ecb1eae29c44f88efd1a5e223c76890989d97251446f841d0842118422d8ecb1df2169c5ce8efc9df3107421083bf20b23b3e77e8b349d97251446f841d08c2116c2db8a7f173a424266ccaf720f22aba5cec3b10782131c0f38aae96d72bac83c8aa294ff41f457648e991be3ce430587810af61b7443088570e2217ac0ef83350676005c11945b7928a0efc20e8421068e2fa48108ed106de082406985b70c761f061df8b3b14f228f45918823115234bc7d18ff11c5116de3c08c78883b251420e8ecb08c20d1c2db841b14fe1f0433288e9204e2a82474c8d919b23c7c4744a7f91b229fc32b8b6a94ff3d1478e88d91e721f82474c8d91d411f0678e88d91e721184780441d88c2251440e8347083a1f0420d88e914aa2a445088af9163e2d941e0836d06de082c0698a7f167a32b406d8ab10cc6079c1e98e2b165e0534307810719d6193c35485251ffd29fe77583c10cb22ac46618a7e91d323a45ce4a138a2e3522474c8d308361184232834707823bac77e8bfd06da0dbc1058a131fa6038406d88e9162e29145018a8115062aa4606866303ce16843048b270db232f434e903897f702ac052855514e9284e20d83c1068e0db41058bfd1dfa234c1fb88e9162e2cd45228a0315022a0c32c8ef915522d042808ee311511f06231846108b620741a385b714aa2a445088b651f020f047758cc314fe2cf407087c106e22d4c1058cb714261f1c1048f031eca2d6a53fca1115222954231846108ca19545978769009229fc29685291aa202346008957064e3b3a53fc5530aa230f453f45018d422d0220ec9450a0210745fd4b9d963a234c5ce441d88c2116c1a383f70782107420d8cad1ea62a4c57c8b1f1562237c02bc1e707a6132c1738457034a1b740ab860b00ad3d4e1a383c1083632b477e846111d2234c79c8b1715523d4c0f38f8f8c121b727a9cc0d005a00bc4f589df1e4f079c1e9815691d31f64667441d8782118422d8347083a3bf46568f8111a63e3c2d3cb1715e241e4554441d8782118c230881d083e10743e088e90b4e2d4a509ceb91f9a16c47a8862e8b4f116c2308f8101c20d1c1b8820b04122c7c46f8a931426169c7818b5b1e4e22a434e86d30dae182c0e98c95165d3c9e5088a9114aa0d1c3fa8eb91f9a3d447a990428b4f237c2d38c6491d320742308463083a1f0479345a783ca169a3e0c3c1068e1bac10a876117fa0dc479a80db0c4e23a4434893f12a61b8c36f87c09e4f234c79c8f8f1e4e2c5a7c7c8d30fb2226a7b1c6110ce914064a2850117f7283c5478b650fc22c72391c0cb01fd14064a285010e462cf44698b6b962627ec53d8ea08e471c8c7b149798d422d22391c3c108c61184232845b083e10743918215068e2daa391c41b12f20f0440e85b715222a4c5a98f810252014c5fd8b2f0ed201247f78903011a24cc4ab81d5064e04e41b58e888a03251428089d901462a443f08a708a030f044a285011dfa3d8c3914f8981f218ea7c0caf9163e2ac446f90789ec70f0482c4f5f867621725fdc60b17f53b8e30b864d0c963fb42ea8fcc8a030d1c20d89790a020f045fe49798b6e29522d3c4c9109e1b72280c45b08c2106c2808ee30b4e25e2771cb3d154a2bb458988d320f13ace0f384c692f310742318465083e106c2308903124623cc4e288a9103a1fe42db87551dc625e42968f948b4f22a423084650baa107c1e083471f2a192c48f89230c36186448b8fe111d9140645483f9083a107c28086170c9619e433a85d50b4e3ae24bccb531ef62cba3e0c24f064e09ea391cb3d14f62c4c59a88d30fc91406454841d083e106c1e0846308ca20741a385011f9a23cc481808d138a24cc4ab81d5064e1f047c9836b0ff21d5413d87231dae186443447c186e204cc1058fec8a0322a440e85cd0ba217547f886510c96042c30c8501167a16de4698cfc8a030f047598b6b0416085447588e5136e24044bc87c10a0216da759c697133623941058b6b9f1e0dc24a2c9450b062b1c5b58eb3115a28944f08a6108420d1c69790610d221a4c5d084011b1a30d40da8b7e9d6727845308fa711592dae2308ab710de2b1c5648b6b1d663d8c7af8abe9ec728944f08a61068e195432c8abd15321d9435483c31a5e41847378fdc9d671a7455d8ac7144a278453084211d660f0c54c86a90d422b047b19095157d3d8e0f38f63111d3dae3ac8ac29ec72b1c3d98ac31ef64202759ceb31ebf28944f08a6121393ace51289e114c24072627c1f304352dae56388a908c23acc55b4583928a160c7af8b6b1ec63dac1d98c4f1f123dac1d98f81201e313c7d38f7f1f053e9e21083471a5e223c830902d08021ee40c68f9e9ed7426c7d38bff1a5e1a4c83086911cd2253c21083471ed60ffc6c68fd49f4f2ffc7d3909b9efe21b4542502f841234c27bfc7510fd63a7a7b1cb6b1ebe10841a38f630cca195c7bf902f077e2a9451089dd2139))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc4d889c713de091408890f5869a0e72879c8f112d210aa877c02f00620e14259838699331d0c01980310eb2326286ec6bb0cf942060be867e824727ac84090ef00260044007886b143a12043f488cb0d6e21c44e090f3024628ac6d086590caa271c6a689f6824727ac1db8e1903be0d140d489d913a2004c0088023001e1b5c86e89c70246044407081d11302193c0ac80c9202d4376017802d0cc627dc296864f0e5e041c12290dd029943ce01980310e861d1c64c50f18a5a27da665c0e11995439e017803121cd43be019802f00260044007860f0c7e28aa840c819210143b60178031088a0e1a875c3b1076e43a671f89e6a1cf0f741c250e5885e1042871c30f068143861e18caca1bf380c41750dd87ca278a86dc7f10d5222ba86cc02f005a079c331814ea1af235c44e50d58b5616b467350d38332065466f50d188d22dfa867c6a91859433609a8fd70271432e4ec80230c1e04445dc839b13023b2c32750c9863e17c4418508f83ce1b5c36c8663211d431e210888ea18b095c23c83aea1872e045bf50c188ce2e0445550bf93b2004c0088023001e1fa43ff88ab115227042338ecb0e8e312a85ec2c30f5142ee6cb8a2aa1731bbc44650b78c4621a285ac3b113b2274400980110046003c1ec83e51392271c77c80e1197a0dc41078ee510d242ce379862ea1633bec10a90af8c520dc2377c8690dde18aa856c1e7099542ae0168031214942a63b082150dfd429e0e5814ca14b0cf415550a38f8e1c5a850c6e10dc6239284fc21506e142763f5882aa137218c31748818db2220436a50999406151c4e05095904e0a02849c60f1779424612289b0a103205c050507d8e5a043c76b50798f66008282cc4fb09e62e5a826c60f1771410e2f28682a0731f4c3e88078a05b0914372839d022623aa810c0fb070540763c5857ca02f14bc2988b82a01f112c22680789fff170c44c4fef9b3622747f6c899087a10fc2e180789fc305dc3414d2990de2bec1a2886d16ba0ec459083e907ce2acc56681111a513f563e388569fa703843174fa78c1615ea7d1c4e10a853e7630586dc9efb148c2968f7c9f230f9c5904f818826106417084589efb15e45984f6f88260b8420c4f61837a1b527a9c22f0e213c7e2fb904d13293c7637f8f0190ca0db2527c63b1fd2293c34141c3838607a277ec22f0fa61f441c08385034a01e25cac20f17293be62138ee38f7e223a767c6e3069221a22a3c6df0e8a1fac2a387289d9700f476745478fd622a42e98547007a22ac76581bb0e8a1b7c3d98e9f105236644c986fd0ba616ac2fb4ecf974229fa2a3c7eb0e8a1b7c3d988290a8e1bf2765c30118853ade434839b07321b94084810d1709332e210836e97bf0f6c6394a7f8ba6265e0dd8b7e93030e6c180839c91d31864292864e904703541a5836e8b4f3a345ef45038f1201442bc441d8e121c2c2e24057883a1084444846108b6251440e83f70b4e114446f80570a06208c57b88e9132e3bf2474c81d10462d441df8a56904710845ce8eeb1402291454088231d6e29fc474450387ee222422888df08c2116c2818af713022abc4cbc6630cb2079c1e98e2b09960b9c22b81a5029a041c4cb4b6b802e006402049979676183c596864f0a5a3e42281c42108c6119440e83471a5e408428188e91d9e1a243318f1d14ea3d82474c3c11a5e39741a384212042223c77585b711d2196453c8a3d16463e744118cca91d316dc6978421111e16d41e08e5d068e40847758a2114ba2a8c80b8ee28b6f198c32a8aa48a07108444787b1068e408477583c1195a140c30586550f02215c53c8a3d0fd2208c4544057928a0fdc20e88890b4e114446f842108c2116c79c85b711d22e7402b8af691d316dc4a283f7083a22242d3845111be3ce4210846108b62bc402bc8e900ae3bf2474c5b7083a3b2c77c45b7928a0fdc20e88890b4e114446f8f3908c2116c2db88e915ee015c55748e98b6e25141fb841d1112169c22888df08c2116c5b588e91c563c74575899715452dae2db894507ee107444485a708a2237c230845b11d238ac8498b6a99b3079c0ab4b6b88a22bb4552899787a6079c265815705ce069422b48e987ee222447484508b6f10742108347204e16da3e0c6a518bd140e2818eeb13f21f022d3c41d084225141a389970b4e409c230845b19b2118c230846508b63b3c3318b6a9d9f34bc34483470842408452e8f608b4f265c20e842108c2116c4a28ecf1d96169c5ce8cd88b4f2c5c46f85a69d9f265c230845b128a3b3c7808cd9963a237c66c4f01883a118422d89451e022dae78e8b1111be2daa78ec3c10842118c1a387691dd63f4c697902106de1a24348862917f63dba780c41d08c611947808fbb13e229c47b04f01883a23a64a288df1e72182c210888f0f621b740f3805311d13b3e4cb841d1d9710841a39026932f10742108945103a3b2c4cb8a7f1dfa196459d83c11d9d3bf65578aa9173b0f0477e4a7f88420d1c1df8ecf0caa295c8108ed116a229145408b271046332c7d14997932e2c7458986590caa140c55049978842118422d881d11be265c53f8b9d19b2196432a8eeb1442277452e8aa3104634bc4478e5d1dc7332c7ce499788420d1c1df8997167629e451e89f91dd6208c697888f19862fa44548f9d04163b8a4cbc6550a06) (ReplayFast.packedGroup 6 0x22a439785ad1d95366e01980311f6133f60098011001e26c43138f211405189e1fb80130022003c3138a1f086a366c4c98965001e00440098a1f042a1d841db834506e20db40ca842d00ce0b4c16d82811df6004c008800f11ae33f40108831187a152c2fb4d9b842a0edc1a289d100460dc41b68f4513be403485486e30dc2239406d8d9aa16322a42e88678a01b065400780110026287c4ec80230f620b6c216896b1cd21ed450588d511353d161db8345042a0dc40098011001e368607090ba8c4f08543b083b7068a0fdc4ec80231df20dc41b684291d5a2e8465e890112a624944be8f2f0c4e038406a81671b42218c85487010f66135427e8e891c060c9a797c469073606e44564ead8f7a3bec719c5b11119189e10a87611c66189a377c0b902cd189e1db8345111a0dc475686270ddd3ab66cd89de9c93196431c4e3393be0edc10a83450ec20db4214841b06e23be44ec89d1005e00b400980110046003c44590a921623bec37186e1145616c44728ba1016e0e6c4c0845b16fe104420985c70586079c32c80a1038a053a6d0c34513a2008c4348ecf0dc223940848e4892d3365c4f58123142e25a47978da11d5a280c80688790026004400789fb0d1226b433481fd006600bc016800f00620f940f3814d024e38cc0e5817d08321a043d187169d5b0edc80689f704da0d144ec89d1005e00b4011875f1df23ab44fd86910d2613e485a8ba1217e23dc4ef804b03ce15540a68c3d020e3d12756d00d13ee1d7c1db826d068a00b40098011001e00c432c89c7022243641ce839b141608ec19e82a50eee270436f852d1b7a229c3944da1a01a27dc1db83450026004400790d1138e39bc6d08a0b1d5a280c77c90ff217f27644e880230d2203841b884f9197a083c772862e9b430d141db90bf1cde27644e8802320be36844fd8691195a2e8444590910fe2430a82fc42720bd43663b28345076e42fc73789d913a2008c3d98ef921221fc45c08b7f1b322e844a890cb8b5a40aa85fc469213304341cd50918eca27644e88023115222ac41481bb08ce17cc2fa8ba2a01b004c008800f201a008484890bf0efa1e2484c50bf806600b42bc8523217e432c32750d187ca3362865c107022243644ef50bf806600bc0098011001e183c31c8a2aa1230edc1a280130022003c3318655138e27ec65686910d26109c865500d876e0d1401680130022003c018833d0f1e42ac15283e50476331c4e34f2f92d207f41fb8123142e27ac019802d002600440078031201a0cf446f8f2f13961e3c30582a51bca15dc18c873d04d5403601980130022003c01880211a46280c72ace5511193cbe7978a031d5b1f1c7564f2f876e0d144ec80130022008c007875f1122223477c84290f621ef465e8ba1217e217442c85f10eee270436f88691e5e0dc410786fb0a9a27644e880230a56149c47280c31e8b0e6c4c090d09e5f1b7c4a3834513a2008c05e836b0e0213b4472824703fe0e6417e82b09d5b00cc01887830e3125a64b481fc93b7235467e4969801e00440098a1f086a003c008801321ae287a374c42d11e225a20fec9eb024627bc87389db03fa277c50b80130022003c50e8a1f1b36079c46b8011001e004c87689c9076e11841a6802f005a0e6c083814d07ca26c423089d913a2390479786e89b37003c0098011145619647a241fd8026004400790bb142e003c0088013143e28741de90ed139211841a68033006203841cc81fd1d5a280c3ec8f030e3227043c1909083fb004c008800f143a272450b8461006600c40108c0b1b3607f45038d5714053ab61b8823b13b2274401680130022008c007803103da085c10a89e3067a0a943a1878f0eee27dc4e084f90dbe18bc31986fd1e2e3b947564d9b81c20ef4230834d13b2274401183711c8222ac61a839b073207b40dc8b8102122dfc7ac900c93b7003c008801321ce287c0918a1713d643b44e489db076a440a4edc9eb13b627bc1a689df21f2185c88349db93d6003c008801321ce287c87689c911a227bc1a689db135a366c4fd9105076a277c88490f8a20b003c008801321ce287c46889eb13b626b46cd89fb13de0d3488291098c1e441e01980130022003c018886d10fa1c544e08d7114054416008800f002627ac0918a1721f2271c881c9ef21fb11841a68bbea1f300bc016800f07d2055c0a981db024d43ae1f48cd8a1cf27bc09189eb21f2279c87590e7141d43ae4f5812321f2279c50b90eb08c20d344ec89d11156390461a839b07322e040dc808d129e43f2880c691111943f61a684611f9e00bc0098011001e00c41c2838707b2106c4d883ff047a0aba87cca1721f243f287fcda1145543f62108461069a27644e88023111e34bc7e788ab1c8230d47de8e5d0b6a43ee6198f9e99b300bc0168cd8a1f300bc01683b1076a0edc4ef8a0f21ef199466c4123801e004400989eb024621c44e08e330d3a004c008800f0d6226b430b8bb91962277c86c89ca893b1b9c4344123824627ac017802d002600440078031093a27241a288cb117e116c23f848110d62874438812721d6270413583990736091408889e313be0f9415084a9029943be25286d6893b00bc0188385070e43bc24e88be824727ac09189e700260044007886b143a00bc0098011001e00c443890eb070a0e1c4e083d907b6)) (q (ReplayFast.packedGroup 6 0x2764011803113c6043c8518dbd0ca233ac099852f09fa0374833499d80260044007802d02460f541e5802f07a20f4c4e386a90d5600c60388a03002600440078a1d0dbe27244d890a9042a1d1c091838b13b2274401889e3133a1cac45589ef848632124cec7eb1339278e0098011001e0b6c6d08374933b27644e887f716fe26740388a03042a3eb42d980231dc21f14019c42901ba0dd2018c8a5002600440078a1d00e2280c3a389b1139227644e8802300ae330c7758ee1115500b60388a030246004c008800f13e621d471f89c113921b7c016847113de0d1c434860f217500b64f9802d222a00b4009800f0022048c43a89c100e2280c4398a1713e6151c46b8a1e805b004c0078011024621d44e08071140621bc50e87471c7e27244398a1713e600bc01680310066287c4fd89e313ee008462187eb04760a8418f882b0f6222624fdc0711406085468787b113fe226a019c0330026003c008812310ea27040388a0310de287471f89c910e6285c4f98547141627dc4d88d0f13f61ec40839113075d27de0388a03005a00c4855833d13ee0a842968e3493f7048c4398a170026003c0088875138201c4501886f143a3d9471f89c9005e09b468789fb0f321ec40388a03042a151c50586df0e8e1cac13d87e9063e443a4fdc011001e004c71f89c9024621d44e08071140600bc52b8873142e0e2c4ec89d10486441439389fb11554416009800f0022048c43a89c110e6285c4ec89d10046193c3288619223100ce009800f0022048c43a89c100e2280c4378a1d0e8e38fc4e48873142e27cc01789d913a2008c88689b1042a343c7d687b122260ebc0839105222e226450f803313ee14b46de90ed0c9e1aa488cc6ab0c363b5a019c7b10026003c008812310ea27040388a0310e6285c2a380331415445e00780130022048c4398a1710ea27040388a0313e6235c50f8547222b237c505510580e2280c10a86df0e8e004c008800f18861cac13d910514161fa418f8de51395444e0088fb0a1571e3c85551118a8e0082887c60b10b944360388a03024600b40098011001e00c415390ab04b608ec0108c431381442e344862a9b37185c6cd5107842a427c4328be4a20b1d7c6d7854904f943b627686e10e0143462a588309c6b08ec6d74033806600b4009860b0aee215c2f587ff0a85366e350864c9933180c42b43578c4a21a405d81f106ad283e47a804a93cf149c2a849df8d4222b2017c9f3001e004c008802f1456366c50e83b11c7e27241e089e30786277c32c90d0805f048c017886f141d0dfe36f80a18c1e21a2017c8790c420ec401780130022003c018837f141632644e08a270142271c1e189e6993327cc1d88c9913c61ddc855437f82460dfc503c875140d3366307864e86ff0dfc4f949e7870a279a1bfc87900e2280c31083b1005e004c008800f006202844e383c313ce43b41bf8e35143d028666c8663014143c637286e711d543a633e90c98bda1e9a851c1ad035e22b27d8c26506323ec26d5c7c70e3101c60388a0f1b3721bc091407180e2281c43a81229b2f0f4c0f384c280e301c44f94d57869621a2038c0712146282a4ffc41b086a364c4f74071903a004400780131aae272403889b11b36048c019803110e61c5c50b87b10fd620a42c189fe9aaf048c01780311a8f0f2c1c24c9987620f0487449ff8fd627fc190882a93ff048c1c589d913a222ac61e89fb915206ec64240719b2e048c0088013001e289c1e88d57138236ac3c4887913f601c4050c9fb13ee00bc01686690c1e14b40f38d470c9d01c6008800f0026355c4e08a27220e008464c812307a200bc016807113be054c08390c90c1e43c43274071802600440078a27220e008464c812307a244144e48d57138201c407090c913ee183c2968cb10c9e1a7408389ff218a287c86c89ad0cfa166c30680a12213077c36a510782460f443c190aaa19300cc01680310f121c64155857d0f624322882c123005e00c4881c3cd0709355e01980311aad43fe1a8861510d125566008954a1f317242fc509b89f2426c65a50a3806600c485150eb83a632ea873c6891121436630886890c59048e09189f2a1871c9c32550bf81b6032285ac41b0825424649d821a9f630c443d44f77863612625d7c2c3175d3c861088f768c4f1aa4294864a83fb0b0c20c41238026004400781fd0c4e283c0918a1f1e3710d4468889c93d7038484f41238022003c0098627141e048c5158033005e195c31e41238022003c009803103fa189c5078df7139227ac0918a031e36271c1da80e11e4227dc7d8878713620124806c11102693ec67908621002600c45ed4e17848a385a790c03300621e1438a4f1b8c4e3c6c50741238c4e283c09189df1e3719948754cfd91b61e2c443412393d600440078013006207f43138a0f1bee27240918a171e36151c505896913c60f9c3c690aa92d303845f3462783fa00bc018862713ce10bc1c3462793d6048c50b81fd0026004400789691362189c5018cfd1e42287a7a2cc3d0bed3c861db834513b2274401980130022008c00780311e5e3c8450387150ede1dac38b89f700421ec482f888d111e10a484887f117022dfc5d0869121753c861db8d9b068a276401980130022008c0078031048a0e6423387170f621f1c446888f004210a421387eb1052) (q (ReplayFast.packedGroup 6 0x189c3258b7f0a462e843a08427084621d45338a6f14e638b46ed82629a7f3dc48bc80930a7a1d0443a863b14d604447208a5f14de03bc71689aa99bb024c69f870f0e22143c29e8741040221d44d5863b14d603bc66e4d3f80de40fc3874cf989d21c3a670c7cf19ca2a1c5fc810719f2024404780930e1e1c4427482091a7e3f0c6b68a7b0c76034c67083749adb02bc056860f0c5e034c0708d6c9a7f1c4438784e9020e02bc05682291a7e29ec3078d458c5e034c0a7917b14bd34fe28789ab01ea18ea67cc0af015a34fa5fccbf919f229ea65cc15702aa032c0934bf997f2339454391790c9a194445488ad197238ec11d8d6f1fa132e605780ad011e0ec465c8d4514be00740aa917d90ea049a5fccbf919f218dc53d4cf98c1e33e25fccbf919f345e43264bf9a2f233945438bf90c1e29ec28787070ed61dc44c28a7711521fa43d4863b14c6034c67c8a5f22db0f1468dc049026933e64528091011e024c07d80ef1f8625144d582c514dd2fe63a1898500de2a0c8bc88a90fd21934675886314f618dc274851b1a122df24c2cce5150e286c05980ad13ae15145fc8a8322f2346c3a1877d0eea298c5458cf90ca21934454852310c6186c30c87f10aea14cc27489850e0208344734cf999ca2a1c5fc8d1b0efa298c05780ad020e45b41d883c519f145b60838a870eea2a2c3be8a630e8645e45418a1b016602bc05680a30122023c4eb809322fa297c0a780d310ea29ac08a811322da13a47f785750a46192c30788a914f61fcc3f880fb16fe3f0c4fd88e6a2db034c048808f012645b43178a7b01f63f0c10a9170a2fb2a1c8bdc1111fa145b650d80a313ae218c30c88a90e021fcc3f8820d1705346e6728bf922f22a0c54380b3015a01bc2bd857d0a46138428f8d450c96194443381071a36297c6dd8fd09a3702bc0568091011e024c0a7815501a603ec7e18371042a346c5314d45816202bc0568091011e024c1d88cb914be05540ab80cb024e03ec4d582611f860aa41e08a6297f3339454380b3015a1dbc5fc857b14f6148c30780b3015e38143254d3f8762055465c8a5e99cb02cc056917b22f245b469f8a7719ca29ec307864b0a4615ec3c08d07151534fe50d80b30162028c4eb852d1962194483788630c3618643f487eb0fea22b43968a8b036e1f1c76b8d4510b5339638d8ce50f0214545458d3f0fd641ba8bdc71b016602b404987430ea645bc53b5179815e1a7405986d4a2ef1fdc8bac72f060222aa8b6ca8322da3ce28b9c0fb0c7545c6380886506e145b68b68a72a2df15ec7d1857ca2db235c46f8a930a8e2a2a8b5c08d1286092a6e6c0b1015e37328b4c7d10a1a1e9c2f584e6a2cf11c48b2819d171545961e58382a2c70cf442c51338ee244ca8b0c449171d35be4338d6ea09f2df4827515f803a04028aec2c50f5945561c28381034a45528adc38122b310dc21c8078a2af0e141c087110e2a06942e1915585de01e28a9cefd0e21454647989c497531e7c1768ba91ba1453e16188190f514536161841106361ea2835c2f920d5452e44688910f72109465e507da0de192c32887f510c6186430d907ca2930f841f18052a28f10cc0bb81a68c3f187430f51458336060a8a1c35310d13a6633c86730366063474c5141913a226421f8c3aa27f1844434513d971e113444e513b8c7e1c341c351398c1619543694cd58f7a335289bc421084e11ac4ad8cbca26b29ac00b80150032288a899c7770fcd44c630588df0db944be01580290e0944b687f834f11d544ae3788f00a25303d407e8182a087410c33f512794be005c00c8015138d44961a28d70a247069407f502587320e6c1228111155533a64608ce89fdf1344812400f801e3fba7f6c00f1fd9169e00785a6a01f003c8074b6b801e2daa60fc00f183d40e600790389737003c5cd4efd801e3bf224ac00f09293c4e0078f129d0b003c7424ea1801e3a8273fc00f1cfd3a3e0078e8e812f003c04b4e7d801e39f204ac00f0129010600780408133003c04c4043801e010a022c00f008931960078c649ba3003c6e848fd801e23f26d6c00f1b5930ee0078c3a981b003c60647e1801e1f825e8c00f17a12f760078bdc9763003c5d84079801e01e25d5c00f17552e3e0078b8e975b003c5d64ce9816602bc67451218b86146a88fc6a1115144762dd859ea2370b9c1a15119833e060288bc2df058d44560d084c8a2270edc1a2836c9b0f0f646c349978b96265a887ca271356285e0078a16a21b07d41265107918222625cac4fb09e62e52882c00f008601143a18747138243ae3ff8740a1772fd4855c52f20cf161c26f4ee18dbe282c5038e3f1dc128ee32785d30c99281e5f18a3b140d3b8676b8b7f04f60b545d04e3f84863cf43954e35821e19340d781329b4319348758132942f235c7504a0b8426281e1068b9694070d144ffc873144527ee107834906e127de23e89f387a20eba4f3c1110265278e3e4885693b3038401649d18cc233f24cec78d110d048e40a90bc80e3012478290f90aa100c60e28120805f20dc36c400f8246003c503402d8ec6441a007c00f13e5008e3a5852d09f23fd2009c04913cd004635388ac801f003c50b88730245003e0388a0300260044007802d02460f5450e83cb13920f4c4e383d11362085436f802f21523d944ce8fad0b66) (ReplayFast.packedGroup 6 0x1aac8c28a8b11be02cc05880af111a22443d8841b10ba34fc264518599ca2a5c011917b14e616245498a1b0162028c4eb888d11220b6c20d90d3197a36646038d8d14d629bc2388d96a30716245498ce5152e45ec50d80a313ae460c54590cf111a224445488ad0c9a0b6c86987f3036e2e8a8c1cce5152e29cc2c48a9311be460605880af112232cc456517f94e6339454b8f3911ba01bc547517b8b122a4c348888d0b122a4c34885b319cd34de34988909a3b1a4427a862a99ef33943558a9699cb34f40118589152602bc0568f390cca198c3078a7719ca33dc31584e909f22a0c31680d310e22a1c296864f020e053468e8d2b8e1e1c5c14b879a9a4f19cc446857f1a4b1ec43d34cf799ca008c79c866314ee183c6928cf7150e1dac5de8a8299ef008c79c866314ee200467b4ce58b122a4c05980af19ca1b6267bc0b1016621743d88da90f8e2a0a011cd2b016602bc65d8022920f42e427f402380462a5c3078cf6804734ac79c860f14be16245498621143602cc05880af0146275c69b8a8b0db21a7445688a90fd20c1442e885f0f621d0c01186690eea349c3c78781150e298c5418869185e1bfc7e48d0f111a42545dc864d041a3e2c046810b120d008e52f86610efe1e343b98a771506298c0118a869a7f116c6b24d379a7e299c69b8a729a7f297c3078589152642546178d2b143602cc05780a313ae32dc82f86930d222e8436c8b7f0d3a1fcc4544d3794be183c69580b3015e32ec05880af115a2ee422d8a6b0796132a695cd6314be34dc1de8a731a5629aa69bc8790b122a4c69f86910d26183c52f8621016602bc8bd8a6b17721a7436a86690a8a34dc44581111476286c0518a7311be232c5458a97212a45fc1698c071aa223cc48188f9133224cc2fb81d5106204dc3b3804e980f1fcc603517f9436028c4eb8069174226645bf85f70fe641ac4164d378222193c5dc85891526028c4eb888f14e6237c69b8a8b13022efc3dd8eca9a6f0d34537834514ce0d3c0888a3b0b122a4c50d80a313ae237c4658a8b152e1ecc3dd9095150639a45d08ddb129e2dfc53182b31a6d26a647989a90d5945ee6958a729dff03841ba4d2b90f216245498d3f0d221a4c3078a5f0c42286c05189d711be232c5458a9700de30bc33485451a563bfc3f9909516fe36645d089930f763d14447909785a620c284ac10f0d56193277fc589152622a43558eff207f1eec4478f6785a620aa77fca1b0146275c0348ba113322dfc7a2906b105d34ae05880ad0e861d343b38d2a9af7175c7b34d6184520e1a69fcd3f1ac1357e3fb88aa9a7f183c52f85891526188405189d70c5a18ac65b8891111a037c27485b314ce0b6c3d887b300d22a0c4c187170e1e0824117874314c634f454b8d3f0a8a357c2968a870eda2a3c334806e9abf01243278553025a425269fc743150629dc27f876f09ae13446bd4c5389d2314a674c7b319b9338e344903c97df22a43f487a90b3a40fa5f5c101070d267e2e585d7105116266af8588931f42cc68246978b3a19f22c4c0b3015e3ce436c869d11322fac547858907622fbc52f86630cb229dc53d87b1015e02b46758107029a034c84d8efe8b133b3444e8ce317d62a3c54180b3015e1b646748093011e1af444e841b0cd62a5c44c87b10d3a3ce469f8a7b0cb2195452f8a770ebe3c74411903b0f62222450d80a313ae083c10b87c911ce23ac545898f185a162434b836f10ce22a471a87f316fd1a5e4cf8a7b0146275c06980dd0c7e240434b84e9212d34fe5f58a8f19d22a5c30780b3015e1b6434e8f390c9a227420d88990f6245ec65a8d3f0f922a2a8bdc60f1436028c4eb8a770cc6297c08580e1196e18bc1ba89fb09e62e5410a88e7032623dc7a4c04f027134fe307864b0c9a286c05189d70dbe136c45488ad0fe61fc40db8b7f1eb234fc0858f4899d321c4543808f0122024c6748ea90c2e02cc05786d90d3a3ce48bd8663196229da8bdc08f0122024c6748ea90c2e02cc05786d922f31a7467b4beb9e72195c53d866514be198453b88990f9e2a0c27c8cc117d540fe16289aa9fd71d7c5f24fdb819e19fa7aac8c11139333e3e48cce9adf05fc20b497b885225ec1ba4d45856207fa672c091011e024c34486b11d513376344888c97d7299c5f58a7297f305fc34149858d3a32c2037cce500de3faa457c3491fb501be6728a8700de33743b58a8b0ee2298c5fc8107130a29dc50d80af015a028c4eb8111022a044c52f8155029e034c6a29179207630b44578b829a8b0eec6a248af88ce1fcc4574d458122023c049834f14e60f6c7ed8fc29a6f119c3f9832104820c1a66ecbf9020e02bc0568091011e024c5419179115a35144338cdd071e044452f8a7302aa053c1ed83e501a634dc7e14cdd99ba29aa6b6c0d30c7135166728a87150645e44c28a7717f222b44548305036e286c051862716fe3f4469fca1b13ae338608983931ea933766728c5190ea2a1a037c98514ee33945438bf901263374541917919c229ec45487e900de314429e406f820e02bc056809100de1d0443a863714d6146c088801f14be29cc13183e502a9338608380af015a183c27c8d4499bb261453b8ce5150e2fe450d80a30122275c6708a9322f222b4454845b036e1fa41828cdd0f62223c446841b033234fc53d860f0d22)))) (q (q (ReplayFast.packedGroup 6 0x1eb43d38315058d47fe0118017002a00644d751fd91721e9a8fdc313058d47e64388b18a3ef008c89e8898a3eb008c4688ea0a3e709143ab872c933b0f9c46d899ca3e3008c2ca807902b705c433f40d99742239c06c815b019147be1118e82a34307148d051ed8dae212c36a51eb881e1eb28f4c6df1969479e0d081e8a3cb0c6c18987a89b231d7c6c851e383361b628f0c177082d477e15e87a8a3bb1d1c56e51938f1e464a8edc5b90b821e9a8ecc3bd159d475e46f9162a27f0d3489f51d5848a091c10c51d383ce1b6a377c6770ce606d437751d18f1e21828e7c48108fe3f0a8e6c34d10d1472e01188570c12303445151c98f6217c442b51c780460a6402951c588c20d341d051c3823202528e0c1df1f8546fe30686d2a37b151c56f51bb85ba0cfa8dcc0230d8e079447e885c818b03140b351b784aa0a9a8dac5e9188146ce175841083f707ec15746538d5622b40db8652a363008c2ce859502ee05fc03c8ba9012d174645688a90ce60c142e88ca8a35f097c10351ad8c16198436951ab8a5a1d2462551a98f1619842b951a795a20d3456751a596122c1455c8a8b160d468e58487b3160946860678180a33f1d243a28b2a96d7008c00a8b6a9b1f1b7c6c7519d834a11628cdc023002e006400a8a1ea333150c2bc857b0b7e147a8cbc47f2305465602882aaa3270144154519186323c4e0118f129bfb1d2c6fe405786b2015a2c1c26d0b0525164528944a31f008c0ce80789e3f02ac78f512d90ca44b289bc429226d015e13680568b0722942c14a0b8052282a5cac029172946363aa8d02a02f00f480b494586b2251276bc03b1dad45a62c59168a30f0d1c6654edd940a3b72509c7db142539ee2f68e7a9d131da47444fc98e963f224cbc0ab132d29fe01e8a7ea18b0f448624d2990d634a2818c2cf20613d3e1888f4ea22f080c88b51858af217742be51838046005c00a80191381367e0118d9e8063033c0184c4180463102789c0171e25460610484e90e3145fe2308e92a2f7006c1148daca2f303541b8406ba0d601aa8a8c7330f5142d600d80fea06f218c3164fdd94861ea27e8cba1132d3ce607083b506dd3b8e22d90b49c370f7c1c24dcd9be20e1a6c5c22f1ac70f641c04d3d91b63b0a67bcf2b19cb09e42aa4c51840608d261fcc3f0ae930b632e863a97df082431980d307112f1e16287a8952f03ec1c34a9380360412547c3df0cba03ec4864a8b8f66343a543ce5f0c552a0e1a2839c94f71b8c0f686fe94ef45443fe4a7381a629be20d838294d71fdc45583011355298e2118ee294bf0b5c5d14a1b830219fa4f5c3db20410a561a2829493af0d144f549ab8dbe1caa2c4c41b015b08241c0406f8f6e32f2035c7f3105d008e0568d63004629ec0358a770caa16240378a968b1334f405640b18f622f1a057c6591a3d028e30b80938d4232c2048d03706dd023e347868d174101b62878e1a80d702b453988df1516232c54b88dd151e008c53d8a1b014601bc32c8a5f015e1aa4355806b11561fcc3f58b7f150e3f4450d89d702220ef4474839b069e0d44473406b804629ec0478091012602b453988cb152e02bc3508ea90d561aa446e8a8f00de196452f86c111be2a2c3b28a1b0146116c453806b14de19f433f817f00da04441de8c0711d22dfc0bf8a1b0122023c4eb80930b3a26ac0f582c511ce104420d842f10463f0a036ca6f015a29cc4658a9711be2a2c048809314d601b4835882b0f6216744d58875058a02c2036ca1b01463212035c58915262a5c5458a1b01460244047806d00d6275c04983f708c2118c8308a6b1b32452c7ee8199111e1ec433f8181003621d416380b190361ea2057c02314f602b453988cb152e2374547806f0cb2297c36088df151616245498a1b0146024404789d7012622a44568c2d0fe602bc7548617212a2ee46cc808d12ea11ac8308e29229502be05688cb152e237c5458589152622a43f58a87115a19fc33e80b10f6237c405740b191521fa4048808f00da01ac3d480b1058e02ce00d8180816305fc5f740af88b602b44658a970f461044537887508c229aa056c589152602cc05880af0db21a7405686b1152e298c5458a73115222b43f4845b10ba1324533c7b11be1298e5398589152602cc05786d9015a1ac454b802314f63ce434e865914be22b422d866b0caa29dc05880a313ae460426584c90762106c44787b90f763e7c0cb8193027204cc024811114c60f4453540ad804629ec79c808f0122024c7548617016602bc36c86bd0cb245e2011c60f19ee339454b802322fe19945478589152629cc3318a77185e45ec31080a313ae460c3498d8b151646145418a6b14ce32f448e918714de3734056864f0a5a3142056c129015e02b40358107022e053405a810499ef339454b8cf7231722b48c4c1b70c99461e4eb80a31742286c75c8d8d115a1aac5bf4a67a0be41845338a6f1b9b11c46e64a838eca30bc50d80a313ae36e46038b7f1742417c3dd906114ce223c537841b05a60b5c4188f2b1506376c1c18a6301a618bc2a583bb0501461650d80a30122023c4eb809307a60f6c5358fc31b72301c82f8ba29b1716245498a73004645fc332866314ee339454b8621016602c405788df1b8a1a744568cb108b62a1c2648d8b1be1460e6728a9714e6162454991830d52) (ReplayFast.packedGroup 6 0x39ee18d8b7d012d169e96d93110a1e4b8497491e50e16145c2d38e7b08b64c7c991c01526254c7e98892e925b64b84385850f0a2e22ec2d3d1e508b619fc33e932102b206042cd89af00e6067c8fd88a10f52287c45c84970936169c6378fc2a6234794970931f1cf6073c00a80190d3a116c3589310a63f47949708697262a15a42b292df263e4c866e78014a63f1b5436984ad144d4c5698693150a314c6e33e867f261a06042b4856503361b5296dd1e525c24b6c974931d263e005482185ed25ea4c6c827531f8d3a4b8496d92e9263e116c990850726214c868288683030201cc900531fa5c24b6c97488bb2639413e82787a6a63b19f433f905125ea4c6e2b4863aa6332c3c572834706dd4bce5a88b6716ca4bcc5ac531795e20ef455452db88a64b5c96d8e131cf619f2709c4531c261a0a98ac07724014c4e60d89cea62322b44e7530f802a17945fc4d15a49634522d3c3cb0b4e0e0296ecb0b16ce4b745645307a60e2c32877c4a721dd4c362dd84e30a314c2e5b48b5b18162d82984cb0d16d24c1e565858315c54c1692583869f0b3e144ee5303a58a2ee454f4bff97fe27b2980cafb076e2b9297fc3cb14a54bf635f86c110b94bee270853ca5f30f7c1c152f7802a00825b9cb731639384e00c80151c26147a97ac0cd25a54bce2a38b5ea5e315942df8520a5df01d403b8454a5db089417852eb96ae2b1c57a8e1715594ba60e792dea5cf079403c52e5857e081a971c4890916005a970d0e923ca005c0e791e5002e4b7e0e3867ea5bb160c57052db86361e9a96cc8df10b94b5e0e781c70d014b5696480fd044a01e2969c19d030143262f290c8a5a308841034cdb96ba336c5984c6f868e31ba134c20710e609a2874c59b21d14b3e1c08387079e479a966c60f16714b2e60688a0a593492c963c3cb07014b163078b00a5870f8471452c1959a2d545ae8a8b15c94afe5988b3f19f62d7295ecb570a5a2caa95dc381070e0f7c08052b9868a0e6295bc34517754ad621f8078a51316fc28c44b9812a026444488a5103a15143f488ab1152116c34e867d0f4a165430686d311c219fc31d819d2512060425c8410a56716b47cf4ef782ee069420b4eb79d6e21a42338ef6a56311dc6cf52af970a0e62888d11113694ab603c85951cf94aae3d487cb11fa47868ac91e0a55307140678126a54f2d6c3448b42a54b01d403b8456a547237c8e952a18e8e26aa94fc45d08be2dfa94ec22f07b20e2294dc421161d49d600b92749f1f237c7c752998f661bfa94bc331252b11e42655293867a1ddc154529196ce0edc20d80910a2e3034590528f90ba215c18482dd0f060cfa946ce7d11fa413a927c0792496493a945c221236d4a2636a86370b7e1832646c60b19194a1e1aa886898a720a4629854c9d6308ac1c4415d82ba3ac2942c3d3075d4a0e02a82a0827b18fc09e8636a5031b0431b527787ae123c08e83aea4e749cc93b527f88e2104a93ec60d0db949ee60688a2a4f30c3442e5277839e17b418d9275802a00644e752738bda073c18d8016a4e3109471e526f902a204c5b5526d90be215c174833ea4d724ec48052698b3a4802933c767158943e62a890f90aa94996029857a86870aa415382e50685498e03c85170c6d498630686d49b5b36b408080730469359e1e28d66a4bf0b941a0525d8bba14f292dc6590c7549667158154a4af08c48aa8716a3e31acc8f852558666216a929c3e503ce0542928c2e308213fee86a8ffaa49f03dc1c1524d8d1219da925c443088201e2924c67f0cfa05dc923c59500f1491621e890aa4870f348aa5241954248fe1de8ae883871b740e186d2a47b1d9c414523b880e100c1a98355084a108c5cb52398b761eb2714c2210701023e6c6808f1c5248de3f886a5115138a623290611c5236648a5408f9b1a41844568c350d4e36645bf808f229548d616080169d43230c750426184c2094c3cd485190a21b5a919c433086201e2918c8a1245f10fc916c43d00f1344e1c08d13070d48ae8948386a283234c8a05229858a081a913c52d0d422c92654c8ab186a32a2912c2b90821488e5c788a0a443200c4028014a43f1e9c3d6831510063e6a90ed21d15861d545a6521d8e8e1d84562516196a61d845654023804645825d4c023175145260119148a2ab008c8aa515b8046456a89ec023227945060119140a2af008c8ab4a178046285a007c023001d3fb60118fec8b4f008c2d3500f8046403a60fc023183d40e601190389737008c5cd4efd80463bf224ac02309293a160118e849d43008c7504e7f804639fa747c0231d1d39f60118e7c802f008c00b40158046005200cc023003131960118c649ba3008c6e848fd804623f261dc02318751f9601187e4981b008c60647e180461f825e8c02317a12f760118bdc80a7008c02940558046015203cc02300f12eae0118baa971f008c5c74bad80462eb290dc2db21e5486630986151709485e3a3821717c60b6c1b652158eea202429c8740a4272d244ef8b68a4231b7c3a386fca41f0bac11b4f99804600647cc5153804608bc8a9520da3e621941ce515980464562905c2ef05da0e22904c0f707b60e0a41ac023171e1ea2017c835005d3e6e01180191f3524160e78904a40f007400d851f00ee08da902c63b0c7e195428d52038046005400c910ea403)) (q (ReplayFast.packedGroup 6 0x4d9425983aea7cf19fc068869d1a594f5e998923505c24f5a998c7a923224cc440d53e58d6644229f1c87508a24bbc86e88e1116a1c2c9f185190f36440c31a9379034a03ec2cd860d03854f8e228870b081615a42b293650dba1acc35781a308aa070c170932f079e1ea409d9191075d4f861ff81b302d14f7e5dc8aaaa7672ab457a92bd1991478e41782d510513ea62028fa9080143768f186bb116a4ecc438809b013a1c2c86e867f0b7606f40bd936f012a1e9445982690f12183436c53bf8a5a1cba9d9c6bb21ba19fc2dd880126dd478e45a840b277e145c28a86b10cfe4f7c5c6860d27424ecc0c088cb23c54e8600a8175274201e29efc6b1118e353a9d9d3b31b3d4f765fe89e49aef067c6bb53db95d632c457953bf8d624efc45a5115834a44529dfcb8d272e144c33f93bf11664e143d493d900f24e849ad53d980e605d49ebc097058d4efe5c6840b117e206400a931aa72f4c3498a9399002d4dce9358218a69f18bc0cb862a9ec30d3457b48b59ec222d298cc113202d22d69a788b5277e4dcc4508899263a106c360869d0d5e18ec0699379034a16548288079201e15ac17382eb05c24e5c3ca88350fd2464415083b111524c629b9c51f08a601d403b868326e606029ead3031cae4f4e59f8afb209a2aca981d30315cd032e0658040a7a30fd452953cf87b20e129e2c181246a17b4340534fa69e3d8635993610cfe15a42b28f60a69f22d49df8743278a1a7435793970f2615a488884e92732114c888863b269e4f2a9e6c3af10ed4f2e9cc8595270a1ea415b937ca7331e9c18a87aca72f4efc9e286af116a4e5c9cc879d0ad214449e38015002e47fc93a931308c24f2643a8a22a78f20549c287a9056e4df431d53c58cfa4c7422953c3876e0f0c54e53c1960a2e2457853bf8d624d8433e867f0ad2159422986d5037a4c729ded3b90fd62bd49ddce4116114ee65838e4115e5444600a9110a69f1fa4454903596aa40d49a75111a336460c00b911124e94ede1288206a76b2bd456f83b706dd4ebe00a93aea76720649d8d385012d4ebe8cd9183002e26d401093ad8f6648429d5cb3d15c6330455853a996c22d6c5b4936718154e9e10f8206a74b026c40d936ea747026c40d53a190324e7e15b87a8a73b05ec04a539b8f66431a9ccc77d103e414428d93610f4e1a0c03a881503924d6a9cbc81f0a3e114c03b87ad1fe648d4900539584560e029c9c8e10db206f40f4539195e2151c57a538f96324e3658b8b1f2717151c58d53898d661abc00b504f9cda2c8245acccf209e22d47f990510ad2392e0ef9130916b392c45a538788422b3a9b8cb0f16d22b94709c421080922d645a93710fd2201440192751c26307498e5371a6ee15942b4904f26e214443d4863b26f2166c9c2937d05ba4b629c2d2350f514e0e0e680d0a703387c42e504fa09e392e9a6878f00ea01dc2dd851d26c21a0c9bc8ff31c96006c91087ab058e18ec19992fca6ff3fcc2ca936f26eb1acc33f536f82e205ec9b78078a6e3114c3d3504fa6ee15a49ba85110c76413c9b8883b0d664d929b8c6b326e1413e9bb856926ea18ec9bc859b0a22413c9bdc8051b3d413e3d4937b246a4df415b904f23354df603c82c701e6025a9bdc0fd01ea01e478c8a26a6f319f49b58682a6ef41443cc87ff0f4d4dd628f845300ea01dc33e86831c964dce00d9200a09f00547cd91ff1f323f0c4da932d173922d6400840b171a413c2b288b5119222fc7af885d0d760cd43d48017058d22d6827878f0aca15a440087a70f521654229863b26e222d442e830923754dc633f931d231e03349b7cf190129469e97a8386a09f20048274d9d9b3a469a9b6c46115d94dae0e492f4a6d321d43cc83cd22060a1c1d75367961a118457c53658ad215943695363869a11846e18b891d823cbc7e78c35084a2e0401c8ba2a6c3414433e535f842a2b8a9aec33510b94d6e00a8180a6b30f741c153578efe1e2c28d535586260c34178535395e20edc56d535199ce2cfa9a7cb5516c634e45b4534d8f061e3c28d5151857a45429a5cae315f20a545585349857a4d1e40087a8a68b479415e93438f521eb42cd881aa6830b841c3533f87762eea99ecacd15ca409c559533b8c1e2cf299ccb01167e251456b5337870e0e041e781009cf7027473d533582222a7a999d24b25394cc61038096a3a7232c8e9532f879e0e12996c42115a54cae36f8d38a653034404a52e9a4960e0a93cc31b24f14b869259164a5bf236c7af4e7b813e126a2d3cce71669102e22d92e10b4e39ec38591e525be143c974932708164c3c04c932288174c9c8f28bc3249219fc04c82bd08161ea4178883f0e66206a993c8bb24920af445c87a8a5bf39ec8f285a725c2116c99392df039e4c3c994850926254ca696f81cf23ca4c9c970845b261a1e9c2f6801926454b7e9938e7b23ca169c970845b0d2e2f0c33e92df0132273c986876f0f024c468c18c0b004147ae8ac83869cf74c9c73d92e90b4e4c448f2930f25c2116c8f58507262547ae82891eb0d054c9e97485a72622479423b86b91b3d4c9658d931f8f662c5a960d2c116c54c462d392e10d2e2f0c92482bd26221ea469f89cea6234b842d38bc30d2e11dc5134e7b8b4e4b8422d845325ae2fe433e8e7b0f4e22f42f6801926254b6e3c587791035) (q (ReplayFast.packedGroup 6 0x5060a0832b282321ec44c537da6fa0482a07c34d2825501e9bc863aa7df025c04c809522211de62a38b0486570504a08832b0cae18ec9f78779280d4fbe0a094110cae18ec19593ef0f16501a9f7c1412822195c31d832b27de501e8289378a7df0504195940f09d21d0c3c893ef10de46945aa8b6916c62b34a038ae4a7df504428881410cae18ec20580fd00f24fbc1ee924b11ba13141728380a7df0504a0886570c7603f48b9856510f6070a8d2d3ef27964692a08c141065614743bc878b281e114c69053ef961a4fae5ad8b611dce2be29e5c945278b2b7c56e8ee7159d40363f5872e86574f1428b81410f0a1e1c3b6877f281e50449f5865710de18ec874832b0cfe1a74069860d11ba4fbc36e81e503ce03fc00a93cb0fd222a45668b3115ca2bec5598049076640329f5d411278a145c0a087850f0e1db43bf870b281e195c874863b0c1a21ec87493ef0dba06840f480ef25064fac4e75411a78a145c0a0870b28220f749258380a8270ee45df541182821db43bf940f282234869cc90e91a4150460a0877f0f0a4f1428b859b0c1a21f443d863b22e603f40e153c582821e143b6877f278a503e4358140a34b469456854078f663bea975d2eb15bd4d8e1c3838107c60402948cb8915ed43769968afc916b02546cf4141a6c622d43b8876b21ba050445094072521503639987a6a523228444c88d7281a145c8079403161e2b941a3929110ea2beaa06d30d10ea1e9c3f48b212817370457e5363916a43740a088a1280e1c2c205874328161e0c9e28517114230345908afd114230349f788771632303480790e904da106c967869d0cfe44640cf935b26c602d403c82b707620b2441a87e9146a2c445698c7f11c6364aa05c8991142501c469879aa8133b5c39654078f12144c3c0900f181a5016590940395fa50064a28ad2a7ff215426553fd8cb245ca9facf1316d60eba257c385095e0e1a9f9c0d3070d4f768f386d6a78f3e149f853a59612251456f5397819e01029bec1cd038a1a029bdc60f167d13069de88a88283130445a90dd02821dac43b44c1916a130428b90dd02821e0c385840b272e43a49bd88df25924f1c3d49385274a19fc9be8f5f05c20cec363c6c709914df6163937d066a4bf431d53c78fd2201491091ff24ea3e6c7e1805711554dee874937b0f524e149d2867f262a18ec9e58d9ea62b1b0435f9314a74b4f6474282b726b54e5e45a84c10a2e34540a05315a51e1ea27c6cb5d277e2cc268ac6b30cfe4dbc0de883b19df20f436c44c1916a05043c0930d262a1e9c3d688031fe648d20a0d0dd116a1c2c677814109821dbc3b8881f272e145c9fa881f0c1a3e34310866b0e661ea49c282ad1a2a367498492dd1d2a4f749d2867f0d3a4fcc9fe91ff278e4f5c9e586c3034e01e29fec94527f7390456753f39b3a2a545878ae526e21084697818d27e54e969ec807927ae4d6a68acd15260a03f40c089af139e288c9d2867ea7eb22d4260881f0ede4e5c28b86b30cfe1ccc9b74f8da7c63e329f6c07927cb03e492d4f8d91c23e3432c86d2a7af0adc19682f09d8b0d341dd8ec4a74b11849895283a46a4cc2260d0dd10ee050686e88b50e16102c2608875278a050428b879b27d24fbc941939304c248d410353938082010c4f9536384ae0ebc06780411d064e1298dcb21259f22a4794cf2916350cae9d292f4828321d486e88e1098233bc45a870b08161e6c9e2851727d24fbc30681410c6a19647c686c31b3e4e6433d81a700f20adc19582f09f1b238433f86d903364e4a0a0c63b0dba479c0a080ef02760ebc13080428ad70f341c044c199de437445a870b09d215a42b285150ede1e2428992cf25924c243c485130e164b2428a93390ede15942b58569081613a49f284c10d3a1abc3078ce70c5e4d3c348802701a63e4c705864b0c9a041c7c683b1025a054c1d7912704ba3ec27c6d31b161e2b942108f8ca6371a7445487e90f4e4e1433d80d113821fac01044c18aca15a49f285130a2a1c2c9b286d503ca130403c82f1056e4c8498d52cf91c21b7436986b30d5e4b3c99c930925ba339c3488e970c1e1a746148ceb1c16192c317934f020e02dc0699363161e4cb47c653638d3a22a43f487a7270a19ec0688a269f1b2a545878b5d15ca2b342978f7899df437445a840b0e8633bc9f693d70ede1dc440f841b09d219ac9cb86210a2e492c6ce930925ba3a549ee93630cfe1a749fa863b0d861b0432c8bfb07e64fcc7c684caa7f30b9c22b53638836224444785b51b3a19ac0ac8bfb27e6065c1b78ae515a24d8c5675397a61a3fcc9cb53f79c822bda9facd9d0836034c0d2845705c21ea43f493f511524c029fac8a906de2b929f9c88f112216d47cf87bb05b22bd48898adea7e339747cf53c5a61a146498a87a70f5a4e6403a801b278a027440d53eda1ba33bc97793d70e661ea41708079033e19fc9f1c69d209d4f5e67790dd10ed33be43a93e321ba22d43858cef0f364fb495293e927de4f5c941c3d1002a095c862833102364a0a9f7d3e90d664e9433f53eda496440c2dd937899df43749f188b50a2a1e24289924b267213a49f4860f0c5e034c67753eb935e25144e453e98b361abc33e4cef8c1e15a42b293e50f121c2c9eb801b002a3ec49cc93e902ea19fc67780d0a7d3102c9f3867b2342) (ReplayFast.packedGroup 6 0x5f4a1f91f0a88f3fa420c528588e24a12a22c473234d07fe1058349047e07faa21c1e710a151067af8078a56f0bac22c49b19392288c4e08a1d13620eec95b543f85d61052a1ec01902fa1a12a1dcce7166d50e626382e7099550de7308b20a86b45649b15433957e09145765431813a4aeaa17c6df18fd50ae19d923305e150a657f8b0119f62c1aa13cb17282322349bec7b31635220e264888309854d5e5868af9167a0d3405053318cae2142987c6af0d66006296dcb3915ea41345565283885e0f74916c411061213128d3c3350991454683582d31fa1446688c91a690a3214436a4f8187762bb20a0c14109c60caa663caed198e2a9245bcad7042a2afa3b9c8a10a1648b22b4c1111505121e10a8ac8881b2ba41dd8aba8817177c2f6885c86573fcc87493990031050624381410ee60cac5e1867d0cfe49240be840d05d621ac2dd93570b36050420592252505102e2dd93570b36025c45b87a88657121ca088773028250ac8a8840b02820cac2dd867b08a6414491985691f0145462058141090e0cac3c2942b261a16ec33d923310fa3e067c081a50c751dce0a0840b11421dcc4859248916f206c96d876d20a11dce243886b0ee6102c0a08e09090e22dca138bf910da4fba45bc77308160504243876d284e34823b9c40b02823824243877f02821e2c8288bf9136a1e344d88773138213a41958d0d1391121e8a8814108164cc4243930f116e13a4a1585bb245e50a498a941506ad22de8a88487261e102c0a09331285213a4874937d17f24aec3d388b711460d5a9bec40b0282509c998530f8816050499894290d3a4df4987934d0b762fe4341840d0f561fa440088a9139d4c3e9be840b02824cc4a14848722a20cac9875429a2ba19ec69d537fa226288a987c4e9285619ec20c82c30f4a50a49bf930ea6fb05042058e0926f94e0ea0d92ad1a1649d29bed3310282102c9be8801284e1e9a243d33122a2050420590e9090e1e0ca17942b0b761ac498ad42b0cf634ec34e8419057a0b0c03c81a5262a4e0c98753159382008468389ce890f1c2c99891510282102c98a94310f02121c1628e2d040d121e874848726fb1a74a13937c890f1a7440086bb282a1e9c9c289c11362272c33d852d090e288c8f98863196150c698a90e9266245440a0840b285f1ac4a16d2bb284f19ec2095315a662050420594270f0250ac2dd930d285619ec20c82bd0f4a01e421981a5262a18eaa15d4170d05509e99891510282102c3cd85690aca144c91790e90d624aec33d8419057a01e421981a311c21b72a0ac6bb02fe2ebc9875331a2a2050420584e90cfa19fc92494150b76166c15e942728564d3420882bd02fa2f0c175933102fa453c9d78f98a857509c195814124920af433f817d0cfa166c8a8840b09d210445e182eb28523a3c7418016a85327244da89c11a1a26c2a13c14124920af42058411028219f42cd867f02fa492415e87a923221c2c5e18431243e289aa12c80f11924d72a11c8a70e5d50760be8418a82b05049249329887a22828a8c141081645443998e8ea2a305040918871103e102c8a8869d26fa16ec33d841308320b8403c8433034a367c0e69328a6fb2fe49be515182824544924535f8766331a912d2e504be005a90fc2b9040d271e9af8aca8973237c6e2432b897221b419584b90cae18ec07a80fd081621ac9fe8141138e31a490f90510a3601dc2df915d27de1e3446c82351bee070a90fc5110f16456403c922527dd271e385851710fe456a429c42f13d512e619584b90ad2050431a921f26c21a748288ff317f21abc4e386b110a61e74a11937d939e4da667f88a8938f102c1958141097215a431a921f27fa41445fc937d26d24d848ae869d1396271c4e08a2326ef04446de521f8e16145c8f548538eee4dda25cc32b0c7603d407e80d322e60504205941d06f212e43ba877720a2146c9b08ff30b7e21d44298a1d1396271c4d88a23022245b2429c6af243e005c4298335038512e62058141065631a41bc863b283a03d4a0a90510f3a4d847f986b10d5e508c4e58a1f0042273c25c87a6a847088412a92e486f318eca0e80f522e6508ca0a90510f3201549b08ff30d3a1abc1bc89cb012e271c4e08dbd0222288c1e693f486f3088400b82bf04a20ccc20883790541505631d80fd2829508ea0e80fd0f2650562889414a83b03f428b9415a2b25036485807882930e1c0a48380a25b0824382432ba25a0caa90fc01704be0afc399831ca25b0504205941528190d5e50e8097013202549d7432b8656147c2d0814118d21474205941517f20d642748743284250743c783f70cd6457490f8a2b138226d401a8977134e287c36f8ce70c1e1c04349862f042624040348cbd10d226441ab90bb225950760a0840b282a0cac6348bf9283a45749f7542182fa1acc340541d8d6219f2195c14108165054195877f0eda5072a0fc69d19f550765fc886b28310cae0a0840b282a503419552e5a5ca005a195c70b0282102ca0a8bf906561e0428c807517d62fe48ae8a2697d710bc5ef8beaa8372004956432b8282102ca0a8bf9065650668ae809925771e9c9cc881a86570504205832b0a3201d4205941517f21e6c38592bb0d621a04a0bc40d0f590cae385851322b20caaa0ac5bb08a64564385832b8822104c8f582bd231d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c9f593cd26861c5c1d782291fb60082a31d0611d3e223c4468829133e10942d68f45132626546cc89cd17414ef6a2a8f8b1b7e21445838b090fd6517c454869d277a1c243e892c915f94ef69e68717046208a490089af0b2a487e76880789f1736fca2a885128be1d0c7c58789277a487a9f5c7090fa245529ded3eb28c64ef42eb88a728ee2bd43f58af2a8ef1fa41a68fcf28ee1ec481c888d030e43eca3f87eb0fe62b1459b83bb0d223cbc76e547f958e4cfc5ab5477869a4f3438b87a90f4e36041188229055a445c2ca841b080e025c03c815901e203441c1810707623b02a31cb89115622a455b8a2d13d229a457a8af308c6408c82a9463111e2234414899f084a16b475c546395e62bd453489e9145a1ec43dc93cd0e2e08c411492011446165405a8079030e240476588eb26471b94394521f960e2c2455c8ae728c21fac8c68865243d3e2e6df945510a2517c3a1879b28fe08bc78387170fa24c8c9de8f8b1e514c8e4548dc11f171a74a3193329cc30b4c7654dbfa8aa2144730878926124c8c83b9339128a28a44f28a6526124e946df860f08c6119461790611b323e2c8a553238e861e249d2945f160e1fac45488ab03764c8a9a1cfb128ee09749a15323a74a2c1c3f58ab915a222ac5368a3113da4c8c1c58f6520ee4ce4a4087b1111e22344158691064244daa40c71714861ea43d6859b10360bcc6425323a74a367474a93cb243f2c1c55c8ae70fd60914454839d0c921cba730d45510a21e6c7309481071609b43a18dbf243e4c8aa39d0c715a54c8e52a8a9116b62cbc5b087eb1eca51ca6dfc8ab1b7e0d1c7ae521fa8be5154428879b1cc252041c5874308b6487c45492cf1eba0f441a38421218e02c43d883c3279a1c5c1048223050e0dcc99183af01a6046c083863f19d62a9290fc45b04da1a744538697243e108486380b10f620ec438b867d0cfe0824111822d0b2a520c991521f94ca28a456e921f15a902c686380b117d15206136874315fe2c2458387eb14da28c41c588ab115206ec2968c7f0d521cbc373830122d53986428879b28aa517c7309480a43f1aa4a394e619b3a36fc22d93671cc2118457a8af3159e1fac21090c711521ec434e93cd0e2e19f433f8209044608b42ca921f290705d403c4dbf91563d747b48dbea9035154428874328ff2bfc5838b0915ce1fac4558d538a5a354c6fd547da31e18faa3dcad5076e2baa700cad7076e2bb2428d45528be1e043e3885116ba2cc47008717046208a490085950b3a01e44e790fb02ea03c459f80d1020e50fa700cb69161e1e0c3e3945f15ca0d1c210871716ce2b3457283c11c0151e61c18443163927be1dc839c90a3517c4f787c70e2e08c4a2a82292402165403c90fb0b3a1e0443b947913822cdc0ba80f101a2041c1d3811b19d60e0c334869d03462142a3cc2310f8e08a4900859500f21674a3c88ab115a1fa434e87a927b219faa3cc7c72402165403c859d2892116ca33817501e20344a3c83a725d22c42a3cc7c724025124a3c5467812a519aa3cc59500f216748f8946702ea03c4068867f020e51a634e8dbca8cf289c04b83cb27e943ee07e863e9da305d433f49efa8aa1f1c3c189ef1da22d9280cc8f31332519a768cae116160d1c2108ac900ae3602626c197203127bea2a87c70f021e0ca2f874313dd06be0dc81ae93df19ac4f79469189a2a145248a0516b62b1456e84211a5e431c02b83c11da216d445588ad186a397487d4c4d871619ac6268a2514c22b2c55e8ab5084234bc1a38f6528e61fa43d482ad28ea10144538fcd031a36f449381b0a8e714b44558c7f0e5e118c23286e722d531366269472a8ef08147d8547588420d1c1ff54739156116c232805714ca279456a8ad30a5a31fc7b28dfb0e5e1b94083823b1dae0ebc085947187a62a6a4f7ca3114da2bfc5838ab928e20e2c6268f650a5a37ec45588a90e5e06e44f754719eca14b456883c114da28c44f68d9d15ce2eec79791f308ce51be6a8946d8dce40b29e3c5b5278d51ae1e083c5153540ce1219032a8d331344558b89156e015c5674c4d8fd231320d7c1af026d519e2a885530b5617e2a32c6ab1161518e8c7867ea8c32ae41dd8ae6a8bf1c1c0a05459a46649faa2ac37720721f4c3e8945502ee5164a2ed23328b71a0c3d18416a8b32c84a2bd2cf0d3a4922928c43124a151563e38376a8a7203c19a831ca85b14b4597537f901a21727eec78310763f72991c099012a025c4e493f526fd4c568ac841286ef0ddca2990c92576167498a845b23ca073c00b9322a62b432495d859d0b2a4c54a16545382820ddc38b8bc328a6089c924545382824f3404c8097103651463d4944d857a49229e6c59d09ce1e9c2f592baa707457416282070b361ea418c881aa62719fc33e81770b2201e290fc9c927264dfa8d9c4311c5a487a2b6c6d90ada1b5a1bbd449217a0ddc93a86b3289242f4840927486ef46cc85e87830282513438b82310452099498981cf039a24141bb93cca6271a7485e944900320054989845b270605dc21c8412a89f0f6c927544d94b61ea4a25c7e918393e6600a8f98a36705048d9871704624922a1fc60f1a9546ce85e94490f06050438b8a430f521eb43f488ab08b6290ca1f91b2a17b201485e51b39486005c8d98232a893166c40187a6a87f) (ReplayFast.packedGroup 6 0xc0413d54858d3a2c64a1dc60b1c86237c9e68803100a460c770c1df0db1390e3e58141200d355e59b84fb0d2250ea41fcd57019e1e6441f8acb157e182c53086df0d3a1d0c68490071576237c9e693bd0fd20b2495188aa907f033c3cc860b1aae1b7c34e8d091c86401c85f8ee1163e1d0c46f924b279a1fa441f8803100a340c8cd8af903be335aa41c2430fee26aaa40c5b50df93b863a194811dc142fe3059483078a29c485f8a5ca90702a405287431e8609fc104824514d24b2453854819c661d0c5358fc90dbe4fd460192a3186a51da9e6c60b11be4ef43e68f5ea77b01e40f2856ca05b0af403c50078f963e2a770ce3314d63f2460186df1dc222ac3f48c3514f24fd430586ab16fe2e840c388fd1626237c7af902c9dc329e436f93f51806229c0dd8d0320aa1ca42e9808d202e190c4ba886906aa11aa719c7bd1c664842721c7430dbe4fd4601881d200e390c5718b3d138e0f049de90a91c7e1c043fa85b309e61aac7704e438e861b7c9fa93cd1c854fd601e803b0e594f367e492a3186a1b7ca2a8a6b180651da951c6df28aa29ac60188a713561ca401d85d328ed401e53283c12109390e3a18a6b0c161b7c34e854515ae22dc53c83c12152295c75687010f622c0480387e91626237c7af92489aaf033c3cc8b4d1586355c3f08b169aaf2d4c6ab8e43279a1b9c37288630d563d9495153cd85e61fdc455845b08c6119c5828b1715e210bc5c59167079605f447e944927e94a8e3058b35148a2a04500869d0a8a35442d3897d11d6019c27f862f01ae2c5c55490bf8cc64a8a721c7430a8a28045408a45166a390c45587f7186a182c34e85a705922c5c46f856d26ca079447e902d80f23e2e2ca85c48b4f2cd45228a81140251dc34885a71ed316cc4464e43914e06ec82a872b0e52090c53f8e431ea2405c29788690176337c9e6862e9aaf2d4c59a874315b6355c3a18d370dce1b944328863078229145408a010d3a15143358f69114e015c0dd8f651f16090c17c90330e5e09ec1088649205a23d465e804d0d2232da816c92511ca05ac85f4d37885234da7b4c3c111563da45dd8b170fd22c1457888df08e2374415e856d03ca4ab27c5c6e710ca015c0dd808d1aa225d4816846a9aaf2cd41e08a45150228043358d57115630d43fb86ab0c1e02846a888f306920d2c4c8948111d6019c213821121763e2c44854818d5651dc032869109dd355e453872b0e52090c2978d56a8ff195431b4d098e8613a4684814086f3195431b850706f1314616f8c50a8f333ac050860f036e03043258393011a405c4ba835308d551de3558b7f1742518e34990d31121515627d87bd0df9500e3f08b18a7cf237c646c1e719194f3634884fea77b08541e0870109e638fc6ab4ee1878236644d987c500c6485c1a58ee09aaf4154394872b115222ac2e981bb14fe3b5c7a88d56a687234c45152e1837a495e0cd81e8a43f260c27e500791521ca44558a7f09a2390c27e4f8d9586340c5784f8b8c520dd2796c07724ad34ae304807886ef490c977856a819f033c1bb87e591ae1f921bbc377164132fe07a863e86ef517c06787cf0e2e0ddca2a8d2b044608b490085951fbe4b2c03c819f1e5232fc4544d2ba8be033c3e7871706ee515450b87cf1142500c17587cf0452403c2ca920090a32c245c48af486ef033ca2f87d906ee214438b8231045248047ef8595201d2146067945f0fb21c5c7ee8898819f517c7c59007243e033c80387891f162da4a2a8b0f10a22d8c5ae8a59142a2a54a2f874315ca0d1c83090c71a5e1ec43dc8d2b1e5a1fa43f787ed0f520ab49b89475036606345d14f2d96622d742968f8d20de37ec11d869d020e0ebc22d8f2d18dd401e7c580cf28aa21445ae879b200e4b841e58b20a5c3517c9f593cd0e2e08c41149201139e165403c90fb01e205d49bd93e6a00f2b345b48b0f16c62d9c52c8a15152a2b941a383c108420dbc83b933901c6036c4478d2f0f7218948038f789f17033c5b49455161e517c5908f8b1b7e2d9c572930101613e2ea2a80cf161e2bec1a6885116ce2da45b18b5d14b2285454a879b159a0eec5dd845f08ba41847c587ed1b32452c83b8b3f248f1a4c3488cbc9f172d7412283bb161e0d343a1839d1776117422f8a15152a386498c872e819f517c7c592e1243e033c9708b5928be21445b2945516162d7c3f58ae1151a294450688ab1eca3f3486387b10f761ee438b8ba1044608b40c3924724014b867c59455019e2c2c428894515c24b841e58b1ca5c3033c428945516162514570945f27d64f3438b82310452480450e859500f203c4a3c52918216405a7c5c0cf16b221445af87eb28aa4a445854dbf87b23bf2067cdbf1f16517c067921f879a3bf61178efd0e2d033e9de8dbf1f16515442880cf0f353f6e08d8040819f1514a2f8fdb16b62d843f588ab08b62c7c1e59077167a183c9f593cd26861c5c1d782290196010406793e69fb7517c7ed87e928c64f3438b87a90f4e08c411491170b2a01e490f8097259e03c4970521f8e2e08c43f487a70b2a01e411493cd0d3a487c3f58ed11381518e38487d125923ca290fd3cd0e2e1e9c11882290b2a487c0104fdba8be1d0c45588a908b6118c232869d1fb6518c3d893cd0e2e08c411492010b2a166c03c8ed128cd3f6e34e945f1636)) (q (ReplayFast.packedGroup 6 0x237c2625269907e401c07f88a9115a1fa422d94a529113b461448b1282b710bc6b140ff81fe2d9434e883f02b649a45708ed116164c8433f86970cfa165403c817102ea2874a5d93f78f62431a990c0cf0d3a4c82768c69d24921f3419c94a71da149a60ad869d107e1e3c06792690cfa4d842ca9496a4d320fc34e815b24d2033c990c7cd1a2949a6803924882b703fc5b280cf16a22d6441f878f165a1d0c59d93f702b62b8477c8b0b084213e436f88910d221c045468a0d14a219aca64415b8d3a531407f93f70d3a4c84934814102b54c8607f883f0d3a4c8458e53f781fe1a74a629249294e20fc19c8ed19da210c458e50078f9a4fda768c2bd1ade4e7c50e415ba00e01e40ad8ed11439532627c86df1a6e083c65e8ee5131621a41a588e50a4e137c2e78586a98f04041c44437886e4e5287cc8f7132a012c87c54c5908a2a1e42389c111f903fe07f88fd108e211454354c3833a52b6828863e950f1a744e0c6d9033619fa07fc9c101fe2a1c34e80cf24d20504803807902b63b444da49c1950e050434e883f0f1e51f44e094aca9830d1c10789b710d23b942da89b30f8952b68f48b3d165e2d6c36f8feb05b22a44508881d200e52b403c85b5030e3b7aa3ec67f0cfa1654a3e54bf83c601e24e0c0ff150e20fc3c789c0a97b3be465e49c1a4d2050434e900700f23b4434e815b0e8627020adc15b29775124a5bd4b7002d52e69a78e68a4d3007c93449c19456270401a89cb134e25dc27c86df1c6629ac354870124220b64a3b54b7900a4e12a2ec8df18292a1e07f869d019e20fc5438b53160a2a0450082c9103a345459a945d15b634bc8638d370d223f02a2ecd1526422c5a543c0ff0d3a033c68a8a86a443448c31f4d1580ee19fc34b8d1525ea4812543c0ff107e4884039869d28ba19fc9f4817b150e4d6aa2ec69d0d2e0ce4039945d11be52dc78c9449107a201436c81df002d52de04a8a1aa8bb1144513939f843e0aec17852218d3a4884990c22b067201cc03b83d911be492ca5594b127ae0e249908100a4431a7434b87432442289c15d8f19274e1fa411d89ab1631488633f93e902f60054543d221273d26de5088a5516b62cbc59e8ae30dbe13e47f5862b041e185430988eb1dca2a1c4db88f50c661f14070945ca96b012c2aa54b38c1e2b5aa58c3e503ce1332a57c59d148d52b65979093167952ae46f81df182903fe34e80ff293b1f3492451e996b62cbc8f48b3ca857068c36c40ff819e03fc34e942aa8b716548ae542ba94e2f0c33f93e9136a05f4a4e40ff819e20fca2d869d294e19fc9f48bc3249205dc0be949d144e4fdc19c82bd0282401c46f843128560a5c26681e701fe4812a54c45b0831529e2ce9449217a50f2a52c0752559528e8f085950f5947868f08078a8b7050434e883f28b6492480382bd17322f0c4e0821f28562c62a2dc1410d3a20fc3c792490dbe401c34e82bd06722e64a2d8bc3144e087c78c82070fd208ec950549da17a005aa2dd23328b60a22a2ec04b0b5e1552a2dc2f11ade082410f8feb1395401e3049006a7ef10dc19c82bd04560bc2659d00f113920fe41f945b019e32cc4198849108a1ec45a8879911fa1f2ca2e8b1d15922d640f293f71a1e2b829fbcb0b0886335c9fb545d8d3a4f3458e545b907e32cc47e87cb28ba2c729aed15928b532ce9ae80cf0f3220fca4e94a315c22b244568cb300ae2c2a659c60b1c8648cc65988aca94720fc58e54a1a2ba3824a4fc5952465527634e860b1c862c7446f93cd100620147cc949b83be15b2a4cc7f50a621ca2a01c265075d4d7641f80cf16a22d6436f8ac90f322c7430588df28061acc3578f99100a4d72a01c60b1c86492c46f8743277a4f3419d87e9100620147cc81df19ae340c57b52ed85764bb241fc0cf0f3220fca018845108e526447e545d82ee5172a4cc6550dba068431d5403a80620faa4bd0fb00f150ee9199484a8070504067947f0f314b4e3e585950c0e14442e24391872221a285fc67f0d2e32fc31f936f25a532ce22d9484907f033c3cc883f217e500c5ad8b1911be50eca4b87b1109220cc456888f237232caa4bc8df0c1650ec35986af1152460c3f4935ca17f333c85f5493802a3e6aa48c5c90e514ad62ca86070b894916a4292452569430e80788a0a17f20fc06790bf166a29145408a011152317c45687f70c1e51e4390864aa17f20fc85f8abf0dbe298451289e12185523662f8eb9115937869198de0a9173ae4834c69320d1430e45487f70fea522a85fc6df107e033c3cc860b1c86430c1d883bb07820f14a4b90bf0d661abca46949314e142fe3058e43292242fc532549796262a942db81e722615236a49948ca92b492c263549391be182c45488ad0fd2116ca4781e52262132c3318335224d523651a8d9f0c1e30bc1798ceb10d222b40db948ca923182c72186df0e864fd4a4188a929221fa49e68b12a923317c4568ceb0c1e06dc434948d9aa203044908116a187033c3cc860b1c861b7c41f874318064fd4a4190c31152317c456948d0fd22cf45898e331f92237ca4781871d722e845808b7f02ee11a4a2c8aeca91f23f4a2050c3814a02a453c827f0c1e430c454548da9061b7c9fa8c0318be522ea3c88aca9134564a42c413082205dc816483f999e033c3cc883f2909521e79e88ab05f2) (q (ReplayFast.packedGroup 6 0x6840d183829a2b08ac110931317864fba66dc6050da531b659c8547167903fe9a880fe94370f4423883ae940f02f407340ff81fe281c3c78b3116d2286c34e80cf16aa2d9c5ae8cfb167e336c587948f0d5e1acc93a83330f1e2cc45ae852d0d3a1b7c3a1906f1a1232c432887e910ce041c63690c515ca4c042108d1506de2acc069865924a5336e50380ff14361abc359927506661e3c34e80cf16aa2d7436f8743291e11cc5988b5d0a5a41bc66d87e90476391a636d3fd0c6e2acc02a92fd02221ec457d83cd18d9281e07f8b691436033c5b38799159a47a45878a07291d48b619d92ec940f2d545ae86df0e861abc359860b24ea48b4503935d9a1251fa503cb5d14b2285454a866b167e4dec36f88691f9251549088355296a13cc4498425140d47a6a4780ff019e1e6450d86af0d66237c3059275066a48b45668b5516ba47a46878ae4a45b0cd43d8880525b147a635786b324ea11cc5aa8b5d0dbe1d0c217922d23d20f2c2918bb49437286c9a8c7e1291d42fe32e9172943742fc07f948d161e2da4a4780cf16aa2d9c46f91390f322cc450d8ae51a2a4d745594d15868e10845ae86df14b2285454a8743078621a466a92171046330c5f48cbd041e334250dcd15143531b65ae86df0dfe31b466d4a1ba95651740f28b5516ba1b7c6848cbf143542fe07f8b3f291a2c3c5b4948f019e2d545ae87430cd64d443c78b3109f242fc25c535191be2cfc5aa8b5d0dbe296450a8a950e861e64566856d03ce2acc9bd886928aa3f241a994b526a2337c27980df250e32f2a5ac6df10d20d4c1aa94550d2632f44c594a521762392943cee5250e2392a46c0ff291e2f0ca4686972466273ca2dc7cb28b55296279862310d20d541a988e4a91f03fc590548d97861a5c4e782c51c12105c0e3817711fa52eaa15c847285630eaa21c313082520ce2c688330b894fee19a8805237120ce41985eea6430cf4721932128ba52ac62081e51fd601e29aec65928853456721867f2466492c0cf845711fa34528f4c4c90d86079c0298d090ae947063078aeca17f17c48235007a46611cc2644ee99dd221a27f5c3d904560a827f0c8f7296926de17088a081ff333c07f483f8f7e1bfc2c3c2d7111d03fe41f8feb01fe26dc58588a9115a39043f4845b163a161c57b49b7907e1e3c7f580cf136e390c07f8fe1115222b43f4845b0c6e470458e4feb81fe033c41f878f103a1d0c7f58b27169a29145408a010a5a36f4083906f115a317c658903b0fee116c0db901910c6219c30d89031aa21cb4475892304762f2c0f68f9515e204ac09783af06e20f3456d4feb9fd603fc456845b11521fa48f489b7107e42fc8038b1f0b0e4d9a85fc45b2772161c58c50079c8622b422d88a90fd21d0c36f8c0327ea522c62f8d09200e42fc2c3935d29962b9c2968dbd072e311a9aed3fb15a142fe62f8ad329962bf2803c6370c7e03f447e8079217e0ce497e4feba3d226dc07f80cf107e390c7f5878f1fc2390c80388a9115a1fa422d863723822c7a803c78f1fc2390c45488ad0fd2116c31b865923822c6445488ad0fd21d0c7198c032916401c77c935ca91702ac052852d0aa54d7622d8e430c4219aca42841b111e22443d88f9f030e477c03c500788b62a6c2968dbd188e36ec083823b159e27cc5694fe1828241447f088fc9fd7401c7f551e981fe20fc3c78b2f23d2529456a8aff165229d451c89f518be532a8f4c83f136e03fc3c78b290dbe390c68491e8a4d311c4a1d51e9915222b43f4845b0c6e2c448e0c33d11be48cc26486cd03ca523a7f5d48923c201e420790fb26ba05024dbc0ff019e20fc3c787430cd626dc5068a51151a2d645a88b2d16ca2cec62f8feb09be2b822c3c3d1067a1e3c72188df099613140f281df03ce01e4a47805505d6180c15082571e25137e27c86df17ca515477c8d37041e32f4480898b1dca161c434834b11d6149c26f4feb915a116c9908b1c936f03fc067883f0f1e09b440e874324d253144db91c1298a1b7ca458a1114aa2cbc59e91e9161a2b8c7f582d92981522ea468c5f291628f453c89f916022b5ca65c347084238cc6978a63115a3f3475c8949032e06341b9820f1f51522e36f8c5f09f23fac0148e33196a2fec9fa88ad0f7e532ca458ad0a91b27d451c8a7515fe2c8c56a8e3314c634dca4654c5950a28145948b4d166e2d6c56e8ef91a6e22a44568305297232f44de87f90baa17346c854b999aa218c68e49b78f1e26dc8e0cb2719f62cd24dbc78f04da20743a186df2382284452a8a91165e2cf48f48ae309f23fac10b820f136e16d43e289b313723b94a5c51c18dbe1e3c3a18e43115222b4a6293f50fd23b4422d8c031c661b7c27c8feb196a2fec16c87b129962b4c19e923311be4b6420884c90c060b0c8e054cb9a6e083c65e8ee510d253261b2862ea98b116ca1d8b10a4d303fc41f9269115a116c9908b1ea4d303fc067883f298a49a4456845b26422c62a62c8ad08b62c5c990ce43292d49a6a62926901fe20fc3c787431c864c8403c818718be22b422d949716261b7c27c8feb005238cc65a8bfb27ea1efc75c8afca6430b2462f88ad08b64c8457e8b13146a29c44f88e3329154c8619c9320a98b03fc41f94a58f1e390c4568b1108b6525e19e83d911be492c2624e438c12390a990c3d90882) (ReplayFast.packedGroup 6 0x1ae435d90bd219522ee9a488bb24914ad6244848b1b3d47f635888bea2cf459c3cc8141019e4ad403c86b1118e182c4e05167819e459c3cc50cb8032432a8b3c801118e182c9c050cb802a289a6fec47f28a5342607b92f898c7120435d88be950f219c6fe429f819e200435888c71c8622fc543944923ca1ea4631847724964f3488b879907020a7c9904c63918e2004358898f90e622fc8fe91e50f52167433f936f081e1242146c7ef13560bdc41540ff8f6202b437f40cf819e0a3c5aa8b5d0dbe03fc5b18b6714b2285454a828d0f261e549ca916711ae318c5598ae51a1251fc59f88890e8619ac86587b1171e061c4c75395851e2c829aec89d113210ec80785c30b7a49ee9bc863e851f0a3c067935d0519432e46b8141219649ea9aeca17162d41ce36f9072a3d32eb444e507397c62e5437e4f8b961630fe3078ea4851f0a341478a1716390a3e147828d142e2c624c7c3c301c230fc4318865131d30fe5c986fd042e47a247dc8fb13050a3e07f80cf0f260a341478c3f0f622e3c0c390730a8a1d0c9ae87eb18062f8c9088e9f105228cc10b85ab1f154d7636f88890e8619ac5448a09149a34245f1921128fe085c59c91e989f62e540349479176541ce50b8ad29f1717248394c3f8282033c07f8793187e16548f48f8a987f033c07f8793051a0a3c61f81412596432ca3f88a1083648bc5508ad315fa0d1c8708b12a5472b441e18a9e9adf0af46b752538622081413552039a0e2d7a61fc0cf01fe1e543c9828d22ce30fa8f4c5fb2575459e1f2805111ae079c3318c8f0ada1abc3598cb9252e2daa630c2eb05ce0a8261fd167187e033c07f87930cc6459c630879500a20a3c1468141219648bc58c87eb2406113c0f181a523d2055a619c8ad186a30ca901c7eb05ce0bac621823b054247a61eb940aa2cf03fc58d4c61851a03fc58d88a1187f1ec458c80cf01fe1e4c331879500a21fac3a188290be21d0c36f87eb1a1230fa147c28d051e033c07f879507b231841108c8b088a22843ea8b8f0fae375c07893790b3a443a6ebc1771bae4782147c28d019e03fc3c9828f0caa18ec07e9166851f033c3a180ff0f2a1e4c14691e922ce01d486187b124060a3c1048be316310a3e226856b27aa1a7434b8075218611341c08387051e03c40ce910f0d0249163d18206a40701d4039924523c2492418982c50d5e1acc90151e9a2d6459e5c7814122ce22828b5c66307be03dc0f1890ca2cf47dc8078897219718147c55035845601e27a2ca472491355e447841b07010a3607f828d16c6033c5aa8b690f662d7436f8a15152a1d0c335903518623d146ab4fd197722bea7a2c28d16d2033c5aa8b5d01fe2d8c6188743206a1ecc36f8a59142a2a543358359111e223416b81990b6234547cf4d5795ca085c447888d08520d842d890b71f3d3456447888d05ae1a4c87994a5197933b66838b5a8b4f4e5403c428d81fe033c6768b4f169a1fac4548ced019e03fc3ca879323d22d4c5a68b4f0fd629145408a010a8a1d0c34e828d15b6345455485a70caa19fc7f4863902821ec44468fd1111d169e82f86a91502280459a85a71a6e32dc8358691105e2e844ca8f449a2b2d4c3f587431156116c1f2866300a2079c0ab81550d3a34549a880f900f20cdc261867f2466071497a4d1595b6417c354869d0b4e41ac36a83798be220ba146cced019e03fc3ca879323d22d345a787eb0e860a34455845b1a2a19541bc935128fe18ec9e092d50a0e03d44da4d15969a2d3c5a98aa90d561aa434e8b351aae34545828d8d20c2169a68ac3d9085e459c68a8bc3298d355e30787eb1156116c5408a0115e24f040888e19180e10bc2098cd9202e05641a880d701910a361ec874327fa079c3318051166a055c0aa860f01a6041c3178cd909d2148c455857526ba116c302828d2496130a676d1e901fe033c3c987950e8645ac8658ced15ba2d6c5ab87b3140a2a14335888d111e3be486388a9115a106c0cc8b070fd21fcc3f8845b1d1e494c5558d570c423e7c2d09484a4a70f940f3866300a2055c0aa84c301960cc4987869699db033c07f879523d20f648b5879316b62d5c3d990cb0e86223444788a9115a106c0cc87f30fe233b45558d5728fe050428893950fcd355e5028a49150a2cdc6ab8ceb036e042c76e8b7f1eb220fa676c3d927fa079c3318051166e33b40aa50cb96b62d5c2a2826d0e8619ac35586a90f6628145248a85111a223c0cc8fd10fe636644a8899b24a6188434a80672195494e3548a8514921aac50287b3111a223c7e887f31b32264c59b8d5728ee425e2fb90969fa30664415882911560b4c83585ad1fa145ae07f925322d6341c5b0516b81fe033c3c992a322d54e3636a856528fd45ae07f8c6d24a62d843f58a9114aa284436f80cf0f2a09b45198c430ba6183c355852f271a45aaa46c06928f3268c34c535d8cc64d728b5c8ab10d20c040fb916aa71b43fc5c2535d87b2079c02881570aea03dc2f88605105e01e418f8feaa4a703fc06787932546494a9a8c51128fd4a8e36f935ca4a703fc929874314d622b462f8c6d0a8e29345048a890dbe51e2929c0ff18da151c54480cf25e61d0c7198a6b24a64a8a662c3b719894a8e36f88ab107e4a8a929c547149a282454486df0fea20fca3b51e9963203fc067938c9c8f)))) (q (q (ReplayFast.packedGroup 6 0x137c3cb93bd29d11de63bc8b0ea77b198446e83dd19b64ef49258381044a0b7c17682e517321ea43d684c5099a4fbc18d859b03be0052a74cb1b279b151c5905025802a4f325dac86f09491de63bc8b0889bf129426f886b16ba1e345628b0710de2bcc230884527fe2c62422cb07069a2aac1dc902489bf1294435878b0f1a1dfc3a184df166214b44378bb489bf129442284df094a1dfc5a986df094a21bc9ab44df894a211426f540f88c2503a26fc4a509be1dfc59a860f0f162c9c296886f15e2332455493ff162d137e25284df29d21e2c5888b1311b21d0c27c886f1b3a53cc82386650be21b4aa74c4df15fa12943c6878b10de137c3a18b110dbe236429694e918fe1fa4a768fe5156e332454c4fe595423f9457454ed87c61994a768d1503c61b5a26fc6df094a1e2c72187430cd653d44f68a6d160228c457f8f6529d6137c56854eb87ba492ca7554f5894a1e2c721878d0e8653c44378d9d27fe53ce36f878d01424d7e55f8aed28662b5c9af8aa4a7ff23643c5878d1c560fa40f3866502aa1b6c65c81cb27fd53c646c8e2b07ba492c43794ef29da2a8c55e8fe515d553be0f3866502aa32e40e584c6a9db14b436f94eb157e47cc57654eb870208245f240438402010aa74c60f16254cc629691f29fcb11841dc8fe4908b19fc32b9331108a18ea9b6d36d1601539e17282eb09915296a5288bea9cb1824925479587662b8231cc11113dd129631c84a528be033c34b8b8d0cfe19f42ca94e510323e640bd81710f295396067867d0b2a19fc5c6869729ca18e425294e7207205c47cc847f119622fa3caca1d00f2089c78344a5a9ca033c75094e5019e18e4252881710323e645a8829f0f2a2d7c5b287b30d2e19fc33e817b02e216543cf8a1d00f20cdc6f8939e894b033c2528ea129c9539e9b7938d1f31539631c8b1ca9c711fc2408f98894b18e414f8793019e2c74a718ae1119622fc63184a4a9c718e45a8829f16be2d943d990c7161553861188716a20708bc88154df85d6067c03c46398c72033ca6ec8c109294e8615693a0a9b72c5ca6bc6df163152062d89480a5a32b6c36f8adc9f371b7c61f49a984a24b42252c67f0ada4bd425084a5070518e606794db10321fa431c89a91b9e517c3a188731f36535ca6c871705be089c5cc809502f619fa7cdc01923fe460c00a8017226a3e6c4d3897707760d341228deb17761b9c22e845f0e5e4c641ce54d7a0721e7ca6b54db819e18e414f89a90f36373ca2f94df29ba536c58f87d10fa6232c9de54dfa8be026ca3c87d329b153760678639053e26a43cd8dcf28be536c3d88709207219fc97a819b033e15b41c388cb23f9536e3d394790b2a16749c6867e97c3205c5f054d9a3e219f2a6bc1710d0127060f186d49353033c31c945f13521e2434b829f27d219f433f859523e2183403c89c102ea232c6cf8097044648d49db549b90e62be2a3ec9a928f94e860ac8406a71b4e149d08096a32f29b48794c03a072523a4d4c22d1e0d18e614f80cf114a1d0c3358793271a18e46018a1114aa2a445ad8b53167a1b7c8cb87e90c1e2fd44d58729102e14bc4398af904922f2c6758819233606a44d45197917e2e34a6b4c03819e0a7c3c9938d232e205c31c874310e6300c40c949b26b5300e6018b18a6b747fc8c18019002e005489a8a2b136a0d341bf5197819e0a7c3c9938d0c721d0c45f887326b6536458c8c63232d53666018c6308fe00648ff8017002a41e49d79135145626d41a6888d0c4635c231cc67f26ca15b40de8638a9af533458f538da71a033c4658b1ea71b033c465938d1631504651d86aca71b033c465938d053e1d0c4398c029a2b2eac170845498072c5c36f8c0328224fd468a54cf8382072c0aa4d1595fa533c3d98c312422431c2d88a711a2a2c4a83cc015002e41e44da54d587b208841c454d3822a3312974c3d925d153461ec8382a99f4b348e68af4a71b0a7c3c9867f0caa459c0de938ca99b11fc240919aa9970cdc26146398cfe195497a8638a8a32cf465b8ae2a6b72e34067483b901e11fc45f429f853e1ac4067429f853e4d6c41d53d9978602529adc0cf10021f1ca28483b819e1ac406794cb1076353a7eec67f0db206f40cd935a908b06f497a483b853e517c06788450e2e20ec46487810f521e9c7ee911705be080c2ce941b012e4f6487d80f101a2041c5888b19287e2c4aa65c29f28be52d406754c7960250cc7498aeca98b2cdca198cc6a9833f0c21091fea96b20043e3948ea94b19fc31f81c725e9523e8f294798f52445c38b4f458b363d12a3bc58d0cf937ae1dd8245069a37aaa39c45b117d514e542948b14e94f5608a9016a79b005c00c89b4a72b2e1439643958e5a0e5443448bb813a027c4068491117d0a7e06788bb108a211c47e9349053d4e0623b943aa6931ac4990c1e50db14c761f284ca853f22ec3e680cf053e1ac492452f989123a3c04b429f91761f243d8829f163e47f6a398afca2cf4c744c750cb802a47fc7e18f9b136a309e2108b9c931f19fc97a863e91770a7c06791671176263c464833d190220044648c630d62309c43988bf1b3a116c23f91cf0f5247fc8cd8421055a0ffa4c7c0cf1002432c3588e43131d432e46380ce8657167419548bb819e200445d88c908ee47f245dc0cf1002231c45d8e8f117e) (ReplayFast.packedGroup 6 0x2bca6e0c845119b23346404bdba2ae08bc15582a7066209aa422c845094a37045ed83dd11ba3b0c443866124ca492c33e930d0b7a1c3a932c383020219fa8e2cb01166e2cfc5528aed286604448e2456b845e15aa668c61b19a1455e114915699231c941d04bdb90de370442284a51d862f6c5868ae315f22ac41da811110d63b045b44bdba4ca129476188dd10d64d5c5ed8b0715a22b9c54f83b50222324457f8661110e0f9c55c92e7848a2a0a5edcbdb278a2b925edc4a51d864d5c46e8d9d27824f2c1f388870cc2383434b93e917b6183411692e70db14f062108ec315f63ce45595357967e2b5c576936d052a2a92932c4a50ac73b0c3e38e0f28921c3c330860b1f46499446d899d067a158c4304e0f9c1e3ff2996c66526ad37064378afd108a4cb443593c11b814f361f09152a783129460791a4a6bf19941f18886a65b21bc996886b15fa37065908f291b81495e36c92570d014cb699688449ffb1f1c3878711261a3ff2996c4a5181e4cb29abc3eb110d4cb63e38e0f1c1a1c3c388851914862e628d2c7c70e1e1c449868231045248027f2c0ed0705383e3e3870f0e224c3411682232401332e986870e995b4c3426fd39909bd21164228b53167a2d6c2528cad11ba21ac6658b2f0e922ed4a3c4ccb91ba2d4c36f8661110e0f549ab4cad908a2c7a607c66127d5211660784a5195a21145a68b05199621bc5938b4f0e9e4cb2665cb4f11ba1984435888716aa0f741f39506908b303c707886f19962cdc6078cad1fca2ca427c84a51d8621145794ec391ba1994761484590d62d742308b37155621145628cc115ba383433f810125d13f9646e84a50cc221ac4438b5d07aa0f741f391a4999721bc65688dd181e12947f2919f1996221c1f494eb265b21ac9e04ccb8cca332a7f2ccad11ba303c2528661110e0f741f3886b2a1532b66568b169c1f2c1c4358778999753ac2a3886b2659114e33e867f08a64aa433080511c1e1b442be4cad9632303c58d886b2799303e46c8c0f076232b47f283d5235a0f741f383e91b3a4d7c5828adb19962aa29afcd9d06fe2b745628aab13b22ca27f2c86f15fa2c6458b8c0f26be1b7c656860f1fca0f8ca02cd9d10d13f964358fe527d7236430586d2a77b1f34430535f981e32b4330866510d63f96996837f1b3a0d341f08fe5156d32b659b8b1307aa0f741f383e91b3a4d7a607c8d9094a221c3308665181e2c1c54f92c515fe14b44378cc915cd27661df89d8981f32b44378c0e9cb70cf415482ab0402483c11b84cd05da396a607c4a511b2221c43586650cc2015499e8c0f158a2bcc5ae84611089303e25288d9110e19943308c0f166a2bc45548b271923183c6a64c0f894a236444386650cc2015499e886b19224cb4607837f1b3a3834a78533d867a0aa4155820104d60c6418b885f0d9a132a607c055154a2bb49b6834d02220e8411d8c0f286532b64378caca65b4dec5988ab31f37353457d4cad894a2c4c46c88870cca32b47cd867e995b236444386651b3a2b4c6568ae923930ed45504cada65a32b45504c6d98da2cd27cdc10107060e1497794de976b1b7c27c8749285e411c37e87e923910406066819d020115964338bc90705137e88b87ac894b129426f8565119e227444c942b05de2ed46d8844f033e068c34086d90b3615b43064bb5913a30345e6867c90f70dfc5a74565894a137c46791f689bf1294435856510f62b7426f856516ba2c1c2528bb5169a1e1c4a24bb58aca2d6c58384df27362d5a43dc4df094a21ec2b284a509be2ed458c84a50f22137c46e94f6976b1e5c9de8b188acb1294435856490ff0ecc1df8a9c8acb12942b2945f29f212942b2878710fe137c984887f094a15943c3878509be2ed47cd916728093e6e6ce933d27d63e6c99c53eba7d62bfa99ecad127962b928b3c8dd0cca42327cdc421128a4cf22b2c4a51f3653eca3f8565110219fc0de9166aa1b14b458854fba9f63e6aa7fd0c715c93e6e252886b1f3553b600a89b49f372ed42528f9b0f22137c252874328f21d0c9e0950d29fd4f06a768b552a024f02a76c6df29d954363a18b39169e2cac27c94eb208e079c2f888809f3721fc26f8bb52a162c345a98b3d1f362b8aa85c779234a2d545668afb15ca0ecc52b5509a74a2d8aa83c547128a2b6aa82c31704d5540e5b087eb16d154065a787eb16a94e8e04e93a2a9ff2c6c9e68b16a8f32d845a98b2f16d21faca174f2d967e32dc559487f894a21ac43f4f0784623c1a43fcf2d10fe51e4252879129f74d84a7d487f90fe51e2a7ed3c116a921fe26f8797094a53ec0a085110fce0bb443f9154a9f71294a7cc6570c6d4bde00b92f6a8f351e443584a490f71e1443d94f790fa19f4a7ac6d329d3176c2dc860ca8f353a4796c4df1e594fae9628ae71a9a2a7a796c4a510de1e1c3c28e2b28be21fc43e86971e5a4fac38b82292402166c2ca947900f2026c04b8e4701e205d465c812501a151e640d9478a9e713e459854e9894a53a44358b5309be2d84252874316d21faca178b2f0f22137c2528797277a2c7aa74c4a529d221ac26f8b4f094a2d543f5886f278153a6252886b29d153ae96693b2a9d353a49e684df163653a626f84a529d21e443a186df29d653b63d98547167e32ac59854eb8dbe2ce45958e0d29d553a6252886b094a)) (q (ReplayFast.packedGroup 6 0x1ebaaabca01148a2a045d1555595c62be41a28ae315f22ac4aa9c3b51a095546199954f84ae0aa2aa5cb5b16a61b7caa55443a886105aaa6c86110ae0c3c19f554b8e922f92aa4c3330551551e0708138aa8b01a44c184fea6371e1c1f0931aaa8722842e2922eaa830bbc22c45218b861482a9fcd212a4a1a0aa9ec34510d154eea9c943aaa4b05dc81c545b86a223aa955c2c52a424aac401801702fa105ca2d9158aa43201416192aaa9db4b8ca928d9ea5c72ebc00b92e329d94f66a908b36979f2f3c3f346bb8d764f626e9c7db1ba52fe6039823117b9273e5fc89ceaa731f442ca8d20a79b1e1c9e65537a2b2456c1c1823101ee01e2703c7851c0d54d63e891e0aa671c5c0a08710a64714bc991553191ea32f40268211050123ee02788fb09fd54be0898a82aa5b05dc20c552b8efe400aa94c4e920053286650922ea7ff1d149ff51e9a3d22262a93d19b25f3122ca764489891253b48128bafa5f205fc5d754ed82fa34eca92448989124b8c245801929d9549604d86bb27b250f62ce943ca5f3206416192f90b3a1ebaa8dc8ad1152116c3f48e8ea77319843c288869d47211443786b10d3a3a8ca8d93b916b9546e8fa951b1c824e469c88af8a633045498c551ba6f6546aa90cc6d167d3a8e42286b30d5e0f7446e8ea32a46460a751c84510de1ac4a908ea2aa470cd440293fb099a492c7218e58aa43211435795170d621a74307951b1c8233ec575551f8fd2547647e92d8aa372d5457d91cd8dbe4732751c86f167e1a7475153578cca32e2751ce4115d9158e42286b10d3a2b9475185631eba22a22b1c563187d3a8e42286b115ca2b7461f86af0d661a7456d8ea315be151c8fa8ae29d472b5c307935715362ee47514c3f987e2bf2a8bc78b2a29469642286af0efe4694a8ac8d90cc2182c443914922dd4e2e9c58b16987f21143588c3eaa270f648a954f78f12454a9fbc7db289d4c6e117915724070aac153830b04d5471634e936d1159395e0d88dc28acb21a46798564987f21bc34e8e5716412f86550860f17722ba2147cbe10d3a383c59d8b5916161acc35786b11f322d9c14791c5187e1b7c5a8920325b7237c19a87c7100a21628e2cb1d1c1f2f8434e83590d624fdc7078b07161e1b7c5828afd0ac65452707c6b10d5e1acc34e931b23ea383c5ae8b5b0842471496d8b57128a223c3d887b325762d3498687870e1d4b6e8c18b3711ba1a741ac9357066a2aac8268af307aa11e49fd84caa38b544c5ae4e0fa3ea0d6436f91c52a2e544c70794f7128a1e1c4378ec31a0e4b6aa7bc6df29ed383e1ac8e0f19f62c9aa89c8dd06b21984a8989452a330f9c3c88886aa2f0d648fa91c50dbe23745aa94fb19f62cc2a7dc6610f0a542aa7bcd07169d4c6e58c869d0d620d6436f94f72636383c58b54f78d3a1ac435786b326360d64a7d87c70cc223643c588870c1631c44308711002e0b941488232a7ef53dc9fb8b0106b202844378d9caa2b341c58453f7aa2a47d49fb43ed910e21bc1f64f9d8cc23e72a8ac34717c21ac435786b306b24fdc05091c4aa274d5c3c595118cc2182c4ce950f80a645ba9abc8dd1d86079c1f4866519fa1e347158cb902ae055408d8b6b020a0cd423c9114a38b4f1459f91c518da4ce43c3886f1d864d5a8e2d1c5166a158e3bf8562a38b0cd446e950f238a3b0c0f383e90cca1e342658e2b08f232e28e2c6eb00aa47143c68e5aa38b21bc8e24e5b87ce396c4ce550f866a1e2c4028de4aa1734a44434c7191b21e2c3058c709c1f1dfc7075507a22e1ea2a7dc6df162d53de59b8c3f160d53c64378ae699fb0fa43338cfc9fa33f4455953c5802a00649e253f7987e2c4a4e5c0150032005c4e553c5802e28aa8c0c7c723c93e2e5418d818e4a193a5f0c845094a2d649e28f8b23022d7c58586df16a21f945b28b3b17c22d9c9fb8421151a28341a38a51219e36044478d3720be1ee475c4be1961610844398af717c210841a38b3b1e722aba8c0c6df16a21f1c46f8b0b0fca2d94210834716760d648c08aaf191a383aa75c337045a46525f0c1e71196223c3d88be10dae1b643318e0d0c1946060708cc123020dcaa6fc66303ba1b5aa47c5d70b9620b21d6c6630c160eb2a41c7c7118e200445f88570f4e523c305930c9f1721147c58b3aa8cf038c31653ff8f6e085c5f1514ba0c2452a6a9c7531aa54abe3b48d66a413110c904524d8c2249327a8c39b022a044c95740d99ea2036278fd12f1e3d4ebe00c93ae9cb7237c72d4deb8eaa37aa6ebcdd700f1371e8978dc680af229402b428d8e8a0a328cbc9ed232d46e69ff8ec2a223006488851b18f4646c2364c6c9237146b646d91aca41b09149064ba9858a2ea2a24c74714d5004e3ab80128b070d642c15079803241e29fdc6c927f54a0e2399282a85f1d2ca41542b8132519a94cc7592531472e46f91caa693232c9a452f990324be27f5c3371fd55056a0a8bc283ff1b9c0ff4e13868e384a94bc3d1252d46a630591a8915f0f04457483b919220ea939c35916e5322e1e58c8aa28b17a429e48bd917a49ca88ec1bd2289138e271911ca32b0f948ca53c5908a2c729e0c7ed16fd3c963e394489b8302e47d44cad8f9e1c3c44bccad0e21211644b88451b8247d457e8f2923ea3c9244bc86b108a47d45904713912e1c4c8075265a7be) (q (ReplayFast.packedGroup 6 0x1abc88882c318ce049c20c8df520524f4c8268453a7062ac21a1c2bf0532198446e8cdb28750c5ea9d8299857e198418b878b0532545435793ea85330afc18b878b11b221bc3058299181e1acc7bb925709310a6615f8661062e1e2c46c88870c1614fc60786af22de0a641f6814b1f390a663c582991b3e201442f4317868621bc18b956108a61a0441991590fce01cc6b7943490671654a108f7709320c4c3d74453aa721a043e991e105861e8ca108498862f0c5c1a18453176210ec5d44453868654e4a44431786860afc330879110de0f8444393cd119e114c3408e2d06360c3418b831305461ebc11585950fcd1a068f2934509321acc924445386860afc33093cd0f22114ca4480770c0a165492493e925761a742e185730a464e2c9bd864a88a71e4433083e1110e233c5b4948900ee515a1a1c2bf068621bc419868119425584229483390663286437834319422c7c71691e50f6240e40bb8df1288538b624c86d18d664202340c66100a20faca678499013e1b421a1c681068620ce15f883317534e3c59043438686026c04f886f0d020afcab084530da319843c88051265a0fac8b786d119710d0e15f834310661a0429f91110d5e166c5e18ba927de382469d956f22b92ea63578696908f4e2c590434390de1a0415f95610686114e58f938b25810d0e3c88051265a0fac1a18453271209aa419c661119e227421f922f0c0a070a340c2bf0f0a32844238681013620ca423c6810586211c5d48c67012d2ea62ce953e908f47bc7474833813e0b0c5da83191066319c423483390663822423ced30a12025a419c83325c91a0629f8d9f0d5e166c3404833948654b495b453f8d6650f215fc8791752236415f8e0f108a30fc2b186af0d660f748d28ea32a4647fa15fcba911b20afc29f8df7085e0f741c1883308e2211c8a080550202105c628878d1c59450676194ef0f1a38aa423c8d907ba20cc23884752ada0404341930d2a5520ce2178b8b098e079c080453f857e2ea446c883308ea11c423988471cb638ac8dc94a72282200ca4e853f1ff9211e46c877f2ada015471688470d5e3ff42f3867c908f211c9e24ffd8c061abc42f8d1b89521b62423d12713963f0c89a9493022203841da8d1a90672ea441988051752211c419cba9057e20cc7fe8e5b1c5621bc8dc9141287a4c6a419cba9057e4b5c8cf453f8c06236496f814126261b6429f81e5106601e28dcd1b90d664d5a96bce432875467e7fe8e5b11b23b0c8a0943d294e180ca4e8856a2831abc35994a69cb723643c68e5b265a01527fec86f0efe3b0c02a8ffd1c5b23641f3933d13390afe5d482bf2a424b5a5d8c413082205dc0bf8c5126c50afe96b8ba9100a0afc34e8bb108b622b45904bb5858637425d8d2d71752211e16187a92a5a23f215fd2d71752236415f8bb106262ed442387a8976b527493c4bb1857e4b5c04f854117522ec45e1919f25e255c215fd2d7176a2ea446c82bf061a527442c42bfa33e1824437914111b20afc33f817700f20cbc42c831d2a8238b413355719d1e292c04b519f91b2467aab7c1772a8150d61769434a637200ca5352d7a6364b5aab2c2dd0821467e8cf86650da54c6e35786b31b3d4b5e5d488d925ae21bc98d943d1b3e180c8cf49d9967a2d4c5978ae31596276455854a7a24e524c81289cb278a27647e152d797522364332886f25ae4c6e8408498a5af50f46cf86030da52ed65d488d90f1a2ec45898b1916222ed458b52bf85da08da694cd2915c9495e186885e97632ea45d886b30d5e367c3e390bca33f1b64970867e97632ea45d8919e857f2f0c15f82b52626025a8cfc8d92a561f1c98694a70a321824369866524ad2ec6a95943d261a4b5a5d4c8791752383c61f856310de2ec475191f51c432c145838b0f1612151c5864bb190f2383c61f856307ba237442286b30d5e55b402a917b26362ec4710919f061a479426681e52071467e26384c503ca0c3c18490390f51388624d881b1c4213125d8d24b088216543e8920097532ea435786b32aca21bc46e869d18b22ec488893d92ac611cc8cf92bf0c1e55bc5dc9382aadf237476183e903ce199465c8797053a132aab6cec307d2079c3328cb90f0e38aa9abc3e903ce4d5a5d8d56511ba54e49198bb11bee0f746ed92830462497c1c18079034213325d8d565175254e491986b30d5e54fca1d930d0cf611cc20b8017057a2ec2ab5c1e5034d53be46e83e929dd55a620d9442aacb2ea434e92cf257d558646791e89943233c650889caa4b01541555419a8f21c3c2de8078a0530fa40f3866502a12ea6ab090290cfe05f45d44f39868a3ce29c1caab155a151c5545029a0522374a9c86970a321a042cd860d0db21b4c0f2887d28f201e2340c69717865064a928680a0535584840902917532f0c33e93e92492559400b8ba9229a0bac9c1502990de4204ab0902909324794ab3c7d3249140a6a9c8bc3290a522434b8a271a7605dc81c92b72051559634b93eea7174e2c58c4bb18f462ec2a3cc71505da1c3a8cfcb5b16a6467ca3c556395f64e445795479a8f22d6aa1ed43d02fa2f0c69d8094a87b026c04e943caac3233c44e889918b210fc91785c1179a1b6436994210cca07a2aafcb630f662d528decadd15ca2b8c8de8adaaabb03841b9555b80ea01cc3f355598632) (ReplayFast.packedGroup 6 0xbbc0d18456a5634bc4594875f16993d163be8f4489134c6c594876516ad06f624481bd0d62231c89c5085867621627e3c84d06121ea2459c1751f8d159e12c845180a20a921f7ca65210a29821abc747162d06f635884890cfe19540de80cd0c7506f6358867d0b2a21ac244907729ba19fc34b8b8d0caa0d5ca3f920509d20fbc0de88710dae22cc46593f926dd0fbe9c492b125e90d5e358867f091241dca6e8b8d0d2e4e244358655271a13a41ab8095037a21c436a85670d6253745c692f90912195433f81bd0dae232c22886d50be221ac83b941516de0714a6c867d0b2a1a5c902887301a63fa46ce815507de4b8c9ae87e90f3e4e7c18f882f268a4ed21abc01710e20d5a9c6d47f09114e2604d881927124e32a2bc761158d50f656587b3158d50565af8b5116ca1ecca0a5435843e0a94153833707e14d7678c87b124222b6c582935d16a54fe63d893f8a843484456d8b05218e2d4aa0acb5f16a2363c5ac53f9962e2c649088b1ca78f2d4c6258b5aa7632ac45718af9078615a29cac3f105454ac69589488a71b026c5d78180a71301d40398c9f0fce16749d8536196b62b748638b06a3b34f0c8ec8a9a9bbf0f946ef534984521c5a9a2cb6115be10845845257a4ae2c1a993c4e51ce14b8e6118b5aa56b14dc2734a1d95be1d6456d46b980a615da244ca1d10021ae424486b110d619fc70688c7171a1a5c9f594a51f324d843e3938ca2330c2488b4e5188fe206445f4a1d90e21ac435c84a5091221ac88c8a1d10d612244388b2d16b22d444d88e50a2331ac47068b8d0c1a21ac244867f0d2e3e6440c8e51271a40e49a48b1c9ca321ac24486b10d724d84a528e2d91962c7250ec6970cfa19fc2ca817102f601e481c9311143926c63f491aa8d7312244358baf0d7222d697c8f9889131ac4438886b0cfe2e3434b867d0b2a1224400829f27d64d8c9ca87c7271a4e22244c6b10d2e19fc4388489136238b42528e511c5a1ac433e85950d2e2e3433f898f116a206488c48b5971a1ac433e85950c1a1a5c00a80171fba232c45a5119a71a40e43868175223138b6358867d0b2a4924a4487d3264d26c624486b10d2e19fc43889b1094a38b4728d4d902f61f4c98880949c5b21c435889b1094a122433e8b8d29ba19fc97a863b0cb238b440c879f233647fc7e191270e220f0c1048be89c5b1ac433e89b10cfe4bd431d8659091221c425294dd171a165430686970c4219ac71693452636514c7288015002e47fc7e191270042418469790c707864f1a728c60d271a1ec481c934923f938b68cd938d20724d2458f49b190d61ac42448697171a19fc4389249175e50540be92e30b9a0af43e991831396269c4bb838b0f524c6c3f4852d20de379c39793231aa62f2c4d885cb1ca251f2244cb8d0d6219f42ca860d0d2e19fc438886b16de122404d81a925f253640bd81bd1fba0b2404a86d5119607ac15d865928a64ad41ac822510e622cc1038269163249043d4823b04da1ec458b86df0dfe26ac62393f50432175449b8d990fde0c147165329965e31245a952b58d622e3433e85950c1a19fc24481bd0daa19649b0904a98472d5c56e8b0727362d32244c6b10cfa16545c68489272a522435dc47725691226358939510d621c43c986b10d2e2e34a6e9249175e4ca4a0a92e30d7612242e682bd1e26460c4e58c2320f2269c4bb802114061b7c1db8a8b1726524c10482a5275e46ac17384ed0fda104422d8f50a683445c9a053eb8d2e19f433f859502e223f49b75395a6c2263a9c4d5070e214d8e61f9248a6531ac49248baf0d724ca4a93534590e64d129aed0c70f621e9c34b867f0b2a4dba9a2cb5715ba4d1458353298fae4ca29a2cb5b24ae2bcc86391130f621ecc104871116994cf697887530eaa1f1c7a98abc8b9b21cc89a40c38ea614b46de903b1962153483780c3022a218c2e69394a11b1964846531b8e9a1d4c5955313a05e2fa2988c2270e214bc63a38753164d4b7e60f807911420bac38852d786720aac176885aa56f0f7c8a9525795ba10845ad5221898e4fe426551ef96a62b8c8548acaa3c31d9459351b98eb62d428d6cb610eb22d4a8d2c33709860a14178519f9d2e0dba8a0cac307762bc25c3cb8700310cb6218832d098544463af876115793d1612c87408d731ae440b8f449847005400c803e93931b7c8f946bb975e1aec4e48fc302fe308a4f7c34d022209144f75081a0a21eba007c00f0c6d40a69ae889d001e4882611c6b918453c6e998852d10c633226d6cdad14a52f865f08b129d4720543d74e2d96123a4c57a4e0fa382192a6b7cb6316aa1d6c5984cdb95b62bc414a8aa899432b9457d82951565319e112918e987f0af43e687a8981f1cf442d4b878a762e1a5d8cadb068a2bc2422c86d106721ac14c4563857e50ea29fd233098d0c5e46c878d26590afe03b9248853321e415f82991c1e211461f85630d5e23741ee91f52a2e4ee47518e2085330afc14c831719fa1e2ca8886af23590c5e14c88dd057e1984a8c83171bee10bc1ee928324be4ee4266838318a2079c0808416862f0a6446e8c59057e198418b847508e614fc88886818d5e17fc369453f88e611d422d88dd0cc24ee487786af261e49d400b801526210d0e46e86612a323b0ca87431785323c6c18b93d910de558c29f83430d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea2021c051184a0cf41f29293232a095430381db00f208dc60780430a6e14242bb884b263a13340e581a50299212e4258b94981f0f940758c628c0f01d403b8607046e144c6328c0f0aed387e2c987a6984b198c08c4a8f8f124ada1d5c3e500a2544415441198232014464743a98a8e2d1209dc1e11219046e7f58078823304641d4878f0f120f94547811d023642fc70f80d301ee04ec1d5917d22f213a44398c2527b145f62ff860516d611e49ad517980a20f9433183a9151e046c85f8e1f01ee04ec1d5878f0f12046408385750a4621cc5ed43ab888a4cdc14983ab09852a3e33183e500a22a3c0f38cb89fbb03640674a8f8cc60f940ed890d01ee2a3a5edccd927b12a3e0e5935b039a38521d4c1190cc60f940288fdd013a04740ed8bdb151e0ea400f91988753198c1f28fdd03b6243407b8119023a014404e916f038a072c06583a9240615e4115837d09ca01e42e0841309bd3f7670f81190cc60f9402880ed01ee04ec7ee80cb075215e429a8b6b024e0cc4aa743a9819614149258079066e0ea208cc66307ca01443be931302322dac29c917901da45f208cc77d07ca014494586630232072c0ed8095121a14dc07b857b0af216fc9add24b299601e2989c25906620aa297cd3330a2635622afc55f00f2163c2f752f18b26139a1d4d1ff0552130c1d4826aa3ff027c04d833105523104261517987ca0144486857b0af207842df8eb1a4963ac403c4fdd824e38b61108253054d388e29c88130e81387e1f281e71b9f198c4864c918b864802631c11903b6388a611c3c3069645e25d7c8dd16412e563b7870e971b17842f686da92ab02ec0ca8b969173196c7bd48b58c222d2a43dc8cf11311ac61c1915b01fa12be176807885ef07b417b82d1049a255419244a5972a18ba24acb03218e2b62248cae7218e2b3a14fd0d306dd06b60d681ab073509a623494d2837b2cfca798b5482bf4fe459d40d990d61ac46e7849101b21ac414f8871037a057c1478ae11c1a538c72882691f31124606c8b1c853f0364716415f81b22ebc45a40d98d62373c5c680d910e61ac443881bd092239440af8801053e353c631847729064d6a0afc6b11ca221cc43881bd16722d5c57a92f725f212040ef8b09069a53640af94e72a6621ea248cb8d01b221cc358887129da12940de8b1b100222fca41817b29b2506c62084910cfe0c4c18691e502ea217c3d893b50c162c6410392f104122f8c58b417b8f9a387c42c415f85d20bbc26440d9971a06f424a86b110e221cc9c084a5287203647068e5123fe32443f488b902f6057c13484af28fa1d343f48e9f1b3a06a4452866b1852518c9239411293a4e1a257c81d15e62b741db8c2284d31ac4a6c81df1ca221c40de924b0992131c19b82e505ba0ba425783db04d22e64065810103a1308e9b08add2626308a0afc019002a005c8c19135134e25dc01a874d0c1e0d344349061248e440437286e7128e2394a4e808708be057a0bdcb8d037a125464888b90d6221c49c0887301b2394470693c503be05ec1d894951c0115be118871082f72e340de84950d6220744389381094a21cc06c8e51278a53640ef91ff15da0d3470686971fe619fc7ee86d7211e05ec306856f020253146638a2b25d208eca1a4c91a87247fc35881bd10e24e0424a887301b2394445f8c6308b61a5c9e28015002e460c89a89a712ee00d4307834d10d2491c37286e711ca044c6488cd8a3ff1ac40de88712702125443980d91ca250e458089ed146229b49628b0715ce1d348ff81a90902077c63194d90fd20b249918e1928c651e41d89461066e132aa3cd571197a541c1a888e482bf057c157923aa8731ac44389381094a12540de8b3d10e62d6c5868b1f15f2533445f87e9103238348cd81a903be5364a3c83b1287151e6164874d1c324c8c1a6860f14aa284454895712a0e3c5c9a78ae309d2492ca3c84c916a60cdc36f8d0315954e0635894ed057e4e025c6cb8d2a754bde00c92f6aa7721cca9d5411a0c2183c6149411248d55c686a956f105154ee46588c710e22c6c0de88cb118253b406ccb1f01b22ba2a08c9a5128e249443486e50dce23947d481b11ee6057ca0840d995fa29c45898a3513e22c64307834d10d2418492391010dca1b9c472811319b2036451d953aaadf16cc2da8ce6aadb1dc47a9553f8362101aa76cbaf29d954ee392929f074154e655d83c5154154b62fb8828aa4f0c846cc4db3933e36cc41451018f72440224ac6b109294c760ed931caa431f7442d5517967a2ce46918b34aa2b05a40f78404a48f4184923914aa93b0d3470c932319a25274472824908ba044c1d049ab8fde26aa6a7c8c91a9d098e58c8b130c1e2ba458b91cd15f908161028262aa234654100826aaa1f2bd41db8adeaa0f240465e88eb293a044c4c054ef82d21012a6ec22f07be0e02a53c345014126ae12489aaa94b0824a99549d9b3223940898a3aa8fb00f401c8cd8a8af1d943b38abc9ed738bc5af9457169d38be7178f6b159150568dc8b5f23c32d3c3af8b2aa37347848dc8b2ca7f32cb427c8b50a3ab47541cc53b58d2e025a8f0c75923c14e7e8a98ac6a71b0d3485c538997ba08b403c4219927208629b7c0391b294c6630788690dce3b2498c8cea937f23ac4df535d8f9e3d34a2f8716a5c7131426592332496) (ReplayFast.packedGroup 6 0xfc19e8a5f0f1e1ddc4e591830a5a2e447e183d90542343466491269a1b0f640f394b106fa05325c8ca5f0eee460c00c8017002a1e0c4da86df046e49d406c8ea90c2e280c4344a5f867a08dc93a80d91d52185c5b58f1313ee44d4465801700320054022803f05520a941ec83e5224e044452f89cb1a96460c403874094bf182c2bb88610e1a4afa11bc019002e005477a8a5f0a8a229400b8019002a011478988891a1a08dc3be87410fd222a435586a90032005c00a89b505323e6402289a7006a3c4c88290eb004241e46918829105616b42fb906b172108de01f93ef067a237c305878f05520a949de83d9046d34368148d0d1eca460a686ca5f2052460c3c482991f3215144528019002e00544d3897720ee28ac686831f067a0cdc010881b0e9a1fac880882f174e20ac2fb80790f7626540c38ba0a053297c00b8019002a0114789955910ea44744d691350fd222ac4548b8908b61a748154a5f802e006400a80451e26272c8149559135a285c8cd93930d3a1aac3548a5f10ea1dc489a87410fd222ac5c4845b2057158c4d74a5f802e006400a80451e2643ac1368019002e00549e482991f3241e44478019002e00544da80211a4606643af89a7006a301c5bf8d99131a254452f869500ce17d48154a5fa0f2223c00c8017002a26d40108d230332183c68e8a5ea1d71ddc8754a5f85323e6400c8017002a26d43af89a712ee00d40109079180e223c52f8f2aa727005400b8019135a01144d38977006a3c4c45488ad0fd20c1422d874127261d0c3bb8771226a00844da90791c8236e48678d23111e26bc5bf8199287626342d0869517420b5c79555598d42185c00b8019002a01144d38977006a3c4c61789df1152366c22d81b70fd20c149c9874116fe44d43b88ce1136940a64e591832ab2272c8c1852d05323e643a988a50032005c00a803f1e26033c81492f7067a0aa41ec83d107ca3f0c89a91271b76044414a88a71bf540a67b2852d0ea6269c4bb80350fd6341c6fd932311561aac5e5845b2726288a686c019002e005401f8f1305520a941d883d907a20f941048fc3226a449c1a28d048533367c435957311ba0a647618887224e0ec41f383d507ba524c89a8fc3022221b497391828533237400b8015003200fc437886d26ae460c93a8017002a006414c80211a1a4d744d6902928364fba686d183002e005400c82991a1a0082ab9c86b24ea21b400b8019002a195c14c802123063436419935d1d5131264389182939311f41d742999b3e21ac7898019002e005401f8c11292621bc89a886d05321e2c3bf89cb136a460c3a1824518910a667898019002e005401f8c1113923f0c1ee886d230649d446d88871a1a55cc32b8298aae7272caacc0a31d5130463c68c10939349d44e488451d52343435089cb002e006400a8a2b19f621b48c14d0d802e006400a8045007e553a4e4d493002e006400a8045007e21b48c189c913961e2c32d8579117213a468689b4939321bc89a88db0a5a3c6c89383e90cbe221c4e4877f204931e63bf8c78aa9f19843c58fa6aa7703e40f1814e9c73181471c55118c1615d2a79cec311ba3fa41ee888681873e6493a88ad08b613a400b8019002a01144d38977006a3c4ca798741230621dc2968cb11b7a030c62f93930aa2186c0db949300923652a79d45f0e0e28fa9aec6a11a0d44763b78740a20b006400b80150eb2441497b4ee380e60af441a490f8032005400b83b70716229443c88770fd20114789874104d244744d7834517021c6c1ac89a7006a40943b587710ede0084a4989cb0fe22dfc046891712da477c119902510c6006400a8017135e0edc4d380351dc63aa44ef86a11b362ee481d81131b3e243c74c8a1703e622bc2c2919b12f634740734ee3a49254cc9ae869d0f6240e48cd88ad111e05dc77151df8fa6477a88ec34517021fa400a8019002e011478987410e36269c4bb80351c82118476085d70c8a3a4c0898b7f011a21a44a181f91eb20934812876b0b053bd650b8a1e92272e2c2178183223a01d40ce89130b3e47ac62887c70f4d2f2e0898bcb0e5e1cb43f78ef4a9db16fc36c54d98cb23dc24e9ca2f13a60a82a69c0df0c59533643383c306dd44ee07e913aa92b45bc74886d2a9070f14a278ab2a8f323743309518886f0f6421b49cf8656273aa1cc87315dd241e53e80d91529210630890e7111a18ac16d81950b6632f447880691236260c4dd9439120e03941b1884110d1241e00480bb120d50e6308862b0b6613e43e15437801202e49268f63286b173c2c2541ba8be53e2a08c1cd02a94fe632b863aa78b1a84764537ba6f603646f44f77882e10440e38f76a76b116c2089387a86e2bf29c0ce93266a0e7a9add0d9266f18bc96bcb2f09f22d4a6f4c60f1bd1481e30b8e26a4072c7c8d2c68916254676122852b0fda1cba7b7cf6f233a104a8ccc88d112216a40c5921a80df1ed4037517d967e18444228b4aa2f3285c5904feb95f64b9c5ae4c63846201e2607c5270a562e0a425c90126e625f400584fc8ac315847154841a1421f0a39ecf4f2ab1181e47989890c1e33ac3258d95001214ca2adcb3f26f618ba021c05107ca4c4c612833d2526465478981db008601cc17682df05d608b48d284cd299e072c32e814d020a481c303873d0ab64b5a303c5771082)) (q (ReplayFast.packedGroup 6 0x1cac51188630dca50ac94288eb1f86449ca3580db176640cc3178691009213fa01fc017003200540098a2b05323e6411b94930eaa008493a89a712ee00d45b58f1312aa3f0c1e08d37131e0fdc01f89b9115206ec4b8824308ce0be43958a2304f6218c9428211224e24044dfc691195d25c64b88d5108d6091448949b9804249d400b8019002a004c5158955131e00fc4d380350fea1fdc4538d51036e33aa4c7c2991f323f0c69b823729260f0400c8017002a269c01a89af2982015c7df8c33115525560109275002e006400a89a7006a255445588ad186a1fdc3558d5092ab008493a823729260a647cc87550032005c00a89a7006a116ca159135048a119c23489131aa100fe01092750032005c00a89a7006a22ac4568c350fd21fac3fb869d25ee354435393631359004e14c8f99046e524c3aa802124ea006400b8015134e25dc01a801307760914489803f10ca0d141a68351069e340c7e189af0fee214c893895511d63544234810d073d2556009803f05323e6411b9493048a1d54432852f0e59173622d8c1a807f0a647cc82372926008493a80130776173400c8017002a269c4bb803510d24cfc233803e9227317c3fa85d30e5d00fe797946d1eca3542009c5cd05323e6411b94930eaa008493a871b0032005c00a89a712ee00d45b58f131446004c7b2803f08e24a14a1591271f8642540c088690dbe409483b89cb014614b402489ad0aa2033c76a418190ca0d241a588eb1dae35443fb872a807f006400a8017144618840109275135e06047e18347007d060600c8017002a0f2ca158e8d08b6060445689df0d3a19fc4d6403f8032005400b89af05323e6411b9493004249d44d389771f8653041e080571f7e3e92009c5cd0dca002400c8015002e008493a823729260a647cc87550e3601144d3803f006a2fd429793230c9e194c32587e90fd61fdc6ca869d0d424bdc4d680cf26c6244c4c789cb09d2004a2e6c61b0c320a6401092750e3625546838c5f115a4bdc43b845b05323e6411b949310c6008493a8019002e00544d3897728563f0c30b85cd00ae26b44e589af25a649a24aac2991f3208dca498755004249d400c8017002a269c4bb86ab12a926d643388630eaa340c453933e92ab218c7b286432811244e32a8fa68b9b1d542968dbd0e5a06dc76b402181b23aa430b8019002e005414c8f99004226d436f8447233621a44528237292625dc01a85cd1f5a30c44ff86df0eaa0eec1228d0306a20d3c71f8c470baa13444df87fa8b9b006400b801505323e6401089b50dbe03647548447233621a411b94931f921d544d38977006a08241068913145617346cf8019002a005c1a689af14063f0c06c8a5f085e48aa489c68921b2515431584f30df6255444944478032005c00a910e8043111c00b8019002a008450f85cf918247a2223c0d90032005400b8021143e367c4618c9b0f9e2fdc223920080430a647cc82372926005c00c8015004228ac06c8ea90c22269c4bb803516d63c4c34490d921ce2234315819505b616cc5d08913135e289c43989c9226a091474983f9253e49342e786749227005c00c8015004228ac06c8ea905323e6411b94930eaa439c86c81950d12223416d8977134e184431585b31cd226e465e898b124a24044be86eb07ee173437784d309fe1f0c8ce85848043244c01088cb1b3d244e00c8017002a27fc00c8015002e26bc14c8f9901b23aa411b9493134e25dc01a85b787760914749845d08be0d345f8946f1bd5008614c8f9901b23aa411b94930eaa006400b8015134e25dc01a85cd0776091448980210c2e28dc3f487ef0b6e116c99f839f10ca0d3c1a893d5072928de12283bb0eaa1cac432839d073206dc372872f20aa354c0888113202e239451b90328b6f173431080d91d5222fc34e861719622ee44e585b71ef5244e06c82370032005c00a87c7100228fc3d48c3f0f4e1c5c2cf85b904664a3c23b891293930ec41dd89c914453bfe33b85a911193bd64cd85b5197a1a5416c8efe9a87185c3508e991a86192a686cbbf0222219c1a8834f202e193a11bc2371b3d297e00c8017002a280c1a68fc3183226ba4fbc22f279d212e305878f0af508de14c8f990032005c00a89a7007e25dc01a8b6b1e2608dc93a80d913ee3aa489a861714be00844258fc314060edc434887123061b943738d0d172208244e58ef5224e04445dc8c230c9e260435190169deb198c6474d0d846e49d400c8017002a297c4258fc314060364754861710d2343436f89b49a1b08dc93a8a5f10963f0c5b58f1313ee44d400b80150032008450180d91d52185c43482991f320edc30b8019002e00544d3803f12ee00d478986e51722272c3c482a707ca449c0888f8a97232fc43a68617196214b46a586a31795212e00b80150032008406c8ea90c2e2dac78989f7226a09b44d3803f12ee00d41ac910f07b2466c686831f17220a9c3a1887123062fc44258789139632c42968d4b0d462f2c6c3c6e50729212e8c1874323360a647cc8017002a006401089a712ee26d483c8793275e348c618888f106215142d581990d120b5c4254b91802e006400a8209045e2e444da4d0d802a006400b910f23360f6401f8f131b0e0a844da8209172330c46244a5f846e49d406c8ea90c2e2dac78989f7226a232c00c8017002a) (q (ReplayFast.packedGroup 6 0x3e9e0e68cb89d5337a47578ea91b4e29e451e89f916722ccc0478b009b4f18bc86c8da69f3353440768097184a32fc71a90390a420f647cc83809b4f369c5a04fa5a66e2cf27ccc2ed04421f9c04a85bd09cd3e2e1c0822101293c4e23a84109dab204c40a8018862747ec1898ebd88ea0062757cb65165e2d4c59e91ad1e553aa65a58b3f037a442a71ac07500e6110c07b929d0fcd367e5b38d9b168d32fe46b913c94472acc1de8afa8b4f2bd41de8aac8a771d645a2409781321f5404c85c3197e35642de83d90f62025c20d842f0b4e095411083850e7e21c49bc88750a751cfe3bb833d0545169e04b842f083602642e18d590b7a0f6404a92b51b3e03ec1be805510ea169c3bb90a48b4f1ec443893790a77223c5088a9114aa2d845a98af916922da49b390db1445025e04c85c30b7a0f641c1838101ea088404a84e70e6a14ea04ac095012d14ee43680990b8635641ec90210b7a4ad41c084e700aa4c4c29d8019295621c429182090f6221d439f8ff305520c7c2d38ab316962bec08886170c9d169e2d38aaf168e2bdc706c1111b35169e2d38e351c19390e49681d49c6b38d4415911f168938d64538e3b240e192a706ce0d13be2d02706c6ff10c6277c713864e8b4f46e48f0409987b23a3492585a6812f026404b80189b5b1a847204d9fa5d2170c31f4ce1838e130a648c7ff0f96216c2dc87a683b332440ec4c9b82e21a0a648c8df164107660ec833d164131263e5860910ad07663bb87ff16ce216442f87b10f8e1f2447e85f10c06182c5aa8b69192200640ec87c70f922da43e688fd0f621ffc84087af23e22d2c447888d08361a2459f863f01fa06745728417253507663bb87ff10be180c42c87b111fa17c430587c716aa1f245b48c9100321f3472c8c9b03b2497487541d983b209546244c9b8ffe1ddc42c88fd10be180c3d885f10c161f1c5aa87c916d2324400c81d90f9a396400f8c4998922c82648cb3104b243ac291853d25f613945eb82c3161e36448638b3f21f62b92624c09b058e30ce9198475099130ae0f386631bbd2fde59f868916952fae59d8689168d2026405880900312dae36c86d70c1619a252fcfcd28ca2dfa515cacf156a09146d74a2791ae30342634a239b72185c35089df1b36243c6708b7e943f2cd43ac8b3888a311449ca42dd85ba0d02501c01f00ee32424ffc0fd00f1272e1a68829105617cc701929f21322dfa4e4c755157526e672086451d8126be34f929e9097198c028884a935b1a3444949a79d7a070a4c7c20f000e27ec1b681951d5d25de59080d9162925c6268862e92ab00e401d8a831459243e454830511591ba61f28c2a8cf7252447381651f51158e3c48c56891f447c57d444787ba0be646e8886857f123c00c42998b8618da11bc09f0931030e27c8aa2808b2ccc01acaed1c4a366a010c6370c76170c8c74019802a49d40108c48802b00d4454869d1156116c17c8d9f0032005c00a911f0ac626b201ac021230608dca4982991f320afc1e084472336005c00c8015008a269c4bb80351e261fa43a088750e8644d41348345170219ec0618ead1df208544bd8371174232f44808f9316fe246485085d51dd236ec07340c3846e0afc1ac87e90042460c00b8019002a011417c82991f323c4c43a91350cf622b422d8dd11486524c1e0834517021d043a18d9f114a4094487911d014221a44e58a2b0c2e030c4d687170fa250ea33dc2991f3208dca4983c1068a2e041348019002e00544d38977006a229c2eb8cc516fe044c32288691eb2243a15fc2f91b3e0a640109183046e005c00c8015008a3c4c7e1867b115622b43f4869d0e82277c4d69249057e51340398c3f23be52243d4879d05da31cc5f5865521dd19ee6cf82f91f8610bc00c8017002a116c33d87e911521a74208911f289a26b233dc017003200547e1845b285644d46cf82f9085e2e2c20880212306005c00c8015008a3c4c3a08fc3046e0a6415e867b1d52060c6cd80750222513c893467b857a4924a4481770cf6390c3d390390b861e74628947f17d50be614c82372926006400b8015135e0be422d805708c23f0ca158a2285f3006400a8017135e0a647cc8447233600848c18237292601144d38977006a3c4c4558c35115a1fa43a086ab05f23f0c43a913507760d345c08bbf1b3232a4893924727fa28aa17cc019002a005c4d782991f32111c8cd8021230608dc1ac89450ed6432a067c37106da065416d86e8807f012480c40219b3e004e00a8019002e004c8878a1e8027008493a823729260a647cc871b0032005c00a8013145600fc4d7898f1d8a288ca1583cb08b622ac45687e90fd61a744ef92f7135a237c0678e0d02f6513c1638dad0f8e1ea201fc02124ea00fc45587e90fd64bdc456869d187e49244ef8ea8807f005c00c8015002628ac14c8f99046e524c0109275134e25dc5b58f1308b600fc45487f705f2288ca1592851f86449ca3580e1115e33ac3078e3525223b2217cc02124ea00fc45487f7002e006400a80131456269c4bb8ceb07264c6201fc0170032005414c8f99046e524c0109275134e25dc01a88a7007e28dc0dd83f70032005c00a89a7006a11ac4ba86a9011900fe14c8f99046e524c3aa802124ea415422d803f12fa005c00c8015002628ac4bb803516d63c4ca17824308ce) (ReplayFast.packedGroup 6 0x148c39a8e0f1cea513c7648b129ceb4f4c6bece4126051cd627085231bae1f4c2ce8ea323f603643e787351b3a0c241568ed326e2383c7208e6d1afa4c0a3bdc7d327d240e40ba867f0d061e7c3e787c71bae1f443d8956722661c2443a80d90d3a05d43bd80f1277a528c068477ba6124ce4248860f111e2ee420d8e7503c61dea73ace7527a5559e0ba867f0d66006406c869d10ea559c07880d1024a078c0d394a388361acc34e888f2945559e891874104b23b4c99c84e90c1e33ac083889f01a1448e2919122aa6b3b2459e51239d922cfc9b688ac82071f4c081801b221e2112081d0392246040c436883301fa4fe2891c7d30fa2463c9fc8844a19348d47514103a07219fc34e886f10da20cc9f293f91bae03643e381030cae506c43684c122322b926ebc7d3207205dc6eb90c9108a4f949fc910f01e6448c84c50c9aace1a746eb903902ee036435986af00320b0c341859d0f3e510c6e881fd1dee106c62090c916ce2b9457d9535012a0344083812519d6496c59f5535a5ca082488950c9aace40e40bb86830d3a4322a51c107024a33ac92d8b3ca087410ca218018a1931e8c67a84189baf40e40bb87d321921e8c34287d3207205dc3e89159288624146eb8018a19354d4a514dd7a1921f446eb55938c1e30baac8c1e70cc61b52ac7c863111a188c37e4c8b81ee322aac6c50901294836186925ea3e70eec51b920d23e60454431886528da35ec5c08d50ab17148c28584e69ce7109c739888eab0f025cab64fe590ea2bd208cc86b10da3f944198b45167204645958b5716c64f1629693c49fcb3f9458d53bb8dae1b7435a860c9fcb3b0c8fa958702322cac4368b5727762d14a2f8b4f13623f929ddd3bb15be21bc57a834510da2d5c32f81190c2e21a436f8b4f2b131e1ca08ce2b22cf0fa40f393572822459aac3c65f0c6d4eee32f9172a02b03ec9974667a0a2199a7f2c14100da4482333c06d22421e9a08cd015163604645a2886d106622e45a790bf15be2d5c3338d1728f22b1a68bc3450dbe0ecc3a58d1682332c6c1f4886d16ae21bc57a8119068a3f947038d73169d3f9646e8b1a98e710bc639928324be133208ccb1b02321e14761411996360fa4333886b16c61a844378af510da2d5c56f811923ea2d847208779085e482433593bb18a23f9421784171e26060a9ddcbdf277556160838d9aab0711dc26355818886130aabfc21f055555f64048740a3934724574527d834a0bac1be844e89634a94258927c88a7114c559557b928a2a7aabcc817103200628e4d1c915a555de1048f4caaeb2b043508accaae71b7c9985089a1122a62ab2c8630c2e2c945608aef26622d0aaacc61715dd4db69b68b3eaaa72af46588ac4a9ff034404a54d18902132208fcb0f068e2b92020c11f008122d645a8b3ea983137c1c254ab9b3a35c2a49c6a116850c2e18c830b10b146fe03a91bea923079c46f84cc9ba71e046e95259866a11fc2654105956a0f0c54c83b71d2e3a541d881e7020a235c46f88cb15962b1c92c8acd128a2ae4a448433246621d4562949126ba2b02a48cacd158e2b142a38ac30b2a40e4690548989865594653c34106121042082ca9903ce2ad408292590996131c173834121c6329c92c8945176a2ae292cc47d08e22b344a28ab8820b041454c4ca790e62b32082c1e7252a2ad46539489003211ec08e84c7075e496433186591c5605340d28105003621d4132525983ce44c492c54899596079c4f08a610c061b7436c86590d3a1abc35a8ec7157e2b0456686890cea19cc448888d13be243c2d481b3226d329e0f39295194e006430186d90bca17b4a448a270fbe1e9aa44c7c91146127c2054ca783ce11ec6538a26a52b0cd494a546f83ce198c36e54658dce21a40fb872c8187030c552544d888a50ae46b88a2a813179c27153ef8b3a02529eac8cf26594f3e3c08f4ca79303dc1e78382a77b03c41c34835855a1fa441a528981e202522abc55725114d8e35a9362a75f04041c1539598c60e029c9c4c7099a0c341a053638d6e006299bc1d916b94c8632b88d92a153ed61e183b51f6944665d7950a81d304dc09c80b701d11eae42b88590c06138c88c87aaa5ef200c4028018a5a747c47f952bf89be1c5a94dc65526f54a463a287ed292220a2934c6df0dc6093211bc09d046d13c647384f117414976a7f8b0ea4571ea42f387aca40f073c00c51e19fd2104a0fec48303f9466e53990e6a3072cac5978b270a8e2ca20e3c4170822071c24c513d902e0062893cf2d15c9447667d8ad4a21f195c931863b1ee244160798094a19748cc20950a5868a554a5e1c6971786025284cc2c5082d41e63fb8463115540ae46f93209db31b9476c4013890211fc00950298a6e141c2b950258032097c91a8815063906fe0df86d49f873e2c7dfd0391f4b1c4438782311f33145c03c4f8b81fa18ea757c2ed04693aa63b891529cbf20ac428c85116c514ee29d8b409a3322345b44cbf90da139420d8097184a32fc71a90391a31369e8978a009a331ec468c8da718b650545a992d71cbe3e926d3c7b11a3250540698c5b165e2d4c7958209279d2e1e4478b4889cb0f64a6880ed1f163e64a6880d3012e309465f8e35207214843d884e51ac621c439c886d0f5e369c7f9937905862e1a6d3c2091d5e37a47548da70511)))) (q (q (ReplayFast.packedGroup 6 0x2c0c8fdc689196d47c681c87d1246638242098ed302e656328a8c8b90f8e1f4481c8895228b237432b913383ca3f8a44ac86b1129448e9ae8b14a1932c84825cf2911553df666e8b129d47034c08381529cbf17942714dd799622c926dbd26527b61934658811115450976435825c993708a410348b390324d8a12ec25d112b005c3e38b210e6b2c542aec6a1259d097612e93cd0fa2456481c87c707ba37dc723855c8d2f2d845b48b5b26ba2d221d2d2a7166d097600b90390fa21f1c1d291551c8e4f3412e924b0abb23741d3c4cd241a131a12ec86f270e2c841d3949304ba0a3a1d3c86f09810e9643780170f8e0f749c38b21051e097458c428f93be2d1212ec7eb281505d622d84c681e72da4a8188aa81e321d457440d18842225200bc0f10f9e03443e390391bae005c39a828f01b21ec412e809502ea03cc33f863b0d3a1b0c459841b26c2223c6838b6884bb40e43e993e9074a4b4c00c855d04b90e963d18c9b246903466eb80f10e6a040c00b8fdd01b240e43e890fb01fa1c34068809522ae0e1c43b819f074a491434140d181fa03640ba915501a20e9c43b428f8f622d8458490c7111e2b7c20d913a81e3040c00b8fdd0f9e1f1c6eb87d30fa21ec4078828f16c22d7c5848697218e2b7a34bc3b1273e0f1458d944f15590a3e08180d9002e1f3c6eb828f16ca29445b38b0b16762d646838d8d20950a3e078810301b2005c7ee87cf1bae40e40c387d30fa20a3c5838b3716b62d745028a851492564c751428f8cd61ec434b828f1b2b51f451e4697876203645878b69218e2c84572948322a62b32147c74d0762061c3d887eb0d2e2a445868b3d26763d94683828f0d562634414882b11562c7c6c68b8921aa0c7c22d81e511e61a64ac0899919be514457185f701b636546a546978fd61d340c387b1111e1a5c4f68a6d1602440468388291056454445546978f6222343f5874d20c21a5c2d688288d2f1fac3a681870f62311474f8ba1051f20a46c688a9132e22aa078c10301b2005c3e787c71bae19ac81c81870f6203c401d8db7051e2cec5808b3d167e27e453c8697166d0a3e3d887c70f9e40e40c380d91bae040c00b80f1007636dc33587d11cbe2d945b38b0b16b20a3c3f58ae1163a3df4454904b951a283406c8b670d561aa46cc92469efb090c1248ac915ee08bc9644e5f8c1e30a472f8b0f16d2241c5ae910120c2491c3a68ba1134a2654825899f0d5a06e4327943f1ef9412e7648cfb0a623df6393952c9cbf30a4307803b185e397c5838b5b150a3a8e6c6910120c2383a72fc60f185e30a401d874d0fd6302c6838e9f2ae220a441581bb060236646a88993197a30042fb83231aa614b4a32824a9b6f28246db40f181b2005c3e787c71bae40e40c387b101e228245268db795122d845b18b3916ae2c24447888d08461a4465e90792b263ae46db8d988ef705d404a40f1802e03c459b80170f9e2d6c6eb8b072072061c8809061140a2a1452480d916ba36343bd87f11c1f3b7475c8db68ef728145428a4901b22d7445488ab0d523ae2078c0170f9e1f1c06c81031bae19ac81c81870f6203c459d8b01167a2cfc4fc8a790d2f2dd43f58829111a418495940f1820603643e78dd72072061c3d880f113da29b45858b0d161e1d343f588a9111e4404415872f11560b4c8358eca81e31ec43e387cf2072061c33580d91bae040c00b86971fba1dec707888f218e106c59080f115c9383e3f58e0f115503c61e59157070603c49f793789c1f040c06c87b10f8e1f3c3bd9039030e383c72f4e75a2ae398694483829cbf2a345068a51030e44048308f651d71383e23187eb0e9a22a441480ab220241843978c291d951dee5b48a5515222d94a81874d105222a44cf872f115636342328d9921aa14b474046978d2e1dec5b48af926ce3a4a3bdc77b14b22d9c4838a1515f61d341a6839908be11749238d990fda20a42e4872e8ef71dec8bf8af68ef71fac3a68e5f115202a4835910120c21cbc4558b8913d23b2a34bc9ed14da2c2c5868b0f0e9a1fac4548e5f20d6223c880872f1cc222aa12ec2c10036040c06c80171fba1f3c3e38dd720721ec443b825d040e1c34114930925ba1a5c3f4879f06360c3c33e86832a121a740cf819b111e47f492b84c91b2e1d3468386c100a63df4837469781b21a5c9f293392a1247f423c83d3063a0ebc18f8107111e495c3a68cd90a5a20c44158ceb0be21fac34e959116611a5e04d81210d2e11e48fe4697863a0ebc18f83b1111e4d849a2874d10561fac58780b115c9157611193b6802f1f3c3e387d31bae40e43e886970ef6383c2cd87a30f3e39d400b4127aaf62a6a00bc01704be007c00d80d90f6221d410381270452088c384930926721d0430785230a7a448c327869d0cfe463c0cd849102223a8c33186d50aba053a751d335153625145594e759c1e1f4c8f84e0f8d2e383c9f48ff3002d383e1608ea28ef71a5c81c93e90ef6326c525d0c9002d1dee3e993e920724f9483b8697003e47c43d1879f002e097c3bd90fb209645143a08709040d1dee38682068d2f375c81c869727ca1cd404a817501e619fc43a8e7701a11cd62ce850f24f51a5e3e98dd720721dec04a86970b3a4c3c34e86830e7a20540ac819f0336292c43a87349497292ca2f87408e6b375c3e980d90fa2) (ReplayFast.packedGroup 6 0x21fc54d83b9159d56b655380e116654ef646c93bca38f1e2c305866110c2221c8e39494ab57185c351810f0c9921063448840875b0144716860b0cc60eb42be84e101da3f6c0a955a98e5a0c0c39455a7879e40820a0c14129f156960778152ab47237c19e91d18c164742ad0c68f173d567ea12880f0c161e6442c559d8c064dfa421c1df11be210c3048c32ab37184427c910a9f6704447d95599832604e2acbc77704b61d02acac80918821d02457c0e7115d4dfe464937ea14f0f6c92580f7214e131a64cc8df101232644048019066a2162ac6c80910b556263319130a3171aac8c5557b88f211ec00c557191be492c26384c503ca559e19d8078a72f4d8c45f41c5a72e071400d5397a72e071400e54d183be53427b9c6171a863dcc0048ff69fc332f403782170e0913c603385b50b5a13c477d8fe0aaab13e43af88630e0232d410a8217041e3b9447a8cbd0b6a16bc319855501c2012a851d0a303a954b63b88fdca9e3083c38054ab8eee475aa51c6df10d230c41b0888ea8fb079c46f86e8a8db2bf41c5925716160edc1de946115a2309454f50af8de642baa2fc5f710610f560db88ac85f30f5417c54518e2208c4114910ea7bb0e9c1c453a981ae18ba92bc86d24ad2eee3a88bbb10ca340a92bd3dd24ae20cc5818b0710d64d745875257a7524f744198b031612495ca28886f10d633f47368b0ea8a321bc9ee88331606495c98153a9a7522bf2a08c20918f14ea69d4886f28223b0c3329588a8232b9c5838aff0a5a4f745808833160618446648a9ea7df21cc58753dd90de2c1c9ee8ab915ce2bf49f78a9f275222e478d8afea7df4f749d4865f1172504269ec65f1a794f769ee83e715f94f769ee88dd15f94f769d48787277b195c44353a990d64ea29dbc657133a33f4a0853a9a76e4ea432b93bd276e4ea432b886f160e2ae49f793dd15f94fbe5838b0510de2b9c36f933115fd4f7646c878b110e0ec4573824519fa111c99a8a8315a14ef64ce8afca76f2c1c3bc8b0d23ea2bf29d4d4f1160e20cc581886b161e2c1458093b7277a4ea457e53bd8ef24c2e9858b0ca76f0e2c583861129554ea61ee89d1278a2bfa392c8650e4a0e729cfc60d013a177c9ee5371841e3ba4767536183ce0f4c2655345834a2e3a99ed4811d350a7e071829ea617285c57e475b8eb61edc1098f2aa523164c05a525d8c2219d4339943702ce02242c2525790d61a8458752458d26534a906c82b105a1d942fb4f698d223da467351fd9c6651245d14841908243628f8c34b01b60dc2774c86310ce3ba2278cf590dfe1bf410784f0a37f2bc43ac8af4a33f232ca374f53812e3d4a8a8d263262203ba8a2c04102da53fa893c6590c763dc40774bcb822a2f2a871c86528d9420e36f9290939f03644e74fc786b2467a690c0d91a413b4e43c80569be7036495d49ab861e3f1a408d33d2635060e3a289aa81eb0364408409581ea02520b9c173012905b60b6809482f305e404a40eb81d60252077c0ef012903b6076809482ff05fc04a40cd819a025205ac0b50129007600e8182830b00740c2401b8036060a090c01b0241361e56592af165d34365528aa721ce2ac2653cac1182f1a2455f4895a4062c52442c611210516de3e7825d16ca16dc55880171692185c3e38b6116b62a44508903926ba2da44428af9077a2ee434e86a3163e232c44a87e90fde22fc22d8d0c912b07943a687b1105217c436c48858f9e005c5a48b5b0f8e305c5b045b78f9e005c5a48b5b04ba2d943e38b6120721f443d88b1f110a16dc331889515f2305e9ae887316d122565b08b5b165e14b430b874d152229545088d87172116de08381e316c22a4452a8a11112a30ac5658c1702a20ec41e983db15f22b8c08a8245068a28dc1cc85b71c21305e5b0874d26ba2da4465946f0be217fc4188013063e445244acb612266232c9ae8b68910b1f3c44286590cc62cf4a1f8b2e910b40e40f187cf0f8e2d8400b8b49110a225459e935d19d62da434e8b7b91961b5a44ac0f9182d221630b8d4b165d22060288b7a8d2f0454675425d802e40e43e787c70f620974093915110d61a5c3c388811d862c54901888c910321bc02288951102237439a4045808a2cfa440c8951102116c39a83e703ca37c42634881912a2214440489596961a248934885910a277c553488599ba0a54577488191022b92441d5551679068e0d1819b213112c608c8aac851f034c86c412790de1f3c00b886b0f8e1ec409384b1261622e444187c7002e049c14789df18162d0a258c127112a21ac3e7801720721f443e387b1228a4c2c25888839696337459f44b1a61645142588b4319ba2cda440cf5d115512c645587eb051d049e25891fd23e2454422d889510d6097400b90390f9e1f1c3d888dd03ca22049b693a9024e4972440c7d30fa21f1c9198e0909923b4c1a090e306124c343d744b1a3e2116c44a886b04ba005c3e990390fa21f3c3e387b1096248cc6538df3110512c622d88dd096207949c98883110a0d0404f91bf0d3a4ea4260925c896323740d188810996221425886dd0bbe1b5a440c341013e026c30686bd110147f68f88e2b08b6225481c81e107d2237426381a521ed47c644a87851d8619843c2915108b62254435825d002e1f3c3e391f126da23744438d2926ce049e9e5812715a2)) (q (ReplayFast.packedGroup 6 0x29e46ad8a75014a01fc03e807b00ba016402d8be90162082427485170a1e1c44781934d1dba29842968f369de30f041db83c314c229a452e833d08fa4d824a6cd2f0c421a2453e894d108a2a324a6c60f129a29841a384210d12431c3d8887914fa21a4af180db06e608243788a812a5a3bc438c55e3868e21a4863807d00f60164af18929129605a48188e12abc70d1c4348a1913aa016c210893b189e364c1db8a692bc623ac37395e0abc71b94af0c8751509313e3788c4e929b1a2448390c710f201f403d805908420d1c1e0805706de51d463780db0c4a05a4434892b129a40c2aefc5150caa18f27bac3bf0842208c6618f751ef224bc0408039077e075409b4f378ed2154226ac4d51e6d57763478890abb7148c66c55d98762133459055d7933a2c827c8cf91023d575667c862aaba7139ca7f5007a00e0062ae8c1230031573e08f8acd07822d9aae6cafb07762b32a85c76b1fb953ee0be8bc0a92b1ddc7ee533784120e1a998ccc91565452623993990b2a50ea80ec76f1fb9147e3719142832306440ca813885d70bac0d280788a0321b42808237271e047a280c237023e2374436886f106647d428f9257203a0ea628094930d420ea45a4501daac6390408f45658dbe1592639c661088d1e162588b3923f62d1211bc845046e40743c283dd22ae21b409387110e1e08c42898509249631cc03c501d90da1e14093901c846f08dc8a452c190da097211bc86f10da08da941c37b251240e4388504b8c0a144c2be4237824e1e14388870f046208a4941851300f2142411b904b22b205cc209504ba096047a941c83309c64aea825d387209545264368785024e20cc80ec7110e1e290c28985090e693e6e7a687cf09be1c3c27185130a12027c88b87349e9714548014f138f16236ca854df7844e01e2694c63b0c6e03e45c7877298e74a249ac487b81de18ea08fc86f023e2cc443d886d16ba2b347158c7315662c8432b916698e72bec7cd8863266121ee437937b023e2cc443d88b595663e6c7a5487b823e38ac332886f22ce2c8217cc1df1865047e5d7886d16ba2b346948b550dbe047c3c582f915ca21bc57d82451642147c92b834d10f620cc45a886890f74ff431c8ab28a3f19841ee8df7250610bc6398c5126b2105c78981e7020244a4340801885f32c8408f878b142e21b443d411f90da2d74330851f088e3b0c17c811f15c934a63308785175e53ec99b851e823f2acc57d8acd0e36047cab0887b0f16236499094fb167e25a45aa487b96d20d649608baf29f5047e08f8acc85cf3b0c1f481e70996131c95282e700f2069436e90f70ae238aa08fcafb048a0d6408f86388e6b1ea43d685e70b3d147e28f887b10da05144358735106622e45d44cb39e3231c6741881a8e6b21ac590814510da1cd228fc1450a3e1984443935f10d621b46948127271e558480e400f801e20ca28fc51f0c0a19840a2886b10da0fb465981271751120e20884850906006228fc6610da61984443851f229221b4638501da802495a638c14510d6198434e8887259e34a228fc6611d22052e330886d22dd05163c588d90c1640740a280770b8655320a2d01d028a5254330878b11b2221c3058f9d0da6052c0ee81e31d22553c00c84e118e2319428f501d91b2182c330878b110e525480e814b0db949b69c388b0828b5254330878b11b2221c305926d0c7a051480e526d91b21e2c43694950cc2221c305926d2a9e051492d55cb813e026c35e526d9f46027c2f5926ca92b182c46c878b0cc2014c4369494aa07043c0858b82a66f111c57252fb813e4bea31cc63915f5383e30b8cb09a070f2c1c193790b3a16545b6d2d5012902b606c91d516da388469190610f66340c6d3888f218e558c20d8425237a4cdc5ae8b190fe236341e58e0f0b6202b43824e0f81b22d745248a851c1d4cde06c854718622c84938c209258d4756a818b5a9a070d345c080d91a4641843d98da7111e431c2128d03150a29245ae8ec10fe23cbc76e8b7f2902044c7ac4d03869a151c61887ed0dbe296454a94811742240494f893b23a9060e5b68e212ac653f44288e9f171228545b48b5d1a4641843d986df03065204415888f1a0649c279cc4211e714c6e3ff87a8a5cb4a24a7f505b8dd621e47438747266d410e8218bc582fa2f12128c09f04a24b927e5c42720b63c024bfd5cd2b962d1406c8b6316562a2452683d30cb2573c0838c8f008e25fc454890f115a3f2c22d81b7075e406412d92bc92ff04645af931b12fd573e5958dbd12fd5736ae58b4501b204645af83d3158e38ac0f3865927fa05540ab950915be041c069847129120f04326841b10ce0dbaae5cb2b0c2e2fcaae4d57b0032532c12b8c60ab8f1114ae2c3a70701570e1a387650c4234bc863905f0f621ecc3dc8b172b86065c3478373294a2c52ae1cb17068e27c45388cbd1202251c48c893b2b863704ae286192b8221a2ae1cb17068e0dbc1b983c10412570c10d4dc181ce001c6e055c5868e28d44f883c310460db447282092b8707cca998eb51629570629284d711d204ac2a855bf8d3e1a8c6a850718e9e41c2adec50f0e2d56ee11682a4a6572da45aa8b5d037a4caaadcc68f12014f063f793c0ab6f01e436985bf0c6d56d6577868915d956ce0ef8018ab63328c306518795ba2cdc8c38aaaab5f) (q (ReplayFast.packedGroup 6 0x4d8c40b82ad1e461ebc3e8908e8cdb0ec4465835903ce132c26392a50cda4d8c9cb86d90dae205c331860c8cdb21cc1988af707662b222c0c0b1008a21c45ac887317d2036402280b1168e185c1a3886903e62bdc7898b5f141a29444a684211db2160444982d90f7219ec0ae8401135e19d22c0c0b1008a03645a38617068e21a436f8b5115ee10841b780d317d208241fb8beb2bbe2cb42c0809f103218fc92d84e3147e2abc02a8a470f5e1cf43838f1b06120a945644581808a02c421080d9168e185c1a388690dbe2d441b780d317d6577c596852d15ee232c9b1908d19922aba058c8cb1e2603644a68421068e3db45fe8be906de034c058936310e621c43368a4d168a2bd45ab8ed90c2e21a40f986df169e160440b88bf08b63c8ca3a8c6f0f620b2c4d6815c8b032d1430b8a4d041200640ef8f3b11261ec416c87170cf6138c3d682ad07fe101494f815d0d3e16043394f3b8d121b6436b8b390caa3cec31f466d868e2ff482f894d0842224486385b51cba01a44d1836f17d203643368a410d2a2bbc5a180db294e1b94790865e8cdb108482f88911cba0d1c5fe90c70b6a2534478891b06de39a44a790e71b82208c094890117d2255479b886903e623ac7d486e50cda4992058c2f3013e10841a38f6d17fa232c06c894d111221cc40c88711ca21a7444880b10d124a9c98c8aee81633c4c06c8421068e431c3d887a709c60244058918796721ecc59a4f6d91960d641d883c1020a3db49b1847f0662132c0f3887327853db61db88cb01b20d6443993c315de42348738e009e27431c3d88f6d0842431c3d888c7068e20043d482ad1e2651cc1ff4f13868e108486387b1008a200444880d90f4e222444a86b510e6138c7894fbb898a4a949714cef901e4d8c406801919de1c425c1ca51141a2e0a68dc8c7117e346c0094f6d9eda231c06c88a5008a10841a3835910021e9c2bf8f2310e2353c9cb8fbb0d3a1ad4a1283350762138c35f959f06de18dc1f2937b2b5a461c43486730dbe1a2459a4fbb9002231c6a7939727f649627b6c8c706b23db44638fbb090211fc00c93631a3756743018d1aa23313842f74fbb9f76353a677c8c703be33ba7ddc6b526c6203c38b80d91f6b138c3d34f6d90021ea45218f418f06458a79cc783067a0f441554f378cde187c0f78e129e47116c7a094749e2749cc0484e9da14221a2022c86b0089295e77c87bb169d197e16c926b189d011632d8a57008a2d5408f90c70f662d8c3c693208cb7196c022842110d62d2c8738b3e8cb721b452b804501b22d541fb88330cb618dc86394070f6641445b18f131641196e52b804516aa196c9cd8b628cb7197c559865b023d295e0228a571d3a21b4791465b9f6a2fa4104865b16413c8e06c88330cbe2acc210825d2a6621bc1048afb076a364a74ec04514ae21ac5a586570cca2cfc3448f2c94af0114435811f0f0e4462022c421068e011432b8f6d1d3a2374022886f14ae195c45288890762221c4368f232ac61184a3a82ad218e1ec43d687a929f20504a044f238cae23741d8888710de22e43c38e2b22ce34f274eca57008a195c1ac8b1b218e1ecc3d88b171ee23a744a2878710de1c448e4822310f53a761ac8be904121c443c3940094af011432b8421068e236479b8a57162e1dfc44383b11d39295e0228f3708420d1c79c8abb1e46295a79cc65706b20c5c43791c91ed93cde022865708420d1c437899d276e34f474ec36f01a64fe269ec3592b5e2adc1da8a98985b3e5c422c08702d10116422886d1a7a01145998b4116862c546168aa71e723a72616c86f1d862bbc3bf8ee71689011669e835907ee3eec5898b35008a1dfc4378aed1d862a941da8c2c808b229499c878710de3b0c0224d3d884234f459b90e7168534f61a386df1bd221a24a6c94d14e130b6a088be8929b253453c8c2d151a579c79b8be90412196c530821515021dfc4378d3d14d2297487e95ec8cb726743c683e7067a197c32d9524abcf579c0698c2d151a21bc5348a89129a29e46168a8d218e1ec43d98a812bd62fa410487110f0e2514af6c86b152957ae1da8a5d0cbe18eaaf3c94d14f230b4546807f00fa01ec02e805900b610841a3836f06e6082479b8a8910de29a41d98a6110da21ac76e8a950a8e2a0486387871a613cde4378a69276e0ed452e4c2d88420d1c61680d306de0f0c52e8a71076e29a402e805900fa01fc02d807b1e6e555c1b9820f04120ec46138a6110f2253453c8a1913aa431c44887b10f661bc45448869067a579c53e866f0c3e57a64a58fa8abcf0caca4a80ef04a60a8aaf2c7b3106152963bb9162985b017402c807d00fe016c03d8f372aae253453c90c70c7618fc2748c2d17d21bdc32a8bfa985b01fc03e807b00ba016402d83b7078629a452e8875185a3b7453a874729154d3606994a506e53cde79b90c70f62253453c8a7d10f24d341e083c314c22974a96865922a353649f291510c754d3686387b12bc93cde30b90c7129a29e43d88f372bca4d3453855e5929a29e45f480b1041213a428a87110e862fea9a6ca89015201fc03e807b00ba0164055805b07820edc1e18a6114d229742b18a750eca21d476e934d11962a543f5882ea69b29d44c2908c9e6f3cdc1e083b7078629845348a7114ba1e0c19e88df26c223fcabd4f37929a) (ReplayFast.packedGroup 6 0x2884553868f1f82240410a856292bf02f486382d9084222442da8743005201144a68347078639bc7cf8fbd08ca015c75c84630cbe4fd451287771db9245605e90c705b2108444885b50052253444483471a1a0f0c8708e6f147a2ccc75c8fbc92131ec440f8fdc8cdb180c46f90c70f62200c42b4581829a05443318e2a86e7079c0964015867a55ec2658fbb03be568c00a80552aa104b630188ff10be242401740bd868e10841b9802705fa253486388910b6a065c09686eb1f820d1c21083731122065c8638d93055a01141678fcf080a06cc05c80bd0d1255740b4892912be16045b384610cd916061a3842106e622440cb90c7059e101405c8fcf036602f43448169124e5574310845b059204b42c08d93055a25344448359078204143c1873d122a2acc6868aa11e4a4b6c9698014922b116c4228b21146a21d47e68f6516311cf61ac83c1020a0edc4d640bd868e10841b990c7059e101405c81591f9e06cc22d812d1122065c3d8858101a6364c1ac80bd07820edc1e1810501ce245449281690cd61cf44d6cae928fa4f0a39ec73d154a2c4c422c33d0f57237c9b0473d8f060fdc388870f0446143ca7f8fdb00822a8497b88df0f5502f61a3842106e6431c167840501723f3c44881971b260ab40228b671676118405e80e7122e2574336c057079102f62c090c70f6204b40228d5b068e3f3c1568b67163a118457b846308420dcc1678405017205640d980bd01a6364c1d8894d02520efc02a8ac91e721e0c43a82230e1e55445ac850f10d21b9c3728b8329fe171c0208018817b04b41a3842106e622440cb90c70b6a0bf44a68625017a19b41678fcf080a06cc3378169124a266c34a466d8dd6065c2da80271f8104b61a3842106e622440cb90c70b6a009c6c982ad008a25343368625017a1cf407383c3025a2d4477c8f9f0cd6367a39ec4211122431c2da82ad129a0d1c48a891b124a23c477c82cf1f9e2d5420284650cde05a2336c34708420dcc4488197218e16d40138d93008a2534434866d078603545288b51214252f2336c34710d2431c21083731122065c2da80271b260bf41568045129a0d643368b51148a2d547e09353059e3f3c43a8405169a02e437386e511da23bc495891b129e211487380e68cdb10844488197218e16d4013894d068e3be476788f11cd224ac48d894f1b823ea4344873c8b030d1c2108373004e364c17e8045129a2d7c52690c711220f0c2da81970b022d3c52b88f11cd232f448d894f1b82189406d8e9c8b030bf42108d93008a2d7c1e18aad076e2bd458d834706e60ab444883f706b2542406983b124b62ce40f386251b9e108402282ad05fa16041fb83592a12431c3d8952d0e1e2cac9868bf30d3a19f217ec2ad008a25342108347218e224482f85b50cda18844d6868f05fa364c1b98027174223c4734891b129e37041e18a5116ce433c7e689de85fb26b42108045055a207482f8891218e16d44a6868f005239a44a782fd02ca19bc49e88f1123619b431087b3068e0d641fb8869189e09b42c192dd14b2573c5aa87671ef20dbc26d84d501a63704aef8ff5166126b633686210842224486385b520be25344d789ad005228fc1e093f0947f26bc4d690c70f661084448905f17d126be1fb8359008a0ab440e90c70f621ecc21088910cda18842da905f129a0d1c5068b4716a24b74a96871104120dcc0cb8f9e8cdb25340228a3f141a0ab440e8b3b248e251c4928d3716ce19b42108891218e0d1c2c189af06e6189406d873d10d221142004a3f8cda0ab440e90c70f66417c2108891135a28fc59f858317d326bc0c68e1305fa07bc848894a935f00a486387b3084222442da905f129a0d1c4788e690cbe24ac49e894f10d2086c17e80c7135d28fe4d68029218e1ecc21088910b6a417c4a683471a6e491c7348925128e24f417e873d06de0f0410d8007135f07bc9f0473d9a6e108444890c7068e189406d886902d206cc39e49ad88420ab444890c70b6a417c4a6834706b2364c1b983c3004e065c4788e69120224ac48d894f1b82189406d88690e7a211452c930110ea43c45ae484588c6119481894ee8e7b51d46378845206119b62108045055a207444890c70b6a417c4a683470cd6439c3478beb167e27e451e88f11cd2240448d894f0b06158c6c98373078637022b1c42111221a3c86385b5129a0d1c79b866c855b108444480d9055a22442b188948cf73e5ca3a4581968a439c59c45639e260ab458d84211e260ab444880d90b02158c72e894d068e2ff486385b517d20b64734894f0cf60bf621083470802384c17e8f968cf73c4c15690c701b216042b18be905b210844488e5d068e2ff42da894d11e2246c734894f06de18846e08f9f127a19bc4348c4f03e619ec0ae80371ee919ee21080d91e260ab42c08563218e2fa416c88911cba0d1c5fe85b5129a23c448d8e69129e0dbc3108dc1104619ec49e8c4f0ece1ecc06984d51fea2c5caef8b108cf73c4c15690c701b216042b18be905b210844488e5d0b6a25341a38bfd1cd224f4627803d09b63de22b1c4211122431c3d8888906b23a5c58d88950f662c5c2b195c3162119b632f88688b03011458e82ad808a3c4c05880d9168e232c444834707ee160430b887116b221a436f8b5110e62bdc1da8aaf0cda116c23f94e328ea))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x431c626889080af0ab400a8b21055a0bf400a8b63067a015c0228b67017a25341a3835911be02141e1930115662114abd845b06e651d4637949503de0b2c5a5816505e902161568015010e2d54210834706de05a455982fd16c602f4104804516ce121c02a8f3915f61e0c19e808482d30ab417e801516c6021c5aa8783084202f4104804516ce0d1c1b784871662034c46f833d00ae09b4014894d03ce0f94a3e83730546116c6209475039607bc16581510436196449e8b3f26f634747344087855a005421080bd0412011417e8b63068e0dbc0b480b911be0cf402b894d042e083c17a808715660f94a3e83730546116cabd823b07322bea043c347129a011415680bd002a0bf45b18057041e10841b781690172085c17a820916ce121c19e8129010d121e069833d2b461e3c5e987b1232a2acc0708b3f2bbe19545aa86411c9613a440483c9a4222d720b4c421068e0dbc0698057055a0bf400a8b63008a2d9c05e894d0802384c22d81ef059651f4559882301c22cfc0b481df05ea0f24ad18bd32bbe19543d8880916aa2d7468892108793116ca3e833d0412021e02a82ab07a2021c57d42f584da29640148743292a1e0c3c7877716962d541e48b3082d30dbca3e8ab301c22cfc41188df067a09b452c802909960f4457d81691696058c59882f50e861e0c3bb8b5507932d744718ed919aa2e5a17ac163067a021a0b4c33d292a021c0b1c6552261021e559811104120154152823b15050216152823b0ad1015e15682fd002a2d8c0228b6708420d1c1ac8891031a397420083c316424c0422d88451565005600a826d010a34dc02b401582d2108400a889106b23a5c0b185a8810b05a421080151122431c3d880bd068e09b402b818d1cba1a3c70983c3162a07bc5508b13146a1964042852b162d015e00a90c7084222442da80bd05b200a44a6834711e2197c495886900ae119451a82f5010e001ca8a40578842224405e947518de07bc02b4169808a005458e40578cde021a00ac2fd018e005405e8029129a1084863889105b216d40b4805728ea07bc80d90c7084222442da80bd05b200a44a68901008a29441a3865f0ac6021c4344057817a00a48638421112216d416c894d002a031c0b488f112c2246c0228129068e118402b865f07920dbc4348625140d05a602282fd16be1084444834706b20fdc0c3818d1cba10041d888df03ce116c91040c7802a10841a3835911221764243818d1cba058c200810508b60cf43d5873c810f02f486382d9084222442da894d005239a44a788f112560d1c7d480c702d2021c0d9867a890f02f401490c7084222442da82d9129a23c44958cbd0bb200541a3835911be079c0b1865f090e21a408286e908b651d463781ef018e19bc7cf816901023b922ecd0c7084222442da8015017a00a417e894d068e29342c182f50bb2188469b865f259a21a22ecc2fd168a29348638421112216d405e82d90f6200a44a6834716723e7c32c818d1c2607bc0428b4f0a574d3431d408585b200a43788fa910d2253c30d861911dd005617e804508420d1c00a8b5f149a2ab42c182f521c2431c21088910b6a02f416c8029129a0d1c1e18fa0802b02f417e8045129a10841a380850a5600545578209042a2d4481383bf104639bc2ec8d3111261a345a387c72a65176610a8b510422294401482091e4217647cf8fc11125176676c8f0b16b10056022852b155e0214336888906b20fdc564801515ee0ed42ec401591be0f4400a45d98a5601145578421068e0dbc07088231cde2944042866d017a00a44a68af71b861184a3a81ef05961764449861d12023e7c49d88eb0cde086c37088688c3b10841a3894d008a02f433680850a562abc737882306de038459d8af71b861184a3a81ef0596176444980d30b421a3430e8929129630b230eca51005224ec475821b099e1bac90245d995920cf452888df04121ec48b195a300aa0a948c881a90bb21ef43888b508bb300a447889010cbe24ac47588690c3a05a2295c0850cda108444483f71122058c29585a99cba121a295c8df06b20ec49e180150209121e1a3894d017a00a42108891218e16d432f886905b239a44a7836f0c4a3e7c17a866f000a3ea20b1c0bd218e0b6421088910b6a00a417e894d090d021605e802905fa25342108163218e22442da82d9010a121e61383c11cba3f02042c045010a288454c82f5292a2a9a17ac0bd218e0b6421088910b6a00a44a685632b71021605e90c705b2108444885b5005225341a383c321c239bc4af8f9f120202142b141638e8602f40148045129a10841a38a51155e121c5a3816315921e0c3c7877716a22cb45ac8217041e3b6436f886919aa187c0ae95e882c7011405e8487168e25342108347042a0efc5a88e6f10461e043b58909165a2d6434688930b5e16a40b1852b0d4a1fd42ec4163808a02f42438347084208545a88b47129a0efc411821100522944105876b16b23b64475894b1f52058c4738781165a01243a18fcd1dae2e0ca3a82f504fd121ea859495090e2d42484ca51005208547908b510ed63b645ac466d91be180c3368915008a027405e802905fa253421090c711221ec42da82d912122d1c3478fc125ee085442e833d159124562e380bd00520bf4022894d0842431c44885b505b2242448a862112be) (ReplayFast.packedGroup 6 0x1e443d5900315111eae53282090cf51e46104870d0edb4c6c544867b8cda0f043b38f428bb3103c2ec8a811e9a3b341048a7111a223545468a890ece19ec53283c11e8519ee2228fde8bb31764336c86d151917662ec8a890eba1bac13680a9015629c4336867b10620fbc3d884bf113519ee1e283bb078229745348a65191611145cd466d91ae29c22ecc40f04da176446a8a708bb31ffc3e487a90f4e216442b817b061216e419f8c0d13b5117605480ab14e21114af28a90881f016c02e807b00fa01fc02c840f2aae1d0c13680a9015621b443a8a8d14d20eec22e8a750eea2a2441883ef0f621ecc54888a1097f1114538445d8776016c02e807b00fa01fc02c955704da029405583ef0aaa13a427c8a790c7e029c06980fb13ce2972207c7430eda1dac3b78a8d14ea21d453483bb151202a405280ab1e86155410484e91b961c5a15bc8ab115206ec35482b716fe447c53e42b7a23e29020c1d06b064905a64478be32b1e1094211851f26e5005e0b48b0f002e103a056d05b0eb22d8a00bc0ad002e0cac0b48183056e08ac26f8595249612fa15bc017030643a405683d906561ba493a93990b2a492c1c493d7251201e20c1c0ad002e088415b93e903050ade2ec844125a5060e9c28e8324e902b600b832b02d22c3c44482ad16ce2b3422e8b63002a2b9433d8fdd0f221e9c3d485950b36060c78c82030cda520c96480ad16a9060e92582b6815b02b40c147918cf611740b48017161e005457293e910360c3c18a832b1be61654925879105e23a0c25f4791855a05a4587845d16c60054572867b002e4e8c9f48df30b2a492c40d831523223f745ae832b04121eac3c88b550ade12fa3c8c2090cf611741568b6716c61e445ae47ab855a2d9c64d8b550f231b7c94c467b802e0cac0b48b0f002a2b9440f867b102a00643c892d30dd2089439dc73b040d1e964158db32a4d1e4600b881f0cf6205400c86b30f4a19f233dc017103e05a4587801515ca0cac3d387a90b2a492c33d82b78dd249d415b84be8dd34e749ba467b9e3219be96992348cdb1e9c2ca924b0f520cac388856f040612fe03c9289097d11760b48b0f081e117400b87ff0f52207c33682b700321acc9f5466d88ba005c33687ff255a1e9c2ca924b065619bca5d84bf8ef655aa22ec45d002e0cac1568169161e00545728fdd0cda19ec2ca859b00f2492c337927529764bdc19a877b0706216425f81a68cf73fcca5d92008cdf01e4925817103ae069a336c01702d20cac9bc85950b3601e48c792890cfe52ec04d866e88bb0ab40b48b0f16ba00545728fdd002e0cac16480770676492c33692ed167e15bc22e9379019a166c33f866f100a3772337c6b3003111760b48b0f16aa1b7c1568b67159a1d5400a8ae5070e4bfc1048afb0e020d3485b845c8cdb01dc5668b0f2496340c4f58afb15660d34122863888bb0ab45b38a1514b22a541a68245267e223444892a11b5e117422f87bd084a17545d1461da5ee4b622d4c3db2921005e0b48b0f081e16a447e8443002e2d541568b6720b61f343d88169161e19ac30e866d0b3619bc96992748cdf0cd41798b3f0886061c50a8a952b1e2234447851f0d22108c73488f111be07944a7892b19ae1324aec82af15f6116c1a6953f073519b62d488fd088618743418ff30cfa066c34e88df27d2006419a952319ae0f6c9e9461d802e2d541568b6720b623f43d890fb01fa13a499b87048b53005c15688890b52187433693e90d0619fc5e785950b3a1e8c34e86b305da00643379205012a46bc43b466f85da4f4c1ed91548cdb05a4587861d15f60d342d480171112285454a93e90cda1f9c96980750b2a19f42e192f50032468434e82f324f62cfc9e9931907b6079c5ae8cbf0b0119b60b4861d0b520bb417184410cda0f641ed8ab3070e2b345878afb069a4de497a859d273a081c11d86388cdb0ba4220920b25ea077c670461d8b5222240b483cb27d2187433682ed08820e02336c3cb002e1f9c969807501664bd400c91a1218a294a30ec3cb002e4fa4341867f179e55ec2ca844105d2387497145a982d2158e587840f802a2b920b4c1690f62103c16184731be21042207c5a9081e50ec5e185950d064c3c0bf440f8b5211d493a859b0ac61ebc204840f2085158e2cd8169117a1a14924856302fd16a616285a927d249d22ecc2211ac516a623a941c82d305a4a50915d229211d42cd927482d30cac0bf8169293e410a2b4c2c308e610422b1c59d295e494445e867c8a57005c20b82e3179d121e09a81ab02710fae00b901d18ad0bd619b8078859730e403c42ad823e0ab4a3c8b20855b2ebc16582ad023e1e1c8be8b31265a21bc45a42cb855a06f45aa8b3f1662047c4368b5d0e921b7c165878d16c6411c63f882119550b2e5aa8b3110da2d743a482ad26f621bc57d811f05960c5c9ea932b16c50b2e598852d266107be0f78710855b2ebc16582ad16c6195c598811f10da3e445ae88870e9e1e1c5aa86df18fe1fa482987a68597195caeb811e855b21b415686eb1ade0ab45ae86df0f621bf427494f8855b4b045aa41ef844608b48874169a2ba273a043c79107d63e2402880ef2afe01e2042c67d0b2a026202bc725199101169f28c64802b0114156801516ce015c21083472b9e0dbc05e8acd1dd6309c01482fd129a)) (q (ReplayFast.packedGroup 6 0x36d21d6c23f14c2568ca2940c780b6017403d807d00fe0164aab823f14c20f442078a65075a2a441f580c711be2a221d6c7e1075a2a22063c05b00ba01ec03e807f00b2555c11f8a6107d6031c5448a6d067a1314265841b2466077c44786090f621872207c23f14c2029403f807d00f6017402c80ab00b6103c5388c2514ea19c42aa84e90e4e555c22e8a7901f618fa393c0a5047e29841e6840f14e2309453a80ab0ce215542748efc8ce308fc530840f14e2309453a87532bc1117605280ab09f21d7c2aa440f94ba08fc5308153014a029c2078a812206034c09c440f94ba08fc53083cd02a6029403f807d00f60174053805900b621d476e813901a60e0c3a3823f14c20f3422e8a89081e29c21f7c3cd29ed0eb61f783ac87d71d6440f43ad875a3a7a0a9c3b1047e29840a98a69076e0ef45328a5d14e2079c1f5833d11be51f42d4845b249618242828a950bb3306c36c45058c12237c92c93630db10fae11f8a61184a2a241f58a9514ea1d94438945287d708fc5308c2514ea2a243b2807f00fa01ec02e805900b60fac3f58a85142e32fc548956d103e555a1f5c23f14c2309453a87651d3d054e1d8815314ba0f0c5328a7107d6103c54483ef1d3e2a22207c3eb047e29844398a95081e12fe46f88ab08b631dc0ef92f688fb1e0c62a440f91be08fc5308873152a103c548833d07d622ac22d9571098a182420d8c5b10b90fae11f8a610fd20fac544833d17a629d402a847d0e861d4c6528a8488fb08fc53083eb15121fa45e98a75014a02ac2a985232b2e514a207c8df067a111466b81e5187651321f5c873075a2a520a9c23f14c229c40f3815315120fbc74f87e9075a2a54465847d252e4e5a1d6c7eb2bc1054e1d8815314ca29c443c823f14c201fc03e807b00ba016402d833d11be51f4a488ef108b611c4abd841b152a29b41b983470f061ddca4a95571dba29f436f8ea5080219c44564153847e29849fe815307d62a048a9823f14c21d0c3b8945282a708fc53093fd02a6034c53c860f00fe01f403d805d00b2016c207862f09d20eb43c7877d15123b7474f87eb10e62a521d6c05b00ba01ec03e807f00b208fc530866300a212fcaab80a901560eb42be8a890c0a20c440f87b121862a4225fc789209608bc9218718881f08fc5308743075a2a241f7c74d2bc1054e53c823f14c201fc03e807b00ba016402d91032aae0fac0a9932e87d729e453a875f09f22fea0a9c22b0442198c028916b02a601e40838fdb0c0a1414aed8574847f1e44546823f078a297403d807d00b601fc02c805d081e3b743aa8a7128a6198c0f383eb22622a221f5c8bd00f601f402d807f00b201742078f7f1db908fe53884bf14ba01ec03e805b00fe016402e840f1dba02a40528791151a1d5413f824514d23d0c10485d901a6351c45e807b00fa016c03f805900ba103c76e8791151a1d5405480a504fe08fc39384bf14ba399453e85d928a609b453283ef01c20fac53c44bf917a1e44546889b00f601f402d807f00b201742078edd0eaa1f0c456869d097d1f0e03d807d00b601fc02c805d081e3b7405480a50f222a343aa88bd04fe08fc393824514d208ec22d88a714e20f4c69a83ae847f01ec03e805b00fe016402e840f1dba1e445468755117a226c454869d047e297425fca7111be3234a29423f80f601f402d807f00b201742078edd0f222a343aa88bd113612fc5489323115202a4052827f047e3d0c40e8a19014e27542ec8137016e19244728729126e26cc36f87c3043a0dac447489b917a01ec03e805b00fe016402e840f11363b7225fc8d114ca12fc03d807d00b601fc02c805d081e3b7405480a50f222a343aa827f048a29a47a18209014e0e041c383cf01a622d2468c07b00fa016c03f805900ba103c76e8791151a1d5413683591e860fbc10487d900f601f402d807f00b201742078edd0f222a343aa93cf1e622fea45eca950f222a344688a9500f601f402d807f00b201742078edd0f222a343aa80a9014a09fc12288bc91a30eec45ec87314d1226e7bf8a888f231e44544807b00fa016c03f805900ba103c76e8751015202ac41787eb2bd921fe0708c948f2329c403d807d00b601fc02c805d081e3b743c88a6510fe29d43ab945290ff01ec03e805b00fe016402e840f1dba33f44378a5d10fe29a408892e68f2329c43c88a7500f601f402d807f00b201742078edd0eae522a3c8c78b18e519ee28386368cdf539c11945d9814a029c1e28138881f02a4052840f0bb22a4433d8a710f2221b4546887110ea2a5453483bb1e86082444d827f04761d0429180a50156154c7328a7514fa14e429b88d10cde22f2468d305070e165420d8d25111d22f605280a701a603b445ac13914b919be10382bb0cdd226e05480ab0fd21ffc4178a8891270f6c0f38d1e903f02a405595e4900b13a45fd47918cda29c4207867b014a029c3b387610ed22a245408a750f8e374c5ca8f030ade492c03c944f0a1208a49448a5d07060f141e58a690edb044409b467b94ca1e44544805b00ba01ec03e807f00b21db4aab82150cf51db63c88a890eda103c05480ab10da1c4454687b10ece20c23c8c76d0f223c2c540479194ca09b4375886d151a1d841e083ee8edb2994136820914861e4411c82ed0ed91eae3e3931a8f2309b45218a65081e) (q (ReplayFast.packedGroup 6 0xec01e8743023e311c522411f861629443bf8a4d0f0e1d0c01d803d10d6403408f430b8e3621e47ee823f9482185c7054153869e516a063c3f9115902ae02c8ceb0226564c456890f0726421a054caa919922bc2053c2c5057a05e40b7859300f102960ed91c31bbd01fe25b807d85520aac12a920e80f72a7457691fb15dd01763488e9a80b701640129045009d016602d805900ba01ec03e807f014e2a340548edd06162a440a98a7d120e20cc32b80a514ea41dc11f80c6814b054c53e80a7151a02a441994f909d201ec03e805b00fe016402e8edd014a02ac296854e82a701ec03e805b00fe016402e80a91dba029c546886b152a1a840a986570cc229e467d8a74847f029c546823f07d629820a9c0a7151a08fc530815315120fae4ce8a7082a701ec03e805b00fe016402e80a91dba029c546886b26ba2a52063d5570a8e2a22054c66d014f016c02e807b00fa01fc02c80a72aae02a43ac8a890e8e2a143af8a75047e29840638a9114e20cf446f881f17a6568c54a87e910121ec40ef88fe818f016c02e807b00fa01fc02c80a72aae02a43af8a750eb22a24305874311a6278c02d805d00f601f403f8059014e555c054875915121d1c3ff8a848153054c02d805d00f601f403f805907d608ec0638a690c3a3b740548a6d22fe2a5448388b508ba29d2054ca7100b6017403d807d00fe0164053955702a60fac11d861d1dba4a843f480c724a602a45448a69047e2984393845b2a0a0e6473f83450866299420b819d29a91c9e02d805d00f601f403f8059014e555c1f5823b0c3a3b7495087e9018e3a3c5da826a8c3b02a454487ff047e29843bb83eb0476031c534815310e22a548bf8a7114da0cf446f8c49246652c430e40a980b6017403d807d00fe01640539557015202ac41887b315220c2e50b8a70814f0fac063807f00fa01ec02e805900b60c2c5448727014e3b743a68e9f0fd2494c3d440a786162a240538a750eca08fc53087270ee233e45fd40a7847e2984393956d14ca054c05280a71aba29e446880c714d208fc53087272ada29941a283eb0476054c1ce810711dd1c9e1858a8907d608ec0638a6902a608fc53087d914ca0d14462876514ea0e74083872714ba23be6158a70918b1ec41858a89015202ac41847d98f6229c41858a89047e298405480ab10621f643b28a5d184a29d23ecc30b1512054c11f8a610152029405380ab10621d943a68a75150a04e406992f8861729c411f8a610f060fac06388df0fb22a5446291630616201c135820119dd23164628a79008a18723ecc23f14c21e0c46f833d18aa1f6454883eb0476031c534815311de1ec463281e5111e106ca2e84c914ca116c95c48ff9b12223a477c8df047e298419e83eb018e29a48b188ff10c21fa48c88843171229b23ecc7d9181a4d0a462c23f14c21e0c1f5823b018e29a40a980a5014e29c419e88df18aa23148bf8a6d1bb648cc53294b111a3551c52e48c5847e29843c18a7111be0cf462a89070fca2a4486c90e701a6106c99994b114ca038452e48bd8c06006244dc63f0a2e403c1c3481f8f1e182c6d1936317a620347708018881f0cf440f43eb80fe01f403d805d00b2016c20783eb1dba117453a889b152a241c45aca6d0c2e29c406c80c714d20d3411f8a6110d21b7c54087892a263e6c53280b11521226e1f580c710f2229443b445d80f601f402d807f00b2017422e8edc900b01441f281e7185632e40e6908c8fc31f7c60643eb881e29b41f58a7510e22a540638a6908c2277c0a98a71115a08fc53080a5015626e476081130c92154c3a1875f1502544c3f28a652bc62a421f5ca71081e29b411f8a610efa031c5348871152a2e243f48bd31512285c54883eb15022534a898a64881f08fc530840f14e211cc23a847700322a5444d8a75100a2a243f08a850efa388a402c40f113629d422d8a7108ee2a542398475003201fc03e807b00ba016402d92151dba2014538489b88b629c423b8a9508e611d400c80c710f208fc530887713be29f445a889b151122d605480ab0eca2314418489b8eee202446f8ffc903f0f948c947e1815202ac3f04805847e29844558c0b0fd22f4c54447e18fd61d34417476d88261cce0b980788e4f031c5348153014a029c3b6440f818e29a45388153047e298403f807d00f6017402c805b081e2a44393841b085e223c53287b1068a0db410487332aae1ecc37b86fb1512568c5fd4733847e298438887170e861e24402472794e21c9c46f8a89047e29842078a9107d62a046ed8a650826056430e83e503ce130ca6583310f8629e46fa873314fa451c5e2807900321abca3b4733818e29a41a283eb150201fc02e89d500b2016c344924d0c2233743158bb30afe134c7db88690f6213a43d386e70e1e1ccc54247c38cb2496c3c8c0f924c51c9e538823f14c21874338c3e51d6518760638a6902a60294053876d14b9103e46b8c58818f29c4063840f14ca054c05280a70ce2297430e813901a60384aef8a788ce3031c11f8a61075a187653a95e108bb1d4ca4543ad83ce0f4433187891856014448694eb023a412c03c81a523fe00642ff8e912b21031e02d805d00f601f403f80592aae21cc54a80c72bc2103c532847114da005454888d708b608fc53083d10e361d1c6058a89067a0eb43ef8c3b181a) (ReplayFast.packedGroup 6 0x20c06c8afb007a2be41ed811f007604c4448841b13d62bb44468c25156e27a41ac93e715ea1ee4063821da1a6486a063c059000a22442128aed111a0b6c20d89e92382337cac98f692316034c75c8ba1071222ac5bf82091e79020e577821d00b200f457c81311122106c4f58aed0c2227a41ac869d010619cc33a8afb018e466210ecaef000a0164098866303ce00f457c83db13d244c436b959115ea232c3028d2315f62bc4047953715cd04c601e8af902622bbc34493fd15d904c601e8af9023e309455b80d927fa2bec57686930d22001402c866303ce44c457a89e90252151409886a90d561a74ac885f11d762dfc0a3d0651741047e6128ab70e861d8408f403d8cc600f208fc76715e21d1457a403b83ce198c0a3803b13d63854925403b800a01640a3803b0776047c46f8af50ece198c01e8af9017a2bec0f389e9184a2bb410e830b15de385492586a90d5656442f885ff1d76240c6cc8973248e518423594fb115600643f484731d1e2f0a185c21d00760eec05e86a115f5087601d83bb023e237c57a80bd15f604a42a28130828f00ec1dd811f11be2bd405e8afb0252151434e93fd026301640028aed2382341cac9890f2316181a08fc03b0776198c0f3811f22622bd208fc03b103a047c1dd83db0cc6079c61281312496181436e413181020e9c9c984c726aa073c89a85df0db9047e33181e7184a0f6c36d8c8d0c0a492cae240bd8cc6079c46586d70107232c1ed81e726c611fc263924b0c0a467a040c4cd05d24e4a01ec1e7184a0f6c46b91312b8d00ee612803b007a2b2c9049222807b020401e8037010502166cd838f13bd020e6128ac3157e2adc0948083010a348c56392ab1d8e4e3455c4085800a01640948ac3010603645668889157e2adc4f0854510f21a4c34881e70cc644c47638ac7287a38bc44795932316301c4798b7f1332425c5d0408380b2001455f89e11582329c6918840810300ec1ed838301da034c612803d007600dc1ed838118a23abc5cc8ac1157e4364a268aca807b309401d8037157e0f6c43c8381070608a411880d301ee03b4a27803d28c202040418fdd0e122b0486c8c691595020e28490390e1d0206284876f0a6e328c2b981470aed00f61fb87d10b26137a01dc0370076492c61284451596106c43c8513111e22443d88ca7172a40740f386050cc6171436a93270ae500ee61284451596106c561888f287a00e60f39588806f197407d89eb2496144431e40058cda294451a8005006e153c01c8a2d07760ef45128c25144100e608f8875149100de0028d950caa3dec01e8a250cda294401d8037148a1d8413f831f0072291400288c514aa28d408f8a490f6629343ba87ff1bc900e601e8a25116a28a40028d95007242fc5104039807a28945228037007619b4528876104fa084c02c88c514aa36543108037007227347058137026a218c30b818f111a52047cf403d800a365432a8a35006e00e401e80bd145230941ec8a211f16194409b81350d3a074c0698e151d6100160428a351b2a04c45148081149a00141d88e8d11f9001602c866d14a228e408f8a49010a28d46ca81311452025c512876901021ec44628a55010600ec01b80050072273413e827f04120b441938953127208741858a2d073a219466a8ba1111a0664447430b9b2a04c45148a35006e00e41e5901506160e12040c0810a9f28a4098c66d0d02294205ec11f02622922040ca39010a28d46ca811f1492025c5128e2b0102288432c8892810301643368a510eca00ec01b80810072273401e83c522da4abc13f8553026e0b442fa818f0e4d021651c866d14a228d46ca8037007200f405e87650aa2154c327865109d217d443386170d3a29042a7865914421f64514863f01a645b40428a248fb301644628a550cda294401b80810072273482f83c31cde1c9c09b454f8c6e3652098c87512a902f65268a35147202f446f866d14a229143af8d95006e00e401e85530aa219442f884e90d3a18fc84686d901a628840e98130817b28e408f8a49006e00f43b58f030e1e13a43ec880911a602f42f8854e817b365408f8a490ed61c3c2878f03142628d405e885710b6234419e84bd00f239d411947d99472365408f8a490ed61c3c2878f03142628d405e88d30fb228a44778fa48fb3082451a8d9511a61f64512822d00f223be0eb816c817b047c5248d951e06082450988c514aa28d49259233145202f451848d38412088c1148a250fb228a20b6d10502da069a3ecc66d0fb22942468c66d14a2082408f8a490ed62fe41168a29144a1f661e087d8918b285c51a48b5948a19b452887611e691f663368a51007600dc3b4827c8e8b374c5fc944e8e4f23c483d4681823e292443a8a2d076e2552336c11f10da292230ec60b0f023f5222ecdd324950fe61ec8c0907d71e0c117844317b90c2e069830a87270da4448423f91b20974a9588570c063ed208fc23f023e294401c803d07d628e41c98cd914790fae01d8039007a1d4c39688631a950e4e08f8a51007600f483b8daf1489047e06c8a59023e1c6c01d803d1066195c1c98a4d0fd60fac397400f9066195c467800e87d71d143a78a451ef628e21c9c3931d8628d21c9c833277a0ec49fc80d3006e00e4185c1351441070e46c883327f2195c3058f9d0d0206841a181c2823f)))) (q (q (ReplayFast.packedGroup 6 0x3e2c1f081410b8640d48aa414187c221b441986571f1606849f493f9001e21ac0a0832b1a42111c04a859504424b0c8ad8c711a29070e08181a110da4fa4419865729f24fe4007886b03863e2c175832b1a4202542ca8079044a32ca175c86b10da170c03c82ef05da0e041ee8ba88387040c0d0886d27d220cca7c93f9001e21ac15691bd128a495c368801905863bdc0e185c300f20bbc295948523620c6c64f41c390da4fa441986d100320b0c0d093f9001e21ac1958d2123ca45348a487a90b2a3dbc1758c710199040e0d0886d27d220cca7c93f910d60ab443781032836145c0f7953328a2290c17587a9103645349e59256834321b4419865729f20684081941b1ee2145c63c81ef28a21ba20d0c86d1066195c0d083170f1a4ef40e183e1149d068643688330cae53e40d08f890aca0f8c94641a190da20cca7c93e91f46195c029954f149e41447c58ff325ee39f20bacac51586151c563407b90de01ec57c91f515d101ee43686b904ba1ae443c886f02ea2bd446c807b0cae21ac47e87cd0c6e18ec07c81a5034247b436e8f9d0c0620dc8908a4f0d7a420400f95cb120a0b1a35cc86f02ea2bd446c886d0d7215948e346b9912621bc43c817515ea01ec35c870f0e2207bc28b850f0dd3290c37448b58e1e145c28786e98e6a1ea497b86e926224b4a35cc86f15d6224c0ba8af511b201ec35c88b5189205ec03c48b59f0621bc4d88af08d73195c435807500e618dc31d851b20a206940ce81a1003e0cac5be920108261ae40e786d6912721bc0ba8af500f63e0c435889305590f8e437886d07c64bda43cc86f02ea2bd403d865710d60ab47c18f8b11fa21e4449c78b02822bac0518aee90f321bc03d8657088e2ba241ec77f057331947d2417580f622244378f8310d60ab440e93910cae05d45678f8b26ba2bbca0d8fbe82eb01ec437886b055a3e0c444881d2722195c3f5835902ea2bbc9fc94f928363dc428b88ab11521a7433f94f3019a463c0ce938705724c44aa093b482eb21ac156935d1f0501ee43582ad10de3e0c436883315de01ec9ae8af480f721bc436883d15d605d4567883300f6159618b8cfd028905d64378ae910de20f4575886b055a21b44198aef0d422bb43448de91f060f740ba856515e105d646d878b07ba21ac1568dd317f2492c03c88ad26b206840ba483d90de21ac156886d10662bbc3508aed19f63e0a3ecc75718fd1d162f686bc8d732e3435e86d687c7199471588d9119a21ac3f481dd07c61ae436b472795a62f9c55d46b990ee1994715916703ba0ab434e81cf039a07240a78f6f24d90f8e0ee88d90cca0f8c9af8155107a073436d4681a2223b6c561466d8cc61ae2328c9ff2409181e02c80050a5a47ca2efcf6116150b763aa8b56843b0d343088d70817b232492c4017817a005a0a8c24104922b120a3c8c901b20f6c2178c1908ee00ec6bb81db003a006c063c0ed0705020e18482dc807b4d8c36b403b885e560a00bc083007630942a281e70cc6005c01e815100ee168430285df11be564434e95cb06824ff41ed8359028e0fdc217821d0986031c22d88ad17ed087602c800516922da45b092131b72243c91b8f5b1ee5062e02c8c290439031e30380591bd2224444680c713f237b4599921b031619d2063c0c71121181e02c8a1516d22cfc68c821d1121177e01e81510aa31814a374445803e48020a8c663249627ac00b81e7010600ec61285452262492c1ed81472a6e05445a58b69167e2d8c6748b5482a3001402c8de91b721114614959302a22b045a48b45168214ec7b49463180e1ecc6cc8993197a153e2fb906282a300146148db90d42366c055810716a60a3c0a844459bda22a445687e908b6374426182c305b9051e0a38131020e0544069844526da277c59944459852564c2228b0321b22c32222c00500b236e41a68e4121821a844bc8d99248e2d120a3c059142a2d2c5b48b3f16c62c3c34490e72202339c8308d23069a109426a954482633b046cd8b02802f198c0f3854f1c2a492c86b93e727fa020c01d8c250a8a04c400b80190bfe1b5200bd24b035253ec0028059002e2c3458789ed15722c045848c072b263da43b388f316fe26642fb9463028d005e02c80050cd60f6c1a680171d82430423085df22fd04c633181e70a9e385492590d7010600ec1ed809b1972011c0f386631c2a4f9c9fe8c250a8a04c400bc01716d104c602c800507b6492c09882f30cd60d642228551069a3b048bf84611e5e177e0838c3502a2240c04689b901ee24ac4a7886900f207e41648577855e15a61ff8407031606c22a8c059000a0bcc5868ab916022c246dc95931ed21d9c47989990bee154445587e90ad2130c8f287b1111a223c41881990646465a2b4c31f061237222a8c45b114e3bb426144459c821114456454f81061a7435786b30032153c50b8b691c822c3421785688a9f0f6c35786b3003200e433181e71972011c34e93fd010600ec6128879002e390445488ad0fd2111420d924b085e223c8d1901d174d111622d813109862ae45808b09063e33ac3b3839704fd0c2e55f8767167104c6239811f88220c2426140c780b231147b4821c81070164002803b184a0f6c55b803d15f2047c0988891083627ac04180d915f60c2c34e88a9115a243c8e080c71af6462c642430b80b2) (ReplayFast.packedGroup 6 0x495a0b4c86d01262cdc093800f1bd201ec4378e2b02d20f863329166828b0f74a3c89d10a01049e0498b13001e2c540938093001e21ac156886f10da0f8484593872ac205121f0c86b055a21b435083e1119a3ca445843e190d60ab43508127001e024c4368145912a05145698cb7154215949674145824e024c43582ad10da05149c793cd0a01051633088d90f1605141f08886847f21e40d041ef8fd208fa0b4caa51a9a2c8a093c09310da2c64007886b055a422c5888cfb1625046636881a08127195c08c80930efe049c0229150824f049c0b4811901261dfc46c865710da07bc1f6444194ee2b2a093c1190cae26740b4811901261dfc436812718f2290c45a41698126046432b8f8b1079024e4368169012601ec9fe8aab0222003c5a1886b1b360ab2049c11902d21e3446c93fd001e195c03d8727088e0f743a1878b11720914220935907020824628809315460ee413d831f098a133422d81c11d2644a420b9256812704640b4878d0e4e195c223878b27fa024a220c6571f16046446c800f10d6492c2208f8f2b6e0f9c0ef84b508161af2049c07b10d6003c156886f10da55946a68093154d22e608c81690cae1e3439384470f1621ac007886f10da55d455e956519611e363c683e127791c9e55d8b1700f604640a29573162112c656a8d4d1535097612e8aa3155255cc54c425d868a35c45618f1b164d052e3c5860b2a9e37942f5814a82d321bc03d81190cae18ec0698169062e4edc3938b1682d321bc03d86570c76034c7f4816915a6472412e8aa082d3195c31d8fe910da21ac156807b0232034c0b48617133a12c456e89e515362ad43aec111077209141ce839f069e0d44234846711d6193a258c61700f621bc4368d3d09622aac12ec11104b912c64378d3d00f60d1412e81111ae22aa212ec07b068a21ac156836f07363b0420d845b0826495a0b4c1190cae003c03d886d16822d0c58a8ad9133a345c560411990d60ab44368169023209749c743e7853201e212ec6570c76233c44c93451139046643681190f0e07be12e81ee823321b40b4886b001e0ab458c84b1224604620b4c00f00f621ac156886d02d20f9c1f4875d14ea12c6436886b055a003c45c8a5d00f6297c3f584b11e362caa53bcb2f1e362ac252fc86d10d60ab400788b900f621bc53488a88ebb05a41f391f510d60ab4436875d158a2b0c563854715951d760b491f507ba21ac43691bd076201ec1f4845302220d140078a5f140a2d5c5ad8b4d16861ecc3ae86172a7a223c37186e10852109c10a8ead06e20bac06a889294bf4b9c03d4797958a151c561416982d209b432b88dd110e21b452f879726a221b4435800f23ea237432b8a77193e4e8c3a293650c6d29de31b8e5f26c9297e0b4826d10d6003c46e865700f60ab4437886d117238ac8b38a5f14eb2d0c7068aaa94bf22e413688870e86003c03d886b055a21bc4368a6914bd29c691984c494db09143974a69aaca2996350922714c333245534a5f917221ac156886d11521fac50484b1257a240a0b4c00f10d60ab4436816914bb2b1c560935d158905a632b88dd110e21ac00791f5055a21b4a8c87870752342c33394f882a704441dc839e800b00140a940ab800a02aa02cc05902d11e9600280590f49197e02c865e94b301647e04a57800a0164aaa4a55800a0164adf44f1800a01642784a5380b24aca420c00500b22102528c00500b2540a527c0591fc1293600280592781292600280591909291602c800523f92906002805923e501be02c806e931f01644c74a3f80b2001452f4a3d80b200147904a39800a016460749cb80b200144e54a37800a016451b4a3580b200145c8418180b200140c04a3180b2001453b4a2d80b200146a14a2980b200145e54a25800a016482c44a580b200142524a2180b23bd250cc0592331033e02c80ce807f001402c803e941701649b94a07800a0164a4e49ff800a0164a8349e780b2491a4f1c0591ea1278602c936e93ab001466849cf800a3a9a4e6c0591c7926ce02c8ede93630164a9849af800a4a1a4d6c0592919265e02c800520e525e602c90f292c30164002901892bf01640028ca892ab0164002923a82bb001402c815c929b0014850494b800a016475b408f80b20014047493980b2486a48ac0592431174600280590ba1242600280591d31187e002861e920f016489b490380b2001483e490180b2452a479c00500b2282a478c005132d23be00290e291db016453f48eb80b2405a473c0591d9523960028ee491c700147ac48db800a01647e648d380b2001475c48d180b23e7a277c00500b213ba006c0050019232600288ec918b00144734893800a23aa43cc00511c920ce002805916fd1ba600280591aa11b4602c80051b311ae6002805911e514ae002805912050236002805901190f8e02c88f086570164734406980b201a2175c0591201070e02c8ba08343016465e414180b23b5a081c00511c5021e00280591c2101b602c8b84801f21b441994f9001e21ac15681a10206070c0368d2120a251e49c7406d8206068443693e91066195ca7c800f10d6170c3f382ef00da206c3cf831b290a501a036c1a110da003c081883329f2170c3f382e905de21ac0e1814127f2195c156886f0cce01b40438fe90cfe410c34e84c0828321b4419865729f2)) (q (ReplayFast.packedGroup 6 0x21a40f88361069621e4510888e83db27f4599800f168e03840e08b410786219c30986151cde0dc40f68b45179613d42438a3d0f062b02243c20909d236aa0f6cb3301c2003c5a383c310ce0dc410494cd084e39bc30a861310c627f40e08b410eca44045e58a3d03860bac27486231582224c44681ed0f621c643b88b430e5a1cac2a4848714992f2e59980e1178b37a43174bc38da221d41348aee838313e45e1862e8237180c30488df292e492c60a81c103ca310408d4bc39afe1a4c52b455f91fa4bdc42b8f5f0abd0096012802905012eee1e28f10975f079c1e7842f08e2131c46f948897470bf40478ad890732a9c58183bd21f900be5cd8839118e13243f08b9b118e20e4264802f101e2d6c47e8bb508862e86583801515b900be4639363005e4e5a41cc8c7066a20e49cb4b9b88fe12045cd801903ca12a430188fd26fd2e6e23f84810032180c9b18b99918e1b62406c477272e203400c8b9783be2e4642186d8970b0cec6194b83868a26025bfc08d12ad2a56305942526c644e2548d22f1fbd25061f28940951b0f2c30486032af655c2544c33d29612a1630d806c95033be40d04a7fa1da060253ec0b7073529e69c389de94ef0b0ca5441dd83ba04740aa46318056009c318478b8f1613fa53ac0b90312059a534c92710652996070884094c330246ac85132495297e16d8a5894bb109446949a7934e16fc9cf4a19a1122af24f1c179082527464a68700933b13f438049378bee24860348998862305cca7f420586220812100c20104c9237643c8936847f036c071823e91b3120498e48cf9db2278a410cd91104232d209dc0f9027523367ae911e918721941a4834b0e02003490f48c19cf2006245cc3c1213d04ee1f2813a916b248437445fb8a7218042bd43d7823a2202172c05107ae17ec03c91850a0e0b941298fdb2b490b9615382e5055117ee28885fb0af922c61eb890c912b1fac5dd488791be2c52326cb1507b6003c5a38b4b0c9a2bbc00b81319666003c5a38b2509f22b041dd81e707b627f46f48db90c5e02ac069869d0b02371408386030c1204c49259571288a3af2326c00f162a079c5999295110e2c9427c8de90c5e034c2c08107023a193400c869d0c063712443c039162921f65da939685f34b64301860905f20062437c7f1106521b670189cc90d7035c479483d918622723cbcaf7155e353459647958dd23004125414f83ba470c0a746cd8d961b341d3478d832e56620c7c1370da2063c721478b80d2260a24bc1cf23690afe24b8817057d125e9d184968f0f56ac3684785918247da3bfd1690a811c5638b8f0f0e291d5e04a863a8e4f3e245c746db81f60f7c11783848ccb0ba4add466180e654841728bdc8cb72e0451846578f0615c61e69152891b318c96442bf891a0afa2b2c09907b2145c77e456184a63182280c0fd29c201e2258c6d11d01127693e8716888f03e40d344418b861c3496443ed8fd641ac41543e995aa431c57f43e1813e0f44abd8c74876708442139112875308840ad4395a2b2510a1a1c19911a10c5e9e1836c85cf177c434426b9d2a2b243ca8af684bb08a45ef423790ca0eec51b88ef17021ba20f7c3950c9d05a624e889282970aec03c414591261ba2093cdd71685024e464892a80f7393459b400f824e285c00780931bd201ec0a283ed062e09b40b4814b1c560f8422084b1046e1d5c0f7868904d508de59291fb154507be436886f10d601ec007814507da0c5c0a5826d1c560f84156809302d20b9c11b82451bd232dc551825d0a5a1dfc0f7872e846f08dc15642e79bd2299211bc26d1a0e4baa0a5c12711ba052c76182370ae251ba11bc127029633f40f383e90cc20c5c136814511ba024c437935721ee533c6fa82e70996020c20c414b82d201ec18b826d024e024c007886b055a21b4029814b046e0ea482684528297198446e878b0c162744aa7814b068617a425d86da82d30c5c13683ed028a21ac09388dd012601ec156886f10da2b5c0b48345076653141f48cfd1c0e31b218bc145024e024c18b8b3d15ae2afc144865b24ad0c5e1f68145024e003c0498de900f621ac156831716922b04a3c8b250a5a111c3c38ec314c1111ea3c8ad91682396c2a38784862f051409388dd0126003c43582ad10da0c5ca3c8ab51596329c65b8a9907d233f470387970f090c5e1f6814510d60ab418b93c515a90c5e093886b055a21b42238b2f157a1a2465b8aa31d860c5c3c39182888f21ac15686a119f60fb60a2800f024e024c4368b3716b60e9456e8cb715563b0c1f68ac5062e1e1c3c28d2316990fb659b83a5196e2aac1368ec307d20e945ad8b37168623746f490d90c56034c27490f70ac238ac8d493b90f0a33a45a6426b9a9a2a9a0a2c86b0126049c0a2826b1c560f84007807b055a21bc43683ed14d2524a1f6c86d10d6003c1358093024e051471583e11bd221bc6db43e1824e21bc1f043dd8cea19cc7208a1884d70fb44358093024e0514007886d279a09ac59483a521262d32135d3cd07da21ac0498127028a003c156886d04d626748c183a919f509ae9e6886b0126049c0a2800f1bd20ab4437886d10fa199402a826b075236da135c3dd11ba0cf460882ab040254141359497063239621f6c86b0126049c0a2800f1bd201ec4368b3702d24f341448b35239a) (q (ReplayFast.packedGroup 6 0xd9c447491f8d3a4d8c5a588a9115a116ca3e8b450fd6136a422cb330762003c5a38b1507822b041db8aef07862a9c4228b4513fa0054a31905f2202247c58181c308e221d45a1874d17f6223c7b687b316962d0468387eb056e0eb4913917497f7003c5a3874d03ce106c44584c71b2e232c18f909d16952116422847117ef00545814a3b867a524248fc89106d2337a443ca7b069e0e62411ca7b04991c7e2d683428def06544bc46f18dbe3dec5a044ef8e8e136e43a8b42894b12d425d8388872f2d1444782d913fa0f8c48d81c3132a06844c587b10c1e12941cb86f70de218bc43481f10176282c43c8c0f21762d0c3ff8071164a1dd4305888710ad129616c8a58872f27f444782d90df629620e0cb330d2608241cb95ad154e0d843178823168a13a425281c11682223c59287b10f021c621cbc12916661a4c34889fd111e13bc16c862f17960d9406d891f1276028451e84db072e3b22277c6930d221884314836f06920d2c44782d91796068448f887909a23fbc1cbc64f0372045a158cd3713fa183c6738f6919be0bac1b1886909aa1b9c44941ff96860d14739800f168e2d2c1a290c104d22c5469b862113fa0ac412381ff10662f2c5d984ee83ff2c54158839713fa003c5a38b4b03fe2b041a290c104d234dc3fa9499187a30d44318bfb08b628ec553947d168a440438ec9cd105d0e5e123823b13fa003c5a38b4b03fe2b041348345162a34dc310874d0ea61c7c38e8b45164a22ac434840f072e2394ad68aa71c8604ca158c9fd001e2d1c5a581ff15820d1486082691a6e2fdc3fa891325421d343a98b41168a2c9446f833d0f8e47420ffc345218209a469b80150c421d541d98245122620cc4a48bcb05622ecc0ff84ee8de71d1c5a0462389e61bcc002886886d7003c5a387590f66563c4fe8c6d15b210a41b58215068a18b4252862321fd31b658a82d7001e2d1c3ac8c63164a1eccac7838b13fa0d6400b8aa7248a01740d08979069a21a437993a91299318e3d9800f168e1d64ac7820913fa347444784f9213632d420d82d7269e034c1b586e30dc22b6450588f30712035c58a83db154d316e349838b0c1e003c5a3875900ba1ecc4fe8f2b2532223c5928c5b076e0ef456c8aa7002e2c5262dc6e310ca1d6444f8c5b184e0b4c418882b170212c262dc8650dc2309c4ff489f9af636ca004c0d9001e2d1c4fe88a510e221cc6208aef069a227c0048c59a67e117c6f58a370fda08da44fc0d9114a0f646df822f0aca0e142748b3326f6227a627c4771196376c21790e50586020c626d39729a244f2620cb5d01b22d0a616cb4101b22d52613c115073630460dd8cea981f18bc9a780e4981330bc5fb4bfb872e30d45fbc6d11ed206825f9c345218221a47e58d3707363da432788e719d528ee1a280e1214a18b409a82710c4525c683b8545167e4dec57d8ab302222b9407082ad16ce476438d8ca117063f4451d864f03761ba44c389710a650a46263829109912fae3d687a92746179c8c84be984461dc48db41bf839a06fa5f3c6370c76144488280788acf0144152856704aa0064077814e97bf3d4c36d92409137226c31a871697bb0cf46488098901b04bc4b047158cb2195438a880d15d10c4631a85170a1e1cd415e82c5062201e2406caeb10e22bcc06c9559153a2bbc6db95ab17e2352c34e810b119639447508af910e22bcc296800f15ee1d4c55b9465101a159457889298dbe311cad48794901b003c57b87530a5a51944658a9d01b22bbc4f48acf23b200545738477101a22fc57a87e920be31fc99188650206224c43c83711cde24a40d08a75104b1a3477f4715801e2bdc5ef8af10e2a20043e387a91ab62bac3b4887115e614b432c8a9d0092231c2a98bdd0be21a7468d928e8e2b2f7c57880d915de2bd432a8659153a5564438800f15ee56ac57580490ece09b44f48af30a5a2fc46a58ff50aa6042c274871504124abc7448141104a4c8a5efcbdf1d422ba25efcbdf15ea003c57b876101b22bbc4f48af90f66196432a8a9d15d655640248cd317ce21c45794be78a5a2fc46a5828d28ca29425efc65517be196454e4bdf95d620740078af70ec2036457795ab17ba1a7c4388af30dbe14b4ad4803e97bb0364aac887127b51e2e31d863701f2145c96f4009958203645664001801200043c54bcf8b6629625e5cbcb0d1a1a244fc81c2979727f4599869103852f1688180d3178924ee59986930d2227f4434865f111d188e34986910c5e0dc41b790af03e6109c84882ea86c3003c5a38b3301c218bc1e1862d0d261a444fe905f038624bc1b08d05214a121c43295b509d61344311805b2199188e0078b4711121d9c31188750749188e39487eb10e62fda1b0c00f168e2ccc070862d0d2627f4348905f05d624ec31784e911120824311800b09d613cc26884d509ae086c5928b4106c20d143b3888f2b6a1ec4439871916961dbc6b483a48c47038431686930d220f0c82f82eb12fa24ec0e1892f0342188c1b7882303e221e2311c0e1078618b434986910c5e0d8443490af03e6188c27f4487878603846828c2306ea0d2443c84270341070659980e1001e2d1c1e181ed0c5a18bc27586931a3a27f40e0848710ca07cc1b7842703860bac497893b0c47086c64a85499fae45b2243cb330d26003c5a383c313fa) (ReplayFast.packedGroup 6 0xb5c4188c5b0be22d0436a953702922e9c2c7841c873f01645a1878d220230d460389fd1b721b4404686e9177e044430794631326250c002834f073e302412688e90f76153a5e2c00916960fac41c8b430f1a266c188845b16062e945778853154e36e402c8c35180e27f43748bbf0222219443380050c9e23a42688b2520ee34e45a0499b974a2bbc1f58009169601644fe83f708c20d347608397186a3cbc08383db03ce32244ae8b32862300245a5800f168e0fac02c883916861e345d28aef180e0d645818b8b21ca0af495490cf1b721b444b2899313360c44446888f033210ac03382d305ae1a54418860f18b617dc5a08ddb15820a04744854b154e18bc1ed81e701a61602188c00f168e0fac0048b4b219e2e945778c071b721b444fe87b10f661eec3dc8b410342376c0c38ac128c62ccc83b885324c60c445928aa71c4e18fc069916c974b20e426d478d903a003c5a3878d0a7520e61f58009169627f42a38c0b0fd62d0445481bb10722bbc5d28b030d5225745998565021d2e961f5842f1bb645945d7810f14c3040493f4839801e2d1c0048b4b07d61fac2a38b4113fa3b9c5818ddb146e2b020d6c1ad03a91e360078b470ece1d945608b2506d70f64530400986d62d0440e8009189e2c0a1b5c3eb10e621c45778b4318621b7c0078b4700b21d643d989fd1a46223ca4082d706d60d0a1f5ca1716910e5e0078839168d06ae0878de9072e06ac007810f16660f2c4fe81e710e62ebc5a58b032b26462c4ae8b4511be2a3425c85cd098d0e5e0078b4700b2043c59981ab164a3474560876906b227f420d842f1606224434988731696564c8c5895d168a0e5c54684b9290e1a7435c88a919f6415a0d5c10f1bd2043c59989fd10e62ebc01c8b4b16062d14ac9918b12b9043e1e58e8d15820fac810916507022a9c0698209021e4b5424680951d5e2d04628878d035619ec59241ab801e2d1c3b083cb00b206aa3c6c00f168e1d841e580590caa2c940d5c0491ace08ec09a8107075e55ec2cc87ac821f08245538059001e2d1c4fe85a10f1a19540878b2500923a2409a819102720b4c0d581d507c624ca3c6c3cb1d1a1fe410184ef80ee0f9c91c863687d70f2c56083eb2496106c55384ef01a610bc581878d26a22c923c6c5a1021e188402c89fd009204e40e98f8f168a4184448819311a1043e31080590caa2c940248139026a043c44881930d2a2e940ea44ef954e168431083cb00b2003c5a389fd070a082431d8655164a0124744888f11220b543c688d087d7492c0f380fb0cb2347c32085111c5501660078b470de2016459984ef15820f141f544ef8de22f1402c8b33162a026427787f9076208846ab44ef89de2d14378805916662c541d8800f168e27f432c8655154e2c941de876515de02642d08bc5111a223c20d834305ae0e041178b4117c6136a5e2c4ef168a1bc402c8b33162a1ecc63844ef8de201645998b15001e2d1c46f84ef1696141455383bd078a2bbc5608a8d067a026425f87cb10b90a6604c8a8d0a0a237c7c786d303be0a6425087f904a604841d747f998421d5a14cc099067a1314abd8299081514160f386591f1e492c4f544ef801e2d1c4398aef077a0fae9fe8aa680b31bc41d8800f168e13bc57783bd07762c545538ac1002e079c59287f9168a51741f5924b16821824282875f00b22d2a3fcc00f168e13bc57783bd154e1bc458a8017164a1d943fc8c6316811fe640e800f168e13bc5778b15077a2a9c37883bb158222243fc8b432ada38d481c47f998e613bc57786f1162a2c0c7738009169513be31086f1001e2d1c58a84ef16821fe41e28ac1178a13a46df47f9954e18846f48c77164a2c540f386f118e62c0c4fe88731696564c8c5895d168a237c5468c850d72271436c869d19f61fe44544c85801e243c34e84b898ef2c546398b030c4227f44398de91696564c8c58039168a25766c6864d8da2279a277cb1518e62c0c378800f168e19341e2895d168a2a344398b4b09de0166560833d11be31cc58186f106b227f425f8bd310be217459287770f6252e402c8b42897f1fa425f495d86b2003c5a389fd0eb21ecc691869100b2136a326cb1518e62c0c31086f1001e2d1c4fe8aa712ba2b044398761169619345a287b31b1a279cac7959318eb462c368464d91be19324aecaa7162a0e2c6398b030c421bc41ac826d184a0f1c6f48b2512ba13e4673934f14c62f2a639c6f118ea31cc5a08ddb162931ce3788c7507ee0d641d8800f168e27f46398aa7077a2c54577842f08e221d45a18c77168a237c6434c778dbe1d1ca2a87b31a4630c4447869305ae25e2639c6f118ea003c5a38c7715de31cc58a8b2503ce10bc3af945d168a318e3d98c631e5531de63b8b1498f3070c87c4c77801e2d1c3788c75184a079c2178875164a51745a184f9275a2d1263ac00f168e2b041e283bb154e2c545d78aee98e7003c5a383bd162a30945534c718aca2d02422c6df29322912378c6f115b10f5e0ed83d68de3003c5a383c3154e0edc57783c115822c5400a8b0308e221d4a3e8b43168a1d343788b250a5a21cc5a590cf0fd6341c4558c7f0e5e1aac37383010f291bc60078b47162a0edc57783c115820f0c5538845002a2c0c2388875168651f45a2874d0cb20eb43788b4118df1ecc636c6ff17f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c64f848128b2365c0b98aa71d7e07b60f683608903003c5a38aef04d220cc20980211795117672282f5976a00620ffc00f168e2d2c02c85f11686151c3f5874d168220a43d887a70f52176c2dc859f057a0b0c9198f7100f20064599816f03fe49fc577410f85ea2d0c0d58b4b142e2d2400489fd17462c0c07f82fd111e106c08781e503be11742fe85c12ba1117603c8a47057a176c2cf801d0829043e0078b47142e2d240048ad90356223c20d905f169617c440e80ff0992131c18f810f105a20c43f987670eca2b0459283e520ee1bcc55342fd903a1ec43d987a71682176c2dc84e3172a183217ac1ab1696003c5a38a17169200244fe8ba3160617c407f87eb0e9a20a441787b1063e1e9c3d485b9057a48cc72780788357003c5a38a17169203fc058c00915b2232c9cb80b1176a2c0a0c4c8d7181a289c26281e505e903fe0078b4700122b6407f83b10de20edc1e083c316922bbc5608aa711ae11e4abd81e703122d140d585f10bfe17f45928c0d25961d9426687b11e1106ae0f3891f0db1062646b833d0c064b643f08a8881ff002456c8189169203fc0d58b450c060c445fb41ab81fe17c40078b4703562d2c0c48b4908b6002456c89fd103a302c5d18b03115622b461a847106221fcc57785ff0bb617f41a28f2f198a2c9464f83990dd219243b286eb0c8a21a42a681f909aa244207fc45d035606245a580ff05fa2d1222ec00f168e06ac5a581891692116c0048ad913fa129c25688df168a302c5d18b0320be22ac4568c3508e21fcc57783451e5e33141cc86e91066041c11d8c011c4e044c322886903f2238c488824d099e09b42c08e6b01a630241b88b33041248a407742fd801e2d1c5a4845b00122b644fe8ba305fa2c0a07fc00f168e06ac5a58189169203fc22d800915b24b643d8849505fb22b4238869d15de1b6466281e71c4d06260c481ab16960bf486b439f83ca2e3a17ec8d708b612842ec418983562d2c22d800f168e002456c82fd2af62bbc1a283111606435c20d8c0d0c122d141b78dc31e5e363461a8cc5031229a40d8431188e63af217ec8d70bfa303444e41ab88ee2c0c50b800f168e002456c80b1169103fe0048ad909560c3424f80ff035611dc2408b030032180c5a2889d05fa2d220d5c3110fca2d2c0078b4701fe06ac5a285f1061a0c7c22d800915b227f45a48c0b168621d4577839f0eca2c942ff801908ea2fda1cfc34520be39ac4188c07186a3cbc3dc811883570c3400481ab15b10c4607f85f1093e0c34255800915b2043c0d5c60310aa213c00c91cb08ea2fdc5a4410f96820c7c0078b47168a14ec41887b10f66228c5a440ff81fe0c349b185cd169503fe25484ab0db100260048b4507d601640878b4b10e62bbc07f8ac103562d0c12283111a9e1a749b1880f066a0e7c2d48aa71c4e394a188c45b08ee3a4c58141ab821e04c64388b4a8257237c30186090032492c41d847f066a1b1a07fc10f169603fc4388b4281ff00245a288df021e2d2c19e83eb100203fc1cf86030026074a07fc00f168e0fac0048b4511be043c5a5881f164a1d4c1fc8b410dbe0f6419e880125b20e7c07f410f80122d141f5813115de2a34087833d097e4b641cf814928b9043e1f5805902622bbc1888009168a2a34560810f03562ccc553805309b62d0c3ae8b411bd24254ac9946312ca2c943c0845d025654a4317412b81a604ac8b28cd92496148c82585130cd911763c686d1125a075409c80d308ba45924b2c0490a5a20e601f878d8fee40cc455475d89b62d0c1f5813115de043c0d58aa715823f24a1786f3966627f46f490950a9f518c60444db82620e5e43a8aee8623003c5a3831115821d5426d431180122d140078b4710ea2d0c1fc86f2826300245a288df02621fa45c48b0311521a745cb92f683a70cf41ec84c482d71ffc5a141319b720e2c0048b4511be0fac02c800f168e0d644fe831102620e7c2d48aa7072e0fdc0b585f10c162c9402a811b15820124782854f0f620be4a2281d31c4e04da2a7c88d111e16c40cc897905ae153a0b5c3eb062200245a2839f0b520e5c1fb8aa711be217c96c87b1111a223c0b587c7168105ae0cc835913fa1d7410482d712f210aca40896510c6219437186e1124a21e40b5810927e603223aec199001e2d1c4fe8be30e0a2d0c2d887750eee25e45928ac10a9f0b4c744439f8836492c44786090f624b62098c00f168e00245a288df13fa0c7c19d833d15820e7c592854f0eba2a9c28281311bd22d043c68b43024e489c520478d8ed64fdc42b475d801e2d1c0948e8902220e5c104916d085e4fca2a7c009168a0cf41cf8e2b066a0cec46f86030c120064925807903be429c1cb816f17810e7e0078b4707d601640048b450716005c553860b067a2b0446f89fd073e215c3ba878116862d04543875c873f003c5a3838b002e2a9c0048b4511fa182c0f2902b02c61a746f48bb8862300245a288df001e2d1c3a18311067a2b043b48761164a2d043058fd486231d0c0048b4511be003c5a3885f1cb237949258b250b521da402a811b158105260f288fc801300245a58ba515de36e41f58009169620e45d28aef16861e344cd831108b62c0c239847500322f14599839f154e079c1ed88ad0d3a22ac3f4842f180e27f4307946318121eec446888f05a6) (ReplayFast.packedGroup 6 0x3fc5a280b10fd2002456c89fd073e2d240b587bb0f7201645cf81c31156002405880ff073e2d245a2816b0f662d0422e849503fe07b43dd87b900b2082c91982b1038a2d0a158c0ff168a003c5a380b10fd2002456c89fd0e9a302c4548891037610a40e181a112a60ac4577846711e21b444178913048a060a158c0ff168a003c5a3800915b206ec3a681e701621fa44fe838b07a6522448383ad0602489c397420b80b207fc1cf8b4902d607b40048ad901fe2d143d98b410f721eec4fe81c1166634dc0e1820a838b1fa443a81c48417002456c80ff168a224405887e917660ac415b83971685070603b80750cb2498a02cc1ff073e2d240b581ed001203fc5a287b3168211743dc87bb13fa0164310865911a23dc40c381c100ee498a0e0d02d0e6901660ff839f169205ac0f681e7001202c407f8b450fd2117424a87b90f7622944fe8b330d26070c45588a90376082c02c923309860c3c0e085e110360adc1cbcc07072d016603a8058841703fc5a280b10fd20e7c5a488ab13fa05ac3dd87b90d26070c0ff81ed07a607165778467056d016607f8b450f721eec4fe8b330d260684445800915b202c402c87e908ba125445588a90376121c1b786251666002456c805906de036c069836d03ce02c44fe88691276082c43c826d099e1b942c08b43038a49bc69d91c2890f02c407f8b450f7600244528ad9068a2bbc0e085e10b7221d495d41ed801e2d1c0048ad901fe2d1402c87b3168211743dc87bb13fa2a9c0f6841b246622442438b3321c2219c1b044878c42145c4688717041200ca0f6c00f168e002456c80b101fe2d143d98b4108ba12543dc87bb13fa2a9c2438b332b5a0d840f68d370c265334034888b130613fc31944878012121a24ac45b0622302c4098b42890f3824243847d0a1e1cd415e876c890f145c23ed1e10c7d11765fb8ad8873f235c44c81ff8f6205ac5a4839f0f6205ac5a488d701fe2d140078b4701621fa436c85f110521f9429d416b81fe2d1405887e900122b64446905f111e10a40ff40ff816203fc41b816b205623f20b5c0b10d3a05ac5a5880f26c505ae68580b081ff05ac5a1845d01fe2c9430588df28de333c5a495a3158202c423e8a9502c644e40ef874488fb2a9c0048ad92b5a003c5a38b3300122b641e080b10fd227f46f4932319be36843488693021628f4243416b81fe2c9430588df01621fa40b5445d81fe2c9430588df2b462b0405887e9001e2d1c3aa8b4302d7201c4048b4b03be307436c40ff81fe05aa0d5c8df176e4b2a0b5cb4101621fa48d5816a824f0cf423e410f868a430207fc8df01621fa40048ad90fca200497b8b491696077c454869d002a2e4458140b180122b6407f80b1168a043c5a4812703561f1c00a82fd16050fae305878110ad06ae0048ad9021e2d2407f8b41002a2c0c09381ab05fb1044704845d0f4d06ae0048ad901fe02c45a2810f169206ac17e8b25024e3be446f89fd0f6223f4447888d03ca132419e8ac1042a3ab4795834285fb06ac09380b1168a043c5a4805911be03fc0048ad913fa182c5e98ac1042a00545818ead1df20bf41f584c9063e09ec24a87b11e3a1bfc77d888d10ca42bc1a144959c12215c208877516860914577927f0903029c3d343eb81622d1430588df03ca077c47e80191ebe01e42c78e7c85fb237c19a944502924b620d5c0b1168a003c5a3875f0ec22c945e98ac0824f043c5a480b1168a002456c81270c1248cc5fb41278836049c3d8810f170d049e20d80b1168a043c5a4805911be03fc0048ad913fa215c42e8743067a12d419a8ac1272e2d2c448801516061b64919888f0d3a16840938b41042a3be4895837512f61c0431488d0824f22b43a189fd0f021dac5928b43024e36f481d8c5f0a5a218c30d81b702821cb2087c10f0fca2d02087c10f0162276c5a2410f81622d1446f800f168e002456c841b086a303458186090fbe217419e8b9d158102c61f5800915b227f40588b4b17462c0c0d5905f021d06ae02c8187085222444478d37032e1ec43d98b3306ea2d04104871723be3e62058c0ff001e02c45a3410f821e03fc0048ad913fa2e8c5818e8f03561ec43d387a905fa0704448841b08bb104c053c2c3057a029c00c858f0b321cca0e0c9fd0f72068448e81c300b2002456c888b11a2188422e8c07121e1a74307836103822a9c1b691f12b220d2443c811711d22c9222ec8330fe20ada17ec2c3057a003c5a381a904d20064577858f0b321ccca2c41ab801e2d1c40e800915b222340ff87eb0fe21fcc5a182fd0b621a442d68b3310ea2bbc134808d12ae117419281ab106111760078b470ece3ab45a09077164a3c148938aa685fb003c5a3800915b227f45e181a083ff003c5a389fd115222ac17e81c303fe2654045906b24190bf60078b47103a1a442d68b33105206ae3b281ab0a7507fe0dd81a103861b444a988f1291e48f40c141aba0ee2c92087c00915b2285c5a481ab1696003c5a389fd17462c0c08786cb03fe417c40e80ff05fa223c446841b0852120422e87650a762c9483b8875179637a457790cf2316301c4194481a3b6503222ec5f100122b6450b8b4903562d2c07f89fd17462c0c08786cb03fe0bf4418831f10521fcc3f8888f0852106c4468e8f20be207403a807308ba17fc2ed85dd164a)) (q (ReplayFast.packedGroup 6 0x2f7252ec42314b90a661ec829885cb197417242bf86360afa1b9c8df06e52c761e895c8962b01d48994b0b9b0e1f82515ca2b0f312c0e9d887e095ef47bc3f042cb8caa0b2a577c78327112b863b48bba95b30f146494ac98e8e2f8a11fc027047d19b63b48f048ae719b42b94a5180be2942560c7eb20e128f60148a3c80871df40214aaf8ea24672512c02b1449282e0148a0a939f00ac4e7413b8cba04ea2fdc7750bf5197e014865e84a3026c1284aa79196534254ac3cd1c59280e2dd8a02950f195470a4a7d8caa38e2534c6592a750cb6239832c90231d0c40840a7858a029a52bcc7d101d15be3e9856e815b02b41564a47a37e201a0ecc02f03b1287e50f879a943b28743cc4a41a35a1f82518d2a30c4928a6a3d879c944f4d4c35b4a0f9c021e6a506d4610c4927fe98082ac93fb45843f049db9d0e0ab24e9cb750f3527165bb87988aaf13842ab4105820a207a42ac5090a0504f60078e9715a60f0c55082570cc601444cd83b110e62c8442a83af020e33645898f7b13a618ec09e80f90a0e0b2c9d38fda90ab116c18682a910aa277c004499b90ea003a33ec67d001125964398b209297005457e46858d0a002245ac7530a5a41bc7ca87f50fee22d249dc74d0e55248e6768b60923f0ef4555491d80f24a2498292e90469003e0078b7284d7003c13548e1801e3daa173c00f05cd232600793d08f2f003c3cb45df801e177a463c00f16d51146007845083b3003c0ec48bb801e50520afc00f02bd22ce00791b890ef003c7174855801e3f7225cc00f0971213e00792f29077003c6894261801e098241bc00f1ead0fd600783f4905b003c470481f801e2b22407c00f14190fc600783f087e7003c1f94807801e2bda400c00f16bd1f860078b648f3b003c5964669801e19a23cdc00f16751e660078ae08f27003c5574757801e21da363c00f0f351afe0078b588d77003c3c946b7801e2d422f7c00f0f39166600787988917003c5b742a58c6e13a4908413f854a0f9402a40c58ce619dc0da80c48257232449140d996b62be48e68b52805f04ac40080d9001221cc017813f0eae21c42458b18827f04fc01791f889c71b8437189fe827f04ac439802f027e1aec271452191fa49e2271c0d90012122e5748afd162e0e961a68d728583003c58e41ef8a5a07ba0f4c00f24822c720a1c00f15ee2ee4557413f801e00bc40088c710e604ac04e86b50c0622ec36986d9058204fc0f4866923ce01d431f920520a2446209fc801118e1ad401788731176078c09f81431cfe23f473e84810b3253fa160c09d0cc604940f492e123ce068ca7f85990a6a17ba133c6030da640ac2af40bd801e177c6b88b50805f2e6c007812b118e285c400887110e603640048d4f0eae4e5c34e93fb0d6a1adc19a80bd0992099c3d787a71cfa0b043d8802f088644540cf83a509d2122c1f9881f0a4218ec38a9421001e2b846ba8b50891700e492d8520874b003c452863f26f60e941f980390a82139c69694fe874b231c1f2881f024a1504ae94267918e20049cb8d4f27f602f419a86b50d3a04ac438887301b2229427183a511fa1f2c3d191150b3e37f431f801f04ce4dec1f2881f1b6d0e9600783350d3a231c452942510b24bf430587990c6e0f949bd8db68257200406c87c70fc21e9c46383a51e82122c6a793970bca1adca1284e30256296a245cb9b074b231c40087c70f4e1f8406c928f0c06138c1d291810032122ca5a43a5918e20043e387e1251e180c3d380d90c12167c1f588710afe22fc640869d0d7e1b1c452937b01b200243398b1119620e923f0c7c7268d1f7e06981a6890312043d4478d836e021a3b6c8cb272d1d763fd86b913891d5e463887c8e8b18ac31680df14491cd620d927085ef09bc17b473381b20022379c4dd11251bc63d08f768bdb044c47145e18bda178436a46c796fa18da11cc23924511ac62f780188cf7456435846499baa01e2314c02700520dd2312d25716150ab61568b6680db01b431d41c7a29a1eb43d481c70bce120a2fecc271065177679e8a30838b23ac1a581c4817702ec53e45db879e403c9e493948b9b1d9c140453b90c642ca28dc2eb144a246460744db8e4a193a25fc34b112512b622d841289570854a4344a1a21a15a224fc30114911256084894a88cf119c6af448788462f3a22ec42f070e0e0c1ec8234873f02dc462400980122c521cbc4f914ae3f4c317862b01b613c44d6436186aa224a187c1b718210ade25888308563445c781420b8fd6433c2968c7f0e5e1b9c3ca41ff8a5a07b63688a0f12c105ae3b485af1fb104c603a865901f21904694851a81ff19ec5f340f58cf61d5a058c6b920ad01b669480ee80b32164362885a801301645a580b12896002202cc009116602c2004c00915b2003c5a38059169601b41db943880db03fc5a2800f168e04c45a1874d00b22d2c05887e900122b644fe816b168203d49508c4b10e655e457781a9264614c41a2806d038b186c434416b816201645a5800915b2003c5a380ff168a04c45a187e51692205c40c8019035227f43f4887315de1d3470c83452646417c735816b164a31fc6fd852d10c6192c51489ff0f72267a0b5c0b100b22d2c0048ad90fca2d2407f8b45102e206400c81df02d64a6c32a866306c22a9a0b5c05916f62d2a098c13100b3) (q (ReplayFast.packedGroup 6 0x483c00f8ba5094614525d2c09f063614f43a044a3801e09ac198809b013e128c812407d8836201c513800f00fa235c46f8af91bde543a03ec07d008e06fc5148807144e1d7c8ec826b001e2e942e3833d025a00640e786d9211a17c450784f90aa92e96403950f1747106c5138b9f973616e650b800e80fb09ac00783b1262601fc03e831f067a12d40078a270836201ca878b9b086a2b9c6ce8c0d037e28a43af91d90762055432c8a0f23822e7c36c85f10b72170467f882e973f06fc5148acf13d21a749b189ff1e8e21a445690cf01b6238c46d415582aa3e9c36b4b9b9bde2be25c8c59b0f4d06fe40381bf23b1115e00a8ae687571e3c19e809f0c0256341d541bf84d60144403800f0762079c33181bf02ae2e44302818917362bec4658515098e0cdc0d2923308ad2e6e135800f076201443318c8f03ce32e40e692a9020e366c33f41bfa3b209ac00783b1037d029633181e700a2095429b80a5197106fe331805103ce323c0df8cb8972f235c36e4b918cc60ec41358051001e079c64781cb19712e1e8ec826b001e171c9f3884b092e103a5bdc17700111d463a8874d103d2dde1ac83c102092dd60bf867e96e7320c305878117f25532186c30d063601624d7c3cf2a6d17ae8a189ae8af715ec2f5916e96e3077c4044b6f91be1b6425c84b51aa9096e12d89f28bcf237c30185e720565102093c8df024d0c6619a831910b90c5619a831510b909fe02483b904fd2dae986941896cf05f4359867e96cb180c35786d896bf05f42094b5987e6131a5a8d44500312d2e3c188df067a077c62a8c329693116ca3e4b47876a1e4a5a2c69d0cfd2d0e30b8d4c9017374c5fc924e8e7f0e0c1c3822f07e904fe19e813f0e7d155e3b8880b04b20ccc3a0885b0aae1c3a5a0c50f0e1d2cee3b88dd8961705fca7f401b803a006c0764a318cfa4dac004499b8cba30e24bbc61f05d525962978ec8919f515c5638769165522065858ab0906f1a243088d268adb56ac54d429185222b4a23fc11311890a46439879908fe0a442b685c7a3b251f4135447f8f3211fc8ec856c88ff11fc9b191cf1196079c14886030db10a4656f829111021ccc30b856d0f3214d49b191d9159e279423b91cf1b3a171c56a88690dca28d22e3c5ff0cc6474a2b6c02f0e662b3c4f28adf0522116c23b91cf1b3a171c46788808a6b09ac465847f06621452148ca17103a2b8c56788cb0f32279439988370a6a22fc3f4887115ba27149918a3515aa55e40ef82910836223c87387b10f662b5c56d856d18ad0a460ef8ae31196131c5538291063e0a6c41587b10f661c4456d4837959e232c3cc89e5156a20dc45f87e9146e220241bcab504d62b3c9b18837110321c456e48378f3227941228a370fd21fb45da8ad121ea37ac2d7c115046d14d656793630e66185c34e83310b5e0f9429a45afa6c611fc46587330c2e1a7426581e70a6b2ee454d4515876242b48ec450386b20f0c51880151561087e41585af105d04f6425853900a2182c81483390ace0bb410f885b01de053c404400d801e3a5c4cd8b1915a60f0c550800d0a062c443c780511096198c305916f0a6a39c4550884b0bc617ac305878f0a2a2c4c307813c8a2b198c4e082e4827b2a84331813d0c9e041c44081e31cf9140e56983c31542003441b899b16323a5c09e8753103a00bc590850310c65264ad481ed07ab1aac1ea8dbc8a071d4c6588d4b0c4e06e48bb81ec89e31cb4ad48795000e278209ec52310965432006c99b16320034588852d15a6003c5b88e97106e0f0c4cd8b19001a2c4427882f316361d3409e8cb11a9606e4439820b164113c658d874d027a32c46a58503003213c43548bf112ed13c60dc8aa109e231fc39786e704761e5493b830111562c82281c1b90b8e13c463f872f0dce1e5418088ab12c913c63f58964827b218c30b87290e661fac590400d95a60f0c5508e97001e266c1d8800d027a198c02881dd0032140c2748b3b09e214545898cd91d4618ba59dc617165b1abc390c59b0cf9140e2ff857d0f1213c64b28b19162e28cc58d400d95a60f0c550866313362c6458d800d0a0613c431b45038c2e190c683897689e3003428a8b1709d22c6c4cd8b190dbe1d34569870106ba21a2006c99b16323a5c56983c31542148c297866300a22c6c3a68b130c1e003436f87210dce2c5c3c485030af613a42f8862b0c5e20a48f185b5047d003658d84e313362c640078e9715a60f0c55085231626183c2978663076201440ee854513e20d2c1a3834906ba0d7c0068afd0c5a18bc4c184e90b6213fc2ba8c310c0a17fc58f922f00320b0c24144e381422c4a194c86309c5018603084f08307060c19440038692000a062c8670189288643290ae936311c459d46bd8c224d6a341c771165912065e384808cd719ac35e401b8cd6006a00ec66b0039061633581848b3f19ac2cf40098d06002233fc67f0011263e9ce800882ff05fc004477b8ef600222cbc597001105c60b8800882ef05dc004417d82fa00222c8c59100111ace35980088d5f1abc004459b8b3600222c6c58d001116762ce80088b2b165400444e390ca138a278c5b109e12016344925c8c5318a45104025804a26c2001c003131d043e1db810e89671974402407f896601fa59dc3d329112cce3449436965b15c45ef4b258f1e) (ReplayFast.packedGroup 6 0x3cac10b81c28b7b20043d887e11b72301c5fd8801219e22ec3d887050fc21e743d884f71df21b444078b9f0341115e3f98324884322343f0402384320ed43ce880101a2289c135800f00461f84aad88cb094621c421086bf1b06283a210c65907cd008e007802310790ed61d8800f04d60ed40aac05103ce232c3318154876b09ac10c80d1001e0ec450b83b5109d08660688013001e09ac1d883b7052208642dc91bd076b01440f38663185632e4a6781cd0efa1b5c36a807f0c0a532c3f340eb82ee42640d380eb0b3a002210cc5b904310e3e46b8b97162a170403c42199452004c1db89e504d60a4457280d12a1e289c3d8826d15c608641c786591a46283c3498378871f0ec4007826b01a2004c1db829115ca079c10c88a911562e2434e845b15a21b542e087e72466532a10cca292a1e09ac00983b705222b943f98ae313ca034450e8a270f6209b4446888f0332078441887b100260edc1488ae52a1e2b8c068888f083622343f887e9001e289c50e81e72ab617c410c82c920c20b5c03c8ad11e5616f42e18a0f0f5e2f6432c82c30c821b540778905118108662d6819915c62b944f283e312f22684230808f10aa1a520f0c2d3139a060c66a84f712a61b8c10c870481a30ed48ec903927ca004c1da83b705222b941c787c71eba543c3f887cf15c6003c8ec903903c21f444f280d10f620ec45078457117e223c66e8db9083625742638ad10d82108245fc0d1076a1f1c3e78013076e0a44572838f2a1e1fc4007845b06222b4442acae313ca2b94456873d8d56257222bc013076e09ac148800f23b2078457283b10196183422b845b115a1a744e040cb80a224346ef8be9019614dc42a445780260edc571826b001e47640f083b10c1a223c66e841b1382130c359833100310e3e1c78a0f076a115c8ec438f80260ed41db89e504d60a4457291d901a21ec4136800f07621f1c3e890390f9e543c0c381e115c60de451480510f121cf422d838f08c2366c568923323fe205e5af80188e7b0a444558ae48d6b431c31245f3833e19fa1dac7cf0fc2004c3cc83b50f2603443d8826b001e0ec40f385f300320cc400a888f0c4a106c23984c28be71f3c3f087b11be240e4007879901a21f3c3f084b70f6214d60098799076a1e4c00781e7002a18940b78b5f088e0d6a28ac1710cfd12de1888449802a18921b4c5c10c1903463d88013001e0da43998291076e0ed43c984490fc21ad4465908d141e1a2440b88bf08ee034431244a3866e0bbca584449983e112441e4457a7ca40e21bcc765111e44044158c0705a627321b4c01313fe06cc1c7836880fb4d7477386af0b3601f21adccdd141d06fe22489408367277c596407d8d0a05dc312401380fa2bd428a880703662be4135801300fa2bd4007833d159e47641d89491024e48cc22b41b3914a09ac03e8af5001e0cf44038acf23b20ec439e81e70356524203ec80723b2003c0f381bf14521d940098acf076201f457d85350fca2be49b188cb002a2b9c23b84c709964e5c18f81b30fd20de203ec07d00262b3c135835b15f222ac45687e90fd61a745798771002a2b9c35091df174e01e4210c1770cfd0d6e00787e5002501f6009800f0fca201c57c845b159e4764007826b0762079c03e801515ce0d6c26384c311960cc44ff88a9121e1fc452481a9036e00641b4cd9b16590d9e357867c86b7201c57c801323b2003c20d9233111e1ec417e8a0f21ce1ccc2ca936913fd0bf632c81c1886210cc931407d8376201c8ec800f03ce2be422d8acf13d20ec400a905f15ce01f457d846d0e66232c4b795a1098e070c2d0923280fb2be4567905f002a06ec135826d00fa41ac0c1846b12b6254203ec8a7114a2be4567801515ce06ec34e880723b2003c0f3845b037e28a43b28013076220ac41787b10be62924179830100fa130c20d92330382283c87384a280fb17c457c8acf002a2b9c40391d9001e079c0df8a290eca06cc03e93bf15e506ce25b86d880fb01f400c881305f901f62478b5e802706fc5148807159e476400783b1144e1d7c009807d2a1e10844ff81e71746116c26384c311ae0c7c57c87b31df206cc453882a83672be43d988070ebe27a441885f51736243c1b4836706b610a448386ff034206cc0db8863019225325d1c80723b2003c0f3807d2a1e10844ff8013037e28a4513875f04d62e8c46b94b1063e228c3d888310be217625d1c42113fe22b421089ff0d56201c03e950f084227fc56781bf1452289c57c8ef913d209ac13688ab0fe630d4368895110661ecc3af8183106217d40e18b9f8852223a5cccb7f0305108621085b915f11086403807d2a1e004c51391d9159e003c1d8888903ce232c2638477173610845734515805e2bea251c5950cf901f640391d90762004c0078a3b04d5004e4038a27159e4764135800f00fa2e8c57a877715e61b7c39e801313fe237c0f38cf50d3a1b64846860323820c44a0241ab91be303422484351876182473d9279240e06aa009d1d9001e079c29a93630026180c5cc407d8836201c513807d173e543a03eca2700fa2bcc36f81bf1452201c3af800f04d6207419e84a31fce303472c87e918fd128e135800f067a201c56791d915f21cf40f388df025a0c4422b407d900e476400781e7037e201c135800f076201f419882590546)))) (q (q (ReplayFast.packedGroup 6 0xbf4615407f80fe1a740c4826b0b72003c3508c2b255219fa0e6c595257501fe021883d0fc22004452818904d616e4028800f0762079c3318c2b1972072c0e6886f29be1b5430287e5144e213c3d9877d00fe532c29a80788fcb16e40c48663008620f43f088010046004c135800f0762032c7bd86bf141e1a2477387e490df16e40c4826b0762003c021883d0fc2200443787b30d6e032c68386be90df010c41e842090ab48ac188483d801e062401185b911ae50aca378605181916e62dc80848edb06d42ca9201001219f40e48a4a8d6b166c188429390e21afc23b914f0eda131c26593630fd248cc63f94ed0dbe1adc41e82930e2d021604280430fc220040118189001e0ec435a847710aa289c45987b303ce232c265831f0eda1fa44154855810a1ad40078023031209ac1d88477229e21540f388cb26c6132c2638293246653b438b48558eda55e40ed883da29e11dc4659363098e48cc3c8d4ed0e1d1db68a784770ed9092670c82490dca224a124ce190e561ca41248a388d6b010c2f0c7e108921e62042c0431002004c3cc8023031209ac00789ff0bc21fa43f586bf0e3a289c3f088010f66021414e86b48e3b1dc43d3870f0f224c322f0c9ff00861e7440080230312004c135800f0762178438e874f11761afc3c88a0f11561f8434484610fcb10d431247918cb218ec59d8790871f0e3c665867c8e3b178402187e110021e643f2905f13fe062400781e700861f844078023002609ac1d88c07115222ac5c4869d08b6189442a871d0be220d436a81c30cb21a4c507471d88b62154407826d107a1c7242ac1e70b421a44919879b29961f0a41ec68f08691f964ff80430fc220040098799144e1ecc41487e10f661e7440785f50fca223c21481c3106b301c45488f111551f9682f87e08bc327fc45489ff0d42010c3cc87e11a5e18940c4800f004609ac1d884348447088c12a82a28b8f088c2dec255245115e619b84311ccd10d60f38b2d06220e3421894ca871b079c1bc8595246603ac03c4379a7320d6e00c86b30cf90a760918bc70f4e166c2ce859506220064145d23313c508b63f9886e836b204c5c840438762003c1358189036a106c51d835b141e079c00983b7052208b42de8ad1008606cc261833115ca02145af80190cb202742f08cb9053a0a2c3a0852320fe17a4732867c83672b9422d81b306210d6e0c4800f03ce010c5148013076e16f41358291071a2b8c0da802304da543c572910115a2106c4f290d3031625e41bc8cdd05921fa407580a5886a1e9a021c013076e16f4568826b071a2b8c11681b50836008c0c4800f076201443be80432a1e079c3318c2b0196171c65c92a9144e073420a87b3145e0a9c12a80a5238615e4283835b0cfd171e0288663299e32e2065c1e70cc6032a2e0d1010757301c0e181be8087010c04e83aa8b7b004c1a683b705222b942308023115639043f4869d13be19fc9d087a8871b06d420d80232856003a116c013076e0a445728add0b82543c7ae822d144e16f4621422d84d6004c1db829115ca17047ae8add0312003c116838d00f2171c09d8a290daf354c45545c780260edc2e38ae3045a0e3403c818705222b942e0950f1eba271456e81b513ca283c8808ee712723d9c4bc45c78fca003a1c6c013076e0a4457285c12a1e3d744e28add036a106c4f28e191dce119c4558ad108b60e342348e0912761cbc48986e90dca148c44980b50a1a4bc2116c26b00260edc1488ae50b823d740da841b0046003c19b822d05e20af45c48ad08b8309ac0da841b0762062451d800e8b7b0e3445544a38f4e30fc21ac59500f10bf665c81cd03962a1c03c84b300fe532a0dac1b500260edc1488ae50312003c17e81e70cb2171c46f845b115a1a7436b42fd85fa289c00983b7001e543c50b8def15c50bf617e826b00260edc1488ae5086a1e0c3b88f5c886b06d41358023086a062217ec1b500260edc011818904d60bf43a18435144e28743af8b87145110d632c8b411b4a21ea1c7cb411b4a2dd217ec1b50312196400781e700260edc1488ae500460ec45c48ad1071e2b8c45488ab0d3a116c36a85c70be2543c4178fab063e289c17e84c287ff05f497b8480871f235c44c41b580260edc0da8ae305222b94011800f11ae4b2c4518075086a36745688461171220d41ff41b580260edc1488ae5036a543c50789e511221a44349860f185e223c6038db90f7604620dfd5931b7220ca0dac26b0312003c1d8833d2922283c00983b713ca0a445728189001e171c46f81e708b606ac571888f21ce22442da869316ca0c446ce8ad1115a370c1ff8fcf115630d40da82ff0231008e0c4801304d6003c1d887b100460cf40df838f076e2b8c6f89490876b1bf438286e305ae282a1c7c18900460e3c47e43a18d122d921c7c1890762003c13580230f320cf40df94910fc210cc224421981f223f20dfc33d187623540df4189802647645a3879881a3057c37e40238432008c4ff80131002301c8678db9001e086401189ff04d609b400980d1144e1e641da85bd11760d1440087b107621b444198951071e062437f8831042e060a0c4c26d0dd23004419880f11c649a43ea81130312116c1d0438f801e086406883b511761e743cc8801101e289c3d8826b0bea079c46b84a3071e19645078b8f030e) (ReplayFast.packedGroup 6 0x3b8c28345a3902a204c00c817d0d0a16543cf92308b3f1844779459789f22ef42aa934f0bea1a62292c6ab0d2d02965c780a48a0f19f42ca859d245e01e45ba8177213113be3e78b2d11420de42ca922e897f238c434444f9e5632d47cb88652012238a226c68b29a5112e06a8109026510f61a484be87fb178c2cf43c981a622e2130c59d10a9074676781c4830b16541ff800882df1ddc12a874082b33fa420b406d82b221cc667818502b201b40b786550c6e141c31d8b2103a203e407782cb10ea488c5c782bb24fa2fac10341d182b2067c31d81851fd2056433f8875079105be32a863b0e4e165a036c2c100da05640b7865929b2496c3c5863701de03e4383870b04c2498c4db820682df05bc5908159033f447c43a92cf114e277a0b7cb2102b201b40b78ecd052e21d42cd818511463f7c3e7838b259e1a7433f819f25be01e43a186c705c209b43d487e9103622ac1798b11163206ec1058b1a82df01b40b786590a4905be0ac806d030a1f3c7ef843d245e10fc28b926303a218fa036c16f0cb2061492d863701f201b45c79223089e0b842d1406d80da05be590816f07fa39942258b110a5a2c62225c87502b10ff60c2844b089a113c5c782e11132168c31f928107f911360d2819f0c7e4144004444b913a0a5c828883d08990a5e518867d0d8218ea0b7c18502b221d40b788a1245e2c8414b81d10c6e41442df943123ce1b541e4c69d259d07468f486cf0d961b040e84297830a112c0b788a1164210fc31f877320a2457414b958529fd0a5e828941683a3228421f922f1fd218d439181fd2a86163c00c848503a105be0ac8875030a112c8f487b10fae2e3c5d687d5052e3fa40b7863f240a13a482884e1079213bc01087a105861b2c36086b089df420469f8410852f104c22d8296893b2334572444ba3d2112c24e922282b30b040ac91070f623d544388b8f0f9e069458c8b17199a48420acc4ef02b219640c280130de21c9c6ce925b01a603e4911841b06dd1c9e4cd872724611bc60c28ad28b4741443d644efa2f2056432c84ef0a4a06147ef8db10f9e536432c925b10de03bc15d87a90fd2502a277cb2102b2196403693871cda1a744ef8131a0a619f2036c131244648bc32c806d058a13ba292c6370f16145c383923082b32c840c2852502b2195453c863b0b2f3fa42cb81a5087a42d407f4597a446426403980fe8a4b056432a81850c763fa4004867f0b361a743598019209e112ca214159999e14940ac8b2114f248bc5d689df163614a42d083f70c2e447c350918b0fd20c14116951b12da12b651692910f4d05660c285251112488c44e8b2113be4e1c0c38621095a2c6c31d86cf034e056430b911f0d42462c33a822d1ff2263434d44ad9fd212b44ef4525830a14947ef87cf08962c84736940b0d3a1fa433f87a9033e0b842274525830a14942258b211cda1a7433f867d1fd252b2292c89d244612745908e6d0d3a19fc41e867c893b2dec0bb9051089b4a0433f444ba45e228c5e68fed209200221fecfe90cfd0aae1aa88c4830b4ff4155887303090a161fe8678830b0614226844b0596333c0c2849d08760a1458b8b1116422a8458d8afd219e363430b8d9b1cca147c2928a50850b0a140c24529a46e2cc4294869f1cc50b464ef8b6285571e140c2828508760a9e9c3829793be2c82142d00f08761654518863f10f63ffa0c2d22301fa061432a863a84df1c1458b41859eaa3f7c450922301fa01d40c2838707060f34757801f240906167ef88a123ee1f249fe922301fa1ec4039818700ea0a9c1ac82ab0c7618fc90286cf0d82414427081a70cfa06141428756830b056427488bb270e2c6c0c2809b058e42043f494fd091e20ac4148705110e4e0416886fd04de282c43185a30b5a19da142c67b23d6232414282970de21d021b3c59706cd0f261e48b54893b403c21d87e30a2e127431f489b8ff201e2155d22301fa0e1c1c1822107e90a9e48688d7128210ec153901501f619641558640854f250421d890d054e49f431f82ab8b76170c26f42a7921a01d403b83b111ae0b04a9c82cb1282333c43a82a70fc6226c93142a780aa1aec15582a704ae446a4a0c90d00ea488a486c2c111ae0ec480795a707060e0407e8079045654e2155c0550d760aaa483c5910129235e9fe81e891ab079c32c8f8e918311c40f393610cb23c9c7c7833b231e516245fc1bb2311228e43d8fe9001219fc2dd928090f718ec31f86c10b7619f205dc0bb01cd21be03c863b034a228242ac507256910560048bd1082920f69118fdf2985205e1f189a08fcb0bdc1cc41a38c0639fc5ec81a30bca1b62332c01f1cfe2f6403a859e8cbb03f4ab687711ab2145c2878079012a095433244a9a89e19a436e42a383ca12a4a8e42a185420a8c3c78054881338a404a426b89be28c41c441ab8b2a1eb20c4c481171501fe2178043836a048c18888168027010c007807f076209ac0c48a3b03ce004c399947d03561f843cc802324661122011c8df254a2d9418840138086004c312807f00460624135800f076228eca3e840910a9004e009807f005e36b44ff45b99df2070a29ac59d0f4d0e4e5c682f880ff20f4021807f055a14d439987e1141e1a243cc839321b114d6021807f055a16e40c4826b001e232c25942fd8cba04ec3be805103ce)) (q (ReplayFast.packedGroup 6 0x13e442a87bf04261c1242ac2eb0652246487f8c0e907b222456948138b6a21023efc8750025029601780a48e4f19f42ce8b748a7720f40d040a590ea004c05286b70f321e6c3c9880705821ffc4eb881f17a6057c66041498866204a052c06d10ea1ffc0528149166a2cfc5528b3d15da04441a28b1311be005458082951b360a2414e845b07e62afc3e588fd1aee22e491981e50fbd052603680a510ea004c0a48a0116a621ec5aa4149814a21d40a48ab303b22b344b48afa8293029443a87ff002605242da8d371df22154070872715d20d14852853b0141215654e8f690a4a0ca4a53472791be004c77c8d370b6a1ffc86c888910aa52943d8888d0e4e1a44a5382690651222646f87ff0eea182c6f28c4902f60cd403c81e520562d94358414980da2be499d8b1f00da2ac4070834500da22e47a38acb17a62cba052c8750026279456d8ae515ae2a6ca598acf0222149467580a50d3a43f45688ad30ffe237c14e8149118d21ee5548af10c1e04445f9483d81c227ec472862f144220f2437c06d163d215603689d90d0234dc3838f85102a286477c805d042a06848c58c2f290e1b4241ec869104349141a4834b1449102e304866916de3e3c0ef84b5081619aa036ca1700d9206e188801903be131a40acec7042a3ba2068c0d10d6d11ee0ef847b0995204e18884c88fc7189435f87eb0faf2e2440347d58caa15f23e7c001139d1f26287877a8f5b2ca45758ee715fd1e8655283c315ad17ce1348345180e1d64352859f0a0e18442f9479f969a1fac7c6478bab5629223c2cee7123d1286773917f1d820d3423084a08ee71c8433f817d00311d765828b01196a2bfa393caf1159e2a7457580e121351c8e30b92648e27238c37e4707a8d60412381d35d15b91a1e37488331126070c3438bb281970f9406546f986022b8234bc7671571188e311862e8d172bd456f912516ad0a162c1828522fd191627c8f470c47293c06d894c8be721a441986d10dd2238c527862323e117b64a681a08bab1a8459c911f13be3b2467583050baa06dc05844bf9e5e39045c48ec1045a044c32284be8b9f0d1429287590142301c9b886e10dd2261c449900b02263362055c1131b35029656b86a1015501b6052806d0f9e441a2e4c2471a8905a676c8168825708fc29d837080db029443985c902560294452806d0b9e36749bd94db10d1178e03d8868879b0f3475445c990e20292095c7850149024e5d986110c5613cc76780930b91045e09581168baf175c3ae45dba55e03922e4c6110b91172e68280e10df117263168a751ec50e4648a83908b7f00ac013802922e227922daca5713c9157643494c90e0514ce27a84eb0bd60682283c6110d16519a052cccf01490b86860895e857f477456d42038db2067e970867e814b0b0410180a505c2141c0cf800d10ea1f3c1d885332a72176c03a86050a264d242e28fb10b263f6c1d782bf180514ce3c49103045e15ac0d28713183e22620cfc19f164113be86a8936833f0b840cf84ef014a1f3c10188a10496106c8078ad315fa50046c987892aed092e302851304950b865908507270e0294a058e6d0fd21a744ef87cf0f521e9c450859505c217cc03c450789de2c8227dc345294e3b6437388930226136a277c4fb014a157427744fb814a1f3c1018b950a262a42052c0a516410e7e2e485cb1d910296160839f00da02944f88b1316362c5c57e860f0eb2147ca058d8d231621d458c86df189623ac1aa84e2814b029458b428583f20932052c7e9073e080c2a2806d16262c6c57e8f290c1e1fac3f887f3231608b435c8989050a21d457484fb001a10340f4916b01490a16589860f0d42277c732900b0a66138c26c828489f727c41a68ec10bda138a052cb8f014a01dc861439f873e0b0221dc21f0bc501be41986d1038601bc27d8d8e873f0fdc0368b1316362c5c3ac8507223e0e7c21d8b1915a61b7c95094990b47183c455918b294e127a283c06d16262c6c30789f107ee3ca43f887f3073e1a844ef918b0e0e2922125c5950b8907de0fb824a83a3190c0e8443b887631a491187d702ee141ca2189050d5e00620a2c4f3028912b69ae8b18889f1a74809420384060b0221fc86929922f921cfc5bf0b461acc3578ee3014a006421f81772885080e1018b20861f17d42da883085bf1b7c8d5852d1041080e5888b1b0eca0c3c10182df270e2bf42328b1b1b1a0e2c0368cad162221d458c86c704da082a16fcb11061e13bc88f806d162613bc30883f704062c6c3f9918b0959080e3e7806d115622b43f4869d0f4e1ea49868eef05be080c4ef8696861f01b45898b1b13e2222458b844f061e2bf4232839f1b1a13e43b2860f219e339c88f8a3f269e1b444c6869900de3c321cfc465163601b458989f1114e08b4307903b19d63d1c28f839e861f2c5c22787230e4e0e2c1fb8b1b00da2c4c3f887f3061e2922391c44f0e461c9e454869d223e46ac2df8b188e472ba4234806d162627c445387078c1e02aa227c06d162613e458d876513e2183c86789df1e8e4d3c45588ad23163ca43f9822d0d3a1b444a485bf00de113c57e44ad89de1f3c22d87e90fe208b4747896d1fbe48bc2d084ac8de305dc03c45a3902a204c35885a28d9707f400c46b18d66006234bc7cf0a6a02943bd867e8bc724dc41745bf8b46) (q (ReplayFast.packedGroup 6 0x161c56a84f91a461a443498cb521363cac44786e30dc20b5c1da81c3034225e447989471b1a02e405b82af19d6336447689548b0f01b42a28adb15c6008c56f87b3143a279469186910d26563c2bdc875159e1576603888f0a4a564c13e86d105a6264ca2f44d9921e06021bfcef9025616fc29d412b90ca04aa1a4c015160106068c58a488257218c37186e100ba04aa016c06d20e9008e01186b7005a1afc36f879b0f3206043ce815f069202821afc02f05590d263a486df0f36219c21f4181805a008c35f879b0f321adc0c0837f00da1afc3cd87e1068e0d7c1a4874b21b20b0440f862517a60d765b392f6869301b41ae834b06921b7c3cd87e10e02136451287bf132d13f697b8bd289b301b469b87e083030604011802d0d6e1e6c1bf86be830301b401186b70f321f8477c80230f3200b435f86b70f3606043a5806d0fc21e6c69b86b70d7e1b7c3cd82c106920d2c5128867103e568c3d8855c896f109c44741818d6e06043cc41d788523c520c0c06d0c1e1afc36f87e100c34dc44348ef91a6e075a011c02d00462cd403d8061096e01b440e89f915ae2cf459b8b2302831d1ca2494991df214b401986190c36311c43383d5148a1b444b0814117aa23d41e1804a80c3008c59a802d166e01ec56b8061030212de0178b3e881f3b3ca248ef91c66005435095a113be0684522890910f21364329418180da2cf42a2874713f238cc77c818110ce2f54026c6190c3601320c0c06d167a27e4019406195ae103c3d0404d80d206844c1887909fa53c2019c7472892526477c88691d9e462c1a2834b11d62914327892913c208541e08032804700bc016804d00c22d540c08022892f05dc47e83fe87431a4427a8d8486e70f0c69b8d1d195e3f4c43484eb06920d2c21e887905d6109c314888e80474ac45938b4d162e01b45008b530c1e3d94296946504ae2aa49e28015160a237c0f3837328fa2a24011923286e701b45008b530c1e3d94296946504ae2aa40f388df231608e468e8015160a34dc40e8b7715863f2c3038a5904fa2bc4446888f05e60f4c1d0841b103508e6ad4823884af183c68e943f0a5a34dc1e18fd3021613ac43c8a5103423f2cad44181805a01340308b55030248740368b5301a22c5a0c0c06d0a8a2d4c5a68a010c1e34dc0c086e50dce095c554840f1ed23f2c034823f130613fc31742579a6e183c1e18fd31ed23f2c3e7418180da183c5a9918b002a2d347b28a01030208e43fb85a30e5508e6307886906960d24a5381c513c233620c0c06d0c1e2d4c434834b0692529c8c58015160a34dc5a68f6501c23f4c7b490d9139e133c2688fef2b521cb434e955704761e545ba82c904da08e2030c02d009a018406dd2b10302036c36f92b116f2095c3078ece81b72814594860f09f234dc5de8f470d22036c21f894d15010606036933b165e4b5c5ad86df087d01860268181081e198c305802d06e601843a1921d0e8e12da207c00d16ee4f9c425840f092e51f229dd37104ad01869b88b7900c214ec36f82568a77198c3058ac50f1e12de028857b17a62c621b9c06d030200e458f41818a8a0134016806d03022da450a8b5d15661d1c1e183728303060425b874715560f0c30785cb19823be441044b79a6e2de477c837307862aac3078f65231629121b9cef91a6e4dc412b886310ca1b7c02e90b90a762aaa12bcef91a6e51540d088e510d2075e1a58a2529921c020c0c06d14222ac499d8b5b078603843a386df10d2337c1a4834b2756526484a84f3030210f4462893111ee013c8088138809b00b456d8ae5009a2b72071c8df067a0f4423d82a125ee095c45e92d881a3237cad1833d17a61ec447e87e925ee075c47f40a597a611ec97b404d80da2b8c4f294b31eca518c8c58a450f7e161c564402d809a1e6405280e310ea004c4038345005a207c160806d0eee1e643f0833d28fa0dcc25b402d80da057c3ce879b0c1e1adc3f08763005a034437186e1102a017411f48158f7e3bea068c06d0f3a1adc3b1879b0c1e1f845de8d0111160342071c04d014a00e4160404d805e013459f8b35014a01b456b8b3d0fbe00545808ed10252038c591806d0ebe2cf456b8ef913f22afc45b8ead12f6521c00181a113aa189c63a40e380722c4a030c761042a4dc477c8d371d5a47c40d08a2513a1013641e87df009a21d40308b5515e23da4a5385252b26518c7e5810f2aad018643a80e3009a20f43ef87ff014a16d477c8d3700c24dec57d805d068a529c255cc270651018669b8ef900c2237c2558a8914ce5292255cd371df21a0440a821704fb462c6044217821e12ac55b40e3809a20f40528129103a21d4071881311122c5a071c129103a16d440988891df234dc59080618c1e3da4ac9918b038620cc0878ae8809b01b441e87df014a04a45a9933b10ea2be41a2804d165e4b5c3af8ce71d9e21a431786e101c6036c030823f042e3c0416d8704809b01b441e87df16d221d457c87ff014a04a42a2804d17a62c7a026c06d068a2d4c50889fd1596271c43491f1129a238c47a804d04fa09040df483d95b60294036881d13ca04a45718ae5108252cca31918b00ba21ec136887500262b3c41e8ad50ebe13e442a87bf11330ed4447487b956a1f7c036876115c60174572918b28c620744f28129108221d4567883d15aa) (ReplayFast.packedGroup 6 0x256400183971661000e7568ef92b420f8c49582eb002a08548768049087a000c45c836d0c3e222c37740b982f6008c10b8281017223843b08681072e2aea05cc71b0c42002c2ff8aba80172234347912f0d1a3be4175897d0656255c4a181a103860854854800b290e218c4a6826918d620cc05c86a521610a06036821702f627f456589c715ee1c1443188650dc61b8427488b91e3a152c0368acb05020bfa2a5c5b10b4a101e3508672850301b44fe8acb00460b4c140804700da2d8438d859f0b950bfe036819514220cac0d0894f12d621e421680b91da6101c45582ff055d085e0bd80230c42085c2a585f30c0b1d8455d45f38e3616fc3df87bd2b420bac4be832b12ae250c55d800b021e17422a5c06d042e2c7a127c06d14220dd42a5421782f61c6c0118621049e21d42df85f3042e17442ffcac70e360e5c0378abc8ba31efcad087bd0656255c19382eb12fa250c0e18215001609ec8898269047a222c419861f0d4a17422f9c06d16c21c6c1cb85cb80de2cba127c8e1072e1a02005c215290e0c9c13d824f0016000c3718e891339168e03680d301ba2ac432c8f268b3f1dd430587d486eb065c0cc83748a97205c34d417b80da1c6c011862115c6279456d8ae510ea2b3c2a5826d02f60dfc69187b3111e301c3ac842a86ff348c3d9888f03321d6491b868d0b46348c3468c070f661d6416b82d3172620ac43188650dc23cbc1bf86e912da238c600858524d20e641ce88a71d5505ee2a5887515ca167c0bd8ad2827b1954305877700a204f42be851127d915d6359851482f72b7c3bb8adb067a05ec3af8adf15aa173c011417b959e15d40368ae3111e106c4468adf15b6279438d80230c42237c1db88651e5e43043ff8c9112be05ec03c845b1c9d167e56f8ad30a961ddc1368875159e2b9456d8023067a167c2e5875f15aa173e0b18b7117a5172e03689e515c61c6c446868d0d1e237c44785a30592298c56887ff1922217c03c85c18c0605260f281488b47070c4bc893f069a11848bf90c1110e09322cfc54b0b0f1ddc3d887ff23ad152e43a8acf15b6008c310854b00da2b8c6918ab50f66223c4f28ae50a76301c3b0842b83321ecc1db88650dc63cbc1bf89271292259c4c6869500ce0abc21584610ad23b022a5cad30a962ad443a8acf15ca15d40368ae315b6223c20d8761111a2b7c4f2871b0046188446f83b710ca3cbc86087ff12be116c2308ad1053a2d7c47e8b2d00320794a22457595be2b3c38d87b10ffe0a745688d9d05c3118479782e08a972b4c56f8ae50e36008c1cb806f15a914ee69187b3111e066491b808f0d1a25e4225c75905ae0c8c38288310b9a152c78f443f91be0f4c0f38659252a2d940ee8018876f066437f948105ae23421cbc7750caa00e47258053101217ec6f28305866a0062037c61713be447c8c58627060a02c2030c60b0eea215a011c06d004601bc35b8061109e200403687e10f3633a439940618fbe008c03780610f361e6435b880100da1f844078d371df244040d08875100e183c1a28869129a1bb48f8437f906608b461e8faa80c301b403786b70fc2008c400879b0f32203c88087b3111a34dcac780611442188a124c61102d101be036802300de2b5c59a8b3d16721ecc589824900f642a455f8289218e2c02124c06f166a2b5c0118b39143e1c6c12483b71f0d09260368b3d15ae2c4c3d989f91a46005477c888f160210a41448871157e22dc59f8ead2152521c46881c30342218c43286e1129a48dc419898b010b22e42c280b90d4e19e2037c06f010a2c5a049c06d17510216011806f010a024c124875916350926006837e812701b40378b1e810b2b4c037c02300de0a440428b4f10e22d34049806d16a61ccc3448a010c22223444887b90f7610a443982eb09f62bc2042c06f010a024e4398012810b008c042848b00de0a4404987330d12348c5ab86df0522282429d409380da2d6c36f806d10e6529c57c408590e201be03680230b0e0214245806f012628045a98b27169e2d545a695011a0e34dc00a905f220222ac175832b07c6070c0dd88f912ea24cc851839708d623b447895570492154c557804b076e112a1cbc8ab01b70c049df409380de021406d858680df01b401180850916161c2a2809300de28045a98b4f16aa2d3400a8d3720be4404a808c0b038622a40dd896f025606fc235412b811641ac21d409380da008c042858700262ddc1e184530cc6079c1eb8c2b00a222c408380d30c1e2f6c317852309d215d42ff860500322c7403c81a507c101be245837f00da122c5bc91d516c22da45ad92a111564f1c45486df27fe29ac0dd85d300de0e4478b8a48810b02145aa858700da2d4c0118d37169e417c500860f04fa301c43a8af0810b01b40958023012621d404240938256161c2cf806d004622ec2df837f165e4b5c5b0933b01264d3c21f839700ce19122cfc38b004622ec1bf802c825701b42c380230fbe04ac5a98b4f16aa21d45788d3700da2d4c500905f0b81141e307959309de3aec13e412b8256161a049c06d17da141c2cf861114822d845b48af90be648dc0878269068a390404986d110d22884527412b8046151438d88750b460dfc77c8a470256529a2d1c06d18522d845b48af92b26173a2c3c06d004646f457189e515b62b9450e8adf0f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a413480b50032489481290dd08f2124212dc7f30fe2060c7978b7e823b02e40118091000605ec310806d20be20744a2825b14022c145b38ed5027a1ec4446888f162e0d0c2d0811c84b701b443b905f103a25143d98d23225e0f2444783430b4216b4756882915721fa416a811d993e1f9c2cd831124a102e6001809102f602e408e90cf00da2c7c036826d16a620745208a110e3621d457c8345180e3cbc25f808d10661b44586894311ea0b543d8882315060444089804b11c62e4c1078cd31189047603680b90122000c40e8b2f163e01b4011877d0caa21d408e934b26ce116c16a92512ab60f9a05cc06d004602440018b53103a2904508817b0c422b2c4e3930716ce04f43d88af71df63c7405c886310ca196432a88b9185e2ac4597819501aa13dc22585ec817301b45658b530172008a048c25b0006207404888bb02f6008c171800304b6101c0bd905f2b42185c350890f0b3d101e3dc82fd8d1a2232171c015246e18843d9813f225e093a042c98b225e0854854948721da218c432894d010a1b42127c6a12076093a12dc06d163e01b40018091165e0b8c5a9923702f601b450886a113be40ec6cd845b049e041c1fb825b26cd0b8e0368091165e2d4c001881d117648dc0bd8945138e43b40368a11049f185c350911f13be3b3c45f890f1b3608b423f8a488123000c0bd80230c421514127813f162e008c310817b00061514127813f01221df408e8aa910ea0aa67068af0827f1d6409f424f90de01b4048877d023a2ac443a8e0d15f102462a28003103a05ec011862110ee2514048813f15862c5c5828a0120be568491b8545049e223434681c3132a17dc414822d0d4e22b40db8d9a849f28043d887b9024606840e189950bee3aec36881a904d23b5400c8af11a4a12042c79458827f417cad092370f66348c897868d0656070c1758957132a25f42fb8dc71f5620c410a8456812301b45a9800310ee05ec56589c7103a251401186550c42024405ccaf71df621942748d6d117102460368a110a8a1ed43db80cf049e219443388c30e02134c203400380da024450a8b5516c62da4001817b0046188405c8b310ebe005477c8b0f027e07643d88acd111e0bf444640b981222d8c0ec802301222d8c1cb8b20812302e40488b1a833f2d9c09ec1b52ba1024617180b9000610543bb809116ce202409e813f11fa2dec2cd907f003256545da413d80462d9c4048777027a1954305819f0d5e006412c83331e8a325c43a83f1055215649404091804605ec86e84af10ea4e1c6ce8c1b0cfa414404844af827a19543058875270e306c0cfc19f0da90b8e05c8b1701722c6c05c800305c5105603680b9163d0b8e0bd80230c4221bc1718605079322348978ef9111e2aec17ecead06850b8e01186210f621efc3de813f21ba21d46ce88911f8e2f5401388d082d71ffc3d487750c16018442d89ab237504fe3ff81b50a6a048c5e386b116e902e6001817b02d602e45a7806d0046173c5a9858711be21d45d88af1067a1ddc5008621111e431c20d8427160a52c44468aa919b60d0c088845b0b420e745af84c9047632640f284af027d02e60b5800302f60f2405c80230c4221d457a8345218209a40368ef91412005458482fd111a223c1a185a108361c6c4af82d508b6556c3f38b5f1c1210541718ed502fe0fa62ce87ae879302e401188750b0e173c1e4875f15d60d1446f833d0eee223c1f4841b15122a8c5df845b09922d7c0f288fd19310f262e787770e3618844468015225e3be444783b70686218c2d88705041204fc11d82590792043c48784910d3a1dca1e4d12f231630bc4af8833149254bc38940b980da008c5b088750b9e2be405c87b1021e09a40368b2f0ebe2be41a28777142209b438d83c9047629ec09f824d041224fc4a190ed06e2231404686a91f250f260368af916062d241cc416b8046000c0bd816b07922d3a2cfd18b185e555a1e4c06d15862d4c500862111be0e5c5938015160a0bf4446888f0836109c214834314a616c43368aa903ce42345b294450d610bf63d882d485cb223c4468ef9068505ae001817b02d601b4011800302f618844708b611412542456382151df23ab416a87b1111a0dd446842d5853a048c76a86b30ee505ae0118621072e1a040b5801505aa223477c80150b7e237c447841b068616847568ab90ffe30fc03c81e502ee2d94075944524fe0fcc40d42d580461ec43ff87a7053a414455c88750c7e36741e4416b80da16fc1cb8e2b1596271c59790ed05ca0b5455888811d12308c0b58a7b1df63c7444984f705a60baa16ac06d11be079c21f908d16ca2be434e86b32226390400c841b288a2c320b5ce8905aa05ac4d942e580da0b9457c9113032a31aa172c06d087e168c5588cf100920642001c00306da07645b1411d80460f9409d8c2b00a20bf4989811d05ca00622a5c06f16210db638d82ff8c2e1a8488f8c2f2316243c058428193c6006205cc06d067a1ddc46f91d710c21fa4404884317122c32001c02300062d5458b8b4f0e360e5c0378b26800701b40bd80230c4202e45b48a15159a276c10a95a11df23ab419582eb12ae25f400190a90e0a371c4ac886509d2012445c82179566034c7244003964201b45b48acd16c61ffc3d887a70afe3ab477c8a152b420cac4ab82150c42) (ReplayFast.packedGroup 6 0x5ee1a286df05d60cac30f894f041e172209fcdff0c79047624b90cb009b1f2c0c240478b361a12005c11d001601340018291008e1ccc43986170d161ecca51411d8016000c1488047052202446b98732812301b41a2949a809b00bc005404780da1ccc4528b5b140a00bc2458b570f66348c2038b190d1e00544658ef9111e2c1c20d847710e62bcc1a28411023a0b0c15e826d00674e5c1a08aa72af1002e0368003004618840058091008e122c8de8b79027e01340198b62809b1b7c77c87b31a46528c618888f2902083c0cc8977068500ce09f862109162de436f804d17aa219c019404d8a8e38cc77c804c8283122c36f949916f2096a09fc06d0c42122c5bc80151c423be41368b5716ba1ecc691938b111e066409f88d1076e294c2d08fab10621fa40c18c9f12a216742cd894d06223a3c05a413f96ae122c5ae801516f2188491b824f027d011e0488003008e05043a38b79164205ec569801515fa2d9c24b867f0d3a1abc4568a77003105ee3a386df2932096c5694141808e000c58c40478122002c01188df067a05040238ae504e202145988015161e46ac5b384970fd205ea138c04715ca050400580910046005458780b915661b7c3a3833d11be09b430b88691d9e2fd4ad5834515f624a41e8852d08f6074627e8b30808f05043a3800b067a237c40e8091000603445bc82ed008e00540e88270808f1d1c36f883f293229ac71980d1067a237c40e8ad50a5a46ac6d783d50fd208ec368884512c2264c0c380470bf223f42a692d909da1824301807905ee2b3c54281ee85ef0f44abd8c6109890bb63a386df2932096c17642efa5b20be43048de085db0344174c0a315a90b960fb8217884a57720fbca630e8e1b7ca4c8e33148a234c008414180160cf446f809100062b7400a8141160e07465b3849725ee05ee33f80090d921abc2ca9006828302440018b5d00162074068806f165102e646f8a8911aa48ca048c06d00062b8c0058023163e01b45ad87470dbe2da45358a1101222d848ea8a33181622a40dd81d0812301b45ad86df0e8e5264535826d103a0214994942d165e4f1c1ea86b90dd207b44dd8c0101221e540fb820f14f61c042d992170f8902466dd88a70529021632a8bd31c964bda005c17b0122000c011800b16422d74566821518622d8c68787b1243a00545878b790c42021410b8b670b320b8a042c21518621b7c71f8ead1df2185cad08869034202e44de8bf10ff5002e011862100064874048817b16f2002c0428547158e085471985471df22de43108140810b3be45ab8ac50f66348c10a8ead06ea23440d09237010a04fa005c003243a2de4011800b163238cc40e8ef90c422aec10a814192f6013636f8141009a00ca171c8df25ee215c42c86030609002e40e921d16f2005400586df29320b8c55c825b042e050455e42e3a43a2de400586df293208547d684e91a1e1ec446f881d243a2de400a825b28fe16641388b6707fe4bdc33f88590d5e0c12138c6df02822bfa12dc6df0c2e21a41a5840e8017207477c80150c422b1458382151d5a521c0058b67042e4bdc59490ed12f60b940e182eb0f62254c48c843d178e14d419388b9016a3a24073400b8ba2002a0bdc06d0006487401191bd25a22b740bd8ae528922b4c5689499103a2ad44f288df04b638ac56a86070a5a2b3c1ea88c1007e2a6a12dcad113ca085c4ef861710d2096c5678a2b1b720d441a788ea84b70e2c01c856d1491085e46f8b672272058c35793fb003108363c589de833f421403c417b80da02440018add243a2b9496891bd00462b4c55a8ec5159e5264a24881d02f63eb4274819f1c562b5429680a307aa06de01f843f1535067e46f8ab513ca195401c8a9b00a6544429189030d3a44e20bdd49928923f2440e820d02f62b542968daf07aa09c44b0417b91be512471989e502f621a401c8a9b212a056452286fb084a223a0bdc6190c36231489c88db183505664338355231623ac35c88331cca264483388c481731b7c3ec932311850246036800316b61b7c5b48acb15c648740118af714d652640488b610b064754605918d115206ec524409180da2c7c0368ae315962d6c4e38fad0b6620740488a11019e01b44338b5b0dbe52645658fad142202e4a168b2f0ca629fa05cc06d09d2284431085450caa00e44618053099e1344a888e650a8639c4390409180da28440488eeb1365000e43880028123107c5ce400380da1c6c011817b000602445b48b550eb21ecc691801520be223c21480b90b5a16c475694811f5620c4382886505f60bdc43a832515f625441cc8a8312b606dc23740b980da2da482f8a150eb21ecc38d81a1017221d457d8345023b0474436882a823b0cac4e18b81139a38c43fe40b9942a085477d90a909d221944a688b91846085a048c11d01720244001881d02f60b8c12d87431166056400a8b0482b301b401182610caa2d9c0cf8ed52ab64d441f39205193e0bbc15e82e905da05642cd856684b70b8c50080230122047413680b9000605ec310801520be2c145b3813d0f622234447842910ea294c5788bb11052096c41842e380da024408e826d0172000c40e817b004618843ac87b31a46369c82f888f076e10a41a18a530b4216c47d588310e0a1fa43f987f1063e060c1048c9f12a216742cd86d1129a)) (q (ReplayFast.packedGroup 6 0x1042228c76b0d5e10fe33f867d02ee2daa1c7c76b071e006412c85572afa319483f8b7a871f1abc3b5838f0cfe05dc6324333808a0f4430c86630c161dac43a884b00a214e42be801904b2155c199870d08a10f465b388df0ed620241e881e5087d0f4646f876b10120f4421fcc6510ae2164304956687a3237c2198b6516a1049e46f812724662a221aec1b707a20d74569404594261964022863b1e06449c07c8df687a306dc1ae886f036e252c1aec17b05631dac3d587c725b60ac20dbc17b06ba06da12bd46504ad0d763e38b2d217a006435984970cfd0b3ea948cc084cb11c446f81e707a64a1494a814d098e09940d28a9285031f1c596831106ba0a020dbc1b70557158c19241b7836e034211cc8df0f060cf423d8622836f06dc2d5843f02f608e41ba8327069e0bec2a1930b0b921d4c7fd8f1719f6189c355930b081e41e41e8883304b63bac0e1423982f6207411c89e515ae2b7456894b315aa518c83c8f690a5a3d948c58d4b0ea614ac41986b904fa51944958999084606c42fc888f0a9a0b3c27582ab080908e640e801506922ffc3e392c528522c1c57f853f0c4e352c355859b0ea614b43c1810715ce519431e83d304ae079c2c0823901a621941b890410c5d16ae21f817b0aeb237c3c0860b0c46077c35986d887a31f1c46f8783067a458c31187e903be22ac22d845707a2132a29fc7c7112e400a0dbc53f036d154e3aa8753157914fe29f8756836f06dc21fcad3129621ba0dbc11d01a205ec08e9005103a06dc207832506ea0c9c17d930b0b921d4c2ba825b1c563b1477583e7087e0d44024890319863fd42a986a90b5624842fc4483802a2c3a0dbc17b200a20743148e2b090619144f28ae515ba2b4456a8ab520f23d9429687530c0e0f540db8ace8c8b00543228b0e89074014715875711be19245b38019066a052421f847111be319415a86090a2e0c54a23863e856b48cc03c82b50905192630186af205619f4632858d0bcd191646f9005103a04743e38b2d0c7a196484694d90c761acca5b80ee8c7b00545838aff15722a7c3a98f650a5a0f5402488388c5305ec2bac783024e188c2ba8aee8c471f1c17146198f56290c78546058fd228da1a4c349069d166e8c58d3708ce529c7e58c08899b1a2465b88408503125c69d87a90f4e128c29a82c30b3610cc14042338f8e22a411988ac85f30be43ab4233aa36116c3f48c3f090208cc742843308250be63c187c7200636945a0851715de05cca2c417b805e05ea02fc05f13b905ee302817b00160b0400586b70046186417c84cc8c33207c1cb87630f39181600582c1001605ec35f80230d6e1d243ce874b010a207a0bdc00b02f60b022f4cc3f0c9114fe5b38497165a1b2a223c1e711aa48cc03c8a692552111a266c4cd0c4912de23881e711aa0f4c29f42f980160f2400a879882c7195430581631c9600e489c81e500a619ac2f488fd1c6e186204fc09f10060be2090c33d07a255ec9b082a1075e131423d8121241d0bf6238841082f7002c156879902f6116417e844907921adc40087b3096e203c43a880700da1a3434781c30b83447c6dc822c88932d9c5968ed500320c445da42fd80160f2435b8799055a05ec400939b0c4905ee0bd82fd089113363ff88df067a1ddca52885f0b8223f217ec71b042b207417f417b80161e641e482150be6189408e82fd00161adc3cc86bf042a05ec687881e82f7002c35b879911be1afc10a85f30c4a047435083c9096e203c19e860511fa061c0f2843302f613341e88806842b002c35b86bf0dbe1e641e480230f621efc3de84490d42185c3028869103e08541e4880f0c4610f4ad082ea8c0b002c30b86048c47133c30c90ed0f39186646f86552272182c0b18e4b007239c40f292f700a629f4a204605ab4617fe658879c8893002c1e48799023a11220bdc467068a1b7c0bd88688be700541e445ed9c8221d440344219b721b42036c06d0841178603695348a0701b428145d180da248a2e7c06d1c41036603680d88b9701b4aad45c980da50b22dfc06d23a91696036866688a701b422940f380da03ca2d1c06d1105167e03691828b0701b471a456d80da480a2b3c06d0d79156603692d68a8701b499d452380da545a27ec06d278d13de036934a89db01b458144d380da552a268c06d148112ce0369562895f01b48de449180da4f6223fc06d1a290dde036837688b301b4427445780da4d9a22ac06d25dd112e0369308883f01b44fe441580da327a207c06d14210ffe036882c87cf01b457c43c980da1f821bac06d15c50d460368ab0869f01b459e434b80da2d82193c06d16b50c960368b6885f701b459742f780da1162177c06d08a90bb603687e684e301b45a9425b80da2b2a068c06d0bc1002e0058b1704b621cc036825b0e66002c5a98adb00062d340688b4f0c2e232c500905f080e5684175802315e22ec44348ed902d223bc51a811315862c9c39284b30151096e0058adb0006034458b806d169a2d3c5aa950116a622a434e8c0b08b60054582935d030b19f43b985951bc10346017800b162e01b40058b5315b600540c2861716aa1a840018b4d140222a43fa87f713be028c59380d11586096c5788bb11b7208dc434425b87160602107c8df05dd06160058adb00da2d4c00a8b05023b125c08e86b50011) (q (ReplayFast.packedGroup 6 0x184c398824711ba086a081cd3701c232bc31788690d22000408142f58fea526470c88630dca26fc0f742e38a561ba449988f9035a3d2216cc27f008a002c16c8b630e66185c439907727650b66022827f155a2b7c00a800b16ae3d941558e0d057f08343fb911e855701145848b5720ee2d9c59583d5165a0c4400c818505e61a749bb8a49115909fe0228adf002a2c24504812903ce0f9413f8b630e66232c23b884109962ce41988287a6c6423213fc04515be0054584800b141209fc14484cd05030f940f38435207210cc075427f8252011456f8015001609b45ab86591ef61224595823915ea119c1348f65257a07b211ccb2b161211c44bf869d0146061210cc8a9165a1fa417a42158d561194456420f848a13b20f7c32b05d624f410d8c23112504361238e19073a043452641dd884e223c16c8316836f005458441578d122ecc124412d8386273441a882e8243011456e8acf15be3b9c568410588e2374415e80e30fa2145c2ca91db0b89038e3789458808b01143ef802f01c61e6402281050f260b041df881f008a0ec446f8013067a11ec3cc83c925ee0054312847103de1f2c107410581c60b0407180450762004c082812d007238ac090879b0f32203c1e4881d002a133414086248243237c0f392950cb223540ee8157003203e43018b8d18ca5102082c1e7025a011400983b10046196401c8e2b0b3207740ab821905c5038e022801307620414383800d047201141d88105001a237c0098707067a11ec0db8a9b15ca0dd456e89e500462b6c96882bf107e5124a4c82150d421aac522818711fa2cb417180e3050e048210ac045103a021456a852d07aa20346de4105808a003409481b715ca0dd456e89e5008a004c1c5881d025a04143aa821504fe52cc56b88411eca518c140918b15a241e4419892705561a749f38ad50a5a3474a1f8961038627840d8827508460d54a118400855706dc56e8575223909fe02288df0252004c1c5900515aa09fc0bd421591be008c10a827f8d3a423210ac1b715ba01140948ae500260e2c0bd803915a906de02283c316ee00340968aab008a2ddc0068013076208e40db41ef88e229c20dbc04507862ddc006812d00262aa436f874707860d441d888df16ee0cf423d850318da11c43d892f7041d04b646f833d008a004ca3e81e72af604b430187830046196436e417b87aa22d2093c7c725ee216a022c02f008902e63a981ee80b314b41194045808a01645904045808a02e402c832515ca2cfc34481271e59016602c871b042a0112093c1b700b205ec0938618836f06dc022827f270e277c15542f986922b5a05cc17b00b2186405c817b00b241dc38d8045103a152c0ec41b790ea016205cc05902f6284c46f81b703be02e443a827f169611d49198b5885172b9c00a8ace833f31940cf427f82f60ac402c40b981720ac20dbc17b00b21dac3114149864a115c27b405982920b040a486bf055a06dc022817b0d4209fc3cd805919f61e7202cc3c90f361a243cc8059039332dc3c9405991be4f9c0f3812700b2072423a87810f8e34ec33787190a261424145427f808a052415686bf02f64014132c0a30f3902e680280b9072638ac13f4149808a05241328b21059f2c640518b1084cb0524022817b15a621bc802881d13e213345894149836e01140bd881d11be05245ae8a1515ca185c16781a916962b343aa82f9166238ac296860715f62fc46a5810704662acc25b826485f3185c192860b0f02401459f868919ce32bc2748ab30ae6113c9f342cf8c2e28541928b5d00b22cc43a98bf11a9632c408386a3059e2cfc3448cdf1e5a034c0f381270b022b341e9860715f50b3e5ae8b310a5a20741c982f915662b34119c03f0092090c82e872e829301140a48add01460c2456a4149836e011440e8333061a052411982cf014627d42668b22846705ec5a58e2b04fe2d2c0ef88df0f8e08cc1c78cba84ff077c46f84b711aa2e142234149808a0ccc18681b7103a0f44167827f02520c340bd835d103a1f1c97b814909021e9c2c7945910262bb42da8b230c0e2afa1e8c1b702f60be40bd87c725ee08cc0a487a70d3a163c2f3439391be196425b80b903ce23547159233088e51143ee833b072600621c7c47503be237c304884324661204263945907e509fe7c2817b06ba237c40e862325ee05243e387a70e86120404f858f099a516418f8b23157e2bb4a19827f1549052697b88df00320c4419a814918ca083a1aec81d05121a24308862d004e2992199c045061305ec46f86a10f8e342c1f542cf940a133459b41b7836e21bc0db8ad3002a2bf40dbc2ab008a06dc4f2837515ba2b441678ad705d31a247b489df1eca297444842cf95ba05ec80282e8836f01140bd81b7002a0c9c1848333002a1e041a78039059e0d42199d005002a0c320dbc81d261606dc0bd900505ed0cbe76283e6861b0c9c184c0a305f50bde58380a315fd06de4f684cd160101663c08622808b05ec0db835d16ce011402c805510120f443b582f7003221d41f8861904b2552217bc76b0c061abc21f867f142605dc330807880b3186483b805900321f1c2ab4059a42a1abc1b3825516e901165b3804506661144404876b003221d41c783d1087e01640bb8b7b20fe1d04aca8205083101663b58c6500b20c34197830905ee) (ReplayFast.packedGroup 6 0x2fc4a3286a3020e13c450d86e504761cbc3f487ef23be1a1c0e041698e9a05a20e0c7c305110486081935d01b504160148105002600549f7410581b600a40098121020906a68f18183105d04865bb80150a060eb417b4105914a011408240db80520f0c5bb873301b604845598281024200a4081874d185a05a636f8c6e82a308dc59693510569048606d82d90205036e39984830e6600a4081874d002601143f581051a0e1aac3548b770716005428183ad11562bfc06d8a48820b00543bc4029808a00a4148849d00522b74081829115ca302c02289c51eba22a40dd89e502421aa4991808b159e119c70c88330dd22314002861b022602ee26d88688117116c1fb838b03ba292408283ec805304841fb800b020601140148a050176185c0b48b5d119611dc4398af3068a06a45628767076621a42038bd50386070410c808b0d3e3b740b081510642151413d882b0d8e40ba045ca0504320f8c4b9892b05d62b141a286170436022c2378cc50732044c11e81670de619e210dca0503862b143b383451dba05840a88321130240ec13d81131479086635181151a8107063f4887c835300a4090816916ba21cc5798477119602ec081826d068a185c502840710d22f5482f81c30302106c3388aab27be044414a864f130223b20c0d1130cbe223a0b4c0bb0d4222a40148103017604841fb8169057e2bca0b4c7f10fe6185c1c5818113bd02ee39980bb0ead04163d88b2d257600642ca817d28b102ee0908029188211c4171808991521a740c2402982420fdc00586eb02061d3482f8105080e56849ae8219004e068417581a91316185c991843d02d221a404480bb005223bc24781c102ae2bb20e0c4770e2a07047048f71016900a6003802705d610f41f1891b065624f40e1896f156e086c17a81ef022600a463540bb800e009c175843d07c6246c195893d038625bc1fb86eb04da086c17a81ef06e20a2405b8d4b00522bac7e28a9c805302ec4c0846e804f009c0148c1283530414090810326ba1fa410c95a1080e417c0e18a4d035208fc57d8acd022a3faa0d4c1030fd2048400581a9047f232c23b887c84330fdc9ae95a10e9a101c82f838b08e221cc50a81c303420bac4b7894713160864566823f2646415444982b3011211b417c869f10660c84121830685f328543a68e0f17e2058641983210875022630b80890d4605847fb423f8fd2293474786a31ba2383c41b82bd16622cfc07fc65501fd0866ad0905f0e9a101c0058873142a0cac49e82eb0386185c375826d03524c8c21e8169000e086c0f78371156602dc1d68d4b166106a63f48a4d0d46383c41b8b3120ee0a22082c10302420fdc39982f906122b3450a810515f63fac1a28a37022a021c99f41058e660c2450a82f9159a040c82f874d0242002c3758471020a2cfc9bd8d37220205040d0806905d6260c0d49055264610f4449823f1766156c1b784ff111633eca1f81b90f4906a63f48a4d176a06a410c430982060b6409043018fd622a40dd905f0256070c3dc8f6507da2922095c7eb115206ec4b7846b06024efc09542f98e661d5c39981030016048416c8a1504da417c3a686eb08e2041459f910105c64c8ca3182f586560bac49e843d01421b9c11f821b06e10b8e3f48bb5046d0416238873320ee2cc40c281050a5a1a743f4906e85b3302c3f588a90d3a116c0c242bf868a101c91b8bd520be301c1348edc85570d140e1874d021a07ba12bd05f068a2ff40db4141a0be440469b81c28243002c08180450282279414889c515ba2b940908ad11eba302c454845b08ca118c354932312ba2b5c83b8ad50a5a31fc6fd872f0dce041c528823b28e20eba0a0c103028200545ff8b071572095c6ce8ae704ff091499f8a370f1a2a0a12bc38b04ad0506005810304fe050415584071b3a005476c8bd520be2ffc5738a3505d6185c57f84fb20ee0be2155c38b0206095e439825684ff09b4081827f02823674399874d04ae2f5400a905f17fe2c3c7b28f2f036e1fac6038b99043d09fe399838b0282095e3a6801520be2ffc58790cf0fd6302c45486ab149241ac180893b0e5e21942968bd5087506de3a687eb180e04b20a0c015160d040e0228b5715be040c5bb8ac7036e002c1fb8141155a385c57a887316c63d9415f804516ae2bd44398b631eca11c41fb82ab259a425411cc1dd046f2d9c10ccb2d003107761fb82f3176a29246b24141808a2d5c56f810316ee06dc0058a0903ce050459c92cd099a1ccc5b1859b15ea26c4219843120722cb41c64141808a2d5c56f8b7700162b1c504813917e2185c0a08af5068a4cfc43488bf046d050632c81e7038226c209cc65903ce1ccc0e089b10ead040e0228adf16ae040c00983c3155a04e41d68b2b002a2c244398b6301460a0209cc04515be040c1e18aad00262d5c0118b4f0cb20054584887308e22d8c0a0823907ae061434e8218820709b40228a0915be2d5c00586eb002a2c2413f8aad05b20a2407084cd1a6e1ccc5b18103259a3d947b48cc103ba04e43a9852d04ad04e627f88fb130604e449a90a283bb133c2978fef0c9e1a740838b7504a6286a081c04515be2824266873316c634dc556800b0dd62bd41a2846704d20774081875307420bd408c4103a14a09a423383451a6e03841718c5f0fea174c08188630c2a)))) (q (q (ReplayFast.packedGroup 6 0x1144a2810f038a08f482f8027047e0d141348c071cd6060c111804526724b1413e4183808a08fc7358c0704d2009c82f8e2b128a079c01080030cb218ec31b912701a603e4274851718d601e4104824316ce46cc0c18cb8848701144678ab915fe433c41981c30f7217d46728830847f01144a2802108922b9a11ec1c5021e079c02780210006151483b905f004e075c1a28269180e022c111d0cf1066050455f876717aa070c2d087b9246622342d688290fd2087e14e80eb2071075e55b8aed0ece016a0e2c10f03ce013c0108003008a542457a818120ee1964715912716ce32e43e182272366060e91286af21dd06061a2804514124b3459c81d7294e14947e590c11811022e02293a5128a2ae482f876713da000c2a290772672016e69b8506809f0114045805b13ca2b7c5728a9b219e013c4ef86a1011e56ac7068089921e2922027c04515be2a6c86789e50042000c3b8826d10ea2b3c6038db9022243f43748ad1009e2b544748005177e0e7422d823b1c760222027c04515be301c8678db90da224b447a81110a8a41dc0278ad7026e518c851405b81160084001804500b62d8c5598a15002a417c587887512e22bec1a281111cde2e0c22495ab080e14a408c405b81160084022805b10ea16d410780ef955a383457a405b804209b40018771030221d402d844920be00542da8d9d05162bfc54f933521823cbc14a8765219e39bc541808d106608ec4ab81c31c76060c10f405b8042000c43a818104da151483b85b520be07141448141220234dc497805b2146551c0778a9c838b00541458b01266a4b145f941818042011400a84491611022e010804510ea022c4f28adf15ca2b3c8678c071b721ae44c88181080e023c4ef80ab14590606022808b15be00840018875159e2b9460390cf1b7214ac49586e9180209b4250828115a1022e0108003019621d4136804501162d8c50a8b3115f61d941a28bd5002a417c58782810c2e101c2948eb50302070c03481a11322249410c88331702260470181131056059c445901f0ced022e0108875038a022c2da820e8437171c893420f8122101c30b905f2b42123c8c581c30459022e0e280210006032c43a826d041600542da828115fe1d94045420b87ca1dc48938223066e1f0a0e2c0210e360bfc0228021000600541408b088383518c13e4091868a2f5482f8027012106a63dd8323111e0b5c74441698f7217d444685b10cd9022e5738b0104d2301c735808a8123301c134809082ab3ebc45640e181c2152443f41519702437a09dc71b0a8a41dc1a785e12016529a096c87100410486009810f90ea0082077cc07037d024691b84070231022e82f8141220208b40964087848a28dc43487ed0b5e0e72010c021064e03bc043825b011621cc10783e681170244010808704b601141a5832706ea03bc1a8874d081e16fc19288a9115606ec08783e726ba433c045410f87860d1412289b51226125454140918042021c12d8045064e0dd40778351089621cc70b83e6810f0114010834b064e0dd4077835107861d3409083f7021e1ccc43986172b5602441f384f710d2021c08887251bcd043e01080ef06a20484022834b064e0dd41e1874d081e16fc19280f311524d7486781bb01160f9c088810f1c32379c39281c481170c941a583270e9a022a090c021064e0dd4077835126160d1c09087330c2e21cc43483e709da04446c0412180420dd40778351078601141a58327261609b4005874d0b7e0c9445488ab171241e40dd90cf020a1b4417d8951132641dc0d4834f21aa17da077c04500420d2c1938375081e03bc5bb825b02420fdc09d8873012209fc1f3413b82420114010834b01de096c193874d081e16fc19288a9115606ec35090cf146e022c1f34121808a00841a5837501de096c193840f2616112c1a3887318b20f9a077c04500420d2c1938375081e03bc399887301220482077c13b01de011401085bf064a22a43508280827701140108327001609c400988730b7e04ec8d582fa82770084022834b0046002c0778013064e04ec439832526ba0542077c04500420d2c1938375081e4c2c1a380ef064a1ccc439812187ce00a417d81039db228d2077c021261603bc022834b064e040c22b8c0a820709b41c583ad020a0bea077c02103ce008c005801301de232c94b828681df0c9c13886df06ea0d1c022834b0b7e0c9443480db864e1d3427e8643115100a61f28154804300a400980db004221cc5ae402181b600a40098add16ee0f0c555838b0206008400a90cf160e0a04350861709b2277a010c0db0052004c56e8b7707862aac50283b10206008c5a687b302420fdc01080ef1652433c12740ef88e219640f388b102760f5c447841b1c1249fc00e80ee804319640f38237165a07f41968021071904865d080db81b600a4081874d0522011457281211eba004c68387030d561aa404588aa8243036c1488045095e040c572802915a205a438381e702421c0c0e041dd920219d40b28878838319641488045095e2b947e28b2d15aa1b1cad88e05158104864f2812115ad05a64f28013071609b40828ad5075a41dc3d081219eca1cf468341058e9a0f5483c820a81b7040c3a6802900260e2c5bb83c10786036c082812110e62854559861702d22d541d68b310a5a383c6a5905f2b42) (ReplayFast.packedGroup 6 0x79c01480ab26c60d0401e84c90d8e10cc91990390f2102ae40c8bb4807b198c0f388cb0079022e0e4879a8053000c43984771196011440081e707ca19c401484330f3a40e43a78292809f00840018023008a013c35f406d91960cdc46c94b12af24002027c873100e1ccc30b88cb20ee1e742968cc90f26079c32c87c300ee4eea011c0030d7e011401186b709160114001880100421e642f9862510e6201c36f834507921ecc37e84e91516207c23b88cb009e223c20d847c809f1964338841b027d008600182ad079201b435080210f360384454402180da000c156911f0156013c01390771c56000c03682ad0d42185c04587e910ea008440380cb224e2f1c84c9039255229a2070c7e9106d02ae045806d009e009c00182ad0f3221d440380ab223e0f243f480d50e3a1ec410d80dd99ba1e6a06ac6a10c2e032e5dc879281570f2483b80cb0f3647ec3c9408b80da009c00182ad0c4a01f635085ec80db013c013802500870344919804301a248cc0459038809f013c00183c9008a200415680270f3221d440386b70f6601b4347868d101e0f242dc85c0809f000c1e480451002009c3cc86b7273611243124027808a000c15688010d7e4d740018799008a0ab402785f30c4a1afc22c80ab0f3a2004296874f0fd6009c40f80d1019e29b440340279002341c34e8281004e19a406880e300f2201c0f2807d24c103463e88595165a0de2055c54500061e640228801055a013c3cd85f30c4a1afc3f58459101e0f24055881f0ea2019406788071a6e22ac23490230282433c0b040cfa466038c15e82fc8157009c0329233014301e4045c17700cf510c11b40658fa2092a02dc4311215013e00182ad008a1164068804f103e016c001879301a20ab402288010d7e1fac032879d1e364d7445488070d3a11c40c240658006011483b845880b7011400188010d7e4d7409c404f800603440228459055a200435f87eb009e4d74454869d0cfe05dc7f4863f0a2e009c03c404f8d7e0ab49ae8280804f1f4c2bc402580060342010c43324662eac81c851714b5000e09680210fbe009c192804506960dd40108003009e096c4a290cf021e0f9c1348c07106625b402d834f0a8600940458064804b529c8678269180e1ba44c3871b05f6402c664802480cb1d9c1a2829f12ce0194033956f21aa13d421688310aaa09e488940658ece0a7c4c6840f03861a64191821119ce033c86885cc804b1d9c1a2829f219e09a460386e9130e20cc4b386d1081e1c6c2a2813b004a019cab790d5085a20a44189113114e1f92012c0250646070a02dc045004e0d2c192804f04b6433c1ba810f07ce09a4603883312da245c37489450042000c207862120ee0bec02d86a11c1a277c055903b145a224c03288ae80b7009c0108045009e1124225404f8042000c0138325008a0d2c1ba871b04da21d41f38345009e0d3c05085252b26301c419808d12da250c142930b00b6032c14082fb0117277c05588851459016e2d184ed03e60932027c02700420c9443a83e7009e38344ef83510436115a027c027004221d410584490291009e0908026802311940084027808a0084001804f004e016c5728b6315662854566808b167e050469b892f01c22cc443a89708117011402d8b6315ca009c559905f009e2b343b38015161e2854010800320ee2cc40b484490a525684ad581c3125e20cc0ea8321192a3a2406a8365147a570475a405b804e013c0108003008a016c4f28adf15362ad43b3808903062b52044c1a90092039c0c888910326065c56c405b80b6013c0138045128a06cc035caad05a2185c35095ab1c1a30bc044405b8042013c013808b00061bac02281131f0a037482f810f01f2233c334815500b601aca318e6b15d903e6867905f1f0a15143b781d7068a09a460388330da205044968aa5157e389466382951cde1d9c11d90a31c7604dc139843a80d73e140738aa50c1e3da413e918b03421fcc487806b0f4a1a742f887b1221204f2073d0cf009205a407381c301f1016e02d8b2282ab2a6455e8abf1d8e0dcc6608f691a6e219426b8d0503e607ba06ec045004206047f2408b81160372089c027009e00840019077089203767c28045128a4e9455c8a9f15fe417c867804901ce05a407c81c308520374448819315b103e61168833115641ac37c40e78d560552013c0210006011401380e713ca2b7c57286a11152023c3f48ad12a3620dc8938ad681cf009c02280f916c6285430b8015080e417cad0806907c6264449580e7167e1a2486c90e719ce1bbc1b184d50b0a1a7c40240e781f228540228b63009e2b3482f80270ece101cad083e312560bac48c81c30342005430b81290042000c31090770a5221d457d834510d208644198b811302380c12087a5022609ec0b38a3d01ce13741b7888b0ced03e601380f90367043c04889e9041d03e6013836d0041009e0f3804f0042000c022802713ca2b7c5728ab50ece433c0878acf180e36e436880f929662b5ca3189e704fa2b443dd9023111e1fa420d821e81f301140138adf15ca433c0108003021e2b3c6dc8c071066252449386590c76449c07c81eb24c60b2411381c5036646ca0e2cacf1b3a2b4423085771d81060e83b94b315ae3da4a3185070f7615ea013c021004e00542248b0e804f079c02780210006)) (q (ReplayFast.packedGroup 6 0x18fa0acc00307961e048ab856f2006374c03c8509249639820abc00307961e04405415585ba2b1a0a4c55316521da4562414593d2023c57a4141966e4db4a63413f8b3a1dea09dc6c70e1d04e6080867e826f000c1e580730886391c2b593928267000c246812d80ee40e42ca920082574c342228518824301cca2741138702000a087c5650005042e005800f021e2c047b4810b19ba062c873410b8216043c9628b012316518c7b489ed160e044c5848c0b015630240e18c070255044e00189ed160e0fe455c857515fe50a4303869d15ce2a3425c410f960e3d94001810b160e41dc57f93fd0a5a0f5454f810f16121fac6058d53093e1cba087c003160e20741fc82331571042e0018b070eaa1d3455c83f9161103e634490e719ba184416d804f0b6618aa073c003051e4592071c095260902ae3f5903e801f003c055886e81c3000c33e859d0b2a194490287cd1e320252055c00f1642003c58b800f1632003c36f874716f220fc0558afd042a21148348b128157000c00787470dbe5264a24883f16f202ac10a8833108a25242128891032e06340c993fd154204cc08580e110ce191c7d4840503ea311a070c6df10d2147c0fd88eb08061ca4453864a81572bf4007c00f064e4c2c19282710dbe02ac1f3834d137221a2055c00f04e20c9c36f83252616103c055834f0a86036e434851f0e8e1b7ca4c835523164cf483c814502b102ae001800f064a036c186911f0caa16fc14c80aa81b7003c13883270e8e0c9436f9499261641e410a86e9081e02442df834b2646036c434851f06c1032e1a6811110d2186c5df90f51302117c12388eb0e52175c6dd400d801a2bb2013cae7258a2c04292854e804b000c32a80f4801f1d5c00183cb004a2d345aa8b051402003c59a82e90c1e3d948349079042a09f44ae82c908462d3c4478a8d0f62009cab880792af61abc815402791be16543d385c525ee280c28e86b303be537c463400f804a2c140138b55169a028c59386550d422804454800f2a0202ae46f8162804f00945828b55169a41e47b282150d72268c07080ab004e2d3a055c0031a0e1a7433e859d0b2a2db49024027800618841e580e32ae2223444785a1084a1a52012c003015600945028b5d004e2cdc7b4860f185e298c834821511a609f44ae88ad05e62d5c34e88df151a1b4c36c84b92056077c2af8018804f009c5028059811e0bfa013c00307963a34013921d2562026403b82ca804f000c3108a0514c602445ab8d230f66223c20d8343258e16c48964025801602ac36f874716f220fc012802726f62cfc28f886928aa41a41aa81a1144a2fd428d898b0bd601148554027800600943a38b790dbe032c0138b630f6630c439a888e804f000c1e58e8d11be2a3428288fd156656ac5f8805908f6009a02cc0030a0a2acc46f881d067a2b340b180591661032e310883f01222d8c69187b329020d0c447409180062cb4abd83cb1d1a23f404840258e8e1b7c41f8b790156151ca2480cb004a1244966906904f9009600187470dbe20fc71982e5004a00f4546833d0676039c078d069042a2112073c2e50e8e38cc36f883f004a1ec4a4c9449157e08545228833030e10944a48079112216540c685c50f4e13a43f4905502b23ea2065c0030e8e2de41728e330dbe20fc01287b1293251241e593fd165a03840718453042a29142128891032e064c099810702160ebc06592bb0b2a0262071c003165a0f2c01e9571066a16541ad40e188b655ec456869d0e41032e11d8fb11b5e07ac47540ab8b9e2c1c4f68b0f0dbe1d1c41f9449293202ac96281c1160102ae00183cb07163a3447e8505153e0834596957b012355c42ca8a312981022e00188df067a046c7708028809f002c87386f721b10116308868921b2147c06b8744807b000c54688df079611ec014c7b1004f4bdc42e40258e8e1b7c41f888d111e4844212834309e60684ac785ea8043000c1158221113500561728b1680271ecc152400f811e000c00782e5162e0a645a7400f80062c6414c8b56801b06346e1400b86b2000e00182c100062b4c0128003001a011458d800b00262ba40488b2110e2003a005c003001a002c0078045002a2bf458d905f00422f544f8873310ea2c845748c0704d22d9c8678833038604f411b87b92072223c0bb95688043000c007834501e1004e43a800f80060b040018021001e004c1488733008a21bc58c8b1b13e22ba41a2840717aa417c175802702ae2c4a013c0130522000c4378045163600840078b1920be2ba41a28bd50e663b6420389f100161bac30b8103010e2c441558fc515410086439801380060b040018b210006009c0078045004200940148013163227c45748f29162628dc7b48d3704ad00a60018027008a2c645748f29219200a432a8d53162100a60138003001e0094010800b008a0ffc58d8ae91e5222a4048869d20ee53d433e402780062c84001886f004e0e2c010801300062c64605874d002a000c4f88b1328c60c02013c00310de000c5698003001a002c83b8015008a000c1c58b1916362bf41678b111816433c1ea845b04710096001886e8047301c574402180062b4a009c003008a2c6a001c003002621d4001801310e6009a001c02110e2000c010802508ee1ccc35f802311961e641e4804500b6013c3cd86890116) (q (ReplayFast.packedGroup 6 0x2a8a02bc0030e2a043c3638fc28083003c0848733160e2b9c54f8041266a218c02b40c98212043c0644117a0ee004a064cb5716122bd455689ef158d004e005800f02ae21cc24586210e662de400980c9080e00448308109022e2d345558af316521ecc691834d111e1a3c0e182eb125e272c48c81ad170203a402483b5139a434208bc00f002604240ab88730192122c00890610e66101c5bc811703922bc45a18b2683931ecc6919083051a1a3c0aec7870341045e55483a5153904269fe800281931ccc5a78b5716120e9457a40138006055c2458b79001e21cc31087330a8a005c0e48407002241840098b4d15562bcc3d98d23069a223c347841b004a068417581eb12fa187c6e3886904121b844a6838702ba042406980c88027003c0ab887309160724008873316f2000c32a9351002602645788117158500460ab848b001e1ccc2038b79160e2c148d186df1a46223c34780108393000c00b815709162de400788a5169e2d5c5848af5155a1b7c06541c5869a040a0e0caf3166e0d34308862b09aa13fa0dcd2010e1e16ec09541b38c2257520d4ca0910822ce20cec9ed16122c04880804e82cb000c439801682c34694a134157805e003a060c00302ae005a05fc841154901065738aff0c2e02e201fcb0515e244fc59a401180162c1441f8978801f003c020886e801f0104590800f007e010457e89f1011e2c6a007c0411642010458c881d007e010400786eb017e2bf44f88b130ada1844448888d0846109452c88250f82004483c816507f6092437440bf801e1f1c6ad803f00820b3a01fc0411642010458c803f008202fc6228b1315fa41a458d8c0b2202418486788d2817f000c0078041007e0ffc967869d20ee4ff433e867f29d202de97086d8807f0104590875700822c64001803f10220104093800e807f000c1c580b7103a01040078c4518f6049c01f812902c241e45888b131eca0854296943f1ff6518c4f0808d0da2068406080bf129e108c2718197880a40c4447416180822bf2093c0030c161e043e38065200615bc5b987110a1201e41149289165a451400c89ab024d050663d8002816f0104590800327fa003c83b881d18f601040a48b19007f2bf483c8abb15422c447b282150a5a00fa020c041064a02dc0a085bf223d05060018041064a4c2c193800f07f2096c1978041016e003c1928159061902de0018041064a4c2c193800f016e16fc1a588a918161a7422d845708c20f2c059810b2496123496482fb03ca4f24ac08209020a0d4418f8e888217000c032924b091a45940ce867e816f000c020832526160c9c00783f904b60cbc001800f00824c2c05b8327151a056417d8543021502de001832707f2096c1928161065d0106007804116ba28545878141016e2d8c2039061032e2cfc344861113ce439c834898b08360bac0738afb069a3b6443482490dce05940ee94352499065e5ae8b63142a043c566816d15f6045e1a68617010d02de0018041142a2d7400783f9159a02dc57d88df146e181c3f4861d166102de00181410082065c59f86110d122d7400783f9159a1d5440e8a15071605645988ce719be14b4275946517e2398ca1f86a3016e08cc08b41978006010400783f9159a28545ae819715f640143038b30832f0644007414182821d5a0b3ca4d140d0506001814100822d8c5878b5d20c21d3450a800f02ce2cfc834910113ce070c4d281970a8a14b467d943f037202cc52686ad24960e7c2b586c718a5065e020800f0282059c59f8b63161e41a450a906122020bac4be80b300061bac925848d2592459411480d32512156c26784fe82cf000c0c1816682831d5c0018041001e2d740b08159151a4dec598810b930a12e2020c10b008205040cb819f9b5a05120cbc1410082042c007816d188a023c5ab82e9167105b600183cb1d1a123404dc51700ee1f44165809a816701d405941418eae000c020810b001e0f2c0a0816d08864f248b2917b03274a242ce8a3082f7000c2ce826a82db000c007804102cf1234059c12d0b2a02cc81c92ba8167027435780b30d090506001862120ee4ff40c1848d0b42145c7c2809b0f62223444784230685026e0018fa50e2e01ce11786c68083000c085800f0dd620741fc816702da185c0208c4502821a248348cdd21ce121c31540418006237c54681590082000c03a807303ca12a2020c00302b22a341e5838b11be3194246804109721a7445487e910ae1c2c1c2838101a6102c86c8129166e05ec591404180061234632815907f24d240018a8d079612e42e285930bca55ec335809b0082500a0b6c003001e447c3f4819303ca110c07e8d610c7e143c071816d0c45064e00188df18ca064c28b924b033e01e491680e28327000c63293490e2e08c403c863f0c1202542c985c48323000c46f83cb151a3a34632848d0a2e4d2431f85c5012a162c38b957b06fa131c26281df060906360a487431e95059e0b38756830b060c0c08c65030a038e00185170a1e1c2c071418580061c5c31f8501012a18242c8841c8307000c0f2844301fa069c31f8d610f91060615c800282cf000c00788df151a05840b18c6502b212e434e86af0d6622a4abd80190fd20cd418c83150639058e00188df079601d40f2957116ca55ea0b0c003151a0f2c7468c65091a145c9a485c5120e) (ReplayFast.packedGroup 6 0x17c3d880110002025c4708da702ae054407740ad8006059402f87b100220004056836b20721f4c3e88187289e223c4468f8510ea04e45878acd16c64dec59f8ab315f6108c3b3816a82733e1400881c10392085409c8767219e257455f41c98d2e2c220e0cf85111a00442a2813b16122c0457392c50d221572056c00302ca017c3d88011001e005c447888d1f0a0664086842302762d545b1937b167e2acc57d80ad02d7227c3488111069a070c613898110650596001805f0f620044000862120ee025c2e588e104c2223443a801726a2369c4478655004a0b2c90281990c6e07ac15d82250592034c274820714a608ec09a8b0f159a2acc57d834d0c7104d6470888f1b4e2234081917f0272433c54e8ab715e220c46c683b70e0a1b8413c8a510269040e0058b0915ce2c14062cc07085502d659f80b51601017e062801100021c6c007810300be3e1430b80cb02ca2e54274815122162cfa0a8c08f02a105960088f85021a023c0ab41459602468c66e405f8206003c062801120ee055c0778151028a023c02f8ec082af28545878b5516c62acc57d86171a46101c088834d1a66193c3478981073641844734151953e3834573414f80064d4404c41038006003c00080c502061dbc5ca87110ade144c284822900f21dec94494ff1cee19fa081c0c5020600447c2800f0a8a045c470810d02762d545b1937b167e2acc57d87b300ba418444f924509de0d340e181510bf904ee10a8139219e257457690fd154904e655690fd15e9045e00080df00060f64925838102f60884115891c821b00442a28b0f16122c048d18ae7160a4b147b494630eb21572081c003000241dc13080df0caa194407a82bb044a1cec3d440df80ee1db2065c5d516c50316001800110ea005a05ac08f1671021e8d187b3011e2d52008c02f0006004406287b1010e032c446800f111e2ba420d80b507ea15b45908d7d01af1a7409c83828197031405a80870022003c30586630f623df400188fd01ee078c3e387b1092600044e086b30d5e1b7442690251d5e3732062c001016a00440b540bb97f2000a05ac003017600440079387103a000438d81d911fa45aca058ae927020c0c6dc895e80a3000c30587750cc60f7c028884b251617ec29b80b501da053a05dc00f0022182c0008775103a1c6c0ec8e6d0d3a0bfc6b583390ffe06d43d380b50b2a145403c40878022000404380030caa3e2c47e816a810f021c00040b59012495400c40878c161dd432a902900e70094001907704aa08849a8820705761942008c00110e2000c000800f002e0042030c8df03be1acc463403f842625e2009c00317a62dc4a2e401191be00443ff888900c21ec447e888d03ca1a2446391c5167d00460018b25072d003e43a800180020044007930b06a21ccc30b832710e60f9c08880ba8023055c0078001064e4c2c437834b081e1ccc0b2887305f607141f340018006055c0078733114a004c008800126f6021c344862b111a13a43d8871700e61c3a000c15700020044009800f0e66229401f8b1b26f6311404386890c5a18ac873910115422c6444680df01ae13a43d882db07c60bac95f892b049215fc92683fb0189021e0008013162500fe001815700020044009800f0e6622940948a8f26f631140d480b5007e2c6455d8ae9069a021a05ac0030e660f3c05a8b128193000c58080b58d12439c5398cde807f2bf4000c0030022004c0ab800f0e66229401f80011f0a032c05a937b10e6032434490d921ce18ac44680d3083613a43d8929d0275032e3998b390c2221cc9d94001800600fc00886eb0026055c0078733114a151443980cb26f6311402b906102061a24316910121ce41a4446862b01a6106c03482eb0f6200041c3898309be07042bf824907f64932081cb3715da389405dc34d0175032e001800f02ae004c008803f10e61ccc4528b571612282459c8aad0c222bd406587430eaa544c56340cb8222136c065403f8006003c46580110026055c39988a507b6079c0b28873007e02d4622937b01921a2431690e701a6106c94e93dc81932cdc59181c515d902d60ab8013001e1ccc02bcb01033a010634487bb111900fe001800f02ae05940f383db0022004c3998b5716722cac86c80d3287e27dc08385808023004c0ab800f0e66058401f81570916004c0078733114a21cc020801116f24dec02286891a4618ac5788b2709d628d45a6404595da0d342f14041969e2ce4acd8b2a807f055c2458013001e1ccc452816510e60104203801116f241849bd803f169a2aac0228b36807f418402b86891a462aa4578803f015204443924057966a0724552404182ae004c0078733169e2d5c5848b39043a2bd2009c157001e1ccc00980b50082015c58d8b191f0a2bf458881c515d1015e0018157002602d402b800f0e661b6c3638e2b1622185c58c8d4b020e29a47df40b5a0ee015e007873302ae004c24594270d1e1a345bc810900ae2bf483081a116322a843998b170f66420c146878680af055c58d404190e6003a009c01302ae003c3998873022e04240648407008241847c2805715562bcc391834d2b56044434f89811dba1b44347890080af000c084848910e63e148308733080e015c1a68ed90206043c3638fbf030e110c07e81a1038644ec6b0810d168202d443c41038206))))) (q (q (q (ReplayFast.packedGroup 6 0x5441048acd16622acc33688271d11060e00185172496143c07e8635012a01e411492ed070212f425d8fe282e3000c9a4870f0e2e18fc31b80950a020dec1be859302e1038e02f81832072038a044c0111f0a2c3c5848aff1572022454f40e380be00040c180e282e31b3420e40e380063e9406f815700f2038c15d8737193505be0018169a27640e20abc0030a0218fa056c05f002202b4000414596461da455f41358f6206ca098c00b03162c02065c00b11221bdc31940b18006284c925876b017601e407e8d61030902b63b580bb0ffe1eac78590031e9e445c97d8740810f1a2405a406f8006237c1ed85a903ce0cd419d8b65098e00640e586b3029a12e407b8d2a80bf02b40438b210022021c058805f000222eca1386890e3601bc0a5808f019604d455c40cb800202c4008871b00be01bc1368875026101be0378b2a816b27e405a40b1810e00bc590805f103a02c205bcaff1602566c5824087800221c40088087016e000402f871b01960512043c00110e2000c00880b71176017c007810d0296021c447841b02d227ac0ab41698006004445d814b010e223c20d89eb02a1052e6028da6826b002c4f6853b1609032e62280cb011e045a098c19f0016000438d89ed160a0dfc573410d80021c6c5b1810d161102de0008871103a017c008871b016e0bfc08bcb3f037a338a06bcb2300de2cfa05bc00f00060044000816510e2207402f850501622c3c5988acd15f62acc30b834d17720444ad580490d3e45b44c0818e81630db4000405f80220004399805f0162035c08b873307fe21d45908e6d0d3a04c4390867f0cb20da405b40d780be1ccc00880b10002035c08bcafd1642004445d8c45284e4c9458d888f20c236340cc8b171626563c13e40d790ea035a081d1a3022d035e00181b50e660ffc06f860d27fa2c84736869d040502c6399805f002222ec000871b01621ec46d3888f111a06640b8810310ea035c0a5842316c62d5459f81bd15f644040b74103800605c4399805f002222ec05887b1111e106c4468da7000218844f588750206108c1a1813516c62cc45668169156504d6001805f002222ec05887b1111a05c4447841b13d6000443a86211b4e040c21183430b6216840cc8a530bde1c6c08688290fd2169420a863f0b3a41fc06980950e8207ac11d813482071ccc00888bb02062c3a0b8c00300161ccc02f8011117602c43d8888d111e06646d380010e3609b404b8875022e052c5b18b55167e06f488083b4822f002c446888f033222ec5848aff16022c1488084f9076902c6399805f002222ec000871b10ea02c4622811701ae052c5b18b55167e06f457d906122021ecc834816f8dfa0d34255414b842a0434867895d166a2bb41a684be821b01cc57a40d7802231145878b0915fe2c048d18ae7160a1d7455c85252202518c3ad83288163000443a873300be004445d86210162052c3f494fd10a2348c3d98fab207e369c38f888e8163000c000807181be026202fc00300be1ccc008881d021a05bc0008c4503361ec447e888f00e2124c20d817116420fd406b80b082e3000c47e8b2d03c603dc0d38171003e3abc1c3417191fa05c400c87ff0a7a1dec12f902510921d02038c0030836061c340807115fe2c04582875d15724f24a5c909b1e561b844358a9e80e3000c20d868108462c4458b8b13157613e4a5c909b1e5601a4069820913320e2403883cf1541066e000805f021a1ffc0da87a918a2033433f873300be003c9f140cd800614d43d385950f52066c03c847f057603341c3419b8a6a05c49c2877a82df017c00087ff0e6621d49f180e0821b000c02f8001002221d40ec810d1cda1a740b587b111fa223c20d867f1a12066c33491ec82d71ffc0da87a70a6a41fc0b790eb04b200644c7867e821b000c3ff810d11fa1f3407e863f224242042708f4f21d5043600187ff0f4e1ea429a907f02de43ac04a825926823d3a02fc733002200040b581c100be1ec447e81c9021a061c0088681188a223c0eb8b0f16aa2cfc5988acd15662bec21194b9196a012482681af0651075e0088669103a02c434e88df193907260b188fc80bf000c008800102d607043ff881d0e661e9c3d4853510ea1654628924b00be0e1c069810103922d1405841c9837a156a058c0112606000438d8d7d115a22a44878aeb156e2a742328ff101610706001801100020f643bb833d1922492c0e088fd0f9a072402a929325163d3c5eb859d12390726684800283831ffca55416b80061ffc0b2814b0f9623f43e6924b01fa2cb431f88df240a0794840801f058e0c4c8d3414b8006037c3d4853518a24c1407e814b0129059600187ff012e52aa086d209000501ce1a682e080bf000c92583db071203b407b814a80230004438805f000201cc43a938720ee00445748c4516362c8461a8165180e08543268b1280e7000443880730022017c622800f15d204341a68b1b162e12fc590407380e6017c00782a680e7000c000800f0022017c1308073162e42fc1fa8b1b16421ecc736888f0d3a106c33e867f10760e0c2ca8c67019901ce000826100e5059602f8afc82730bfc5b1405f80be02b6438800080bf04e483b80ad00be1ec40088c4502ca223209cc003015a017c3d88011001e005c09c888d1f0a059634480b48273000c0078017015a) (ReplayFast.packedGroup 6 0x195c58c8357000600a45908b190cae03645bc801515f9036600180010762195c9fe80d9162220740008afd162e2a8483c82151eca14b48d589610fd204bca3480e081b3000c9fe865501ea3e2c129822105960ce415040bf86ae2c62044cc7b162d00a600083b100520c9c192808906a20f141de825b07ce02fc17d80a300060cf446f847b151a058c066d2f711fa217205fc029000202241a883c504b60ef41f3833d07620332044c00300524c2c000808907ce0eec12d83f90a0a150c06c408980520c9c00083b100720bec19280a3010d00de01b80028053000c40e80010052022405f8e8b2b9a04a400b850501bd02fe0448029103a000409680c7017e03a430b80df078a1a84aa940e9825a00a405f8001018e022440e8191021a03a417f40bf800200a409680c700a6022440e8159243a007c5bc80bf078a2b1456182e51571007e00188df2272009400f8e7114fa492c96a9164825b000c546808911be2074094850503ce00e406f8b5d16622cfca0f86d881bf31144208b3701462c8a044c0030052237c00083b101123a2cae6801703ce38ac05ac06f2922132c925845b0c121762037c0030a0a0cd4042806f29ca12e2044c003005200041d88a8d02c6021c06380890122041c05a8c6525b21fa460e84b8816b000c54688df0b3200f405a408980020ec4044810701bd043656183c51551041e001808702c6237c19a833b010a01e44638061096a00642c693af0d09037e46f8001076200f423d888f0836131423c957b010a099a044c0030caa009431b863b0a224b52043c003151a237c0f392950db2021635786b08053000c00083f901be00a40448a2301de4c5c3a380e92b4602143d8808681d31d1c17b8b7905c90226001802901be0fe4a3e845b13be2d745878afb074a2d52014c0df067a237c00083b101d2288c01480890c161e3c05a40ef95560ef4579408b8006492ca4b945d1cf60c6cad94089800603a401480df11be015408d888f08360224a2e402980060cf446f87b12b46015408d808b0d6600a2074c00301be237c00083b1002e1414a3e8a3b0886492c30484b90d66148424d40df80060fe419e88df00020ec401e847b01be2d745aa80e9167e36a40e840e980062d741fc8b55151a0ec414c8e8d0caa2cc48d5833d2a3d037e001833d007a2a3446f888f083651740e9845b11561fa415140cd91be029205ac88f083602d2063cacd078a2aca05ac85f1a7e1312056caed077a2a92044c1d303be126c18d82a2810f2de44468cdd0d1e2c0459a81f7166d01ce54f83bd15cd018e00187c70266110c1c1817b2511017e531884480931e046fc400f8c02200c42d4007800614140f3834f029a034c2b34001800221c4003804906960c949858d8d001e0f9c22b834d22fe3b047978c350a560234495894f13be0d342b481f5055e0b340318e568093001c1928007103a4c2c000871b10ea01cc1f340118112000a003c00110e2001c5908049015a004405a8689000e2c6c3088631010d0046000801100be0124056800707fe2c8443a8e6d0d3a19f4001859529d24c3436c86d31e0e52fc334408981f635848934049800602b4024800727fa3e1458d8b21000e021e0478afc8093000c003805f000221d49c38b2101de000c000805f10ea001c008956d01be06d40ab850f115639b429e87e90d3a1ea410287410e16033433f4007800221c40568049000e1ec44468087000e003c3d88049015a017c00880010fa61f44622810d001a009c467808902762cfc57d8ab326f6279c1a6904d113e309c4d286ac804f513c001400d80061dc4a894007809202b40078007016a1a24873888d05b60674001800b0022017c000956d20d21a2444690e705b61844318810d0f722404047898b05d62b3459889190c56436479984eb0a662ccc10481691125001e0018007001e0044056805f000255b446780490e360434622800d004e2b3459f8afb26f6279c1a6889f184e03a2013c003002202b402f80012ada233c003888f001a108c024800f188a043444681991b1a04b409881a116462afc9b68aed14a616c4187906d1d25003600180ad001e004402f80012ada233c0868007111e106c044802707b640fc08987e9045214d40634007801e02b4024810d0f721eec006888b020e109462280030016012400880ad001e017c000956d021a1bac38d890105d624640968acd16622cfc57d937b069a18ac31688691e6613ac4888209000e05a60fc85da825b01240078d8d025a04c6307827c825b36349b68aed21b61082083c0490261003600180ad001e004402f80012ada0434715804911223114013800d159a2cc459f8afb20d20d3461383e3126607540838fb31565041e0018b3f07b6079c096814d020e4aa45a28cea825b000c06980f70ab613a49a48f07025a01e2006cd8d042a433c368895d001a0682013c049188a003c5878ae7180e009a0a8c0b501cf439c20d80e680930124001805f01df1ec4447841b02d103a632d87a481c703bc5b140498006002c0c2805f0212000400880ad2b0e3e1407186210e3621c40b8888d111e1a3c346841b0306459404481390846054417583e3159a2cc45598afb123224cc024834d035a03a20c2c00110e2000c02f81090002004405695871f0a038c38d81710006145c92584e90212060c8b293050272)) (q (ReplayFast.packedGroup 6 0x457c04285191df902160018001005201440f483ef00b9017e0018001005201440f483b100ba08bc88183ef0ad60ddcade80fd00aa02542b082ee80bb0004014805103d2005443a809280a3000c00083b100be3aa4084802900a221bc00a812904da021402e80b4810b2c6c039c759162d0176000802910de2c849c3801516362c5c45687b315d2052c4cf946d00ba2c4a02fc02900a24e1c00a90c880a321d40018029002a0424028822f22062a3c1bb80d30e2e13a4986855b16264b3c317869d0c2219f2028c0150052024a025c8751d1500a6025800100be3a2c43a8028806f1d3493340298006017c01b8001009602141d8805122f600540398e8b0052031c622808f0166030a064cabf078a2a92061c003091a492c0c99164810b000454f83c51571017e01b804b002a00040428a0d2b9a037c04580af188a017a057cf81157d022e57a83bb158d021643a8015010a0c9402880590ba21a84059408590ea014402c8037002a021459f80e7016502160288059006e005400083b1010a3114059808f019102160288059006e04a400a8a0916722104059405980060484246405180960054000805900a101ce55683c5158d01660018015009600dc000812900b22834ae680df002e022c1dd8aed13d22bd402fd0cf00bb08544ae405990ea00dc02580150002173c24888e1188a183c02c832516ba2b345aa8b6320d20b7c61886df1f921ecc13b8bf509de20c202cc60f00b209c4042832680b341a402f40378006012c00a8001076200dc7458e8d00b2123428b903902e101660258001006e0054028ce8b018e21d40149383078a05d201bc04b00020ec401b8e2b0006079c057404b802a0004136805100b201740258a2301b202b403985a7001a4c5c06187b31a461d642a2888f0d261a442118da71b1a27340e1882b106226543f885f68187002c2d380ad01b222ec98b87b31a46223c3498691076a13e407480c28097000c02e805900a209b400a8129184a003445d80b526160c941f3845704e20d3c1a582fb0a8622b4ac986a10d562e24603822d0dd2263447c804b0b2d02d60058015000222ec081808b16aa4dec59f8b31037a2d8ca3187b31a3a2262045c00b188a022c8308d8d016a4404834832b0386258c0df83c6816b002c0478d8d20c222ec2918b23166a1ecc447842503c2294c418408b91762cac5a78b3909f252e4531906918f10176001805900a2005400086210d06042451180d9262e01cc2d387b30eb2348c4478425084644bc04788d10b42026202cc87500a309b400a800100b2022c02e80b50912014406d8a2301de02b4260807320d241e42d387850fd602ac88089e91156070c4e688f1105d01ce039800080a3005402840db8252005402c808b00ba02d4244826d188a036c5ae8b0f15f64dec59f8b3116c6518ca1f8d1d13ce41840e1811502cd036e00a8c4501b603d45ab8b3715e604164f38d8d1b72433c36840f5802a122406d907901ea1eb4773810481eb2cac42892cd0fea462c0ff40db802a2c1c5848ae715fe1fac36b405d8116016413680150b9e124402e805180a20c92051c00b09162d5c5a6910109f21ecc44c408d8b3e2cc2045c059002a0004084808a80b3000c136801507160164046832726160c941a5810507de0bea046c003011a01642b5924b002a0544059408d80b200540b6405984da00542e7848b00b212445bc860f00ba0c9c1928271010b1b7c06d405d8016183c245946300be2d745aa8b6318621b7c02e883f0a3e282a02fc48b16f2564c10a895d16ae017c5a740598006000400a848b07623a3404c8077059603d400180150916026400083b11d1a01dc16586bb0b9e023402a8a950ff22de42d0845300b22d745aa8b3116c602148d590610fde1fb410b815c80b3000c00a848b013200041d88e8d00ee0b2c35d85cf011a015454a87f916f2167c04280a300b1021600180990b2a19f414b80850d864a5a046c0030016122c1c5826d025230949fe83c70922258c62280d7011a03d619385bf0b9213f206bcb5d16aa2cc416f8b62811b564c10a808d12ba41e45ab40718006025c038408b821e022a05ac0030f12544a045c4b3077a114a044c58320710146193845701e5005600180010116035c00a9387164210340f4886f0212014491f83b1011222b434e816b0f6223f444780f714dd0146001916b11fa0142045c00301ae00040458e8b002e14140f388df1c56573406f81290762022405a408b8006035c00a800107621ddc19e88df01e2036407a80550236217c43088090116025c0ef86691f1d03d62c38df1002503c600188df067a1ddc612850528fa28ec92586091cb220240e784b881d30ef457540e1a5ca000a06fc25b07760f9a06cc3e7077a0d4206bc8750029001eac280068113005438d881d188a210406b402984b60f141a84015800600040148015081a022463d82628113235c00140158052000400a9539164204244378b191392000458c8f65188a54e404481290716207457e8b13157641e410a88410c1e518c046852b1066253c4958127162214b4a1f8d1d12c227840d881c304ea0d5421181970e59022658c8c451eca2bf458b8b1314c641e410a8e3328c6046200ac02910de000c014801516322c8406c8747011103660018c7b188a2bf458b8b1314c603c200ac0030052) (q (ReplayFast.packedGroup 6 0x3a6005893881cf456400140e5a2b6000a070d1570005037e746800281b7376c00140d99ab2000a06bcc150005032e1e58002818f110c00140c581fa000a061c0fb0005030607b8002816f2e2c00140b58712000a057c383000502b600580e4815710e400140a3885e000a047c231000502361148002811708bc00140898442000a042c3d9000502061ef800280ff0f6c0014075800e21bc084881d00be011e023806d800e15b202fc0410001017655f87611669011e003804680af005c0164051800e2c4a023c1291626184402f4045800e21ba020c003092e002411b8595072900b600080150053000c24b8028802b000424b8015082e510c209845b186e1264455868503961fa401640178002125c0fe8016805b16743d180e1094500a6162909922b21f2c0d54017802a000424b841308b6121445680190d3a011a00ac003000201348ac40078006000421783db000e54dc12e94dd070601d407680150e66051c60c8477003a43940ed80830985005600183db000210bc003838329ba54dc12e80ed002e0c9400a81e7005900560018017064a000400383db2a6e10bc1c1825d01da14343ed80c11a920c3400a401780060f6c000842f000e0e0c06994dd2a6e09740768853002e00a40f390d9167e00b60018075000210bc1c09039229a387c92f87e91af100a600183db000210bc003838304ba03b40f38b6706ce0c4408f8018802f000c00383db000254dc217838304ba03b428687db03ce237c30494451036162c2e240158006001c000842f01820f6ca9b838304ba03b428687db1a92000c12e83db085e0e0ca9b80ed0a1a16443bf84e6800f000c0008853000e00b400d8015081e096c138834b069e0c940148611175e005c1f382fb0ab222149a7875b075500a6001800110a6001c016801b002a0d3c138825b11c20f6c2178baf002e0bec2ac802917de3cfa014c2fb06960d3c3ad840f005226b42a1934e80531ed42fa8cf7061d006e00183db085e1ccc60c847721ca31440418389098603dc0ed801a802b000c003802d0002214c0948baf002e00540d48041001627e455f8b3f166a02bc29d40158016000c0168001175e001c470885307ee011401f801516aa2d3c8808029112222343d8893900fe065481b879e8053002c001800110a6001c0168baf008a1a4c00a8af1002e2d545a78c0722022b0c1dd8b2711c200fc0f383db085e0fdc0758051111e25e4164902300f21fa42ca8bd90051014600187b10f7601fc5a68895155e11a4aab40158006001c01688e100022ebc00b8853008a00fc00a8050807f052c504401591c20054349800b297213e400083f700ae1ecc4478f2b007e0ed202bc003001652e400083f7158e2bd402b8b5700fe1ec4447803f1e55015e27c82450dbe3eb46d790ff0a4e23ca028c8e1166227d45758b2b1a461ecc88086932b1e1572022c8e113f22cfc59a80af16722bb469187b3111e002c062402d800600042178057000600044298289184a014417d8559000e0d2c138840f11760f6c2178325008a18444428567269e034c1c4820909a63cac01687b7075501160018c2505f609c402283270b7e46aa028c003000210bc028805788ee232c33840518006001c612800110a60a24094805103520106344861100020fdc691862b14022c9c27a8041009d01460018c25000e000442981e711760a241368129008a02345bc860f01ae30bca31918b1a3a028c29680510966119c0f680ab036d0146001842f07c208da022c003085e139403f40159122223416d800107ee1ef427c80ca800f000c00083db085e00540a38045064a014471585a9000e01ba028c00300022ebc00b40458006000400a814710a60f6c21780451c56079c46f85a9098e116c03789df022d01160018001002a0f6c217801708e2016c7048029846a0e0200ac00300020f6c2178a3a8003000400a8045005221cc0f4402980020114014804510de000c02886db045e015c00180150e661a2400083b11122106c147838880af0114589402980521032028c04510de01740848045002a05843994045802a0114000805110e63a2a028c045002a000402b8051008a005439980010762042401480af0c221a2446581e700ba18ac44884e9083602041d3871680bf18ac015884080a3011400a800100a2015e43980de80a3011400a87330002042443980af0d1201740458d232281011600180150e6600040148051008a036405686110d12015c117862b09d2395202bc001008a00a498b80150e66036402880ad0d12348c01785a6808b014400a804500ae003400181e7119608bc61285b70e2e01b4986812b27324d8ca764057808a0034001805d184a00540148051008a08bc09487330352015c02f84e901121c5a02fc61700be442c6228aed038a2cda02fcce31645011601480150e660114985827107ce0d346b98871064d011600a8871000630940288029002a1ccc00083b1016e185c022919b0acd0146087801510e200a4000805d0916042407780d90b4e4c5c36f87b3000203641d8805080bb00bc00a40518006223c2c486fe805321cc00ac015000200a4028805e802b00a402e8b13002a2c6c4378b211632341c62286ab0d52257457e405f90ea103202ec00100520144084953880a3000c0148001076201440f4805f00ba440c2b58455034a) (ReplayFast.packedGroup 6 0xfa404a8b0a80d321d43d880ad05aa048c0be80098ee6002461b8595025901360038b2115423834574402980520134035805e805b076443a802c809b000400887ff187e00a4003804d10ea0fd4034800707ea00043d38bc7030a08d404a859301c900963ff8655004a17ec332404d80be004440e871b05fe0762014c0110052207438d8001008200ac17f8b3e8053000405180110ffe30fc00b87cb11fa04ac06281ab023a382433284a70345005e61f8189178e0c440d580c50bd1004601480170e66004401e8f7d0056461a01ec001000e0076051815708ee040402d8e090355004600b873300222de400e803d111a223c346868f162e00041fb804c80af21cc07d404d95762c647e48116807b007458b801d00524df200ec0110052000400b87330146055c23b80451c12016c0d58341018a0254553801c805300bc00bc0290002004400b8092805300a401e800700020fdc0158aa5167e2cd403d8b37293229ac706820c807b00f408e8000807b015c590402980020044014803d009901a63e5812a809b013424b80e7082e104c62880fb0746044a014c0110002005e3ab801581460bf4628816080230054399802b002200545898001051200ac399401580d2024c0348001007a00a400a8069002e2c82035c02b1625005600a8b2080d300040228011051208dc015c68900562232023c0d7067a206c0f288fd013d011623982c3030d00ae308868900020fdc448862b05b600ac2d9804e8023011c022801104da2c5ca6b8733111a1a3c34686ff107e04840f88eb4808f01140498045007a017a022c0010132028c04281970046071428580df0b26139c01087570e66055c00e809d26a21502010c001010a037c0ad80a3000e11c493f803113e60a0c26284c30d9e0082008c0110f66011458b87330c2e000400380a3010a065c04c815708ee008c4398187038a02a4053958a808b1ecc5a6881d0002557c9ae8d070d3a08dc393808904a10046008802f16361ccc30b80070002021409780df10e60b2c9d94023825e06aa008c00700020fdc008802300d6557a011c011004600f60038b2115423834003800107ee2c845508b1716321f04535820c80470cf401e875680231ec4000805f1636028c0428197013204bc0d581c5039a45343b9850b1cf1001e02280750252008c00887430212011c0038119035222343b38c16800f004400380ec8023008c00380471efa011c00380c30cb2190444784e9083606dc008810c80a3002c55f4047821204f43dc8023000e00041fb856d162605d4448402380ea000402380230e86238446780510f62223c20d80692071014638787110a26023c073806900f1008e000800700462234084888f083601a409e8c45162644040cc805107ee045c16480d100f101a60bb80c103c6069a011c0070e662c84003810900d204f458987bb188a518c011813080a3001c399813d00a2001c98f40519642014409e804702123114003860f2316440444790d32b2600041fb8b171576045c3ad8323204620c43f984b0808f011c0038081034a01b4076c073027901b603480470102069413681090e66001c076813d00a22c84622860f000e462c880888f21a6564c00083f7162e2ba408b81cb180e0b4c27c82b680a30424028406990ea011e0038155162601a40238cdc80d3001c3998b2100ea05540b5800700da04f455d8069036a3ca4811416b800206b40aa8047032a07420aac001018619640aa80110c82145c07341558cb2030c0348047000e1904274888f083606dc086c20904dd01b60238109032a0744023810c80d301d40aa848a808f0644622816b0c2e011c03687b90f762244034800703222c4a0b5c191000e03b40b58733027a1eec55d8b21036b31140038075259e06d4a3186ab0c1e008c60441b5988a2bb459b8fb9146d05ae0c8816b10e6001c5908047000e12b20b5c00102d606b606881be832303b40b580751f8a1b1c0ae87c281db05ac3d8800101020644076416b800e01d49924155891206b401b410d9be206d201bc03702a903b604581ad02d603b4086419580da223209ec075000e2c6a056c7b1027901a6094862d032a01a4175899112322ccc05640ed8e2e4c34286915d01d9074603a80070e66211a005c00b0a75073e005837e80070f3400141cb80160ed20c4c189000507262b58002838b102400141c38cba000a0e0c73f000506fe4d78002837b26a400141b7952e000a0dad4dd000506ce252800283631fe400141af83a6000a0d6ca8f0005046e08d80028357117400141a59d52000a0d0ca8d0005067e5d78002833b1414001419b80160f720cbc3a90005064e8b9800283231b6c001418f8882000a0c5c48d0005061e8728002830b23240014183a2ca000a0bdcd8b000505d6005818a82db0fbc001403b8076000a0b5d537000505a673a800282cf16a4001415b82b6000a0b0d2c7000505762b7800282b34a0c00141579832000a0a8cfbf000505369448002812b025400140ed81da000a0a5c5710005051e7c58002812f025c001413baada000a04cc099000504be21b8002825b4c54001412b8cf6000a090c00b1415047e881800282334adc0014117801625e208acefd0005043670d80028207214c00140fda3d6000a07dc83b000503de964800281eb492c00140efa2f6000a075d20b0005)))) (q (q (ReplayFast.packedGroup 6 0x1c004805d002a54e4010401580060014004805d000e238443b80471d160082004c003000a2384340800b000e014c000802500bd000e00188710015000e00580070002005406d8003011604ec06c85c301ce03f4069801902020144004402381b21424000808b001604ec06c85c301fa069400287430b8e056200cc0010116002c09d80d90b8603f4003907700aa070a00ac015000a006450f807b00463374344903d0dea2c5a011c007001621d40008089012d00660058015000a22ec43a80070032008c03980e28047000400580890132008c28880950b264ad200cc0010016022400a8005117621d4003826102fe0254a7f8e770e4d00560178015006201b40054015806200b4005c00500160c9c3a680490695002e00a8005001600bc01b400b802a1ccc00580050116012401e801913a500f6005800101b600f2024c02f002900663088689000a1d0c0008de3179203f200ac015000a00dc00580050e86052c3ab4015802a002c002804b0292003e0028743000e00040ae87c71ba6012485e8711067e039c03c808d001e05cc0b48019082612141fa404b8282002a021c0c5030100f600580050e86001c0008151015603140e0814b031a00da00ac015001500860038f85000a00040208689108240f48738cdd004216cc37a8a5e8017002c002921d091600c60148000801702fc002c00510e200c44378031007a0c9c2078001000a002c0ab80db008e096c1f385b70c0a1202018c03d00620014399800b000e010c02581c101a6014686c8b12809700c4002803d0e66106c8738b12808721cc002403d806200140058007000200bc01e88730382031404d8151207201e404782bd00ce0bc414d8056807b039c055809a8063002c00080db000a11dc0c380310106028c02288cb189900c60178005800a21bc003800506a200c41f383251c1a01d201ac04f000100c643a8005006221ba008c875009d001600880050762002c00380352a7207a401e83ff0016047c003811502da19a44d3403d8016001c0a09538806b001c00080db008e3a2a008c0050762002c0038011034a012a008c0050762002c0038001002254e40f4808b0392039420d851718b90046002800b000e000406d80111d15001601a8b210086002c01e8035000e2acc0008f8507ee21d402780e3080e001459f90e719ba00840744005800e2acc000887515f6044430b8fd1009e0034566907700a22cc422d88e902a62efc120800514a9010e01e803500862c8201ac00b007a00d4036804d800e000443a804d07ea019c06880e70141013643a813b0fa240e407381770013510c0044035801600f400080071f0a0fdc43a804f0086038c2038077009a001c01a4077807a010c005800110ea013c028845b13bd0146051816f0146104405b80a71c1200340b887a70a1e05e476a40438002010c005404f801a1eac3b587c70ffe081480182d50f4e1d045d38b7d07f900f601e8756809b439c66e82db009d00f6005804d1642002c026838b007a000458c8b1b1e52302c9ae90cf1152116c0dd8238809b000406d8010807b1d5c0288031103a002c026803d024d019e03b808f01c901460188b1300161f1c0188d5b009b000459082cf0081011e00080a3000e29840c1403f892e49fc3ab403d800e3e1400083f70d1218448738841111a40f492285b301d100c600580158002036c3ab801180020114051800702c2032c238927f040200c41d7400b8016004400a803d10dd0086308844c802b002c43780150002002c192800706a200fc0344015802a002c13883270dbe0c94008834f081e00041fb834b0ba216fc07987290376174c6218a6b0722292200ac00100160c94008800706a2237c0208015004100a646f80450146021402340158002028c0148471035d0046005886f002221c4005832500220054003803f06a1004600a80010146002c13883270dbe004423b887307ce185c05c82fb00b6382407f40118016005400883250d42174200ac00b002200042248733000209c419385bf0dbe013412d8015231a0f9a026c0a300ce2d9c0cb817f06ce011400c4011800e002c1a8802f064a017c008803f90ea008670683e68023002c437800b0022000400a83e7000e017c01783251c1a0d42008c02f00421d5a005c00b10e2004200bcc3f002e06ac06288fc8057068c3324029800e000493f82fd0196040462880b4801701340148007001600fc040802b01922cfc59a80511671020602680070022002c014807501020fd400380930002001c33f87730cfa0404091859501d60bb2040c87500210136040801110ea013400080110112002c003808110ea025e39380938d3a2f82044c0890b7902060058001051201ee0158075800201a602282368017188401480110e36001c00083f700d201d403d88751d16002c4468acd142a2acc5b1868f0d1a185c447889f2b56045c16b85dd207d002e01480110e36001c01f80e300160aa4554400b800e3a2c00581cf156d01ee01480110e36001c00083f72abe04e43d98aa9246e383488f87f3041901d60348001002201ac036c875009901ae0518085032e026404b80230362071431a85931c3e1ce427340698002004443a806900d6223c20d84490002001c1fa80fb18a23ddc0e387af0b2a04aa035c01110ea00040038b67046e3b5409282c3037a) (ReplayFast.packedGroup 5 0x5ec83b810b0316016407b800f026e014c384818f0d821b142be400f81ea032c0c1818b00b203dc06780ef09be16740a6400b800e0004400400780020b04005800f000e013c158400f80020b04000835f00060004007879b00221a24009815f2079004e00080110d42002c403800f002a1e6a008c0010582000439982ad001600443c9801300aa005c40f80410002201c1dc90fd0c49005e46f800f000e1ddc19e811b10be018440440139112001a008c8df001e001c03f80f1007238ac0378167018e03d430484b90d660332007c00105820004003800f0ed6010c50980f510e20ab40c18807017602c401380d4801f00bc00082c1001e001c46f80110ffe00ac00b4011800e1124007c001001e207c31282ad00221e4c005940f100d003e000800f05810046000819d0581003e0b28006801721d4003c02f000d0026000880721ea1892003c0010d7e002c003800f00020ab4004800100061e6c3448781200613a481e400f8002002c3e38d5b000e0ab435f800980020992003c0010582001c051803e800f00041608001001e1fa40038625055a00243eb400f800e002c3e387a70eae1654065806300b203ba005c0010582000415686bf0016003c014801100021a843cd8cfb0f3a237c0098807002b00e482687928027028c0658471033e0bf493f84c5098e314408081b280230004005800f00520ab430b86a100221d5a007c00100161afc1568625001e1e6c009881f0d4233ec3ce803900020ab435086bf0d6e1d2c3cd86110f26259400a864b0a6250bc6cd905514a1005600086bf055a1a8435b89650c221b7c3fa87f710d20d4c5288d9a80270004005800f0f36237c35f82ad010a0cf43508cfb002602943ce40138002184405e400f8002002c35f86b70dbe0ab430b86a1001e0b9c008c0010d7e0674029801f0bfd003e000800b055a1a8430b819d02860cf404288df034211ec06f80cc80170104000800b000e1e6c35f86b70dbe183c173400b800e002606580870342058c46f8061020e0332003c04101221d5a002c001101d000e1e48001800a002c0018001069613443b3876504b6008c17d4001800621bc00580010022000c000800b0146001420f82710ebe004c17d4003800a1d0c004800f000e1ccc00140078d1204d444640038006002c02680088007001c001800b10ea3a2c007800107ee3e1407c8074801f003c00c800306160012007c00f0006001c00a8e8b004a207401040258032000c0a28004801f0054004800300160004027800e80330024001800b000a1d0c003800120ee233c509804301ce02bc00a803507e9005643a800a8013000c002887711c2)) (q (ReplayFast.packedGroup 4 0x3c06e80070002004c03582c08027001c0008625001e01f4156401190ea001a007c001055a000416080690002001c43a88070c4a01c45c4800b00021e6c3f8800b000600146dc895c8013002c001800700021ec43d9813b0d6d001e00082c1000e000400787330d7e00444038013002a185c004879d0d8e35340ae879300fe0384465810903ce00ec01387d1037100260008007103e232c00b87930012028c23b804500b600ca004c001100e04441dc82450011005e465807f03ce005c2a880f4802f001c1d38112802b000435f8011100e004c40f8245001e005400b87930772044400e8008802f001c000800f0e661afc00880130d6e1b7c30b801b05cd005600087330c2e201c40f8245002a04243cb40158002201c32a9351028e064c03c879307720444004847700b5004e00780130002000c087879b0e661a24045808519e6044a009c00b0006000435f86b70022201c00787330c2e004c3ce8d830a5a1e6c0848cc90f25004e005800300021ecc399814f01b90046439800f801600040088757000e00040058459001e004c36382ad0d7e032c0708d070d3a1c9c33f867d027e04ca009c00b0002001c22c80db055a1f8c003800108b2022c06d80b301ed003e000800b001e004635f935d0559003e003800108b21d5c003806501ea) (q (ReplayFast.packedGroup 2 0x34350861700121e6c344819a801300040068011100e002c004400d80d2002600388710011002e08180d480130004004879b0c4a0ab4008880700060014082800a8013001c0008625055a21d42ef80070002002443a880708c2207c08494130f25002600388710002001c004800d0581002600080030012) (ReplayFast.packedGroup 0 0x710e2000415682c1000a000c0008011100e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471313 : (runProg 6 (evenMask 217) (s2471313,get4 s2471313 0) p2471313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h58 h59 h61 h64 h107 h110 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u117 Z2834 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3925,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1451 u61 61) u157 157),Z2043⟩,⟨⟨(R u7 Z292 7),Z3095,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z977 u148 148),Z4001,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1570,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z469,Z3375,Z469,Z469⟩,⟨(R u7 Z1127 7),Z4079,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1717,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3639,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1317 u89 89) u122 122),Z1854,Z2685⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3943,Z873,Z873⟩,Z1488,Z2117⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,(R Z4019 u32 32),Z998,Z998⟩,Z1616,(R u43 Z2394 43)⟩,⟨⟨(R Z522 u107 107),Z3425,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1170,(R Z4101 u32 32),Z1170,Z1170⟩,Z1745,Z2606⟩,⟨⟨(R u70 Z670 70),Z3746,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1348 u59 59) u155 155),Z1905,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2893,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3961,Z903,Z903⟩,Z1518,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u1 Z382 1),(R u112 Z3293 112),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1043 117),Z4039,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1633,(R u112 Z2467 112)⟩,⟨⟨Z565,Z3501,Z565,Z565⟩,⟨Z1212,Z4133,Z1212,Z1212⟩,(R Z1797 u107 107),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1390,(R u70 Z1947 70),(R Z2775 u53 53)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2911,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z939,Z3981,Z939,Z939⟩,Z1547,(R u112 Z2266 112)⟩,⟨⟨Z437,Z3312,Z437,Z437⟩,⟨(R u70 Z1091 70),Z4060,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R u57 Z2496 57)⟩,⟨⟨Z593,Z3585,Z593,Z593⟩,⟨Z1274,Z4163,Z1274,Z1274⟩,Z1835,Z2662⟩,⟨⟨Z777,Z3905,Z777,Z777⟩,Z1416,(R u71 Z1994 71),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2838,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3931,Z845,Z845⟩,Z1456,(R u112 Z2051 112)⟩,⟨⟨(R u7 Z296 7),Z3158,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z4007,Z982,Z982⟩,Z1575,Z2335⟩,⟨⟨Z477,Z3382,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4086,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1722,Z2580⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1321 u122 122),(R (R Z1878 u5 5) u53 53),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2880 u64 64) u184 184),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3947,Z880,Z880⟩,Z1500,Z2135⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z4025,Z1002,Z1002⟩,Z1621,(R u43 Z2399 43)⟩,⟨⟨Z527,Z3445,Z527,Z527⟩,⟨(R Z1189 u32 32),Z4107,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u43 Z1751 43),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,Z1365,(R u6 Z1915 6),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z161,Z2898,Z161,Z161⟩,⟨Z916,Z3967,Z916,Z916⟩,Z1523,(R u43 Z2188 43)⟩,⟨⟨(R Z391 u137 137),Z3299,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,Z1637,(R u112 Z2471 112)⟩,⟨⟨Z569,Z3519,Z569,Z569⟩,⟨(R u57 Z1225 57),Z4138,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1803,Z2650⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1400 u32 32),(R u7 Z1965 7),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3985,Z949,Z949⟩,Z1553,(R Z2273 u107 107)⟩,⟨⟨Z446,Z3320,Z446,Z446⟩,⟨(R u70 Z1099 70),(R Z4064 u32 32),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,(R Z2511 u53 53)⟩,⟨⟨(R Z602 u5 5),Z3602,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1281,Z4167,Z1281,Z1281⟩,Z1839,Z2667⟩,⟨⟨Z786,Z3909,Z786,Z786⟩,Z1420,(R u71 Z2002 71),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2843 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3935,Z856,Z856⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2070 57)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z988,Z4011,Z988,Z988⟩,Z1581,Z2346⟩,⟨⟨(R u43 Z484 43),Z3388,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u71 Z1148 71),(R Z4090 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1730,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1333,Z1883,Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2885 u64 64) u184 184),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3951,Z889,Z889⟩,Z1509,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4030,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1625,(R u112 Z2411 112)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3471,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,⟨Z1194,Z4112,Z1194,Z1194⟩,(R u43 Z1763 43),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3774,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1375,(R u6 Z1923 6),Z2753⟩⟩,⟨⟨⟨Z187,Z2902,Z187,Z187⟩,⟨Z925,Z3973,Z925,Z925⟩,Z1529,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3303,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R u112 Z2481 112)⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,⟨(R u57 Z1232 57),Z4150,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1823 u44 44) u164 164),Z2654⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,Z1406,(R u7 Z1974 7),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u123 (R u121 Z3036 121) 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z954,(R Z3989 u32 32),Z954,Z954⟩,Z1561,Z2289⟩,⟨⟨Z453,Z3327,Z453,Z453⟩,⟨Z1105,Z4070,Z1105,Z1105⟩,Z1699,Z2548⟩,⟨⟨Z610,Z3609,Z610,Z610⟩,(R (R Z1293 u58 58) u154 154),Z1844,Z2677⟩,⟨⟨(R u1 Z800 1),(R Z3913 u32 32),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1424,Z2011,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2847 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3939,Z866,Z866⟩,(R (R Z1480 u89 89) u125 125),(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z994,Z4015,Z994,Z994⟩,Z1585,(R Z2353 u48 48)⟩,⟨⟨Z501,Z3415,Z501,Z501⟩,⟨(R u71 Z1155 71),(R Z4096 u32 32),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1741,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3696,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1344 u59 59) u155 155),(R u117 Z1890 117),Z2697⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2889,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3955,Z897,Z897⟩,Z1513,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u1 Z373 1),(R u123 Z3255 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4034,Z1035,Z1035⟩,Z1629,Z2422⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3489,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1202,Z4119,Z1202,Z1202⟩,Z1778,(R u123 Z2637 123)⟩,⟨⟨(R u7 Z704 7),Z3816,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1383,(R u70 Z1935 70),Z2767⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2907,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3977,Z931,Z931⟩,Z1533,(R u112 Z2262 112)⟩,⟨⟨Z428,(R u112 Z3307 112),Z428,Z428⟩,⟨(R u6 Z1076 6),Z4054,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨Z580,Z3553,Z580,Z580⟩,⟨Z1269,Z4155,Z1269,Z1269⟩,Z1829,Z2658⟩,⟨⟨(R u112 Z769 112),Z3901,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1412,(R Z1979 u167 167),Z2790⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3052,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z963,Z3993,Z963,Z963⟩,Z1565,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z460,Z3353,Z460,Z460⟩,⟨(R u7 Z1118 7),Z4075,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,Z2557⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,Z1307,Z1849,Z2681⟩,⟨⟨(R u1 Z808 1),Z3917,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1431,(R Z2035 u48 48),(R Z2829 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u117 Z2835 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1452 u61 61) u157 157),(R u112 Z2045 112)⟩,⟨⟨(R u7 Z293 7),Z3096,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z978,Z4002,Z978,Z978⟩,Z1571,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z471,Z3376,Z471,Z471⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1718,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1318 u89 89) u122 122),Z1863,Z2686⟩⟩,⟨⟨⟨Z35,Z2863,Z35,Z35⟩,⟨Z875,Z3944,Z875,Z875⟩,Z1490,Z2122⟩,⟨⟨Z315,(R (R Z3210 u110 110) u122 122),Z315,Z315⟩,⟨Z999,Z4020,Z999,Z999⟩,Z1617,(R u43 Z2395 43)⟩,⟨⟨(R Z524 u107 107),Z3427,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1176,Z4102,Z1176,Z1176⟩,Z1746,Z2607⟩,⟨⟨(R u70 Z673 70),Z3749,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u123 Z1355 123),(R u6 Z1909 6),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3962,Z905,Z905⟩,Z1519,(R u43 Z2181 43)⟩,⟨⟨(R u1 Z383 1),Z3294,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1045 117),Z4041,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1634,(R u112 Z2468 112)⟩,⟨⟨Z566,Z3505,Z566,Z566⟩,⟨Z1213,Z4134,Z1213,Z1213⟩,(R Z1798 u107 107),Z2647⟩,⟨⟨(R u71 Z721 71),Z3824,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1391,(R u70 Z1950 70),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2926 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z3982,Z945,Z945⟩,Z1549,(R u112 Z2267 112)⟩,⟨⟨Z440,Z3317,Z440,Z440⟩,⟨(R u70 Z1093 70),Z4061,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R u57 Z2497 57)⟩,⟨⟨Z596,Z3586,Z596,Z596⟩,⟨Z1275,Z4164,Z1275,Z1275⟩,Z1836,Z2663⟩,⟨⟨(R u112 Z778 112),Z3906,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1417,(R u71 Z1997 71),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2839,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3932,Z847,Z847⟩,Z1457,(R u112 Z2054 112)⟩,⟨⟨(R u7 Z297 7),Z3178,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z983,Z4008,Z983,Z983⟩,Z1576,Z2336⟩,⟨⟨(R u43 Z478 43),Z3384,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2583⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1322,Z1879,Z2690⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2881 u64 64) u184 184),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3948,Z882,Z882⟩,(R Z1502 u32 32),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z4026,Z1003,Z1003⟩,Z1622,(R u43 Z2401 43)⟩,⟨⟨Z529,Z3446,Z529,Z529⟩,⟨Z1190,Z4109,Z1190,Z1190⟩,Z1752,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3767,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u123 Z1367 123),(R u6 Z1918 6),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨Z162,Z2899,Z162,Z162⟩,⟨Z919,Z3968,Z919,Z919⟩,Z1525,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z396 65),(R u112 Z3300 112),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4046,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R u112 Z2478 112)⟩,⟨⟨Z570,Z3521,Z570,Z570⟩,⟨(R u57 Z1226 57),Z4139,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1812,Z2651⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1402,(R u7 Z1967 7),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 (R u121 Z3026 121) 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3986,Z950,Z950⟩,(R Z1555 u32 32),Z2276⟩,⟨⟨Z448,Z3321,Z448,Z448⟩,⟨(R u70 Z1100 70),Z4065,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1695,Z2541⟩,⟨⟨(R Z604 u5 5),Z3603,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1286,Z1841,Z2674⟩,⟨⟨Z792,Z3910,Z792,Z792⟩,Z1421,(R u71 Z2003 71),Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2844 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3936,Z858,Z858⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2072 57)⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z4012,Z990,Z990⟩,Z1582,Z2348⟩,⟨⟨(R u43 Z490 43),Z3390,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1150 71),(R Z4091 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1731,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z648 6),Z3689,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1334,(R u117 Z1884 117),Z2694⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2886,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3952,Z892,Z892⟩,Z1510,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 Z3242 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4031,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1626,(R u112 Z2412 112)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3472,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1196,Z4114,Z1196,Z1196⟩,Z1769,(R u123 Z2625 123)⟩,⟨⟨(R u7 Z700 7),Z3810,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1377,(R u6 Z1924 6),Z2764⟩⟩,⟨⟨⟨Z188,Z2903,Z188,Z188⟩,⟨Z926,Z3974,Z926,Z926⟩,Z1530,(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨Z421,(R u112 Z3304 112),Z421,Z421⟩,⟨(R u6 Z1071 6),(R Z4050 u32 32),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R u112 (R Z2482 u110 110) 112)⟩,⟨⟨Z577,Z3546,Z577,Z577⟩,⟨(R u57 Z1234 57),Z4151,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z1824 u44 44) u164 164),Z2655⟩,⟨⟨Z739,Z3898,Z739,Z739⟩,Z1407,(R u7 Z1976 7),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 (R u121 Z3038 121) 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z957,(R Z3990 u32 32),Z957,Z957⟩,Z1562,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z454,Z3328,Z454,Z454⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,Z1701,Z2551⟩,⟨⟨Z612,Z3610,Z612,Z612⟩,(R (R Z1294 u58 58) u154 154),Z1846,Z2678⟩,⟨⟨(R u1 Z802 1),(R Z3914 u32 32),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1425,Z2017,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2857,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3940,Z868,Z868⟩,Z1481,(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨(R u71 Z311 71),(R (R Z3206 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z4016,Z995,Z995⟩,Z1586,(R Z2355 u48 48)⟩,⟨⟨Z503,Z3417,Z503,Z503⟩,⟨(R u71 Z1156 71),(R Z4098 u32 32),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1742,Z2594⟩,⟨⟨(R u70 Z661 70),Z3742,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1345 u59 59) u155 155),(R u117 Z1892 117),Z2698⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2890,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3956,Z898,Z898⟩,Z1514,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u1 Z376 1),(R u123 Z3256 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u117 Z1037 117),(R Z4035 u32 32),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1630,Z2424⟩,⟨⟨Z554,Z3491,Z554,Z554⟩,⟨Z1204,Z4120,Z1204,Z1204⟩,Z1784,(R u123 Z2638 123)⟩,⟨⟨(R u7 Z706 7),Z3817,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1384,(R u70 Z1938 70),Z2768⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2908,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,Z3978,Z933,Z933⟩,Z1534,Z2263⟩,⟨⟨Z431,Z3308,Z431,Z431⟩,⟨(R u6 Z1077 6),Z4056,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),(R u112 Z2486 112)⟩,⟨⟨Z586,Z3560,Z586,Z586⟩,⟨Z1270,Z4156,Z1270,Z1270⟩,Z1830,Z2659⟩,⟨⟨Z771,Z3902,Z771,Z771⟩,Z1413,(R u71 Z1988 71),Z2791⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u123 Z3083 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z973 u148 148),Z3994,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1566,Z2317⟩,⟨⟨Z463,Z3359,Z463,Z463⟩,⟨(R u7 Z1120 7),Z4076,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,Z2560⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,Z1309,Z1850,Z2682⟩,⟨⟨(R u1 Z809 1),Z3918,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1434,Z2038,(R Z2830 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u117 Z2836 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1453 u61 61) u157 157),(R u112 Z2048 112)⟩,⟨⟨(R u7 Z294 7),Z3098,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z979,Z4003,Z979,Z979⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z472,Z3378,Z472,Z472⟩,⟨(R u7 Z1130 7),Z4083,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z632 u69 69),Z3644,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z1875 u5 5) u53 53),Z2687⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2869,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3945,Z876,Z876⟩,Z1491,Z2124⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3211,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z4021,Z1000,Z1000⟩,Z1619,Z2396⟩,⟨⟨(R Z525 u107 107),Z3441,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1184 u32 32),Z4104,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u43 Z1748 43),Z2610⟩,⟨⟨(R u70 Z676 70),Z3750,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u123 Z1357 123),(R u6 Z1912 6),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3965,Z907,Z907⟩,Z1520,(R u43 Z2183 43)⟩,⟨⟨(R u1 Z385 1),Z3297,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1048 117),Z4042,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1635,(R u112 Z2469 112)⟩,⟨⟨Z567,Z3506,Z567,Z567⟩,⟨(R u57 Z1220 57),Z4136,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1799,Z2648⟩,⟨⟨(R u71 Z723 71),Z3825,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R Z1952 u110 110),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2927 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3983,Z947,Z947⟩,Z1550,(R u112 Z2268 112)⟩,⟨⟨Z442,Z3318,Z442,Z442⟩,⟨(R u70 Z1095 70),Z4062,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨Z599,Z3598,Z599,Z599⟩,⟨Z1277,Z4165,Z1277,Z1277⟩,Z1837,Z2664⟩,⟨⟨(R u112 Z781 112),Z3907,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1418,(R u71 Z1999 71),Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3933,Z849,Z849⟩,Z1462,Z2060⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z4009,Z984,Z984⟩,Z1578,Z2337⟩,⟨⟨Z480,Z3385,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4088,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,Z2586⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1327,Z1880,Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2883 u64 64) u184 184),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3949,Z884,Z884⟩,(R Z1505 u32 32),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z4028,Z1004,Z1004⟩,Z1623,(R Z2406 u48 48)⟩,⟨⟨Z530,Z3469,Z530,Z530⟩,⟨Z1191,Z4110,Z1191,Z1191⟩,(R u43 Z1754 43),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3769,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u123 Z1368 123),(R u6 Z1920 6),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z163,Z2900,Z163,Z163⟩,⟨Z921,Z3971,Z921,Z921⟩,Z1526,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),Z3301,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z4047,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,(R u112 Z2479 112)⟩,⟨⟨Z574,Z3522,Z574,Z574⟩,⟨(R u57 Z1229 57),Z4147,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1820 u44 44) u164 164),Z2652⟩,⟨⟨(R u71 Z730 71),Z3895,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1403,(R u7 Z1968 7),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 (R u121 Z3027 121) 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3987,Z951,Z951⟩,(R Z1557 u32 32),Z2280⟩,⟨⟨Z450,Z3323,Z450,Z450⟩,⟨(R u70 Z1102 70),Z4066,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1696,Z2545⟩,⟨⟨Z607,Z3606,Z607,Z607⟩,(R (R Z1291 u58 58) u154 154),Z1842,Z2675⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1422,(R u71 Z2004 71),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2845 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3937,Z860,Z860⟩,(R Z1478 u125 125),(R u57 Z2074 57)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z991,Z4013,Z991,Z991⟩,Z1583,(R Z2351 u48 48)⟩,⟨⟨(R u43 Z493 43),Z3412,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u71 Z1152 71),(R Z4093 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1733,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1336,(R u117 Z1886 117),Z2695⟩⟩,⟨⟨⟨Z88,Z2887,Z88,Z88⟩,⟨Z894,(R Z3953 u32 32),Z894,Z894⟩,Z1511,Z2158⟩,⟨⟨Z368,(R u123 Z3243 123),Z368,Z368⟩,⟨Z1032,Z4032,Z1032,Z1032⟩,Z1627,(R u112 Z2416 112)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3475,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1198,Z4116,Z1198,Z1198⟩,Z1773,(R u123 Z2628 123)⟩,⟨⟨(R u7 Z701 7),Z3811,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1378,(R u6 Z1925 6),Z2765⟩⟩,⟨⟨⟨Z189,Z2904,Z189,Z189⟩,⟨Z928,Z3975,Z928,Z928⟩,Z1531,(R u112 Z2260 112)⟩,⟨⟨Z424,Z3305,Z424,Z424⟩,⟨(R u6 Z1073 6),Z4051,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨Z578,Z3547,Z578,Z578⟩,⟨(R u57 Z1235 57),Z4152,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1825 u44 44) u164 164),Z2656⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3899,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1408,(R u7 Z1977 7),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 (R u121 Z3040 121) 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z959,Z3991,Z959,Z959⟩,Z1563,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z457,Z3351,Z457,Z457⟩,⟨(R u7 Z1113 7),Z4073,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1704,Z2553⟩,⟨⟨Z613,Z3611,Z613,Z613⟩,(R (R Z1295 u58 58) u154 154),Z1847,Z2679⟩,⟨⟨(R u1 Z804 1),Z3915,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1426,Z2023,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3941,Z870,Z870⟩,Z1486,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z996,Z4017,Z996,Z996⟩,Z1614,Z2382⟩,⟨⟨Z506,Z3422,Z506,Z506⟩,⟨Z1158,(R Z4099 u32 32),Z1158,Z1158⟩,Z1743,Z2598⟩,⟨⟨(R u70 Z664 70),Z3743,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1346 u59 59) u155 155),(R u117 Z1895 117),Z2699⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2891,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3957,Z900,Z900⟩,Z1516,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3257,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1039 117),Z4036,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1631,(R Z2434 u107 107)⟩,⟨⟨Z557,Z3495,Z557,Z557⟩,⟨Z1207,Z4121,Z1207,Z1207⟩,(R Z1794 u107 107),Z2639⟩,⟨⟨(R u71 Z714 71),Z3818,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1385,(R u70 Z1941 70),Z2770⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2909,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3979,Z935,Z935⟩,Z1545,Z2264⟩,⟨⟨Z433,(R u112 Z3309 112),Z433,Z433⟩,⟨(R u70 Z1086 70),Z4057,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),(R u112 (R Z2487 u110 110) 112)⟩,⟨⟨Z590,Z3582,Z590,Z590⟩,⟨Z1271,Z4157,Z1271,Z1271⟩,Z1832,Z2660⟩,⟨⟨(R u112 Z772 112),Z3903,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1414,(R u71 Z1991 71),Z2792⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 Z3086 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z975 u148 148),Z3997,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1567,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z466,Z3372,Z466,Z466⟩,⟨(R u7 Z1124 7),(R Z4077 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1715,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,Z1312,Z1851,Z2683⟩,⟨⟨(R u1 Z811 1),Z3921,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1440,(R u112 Z2039 112),(R Z2832 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3928,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1454 u61 61) u157 157),Z2049⟩,⟨⟨(R u7 Z295 7),(R Z3104 u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z4004,Z981,Z981⟩,Z1573,Z2334⟩,⟨⟨Z474,Z3380,Z474,Z474⟩,⟨(R Z1132 u151 151),Z4084,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1721,Z2579⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,(R (R Z1320 u89 89) u122 122),(R (R Z1876 u5 5) u53 53),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3946,Z878,Z878⟩,Z1499,Z2126⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3231,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z4023,Z1001,Z1001⟩,Z1620,Z2398⟩,⟨⟨(R Z526 u107 107),Z3443,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1187 u32 32),Z4106,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1749,Z2613⟩,⟨⟨(R Z682 u110 110),Z3756,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u123 Z1358 123),(R u6 Z1914 6),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z141,Z2897,Z141,Z141⟩,⟨Z913,Z3966,Z913,Z913⟩,Z1522,(R u43 Z2185 43)⟩,⟨⟨(R u1 Z386 1),(R u112 Z3298 112),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4044,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1636,(R u112 Z2470 112)⟩,⟨⟨Z568,Z3517,Z568,Z568⟩,⟨(R u57 Z1223 57),Z4137,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1800,Z2649⟩,⟨⟨(R u71 Z726 71),Z3854,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1396 u32 32),Z1958,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2928 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z948,Z3984,Z948,Z948⟩,Z1552,Z2269⟩,⟨⟨Z443,Z3319,Z443,Z443⟩,⟨(R u70 Z1097 70),Z4063,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57)⟩,⟨⟨(R Z601 u5 5),Z3599,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,Z4166,Z1280,Z1280⟩,Z1838,Z2665⟩,⟨⟨(R u112 Z784 112),Z3908,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1419,(R u71 Z2000 71),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3934,Z854,Z854⟩,Z1468,(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨(R u71 Z301 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z4010,Z986,Z986⟩,Z1579,Z2339⟩,⟨⟨(R u43 Z481 43),Z3386,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1146 71),Z4089,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1328,(R u117 Z1881 117),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2884 u64 64) u184 184),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3950,Z886,Z886⟩,Z1508,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4029,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1624,(R u112 Z2410 112)⟩,⟨⟨Z535,Z3470,Z535,Z535⟩,⟨Z1193,Z4111,Z1193,Z1193⟩,(R u43 Z1760 43),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3773,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1369 u89 89),(R u6 Z1921 6),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z164,Z2901,Z164,Z164⟩,⟨Z924,Z3972,Z924,Z924⟩,Z1528,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),(R u112 Z3302 112),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4048,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R u112 Z2480 112)⟩,⟨⟨Z575,Z3524,Z575,Z575⟩,⟨(R u57 Z1231 57),Z4149,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1821 u44 44) u164 164),Z2653⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1404,(R u7 Z1973 7),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 (R u121 Z3029 121) 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3988,Z952,Z952⟩,(R Z1558 u32 32),Z2283⟩,⟨⟨Z451,Z3325,Z451,Z451⟩,⟨(R u70 Z1103 70),Z4068,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1698,Z2547⟩,⟨⟨Z609,Z3608,Z609,Z609⟩,(R (R Z1292 u58 58) u154 154),Z1843,Z2676⟩,⟨⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1423,Z2005,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2846 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3938,Z863,Z863⟩,(R (R Z1479 u89 89) u125 125),(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨(R u71 Z309 71),Z3199,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z4014,Z992,Z992⟩,Z1584,(R Z2352 u48 48)⟩,⟨⟨Z495,Z3413,Z495,Z495⟩,⟨(R u71 Z1153 71),(R Z4095 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1736,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3694,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1339,Z1889,Z2696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2888,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,(R Z3954 u32 32),Z896,Z896⟩,Z1512,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3245,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1034 117),Z4033,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1628,(R u112 Z2418 112)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3488,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1200,Z4117,Z1200,Z1200⟩,Z1775,(R u123 Z2629 123)⟩,⟨⟨(R u7 Z703 7),Z3813,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1379,(R Z1926 u166 166),Z2766⟩⟩,⟨⟨⟨Z190,Z2906,Z190,Z190⟩,⟨Z929,Z3976,Z929,Z929⟩,Z1532,(R u112 Z2261 112)⟩,⟨⟨Z425,(R u112 Z3306 112),Z425,Z425⟩,⟨(R u6 Z1074 6),Z4052,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R u112 (R Z2484 u110 110) 112)⟩,⟨⟨Z579,Z3550,Z579,Z579⟩,⟨Z1237,Z4154,Z1237,Z1237⟩,Z1826,Z2657⟩,⟨⟨Z768,Z3900,Z768,Z768⟩,Z1409,(R u7 Z1978 7),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 (R Z3050 u107 107) 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z962,Z3992,Z962,Z962⟩,Z1564,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z459,Z3352,Z459,Z459⟩,⟨(R u7 Z1116 7),Z4074,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,Z2554⟩,⟨⟨Z616,Z3613,Z616,Z616⟩,Z1306,Z1848,Z2680⟩,⟨⟨(R u1 Z806 1),Z3916,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1428,(R Z2033 u48 48),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3942,Z872,Z872⟩,Z1487,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z313 71),(R (R Z3208 u110 110) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z997,Z4018,Z997,Z997⟩,Z1615,(R u43 Z2393 43)⟩,⟨⟨Z512,Z3424,Z512,Z512⟩,⟨Z1163,(R Z4100 u32 32),Z1163,Z1163⟩,Z1744,Z2601⟩,⟨⟨(R u70 Z667 70),Z3745,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1347 u59 59) u155 155),(R Z1900 u69 69),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2892,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3958,Z902,Z902⟩,Z1517,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u1 Z379 1),(R Z3261 u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4037,Z1041,Z1041⟩,Z1632,(R u112 Z2466 112)⟩,⟨⟨Z560,Z3500,Z560,Z560⟩,⟨Z1210,Z4122,Z1210,Z1210⟩,(R Z1796 u107 107),(R u123 Z2640 123)⟩,⟨⟨(R u71 Z717 71),Z3821,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1389,(R u70 Z1944 70),Z2771⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2910,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3980,Z937,Z937⟩,Z1546,Z2265⟩,⟨⟨Z434,(R u112 Z3310 112),Z434,Z434⟩,⟨(R u70 Z1089 70),Z4059,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1661 u161 161),(R u57 Z2490 57)⟩,⟨⟨Z592,Z3583,Z592,Z592⟩,⟨Z1272,Z4162,Z1272,Z1272⟩,Z1833,Z2661⟩,⟨⟨(R u112 Z775 112),Z3904,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1415,(R u71 Z1993 71),Z2793⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 Z3087 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z976 u148 148),Z3998,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1569,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z468,Z3373,Z468,Z468⟩,⟨(R u7 Z1126 7),Z4078,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1716,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z625,Z3637,Z625,Z625⟩,(R Z1316 u89 89),Z1852,Z2684⟩,⟨⟨(R Z814 u145 145),Z3922,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1450 u61 61) u157 157),(R u112 Z2042 112),(R u117 Z2833 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471313 ok2471313)
