import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2314781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304359002337) (lf 286739) (lf 286739)) (node (lf 3288703019) (lf 125358553464916) (lf 3288703019) (lf 3288703019)) (lf 1486246156383649867) (lf 128108474425541)) (node (node (lf 10671562903) (lf 3309861) (lf 10671562903) (lf 10671562903)) (lf 1466531) (lf 132505178595529) (lf 109412288176133265261412394)) (node (node (lf 14832607389) (lf 3277151) (lf 14832607389) (lf 14832607389)) (lf 138551150198956) (lf 136903762026649) (lf 62129856897071)) (node (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 125907840344261) (lf 140202833862815) (lf 679987))) (node (node (node (lf 13423149193) (lf 3219847) (lf 13423149193) (lf 13423149193)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 7315529805) (lf 1612345298024710182)) (node (node (lf 10330428900450345582600) (lf 3391803) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 104465954029718) (lf 12470386349580669698066) (lf 62129722712165)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (lf 140200551866527) (lf 122060556288154) (lf 132507192058063)) (node (node (lf 1035923583082487970) (lf 1376296) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 12027664488512367419458) (lf 12986944728738600452128) (lf 140754200232120))) (node (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 132506789404901)) (node (node (lf 7969822190145161560200) (lf 3162439) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576115755) (lf 1761367) (lf 110016382146554406048989228)) (node (node (lf 88521290514584) (lf 3408241) (lf 88521290514584) (lf 88521290514584)) (lf 1441184869865881632) (lf 15101304989) (lf 9372022478413690945710)) (node (node (lf 128104984289447) (lf 1753174) (lf 128104984289447) (lf 128104984289447)) (lf 1035945575865450695) (lf 8302034753247350751392) (lf 14020088513050138345532))) (node (node (node (lf 1243008891927830546) (lf 3227927) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 7583703085) (lf 14966972615) (lf 136905372803273)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (lf 855787295844221082) (lf 122060220711062) (lf 139104396091565)) (node (node (lf 12013854883) (lf 3506553) (lf 12013854883) (lf 12013854883)) (lf 1017924579749298371) (lf 69825498701911) (lf 141303419347177)) (node (node (lf 10994736874783114616866) (lf 131953878499386) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128107668906183) (lf 15369789635) (lf 1720444884832075838)))) (node (node (node (node (lf 1335443) (lf 141304224751857) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 136353669906516) (lf 3288703013) (lf 3288703013)) (lf 15772262603) (lf 130307766132901)) (node (node (lf 14429642899) (lf 3326247) (lf 14429642899) (lf 14429642899)) (lf 12416606375) (lf 132506252353741) (lf 130307900334283)) (node (node (lf 2214846487) (lf 3408225) (lf 2214846487) (lf 2214846487)) (lf 4228341807) (lf 136903761928345) (lf 61030076833839)) (node (node (lf 1324083581899038754) (lf 102264782405656) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1026932878649893058) (lf 17114587343) (lf 2039929))) (node (node (node (lf 147339658756124) (lf 3293443) (lf 147339658756124) (lf 147339658756124)) (node (lf 8707709976289488486564) (lf 138553498501216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432139) (lf 128108608643271)) (node (node (lf 101715094462601) (lf 3375425) (lf 101715094462601) (lf 101715094462601)) (lf 8120639529) (lf 1531274456545771588) (lf 68726792478821)) (node (node (lf 14966579351) (lf 3391851) (lf 14966579351) (lf 14966579351)) (lf 4228358201) (lf 53332555767885) (lf 140203773485287)) (node (node (lf 22542605918217) (lf 117659019165736) (lf 22542605918217) (lf 22542605918217)) (lf 118210990497987) (lf 123710025212113) (lf 8523849851))) (node (node (node (lf 5570224147) (lf 3293453) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 139653681234026) (lf 12819226795) (lf 12819226795)) (lf 6375989323) (lf 136905372803303)) (node (node (lf 1270031589472165906) (lf 3342663) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 94905178124558541550600218) (lf 1540282755446358038) (lf 139104396091627)) (node (node (lf 2617548835) (lf 3506545) (lf 2617548835) (lf 2617548835)) (lf 6644342851) (lf 16980353229) (lf 62129856716849)) (node (node (lf 128105521225897) (lf 1917034) (lf 128105521225897) (lf 128105521225897)) (lf 44535120453641) (lf 9445746396616225063072) (lf 141304224522429))) (node (node (node (lf 117108525670547) (lf 3490073) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 1712209) (lf 9150666052579048063176)) (node (node (lf 4093878293) (lf 3424597) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 119311441764505) (lf 9298240007368016167084)) (node (node (lf 8338730055520019054755) (lf 3375485) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734412161093) (lf 69825364418639) (lf 141303419314353)) (node (node (lf 102815948431523) (lf 116561655005256) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 15504007331) (lf 14093884496544365527102)))) (node (node (node (node (lf 1122313) (lf 1157564759124410608) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 125358687682646) (lf 7315234853) (lf 7315234853)) (lf 1053955576194228418) (lf 1062977070778040484)) (node (node (lf 13745439023113) (lf 3195179) (lf 13745439023113) (lf 13745439023113)) (lf 12416508055) (lf 1080987069898670284) (lf 131407411765419)) (node (node (lf 6375596059) (lf 3514795) (lf 6375596059) (lf 6375596059)) (lf 8523341855) (lf 9150593986187708924056) (lf 69826438291503)) (node (node (lf 127004935774371) (lf 123155503644696) (lf 127004935774371) (lf 127004935774371)) (lf 1630279) (lf 9371954918370892693662) (lf 25233924152))) (node (node (node (lf 13691617436) (lf 3449251) (lf 13691617436) (lf 13691617436)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 14027432133) (lf 128108608413863)) (node (node (lf 101715631349909) (lf 3506497) (lf 101715631349909) (lf 101715631349909)) (lf 16711622825) (lf 121510599237829) (lf 68726792478765)) (node (node (lf 6509830175) (lf 3309933) (lf 6509830175) (lf 6509830175)) (lf 4228325409) (lf 68725987057693) (lf 140203773485231)) (node (node (lf 26940786647049) (lf 128654135607336) (lf 26940786647049) (lf 26940786647049)) (lf 127008023060679) (lf 123710025179297) (lf 8523833403))) (node (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 7449862223) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 3457353) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 122610110881991) (lf 130307900350669)) (node (node (lf 3422871587) (lf 3424627) (lf 3422871587) (lf 3422871587)) (lf 6644392003) (lf 123709890928797) (lf 13577312605488510795824)) (node (node (lf 8560118005452542083208) (lf 2080894) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477224663142137864) (lf 6778806339) (lf 140754468700348))) (node (node (node (lf 116558702772373) (lf 3277083) (lf 116558702772373) (lf 116558702772373)) (lf 131953275027628) (lf 62127843418185) (lf 9150666052579047833768)) (node (node (lf 10537361557) (lf 3359063) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 136903762043081) (lf 9298240007367613317292)) (node (node (lf 1315075283132653602) (lf 3473789) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 11953868503918762827842) (lf 15101321431) (lf 9445818464107209818288)) (node (node (lf 129204361715875) (lf 126457259802696) (lf 129204361715875) (lf 129204361715875)) (lf 8560262142083443769540) (lf 1876069) (lf 140203773386943)))) (node (node (node (node (lf 145140367032329) (lf 1157563659344281824) (lf 145140367032329) (lf 145140367032329)) (node (lf 12684992683) (lf 136353804124246) (lf 12684992683) (lf 12684992683)) (lf 6241755211) (lf 1892455)) (node (node (lf 10330320810210796666888) (lf 3309873) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819161239) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 86441664369572614550798358) (lf 3457381) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325103) (lf 14966939803) (lf 140203907735787)) (node (node (lf 11745419427) (lf 131951596797976) (lf 11745419427) (lf 11745419427)) (lf 56630151028807) (lf 53332689952801) (lf 141303956054201))) (node (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 15906480325) (lf 1071984270166999206)) (node (node (lf 7969714099905612644488) (lf 3424579) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 120960776315028) (lf 68727060930637)) (node (node (lf 6509830169) (lf 3285391) (lf 6509830169) (lf 6509830169)) (lf 1441185969646010416) (lf 12839492374438441746460) (lf 9372026984762366017710)) (node (node (lf 10920724719606218129416) (lf 139649252048936) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127008023109831) (lf 141302345474265) (lf 68726792364093))) (node (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 16040730831) (lf 132506789388457)) (node (node (lf 837756402579759250) (lf 3293515) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 122060287959238) (lf 139104396091621)) (node (node (lf 11476967587) (lf 3408249) (lf 11476967587) (lf 11476967587)) (lf 15235326147) (lf 139103053717661) (lf 141303419363565)) (node (node (lf 58827831877675) (lf 123157785346106) (lf 58827831877675) (lf 58827831877675)) (lf 110514274869385) (lf 6913024035) (lf 69827243663455))) (node (node (node (lf 47830836371475) (lf 3211553) (lf 47830836371475) (lf 47830836371475)) (lf 3959840803) (lf 12396716465226540220488) (lf 59930565173291)) (node (node (lf 12684894365) (lf 3490135) (lf 12684894365) (lf 12684894365)) (lf 11658900734477227884572) (lf 136904298930389) (lf 62129856929871)) (node (node (lf 125905692598437) (lf 3383707) (lf 125905692598437) (lf 125905692598437)) (lf 117111747289283) (lf 123710025162959) (lf 1007699)) (node (node (lf 1053937981860438178) (lf 138551887888456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769480) (lf 1603340847750594596) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548883) (lf 141304358969585) (lf 548883) (lf 548883)) (node (lf 3020251173) (lf 126458065109076) (lf 3020251173) (lf 3020251173)) (lf 113813212455107) (lf 128108474425509)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (lf 1466515) (lf 132506252353743) (lf 109412288167125515646877738)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 138551150198940) (lf 136904298930377) (lf 69826572574799)) (node (node (lf 56627600613411) (lf 3539327) (lf 56627600613411) (lf 56627600613411)) (lf 125908377215173) (lf 14967038159) (lf 1666398938913718322))) (node (node (node (lf 368669) (lf 3227907) (lf 368669) (lf 368669)) (node (lf 12684992677) (lf 128657893703776) (lf 12684992677) (lf 12684992677)) (lf 6241755205) (lf 1612349146650951718)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (lf 104465551376534) (lf 1744981) (lf 68727060930667)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (lf 17114325167) (lf 14765605018) (lf 132507192058031)) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 12027736546106405347394) (lf 1585320401457250336) (lf 136904768684216))) (node (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 131957099724906) (lf 12819243183) (lf 12819243183)) (lf 6376005711) (lf 136904835916005)) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (lf 94902964506261946789871642) (lf 52232641470535) (lf 110016824881924623630434348)) (node (node (lf 123156108132508) (lf 3441009) (lf 123156108132508) (lf 123156108132508)) (lf 1597507) (lf 14832804045) (lf 1974385)) (node (node (lf 128105521160359) (lf 1835104) (lf 128105521160359) (lf 128105521160359)) (lf 1035945575865442498) (lf 9445746397716005191840) (lf 1711436585126035516))) (node (node (node (lf 1243039678521843730) (lf 3277079) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 7583703081) (lf 16040714439) (lf 136905372803241)) (node (node (lf 2214830101) (lf 3227987) (lf 2214830101) (lf 2214830101)) (lf 855787295844155546) (lf 123709622509781) (lf 139104127590605)) (node (node (lf 15235080355) (lf 3539321) (lf 15235080355) (lf 15235080355)) (lf 1613893) (lf 53332690001951) (lf 132507057856721)) (node (node (lf 96218878664867) (lf 136351925076026) (lf 96218878664867) (lf 96218878664867)) (lf 119310502125705) (lf 15369789603) (lf 1720444884831944766)))) (node (node (node (node (lf 1597587) (lf 141304224751841) (lf 1597587) (lf 1597587)) (node (lf 4094042157) (lf 138552693194836) (lf 4094042157) (lf 4094042157)) (lf 13893198019) (lf 128108474179749)) (node (node (lf 14429708439) (lf 3424553) (lf 14429708439) (lf 14429708439)) (lf 12416606359) (lf 132506252353737) (lf 130307900137643)) (node (node (lf 4228128799) (lf 3440993) (lf 4228128799) (lf 4228128799)) (lf 4228341791) (lf 8265118743802991411352) (lf 69826438324303)) (node (node (lf 1324114368627269666) (lf 109961363914776) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1026937276696404162) (lf 17114587295) (lf 3080313))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 1433647) (lf 139653010145376) (lf 1433647) (lf 1433647)) (lf 13758980293) (lf 128108608643239)) (node (node (lf 119307280507017) (lf 3408193) (lf 119307280507017) (lf 119307280507017)) (lf 8120639513) (lf 1531274456545771540) (lf 59930565189709)) (node (node (lf 14966841503) (lf 3441003) (lf 14966841503) (lf 14966841503)) (lf 4228358193) (lf 68725987057749) (lf 131407411994831)) (node (node (lf 31339370061863) (lf 123156577386536) (lf 31339370061863) (lf 31339370061863)) (lf 127007083520195) (lf 141302345490653) (lf 8389615723))) (node (node (node (lf 10134659219) (lf 3326221) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 7449731147) (lf 132506789404873)) (node (node (lf 10671595675) (lf 3375433) (lf 10671595675) (lf 10671595675)) (lf 94905178115550791936065562) (lf 1540278906820018198) (lf 132507057873101)) (node (node (lf 2885984291) (lf 3539313) (lf 2885984291) (lf 2885984291)) (lf 5033746499) (lf 16980353181) (lf 62129722499121)) (node (node (lf 6789194545579406164104) (lf 1966192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142154308) (lf 1859683) (lf 139104127525053))) (node (node (node (lf 117108525703317) (lf 3522841) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 53331750412361) (lf 9150666052579048063144)) (node (node (lf 6241361941) (lf 3473749) (lf 6241361941) (lf 6241361941)) (lf 4094124077) (lf 123709622509769) (lf 8855504637150434525356)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 69825364418591) (lf 9445818464107210014928)) (node (node (lf 129204227498147) (lf 117661166649416) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906181) (lf 15772442819) (lf 141304358887647)))) (node (node (node (node (lf 40134926082057) (lf 1157564759124410592) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365933) (lf 126458199326806) (lf 7315365933) (lf 7315365933)) (lf 1679437) (lf 1044961022799544484)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (lf 12819259559) (lf 1080987069898670280) (lf 129207851638955)) (node (node (lf 4228112407) (lf 3375461) (lf 4228112407) (lf 4228112407)) (lf 69823216705583) (lf 14967087307) (lf 110620845065368920025317422)) (node (node (lf 11745435815) (lf 125354526933016) (lf 11745435815) (lf 11745435815)) (lf 47833655337027) (lf 1843297) (lf 25233924152))) (node (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 14832771277) (lf 127008828350631)) (node (node (lf 119307280490633) (lf 3522881) (lf 119307280490633) (lf 119307280490633)) (lf 16711622809) (lf 121510330671253) (lf 68727060930661)) (node (node (lf 2214830105) (lf 3342701) (lf 2214830105) (lf 2214830105)) (lf 4228259873) (lf 68725718556749) (lf 140203773452495)) (node (node (lf 10920724719606218145828) (lf 131952670539816) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 118211393151171) (lf 141302345490641) (lf 8255266875))) (node (node (node (lf 12013723795) (lf 3260687) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448523) (lf 128108608430249)) (node (node (lf 10671579283) (lf 3490121) (lf 10671579283) (lf 10671579283)) (lf 103916399648939) (lf 122610110881943) (lf 130307900350637)) (node (node (lf 3422904355) (lf 3473779) (lf 3422904355) (lf 3422904355)) (lf 97322144410151951708749891) (lf 139103322218701) (lf 1657386792661942320)) (node (node (lf 8560118009301034123400) (lf 109963645616186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 114912455614661) (lf 6778806307) (lf 139104060407996))) (node (node (node (lf 1237015) (lf 3490079) (lf 1237015) (lf 1237015)) (lf 131953275027624) (lf 62128917192781) (lf 9150666052578913616040)) (node (node (lf 12684861595) (lf 3408215) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 119311441666201) (lf 1957999)) (node (node (lf 95119098552483) (lf 3506557) (lf 95119098552483) (lf 95119098552483)) (lf 11953940561512800755778) (lf 15101321423) (lf 9445818464106941382832)) (node (node (lf 129205167055019) (lf 128656283091016) (lf 129205167055019) (lf 129205167055019)) (lf 7969930299079227113608) (lf 59930162520133) (lf 140754603065566)))) (node (node (node (node (lf 110512261243017) (lf 3162371) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218155) (lf 138552827412566) (lf 15906218155) (lf 15906218155)) (lf 7315497035) (lf 61029808365639)) (node (node (lf 10330428900450345598996) (lf 3195187) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465954128038) (lf 5704933395) (lf 1062978719843958954)) (node (node (lf 10805829787) (lf 3506533) (lf 10805829787) (lf 10805829787)) (lf 12819325087) (lf 14899970250) (lf 132507192090831)) (node (node (lf 127005338427555) (lf 136349643374616) (lf 127005338427555) (lf 127005338427555)) (lf 56630687899719) (lf 53332555735073) (lf 136904835801273))) (node (node (node (lf 1695919) (lf 3178761) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (lf 15906611405) (lf 1044962122311188646)) (node (node (lf 7969822190145161576596) (lf 3178821) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399027) (lf 118761551593620) (lf 68727060930605)) (node (node (lf 10625756950164884652056) (lf 3309935) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1441185969646010400) (lf 15101305045) (lf 8855513644349823500462)) (node (node (lf 97318121824421) (lf 1523770) (lf 97318121824421) (lf 97318121824421)) (lf 963883583378350274) (lf 141302345474257) (lf 1711436586065690716))) (node (node (node (lf 46730922074131) (lf 3195157) (lf 46730922074131) (lf 46730922074131)) (lf 7583703087) (lf 13893198023) (lf 136904835899593)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (lf 105015911276699) (lf 122060287959190) (lf 132507057823949)) (node (node (lf 12013838499) (lf 3424633) (lf 12013838499) (lf 12013838499)) (lf 13624729795) (lf 9298167940976408625308) (lf 141303419363561)) (node (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (lf 119311039013063) (lf 7181459523) (lf 69827243663423))) (node (node (node (lf 1252017190694215698) (lf 3277089) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 3959840787) (lf 12396716473473078771788) (lf 109412288176133265261609034)) (node (node (lf 14832378013) (lf 3195229) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 123709622493337) (lf 62129856929839)) (node (node (lf 94569275629730) (lf 3408255) (lf 94569275629730) (lf 94569275629730)) (lf 125907840311491) (lf 140202833862871) (lf 1007667)) (node (node (lf 1053944578930204834) (lf 139651399532616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560262142083443753096) (lf 1603336999258325028) (lf 140203706269886))))) (node (node (node (node (node (lf 548899) (lf 141304358969569) (lf 548899) (lf 548899)) (node (lf 4094009387) (lf 128657088397396) (lf 4094009387) (lf 4094009387)) (lf 13893214411) (lf 130307497681093)) (node (node (lf 14429659287) (lf 3227943) (lf 14429659287) (lf 14429659287)) (lf 12550824099) (lf 123709085556937) (lf 109412288176132714901618730)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (lf 138551150084252) (lf 123709622395033) (lf 69826572574767)) (node (node (lf 56628003282983) (lf 92369177608216) (lf 56628003282983) (lf 56628003282983)) (lf 125908377247941) (lf 17114587351) (lf 1859763))) (node (node (node (lf 630813) (lf 3252619) (lf 630813) (lf 630813)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 101715094462613) (lf 3309887) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 51132995625029) (lf 62129722712141)) (node (node (lf 14966579355) (lf 3506535) (lf 14966579355) (lf 14966579355)) (lf 17114325151) (lf 14899822746) (lf 140203907735759)) (node (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (lf 12027736550504854511682) (lf 1585320401323032608) (lf 1153058409375531192))) (node (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 136355146301546) (lf 16040468655) (lf 16040468655)) (lf 7449747535) (lf 128108608659657)) (node (node (lf 32437539397651) (lf 3227975) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665770) (lf 1540282755446358086) (lf 110016824868412175078228012)) (node (node (lf 123156108132504) (lf 3457393) (lf 123156108132504) (lf 123156108132504)) (lf 4765294659) (lf 16980353237) (lf 62129856946257)) (node (node (lf 101716705222821) (lf 1867876) (lf 101716705222821) (lf 101716705222821)) (lf 1646665) (lf 9445746397716005126304) (lf 141304224653533))) (node (node (node (lf 86321931657363) (lf 3424537) (lf 86321931657363) (lf 86321931657363)) (lf 11216124826914795126824) (lf 16040845519) (lf 132506789159081)) (node (node (lf 4093911069) (lf 3375445) (lf 4093911069) (lf 4093911069)) (lf 846779546229620890) (lf 119311441764553) (lf 139104127590573)) (node (node (lf 12013887651) (lf 3187075) (lf 12013887651) (lf 12013887651)) (lf 46734412128323) (lf 69825498701903) (lf 141303419347121)) (node (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147913) (lf 15772475619) (lf 14093884496544365527102)))) (node (node (node (node (lf 1597603) (lf 141304224686305) (lf 1597603) (lf 1597603)) (node (lf 7315267629) (lf 139652204838996) (lf 7315267629) (lf 7315267629)) (lf 15772278987) (lf 130307497435301)) (node (node (lf 963857191877664914) (lf 3457321) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819308711) (lf 1008921229322191048) (lf 131407411962059)) (node (node (lf 6375612447) (lf 3473761) (lf 6375612447) (lf 6375612447)) (lf 8523341883) (lf 9150593986187843240088) (lf 69826438324271)) (node (node (lf 96218610196643) (lf 116558433779736) (lf 96218610196643) (lf 96218610196643)) (lf 1026937276964839618) (lf 140202699579599) (lf 25233924152))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 3288719403) (lf 126459138850916) (lf 3288719403) (lf 3288719403)) (lf 14832738507) (lf 131407277777095)) (node (node (lf 119309428007063) (lf 3440961) (lf 119309428007063) (lf 119309428007063)) (lf 66524279021593) (lf 1531270608053633044) (lf 59930565189677)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (lf 4228358177) (lf 53332555767837) (lf 131407411994799)) (node (node (lf 26940786663433) (lf 125355600674856) (lf 26940786663433) (lf 26940786663433)) (lf 118211393167559) (lf 123710025179345) (lf 8389615675))) (node (node (node (lf 10403094675) (lf 3162383) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 138554572243056) (lf 12819226791) (lf 12819226791)) (lf 6375989319) (lf 132506789404841)) (node (node (lf 10537361555) (lf 3408201) (lf 10537361555) (lf 10537361555)) (lf 94905178124557991190806554) (lf 1540282755446259734) (lf 132507057873069)) (node (node (lf 3422855203) (lf 3359091) (lf 3422855203) (lf 3422855203)) (lf 5570617411) (lf 123709890928845) (lf 1657386792662171728)) (node (node (lf 8560118009301034123428) (lf 2031736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1477220814650114056) (lf 6913040483) (lf 140754468831452))) (node (node (node (lf 85772108734610) (lf 3162395) (lf 85772108734610) (lf 85772108734610)) (lf 132503030833321) (lf 62128917192783) (lf 8855486620552901755048)) (node (node (lf 6241624093) (lf 3490133) (lf 6241624093) (lf 6241624093)) (lf 4094124061) (lf 136904298930391) (lf 9298240007368015970476)) (node (node (lf 55528088969251) (lf 3416479) (lf 55528088969251) (lf 55528088969251)) (lf 55531042054213) (lf 12913153249393488019486) (lf 9445818464107210014896)) (node (node (lf 129205167038635) (lf 123158724870216) (lf 129205167038635) (lf 129205167038635)) (lf 128106595131529) (lf 15772442787) (lf 141304358887615)))) (node (node (node (node (lf 145138219417609) (lf 1157564759124345056) (lf 145138219417609) (lf 145138219417609)) (node (lf 11879686315) (lf 128657222615126) (lf 11879686315) (lf 11879686315)) (lf 5436448843) (lf 1062975421309026468)) (node (node (lf 31337759301641) (lf 3178801) (lf 31337759301641) (lf 31337759301641)) (lf 12819259543) (lf 1080987069898653896) (lf 1071986469458690250)) (node (node (lf 6375596055) (lf 3391845) (lf 6375596055) (lf 6375596055)) (lf 69823216705567) (lf 14967087259) (lf 110621361578709332567638062)) (node (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 56629748359235) (lf 53332690051153) (lf 141303956185305))) (node (node (node (lf 148439304618014) (lf 3514795) (lf 148439304618014) (lf 148439304618014)) (node (lf 3154468903) (lf 138553766936676) (lf 3154468903) (lf 3154468903)) (lf 15906513101) (lf 131407143297191)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 120960776315076) (lf 62129722662989)) (node (node (lf 53328528777241) (lf 3211631) (lf 53328528777241) (lf 53328528777241)) (lf 4094107681) (lf 68725718556701) (lf 140203773452463)) (node (node (lf 10920724715757726105608) (lf 136350717116456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 127007486173379) (lf 141302345490593) (lf 2072701))) (node (node (node (lf 12013756563) (lf 3293455) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 12550660251) (lf 3162443) (lf 12550660251) (lf 12550660251)) (lf 103916399648923) (lf 119311441649815) (lf 139104127639757)) (node (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 13356277955) (lf 139103322218653) (lf 1657386792527724592)) (node (node (lf 8560118009301034107016) (lf 116560715481146) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502125765) (lf 7181492323) (lf 1153060608667254972))) (node (node (node (lf 47830433718291) (lf 3522847) (lf 47830433718291) (lf 47830433718291)) (lf 131953275011240) (lf 62128917192777) (lf 1925227)) (node (node (lf 14832345243) (lf 3424599) (lf 14832345243) (lf 14832345243)) (lf 8389107757) (lf 136903762043033) (lf 62129856929895)) (node (node (lf 125905424130211) (lf 3539325) (lf 125905424130211) (lf 125905424130211)) (lf 117111478853827) (lf 17114603743) (lf 9445818463007429755056)) (node (node (lf 129205167022243) (lf 131954818023496) (lf 129205167022243) (lf 129205167022243)) (lf 8560226109437932765320) (lf 59930162274341) (lf 140754603065534)))) (node (node (node (node (lf 11275534473) (lf 3187075) (lf 11275534473) (lf 11275534473)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 5436448837) (lf 1612349146651181126)) (node (node (lf 10330428896601853558792) (lf 3309875) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104465954128022) (lf 5839151171) (lf 1071985919098699946)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (lf 17114325179) (lf 122060556288154) (lf 132507192090799)) (node (node (lf 15503515811) (lf 138548666662936) (lf 15503515811) (lf 15503515811)) (lf 56630687883331) (lf 1585320401457348688) (lf 140754200363224))) (node (node (node (lf 13825851550) (lf 3211529) (lf 13825851550) (lf 13825851550)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (lf 8707854109071898132676) (lf 1071984270166769830)) (node (node (lf 7969822186296669536392) (lf 3195205) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399019) (lf 120960574849172) (lf 68726792429645)) (node (node (lf 123705863954585) (lf 3342703) (lf 123705863954585) (lf 123705863954585)) (lf 1441185969645944864) (lf 15101305037) (lf 9372026984762365821102)) (node (node (lf 92919941079177) (lf 1638472) (lf 92919941079177) (lf 92919941079177)) (lf 1035941177416278210) (lf 141302345441441) (lf 1711436586065690684))) (node (node (node (lf 46731190509587) (lf 3227925) (lf 46731190509587) (lf 46731190509587)) (lf 3288703017) (lf 14966972619) (lf 136904835899561)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 118761685827734) (lf 132507057823917)) (node (node (lf 15235063971) (lf 3449251) (lf 15235063971) (lf 15235063971)) (lf 15235342531) (lf 1826911) (lf 132507192074449)) (node (node (lf 58827831861283) (lf 126456320278586) (lf 58827831861283) (lf 58827831861283)) (lf 128107132035271) (lf 15504023779) (lf 69826438225983))) (node (node (node (lf 10268893331) (lf 3178789) (lf 10268893331) (lf 10268893331)) (lf 1378133375235407890) (lf 114912858317001) (lf 109412288176133265261609002)) (node (node (lf 12684861589) (lf 3277149) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 136903762026697) (lf 69826572574823)) (node (node (lf 125355601207458) (lf 3441023) (lf 125355601207458) (lf 125355601207458)) (lf 125908377182403) (lf 123710025162911) (lf 811091)) (node (node (lf 1053944579064422562) (lf 117661971955796) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1663051) (lf 1603340847750348836) (lf 141304359002361))))) (node (node (node (node (node (lf 141841429446674) (lf 141304358904033) (lf 141841429446674) (lf 141841429446674)) (node (lf 7315234859) (lf 131955623329876) (lf 7315234859) (lf 7315234859)) (lf 13758980291) (lf 130307766132933)) (node (node (lf 10671546515) (lf 3309863) (lf 10671546515) (lf 10671546515)) (lf 12550824083) (lf 132505178579145) (lf 131407546245323)) (node (node (lf 2214846491) (lf 3375457) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 136904298930329) (lf 69826438324327)) (node (node (lf 56628003266595) (lf 1245208) (lf 56628003266595) (lf 56628003266595)) (lf 954875284611965122) (lf 14967038111) (lf 1851570))) (node (node (node (lf 630829) (lf 3285391) (lf 630829) (lf 630829)) (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 7315628109) (lf 131407277777123)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (lf 3825541145) (lf 46734814781461) (lf 62129722712109)) (node (node (lf 12819095703) (lf 3359083) (lf 12819095703) (lf 12819095703)) (lf 1144019321196232862) (lf 1810525) (lf 140203907735727)) (node (node (lf 31338833174565) (lf 116559507521576) (lf 31338833174565) (lf 31338833174565)) (lf 113812943986883) (lf 123710025212121) (lf 1153058409375531192))) (node (node (node (lf 3422740499) (lf 3260685) (lf 3422740499) (lf 3422740499)) (node (lf 11745452199) (lf 138554169589866) (lf 11745452199) (lf 11745452199)) (lf 5302214727) (lf 128108608659625)) (node (node (lf 32437673615379) (lf 3293511) (lf 32437673615379) (lf 32437673615379)) (lf 94905178124558541550665754) (lf 12617996332616565440534) (lf 132507057873125)) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 14832803997) (lf 62129856946225)) (node (node (lf 128105521160357) (lf 1884262) (lf 128105521160357) (lf 128105521160357)) (lf 44535120453701) (lf 9445746397715736690848) (lf 141304224653501))) (node (node (node (lf 117108257235091) (lf 3473689) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 8781650092566125297862) (lf 136904835670185)) (node (node (lf 6241394717) (lf 3391829) (lf 6241394717) (lf 6241394717)) (lf 855786745484361882) (lf 136903762043093) (lf 9298240007368016167116)) (node (node (lf 15235113123) (lf 3219847) (lf 15235113123) (lf 15235113123)) (lf 55531042021443) (lf 69825498701855) (lf 141303419314385)) (node (node (lf 129204361732267) (lf 139650460008506) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013061) (lf 15504007363) (lf 1720444884026638398)))) (node (node (node (node (lf 13020446866) (lf 141303956250849) (lf 13020446866) (lf 13020446866)) (node (lf 4094009381) (lf 123159664394326) (lf 4094009381) (lf 4094009381)) (lf 15772246211) (lf 1062977070778040516)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (lf 12819308695) (lf 1080978823360118984) (lf 131407411962027)) (node (node (lf 2080595991) (lf 3490145) (lf 2080595991) (lf 2080595991)) (lf 8523341871) (lf 9150593986187843141784) (lf 69826438291535)) (node (node (lf 11342766243) (lf 117657945423896) (lf 11342766243) (lf 11342766243)) (lf 1026937276964864197) (lf 140202699579551) (lf 25233924152))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (node (lf 3288719399) (lf 128658162139236) (lf 3288719399) (lf 3288719399)) (lf 15906480331) (lf 131407277777063)) (node (node (lf 88520954912905) (lf 3473729) (lf 88520954912905) (lf 88520954912905)) (lf 12416524441) (lf 1531274456545656852) (lf 68726792478797)) (node (node (lf 53328528793625) (lf 3195245) (lf 53328528793625) (lf 53328528793625)) (lf 4228325425) (lf 68725987057741) (lf 140203773485263)) (node (node (lf 31339370061861) (lf 126455112319016) (lf 31339370061861) (lf 31339370061861)) (lf 127007486189767) (lf 141302345490649) (lf 8523833451))) (node (node (node (lf 12013707411) (lf 3211535) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (lf 7449731143) (lf 136904835915977)) (node (node (lf 12550643867) (lf 3424585) (lf 12550643867) (lf 12550643867)) (lf 105016045559987) (lf 12617996332616565440534) (lf 139104127639781)) (node (node (lf 2886000675) (lf 3391859) (lf 2886000675) (lf 2886000675)) (lf 6644359235) (lf 139103322218709) (lf 1657386792662171696)) (node (node (lf 8560081976655523119240) (lf 2064508) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1477224663142154248) (lf 7181475939) (lf 140754468831420))) (node (node (node (lf 116558702747794) (lf 3195163) (lf 116558702747794) (lf 116558702747794)) (lf 97318457409704) (lf 53331750395977) (lf 9150634525732254580904)) (node (node (lf 10805813403) (lf 3539285) (lf 10805813403) (lf 10805813403)) (lf 8389107771) (lf 123709622509721) (lf 9298226494919463764140)) (node (node (lf 55528357437477) (lf 3441021) (lf 55528357437477) (lf 55528357437477)) (lf 55531042086981) (lf 12913288357932668928030) (lf 8892402629997261095088)) (node (node (lf 102816082649251) (lf 125357748158536) (lf 102816082649251) (lf 102816082649251)) (lf 128107668971721) (lf 8634112179769926238370) (lf 141304358756543)))) (node (node (node (node (lf 145140366901257) (lf 1157564758855909600) (lf 145140366901257) (lf 145140366901257)) (node (lf 11611234469) (lf 131955757547606) (lf 11611234469) (lf 11611234469)) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 18143619751945) (lf 3211569) (lf 18143619751945) (lf 18143619751945)) (lf 12013854871) (lf 5839167571) (lf 1071986469458690218)) (node (node (lf 6375858207) (lf 3424613) (lf 6375858207) (lf 6375858207)) (lf 11732696719070832476190) (lf 14832722075) (lf 132507192090855)) (node (node (lf 15503532199) (lf 128653061865496) (lf 15503532199) (lf 15503532199)) (lf 47834058006599) (lf 53332690051105) (lf 141303956185273))) (node (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 139653278580836) (lf 4228243499) (lf 4228243499)) (lf 14832738501) (lf 1071984270166999238)) (node (node (lf 6789122479188201341064) (lf 3391811) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136351858360472) (lf 990910679573102740) (lf 62129722662957)) (node (node (lf 6509830173) (lf 3244399) (lf 6509830173) (lf 6509830173)) (lf 4094042145) (lf 12839366271999003951132) (lf 9372026984762366017742)) (node (node (lf 10920724719606218145800) (lf 138549740404776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 127008023044291) (lf 123709890961617) (lf 68727732019261))) (node (node (node (lf 801725406134829203) (lf 3326223) (lf 801725406134829203) (lf 801725406134829203)) (lf 3288719401) (lf 14966989007) (lf 132506789388489)) (node (node (lf 12550627475) (lf 3195211) (lf 12550627475) (lf 12550627475)) (lf 103916399583387) (lf 122609976533143) (lf 139104127639725)) (node (node (lf 11208532131) (lf 3375481) (lf 11208532131) (lf 11208532131)) (lf 13624713411) (lf 139103053717709) (lf 132507192107241)) (node (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (lf 128106595147973) (lf 6913024067) (lf 2089087))) (node (node (node (lf 47830836387863) (lf 3178785) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 12396644407632502292552) (lf 61030211084331)) (node (node (lf 10805813397) (lf 3473751) (lf 10805813397) (lf 10805813397)) (lf 8389107741) (lf 123709622493385) (lf 69826572574827)) (node (node (lf 125905692565667) (lf 3359103) (lf 125905692565667) (lf 125905692565667)) (lf 125907571876035) (lf 15101321375) (lf 1007715)) (node (node (lf 837765199746654370) (lf 136352864600136) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262138234951729288) (lf 1603340847750594628) (lf 140754602934462)))) (node (node (node (node (lf 13423018121) (lf 3195139) (lf 13423018121) (lf 13423018121)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 6241787981) (lf 1612349146651181094)) (node (node (lf 10330428900450345598984) (lf 3359035) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101167016493206) (lf 5839151123) (lf 1941613)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (lf 140200551866543) (lf 14899970202) (lf 140203907735783)) (node (node (lf 15503581351) (lf 139648178307096) (lf 15503581351) (lf 15503581351)) (lf 56630687948871) (lf 1585320401457348640) (lf 140754200363192))) (node (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 138553901154406) (lf 11879702699) (lf 11879702699)) (lf 1695823) (lf 1071983720075411622)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487979) (lf 990910679573102740) (lf 68726792429613)) (node (node (lf 123705863938201) (lf 3375473) (lf 123705863938201) (lf 123705863938201)) (lf 1441185969377509408) (lf 16980386013) (lf 9372026984762097385646)) (node (node (lf 128104447402149) (lf 1736788) (lf 128104447402149) (lf 128104447402149)) (lf 1035945575462789314) (lf 9445746397716005191888) (lf 1711436586065559612))) (node (node (node (lf 46731190542357) (lf 3277077) (lf 46731190542357) (lf 46731190542357)) (lf 62125695672361) (lf 16040714443) (lf 128108474212521)) (node (node (lf 1946378261) (lf 3211601) (lf 1946378261) (lf 1946378261)) (lf 855787295844221098) (lf 999917878962077846) (lf 139104396091597)) (node (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (lf 15235375299) (lf 53332690001999) (lf 132507192074417)) (node (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 114912455614601) (lf 15772459235) (lf 1720444884832075870))) (node (node (node (lf 118207768879251) (lf 3195173) (lf 118207768879251) (lf 118207768879251)) (lf 1532083) (lf 123709085573321) (lf 109411845445267746617638954)) (node (node (lf 14832345237) (lf 3162463) (lf 14832345237) (lf 14832345237)) (lf 103916332482716) (lf 119311307448473) (lf 62129856897103)) (node (node (lf 125355869642914) (lf 3473791) (lf 125355869642914) (lf 125355869642914)) (lf 117111747322053) (lf 140202833862863) (lf 811059)) (node (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 1486230763086635074) (lf 130307766132963) (lf 141304359002353))))))
set_option maxRecDepth 524288 in
private def p2314781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x313e383861c989b15843ef4c4b834a1d3a532ca65122d312623a874c988f11d43aa4c458e0e187a621c36b0bed31062ae851a987f20343e64c3d8a4e1f4a61dc52706c612f261cc49909362a1261bc5cf0d560dbc2fb4c358f561aa43de4c3390121f32618c5cf185f1a842fb481f92ce207a554c1390681208641083671551213e4278034985b083c104834098572eac1e54885806a2144412c825110a0622614c6850cfa106c1ff4c278302309630f8a7f94fe2472611c1390b4530860c0861e908321040144c1f982e1efa533ca6712b530761b685f6903b0db45f385f69037207440d4c1b8736131260cc961106a12aa60bcb6712dd30562fb8c1394ce245a608c7ab0d46303e3dd882f905e25aa606c36d0bee23ac2544c0b806a1c4c42a890312751f9618687e491ab259446a430386ae10ac1c64301860600ac1804c098fa21f3c2ac8b70980f17342e78a3d0e2e2912602c19703a5300e21a84310c1d30063918bff833618e25eac3b917a92ff621d80310aaa1bba5fdc437070d2fe621b838c97ef1c8c3b94bf58bba184a5f9ca1d09ce28325f8c5250a361384028854b01b12fbe26d83db09c12a8e2a58aa297db0ebc31b4beb89d213725f4c64b0c712f9e562878a97cb1dd4122876a97c7063c14f48e7895a239c417c82f17c325643c54bdf8fc62f764be8bdb96d61e2a468c94711a12cd659a878a97b3257c3c54bd78af20eb426f4bd58e4218da5e9c69f0c1d12fe1c184be97a32ce44ac4bcf844600c25e6c2b30f412f2e2f286369793244c37e883912ee1fa25e3c181053d2f1641c88f109892f0e3dd8bc1966225a25dfc4f50f452ef638c8ae28ea31a7c3a84bbb8ac22e1c5dccb0d098923d64ae88f4976f25e44784bb584c606e25d9cb0112252de62ea89018736187247fc5df0f0d215e2218b78905b259447f4827806a20b442b456d90a6209c480856c97630cfc3a485a2975f11d42d14bad97361f7a5d5c91d12f2232a5d4c7850d2d2e9e06b8524974b239c4b6890897470d541de4ba181ae0b9a5cfc6db00612e7638787de911725744454b9b9662244a5ccc24d064d2e5e1c1860e96e31b7c5b84b958c42172c3c34b9394ca23a25c8c6fd171f173430e4b8d8b9a18825c5c5cd0dfa187a5c4c1970c712b0e13f8ac2970f15843f14b858e661fca5c1c3b10c6d2e06598890696ff093401e48319062242a5bec6490f392dee1c8861c96f311143ef4b77963a1f7a5bac57109b52dce4b6891496e31b840184869922221a22bdc57b0fed2dbe330879c8c4b1c1c3124b6d86fe12d25b5c83112b521b64b2886c96d3256c4ae88ac96cf20c44ad878c96cb1f8c22887e096c70cec29382e90fa121be4b3886e96c31acc57e4b5f8f1e2ccc3f14b5d898a113c3ef48af8e061f7a446c27f053920ce4468339106622ba5adc95f1246187a5acc2ef0f7d2d5e419888c96ab160c5a9c40d0a492d463728030969f1c7c3fa4b4d876e13825a5c96d12d52d2627387a2968f20bc48f4b178bc218520dacb1703692d162c384e09687103c2924b418a76147a59fc4ed1609246648c88e6967b20e44bb87e0923320bc476c9590f1d20d641a88ec91d724644a388ea9677233459cc96d11cd2cde37e8793166b1f84599c957166325e44bb4b2f8c3a2cb6580895696572b143c84b2992b625744a14b278b0a1382592c3990c392c8e2e685fa964323444a3895e963b2c744bb4b1f92aa221244fc839113d2c5e58b888c963b20e44ab879096370ec45844b198c861e72469c83511a52c5e419895f0f252c5640e886d01912c4e36787ce962313f43ce4b0f873e1314228861c961b23d44ae897c96170ec431d48c592aa2312584c4e509b92c1e3248b05901e1e72581c3b109e21372580c97912392bfe1b685fa95fb17342fc4ad7885a2b5a57dc4e709b52be646a896511752bde309861108721b740184af58c26184421c838695e7118c5724af18e6a118c01e4aef83ea1a72576c5cf0d4219f2575c7170d392ba62e786a90cf52b9e4b4892792f2249a572c25100792b8e40187f295c3173c3424adf885e086c0184add863a1fea56dc6f514412b66217852295af10bc3e64ad585aa147a569c1e505c52b461908acf863e00f2566c5e90f0d2b2e2f1878695931c94563c7ff0fe52b1648a896d12b1248e4a3892294d729ac0034ac3863a0b82560c27f05c12afe190858f0ff52af6170812b0a3d2aee0078ab981ae147a55bc39108cd2ad61b385f6956720cc48c4ab18ef20db42544aa7954e23c2557c58b155b162401e4aab8bca1e1a554c81f000d2a9e41c88e4954b1854307865d02f52a8e2a4803095430bf436a4a9f850a2a76143800e95371a5c34e8227153310bc0184a978ffa1fda54ac40900612a4e06b800e95231cbc01e484f909e210e014882110852a3e127803c951b1bd430f481b9036001a545c5eb081e1a6a544c5eb150f17b40074a85800e00a440d896510812a0e3fe87f294f729ec4264a8184fe0b7a53fc83914fb255c3c54a7b92ca237253cc31d05bd1b5636b86d5006129de2068a758b12146a539c78514b129c61d884d894df0e9c536c40b06c129ae01a881f12ce213a534c84f0069299e3dd8a65906225ba531c94d12f2255a530c35906ae1a5252fc2af017d29760c8863a94b7021426e4a59832e18ea52bc0f10061) (q (ReplayFast.packedGroup 6 0x254c3c144a191c612821a9c8b706a5215645c835284fb226c13e4853913a09f208cc8750231212e4398118806b215401a484790a600d2014c84b0051211642280289057211c01440079056001a414c829000d208e411800695df17b45774bb38b9a2eca664c5e71991315e02a8c569ab717346ad47e58f621f926f3c6f516f118962ea86249aeb0a046ba4d95856a3652600c5e918012bae2f28aea9bcb1ea43f04ae98f562ba26f1c65b1939367610b8d9c9a7710ac69d4de18cba1e8a6efc21504e1377613f8d769bb704042ad8dd9805e0c126ebc40d0a353756206869a92ef25dc3f04dd3881a1a526e8c76d08b21dd26e7c3c70e99373620685e50e561a526e5c01b07f1251e2068466925b251c496496b92d61e3a6e4c4eb09b1371e00d80c09b8b255c5988c789b8705e43084dc1850e0b82494c96d125125ae4b589589b7f04941704dbd8d961b340184dbb8daa1f3a6dcc1ed05bd213642680349b6f086c0fc495b8736256a6dac4370c2936ce2b387e28adb15b401a48498052240c4244db18efa17da6d7cbdb128536b607f85c09b571eac6d4c6a30f7932fe23a8cbf189935ee6bd874c9b4f31e46d2cbc119a9368e3d487bc903f207c0034da187221f7c2ae84e097532ea416f48bd92ce22f26cfc04d01e201ba6cec15902fd366e0b0815f05bd36664bb874e9b2f166c3aa4d958036142405f4d9385d225ae4b6896b0f79364639487fa91e323c43c547a58cce13c43d24d8f8e0e1f7a6c6c47914f729ec01a4d8b83ea0b7a682c2871a0936262c287fa9b0f09546c2c1810395256e4ad861c9b0719743cf4d818d6635f265ec74d123b32f448e4d7f8cce3272662c6670f45256e3be84ca91e3255c4bc88f112b625744be8cc50fbd35f63a78d7b8f7a2d2c4a04b9f8702183a54dc2e705be03cc54d46e98dba2e7a373c6e7005e1ba26bcc7ab15d923064b288c09aef065c14d4c538d42173c6298c789aeb06741514d73805a00ac3754d718a8a1f446b7c51f0a36089c0798d6d95ae00c26b5c39b0f1632142664d1792de242c2988d170f7d35a62b587e298cf17a46334d678ef61dfc68a87e09acb15642ab80308aa7154c2aa80309ac700b401782fe9ac30acc0428d61017e0f9426e4d6181ee050c08f84da9abf04ac1934d5d88ea1bd4351874c9ab71e3459686209ab30bbc4ef4d57886a1232606c5cd1819253e4a787829aab0f1c2ce4d5182ea18426a6cd51100616143fb87f3177a1c9c01e8123024e147c29284e10a9235326a9c727063e1fd26a8c58d1591353e2788b6e9a9b0d6c2084d4b8caa185a6a4c7cd0eea04046a3c21f05fd351627384b89a87049c2704d41864a1fda69fc5cd0b9e28e269ec0f30a452d1e1cd8783168e1872426c965109934ee1ab8410976718745d985f69a7303f45b84c918f0632442624d3790321fca69ac03500f6214c49c88629a670db4698c3cb167612a2697c16b15f934b635b85f89a57200c3ce4d298f561aa43dd4c4d8f523132693c7a90f7534960c086209a47098c3aa49158bee24544b689411905348613f82a29a3f1acc1b68b938f762e4c25448e992ba23a267ac7a919e9245e4ae891690cb25744324d159a2a25fa68ec6930a49346e131833e919f25744674d1989ca29c268bc0e50b3d3456491861c98bf002c0288c5e9a271ebc3f04d118d260b9a687c6f50c3934363a4833e9a170a0c06c4d098f52303a683c5cd0d66307267ac96d19e9341602882e09a0711d409c85a49a031ffc38f87f299ff131430e88f7924623da67ecb330fbd33ee5c88c990fc533e664c87de99ef190c31c4cf592d61eea679c15b0c2933c614a878699df1bdc65f8c7899db25fc675c753128b251c4a24ce98736339e23a83ca97a31e2c5e884a899cb0c343f04ce387362e3a670c6fd0736337e5dc87de99bb180c3c34ca7994e0ce2428c85100692cbe597878a99b719043074cd99702167a66bc5a5121f24444874cd58f561a8c3dd4cd38016035c62f4cd184fe1e1a667c7190ff533360b2878699972b9c33e4cc98c1e18b41b04cc78d6617da662c77909912d663d68b5899870c743fa4a678f1a1acc5334cc1960225a265fc74d12ef25dc65ec979127d32ee39f869499732f043df4cb78f7632d65e087de9967299c3c64cb18dfa32be5ee87de995b2d2c4844cab85021e1a654c6f50baa1872653c2e90d3e1f3a63ec39118f92fae0428bea865b0cb42cf4ca58d1e0b9a63cc7af18f1328e34f85f69943326c418878a993f0ec432784f107f1327627887a2993711d42ce4b47968e253a64cc97d124325744904c1998321e4264bc5e50d29325604280be90730e6c23a84c511e220e4483859c9927002400585ee992323cc4b6894e954f125c1cd836d098a2a9c2544c8f8bba1e1a646c2ab191704e43c7859f106320c44ad4c8985d21efa643c1390b3d32165db89569907098c3a74c81892e12a263fc15d0f0d31f6379861c98f70ac46024c798dee1f7a63bc2b1053d31d65f38afe98e70ba43e94c71892e12aa637cbe70bf131b63c98ac50bf131ae24b8a638f06298c3c84c69833a18fa633c19d0c75319629f87d098c704e45d74c618b9e17e262fc4110a4931763ff87ce98b71ffc3e64c5985561e4262bc009001631562f787869167260c19d8837906e22ca629c9771072244c2fc4c518736) (ReplayFast.packedGroup 6 0xcec45488b11662243c3f085a50de63b3c4e584750dee26f477689c89cd7270c15389871c8e3a8c4e08561092e2e1c7358bb8962f3c146b78aa304461f2c2a584f51d823b243ce84d908c6190c5d18b1707793c163e887cf1dc31b945514ecd8f62273c4e189a105720c34766878b12b2257c4ab896316722d5c4688b31106e1f843f18b8708a215742b389c11c82129c0b6816f1042095c19f85991276306609c898692773b7404289bd09c20db41c883ca904321345348ea51dee3064254836f06ce210402e881e894f2ce45b98ed914d200d449d8ee11e0a261c09c833b05da0bac76b805b094e2082782cedd13793c0e3258b829d9b26844e28e410f1e255c4b18b31106e1f843f186f30aba3b343e787cd05d2358c55183390432087c13189cb0eda1dc432b8641091a271c22987070d3227221b2c84d14d23a941b28ef718310d9602f805b10820d9440f4f0187fe3bfe45a8a6890433bf443a85fb04f2208277ec5d30ba2207a630cc6113913bee2b08ebc9df3289437b8a229def126424d881e9deb177c3084ef382be07da778c55d1ddf13d47484eed96261b3c2ef865b0f9a18441118aa29dd7149c1b18bd09d9314247644ee9892e2872773cee309c23b962c1803c9dc70ee401e4ee186da2dcc59c8aff1db617f42e785cd1d4a1adc3894edf8dee291276ec4f31d213b6e1b684a90efa2bfa76cc233047606ca76bc84d14d22104752836f095d0d9624c836509513b5642b859c9da7242464d4ed186da17f2766cecd0dca2a8c6b74ecd9ade152c5b88ecc9d9f19543b64ecd8daa3b2e51886f7145d3b2632d879c9d8f14247274ec589e20fea761c2b30caa1e7a760c4f509b61364041807f01b2149422d835b0822003c36a8ebf8bda07ac34b4ebd892e132275cc131067514b62968eb89d77125c3c14eb9826e167a75bc67d08361a12740c6130c1e055c7404eaf8bba1b1c7574eb58bbe1b4c30a4eb380260f42758c5dd1d5f19043084eab8d6a11cc3a64e578b9e1c3472b4b6792fa39045b34d6f8fa235bc3e64d718a8a1f443e682271ae23aac36786e3006203cc07e8523097a3ab622e8d3a9d5715143e887cd044e35c475580fd00622b5c291804d1c213aae1138545097212f427e8439071200c41ab8d3c9d531c5c31b4ea786aa1382752c52d0a52210a253c77d094e17ea433c8d110cd3a8e27a8bcc9d4311d473a4e9f8932126c40d4e9d8a523a1a5afc30d05522d7a74dc9bd08ea272a74cc6c3005224ca74bc345074933be350847519dd3a56273879c9d2713a4748c08509b53a3e1c884d89d1b06140c18a6a9d1711a43b84e8989d212d2743c46f0b393a161b18e838c26183c740c22502f539fe36c876a9807300c2464e7d84c60ce273dc0850539062e0dc81b70292062a73cc93f1ce939de23a897f128a39d613187529ce7290c23a89f29ce323544204bc5978a255a737c837130539b6235884e9cd7190c32d89c71cd30e6c4de4e678baa39961cd8cfe9cc7190c32d89f09cc3175438388a112f61f7a72fc463077539762ee86430c6d396e1be83609cb31774307425984b21d4a72bc5f914d21aac4214e55862a0c4c4274e538f0a0a726cbc5270fa21f34174869f0d92272c1318d97067939462808bcc9c9f193c3ce4e4d86e6001c45f4e4b8a122f32724c3670745391e159879e9c8b0a040d04e438a520dbc2544e418552268271fc957166238f618687e29c77079c34c4e398b1a163c01e4e3788ae11841fc4e35801e0d7426e4e3385de0ce2718c1f5153538be239846d109d38b61f383eb0edd38ae1568013037138a6125824f02d1389e0cd863e9c4b07d46de86969c4736f434a4e218076117470fc69d11f607da70ec64b0c6d386e3d687ab13bd124e22b84929c3311841e14c458baa3112707ce0f1c2f29243548a369c2b29245278a411c271bd433d4e11824a0362707ca491c1228da706cd3f1c171aa42fb4e098b9e17da6fbcdf714861aa45184df38bbe25546f94e0788ea004c1e74e0588ca1cfc701c0370b2138063ad87610d2937fe3d687a913cd37f62f587869bf704a40464df98bce18da56dcadb144537de35186b3145d37d606c85229be7177c1be840f097a1a5447d85230da2295a6f8c4bb01fe12d24aac54312a937be044829c9bdb085434b4deb86ae0de46b04de98f5a1eec35989c49bbf00b406c4d618d2a23ec37849798f0e12e425a804f06fa25b6140800e92cf1a5c30a88e382b2238a4b2c2b3130d25762ef86970c22059447149558a26151c47d803092a7103c2048513071212d24a8c4fd129f193c3d143d989fe1e8c0428d61161202f41ec84ba929b0a0449cc283001d24be2078360922313f4481c65b0f4523ee34a821b0d3923e609c82a70681238e10b817a91b305bc57e48a7847e377a014c8a70051001e45380069113229c4444035920600d2414c9031051235e48188d8918f240c46348479272211a415c939105512864aa84a090472554411486192aa218242ec95510b920fe4aa883e84fb259c13e48b992ce24ba45bc96711f522d64b388d69123259c448487f92ce21fa42dc96710b5223e4b2888e8f0725743c1485592ba2152450c96d129d0d4e4b68352913b25b4450487592f221d208cc8b5023121ae45a886a90972444425489b922223e23c1c9510f0521d64a6878290e7))) (q (q (ReplayFast.packedGroup 6 0x147c7cdceed09793e6678c82e90a8a3e6a78fc5451f3122a64e689d10f622684454898716be270c78f89d09f3327344e18b1d1f3122a64e889c30f1e258c41b88a91e330c3478c48a98a4e255c5988f99137a257c4a287b105d203b474a89c91f36272c63c86f708ea15943f0875304be22a27cdc6d90fa53e663d883831f1227041868b869f2f195440a4f9583c20b127c9c83f10893e462a284b49f1b0c241858a6a9eeb3dd41e54db58bbe36d47c64f8f88e610943a64f8d8bbe1854308875b0cae29841c34f7987263de27c5c3831f13139425a4f878b9a29027c2c4e909713e0e2a284b89e573cac09d4f818a12240a7bfc6110c2a196c1c34f7d8cc21e8a78dc975106e3c6a68ac70f073234545ce4f7b870612ea7bcc49d09893dde35c874c9eeb2edc4654f738c861e8a7b8c0bd017e03dc0a14f6f85662efa7b6c49709893dae043829c9ed3021427a80be929f14244a74f678a12193c7b2c2b30f450d3e1a783a29ec71a547b0c7c50a3529c62788a709ebf17943cb86391ebb0a243c3404380860b327adce110a453d662ae851e9eaf13f46534f559a8a3d4e776851e9ea3116c2084f319e62146a7a7c6c70c1d3d36471869a9e970edc0074f498b96187a7a3c045058d3d16239859c9e870a0c3c34f418c82177436c86109e7f11c4352874c9e7b0a0479dc5ed0f0d3ce61408aca9d2f0f3c74b8eb29e6f004c1e64f35824a015a799ceed0a453cc609285229e57211c43d4f278b46107c2cf4f13833e18fa786c19905352f2e5168bcb145d3bb6078804d00d93a5636787d29c7b39043c749799d4a29a2454c7dd1e5a1d34213884290cf1b3c30a42598f6238f204cc8a9057237fc4e88f13137e270c4d089791d2a25f44bd897f1306219446788f512422d2c4a28f0d0a5e14c4433809882330bc43de82070589026641b89bf1ca2261c795879f0f42139c27e89c1137a004c7768f271086211442e8f2d04b229a403b812f02320264630806284b33cc44e584750e0a0962798c6550c9227144e3839b0e222e3a796c315062629a2793c2f10f7a1afc35d89c50caa272a74ac8a9057237fc4e88f13137e25e44e18f271c7a219e293855d0ac2165c2ca89c109ce2bec74a8d4509b21e8425a807300b20e4415280a506c60f5c4c389bd0136219c1e54f279e2626fc4e18f27130e2d644ba88371e5a38f2797c6bf11b13cb62b089c109ce1e84795c2a51e530c3478d4f279e2639444df497992f225f45b58f218f1627324bcc9cd11520ae46ff89d11e2626fc4e18f2112f238f2792c069020525e64d082ad0f1e257c5ab8959113a2d2c2ae85670aca15844e08f250a4e14bc29889790fc238ac534886f10860bc43de82071e470b14164827b019138ae1568f2292f30c4c534884305e21ef435f86b1041a08444e289c91c56177c4de84e512f13c964d082ad1e213c8e11987110476271c0db8d19002626f2790c9871e2626fc4e18e3d1e3f15742b08f1d9d262702789c9a11e260a9c78e89c3130e2734295830d1de23c344bd4ef1970e1f8c77889c09e3b39047894f1788521232789c9c31e2627341868f1712d225d45988837170e1f8c4e0855d1dde261c78dc2ef1e3304e419d495d92ba1e1a78bc9c31e2b14ac5ac4f13938614ac788c78f1e1f2564786cb4b16b13c2e5e087e2821f280c37e8a06808b043c02280c89e1305ec783c15b0f0d3bb62358397079d3b6e29b882b11f93b564b9890f0b3d3a1e2978e869d9b1334262804900f53b0e020849f09913a8e2ef86149d3711ac2d14e8b8f0a18e26cbc3830c2d329e1c184b498c3127c02284c898a70df425a487190e203225dcc10b0b3d2d762b48b5c96c7113c2624b178ad22ee45ce48b18aca3b52454c2b913a226844e787b1115226fc2a28d711ade27342ae8b5e9153273c3d889c313420ae476689cd061a2c5c4e288a9054a0a9c4c38e471d461e844e085090ac2125c5c389bd12fa25fc4c1836d11d223d44a28837095213142938d9707361f443e689c71ac6089c32486ea91531ec445487e31302260c487883711622704751898702722d8c2cf48b1892e1ec445487e312fa245c4bf8945130620dc4c0890f12f624a447a888b11d20ae4262839118c21bcc458816d02de314c4e582630e0a1bdc19c833f13920bb40988d971c5e1672629cc530f9e1f342938aa30b3a087c7454c53922e1a7c3648b711392036c2e78c370bee1e0c4208367194d22c637988b11396098c62986fd036627244e381811a93179431f4c6191ea125c26288e9122e0ae463089cb116205b40b78d490f9e1f34174852706760ce42ce8c81026204dc12b844106de213a6a4c9170d3e1b245b889c901b6173c61b867b108217dc3c18347194f09ec40d4c6184c6329c64148b191621f3434f86c918c12cf62e789c89163149c2a5859d1db62dc423489bd0f9e19846a448a98f6215742b089c11ade149c2a58aa31d46261c09c8e9b115222c459e4e9b867e0cec13182e913962dc43e748b18de63b0c3e782e9043e0cec458890f0b4a11a477687711d353bb66a784f11c9e3b3e4e58ec98dfa271a761c6d70dc23b064e486f7139539ae02f80a0962f1ec44e182b91e0a0ba47358b170fc6260c41b833b067204e413189871d86272a58bcf051ac60ba42ae856113822c5c6b789870a4e2a8c3e58139043e) (ReplayFast.packedGroup 6 0x24845a5894515fa17dc5c583d90f761ef41078149084603b46e7c849110205c21e3c6fd0b9a1ea435983c70fbe25f44bf8917128a373c2fb4fd589ce13621e3c3c70dfa17343d486b31286250449f891716962cc457e85f70f761ef43f0820f06d603b47e88fd390863f221e3c6fd0b9a1ea4359874d0e9e11c41e385f712262acc59889710fc21eec3de8fd11f9203b410588429fa31bf4359823904622e2c48e874e9f9f163439987fa9f9b179c7e5c5e9001d3f262268fc7822e29a27e2c197056207427e1c65f00360fda546c5d515193f06304860b0879387e3c28e1e9f7f0dfc7c44fbd8e2e18e27ddc4dd08c22e8a7dcc36309693ede1c28cda9f6b20343e842038296080c0f04cdf8e060e5c66f4f299e5225c25e2c78d092e2f127d9c0f91f63089c17f4faf87ae0d541c44fad8a7612e27d5c35b08b60eea7d4c9211e1b23d47864fa78fbe31e437e8a389f4b237423b4fa38afa15e401e4f6998623d7e5cd8c7890e72acc4394f29928a1d3274bc7b1062633b638287e096a31b8c5a84c7386da30c2591c54f097114762ea88a0894f11dc0d7c02911c103162a78ca6813313dc29d8ca680c70ae404c89d11342270c03180c519da2c8c2ae85670aca15844e081af0a3a2d644ba883719f6129a28ec5270a5626fc2738d4515f612d426c804b1eaa020c03580a501b2356c28e845b174506be18687b1035e13c43f084d90762271c3838711139229a474b8975106e33ec6394e9796b2312c293852f0a56146c28f8843137e10240ff8a571a892c8e18682ef0f62270c4d087e312fa25ec4c1891712422d2c41b8b590f7a149c295869f137e33ec4c38501096a0d8c74b89651ab6271c3d1865516462712786c39b1de318743be84c49d2f261c2938501097201ac03384b50de625946ad89c70e0e2724530800f0bda1a5c34a81eb1529356e32487a299f70a9c79441af92f62d2c5ac852b137e14bc29387b105de1ef46258983106e25f44908917061a3d5c27e89c5096a30d435f83631392210c0d78cfb138e2c8e2e68b230c3e06940d3833899f71c5c67d41af861a1bcc67d89c70e1e1c445918a6902620cec0d7833c99f73d7c4a84ced80c61ed440a809898e73bc44c34c4b8a620bcc3df493b85023c32454c90b1a2e3a1c420484b85e21aec3de43d997161acc6258afc82ab32b43dd40c580c61ed4409809880c727443d889c3134202644e780631012272c1868263018a15742b385650ac227040aa89bd08ea0f6467687e087b320244e584751342270413189d10e0a1bf441388c907b2129e777898687b3032400988ad119e3a5a0aac26309e213641c883b1138e1bf43f0897d1306248441b8b9101922714096c98712ca3e02062c9a104c60c343d889c30fc625f44bd897f1302260c47a889d128a243c41b80c9130e055415280c5078a11d40108c470ea61a7c37987050dee1bf438189c9138e179434b81d707b204b409883351ed2214416289c110c21e0413d807b09910f662d0833d0a4e31ca062c2a513860c3413187b10fc6260c41b80c9130e25fc4a2897b113a25f44908917130226f44a78f81138e271437e895d19f617347558b8b19061d4c0d381850d6e11b4591834507b226fc0628131067a0bb44208e9f103609ec3c140c588da06147178e8d05da031413d82c687b326f44e184a307b20dc44e088bb109a206c09880c700f2212a0aac30d0f621f8c4c1883712fe25144d0826306720cfc17682eb0262055423a8c470ea61a7c37987050dee1bf438189c9138e29a42f286971086238c35a89c50c8618420aac30d0f621f8c4c188371342098c19f813106720bac17680c9130e25fc4a2897d111626f40aa875308e638bc421883d002e06dc0c28965129e271a0aac7050e0622a45348e2f138a210c35a875481930a9c09c833e80c7273c4e887b11386268404c89cd00c626fc064878b12b2257c4ab896112c62d5c4688b31121e20dc40b8e41061a2d7c5b287e1170e15742b386f3138205544c38085127613844e383910e0e27243648fa3138a0db46ad84a703520f327d1c5df0f0e1a541408283081e003a49dc55d010a13841c883b71f4227141b684a712760f342cc81b1067d3e862ee8713929a1e1a0aac30d02723c6419f82ed05d6095c5348ea5108611bc2d240c9939a39044de89cd138627443c78957166203244c3830d0f621f8c5c3855d1dba2702064c9cd1386273c03189bf0f1e258c41b89571662257c4918959113a2ce44e887b11342026440b8743061a04e478c87e316ca1f845c3833f05da0bac2b3825706ca29a44138001000a09e443788c9127a03241d082cd03ba05540a786210e253c7e35b874e92bb17640c1861e91531bcc37b86fd1392271c2f286cf0c8a2572031c9cd1c8227344d088a91e3e270c3c58963106e258443489571662257c5ab83c513a21ec41868b5f16ca1f845c3855d0ace27042a2851b00c6261c2748f9f896a3e661ab8e2b88560e22031c4a3002604e478c8e2b0142027c1768a690082216c0314f1f939a26f44e887b1138626845af855d0ac2270478ec5450a3e13947c18edd1dd922a64e68e41139a27444d088a91e3e26f43c7895716623e644c389d10f62270c1868b5f170e157478e4f9993861e3c4b1883712be23444e8808f1f32272c23a8ca11d6615741b185451f3b)) (q (ReplayFast.packedGroup 6 0x14d43df515f8a660da425450d984b64362722c29d1c8a0a828aec31d1119456e24b8bd0a2b30db45e8515785521e428aac059016d454e15b829ca2a30bd435d896aa29f01dc2b584c896c711445b14b5d976e2cc45ae4bb580260a9c5da4c0f8d66303a8a6c7ad05de1ef28a5c44308a21d328a4c40f0a3538fe3c787b11c7d451e3238a58a28b098c1a05143801601b28a0c3fd0a3544fe1878311209d44f63508c6ea0db41b42d1513b86ba0ef21e1c35d078544e6106833883870a8c0e1829ca26f1e2c56285fa9e1f3c3c3c5513581ae0b92899c6a90bf144c605a8070a25f0224270512d8f1633d62958cf512b144ae25a9129897a449e033850e81c7038c0d7c1af08f130563598c1497271a8c5c95125924625fc6264e65892e3992891c50909fa01c2890c13919b1447e1ac838ca23b035c291511b9aba14ac4a08b4b19a9446623a836d0e9a3f742fb51178a56304e1b68c0d0bee1de4609511586b20e22889cb7311e544461ac8d0ea21f2edc59890590e0644363bc87dea2170eec31b4bd386c62f4c3dd51098ac23232883c3f91fde0fea882c6d106f61a542318360a207198c880c2b10f3d43fe350867a9c572984715507f853e41fc14e50fd83ea1a6a1d1c5610fbe131422783a299db08c467650118f761efc35c82f3108112765808bb71de21314266870f0efa127424f90109de32c045db8ef0a1f7178c30a50f98b0e034c28f50f789ce12d22aac43b020200c22a9d0f30aaa154c5b890f585f61f3a879c7d10f9a0bf45b850f1891613dc2df50ef8c9a43b60ca863898871af4621446b9d0e16742cf846b01ca213a875c59716d143a63f08b65210e08cc53450e78c7218dc1d5819d001d1b0601489330d8143963c68ac518614016802851ea1c711cc29490c0a1c326f44e589c1073633fc86fc6f5139143763fb8dfb0545436e1f58bfaa1b3098442750d7820203d417150d594fe379a869c4bd21a303f40364d0f88720e22615c5d5073630ac68750cf86fe433625a84bd09fe01b281bc219206d40961559024a19703cc06c50c98de618fa863c54f187d431610b81f69f8f110c7e350c38ad60c443f350c18ac2167285fc8010f99132e265844d09912a160b7816d150942f633090b49c9f140c727425d8302097285dc7290fe942e63ff87f4a0df004c759906f079942de090808ca16b140c3ce50b38b0e136a858c3bd09c1097612e816f036542be1cd90ad86da3cda855c569173942a63838d12a14f11a412a876ea14b095419c50a38e4e428618c87fa978f01cc5e3509f8a7e1f3284ec83b0029426e28283f2a13304c4427509784b638ba84ac4f9100a1e82849c311109d42463ff87f6a11f14ac6404fc58ca23f12846c51b2117119434a50898e5e16243fd5087821604343f15085848609c2841c7fb0eb61fda840c08509de2dd283fc24d0341364e2e5861f05be364c48f507d849e068283dc3390f7a2d2c4555079906e39f283bc6f7205541d609481a1054541c611c9070a0e73f7c1ff8684a0e308bc19c48678bbe219a837c44108f540761b6901d183941b63a583408a3b1eac28e506b863e0b7a834c2090671419e38c8818a0cb07cc1734f939f260052831c44d0c3941860f9869ca0bf07cc18f82e6a0bb07e4172505b900e1fca5b4c78f16d20cea82cc569072e131282bc6f71a25415641588fd0a71414e32887a290470d9c411502da05a1f8a828c55f1d35413e385884ca09b091c0fc4c85990a132a451c82b1145412e29987ba846b08d4426444b889641261a383fe9773158c5dc4b5b96b61e32823c87514f90c563d883151b65411619f80e50671410e40087f2a083107420f8c80a07f40f419d80e701c631c281ec0ed01d231c281dc961121e257c4a287530666169281cc7030aca1f7a81bc2d303ed337e2b48cdea06b15d43fb5033905e1ef2818c1f30d2d40be2a284bca05b2d942b6502b8f623392781c7171e0540a6095812505c5409e2bf8ac8a04b04e419d88ad16d63162811ce9f10fa05c2810c9450e9d407e3d486fd1af940763be84aca03717143ca85c09073125c41c50199702326a80bc62f05414056149863ea027055464d50118c4201dc746500f8e4e403619187f4a017048c292500990ea25a2803c5d519fd401622e8522a007047c0a1500189c612e27ffc6d30da200c27fec02d00561bba7fdc39b002618847fccbab079d3fde1ce839f14d52f3e3e787cd0c2204045e74ff585f60bf46b2803108721f327f9cd710a8a1f443e682fb05fa10e40184feb84463faa7f8c0cf0a453fbe1aa83c29fdb122c2e44feb81e60c127f4c21b05c93f9e170821905cd3f963a68fe396521e327f0c11b0b813f7e11a814f03bd3ee62e58fb90bed24562e786f712293f765b989409fb71ef43dd82f705ea107c2534fd19f5a14ec776851f12a6148a754c5bf0b92047c0a04873882e0dc21ecc8730bed0f1e2f28ea886571ea435985cd0dfa0f643f083c70c3a247c4908b4b12861ef4195874e878f1bf43d483d90fc23f443ef85cd0d660f1c4a18941122e2d2c57e85f70f761ef47ecc42301da3f5e1078fd2878f1ea437e83d90fbe11341e387e11fa2045c2e686b30e9a213441388dd11923f5c2fb8ab312e21eec20f859508ed3f5e2268345083a0e842b0847687b31bf42e687a90d6625f44bd897f122e) (ReplayFast.packedGroup 6 0xca419a8cd9170d0cc629587a90ac225bc4b4897316d62cc4487878f170e0cc42cf52c9807600c420692c704e61b9c11452c78ed21d8411452c58a3e146c0678a94a5870acc158801c9b730bec6dc52c18cce13f495fc2b10f454af61558996a57713f43308d2aa5730c8c92352b782ea184a95ac70719f23112959ca170dfa284a958c2630191397e31c8e5f0c754abe19c825b04c61d1c0c481e10c3e1dfc16241f183e200f2531c5d514c54ab639a87f4a55706740c78670a5531d9c2e152a78c8a2fb2952c7d325470bf4950c2fb00614a7e3e887cd05fa2d4294ec7ff21e54a6e18e91b10ff60a8c1578dfa8aa720342a94c0b8fc22d946055139842644e2834c20f20d14a660f482dea52f1e3494acb3320554a4e3fa87f70496119401e529185ba495a947c71b251b1c7401e528b95121a5434d824b0e3600f2944c06723314a1e3258721250b0ebc31e4c95855e3252941c6c90d314a062a38543006149fe07d84b8a267173c899527d855e39ea93dc5e10bc6003a93cc58b0079304e3548c12a4ef1fd454782a29a9f203c6a752758a5634a276ac1310ac63b52939c64f07ea0fc4284801ca4e31b5434b526f80622a8c203851aa20b0a7c31d91050c7149b622f926b8a4a2c9c28d926981ea47a26dfc12b1b7d499e25c84bd09ee0e222a6c54d0aa200c28c1c6fd23062e2a932c5430a45498e52687a9149d31b63bb8c6ca4c31a6c34a824b03ed497e397925d864a00f278fc2611e3d496634a92590d31496e38c8e230d321fd492cc5ed24af09240fb52558706329c30786131be210ec1128030a21b248c4bf892511361bf42b0910d183523de47b84cc9e6b1e140948f34a4a71024018854124a3032c28f524f8ca218e2585c6531615493604482a29c5305d4714524b850a003a924c00b0119491e39a87faa3d304848f4524581ee0502921c6a3139149062b38a68a47f04ac91b48fd8c8218e2415c36d079514de2e78c350d5234a438685f9188603b4107882b108623f453485670a6d48f63228638a4770eb426c52398e0e272291bc1230a3d48d61929233864600f2918c5d50cf548be0348056a45b1c943f9522b84d21dc2914c18122dd489e4b7922591d23202911c12700ad06be2958561154e125c3d4897d12f6260447488f51696243c6408c71098a349c3df90c106de03a41cf86bf035d45e63b9876d08d21a7c8bc859ca443114c78b521f81a635d4007521d80c626ea90dc32b1395486610a826ea42f125c2c289c0a42b075c33e521389e240da908c9bb241f40ac5e0914ca41b13b426c520b86da2eca904c19f0c713c063d58cb51a5108b62958d2912e224b46bc8ae9128a25bc48b86a90b9e1eac60a8c370e9a1d3c1b3846d045a3c020a9c15303c1481e1cd92058e0e2eca901d14d24032f0412c51ff8b9e382a8fec40d23f7103c1dd51f986da47de1cd8bb2981b125c60651f5885a10428f9c5250a3603d406c51f18056156a8f7c9e10d66276a8f6c7bb23d71eb44dd51e980a203628f3c7f7220a1fca8f2c9f119cf0db467351e3939626fc4e391e19a0e26f28efc2490d3947762e685f6a1bf272c86f89c68867476c292851b01ea10cc2ad51db88a610a424851d98606149428d80f5086e156a8ebc193053547560a1814501ee006c05e51d381fa0c128e8c2b105ce057c0d051cd864647328e7c58d0e5e1fca8e6c7310fe93dd624b839b06da11d47ba8c1aa397094439d51c987ee0fe4218838ca38f446c51751c58486074a882c12715e5383604584da922b1a8448a4c8b8552322a201c5eb080537be33a8e0c8e730a0c6f747378e6e00ec39c4c138b9a304a5c9c7ab172504663d681189b6b1b1c6da4e618f5e3982201c403220937ae1ac8deaa1ff173c87f4c4b8f5a312a7dbc6db1f6d212e3d6884a9c4311947104c4f8baa313a877c72321dd389e2f48e26a1fb17b487e51118e523522439c4e316450d1e1a3887294f309fc53c4e5b8bc2396a779c2471de540de22d91688c0b1814888416582ca40da862c1592189470e1fb845507f52fb65f6803ca16f014485b51c18a561e4c4ac8b3916964702477ca0b14aa3bec50d486b90d623ba8e0c7bf0ef212a28dfc2b31f0146f61c184bca377255c59891b2a3730a143c351b79a76146a6d7cdaf0e9946d623a86f5197a379a73ccef11cf146ce2b08c78a36309fc18e829aa35f13345868b86a35b002403651ab8dea1d328d4c70112f1305e2958c171a4d469e4218fc6a34b15945ce51a3831e072a52ec3bb14b94686280919f856a1e8a8cec2870f0d445e13f88fe9147173488b42f991460be28cdcb7b07e5466627f84b8a32f07d434b51958eee17da6d8cb3916e636c28c9c18f0535464619d8341046209928c7c36d0a5630528c6c5d3029217e28c5c6a10e9d44f62e7913c97d31c7c5f451898e22379411c916ea30f0ba441787bea30b25642e68b730bed34964908d24a30732643f34db19b6212a28c0ccb90fc145fe2958d26a2fb1e6414e517b80260a9c09c826308ea168c485890d1116233c4a281b91d6617d46235179995a349a8bbc5011ab545d61b78bd0a2e7109c21085a4a2e3082c1324e9b8aca3a6a8b7c5cd0c3d45b635b8840a2d71b243e949778dee25dc641516986b60ef28b3c6c90f994596073833a9bd70df46f551638fc6044c264516185ee)))) (q (q (ReplayFast.packedGroup 6 0xe6c707911309993ee680282d10fa609c41838363063a4e8c2ae845d21fa4e749d08fb90c9a2f7c5cd4fb9a00a0b449d1845d21fa09c418e857308ae11947dc53a78f164e965228a3323fe29429d0c7a90f5e291a7dcc7d3007600341b18fb9005e0e2432593a0a74709c480282d1063a003428d8405081a0e24325866506c64e863e9830727234e745cd8e3d12b2255c5b98b312722291c8548a3ea7234e449cb939f9bde27225cdca45146628f452890a9173637ba9ceca5314aa1e2c9cdcac51c1d4e666f29397945e1c1c5165395900e16fa931ca5314aa28349318a2aa7271e2c51e5391a6ce1f829c1ca53226e28da7dcc26f18ff204c3b84271850a2b2c14282711f722b3480282d10fa6033c16e831d06c64e0c2ae858308ba15cc87e93910cce0dfc63f8030a7234e3c9bfc9f926fe29329c7cd3f1bee4d9c902938d1f4e25f448b89210bee28bc5088a2d1bce27ba9c6ca2b13f629245208e0f1fba3572902cdf7149e28ec5218a31142e4d8c9025383850a09c480282d1019e0b74006851b080a0e24018866718ff31fc9c1538b94aa286c2b08a28a7134e1c1959359a6b228429c3ca210ac2284a9c2ca4f142e1584512538380764e0613982289f733b7c7dc537f94aa286c5238a29147e4df68868de6a6f701cc14f5379949e28ec52193630e0e401a9bbca4f14764ad4521536394760e6c4fa4fb984e20c74006838d06060e2c21883d70c9e4d8c7dc53758f5e4ad29b9c91514714dc65268a551436291c51a8a290d4217dc5cd91b29a7f34fc51785d514594d8e2b985830a460b442ae87d3139e0c1c9b189c726db274419589c4a6a74d4c50e53678f521eac5245363a6c6281a964d2c9149509c676f8270a37746ec3c553539456423c50652c9948a28249a98a26a4c714ac5e84fb9a1fa1cdc2334edf8bc63342138c31d001a401476f84050a32114c1c483eb04e24b242df4271863a09c480282dd05a23b7c22d8519001a10141c480cf00620fac26c840d0fa60a141838363159a19ac0b98229038227340b489cf1bee498c3c58df712b24d9c5b98e0f1f724d649aa5263949e285c512856124c54d8650c8561144d3b7e138900505a21f4c06782dd063a0a14183836321fa146c2ae85830ae64d841bf803126b60c1c2ae8df71dbe498a9b3c95912ae2dcc5988e0f0f523e9a76fcdf70aba0c1c76f816b26da383c2fe87a917be28ca76fc22904aa4db470787a90fc625f44bf8b6b128a1e2c76f874ea4c7293c5218a3124c6173c3f18b9b0bed4d8633486730bd206440b4816b26c24d9c9b0936d1bee383c9aa85fd145e27bc50f936f8dee32fa9b6c91315662cc44af878b148a415c5294271863a00341b1838d06060e2c01783ed04e14dae40b87cca6d3063c0b4536794a2291c89e8a34a6b3158450f4271a1fa146c29185830ae60b74168935d0fa615749ad866b050a31fc183855d26b24d8c01d818f1bee0a140b485cb04e14d962958a1e84e309c40e582a526ca28cc51b8a110652287a9b2c5f71566257c4e387930656294a9b1ca4f147628c49318a17144a06bc3f15361948628c4525935f8b9e44da9aec5e923714d6e5268a55148e3da451a5359940228345028f69140d4d5e5e88b9314894d565088a17186228529a9c52b17254d464e389c1139a272c4e490d513794d3e4e189cf139a272c4e489bf0a563042964c405050a147c16e82d1019e1f4c408865b0cce1e1c0ae92c8a69b0bf401843e787ce4d2e2188386a6931a7c3dd53478062102471153458a8e35121ecc6a10b9e0f62998d33122dd4d0e32b8b96a6830a1c173533f9252247a99ec5dd09ba136c230913a8e130614384861ea677401469d8522a673151478287cd0d9e2d4499bc0f301fa4cd680285231a7612f2999c7710ed608fc10a865904dd4cc65968790a65f09ec43a4fe38552098c7f14f93826e04e47c94fe39fc6311a996c63f0c7a1774339532b8bba191c31c4e7d855239f2994cfcd0c7d4a9e2ee92a6a64f01f415b5325864a16043fd53238bba191492a53219e86003a98fc283007a067c926531d807a0c8c93b531b81aa00f298cc2e7262f091c15150b98e4e42e291dc4e524754c560c982a2a62712ec6f8806ca623064c15040a7897a029c25a530b8b5e4c2a987c653075629ca986c2af260d4c2e2d584b48b1f194c942458da25e163c2c652cf807a0ecc9675309864a021c15152858e664a12983c325260b02041505303881e1a52980c08b25a51636897858d00794bfe1dc92fd86324bee18d803ca28f17748a352f9876e18fa97bc2430ee14bd6232812b15c939ae0998e6aa5e71cb4395803ca5e31c84391803ca5df1dcc3b5822104dd4bb62c7808b0c6a1382975c40f24c1485690a82dea5d30bbc35192e784c635f2810c6a320414b960cf92e39dc61382970c8190fed0cc63938330a5bf2b1463952dd83a6074410e8270a5b700c41c284b4836b0ab400981b4a5b311541dd52d789f6153425c52d5833e0c8c14d52d38e664b4639a803ca59f38e427045bd817a02dc07781430b7a1fca929c57724a54b3638e92cb84d61dba648c4971921413e34c869502ce07da733c70d209d33663838e66990b125c642878a866b354c3fa83318e4a00f2196c197053d0ca62b087a90a560cc43df83290f1e255c4b08b31121e0cb45c343298ac2) (q (ReplayFast.packedGroup 6 0x146c02a93e0a8234d9c2ae9440985f30bc138933b01ae0b6ca08544790261dc433454458ae600f2a21c30728830d8c9d353e186ae003a617cc2f247e4f843e9933b278e03cc7c180d907d6002ca1dcd6307114e3652a938d149d50de48b89210bee4e8aa1ad43b0a4148e691c89c6a82b28cc5228a5113ee481e50c8a3d0d52481a70bca3714aa28744fd8e1723ee29029d3d39d0fc625f448b8b6b274d4fc604483b3001d4f869f08c2f247e09c4183832704a20934a19855d286e50d42b8803b287e50341b1935b282a34fc9f8541586c65052a1fc3d7286150d601d88150b2250d4a1f86690cda139c15887a0a87f0f5c1ba8b09287b022400754358aba50341b1935b286a1344a0a543ba78e12e2a1ad435097150de617923f27c20c9c1288243286600eca1b943926764f1c7d654398b5a16bc3b85437a84e16443b888131a8a50d69e3933aa7d34fa412c5433807646daa18c355077550be028808ca85b291c3838a3ea857509c3b8879510254f8699d812327c21624919542993be276c4f190e513c1509e1f4843109194f86617933b02464f1c28d842b06ae4f82a12c7690cca05f4a07c301045130be617830327ae503aa11c17d0451507e5988bb70fc64eae3bc87af13e64eac51c54179526148aa07d417185e09c4a0f827f281e0e2c32785ef19a1507e18e9367060637d418383630a364f4401e5417863230ba9e6ca49149e4fe450e8a4113f6244c5808de6a74b4d9c9e693f90fc625f45b5878d274930be61783031bea0c9c1818a7500794dc651a8a470b9e4dc28c7ca37141a29244fd8a55149e28ac2e7918e99230e6c64853d18aba15cc9ce87e312fa25ec5b58b4b0f1628245198a4514a249d45134c2f8606148c9e880371bbe30bc3278c572827432c3e94c2f806e0c0c29193d10a36504ca0d8ddf07d61574121824d04a200ec9f98c51060e0d8ca0b941f1a7e50843f1897d122e2dac3c58a33148a30bc525542194a62f9ca0c541f98a218fc88f941d9ac61f4aa0dd41b0f621ebc4ef541b93ce1ecc5245419946e29246188a4ea82f1dc4406859109ba47a407987d2a8271fbc3e653d1860609c4291851b27a2504a9e3c04d278d504e18185230a360c8c01b8ddf0aba0934128803b060e0d8ca09864f0cce34fc9e9940d0fc625f448b93f12811504ea0683030a46377c1f683eb0a3615749f98c51060e0d8c408935b282616442e480ef028203648f4804d017a0abc33594158c7e172c9f8541387d60c0c2918c5109ba014414a9411801e503e1ac8786a81b386c4f287b3148d4fde4b8914ca59328245288a19092e4b229e8c0371bbe090c12893f306c61dc432586650cc20c1c3f793d127ed502e028808d278e03029b2cd3f27fe1f8c4be897b122e2d2ca048df726c9502651a8a47185e2932a03cdf70f79501626e8590a80700dc01d93eb09a61642a00ca6522994ffe51b8a0d13f629545208e17114628aa9fec32b14954fee5ee93daa7f3383c52a53f7973639044e8878d12b2255c5b98b310fc24e5c9fad39f139d377e1c5838f0016377a9f9c3e908620e3a628c3d706aa0e2a138cc5104e248fc9d053f19bee27443f1897d122e4f562fb89c498a309c491f803d04922dfc62885e30c164f529f7c95716621f8c4e853ed89a20eea9f5c28f102a1e829f4ce6f19f54f8e6fb93e31469314662885ed27b1314601b8c51001a002499d80d9278e00b49f0d3bf07113146138800d18a24f842f1860b15a24fa401e80d50256148469d840903ea0e1c34b86450cae1cfa9f4c285049a4f9e0f78168a7cb0c8401e53e198a209c418193e102564e829f1ca470d4229329ebc7d305a2148a9cdca5527364f5a9f0c52101aa4e8618c803ca6e74dcc51d5367a6ce4e829efd15713514f5e8ab89b898a300340048c510c020e34181802d1eb6146a628c27118a2182c9eb8d3b27b200f409593d9246e00f29eecdff0f6227929edc7e30fc24e1437e9386a7b309441248696a7af146c095803d16fe09249eac28102d13146006838d060600b462853d3a7a226e452a8a371482279c5248a4f04c61bd41778d80a7a337fc9d0d3a114a92e6e5cd8a52a79f1a8c90153cd92262acc598895f0fc61e3452953c1906e4ac2628cc511beb04ac091852098a300246fa427184e231449e083eb0072002480293c709714f2e9e193c980c6279c4ed89dd065627829e3c0f101b14f0679c93c0a6fb195432e806313a6279c4eb89dd13be27649be89e0a78b271c4e089c313a2272c4de910d27714f0e03189e4a78300e4138800d00120e2401680d920094efe1f584b8a77b28d45268c31148d30ae23a8c2aa77724746ae53b9938e27044e48de71379314679c8c50a76f02f405f80f700dd4ed62ea861ea767281c24b8a16a76328142ea8a02a6af14ac9ab53af93ae125c4ea53ad87d60f5c26c53ab983628529d4c78b14893146138803b00720034004838d060600b406c8c51064d4d962fb87bb1f734d945004c518b121482138c285159609c400683631f7219841c4802f085610c453a851b0b0611942ae90fd200a0b443e982852372058c6285113922e24849cf93a298a3192469f86630cc200ec183826f0ee21e5c14f807322264e843f1897d122e24849d1939f13f2286c5238c51147d4e8e5178a11145a27bc1cd8c4ea22727ec52a8a1d1482) (ReplayFast.packedGroup 6 0x52b69dc89caa957291c4fc8a1b147e379c52654a99792529e3008712a94b2734a45c06328e727549d78bd0a7a738f44e6538382d2003a48cc91919012f265e482712706144ca3993d2a7f704ac55653eb8f5a30529e9c12b28a60c9a9c1d3d3179209c421b8faf06c6382c1f583ed07d2522c29d84b30a8a4a041ba94a7295a52ac9c193fb1d7e0c9c9ec9473001e4faca545383a7064fee12883269bab07ac01e85ed1ba94e0e2938307128e3afca528b7f04864f64a39800f1a92172c3c285170cd6015c14781cb02d64e0c9ee93fb27a152b62a2853b0cc25284a55cf3d024e048c007828300ad529e1388bc91c160fa421b8faf294d52a63c2851700ad529e1928323152252964a3803ca9471eb4a47c5cd1829510e5ac89da9c1710dc70553d3979209c49e9812b0a26160ca01d47300794f4e13884371f5e4f4c1f584d8a7a710dc1c78f990a8e12c4a4f4bc984e22f2429d948f27a604aca3f944327a604ac138948f17921514258853b086e3ebc2c184dd007a500c13884371f5e2f24258944309ba198488a8cf0a8874f4c2ae948f04e22f242a2940d28855286193881325ef094497b5487a81a018c4ef89db13ca1aa49cc53d3a7a6523ca4683269c173e64a438388980f5034603877104da4872603c6f30fc225f448b8b6b0f1628cc5228a51180e382a9e9c271007634eca438271179214ec01d9427086e3ebc258948f09b24a042a2852706c60e24a5086610cce193c69f82430492503418393d327b60c049e4897d045228d448b816b0bf55286a068243049a094440987712932525aa4fc4df293b47a4292548fa8a6523aa4cc5cb0c7e34faa47c271291e524600583572905523e5e4948d04e24a042a284b10966151c29d843706c60e241f68323291e524433086670c9e5262a4dcc5701b15266139894d0f0e17bc0b3815d281d525e9e88be116134f8c58454918a4e0c1c0a18713289e524469b873308be324ca4154918c961c942f787f302ce05743b4822905d25034a4894959466278c5228a5129271aa49fb8ab31bdd52463c5895916961efc51490251339523e01e948d8072048c69d8524a7a328cc5288c1514952f261388437060631445fc911f071e002c1f582db17924f44292547f8b22508601d8326a7a3514c09583270a7e04ac01d85910f0e0a5426e53739402456c5194c7f92362acc41a895f185f1e2c5048c8114312f261388437071e447c5fc93f318a20c0c293830706c65034617948d02562f2401e93d10ae6160c330864f26e24f8c9cc4bc98aba5034293830718fe1984333864f27a634fc9b98a4d28122f2451f5373a7c65034a3f4df7935e4dcc5164c7f8aba0c1c63f8a35148e2954528935b0b9e192c3328a3f136e4ad49d281a7226d31fe1218251007604ac2ae8527060e31fc2c885ab0ee24f8c3dd8f0b284131fe121824d04a2149c18385710c7e4e6463f8df6a91b09c4a45c30317f2521e005948385b61492a3fc307273334fc9cc547d9416286c8ad8a50a7331eec4b78969122e2cc49fc85f7273130be00582db28a61492584cb7316961eeca0442db81ea048c06c427184e230bc584947f0c024f64a3e837d247e0b6ca38800e85b7147c16d88fea8fb30bca3f860127b22c241389483025651c4a3e948586ee003aa3ed483161230bca30947ca8ff51fc91f8b0929065214a388c2f04e2521ca44c375001d521e7cc947ca90b0c645845483961230bc1389481a2922aeaa3fcb09185e0c0c28d947da5ea4efaa3dc6610c9e1cfa9dfc69905ba148a584cc2f161218049ec8271277e38860958e21007951e6095803ca77f30bc584860127b248de91b8e2b9bae00f2584cb09247e0c9c617923f161229dc01e4df58a36147c7cc93c7277d2c261388c2f1bea48fc01d82510492090c9ec947314c238ac3c28409001e0fac1eb83e9251212e49e3804b00d2147c584855d06461644a3c866702fa3aa440593cea8f312e4025824d060e0a7c15289cd13a21e344ab8b310fc651de3d889baa8eb28cc52993fd94a24ff451e4df5860637d4a39803d0a363884232911f005e4962a39c2511c7649629bccc99215130be617946f26f151c601e845d223951be3008cd0a8db2ae49f0851aa8d729244fd8a4f1482435450e5469a4721f8279bc9f3136228e450a8f37132d519e3df852b140a36a4503511b9492295450689fb149e290488d8a2aa7df50349f7545d94122914a2e8a5099b3125c66c54639d822742a30c42b06ae0e1a9f8c4db27e21362a28c9dd0dfa2782a20c95728672cc43f089d0a6f35144617860128820c9c01d8d3b26f21f4c29180f31e8603629bcc271185e18049bc837d26414f3e0348301045200c29bcd4330aba5104617830728c21954321865d0cb6518c4e793cf283651943f189c112fa125c9bc89212771133e50b9363099d4f3e50289d5141a4f3c5035465949227ec5278a1d14820e6c24b85d50dea33faa31c57128995186a19855d2882506c18389d117be2732a2fd43d09b951764fb8a27147a446c5254f3787363cdaa19d451288250cc193545b94a629144fb8a19147a42a41cd94599932313aa2bca490d46293aa2ac055001d5106a2094538b1248d2a28c0391a7637d2a27c0b9051e0302a26d3c32897272c4e389bd1386272488d89bea893018c4f35441985e180413887870a3e))) (q (q (ReplayFast.packedGroup 6 0x144c71d803caa1f147c52b804d28f73afc0075425929a09c44cd90830b161c643fa947b07d6199453b87870bda54349af837f097200c49e385230d2650929afc303007a1a64291824726bd5436016838d097201ac03482b7175951ee138899b0e323e641c486950d32148c016802f0f0a3bcc9afd1e9054539be50d8a3f183627e270bca15144653c45c34bad8536003c0cc803c93372eb4a778c3f175a53bca7e8e1707d6192ca3d866507ae0fb413894ef2a020c0c291838d005a38440268009024a47a42ae944909ba164401d81a105420a943e9900305d24d7c05c89e3144e266c12c8e6f1e31540699d8f83274b04949e3535f8aba53bca0d8363071a0c0c01684130a4604948f484dd0b2210fc3c5895712c22cc448787e30fbe53c4a7c870726be280c4d789dd144205bc2968e54a737148c62b8e109c2f2eb4a77941d0711301e3c3862b05452eb6a3d8c071c2e192c332836327361574a0d93a5146629145288a3d1bde1c1c5d653a586c64e6c2ae8e4128364e929cdd39b14a5385ea3d8c072a0253b41388389005a00bc70b550b99321fa270bc5710ae634ec2bb855d28360d8ca85866f0a46384401e800904d6064c0fd82530de6385c3ef8bdd1735542e29191e91a1600f4a84c19f05455406603947b04e25404a83c665243954162c185870e72540e01e893b001d4e969d2878d12b2255c5b98b310fbe4e5ca8194f0aa031574a0d83631f320e241c5939d005a104c9328e1123d2049402a921d0c9a54042c193150079540e3838def147d5406a0a8d3f0f1625644ab8b6b16e62cc43f187df272e44dc2fb8211285a37bc4ef8a151472288c8558d171ca94fe651b8a4914aa4fe45328d28a9ff0fac1f485be980f301ca7694fd8a3653ac18154358a42170408d9434a9f7138c5ba54f9861a276a603d4f70c9647641f4947b1026506c1b1939d173653ac2938c06a9ef3e641c484370a35301e940878b180e25645a58bc929eb0c344f254f38e0e40aa5cdc9e3061a2e6aa78c30d13bd53be2a28bf8a9db14ec5fc54eb8a3637d401c8d3aa9d3245c5b58def275151ee138947b2106162c2c487130bde059c01e81630e4e1fd43b48252a9cf28cc5008a111f72456aa72ca052382288aa67c6a91bde4fde559895f27ee1e2c4f1547b8c961c7c7cc838907161fd43fd802d005e49943b4858b0b1203646858009007a436e0fd82530c561e1a5e4d4430f7e34a46ac42d985b21bf437b8a3885b328ec3838a4284e32f2497b8270859f15cc233427185b22f24138843729c2436ca3d86010c16190c32e8f7f25020b3ca64547ba1b609c421b82d929c22f247d7838d07124a041f4864f03da533ca6485ed28f6538e20692fca8f71a64128947b08ca2e9e5d3800ea99f0c7c19089470079436e5e4946f21b54e667728fd4859f0c7c13982cf0f0d436e138843705b2538486d8bc90a4e0d8c7d7838d071214ec2a2864f063a4d9c69f93e3060e2c244bd8319299e4f6c9cc8a54a9c319543308388a9bf09241218228972728245228a4b14322e4c528505d863209fc82e54cb8a4a03d42ad537398fe4dcc5008a07186228129b9cc7f26aa4dcc8ad8a451862292a9e8ca33148a173c9e8544f8bee2acc5b9897112821d3c5268d2914852ab618f8aaca7fb07b434d42d997920b6497bc35919a14426233803c85b32f24a37827129960b6421b92f729ba12cc86d8bc91f5e0e241f686532211331e51b8a4f198e2952884c5450a76151c293830706360c64a678143289e274488493fd146544263c5895716624f6c4e187a9143644244ce54dd8cb219941c454d7942a158451152f7a5ee0b6413894cb0a8a2f2429394d6a91b04aca4654db953e1e1aa6bc27f29ae53663008786a9af09fc1b1866b0f0e172c2f294d5a6ce525a97bcbc928de4bda9c8d0a9270d4bde13884370712192c1f482d929964a042a2853b17920d8c40992f72721534e142817ca7230c1c18d939103da534601e928f081a1a62a67c31b1dca13624a3c5890e5e251aa66c58509b1532e1388bc928de2fe2a64d3d903da1a5c34d840d0e7d531e55194c585f6530640b8f04a7df2a8c710c2fb1e090b6618e8bc8859f0b641678228979309c45e4860127de4f64389800d1c42514aa5cc5130d2a119439f50db8962436aa54cc4d13ad524629384d92949514e005840f29054fbe5e482710a4e0d8ca4894a906ee0df4a2993ef0caa190ca5c865d0caa506c2ae8527060e15c4a5fd4490fc652de4c0890f139651fe03189d91936274a9f7d453179252a41be8377292204ac138836329824fbca5b853f28fd52de2938307296e04ac32c921d0ae616ac2d494bea7df514ca0d8bc929520ddca48812b04e215743058527060e160c2b8803d284e092412193ef154608a43e492f7298a406652989f71496289c80c87e2a98b1e2c4ab8b310fc627ec5158ca1149d4fbea48945327dd53065e494a906fa0d5413894910c02149c1b194c12965530e2a08030a98304ac2c18b7f007a094431f5453a8a65242a5fd2f700794fbe2ae830727de3c82a5eca0b092e286aa5dca0b1902286aa48c271292252a2a5cc9bf138232044728b0129592e4e24b8b92a95f2814a578a0ca96f516c41794b1296b272c66a89c8a96727344e0915b137d52c6505915b143552be8548a02a9430ef401c84552941) (ReplayFast.packedGroup 6 0x27a28cac0cd001d028ea5380a2a1b7283c29589fc9fc3551c01e4f8791ce03ac5e84a5f84c626b24cdc03d1c4e003a051c99b29de028c7c38f311f320fac1f487cd14be205c2bb8fe10a3d297e4cd94ef1f0e3cc41818f9907d63e0c01c8d3b08120fb47d780a304e2162ca8e851f0cd6046c0908a5f1dd93e1e4cd94ef014609c47c390db232a51d43e987cd1bea16bc2ae85731f5a544c07e84091f3200c41f6821f04460864a4d866b28761bcc54781cb054a27344e8947716ed526e4cd94ef28ea3e1c86d8df50f9a16bc7d69513081215cca9154759f0e436c4cd94ef014609c41c683032a3600b428d85230cd6342c9afc5730ae2543286dcf87133653bc051827121b619a433583eb07ae4d7c3e98f830f9a37d49e380fd102e0bfc80287eb043250eea1292710f0a50e40e1535fa9de0e34181802d0a36148c68595410b1200f4398935ea5e704e483650db9f0e266ca7780a304e23734a8d95210ce637d41f583d725e654742c84f87933653bca7e8f8721b650741c650dbaa0216bc3e64f87933653bca7e80a31f0e19a41f59501071a0c0c016949b0a453e1e7c3899b29de028c9b54f87933653bca7e80a304e216242c28d3b0a46544c7c387d31f060faca1d4f87a87e0e341c5803d005a00bc32987351a1609d471390da998f14ac510499b998e53b44cd857729ee147c1f583e91fc1266e051899b198e4654a7682712a3e15742b985712a8a19a4335803d07d60fb41f48f870f0a17b4007947506fe12e4a8980690d1a1a4c01882672a6d51d618194eb0a453e1e01e94ed06c6551c181803d2a8e1024a3a84b92a921bcc12782451f0e1e3415281cb2a9600c40b9800f00960a82aa5c0f710221722aa4d5470812509434b81e72a31551e34a824b0d3555164cd8cc72a3e15cc05194ed2a36548433983eb06fe548e01e85e50e5a509434b81e72a3212e2a8fccc729da146c6fa8302a32b53b42ba94f70a36147c1f583e90606170408d8df4998f266c05183632a3e54848ca952328ea15743c5895912ae2dcc5988cc72a8709644dd4f8792b2255c5b98b31198e4f743ef4cc7946e3e1c663554197f20e34181802d005e148c79891e91c22002426e8e050b2254d634c803b03ed548e051899b2a3e5484334827107d646541eb83e9128e5334a91858b2a6a54fe9408513007a54ee3988e3aaa6b028c4cd951f2a4219a41f583d707d2251ca6691950b1609c4a91837f097254d4a9d8030aa7b06340b4553b84e200f4398953984ce079ca9bc19304a554d6034803d0e6254cea12800eaa47162c5fc838d060600b42918d0b2a194656051899b2a3e5484a91866923b20dfc1eb83eb06c6543c29384d928ea46544f28a4d143628fc5148a550f621bf42b08caeaa6305cc0b4552f806e1cfc993550f8a36103425c8df52a1e54b601b873ea32b1e2c4ac8b7316964652a95c7c30f7e1eb48f75195939637a44ed86b3232a303aa94c73103ce1a5aa93c0d3001d54964f18a3314a228f4a518a4aaa47028c13892e0aa43194c6e685e52a363e641c494f70d2a499439681250079547e4cd80a304e219cc33583d7243a54766c885e51b9a42ec2c587eb22221a5c123803ca5e717946e684d90b0e00f497986970c7e079c779551b8bca37345fc838d060600bc34d8f3103e2498283ad3e320e95436a75803ca7ab4f8c3c5895916e64f52a75c19305360a8c157942ea7371cd40ca863ea6af1feca02851a980f4f8c1b183030a3615d496493730f1625645b993bd1f7217dc704877d148628149ab8a229337028ca06827106c6301ca86939b29d64cec9d2812507d60e24334802d133554462b884d8a7370e341c58303005a194c9cd851aaa1b149c21b83890ca634fca4b5075a592525c3c5895916e650242fb8fb8980f5034051827106c619cc1f59075180e4e9429394ed00c6273c4ed89df13c2173c60a53a5a9d64cec9d284b8a80b117c69d499ba3d2266a83ac0a30ce60faca06827106c6301c8278527292e172c389504fa9d64cec25c858b278d301e3358bf9071a0c0c016851b0a463cc470880511337342c60340a3814653bc4cd941d29b9266e4cd8c970c960f5c1f58271014653bc62d91670fa61d6c406904f06fe3e0ca89950f01fa0bfc2068ebf043249c43c2950d0b2200dc83a504fa9de0e34181802d005e146c2918f31209e3844028803b2809543626e94398096003aa12c5ed03e21a5a051d425014610dca7694dd243950ae2f681eb0d35028ea12899b01465374332802d005e10ac1c594f70a46544c7988e1100124a3c34c81f7097200ec135943928554c9e06580d3251b51ec0184e4585460a6c993800e814750944cd8c9707ae0fac138951106fe12e44a6951501463914379875b251a15742bb806313c627944f38e411bfe2dda946d4ff00c6278c4eb89e513b2279c7208dff0ac22dda722d50f0aee4872051c99b192e0fac1eb94250c962534a8a82712a2212e4a89840d06fe0fa46fa8591251a546c18085ed0d2654340be8031258e08a42e48ea904d2028c0588e44aa371a5c0f8951903ce00f2a8cc0312a2f01a4007551589ba1e1c0448a86aa27146c9d28522992f3e643378717192d54461c68303005a00bc28d8523024a342c8f4928f0d323bcc15154259336509421b8faf07120fa44a3827117f24a0438c90830b16)) (q (ReplayFast.packedGroup 6 0x192c3268c96abbf577c05195e18bca3342aefc0a32676035caeed35d001d366663c86f71b31576e17d87d2abb307a40b44ccb8f561a8c6658da8abaf33a45d594aaabab06fc12955d3855e072a83ad07529cd56c6ad88a06aba324a433e55cf83ea0b9a596ca5114aa28fc50d8a4713f21e2c2ea8b2cab9b14ac50255bb9a7e4f8c5168a35146226b45178fb90f561bd41318b092b75572e13a95c98332094a83ad367259241d43c585cf12b22ce4ac755c79bde299461a54ef94a226dc51f870729dd539652289b105525392ae2ca33135a4e5ca77513784821dc22fdd4e70bf644dc63f8a0914a214ac51354e7a9ce28d2ae1d189109d55ee06a85770a4154d62ba851aaa1f4d9c52a8a41149e26e452494570dea4b9a9f3d3e7007953be1548b76a72b15d49ca538f8e324d1a932d46f01452fe687e800e83ef1a54aa3873e814709c40518939294e07dca7787cd0fa61e543cb88091016358c1c683891f064e94333864f2a2603f4a87845d0062541470285911d7e2534094907e83ef529c0518bf903ee193c7cc8389086e56fc3cd8f99005a10dcad78271053a47a49324c51aaca02320fbcc5101462fe4a538939271e1984a708f99005a00bc21b95bf09ce146c2918f311c2216440048c5700761c6c0fb4e038076380a9c7cc5101462fe4a5389392af63e641c4802d005e10dca9a5389a71a4dfc9029389271d54d6adf84e70a36148c7988e051c221644004953518ad07de0fb8698ab7f544c25c557b8146199c49c8c51294e4f2aa97c32b13b531460518bf9294e53b427c8fad18a2193ca515503833e0a6a628c0a317f213e47d694a729da314433094a298a3028c5fc84f91f5a529ca768c5129473e64a894c5181460fa45fc84f91f5a529ca76827118a201a407b85c90b821e5c2b985772a053146a5380a317f213e47d694ed1e0e24e4a5380a30cce2fe41bf83e909f23eb4a7682712a5e553c01e84f918a21c4c49d878528cb50e483f4bf9a94e24e4051838b0cc2199c32793cb0146529c1c583eb071a00b418193f317f209c462895af2af60a727bfd46514193c1ea89933b1a7600e49e34cbbaa8e423465d4c518f2e0acc7544939814609c462889390c86193c7cc8389071600b421b95af2a261e1c25c86271e0d314605187fd1ae21f343e7843717f22a8c11186011efd24e613880a318a2529c49c8f99071253dc016843724ca162c2c495131c2200f425c8c570e623c1e3ca87f49273273c051866704e23144a5395bf06020d8ca51852725023c1c4dd83010f5a56844b78917127257069cf89c4927354eca158273034205f411489390f0e0a6c34793818f2e1fd2783c51327021fec0be94050d1a3c1aa51c66707d64e9425c951329461e1c34685ed0fea50e43cb907eab7f200c84195bd8fea162c2c495b78e4e00f29c0c5130ff6501439886912701528e027896c98a309c405183632b6e0e2c62883eb0cc25334ade948f9376523c5008a0b1406528c503548f939e1eb4ad0896f11d232045088a13291e285aaded035137e270c29589ce95b734fc9f18cc72b622b6c29589b7148e502413186f516e656ee4a0874e95b728a450f89ab15b60bbcadcc2631b0156de051865b0c022feca30860b1efe00b4adad5af0f0d2cee4e989e513b227744ea89e11676275aad9ccc71405436e86d8a1aab6329342958a24998f331c51f55af8a463cc46855035900a40d2968c7f50b1616249685201a4022d62ad6cdff0f7d2ee65dc846aab57279452a8a1b136e28a43d8856116bd56a64f195a796b22f0481555a58dfa40aaa39cdff2b413c3e7879472ab4747acad0d59d0f7d567ea668d8908c60ef2674ca3f143629345148ce913f1567617789baa9e752d4a5553918f16255c5988bb71c2e53cc9c893aea9e753cc9c889d313ba275c2b08c1aa7230c349c88258ab373a343105599a05626eaa79ca2129e6276267dc9df148e288c4d88cfb132d565eaba8a52ab2b0a6c05282a2965b1c1c5968900ab270c344e94cd9ab224e4c3c58a4513ee282466c8a18ab2325644ab8b3916621f7cac78707147e284c501908f1441563e5238a151446423c50254e5a9ca291aac6c7e32b1753c4383956eab1311841de4b218f162c8475955878ae2146aac2c6a30e9d560e4a682a2ab0326ec72082ef12d6490e92189caaaff0a0c722557d91a62522abdd1e90a4555e603189d8aaef50344f38a5314aa26e4a2b82ef055225aaabac9e3061a516aab9c9e513b214ac4ea52639dd2498aab8c30d13c555be18689dcaa93277c4e989dd2a922782ab2c1292ac955b69b08a52aad71a8c8a6556982421382ab3cc4d13b151aea358a52aacb04842904ee99dd22832ab1c0cd0a3d55861548b1caabf4ccc34b54a9a0562794a5489d8aabb15dc28f932702361d6c3ae85c4aab703bc685555980d612e296bc06b25ad4236206908caaaf07c49c1508b881a422aaaac30d1375554e02b800eaaa303cc685552faa9e15dca97851eaa9f1034aa6c5730a354e0e34b8a8f2705552e54782a0aa93379c4eb55458a3e148c2c48d3aaa831e1ca128938aa4727044de89c319d2271aa90c753041a1d32a8fc2cb058e08dc0f051459352451450b551d8eee240259dc4750736423c59d83caaa3727044df908f1385526e01e80cd2a5200c2a3ac731007950ee50189fd1836) (ReplayFast.packedGroup 6 0x4a649d391ff26b14a66a7c91ff29e944de95485c09dd353c4ab78c451246257c71e95708bf701241ab800b26be17ec2918f31282537161b1939d282253e4a7a94f10b9e1aa49fb85f6980f2cc45db958d13f628745208ee9183517ee9af804906b20d5c1388f31071637142c485850aea00f42fd8819255a44dc3348375180d44de1b1837706fa4b243c5960112b22ce45a5958f167655acaeb45fb9b8a15d42c4804906ae3cc401e8585001a0d641c5935f0016148c708802b03f6036ca068355068609c41b1913725320dd432586651a7e17eca7394cf13ca294450589b71452286ca58816f02da0aa42948841103609ec63554cfa99e3564a7252998e4e4a64a2ec26b2a6d4a66789866ea26f0d8c1be89cd0f16256459c951b139d3716024835726be0d641c58dc5226e0d8c2ae935b27c650344e88f5f0f1625644ab8b7316962cc43de87e31ab23824a7c513780924d7c1ab8f3106b20e2c291800b1c223714015835528ba1934abb8813253200ec3919427226e18faabbc573007a1c8c789545da81a15741b191c12c1a2e6a8e0c9e714aa0bbcae24dc58aba0ddc1be91c128ba191cabb8f21139637144e4545da81a1574b07911b2c1a5172b07d40d0aba15c4b07946aa3830df41bb83570aba0d8c32086592c22561cb0989e714a629545068a2b13720bbc15491c0ac2750345b389e314a22824513852b24012d9e5b3958cac2350342ae89d12c1f55d4b06cbdd2b1b56343ef560b9412399450c56098e6a3c4ab03c5cf0dee44627afca451466292c3508f5ea5431f4c1bc92a0abcf579c4f95605a73619caa69d4d3258d580e1208228a9a7534c16f4f5f948a28cc5258f5f1c11580650395b122b6285aafbc19f04a557ce9cb8caeabcf281451c8a152aaf125c60d546d83ca57541145299807a09bc94c535fa5ee012294cc45708ca1dc2846ca191fc325f42ea892112010e2e798908d1fc1012605182712532012455c851b28da2b54a3794f706060fac25c8cd126be4342024d2990716012405182711d5a447429182d52bce1f343cb87872aae003aaf8ca1113de28c451b93a3221a287aaf7ca39149227cc50a8a2314860b648868900abcf028c94c838b1d5a148c16a80cf223a09c4af394d90f0e058caf78dd9071957beaf783eb0972565486855ef9bb20e22aefc8031aa550269b38d3f2b8a0b643ef897d12f6245c5a594072811555e0b1829aa5330e2c05182712aae51b4af782852531555eaf3828505be059c668438b81460e2caef8ab90a36147c9628ad501aa088c206800f0bda555aaefc271014657aca0b8271014657ac6889383953a1e1a1c5c0a304e20e2c96281ed1501481e5db95f0871709c40518d8b2706505a024c049014609c41c595eb2be6577c903842b150d57ce13880a300920e2caf59417009209c4051838b270657ae87e851920e9577ea0b8d118f0a146468855cf8f0a0a8a6c5c2851b152a1e903851920ea2a7417381ed03e600c407e800f150e51c29d5c1f72707146454e82e0a5174474798928aa40f148c16b869aa0eb0a14ae74a878252015a1ebc58b050e035c82f94708717012405182711572146c28f92c5081a07b41c5924b05bd0e2e0f680d515722b541118a872705012683a95df07ae57ac0a395f3014609c4afb855d1d5a148c7988049240e068c332838b0fa63fd416b875b0ed253a401e843f0b0627449d58a45147a516c3d7830f0622221495a53ab8f16255c5988bb724724eac3ef54e9831a094a903d5f72bbe0f5c2ae89d1139a2ee43d789c8977348e4af64049814657dc7568f310aba41d4aef83d72bd60a140a395f304e20d8c9b394e90cca580416f81ef007a160c2b9939d274e2cb4903878b17720122903ca4513ee481c5194bb99a7e1e2c4ac895f12ae25845b989231662243c9d187df0bee37bc11e86bf0f7228544f98bb91445580683a94e929ba00bc05195f71d5a148cae3c0cf060901264ac895f12ae2dac5a58923176e1ef49d186a90d7e28e450a89f3144635ac7bc8c1b1152012440d55c5946e2924ae38a54a9d30f5c9b395f3014657dc7568523019e3cc42ae95df2bd60a1413883630cde2744ae282df1b36238c0f4816727ce00c42c1857306fe539cac889cf29d21e2c4b78a45144e49d450455c593a24d9c2ae836305d25714aff8a452b8e2942afbd07507ae028caf582852be609c4a7b851b0a3e57bc1f583e90606501406a80cf03d20b7c17d821f0ee2204c2e095f7028157fe71e895916e64fd4ae255f78f0e12e49afc1632b2941d605182712bbe57ccaf583d72bee3ab429180cf0cd23cc483a866b050a4d7c9b555fd831e0a6c0e38168a0eb1574142836326ce4d6cafe940705d20b7c0f481ef006200f41bf85830ae641d2afec96f12d2245c5988e0f2bf70b643ef55f7850a146c28f8303019e57daafcc18f2a6157de33483eb00121e1c25c81632b2a01b21ebc3d7014657ac13895f718b655140678285155e1c9c0f782df060a09a412981630f0d57de138935687af028caa280d52bd60a14af995df04e219ac33483eb07ae53349ab85892a1957d65228a512b8e28caaf9c0a30c0246e4af54cd999b2498aaf8cc1b0efa1882af7c51b0a3e10ac0678030abb30a1495595d8abdb39045bb55eb814657a6a3695e79d5a505aaf2c7af16ed578e06a82e6992f))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec6038c2f99a24872603c8032b792d9e514920113b111ae6178c070b0a09c4024851508d62a8c61994e515a62d9c29f835906aa1574293836319b23d7ca0d8dc50aba1e2c4ac895716e62cc4a0c87df0de63c4a6e2c55d1b8a1e2c7afcf5f14a537164ac895716e62cc4afd941899b3506c1bb8cd90c8e273403189cb13a632844ec4cd999b2289c52589f714a6326c5c095fa99b333643c58957166257ec5158ca113f533662d48a4e980f01246e28b67185e149c1b1937316ce0124235853f154637146178c3306b20d542ae852704e20d8c3058377180e16242c5803d18221cd4956863f0f9231fe1239602982330445138a09143228f4525883913ed3046608915b142e283c65089ea9823281c50289e913fe27f46158a02980f30cc1bb804908d614fc6e28b67185e1574293827106c63044a0d94a50c8e3dfc6038a7d2ae93046551851526bd2d9e63f8271009214542358aa318225394569853f1b8a10dc5b39507071d2d9e6178c7f04e2012428a846b154630cc60894e515a6506c11581ff0a7e37142ae852706ee19045b38a27148a28245298a3d13ee56342ea8d151302243c74e852d2132167a5b3cc7f0c8211ac32c8c2f04e2012428a8aa318225394569941b0aba2d9c63f846b0cb209c4024851515463044a728ad30a7e5122569c2fb15a5304663f804908d62a8c6e28c2f1866145421b852704e2304263fc04908d614fc55185890b161ffca13803d0e4e48aa608c55d06c630441c7864b26be2734a0d878b12ae2cc4ac68a1d22b62832608c55d06ee19049af941b180e255c3c5959688d730bc024852708d6272c4e689cf182227222d4cbdd2bf511ae02484371b8a16a42ad81010a2a09c463f858508d60e3c3328ac1243911ae2d48c7f185e16146198dc506b2157432c864119a2584ca24410b821611aa63fc049086e37142d4855b020230bc61985150a4e157463f836328fa2b0ca0689cd191320bcad04c7f86c64d9c931947d19120e3ca738c7f0c9637bcac893a899134d9c1b183770c8233622d4c3630092149c2b88dc50b5251f46178b9328223c3a2d4c049086e150401885a90b5652c46e28c2f0a4e0d8c13487710de63224a08857526ce15c42ae947d27f21f7c4bd8b4b1791322661994b1009216ac2d484370a8200c413487710e46092c617857526ce15c46e2855d0a4e0d8c305837704525044a3e8c0712d23222a08c049086e150401894098a2a09c49af4dc5985e30cc1ac83550092149c1b1837d06ea15146e286690ce615749ad937da7362aba6e2cc2f009215149be8c3306fa0d641aa852706c6371455787271e2652549dcd40d0f1625645a595a1139d37161be8dc4a6b74f8c9ce935b1a123d7a9bec27100924d9628a928126bf09fc7f34c2f98660d6400680490a2610dc1b18a611516422caa386f32962539401e858b26be30bc930802b0432156c9b281f726fa0e3c3298527274f0d8ca52537d902e2c4a9b2ce010f9d30be2c5855d0a4e07b4551926328fa1ea43ef897d11d22dac617535f9866012428983592a8e422c01e858b14c21bcc545855d0a4e4a042a281ed209f273c6ff947312de25a45b58b310f161f7c5294c33809209c4051843718660e3454f94d8986714549408adb8bf62a747f345fb850a07a417340498092002c1ab835915b617ec28d4b3b89f244da56dc7d30a463cc43c382d5219517ee619804906ae0d641c585fb001609c41b1935f167640d42c29365209e0dd4333864f281a523cab98adb137d4dde64189b6a09f5514708802d0b0a162c2c4838f209e14043ca879b1bf6552c3fa5365a06a16141b1837706fa190c6bcd44b2bad133e9d984ce99235034a338a23281a52d46d495b096774d7c619804906ae0d641c585fb04e22cec6488d7926ca4ddc333864f27954dde1c7802d2b5e504490e5371a7c64e9c526536586ee377e321865d289935e66488b3b06ae0d8c6bc8ddf0c9e50342ae91c1255257ea6efc0371bbd4b2669f94369af3324459d8357001a002c1bb865d0ae215743218f7f281a1574afd897d12421cdc2918e11005607ec13a825303024ee49bb4c9186ae002c1be837525920df427c93a4967750342ae83632962533ca72937d26e24f243338651231e34fc16c95fb240a502459d95ef26ca25ec15d82bd125235e464853c986c64df49b8950b0c9e4f22a85c36326de4dc2a72c5830b0e00f29bec64306ee4df2a67d4b106ae002c1be837525914dbe9f1944900c627044e489cb13a64dbc4ec534588ca1cf2964c3630a46544c708934525924872a58c573282715dc01e54118562475a9fbc2e915014e9e52389f9141628d4b038a28a6c3573451152c98ca24e22954d3e312fa245c4e291139c122722619c5fb186601241ab835907164d7c95485fb0cc2198c32a800b22260e3c0168e112a8a4872889c27100920d5c2fd835907164d7c32486610caa15741b192c909ce1e54ade9112a59317ec024835706b20e2c9af86552749444e8e0940d2592444c4be958c9eb700b47ad52a9809217ec9af92a8a593291c4fc8a3f143653d4383950b16f14aa61ab85770cc219549548ddf9bbe148a954c4f92b7d32464f78a011422324451645fb80920d5c2fd851aa34f33b410591a6a3ff47fc4f18a51148a28cc9b086a9240547fe3c595ab12b2255c5b98b311c2e) (q (ReplayFast.packedGroup 6 0x2eac2a5806f0a4a47a47534baba8de529c1aa8357017601bc0248527175649ac1b1947d1e1e27327afcf0f28f92eaea3794a706ae01bc292804901760ddc1aa852706c63d7c53086f3175651f478795a914a53d7e292852706c62eaca3e8f0f2b2d2eae07a91e909c12e965258a0727662f4249cc9ff08ea27a22bdc57b0b72533241ccaa30a7e53123dbd3b50c460e6c4f944cf89060b3a05dc06f009210dc293827106c612c42a384b32502151429d8ba510721fdc84187fb0f2e1bcc2678faf1faa3d7c49c800b06ae0dd4292866d23d2036401c803702361cec05d8a8b003e085410b81cb03021edc50d89f9147e28d46718bab19d11ede4e289c70b9a45bc48f8b73169617dca9587b72b413d7e5d2806f009210dc2678faf1faa20e413887f70f2e14ec94084b30a8e12c473183ed06ea4d7c06b80d502860304a17924b0539398e88a8cd090732e940378049086e133c7d78fd50a76398c2a285470a4e0d8c41c80a300160d5c1ac83750a4a036401c81f71a7e4d9c9bf9205182a504241ccba500de012421b84cf1f5e3f5429d8e630a8a4a04138836310721cdc9c485fb07d20dd406b851701aa003c233828503d200f416f8199043e094a41cd281107207b45454e63974a01bc02484370caa3ebc7ea86610cc6445429d85450a4e0d8c7af8cd12382521cac58e629ebf2e9432a86611f3201bc02484371f5e3f54331911529c214ec2a292810a4e29849fe86f31cc53366a548cd89e6f37fcad689691662227ca5482cb13cd398e9e194491bfe56845e094a89c0b286c4fc8901147d377e39287f90ece119a5d2cba5009201bc1388ddf0a7615149704ddf84e22e9403790829b8b0e6c2ea8620974b01242a2852704e20d8c5d28dc50cd20dd405188391a7e53526e2cba500924a0403782710c02182c1c1837d0146576454985fa95b74ff428b8ada974b0124258806f086e2e942678faf09b135e60f29108974b01242a284cf0a764a042938363174a0dd46bc93f9165a50543c5895912be255c5a589231662349c9d186a91446285491c8c4c9af30d641ab8a6127fa1bcc6034cd985de279a603d04f2ada1e2c4ac895716962cc4a3994a914a92e960248545099e14ec940806f086e149c13883630146537441c93f926ce17ec06b800f050a07a416f82e92bea57fc71e935912b22dcc9fa45fb8a4a17ec7f3828727c120e694081ed10721e142f68a931fcd20e6940869b0a2e4d7a41ac6430c9e0e3a235c6550cc20e3a037c46b0092145421b827100de15c42c285830b0e20d441c8667007a48745d28ad315452e962ad8101158120e641a806f0b0e160c2c2857108d6301c02485150a26157421b852704e20e3c30086430cba536401e81f710722a8c569941b289252dcafd483984fe377a41ac0490a2a09c4940883506ea371241ac0490a8a12c4235806f0b0a15c460384371ebe3ebc88a84dd0f0e205414587a080df301c23580490aba149c138836300de40d441a8aa30a8a1ff43e787f505f60864379893915160d64968878704ee20e44e08d3f137e320424b88e5137627243d988749073196c32e8d7919b220e45d289bd16f224944878c9b13852e967318a211406326c5d28c809af3285c50789eb1352326c23a826319d733ac48648f796f20e6c47b483993e6288c51c8839140933665218a3b27664d8c803483580de162c2c4827108d640d460380490a2610dc293836319b235e488f838f0cce193c01e95472b7634fc9f185f712362acc41a8971296a52ea6bcc04904e211ac037903519b2162c2c48c070a260d8c30086430cb600f4aa38d7899b301bc2c4943f0b1611ac0248437099e336432791152c1200f266ccc0700de133c024928108d6162c2c48271206a1454289852706c64d7c49c8375007a54eca0693e31a7e15745848909123e53cc4b789170bee27bc50f8c9b1461133e1be926480df11ac0248515086e09c466c8aa30a7e1514037838f0cce4d7c90e406f8092336429f8aa327520d640058e030a8a152c603846b0aba149c1b186430cba196ca5c80211efe0b64702941b0fbe25f44c088cf11ea2484487900300de3cdc15980b700e651fc2674f37a8363dfc16c94bf1e6e55bcac9830d16f2275a702c04919b250245514cd9980e11ac024843704e233649158e031c0a0e3488f838f0ab60034333864f005652e40fc90d727913816915804919b2301c235928127520dd4702865124c64bdc9b7d36f139d498e915804925024ea41ba846b1c0a19440108359096612c466c8c070aba149c5308a8b21161bcc0f685910252047c05c8b6796ce293c5158a3713f626e48bd899e96cf52a44bd89811696243c9ee8b6724c627e464d8a4ca4c71eec90091ee9c0b48ac024928127520dd466c8c070aba149c1b18e0524c634fc9bf938d2bde0b647809411abe228b29d4c0490a2a09c46e252638092144c530869903da028a915ccd9180e11ac02485130aba10dc293836329da14ec1ac94b1071e551c32793f91a7e4d9cafd8b0912f53366603846b0092144c21b86010c86197432d8cd91c0a1a547af838725ee4f227afc0490a2a09c41be92811b8b2b6c0514cd988d6196c3218601180e0124289855d0a4e14ec2b981f71efe4d9cafd897d12f624845a594f2986708641294c0788d6012421b82710caa19843319115071e) (ReplayFast.packedGroup 6 0x1e2c4ab8b310e0e33644e04f378cae2c2666885e10bc62c24787d12f24f53a9e7f392809cc712f427d8eec9bef102c0074ddf881600f2684c02f23e1336662689c2992f0c1c4e68c119c7a255c5989468980f2f748544ba5a4f61e1a051c0a3157202e25c9c22306092d9e81b852501ae02e2051c59326ce195c32c80a3147e291c4db8a5114aa27e42ea94ef05521e344af8957165a248c59884c1189e1c248548399152f0c442b640a38092196432b853d0a8200c454b80a307b30efc13f835d0f0d028e293936713820f644b7897d0f7e2724174827f01463f9c16f8517042e2d9c2f0836087b32dac1ec8e3d147a0e6c4fb4b6785be07a463f8e44961340dc5d34a978cb2195c29e85410062149c1388391206e0f644be89c9152e028e18380a2952f2a5c9b3839107b225bc9fb87be952f149406b81e903ca003c1d985fa87b324845b58e3d00de294a138c4e1011202e693d8cd08147274491c8d1280df28f46278a448093012421b80bb0146190c327806f106a151c7cc82710a4a0f648f480b90fee1fec3cb9016902355f475940b98176028c32786510042012421b88350a8e190c7cc806f0a4a0f648f484b309620e2400580d9023602e488a878704ee030c7d78fd50a76151432485271022298454586f303ae2d9c9c2938b1bfe3cdc66c897b16961eec359944290231924328864f0c864dba1ecc0bb0146012421b86430c9e398a051c0bb00de012421b852704e20d8c1ec8d912106028c2a28a97071e4eb49b940a384e202ec03783d91b221feca0287330c5a1fdc84192470092149c05185fb24d6204429d881890230d8ca068f5f27a1028e13880bb00de0f646c887fb280a1ccc3169083248e012429383630bf6028c935837d1ebe2e4a2fdc03d01aa14921ecc0bb00920f642a28437152e0e3c32983eb0a7e17ec051835500de0d8ca4845fb80920f642a28aa3017601bc21b852706c651bc7d78303223e0e3c9fe83eb0c9613649b943d9817601bc02484370a4e2a5c7d785fb0146002c1ab852501ea47a406c811b168a0f645308c970de6204429d8c0690234fcc1c791d907d620442e343d9886e3ebc1ab852501ea47a400580d9168a149c1b1941b161214ec9ce83d90c9a47fa584c363071e192c9b945fb809201bc1388b09250217ec58480bb00de012421b8a971f5e12c426c853b2502149c1b1852501ae2e9460883591f9530469fe83d9a6ce525c3bf877d27a24fe49ad938526b20f646078a46974b02ec0248437152e192c7314b9b922e242a584ca97009210dc7d780bb00de149c1b18303223e0e3c1f5864b09b24764a3e854100624ff475393f927c6342254bc06f009209c454b928106fa028c58485fb8a2e17ea584ca9706fa028c037852501ae492ca6c4a9781761914300806f009210dc293836328c20e1c00583550a4a03d466891e901b22d14a5940bb80de09c45848b9b152e2c245cd80bb009210dc5d2838f0cce14fc608921c973702ec5d28049086e0e3c1f58faf0a4e0d8c5cd94cd296535e6501915b14252e6e05d8ba50606012421b838d00de2c24292854b00160e3c1f5911f1f5e149c1b18b9b293e036401c8d7903ee4dca6bcc0bb174a0c0c024843700de2c242a58b9b0a7e3ebc1c783eb293e149c1c78665274d2e6e05d8ba50606012421b806f1612149455193f3223e3ebc13882fb27fa03545cd866b0e6e119c01e826728d92e6e05d8ba50606012421b806f1612149406a8aa305f60e3c9f98faf04e219943e7875b1af2534a584c0bb174a01bc1388b9b161240d48ec4b09961202ec0248437174a0e3c5cd8667071a003400583eb27e60c0c037827123b214942a091e901b200dc08d81a10b8e1e5c1504b098176012421b8ba5071e2e6c333846b27e6447c1818faf00de149c138836323b214942a080d500624ff439b8467007a079439b93e326ce34fc9fc8b0905b237dc48f89410c3e06041298255289e1d3c5184b9b81762e940248437071a002c1c783eb27e60c0c7d7806f0a4e09c41b191d90a4a15045cd857b1bbe036408d85c7100e51f478795249bbf09c4024843701762e9403791d91f5e2e6c2bd854100620c0c292911f0a4e0d8c06a93fd1bbe4dca753d3d10f5629126efcddf100e00f439387f89737012421b80bb174a0e3403791d90a820c0c292800b071e0fac9f9911f1f5e149c1b18c1101b2527c01c811b0b8e2e6c70081f697374fe47af8b9a9b6b51f44e68e3d1a6325645b995c09823012421b80bb174a447c6684ba580de09c45d28c11152e0124608853f017651bca53837700de0d545d2854b06ae14948f484e1086e11ac00580d9007218040fb93c498232e94a538357017601bc024843704e2304481a94ca98ff31fc0d04c11809210dc03780bb0c1651bca538357174a11ac32e800d0016180429280f501b200c401c803703ee07f4139940e975703d42924ba5a8de529c1bb835506ae02ec03780490a4e09c41b18bab0a7e30449359083174a36d451e8a0913ee2864513839b08ea125c6984db58f16257c4689522982351bca53800b00922eac2a5835700de149406c80390a7e0ddc30080bb0a4e0d8c7538db503ee3044a0d956d272227426dac0bb00922eac29f946f294e0ddc753860b1546400c6da8a8b04321f3a801c6590a4e0d8ca4595969d4f0124a3794a706ae))) (q (q (ReplayFast.packedGroup 6 0x4d249ee830d27114d262ef93dd26be27943c589e113ba1bf44ac895716962cc43ef855d0f0e0a04141800f229248ac2939348a713255c5988ecf0fc14dbe9258ce527ba26ec3c582d9061a51029adc78524f602240e14e05a3724a047cd4ce593a233944e643cd904e23841e64ce5a4964d6c36385df1ebe195c32c935f19ca26ec3c585df26de0c347024ce5a7ba177c4dd80630ae242044d08ce50de61a542079037225e1384045953299cb4dfc3c68957166233929bfc2ad130d4dbe3798966879b0f341e7841d08f504ce099884e9d6f0bc417982bd1d6e39529afc60701754d6e92589d1139a26ec91c9295a52a1e2a97bc68b05c94b4616c87e0a4cb086c16f43518d0219f41a88e7107fd498e4a28d5ca497028c2ff8cd0a45b4a0480251b9a502147a89ad00713f1423618e90830b1217843c2927b01ae3f9c1708305005a0404826c411223940661b0800ea00f27a429589ec9f8351c455c4cd99bee29d25fcc58924592b6e1708515210520e605180490c2a196441c91b902f520e632c88e3044629e2051c049014620e42ef8615161233649158adb15463a5417e8031081244745fc4adb8bbe088ca648adb1d2933662ef86590eb6238c34b4b09a7de1f3241cc0a300922c2466c8cd10bc2178c0078fc10cbe20e43e6936b157215742b8930b1efd3f0666885e30bc2003c06b87851612028c41c936b0fa62ae417d85730aee4e848264cd99612028c16c8cd90b961e142f085e31f8228f45258a4524f61ebc06b90070cbe27dc846936b0a4e2a8c17d8fe70e7e0c1c0eb8d13203225ec2ae89290a4a0ff4342508d8a7e2ae42ae8571211a31e2803ca45147a401c3d7853f157215742b98577256a00f40c083191c893f0658480a3200e3f0466c8b09014614fc3e982fd05f600c489a93d7247e10149d051358bc61e1416c927b01ae2ae4173855d0ae207e40c981c3053601cc1528b7711e21ebc50a4fc199b22c2405180490ce23f04803d4c726d53f062f185e10f0a0b6429f87d305fa0bec71e803112ae1214598843d1f82157428c87e7060e41327e0cab924f5336658482d90146012430a8cd9147a29142ea90070cbe05d40bc89f715461f349b587d305fa00c47e0800f15724c2c2ae85712c15401e05180490c2a2c2439b8671200e4dac55182232981401e471853f0fa60bf417d8275006205ec2428157087a101497e8a8699b3028c024861516120b64803865f02ea05e40df81c715461f349b587d305fa00c47e08cd9060e2aec2ae85710fce25f447a930b2bce1ebc6574cd9801e2ae4985855d0ae20a84039878b11e2255c5098a150f5e33627e0d205080e16cc7e050078146012430a8b0905b21cdc33888e3200e05dc0ab8aa326d61f4c17482fd1c8209d4018878d090a255c4b1843d166220dc2028a87060e344c521908b9cfa26c2803c61502f6088c772c7d31e0a14fc40b4b0993a233442f185e10f0a028c32b8659200e49ec52287af147a2c242ae92b503023914183831b06323b94a2d4b0981ae2ae45848aa328b60c1c7f3500799a2180c2f185e10f0a028c2a986570cb201248459007226a1f343e9876705fa0bec018843d0a324bf4826c2e7209a391289acaa30a2a0bec7f38dbf21af537c01e5007807200ec007858328e2035c5518fe71c7a0c1c803508b8bc617843c2800f01ae2ae42928aa3206e3f9c1838e3d225e401e4ab8ea39662507c9c390a929ad2a1e14282e704a64c6a39fc287226916a613f82e4814716a42ef80a30e7e422c54393d928f12a1e84581f7081e1464289840920ea2a1c9d5473f8092028c2d48ea30bbe48ac8038bf92496102420681f502ee1a5c96280310e7e4f6486b5007850e035c8848ab90a4a53249ec8409081a00c4803803ca4970124007922b881e0d8434a846303ed36962068697049e1cfa2d4c5a913a1325e1d483608b534d9c0518c970cbe33446d2855d2bf625f44bf8921128a16a49154da58f0a0b649b3924b14962944522927b22122ae418385271b4a1f82925c78505b24d9c93d9109060e2cd2915ca3d13ee292c5288a451bce357450c8571144d16a69b3855d0b51481628f851b019e101c01851ff8a4e1eea8f8ca47195229327f5c5272281325e05182d926ce325c7f585cb0f0a178c93d80d722120b9c7f382e10aba075c0fc82e9048e47c45258a51199629128f8cb77054a0a6a884c0d715723f9c170852525023ebc080842d0ab5413e2f0800ea02f0ba490a4feb9fd6325e9b38c969fd7413c80b817b050a238c16f8feb05cd42ae94090cca02f238c9b38223139a405c5404a6f94de003a827c0490c2940c62e283ef0b85405e1838c10953b52f473740a3814619640248a9ca00f049c8034a9d8bbe3d7c7f0803d0c2a03544718a8b153a05ec18d9074953b088c0bb8a9d05c9401e07f8056a0073ebc9624e0592ae2cc44af89230fc237943bb8e049fc31c748184faf8a7a530a7bcd03709c13d7e206871b0d29028e05189d08217149c94087bf0b3e07fc0854f378a7612d266ccb31176e1f7c38395e68147028c2ae9367139a1e2c4ab8b3124721f7a051c9d10146195c32c8f37165a336451e89f7148a286451387071fc2313266ccb2d26ce271c3c58957176e2cc44af892319b227cc50a89b114462e1c2b0839b215635ac60d8f7902261df424f959a99b3) (ReplayFast.packedGroup 6 0xab476e899483673b646f28231047206ca2fac16d0bea12bc5e880e91871039642680e5109d0456154811490f31b2c0249466822b164c2ae83c5022a25645a588c514061ea48b08963106e255c598895f16ae2ce450985690ad6125c5d6884327f221e44618257061e0cfc6f2813b047606dc04b809311ce39246424bad94060dbc2998d78821b513405180030cde04344d389b7175a26ac3c5895912be255c5a581ad12462cc48bf91890d7e51fa5d6c9a70f16255c598895f124646244ac81ad16962ce42c987a90aba2314a2d811516ca4fe44d448c58d7e0bd46d14115891613ac5ba808b251e23143668761175904363c58115289a028c001866f05520432072c8dd01ca11e42d2492f8bd624ba462c4d909b60eb41d480892a650fbe4af892328f217344ac8b390ac215942b393f7118a2142086c95f124651e42e6895916e6258c41b895716622d5c59c83c5102604345058a290aca503c10687d9281225749fb410d92b22dcc79781ad0f52257c491947912ae2cc45a58b390aba0f14a3f89ff28b604345b283dd07de4fe426c8a0ea8ff1ea42b2856714d2210c29882f70f7d04364ac8b731e5e06b43d4895f124651e42e68963106e255c5988b5716962ce42ae9161281e210ca2d8de516ca1bcc534810d067e0cec12a82ef0ee2276434f86cd28fb349c29392c4822b1e2c051866f022a5132a3cc1850e2245baa04c963106e25645b99408a8df282c1b7947d28db109c2fb546983da00c2a33c6cb081214f421e544f92c620dc4ac8b4b05ee45943df41ad96962dcc35e91dd0846349a08ac9cf137e1ea44ab8b310b2625645b98f2f28b62d942e6929912be248c8c48b4b16721574a2793f9210e04544e08e4112be248c4b1883712c221a42e684eb035a3a3c31041ad867e06b4840809f130d516e2e6895916e64a644ab8b3112be248c8c48b4b16721f7408b861d089a513e3d493f90ad9513605189c4a883018c4ed4d8b8d9250dc0f682fb15161cfc00785ed050a362c7af8fe105ca048c01e543795464b12a17c53f284f20348b3541f8e22506618787e0a723102421e48c5918a4e42a0ac029108623845348479210e168a79bc4f71e6d328e1b18ca30175168642184790a6204dc2d04eb990860be475c8a68a8234584849540f8552159c2b28561041a1f843888851118a4e444109409a2722362106c2a90ace15943ee830f12ba4fdc42888d902de0834109883f037223e400b53f98ad629a49fa8842a7ef159c41053f58a6a40f43df5391800a060c1d08620a5330dbc35e85f6a27f21043d787df227e1f8a84dc449209139c63d787df12f624a45a5897d122e3c048998def186a2ba4211820f01da111c73890489fb325644af895716e62d2c4918b31226637bc6948c35189e46247ec90a8869b1134261834d0741000e4e48003138d405e08d851d81de0502001c7070f5e1474051866f2bda157400185451ade147c3b0804904fb12d425e84ff1dd9000e71e895f124631144ab8b31215208e438387af2bda313c226895912522dcc69f89c5134226fc7e4895d061a30dc44888b51dee228413e800307fe19ec34286ad1fbd36d629d90f0975b3ebc2df451d939e272428e80a326ce38f44af892312b219bc4e38707189e57b41c8855d182215745d68bb926b1304627284d8977324a45a58d291fd62ba25d6cb41091613dc29d90f1226e1d8408d80ef009205041f980af096d147671e8957166227244e387072056028c71e89591392271c9b38c11175a2d2c5b9827704fe14745e49299094a27525d6c0a31c7a25645a589c912be248c4e38c4503024d9c38395ed125230441838d3f175a0a6c15182b7010a48749ac8c350d52405a5d6c0a31c7a27244e3936712be248c60883070cde122c5d68bb9188a313c0c0839105360a8c15b80a921352eb6275857121021e1c5ba84d9056e324c1ae808b075a2eb25dcd367014619bc1b180bb1b6a2ee43b085270aba53fa925c4e309694086039809e9e1302241d4800e9dcb40ac131902112fd339615482ab130924ae4ee870713bd028e4e889cd26be339449586cf0bbe1854051924b1dca05d40bc92611546102474a803101e62f7476794771eb21f7a772d35f19ca24ac36785df0c2a028c36785df1dca088c784492b925627328a0d02b13a93ba64ac895f125225145ed867b0baa27c451d8c4914412f6e5218a231ce61d32495c0a305b2492ca0d8ce517b624ac4be958d25a23ba42ae956f29e21a7c5a885d50cf6152c8a0535b924252b2774cee92496028ca0d92d129e255bc2ea865f2b260c1cac682d919ca4d7c9fa88170f9a4ce4551939102f24d6c30a53f58b262f6408b89231202187430f839927df08e42b64ee98146492c67286711dd21a7c16c8e3d1396257c4ab894516621d3c815826313453ba61e282d92836390477289c91c7a272caf682e912be255c4b1894512462cc441b92d12056045c774956f0472268c2ea861d04c639d4226874f0682108442685991f494f862bb851ea7af24b44bf40a399ca4f4436c80a30cb248729e8c6d90a7e30fa672cce513a14f265ed892aa75714d42998840a753149407a8ffe99cb33944e653a780ea3fda973c2ef25cd4e7603e800ea71b175c30e5389a29611344a18921189d4dbe37e8b34a69313841f084da99cb1e2c9258ce526de)) (q (ReplayFast.packedGroup 6 0x16a45d3855d01c607b4718855d01c609b40178fe1001e035c14391090a4a1034409848d0ee20c6c9474ba78aba3f8429d8b412a9e2ae406a8d79001d16a6000855d198e1e2c4af89231c924b142ae8fe10b5207d40f990f10ab610245d350f181fe033c292840d001e3ae61439109244600f22d4c55d0b523ae42ad45a9819e04042d44fe18bd6103c7af8fe10bf53b6624694469d73102434c871b0e3a17ea724cd0922922ae44e381ed001e17b41428ebf2a621bcc9144cc78aba0004801855d03da09b45458cc71572003c718c5ed02e60a149b44d798bda3f8401e4cc783da2a2c29389cf0f52461c114873f02e6003a64bc48928cd01be51e8a450e0e1ea473887df193201ba645c05f0135000600089cc990b035461ccfe7237130462f593029817035c143910916aa0b9c5f3c587175b07cc01e4b7b8bda0a147184b5f850e44224c2c30f28211686387839f0c3906ce0c0829a821b2dcc44e8f2f1092210c4498a6902220b240a982c68003028c00089c481c74a0496240038bd6103c64b4001814619bc001800101c61514364916700921f4c25a8f89097a203427f8eed056e434428f90050012012c2c88e03247e068415040e3814619bc00180010e86038c0d986cd0ec21d8c6de92810b42271c051810d0cdd168627b85c901ee3eb20d9c9c7000206cc07180a30cde1d0c086c9a1021a0f1471e95ed12b2255c4b0870f0e222cc448787e3062229a442688dd139e2dcc0d68f2f0b42270a3ecc52725021efc0f682e9175106ce02480a31e6e19ba071c0a30cde000c00080e501c6271a072c6cb0812121c1bf85430879038e00180010aba038c36692812372295c5f385cd194612f2071c0a30cde000c000855d01c603943d487d9136e17348ab895f0366248c5bd40e5814619bc00180010aba038c07289b713561e2c41ec95912be255c5a581ad12462cc4462918928fd03965ee80e50f150f7613d8ff681cb028c337800300021574071921d12be248ca3c85cd12b22dcc5a580a30cde000c000855d01c603943ee861d072206cc79781ad28fe270a0d9c55d18224e2a072c003000215743f086f301ca452455c947b25890396051866f0aba038c4098527250207b434b878501ca0ba410f87bf0ee24e2c1ee8c1081cb4a040f689850d31038e27b853b168243c489b954f22921d843ad80ef023601240a09425096e005e033800e8003271c00080a3000619bc1e2874301ca1b240248821002e2804a178a1f0f16255c59881b30eee1de43d889db01c60ab6951916a81c71e2c4b0890f12be248c4ac8b390a4e2f442ce841d107a038a0d9c7e3060e0ab4a7c4017934250bc36480491042005c4df81b3138520f638783ef88821872071c527154612ac2cf859d03fe038a0d9c78b12be248ca3c877912b22ce47218961121e1ec43da82a90a5a06cc18383ee802f208400b883c930b145c172483da2ae2d7c4ab89d516621f8c18382ac802f0aa48ab8b7712b2257c4ab89610e222ce45ab8b31121e005a410c6c90812121c2a4843c802f1f8c1838b9d0d920f145af83111386005c1f785f58812121c21e43ef93760ab613f81b9846236e49a64017909a20ec15485271546167c64581ff0666005c410816d0371039605189c50002028c33783c50e8603944d389b70f520ab44d5878b12b2257c4ab896116d6345c5a581ad12462cc4487917f23122e7435f9414855b1ea44d383ef05562614840878b135225644af8957092e2d745a58923166223148c482ac87df1ea43c68b7712b2255c387871116962cc446282ad81921f8a0b7cc4b1ca903960b78001014619bc1e2874322ae25644af895712c22d2c4918b31121e51e40728a0b13fe1ea446281ad173a1f8c1888a69109a23742d040e5821a03920d9c957166209644b188370fce50243878eb881cb03948ab416f855205ba072c95916e606cc072416f8146000c337800102dd08c617082df019e51a20b7c78d12ae2cc412c895f124651e44ac8b73091621e40b78a0b13aa1ea40d68f2f16ee2e743f186f3060e0c44534827f1086036c6de80311d7e3f9c0f680d71516003a0b7c78d12b22dcc0b781b39e5e273a0b7c78d01ca04363d489ce81cb257c491947912b2255c5988b9d0fc6273c064cb4b035a5042000c0a3000619bc1e287430aba5134072942f000226bc5018a210f160aa44af895712c62d5c59888371b1627743d885670aba19d4086902b0192302c0b78ed8821b0c1c0d9956e8193159c60587e104ae3b6411d9045067e03240b681b70b2e005c41d883d1d3e45d442140018aba50bc3a1810d134e26ac2b0878b1352255c5988d8b13461ec4156902b0e2200041558edd130900063c58963106e25645b985cd000241a489c85f88003159c2b28a6910b6258c41b89571662256459c823127ee3a940128001022a018476b42ad860e0c340d989a284631f843888a69109a210c44a826520890436154878d021a26fa106c307061a27540d9c27f1b7250da08ac961121e25645b9813922e6169420e91dc821b50bc1e2810d12b22dcc46c895f1246258c41b8b57167244e410689c2821b50bc1e283ef13850396a26855d0146000c33783c50e8604344d78a03147e1ea43c5895912be255c4b0811516722d2c5ab8b31121e2884663938722fe15942b387bf0d7a1afc07285f50366) (ReplayFast.packedGroup 6 0x2edc0008665019228fc2e6895916e6328c4af892302161f643bc8e6f12c2243c18387e70de631f4718800f157243e4724c31928e138c62f681f515de0a147128697081a00ac34f80e315fa161c0b58b7f27cd31f651486650146149c940859d0d9a09b423494468fb31f7c3f186f3060e2dec00780d7050e2d7c6058fe705c2380c9408fc1025248bc182410b881e31f406785470a4502ee0498e310192038405180010cca1ea43ef87e30de60c1c3c5895912be25845a58923121e1f6405d8e49138e1ea43ef86f30fc60c1c5a587d916f608f42e683070216270406b8287223a35ac7f3840900e648bc0184e498f521f7c37987e3060e2d2c3ec8b7b1816003c2f5840f22924184a7248a991520c4442647d9a5021b343ec410b9386003c085840f1fe231f2049ce3101920384051800117ba024c4e740958a76492a049c6650a7602ec25a84e309f61e2c4ac895f12c6234441b89c716961ea43ef87e3047a12242c98743173a0c1c0d189c1130e0e6c6b58113006a0f3413f8899012a024c11888c505d2464205dc0bb1f323fc46de4e31800219944de40c981922732179c1930079032607080a3000219944e380c9138a271c4e789bd137e17349ee8d150f1625644ab8b73169606b45988c1d0fc61afc17989ba90f3310c3be915e8193199406489ef146a28043d4878b12b2255c5a58b31176e1f7c3f186f3060e2decaab8a111816003c2f5840f11f61a5434e81f329ca3922064c9cf0f5219943c5895912be255c4918b3123122e743f189bd137e2dcc3d485cd18ea307410880c88a6f21e44ed416f8a6e05ba67accf5183935e612c89d485e7395429a82f32b5921e65ee82588913122443c4cf58d7e03222d4c52f0d7a349a070c0e1139905ce8b782390fc104460f6873f02e5038605180010cca068c0708d3f26ce0444516939713de16a4517411181c24d9c0518d3f000219940d18111147e291c4fc942d0b531e2c0dfc95912be255c49489231662311462790a9047211347e48395022e214445a8b1f1852053c0c441118222038400081bf0f1514de35f82f11b4506fe332895913922d2c5b984a30aba2ee4383870b0a6e27c2088c0e126ce028c69f80010cca0444516939713de28bc51a8a010f1625644af8957169624a44918b31188a313c5bc90a9047211341ca81171f9215b444888b50a5645fc3df86b10d5e3adc839411181c2028c69f80010cca1e2c4ac895f12ae06fc5b98923166228fc52389f9141638c46228c4f215231d41b68c370d5a04420dfc95916e606fc4e486a9183a3f644f841bf94063f645024111847205247e98fc91dee3e1a070c55d0002199405181110d3e1d843b186cd1b7a03846bc8a35140206fc3c58cf5143d038608886cb1b7a1b343b187610d3e16a49ee855d0146000433281a301c235e694091b90a362206078883d9f3212f2070c0db0aba0e3c0df878b12b22dcc4ab8b3112be248c5a580e1107a368c3dd82f1226a22045108d7913fd22062b285670a5614bcae18a02837f3ebc2e280ef0a3d04462d4855d037e3b640889281204646e2088c1110b5206fc2ae8880a047146c20480310196033464bce23001d2206051878b12b22d2c51a8ed911023ee4a2148818092325c7d78031245221c6ab1800e822306fc02485a927ba157400086650346461c44080e1941627e451f85cd18ea1e2c4ac8b731c6208444af8923113a2ce41b689e50cea1d0c0888a290aca159c0708e431f0e3a62070c7810936408c0a4814b22de1f7438882cd058a211c07088708223282c4fc8a3f0b9a31d410886750e86164c64b81110062109c06d8e98a30f4a048dc851b0812295c25e48818f1616a40df8ed927ba15740008665034625644af89571696248c59892eb2446149c8c388810a5626fa440c88112b1488e3df8d270426488a975ced90092157464b8faf0062558c2ae800f2453494471151878a3e146c0668a949c4717b47af8e23007922065b98a2113da27fc00785cd035a0db40a38c1d15fe1afc0b8902311023e1c4244ed9801a17ac975483d93b220f44ee4e238e3a50920dfc0a3138a00ac02485a927ba157405180010cca06fc76c9187147e4e2c2e6878b12be255c4918b3118fa388c007808905061384a5081c29c4717b40f58ebf0de61f84183894d2bf931f62f5840f06c231f471151878aba16a40df8049000248a428f9187009a12f2911d2230f7d48a6051855d0b5206fc76c81ff0a4e1e2c4ac895f12ae2d2c4918b312b5a488e69386bd138615942b389bb05e6570c4e34ed9805e14ec5a091492aba4f1c93341bf8aba06fc76c516ba3d23de276cc0a300021994684914904da00bc8b58ed9001d45ae2f681eb129a57e276cc51f0a36034c206928f1db106fe8b585a9000209b4015855d2446147caa791e901a6015401e81e7060208a40df81c7053d488e2ae9187a29209b41808173801e05cc0f58228a2d716a44e7882f0a4e51ca89bc5eb081e23ea088ca3f13f2282c4f285cd06da31d43c5915b17a225644af8781113a248c8118149029645bc3ee84510e220b34088856ca2132d644ee50f196b2274a2d4c55d0146000433285a90d3e1b34071878b12b22dcc5a58e491c6228d2724c69f28f938c651f89f9141635e61b691dc998f03e42e245a9814616a44e24ba7881243f22d4c0010cca)))) (q (q (ReplayFast.packedGroup 6 0x33e429f88171546152c1118dba9b1f12149c84d8b91f6038a67cccf913a135e61958a249a2f17041f48f3684731f84450823902a2221267cc9c701462714000921b139d33d652695a513c9331e503832b141532be50b832b143531f669c87cc987f1dc478b8698980f126c0304b2dab5e45ac28f4933908222e674f932f103522a64068c64903b0c6c17340018002274229bcdbd1c45114614282e485a71d8c6638b70855b0924170411183ca0b7a04bc5451812459c3e68b711a7203cc99a40959b7a1c7471d409399264672000c9cd01260254000406f80de1e2a04ac78b138e1574037c95716620ab2000c09300de000433280a3012a025c0888a2f145a1e2c4ab8b31037f53e4854411185721e2c51787af13de4e5c5168d3f12b2257c4ab892912462cc46228c4f041a42a411c844d072a3f2444888b50a3630a41fe8fdf040e19ea04bc9c70126025ca0d80a3000234fc0d182d302221e2c3838957166206fc106411185a6024c04b941b01460004332806f012a044428f94fd0a3635bc25e878b206e203407893c712ae47a45988b451c2d044669f81a3140a31d43c5895912ae2dcc5988c1d0422563434f8c3f02210b4e0008665012627cc04b9593180d025e03780a30002199404980951572147c28d8d6f01aa1d843ad87690fa60bec95182d705a24814202800f29d200f204acd3f0346149c551853f0a8a07fc3c5895716620254a0d8097272e28bca7c8d12812f255c59887b503461d0c4e38111041a1f8c5ce89f3144628144ef80971e5902563c589571662257c4918959125234fc15c8095145a4e5c4f78a2f143e344c9da861d0f5e08342b28239072a3f2444888b51fbe30a204ac9571662271c04a82ad939208363d78d8e812b255c598895f1246256459c8b73012a04443d78ab1140904464ac8b7312be248c4ab8b31012a272438381be812b27cc4f689e92152313c62285610aca159c61b8239104e213442088c907420d341b38f8681272734049806f0002028c04a81110a6e1b2402480bb055a00b401784092722447487e875d001e17ac9a340bb9546144c28a80ba8223271c33281110d92012410687d30f9a12f43b380fd0f16255c598939100620becaa1420d8b9a19d43da86650e86083416987790f62274c4ea878b06da31d44ac8f8717a22dcc2288c1c85a7199410682d30f16255c598881d1af1217e10c87d285a719940889426841b04443c5895716621b2416987e7060e57ac106875b22cd0836364820d037236e4016840910be4d1a169c6f305a600b40178409268e2bbc42fd11d10b717ac00742d38d9208340dc93bf0256103c711812b1c92003a106c7850d2e0b4c3e9416fa5461f52088c6c90a4e2a8c2a285130a2a1e2c4ac895712c22ce4598890f0176217c3f1885b2add02ee17d81ed27fa1e141724095812601bc00080a3012a1e2c4ab8b311b1609644ed4095812a1e2c4ab8b311b1602ea04ac665022219d43da87430b9a50bc3c5895912c22dcc487820d0ef21ec44e1809513a627541b68c1d18ea3a740b7420d8f16255c59887e3012a083440ec78b12ae2cc43f187df0e222e744b0890f0b9a25645b9825913a6307463a82111039217e3d889d31562275242dc53f154607fc3ef87e3173a1c44ac982591039025e42d88b9012d20764ec89d51d3a14b48494093939a028c0378001138a157404981118d9201242a2851f0a361f4c8a487cd097a10243ad8a57264e0bec9e340938cca1b240248093022250bc9c3416f9f0e05ba088d42f0cca0442361c9eb0ac227b2088c78b12be248c08889bd19c62702049c55d0126151428f84b5097a13a47764093938e15743c5895916722dcc33a87b50e86173404a80930ef21ec44e989d506da31d45588c1d1f0e1146213816f84223a62049c55d0b9a1e2c4af892312b22dcc4ab8b310982024c4de81110fc218748b7811704720834226856d06da31d460e8149042229a477b8ea517a104463c589bd0b9a25645b986750f6a1d0c22887111386159c4df8c75183a0844423882714d23a9442f8933012f17343c5895f12b22dcc4b0890f11a22ce41b68c1d17a212bc361849b004a11bc8b983d1012e0182070c82711920d3204ac6c91fc250dc17d826d0221024e29f880d1add01be05180e101260254519806f14a1025605180010cca0384049809526ce2cb40b7939719f24e8a0b7cd3f02de27c451c878b12b2255c5b98b4b1662310c40e8d29186a03b489f416fa6ce1f640b7839b0f16255c91c8ef081cf039c8c8416f82de28523ecc9f302df1c1c3ef8e7128b10256049936701c2000433280a302de57cc0519367012a1f6469f88a913e228e4510878b12b2255c5b58b7316962cc468b8c43103a44fa454c0a326ce02543ec8d3f17ba1f7c3f18b9d0e0e1c444f98a230f1625645b58b4b1152207635f8c6f041e368a0b7d3672be64d9c3ec8d3f02de27c451c8a030d5220723ecd42d195d05be5ee8d3f0fbe1f8c5ce87070e2227cc502878b12b22dcc67a410b8502464a064cb731696310c0b74093939a028c4e28bdd012502ee12c89dc8127024c0709542812b14ecac38f990129024e5ee8093019203840008665017628fc2e6878b12b2257c4ab8b7312462edc651810b0fb21de47378c7d1816003c5bd90750eae03547114c7d812602ec070878b12ae) (q (ReplayFast.packedGroup 6 0x3f841c5803d01ca003c86b803121f3033403484b7020613fc0a250d783ce4b1a7f0c58b0b1254fa61fc0bb01ca0f5c02480010e3230fc8a4851f1a3b4c9c64bd3c7097930fe000908301764a0400087ff07ae0c0433287191d7e05f496381e70ece514c007925d0092251c20683e10a4a013425d4adb863a333a1ebc0bb00024a4494092c507ae0e2c2c58c9690432eb42c4848c82df00b4017916a8177000438c8821017605bc3328adb175a16242c5803d04d61dc461f848d03ce00b48b54bad8e321fca56dc0010e3243e4410c0bb02de199400087ff100e1e2c4ac895716962edc9258821210615742c2919d175a2b6c661d19b137d2eb651f955714152b6e88495a10ef2306a1c5c5eb081e0e2a410c0010fde02ec3ff880710420c8c91b48218e3234246669453001e496492b84090a2e1a5c018878501fe2b6a05dc0010e3220843ff8bad0ff202ec62d4bad8ffe2eb2410c0010e3220843fa8bad863e48ba410c719100e496c4108cc32322033c5d68ba699871c646ed8ba9175b07cc55790829043201c18f83210fde388c7f088211f82003a410cddb0beb003c1438787089f035c68e873e82df000486b816f1546316a0b7c0010e3248a4000866f02de208486b80490bea00c476c87190e86201c3b4844f001e388c2c58935864a420a227c7d7007e033453b85230a3e162c2c287ef007a113c3498f42889f390471e895916964674115895f124619d434b82530b9606045d69573138e187c310844f0e2a0e7449a881f04f2273cab987ad18d626fa5d6ce3d12b22d2cad189ce904305bc86b80010e3233344108cc301ea03fc5d687f4999b17b46668696998700040b790d71db21c6441080f501fe2eb484490830b16144c01e8e010d32091c3c28e44975b3b64007871924ae1a5c3c28adb80ae049c19194d09043435c0b78ed900021c649c780310f0a102492c86991de639120b7d0d70cde01240008adb0ffe2084551816e95b7435c000871915b646440678cc300024ad42c585890e321fbc5d68ba78d2e1e141734adb80021c647d78ddb1986000438c92eb005a10245d3938f0d321e148af8adaa5d7000495a87ef0a2608c43c28e00a56b000489fc31d2105435e00087192522435c3ff8bf90fe61fd42c594030a26316a86bc00125221c6475f817d060244fc5fc87f30fea162c86b513f800244fc684929106021c6475f817d258e079c5579237a46e420a948c00124b71c640f686970d320c746889082a49727e489a90f0a45f0c845fc803ca4531fd4911cbf92469486e2c287f2a2d745ac018519d9436436c5ac89d6a33714ac4e15193819e2b0a8c8c0490e3200c42049391277e1d9c3fa5187a1e227e28b5c40924b5457e3f792910a4944fe403871921f315d43f94cfd80d6466267cc923128a1c048b7822f0e9d000600089d09167544c25e4001a89a00044e64239916642a2070c6d50a96028e55087d08003271c0008cf901c208e40518cfc9f9312e474cce310969392677684b89c633bb499d40a381460004335866919f238c4070869f03461b5406d85cd13963b3c4c38e4913861e2c637895912be2dcc4a289230e9e3aac5c58209231a373a724c3c50b263a644df84f71e6e0fb47248c589d3317343c58c6f12b2257c5b98945124647743a7874d17220dbc1048441094d08e634f85270a8a2a8c29f86d7138e0b644e589c3139226fc3d7878b12b2257c4ab8b73125236c44a28923166230dc87f874f172257ec8549039209233b445a8fc881c3000411c80e119fb0b644e589c91d321e2a070c0010472028c69f8cf90cd20f1433585490a7e271c16c81a319fa272c3c5895912be255c4918b31172203845c54cfda546205c3e74239938e028c000866919f2012411c90f881c3038467e50f9a1f2363c9b550f98f16255c59887d32546272c37e959899fb26ec3c587b119f908e667c80a3000219a41e2866b0346173429f878b12be248c4ab8b3112b2205c6cc89cb0dfa2e2c5c8954301c311344e189bb0ace1ec474b80e10471424e79d800e9b33152495187ce9a5f1a843d795fb256a36644be818104aa245c69781caa04732645c84e998f5e25644ab8929166243fc63c8c4187fa3102718c9cd138e000474c80a30cd619a4718801b139627243509022a0e713fc25a4e99938e000471889cb1d32418635089c8a047270c4e4878b12ae392459884f3236627027ecc78109553f4e5118a05142a158486090c30a5a1f9c1878e2e9c6338c44e64f178a921f3274ec53f0fa538c67e98e310d3e271c05180010cd219ac78b878b0dfa006c4af894512461d3c5c582af1b0d38c60008e9d102e38c43e68cf89d3f088c10f81ca9d3b3f4c74e80a3000219a42828fd31d3e38c4335801b19f201246c792a3138e3f6417f813f01fa0abc0604fd98f16087c111895f12462e2c0c095d29fa700044e54f2d88124a8a74fce3119f2000474f88170fa13c5e0b589c71d6f17346374e9f9c6233e400089cb0fa63a7634f89c71d33028c00086690a0a19ac00d878b1c931bf44ac895f16e62514491874d08d2173437e8ca3233538ee36a87d29c6333e405180010cd219ac5518e311c760bec10f82af1396006c0e581811c9225f44908e719716271a724c9cb1d9e392481589dc9c93060453f8b8a9c77000467c853f102e152c6dd4e318002) (ReplayFast.packedGroup 6 0x4c2610b8a8aa497103c8a493a91db148de0bc8eb4a3df02ec69b8000a11b0ff468b4e13a84a526c0074d178baa384a55bc54725023ffc75a82170d2d241675a861527ce08a2348c6910fed22262068d60838f00040e387f70fe6094492e872f08be149428d8c5705b51a46128916b15e649b401e41c7939e02ec34881c727a11a4651d8a2d13ba1acc2b7c82f2299071e000924b156e222405d86690cd6345c3f6878b0e62164c3eb895912be255c5b98b4b12462edc84681c71462276c5088a0128861eb4425849722c214cc29380292292241401e8105129a070c0398ebd0997132c2b741c78e621bcc2e6916f194618740c08391125e00f44a6829b03864c240e3800f0bda05a434881eb1f5e5592846d3491b93022c01e4d178002222468b411d823a049c05f4d17a46a1fea644c7bb0f7e0bbc8f74ab7817619a4925853b168213dc55b811b1a2d2ade29d8714911302ec33581a30cd210fc6448d3f281a4f8c846924b1b922adc379878b12b2257c5b98929124648dc5268a3f146a291c9de8a8d15da33e4a3790ff2092053c0c4888911b548de05d8c8927a12ade05d8669249611fc64493e3281a34fc91b8a4d147e28d4523878b0dea25644af8929124643fc65483fd156d4f469f1940d1a7e48de91b851b07fa1e2c4ac8b4b256a1ef417789dca56b2d2c49487bd1ab219ec37a914d13c148dea068527246d37261d68dc8a49702ec40c508d8176322437380490cd200e440c853b168213dc805d3c7096d371621d851a991302ec0008a770a4e1e2c4ac8b4b139e272c6f489ba953b14ec69b49678f0a17842f18e44817702ec4e648398ffe025a0b7c323210502ee05d800102de32242c5865926be259c41c8335000120e60008a9d0ec2423441c4a9d8db22a72644d2b502dd31761908c5b96be003a54ec7ff161120862ef8f5e82df02ec32b8001191216242c5857502de1b643ff8c5b18ba2a8c2a4821f091a56dc3b8416f800232242ba80bb0cae16142ae865926be402c6e2878b12ae2edc54e924b0bbe1c64363816f1042557a6e2c9cf12ce50342ba858512ce162491a8dc492cf177c38c86c712cd402e0008c890aea02ec32b85850aba19649af87610eb6402c4e793d124971e2c4ab8bb712b22d2c925919d281a5684ad99557137d4f460008c890aea02ec32b858526be19643b0875b0fde402ca068dc58f16257c49189591696568429384bd096a143c05380b5054206044e489c7137a37144e0500b8bbe259a644c0bb0cae4d7c0008c890db24f443ff8bad18b631745648aa30a92087c111848d0c2a1dc42f08727210600f4208900a991300046449082a807046c01e53f782364f1a644c0011912488a9dfc42d0a49330e38c86c7277d32264e793f701764d7c3b0875b277e50340008807198632229fbc75b0ec202ec9af93bf281a273c05d935f27f220bc9fb53f98a3e12f409193c6a7ef149cad053e78bc607f29dfc5df27b21a5c8628614a1eb2a8c37090f4a7230a1c3b3444b96e62d2c494844a975710349b48bab14ed362e2068d8aa71f0924941851322cd2eb63ff8baca6d714ec1eb4df59c1637d29b4cdbd1ebd4d862e687ad0a561efc4b78917253225a444f88e906da2bfc45184a9095e1afc3c08499058e0b1406f814b12654d3639387f4a65f143c25d40bb8176273289fc279126543e64fe8a0f24ea286a19ac31d0669354e7c390548177000489f858b0b1202ec87c8d53007944fe000913f21f14b1635688d888971eac6948def186a1aa4899842305d203b410782df1082075c46a867d08961a0a753d2c513dd1d9e28a8ea68177000499787ef0ffe1d84024876721f202ec3c58959169627244e289cf04fe162c2c48c351a520ba429382e114f21464067843d0062079401e534780161042997c0010eb62b7487c52eb8ac614b28afd361148d43e600090f922be16242c592eaa6071ecc63552eb807a4b1e19190b8a58b28b4500955714214a464ee89d713a64ebc60d515f8002457c914525b945a27bc4808a10a4af280c4fe8ce313d148a65fc9228a46f20bc5e4522fa01e00f2914c7f321061c9c92e521ba29a276a8c8c58524362fe48418727007a45ae2c28127024630fc292515f80021ffc87cc9cf0176435e3c5893d1a3b34744e24fe1939e3afea068bc92ae63ee48a68d1d8d52272261fd3491ef102ee00080bb0ec230fc6a98719155e1fca567cacf0fe9325e18f8b7b001d30fe05d86c90d3e1e2c4e7893d92b22d2c49bd14d13751c566fa83d68943473401e43d7992e147a05dc0bb0942025c1eb80010176128438a8fe10b1615d42c4816f0e32012449b8665007a388c0be83010716003c49e90f922d524f6180871929be1fd249bc66f091a1dc4135803c8e2b00045d684a18176012400087190ffe1d9c1eb8301187e19bc25085890b161fbc7118fe107164e4401e800f0e2a00c449ac06909791c563b490d703ce5752250c3d70ece02ec02480010e3212848a4851f27223472250c3d7187e000433781a30ffe1d9c05d871925023afc8af89350f16257c4918957094619d43a187d7007a10fc4a38f5f07220d7400785cb077e00fc26089c70c3a188411d8715127a24dc4448189000a0544250887523d6273a8afc001199f0c8c6674c3f80021ffc1eb8301100e02ec0248665187e16242c58e2302fa))) (q (q (ReplayFast.packedGroup 6 0x5246b787ed0a3e02ac9af86f31c7a257c4a282cb0d3e259e4e5890599062682301d3c70a490d9600081c70176000c0ae814926be0704a2c8207015619c455181ff06ca3904301878704ee26ec4e489c70baa4552301c0ab038e02ec0a4935f03822a8c3728e3d12c620dc301890504a2093c4b349059342178c13981a1120a259c17483071cfa272a1b2c6f324da4d2439d80850456390471e895912be258c59c8945124620dc4e589bb134239d430489c7138626fc4c3846d061625741b2460984c62cb2055c001038e02ec001815d02924d7c0e09459040e1bcc32f8cdd1ade147c28d87ed07fa117c39d8a8f048a02aca86878b2aa2257ca2387d3128a1a7c5ed87b31dd102ae32f80010a3640dc28f8c3f299a47a428880ad015603cc0e586090fa5337600080bb038e000c0a4865f26be070455185490dca05e430a8cdd0d2147be22f841099bb49b4a07487d96a21f4c30a85ff84460bfa0e0c1c1038e337428f80010176052428d9043227e1fec6ef8307129a2b2c3c385ff0fa6432c028907f054a1e4c4b188370bfe1f4c17489cb1cfa26820e0c1c70176000c0a481c110f9424e5118139132d337605d81c7000600040a481c126be21f455186e50a96410c89f87f3007a09cc3e48dd5120a253466e487d8cbe1a463c5895f124652b20e0c0012126070428d8691187d070600090930a960704338934923d21494348cd89227e022414a8ddf1596003a0e0c7f30f921f142a48aa31b124d7c32f81790c2a537c3c285e3281e3c3c48293f10392070426a829e840f15141eb415d8a7e20046b741498176000c0ae86f30292146c1fe878b12b224a44e489cb13761ecc87f89c48293057437980bb0cd6068c00181c70002149c2a28aa303fe1a449b9878b12be248c4ac8b7312ae34fc4dd89c90f66272c4e289c7137e45bc1b3913d0d42052410388b910f91a46551869124da1f143e4873b04960914114816b1392272c89e89c4999b28046668a0282bb02ec00181c70002057428f904318ae432c06c918b9ae61f4a0aec1c7000205743e287f282bb000489f815ca2ab27244df9303138144fe19187fa82bb00040ae90bfa08600f2849d16b1b11410e19287fa82bb071c2a5815d1bab00e4005840b01b214920aec0bb0006071c00087f30f922a8c4a687870bde059c0ae822904aa1e2c4af8945139236a64e290df2316272a666c6f521fd2cb619f8c1913852a2e74a851f044603cc0184003838e02ec001866b0bbe1b3c9af861511c62a2a001c1c700064d7c91b8aa31d2a25b617f88df81e6147a001c1c7017600043348003100214fc81890430e5e1cc4a0185210d0e42fa001c00311be452428d868d0e25237e00080030e5e237c499d2350fed237e00182c3038e1e2c4af892300021fb455186d70092152c37988df0f0e0a0414189c7001e18741c8892e91bf1e14346949d03851dee211946c858727142e689c6840f27144e3817115f9000e00081c7017619a43c58963106e25641618957040e1fcc3fd8323064a000c3bd83071672149c551854b0f8a514c6ea81431376237c15282ab137e2704007898718e2006c03e915491bf07fc4e289c7138626fc4e085cd092e320481f8c6b1c8621761b3913e858700040e38207017619a43fd80030ff626ec161877b94ee48d2161c7fb060e1fcc2938aa30f8a3334a2981ff246a256444e877b0ef210fc206800f0a4a1a6401f80c303ae0b0c4e58963106e256459c82ed138a270c4df89c11c8612ac422884310ba018409c8c8d05560cfc2b1825b14d1000e9d680032692022414a9092840f151428f87152292146c06584090daa4c9a0e3c0bb23de164c9e881c70ce20f141038a4d147e27944db8a470dea175415482630f1a257c4b18945124620dc73a874f19521c2421086a7088211dc46e88df109a210c18590448597259c3c386150502342c015817a840f4f4405d81c7281a56020e3c001038e4d7c8f780bb27a2510ca2c936b0de6197ca068207149a28fc4f289f9148e282c86a85d50f16286c4ac895f12ae49b449489451246472c79f8ca907220e54270926b0af60ff428f8d170d0a47a435381dd01b624ca103c207059519e6231845f20310b2e05d93d1038e197c9a8420781764f44a219459289a1e1c13b81c726be47bc9b5865f281a0a0c4b6878b068625644ab8b4b113a24a4a5a85270a36147c59683fd0186036ca2d82ef229a0b2c2138207139236a433c81dd1266281aa2dc9dd13c2277c3518d16a8b300e401b873aa89b00040e380bb27a2197ca21927b26a249b462f913b09c1510e00087f30ff6510c00081c70cbe4f4405d916b26a1510e00092330002071c32f93d10176510c01c803b0f0e253414a92cf26a1510e8f78001038e197c9e880bb0bc649eca219350a88f27744f089d313ae43544ef5443807616349f890370b72146aa15c53b27f12a2e5458712a84f1494a1595269ba71cbc6e954259f5e494c28d5415827e1702a08c9291696503484694b4a4db118c93651efa7a247bc05d80012822472c970508d8a4e56c4ad9915f0a361a8c8464c5f80a2317c292842d0a3d504605d93d123de1e2c4ac89cf1696117c28d85272969503e2f0913b082249aaa04c78b12b2257c5a5892329e54f9e8a48d0924954f460e3935f27534ea49dec5df0e254ea692586d31d6a) (ReplayFast.packedGroup 6 0x14ec66f87151f323cc2451ce650006032457288a30b2620143f98aff0cce273c37989c5139626ec3d682ef0d6617348a68d7d12de245c4908b610c3e06944d04aff8de6342c4e286f315fe272c3598bcd17752bfe5dc8a0695cb000c4c8934909e2022404584d9075a0ea48f3803d001e1e5c191893a93232b9400148a39146273c4e289bf139626ec35985cd0cce45343d6896f12e225cc48b890f16c217dc94c8367138233e4493c9210b9a23d424b8783138609ec13c89a1103e2c3c54292eb14d1228e33682b115fe27145c6892713221acc5e689d91146274a5e6c6b3229a25bc48b91e0932327843d68990924f249c4ea4a65995e0cac66389f526c6482a361cbcd223656c49b8832b1f7108d66ff86c31396299450089ef146e284424b82349dd3452428d8787206e17b4897800e9ccb0324707c9cb26da273a6f7ca17140e28c460689f4977b2ef451b4d87949a28d44fc8a1b1b0e03aa5e6d3e322364dc46938bcd12e228c44f78a1f24c628ba6c3ca4d0dfa2952699ca310dfa28da68ac0392a59342e5268a35141627e40758a1a9a0f245c67dd1e3138933a621d86f095ff28d457f8a0a99c324bc6ea83c099bf14ec27c84b4998303d46854c899ff21872572c1bf0f2a1fdc59687f322d6473c5724bcda2360cac66389f511462892075c49706da338c8fb891f0d6e1ad40754bbd941a27ec1b693cc846b0e6c6708cdf0ad61bf44ed87ad29f20bbc907902b2b4e359c35d86b912fa25ec29a8921113a2104311823505892eee4eb91f913a52ee635989d524ae33048a64a658d660cac5068a6513f52c0679487ba8d871b0c4f34aff9452286c24b85cd149a27e41b6839b08ea3dd46748d330abe158c46688cb16e62c0457f85f719c608448d44b8d942e283c4f589fd16771acc4514a65a802341a4c8c9f52b620db49138c88924f27fc50389e908ea1acc1cd914d12de25c448b88cf124225145b083cf171a311c0b580111b0d1b0ea9789e0819303244e34415a70e4802064c00301922ef44e889cf0192000c5de86c31676105245cc56127d11b0e0018655138a000c33080c90d864eb45de93dd137619844de89bf1382203c33a86630736125c58b88eb130e22e44d048eb8a0e2f3245cc49706da173485788cd11962dcc59c8b01176e310c2fb8c8119c651e460d85350f721f74086489b82ae003a3ecc39b162e0c3417785cd123e24945b98b4b1142226c62191611ace306c388810c8ec70e6c5dd46c3800603245de84158cc648720dfd39709b503264e38003037e1e5477486551a7e198406489e514aa291c4fc942d205625f44908c4f12020e4426c8a1a819306fc3b080490006203c3ca8ee90caa198c06484b50a4e2744a068415179225a45988e170e0e52a220ad40d1faa0e445e4896f12ea248441b8c4f1d2633ea0dfc9c70ec63ba4001866327861d8c77480030cc606fca2443999772247a1cacafb26d63f520dfc0030cc63ba43b1839900061984a0687630caa198c77481bf288234fc1ca86c30d521c1c90784148d871b0c3ec441593ae2404491897f2acd0e56a068fd507220e541ccc06313bd0e563548707189e2ecc48f8363169647fc87b41bf8ec6000c32a8661037e28b45108a39140627c451f86a906da49d45328e08837f000c3b18ee90cc64f0c064c0030caa3ba433093ff117234fca0686630e86032475f8969166206fc1ca89f32b2642a21cac39513be356451194f126c106fe0df8a2e872b0db435487071bde482c489891b15660e441cc83951602249c469897109b23114574867d22fe13d40a789ab13b210544c840c9a81a032447589f313f627bc80392370d863c02475cd3f11d628dc508922926b23992475c36d11d6345450a8a2322be2a9e2b08aa69a2b1aa438392c923ee25bc86d8d2691d74d4c4758e0e819334fc4ff89fd13aa27a45008a0d22aa15846268d1512f60324981476380064d4429d84f90b7e12d43b18048a6a3000c32a866126a227745168a39140627c451f836d29254d4600186551dd219849d691c18b2634fc45c91c11436295452389f9146a125c1cd942d06da2ecc30e86ab0d5a247c075cb3901d632028e0d1c113e627ec4e993f113dd470645c8d3f281a470451b8a1124524e8ca7c84970736247c6b388a0a38322e4a0691c114922854a7892692605470635491c1143a275c9a8920ea3830db46f7891316020e6c62791c09173282c4ea8a05140228348aa88b8a7e348dc45cc6a9241d11ee1b6939e882b3acc45c841511ba11ea59dc53b168213e459d93f709714f4613b88a081d703ac25653ad89da2dd49cbc4d926d740dc4bc5351943a1c1c50a53039a7e240448f892316e625fc3f094af06da383a934d23913a148de4f9870713f548a69cb8a36a2ab28143838a0c9e7f14f4202851a9e2f27745168a39147e1aa45748ae795ce4532774c003100648a26c0c5451add2cb63f98b2d0fed33763718f16987f50ac3fc40eb81d64152301c60309752cb693691ca92f3146c934852486cb11d451e86f50baa28645bc839b092e24944908cff11a6243c4a185630abe0f3c3a98f3f2a423e4c12d89790b490b2e13c83dc85834524a93851e838f345c3a78927127d070691987fa8007000c4e6414984b61c046c040ab858231aa001c0bb00060704a2c800106ca146c22f8a8f038e)) (q (ReplayFast.packedGroup 6 0x8d640790b483b3273c4e381d9046a1f644ec957313ae279ca39856112de23d49484b3b8bbe1b1c307861128c205e40ba9260846b000c00881d9167608d42ef80c8846b08d40644aff9a462bfa59dcd2b1006391c2854aff84c23e4a466d4611173551c862869a83b326ec0ec87d9937e270c2958d5c83b326ec45c8011137e46fc24e82ef0f5a5044648890912de25c4474892d211a272c4e189871382272486f813918e2175466581db03b216942cf805f0ac638ba24ec5df046b4f9c38941498f0e056c3084029856a3e02008c9cf138e00a400884ed029100a64e3849d005200443ec880504691f6601482350022164c57f87f2893b271c0088503029300a459d88051c1d04361c8846907e100a6008880f000600a4276879c805326ec4e389c50022203c001879d1382052415880110a060bbc3d682b3137e125c5c691c1130e26f44e889a10cea0e6c1868b17215e1f6401488cd119651e429a8533021a12725c6c80f244640d259dc0030f3905260088003101e1e7a008c9cf00222e3400191d90866271c0a489bf13862cec5b0c4f1124f4b0c1fd4149938627144df85cd0a56272c4dd89c11bd20bbc3d6896f12e6052460a8917121e0dbc1b38b610562249a5c6c9c7171a000c0088c9d137e270c59dc9c50a56341c4b789cb167643c25c6c9c3138e47ac1618011000626fc29595a112e6243c4b7892111ea23a448b8b8d13761e0429582ef04f209ec4e589c519f627043d18509211e0524587898706ce04e440f859f0ac629a25c6c52b2b4225bc3c188e1892e2702008c0111173200c132d2230fed00ce278803d0246049c7bc85248023004445c8e0f04ca00ca45cc011102a000c3cf48239d7625f220aca29143e28846bc8a2a85a7331c5004265854a56cc7778b8c802335f400889c28053125c2e68b592b4e48044b7870f0e2215ac474878310a212a413c827b104500464e389cf13a200a400189bf0f4613c44e289bb137a0c340084029805200cead984148053273c3a1800313a21e8c014852b1aba26ea014cdff13aa28044fe88b905de1584298852f24061afc01488e110922264420886d141a436c2b08259130620dc4c0890f12f622744be88f5061a37bc1e2850905a626340d181390b460cf423c803304c937be86d913528760e6c3c08f470999361627a919e9afb0ac490e4d5d93a21f2e4e087cb139d22e645c89d4971b277451f8a41144255bc4ca8f1b221122e65058a0d13fa1f2e2b09200882b277451f841514810b4e5058a0d134e27f445c898c80230bbc9b04003800600441698d710a8a1e5425c851f096a03c402486d51e0d0b4e008800305a6264429f87ca93231ff46b747cb80062e3432d865505a6264400887fd1e0a19749af87f715061bcc55187cb04463ad487d86152396172c3c2845f12f241fc4e58d0b938e26844e089bd138625941cd847500263222606c9c7137e27144e08c0d137932f66f78a3a971b0b4c008800315061ff45c687f707d2472c22f851b0a922eeca414bcda0c227125ddcc57154d2ee63979234971b004400182d315cb2a0c3fe87f704a22b2492e4aa7801647bc29242d3800600441698aa7101614fc63287cd11be2d42553c01100060b4c32e865b26be228c0df879b0f2a3c146b78aa30f96088c87d86150f0a1784454c00f011241fa451c6550cba196c1e7c9cb079e512437e806313ae268c4e989d90736158423a8e7885a7000c0088b8d000622a4158866705a600444518eef037e1e546b78aa3138a27444e389bf1386007c4de86fd0b9a446434f87cf1d3e06045c5892312fe5662451c0031152199c4518ae51459228e00188a90cce0b4c4e380110f6a2744075c6fd154e03ac4e088a3137903ae4f680eb141d2a9e4f489fd13fe443492b48a985a61d0c00180110cda4874405853f18ca40c47d987cc879f018c4ee42d380060b4c33189ca85a7271c00182d311520f3c00142d380060b4c454c66113950b4e00880030cda202455388a90a7e0b4c3e64aa780060044336880928821734a248aa700c6149c4eb93af13a627648b3839b0ac224ac67f4aa7a892018c4eb89d513a62a9c4ec4b8d901614fc6b74ae593b627bc51b94f91402287c50887b1092e1d8a451c5611ee9004600889c68193272c4e189bd295a4eec4e44011939e000c008935f019219749d4940d1396437c301c9bb13424ba44e443e98fee1fcc8e6925e879f4eb490e4011819200445728e648023273c4e280030192228c008866707d24f2c4e589bb00061acc2e6866709fa45344b78971122e251465184bb1342320c37990df0ff60c941e7923487d314ec79b83e920362d0408d87148023273c4e28bbb0d66173400188a317722e34064866d0022275c4f58a0f229a11d44b78971122e25146518d5d0e9a285437987f30ff61e541918325097600f41e7d3c716a5004615886b3171a00444e989d908ea0f3c65e8ce2879f1bcc37a87f30ff6277c3ca8323064a00f46fa840d0c050046359914d12de245c5b0816b12e2251449088cf0d6617344e189bd08ea311c1cd83cf04aa18840088d84977703244e54bb98006228c0648bb9149a28d44fc8a55143617341cd8b91123e44345b98a291946337a5dcc8a30192000c5c68bb9146227bc51b8a1126b234cc50f8c4d221a3c344be4bb98192272c19589d0971b) (ReplayFast.packedGroup 6 0x3bd689c92ae9b271e146c94e578e16395a4c2c7a9130916f69e385bc8c134dfc3044ee7a74a12d2771c7ad20213ae606b8eb892ef1ebc4bb40c98c32032275dc7ad25cd3ad601590029c374d9c8c74bc99c362f2274fc569221d2c5e1cf8b1684fb151413e4e9b8242502a73cc03729d53996a808f909c5314eca1a4ab78bbe2ada5d5c589175538962598f068e1317543844df58b0a49aa6f7c19f1dcd33f62a38cfc812b00ac04a4c978e62325a6f1c4e32a2135f6a299148955b04ac5564c698bd231a26bcc5dd2479359e2f18e289abb067c7714d2b8bda389220bc417213533ee23093ec9997105c8244cc78bba3eda616c2d52aa12e9608d955a8aab089c2aa418790862104534818710350dce7c783728b33166419f4b618412084461685990ea92cee185813116d126463678ef491bf042c0c7832325b91c062b181310b3d061e38081870c3d20862938a8a87cf1c04838861e86070c3c38887e6838f158410641bf8ffe488c84840eb8d8e2082019d0092b4100464dd89c707ce00440e3800301d600cc18181bf09ea2cec4e588cd138a26fc4de89c3061a1bf42e691190d6e11d43d887e112fe26044c38945121e04e43a985a50b463a6c12d8ea524810c0e07584f109b61e8c4bc91db19960c0c5b040eb901614fc63287cd1ac61b5407980f90f3a14842e28503081a123a019c3e70022071c59d803300061ed446689cb138e03ac4e248cd8bbe1b3c30788cd0c2100ce00881c7000600cc411c6cf0bbe0a5e30783770e2500ce59d803307ce271c4e589c5243a0ac44dd86fd0b9a1ec44df89c3138256642b0830d104625f48c1827711ea06049bd8efa838f00cc00880031322202c0e38297177e0ad490e47d9945a280c1e7ca21147628e424e89f0852f0f9c01989910022202c0e382b300062e920e3c3cf002200cc1f3873728361f6446f851f0a360ff45a391e900a2022c01580f324f61f4c3c3869f05020a5414b894d03f6377c129825513a2272c16c89c7038e1f844bd89291a2e27220e3c1c729e12d1e26d921309c1237e4dd89c107ce2644008880b167600cc4df83cf11be271c2ea89c891bf0b644c3941b061a4f6c4bd897d138e125c47a914f125223d424b941b0f06270c13c827b1392146c2b083fd098a237c3424b3b80662742596c35f0bdd1f661e7801107ce1f6428f851b18ae2b9401591e901b2136c270803909e245a23ecc033002226444058d3f079e506c1f3921d13a20b64158851f0a36315c572802b23d20364091829d04ee2cb44ee89d913ae4ebc3ec4b2d93a2208c4df4ae595ca1f4c07982fe95cb10bc37543cf932200443e28aa30a92202c1f3803300062d1c5728eef237e2cb41e74ae5968e264400887c51546149c40583e70066000c59d8ae502f248725dcc4f109b63c2426c4b4780222644405803307ce000c5a38eef05662e963d1850927892d1e0088991101600cc90e80330022264440589c50a4e0f9c00182b10f462cec27889d105b2272c69f89bf13862f3488c89bc9677274416c89c11386261cacc85612241208e815882313812cb615a81790c22185c2f08f81070d2b9630886170bc22fec27884db09b20eb4596499180660044001896d1afa1e7a4b6c53f18ca1f34113896c91bf076c7fb449d8d4244621f3c0111012127429f8c650f9a237c5b841d990123c1436c81d90f9a17845518223043e352c1f38774893b00cc00884599012440c90e428b8eea3744246403380221ff41f480110ffa1fdc541832515e6000c3cf92c30562391c3ce828b006605748e5850b08b20fd41b189910a4e272c4e087fd0fee0c1c4df89c3130e2684958922511590a2e572801083b3337436c8bce802307640088003093a13b43d184db051602245d24b2d967625e2019c7f3165a1fdc8e787310065127624e81d919f6273c5a38799037d2d1e5dc81d90022000c3ce84f519f612741528d2b0bbe4f9c3c38af5168e331a5dcc1d917720fa45964bb99aba200c5dc4d5d8006004467d8603093a0a940ec879d09ea341c4e78d2b93a2271c38389d513fe263450282ef061a04e411c4d078fe61fdc5fc8727006533ee24e81d90022000c27884db09b20eb41d489791676332e2ef828b0f0d2cee62f8d3b082249ec59d405389b6177c36387870c22014c663c15b001d2ee66be849c971b11d45804b4780aa014c5aa90b0893b076400880030f3e378c4df849d102a180c4e78707938e270c4e8852b28e625a459889c90e0e566224ec9cf03b20044001879f1006378ca25849d00212cee217860e90ab10dc30747d993be158473041d983b2273a301cb3b193908d637e920e83b326ec30180030022076449289c1046a1f642ef8f43138e272c4df89d1130e1bf424b902b241e569c4be869f0d721aec293853511d2183c308884122920d8c00784ad028e056402d881b0d360e742eb83fd10a924962838f648fb3272c4e890df13921a8c907460383b22014001879f046a0ac481a89bb0fe62ee43d686f30c06272a28ec5c50a3a148211ac1d90b2600440018743101e2e3411a8e47220632744e089c71bfe1f649d789e713a6277c4c489a312560e6c00985d5162e313c67f8b47124a15ac6b388d3061e0f323ecc7d9137d32762ef86c70c1e1844648d4611e991f6624b8dff137a27444e4926907360c342ea8d67168d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125c2b084c5073a0e7c60d8efb111623a409c82a700ea453c6758e8d1c9a06dc04884ac83b323d44e18efb00e624840ec4349873a4e320eccc2119a1010601489bf024a1e2401988e919ba273c4e1908f0a5631c449088f5119e17c41a481d9134225743f48987237e26f41cd955712b6188c2af856300823a323f4c13900b61fa41cd8e068fd3206c45d8e4d06e611cc66b894886930e741a4861c83b3248415891b119a206047a44029924223d447489bf092e04943c48033057200a47fc89c3139627444d081d90ac23bec4ae89cf098a14ac847839d18e20d8c02090071052214c3f450078caa1f2a014c8f5137e125c0928ff91386272c4e881d90ac2273c60d852b189a26f44c08029121e321c4c34c218b9630827fcc78900662f965f289ca9ecb162c19087f69e4f27fc4f48939188e436409885630b4533ae2398ceb1e4d308661081a899ff14c429790d899bb1ff40d3cf0519ba4a8a092c789006604940d389c7138226fc4e189c50586272c4e884971d9e158467f8f65121614b41814f65892e23d44908efb171601cc0c0827f03520a7c4d0896528f225748a793a6866725f44a1890b0666168a76ac1310b45392e2e58cd086671f9c1998752845b0e6c67341a984fe31da0d3c22d024a1e2401987fd1b321a7c0708d3f034e28bc5168a11143e28c437a91b513de3b544d68c83128624847fc861e834f08b43c480330ffa36640708d3f0d3e1ed409282b91392437c4e389c1137e270c4e591f9137a3d944d0890504c6250c4a5891710ca248441b8e4b0bf230dc46c916f130e06a40d388f91cd60be27b2c9c721be47e47b289bc9ff3060413f831d1c9643747cacc931e853b563fe8f649b3336643e6422d824a1e2401989c7138226fc4e189c5139e272c19589d1045a325c16e8f95007908b64e5852b139252d486f8ed504593e561908f7c9f272b447be8f8f807a325e64b828701ae417a7bec0d520ea317601b858b1e9e3172284c5090cce467a7a7c40f0bf5325e39881f3192e17ac7a3c40f0d390b762c49089081a1cbc53a85251a1233a416e86988607173424b8cff073e242c4a1897d21c60c0c8618f1f909a3c7c4204caf9a1233a2092c789006604940d7c80921ea43ca092c7430f1200cc6578125138e27044df89c3138a273c4e881af0f522e1c6268307247209fc2068f47223a035c6ed82e09e8f103438d8dfd15de003a092ccaf0f1200cc7a385911c060494094812b04fe0a748e882a29e8f32bc3a187890066271c4e089bf138627144e789d1035e1ea45c38c4d060e1bcc91c827f16be39865bd8dfd001d36562848f7c995f1e240198be5abbe200c5fc92791006577c9f287f68fd339844e447e5806e035428f8525085a376c684855b05ca03fc75c87e5082200340fc47e5881e07d40074783995e2842169c2d314190b2e16589ba8c071eb43d88a54859700442ba85730aee15744e389bf007a274411587b1061a0b2c3bf85cd0baa176416189c91f66180c4e789cb1d9e0bbc90092030fca1aec299853512f6210444e888f1f290b2e008857513a215dc2b9803d045627044e3855d0f0626fc24b954312fa23d4aab89bd237e0b2c4c34783802215d44e8830d0f6226fc2bb8573007a271c2ae89c517ca273c29f880b0f9a319434f8d63044e00c407c87830fd247e44bf89bd128a3e4c4e58f6512091e0e4e8926922ce3b3a165c7b111ea1e0c262914f05952f96901832b0d3e272caa18be512fa26f447a955697a714ac59c8b4b17a6423a019c0331399228e551851e9047116c28d47cb8bbe3d3a019c9c7137600cc2ea8d95137e1f2c16189c91146208c4664d95802215742c4858b0baa172c4e089bf13860b0c4e4803d045636544e787fd1f1d36562ec877d0eee0bbc29587bf12de25cc47488f5121e31c475e84c50e0201047fb4033938e26ec4df89c10066018c7a380330022272c7018d5f0562042c24b855d13a2270c3d8830d2a861d8c4be8981137a23d44878d950cce3bec262898700e60e4409c82a1053a168c0c08785050611a48c1800f138a0ddc1fa81bd0c2500ce7a380110066270424b855d0b12162c3fe89c3139600f48e690df139243847fc8e4b1342261c1318cff073e0e748038f0505d223e445688f512423af4546807700ea3a32803c9c50d421bd43d9849719fe320c1ce89431292245c3c1890f186e17e413d852d150900ce4e789c10022162c2c4855d092e1eb44e1803d05de14ac11587bf006625bc4b9827b04f223d448784c50e023fda7fcc6671eca0ac43d187ef007a14240c982a105360a0c0464cad995a326a7a3cff91e8e1f2e4e889c3139e14ac3e54ff99e3600427f6c2af26213ee69c790b89f6714fc40586cf0f99180e7d986029f6f555c4fc46039f6e3fb432a860329e228547dc89f29fdb53e450889ef1f731f8c58695569f6f28dc52486550c053ece3638be49f27140c7f64be5901e19842458be49f1f1b3c39893d90fe9355e3b98d570ed93e061918f7990064d326cac5090036199c71b85910252047c6ca4f758dea12727b2c66722013d36404910283b3202432a81d90f393d1e404910300c53ca621a84909e3716242c58803245d3c364bd902a9b9714142458dca9e131f5c90e4ee390963b8a772c6f71dc925de35089769e0f541426c4e658a8a3992780c2832499) (q (ReplayFast.packedGroup 6 0x17842f18a60951309fc01489971bfa29865dc8e61001d17d63ba876b048a09ba070c0e103ee06bc66889bf0052273c4e389c3137a27242958c13138a17842f1800f14c2035c0448b470a4903860fb80e1005209fc6fe89970bea29862c3858304fe00f4726800e8beb00a413f8dfd1dd2376c2fa40e1901203822fac5f5132f0a1479d47a58d522712361c3912021113e1fc83f7086212421e7ca1f144a27b46398a2283ef265c0fb88150052113c00885870b060ac443286c3007a0f3c0c987a509a61e820fbc44f03ee48724d5c9d31d42268a0fbc02903ee1f6627884d483ef0ac40fb8029089e00442c385830aba1f6427a84d3003e298432e89aa94c300f40c991c505411f66158844f03ee506c01480110aba378469f8be705b21f64afd897d124218741c884dd010a26ae00f8be728360b643ec95fb1302243c4e289cb1a5e32620fbc02903ee13c426a8997889e487226ac2b1198907de22780110aba00a40fb84d50cda3dbc4e289cb00c627644e989a322f6262226ac029089e00442c3858305621354179c4d305e61e9614f82a10f0a0a041418327049209447a3800e89ab0ac4014844f03ee00442ae87a3138a27444e589c728ee1bf42e687df12fa245c4908ca30c3a0e4449784dd2a2a0a5478341f78022160c2ef86cf119a1e1c0fb935f0502144c30a8aa504463a52227c029089e13543d284f1132e0f3a4d3c1f905c5265e13f80290f4a13d42278cd10bc2178c00780d70112015c74680ff00e121961588d82902314948fa851e8f4b113c26a9367102a1cdc0148811082a0b4c1e786c30f4a15744e893e305b2273c2958cb68f4b09fc26c84db17720eb404592fd007a07bc0cc82df2092094a361c2b10f490f3e1698d3f1c36269c36182d9079d20463ce8cd10cb617842f1943d267913562278e070052024c53084f117ce0b643ec84f50e6e09fc26a89bf102215742698b8120be4dd40c08a890545204601482d90fb234fc43282d9102228944d589ed14460db448a48119022272c7ba89bc9023290c4f98997136239cc1b688111d4120a63508f751051219650f8a31135a264c4f7801302720a9c23a8ea11912250c1c8886519d7408427047d99a7e1f6264cca23212639cc2d14b81943e28c4517899313de04e423a8b8097cf3d2450644d599a20ac481884d529ca2f9a26ac4d506ba06a40c7800e97cf0ac48188cd104fe13d4278801f09c2022c01e8be7080a0d7c951800f031e059c96e82e50f2a145c6b74be78a36119c2a4849494c32f9c703844f0e6e00a413f8cd1193233aca7283191c6a135c4e8802929ca160c2ae801d19a2298483690710f2e366479483f30872447a71ace3502c60a8a838c3f706b24722836c319008241860c0900993924dd44e34a6185b200a4a7283190b061574668827f1a7e19b489d879d0f46137480482911cee417c3d787df12f624a483087d305f609d4129816714c1418634f87c72429417e5118a4313e6265c8bd89b09cef287c5188a2f13de26b473b8c7899d7334413f84d906ba003c0b1816719d60eb497e8a8705be412610f827499d7136c13f866d19d61e743d187c9051e0b7a64cc02919a2381c22782b10f46199c81894e509b20e441ae800f02160c1c64c8a03141a40445024c9999323d22818c27f0632475a64cc2d91a7e13641c8835d001e042c1838c9913920f3c808d379189d32665168a2f189e32646894be797ce00a2804caa30a2a1f240f282e4a00f1f4c21e92a29ff32f344e54f499a7e290451b8a2b149e27ec7ba8a489c0f381c66885e30bc21e14227802909ea13c40078e8d0a92152c5518bfb25462d44782873f0f2a085c30b4e8d81ae2ae488e858309a6104402b802d00e12e062d18b810419381e66885e30bc21e142278029001e035c7038e618b06161c01e8e4d81ae2f9c044831900ae0b8407e80709c0f136426d8c5f08b61492605c407254522b62a58aa316a2370a227c029089e1ed445685eb0bda003c60580d716aa4bf2675c4d9206e146a456c44f222e00a445694da99af09140e94caf86324b72456c7b5081e22b465791490a46539406781f30d3a09445408cbb844e0c125f1c08517c5113e014844f139d2f9e13f8eef056639ec544c58325f9113e66880e10f0a2a2406b8cbb16aa0b945f3844e81c303846cc4cbb8f924a8c204911c98432dfc14f4be589ea3bbc0428cd10b0644ec26e47518ea24ff2596c40d0a45269e4d38a3094c30b5c2918b2d0f0d269e5168a1f146a471c4f7495ba6ee29324a4ca01140e28345028977134d23a616c87e6919f317401e42d385a6280a456c40f197648acaa394b923b1222e36d8b9e90a700b401586ec9053320c4d247898c2a01243084029805227023a8c51705c500a601489c6824b149c19c833f05d2166c3a887d280531e240198125005220a45f286f50f1200cc37989c90bbe09fc18e8f431cc120a63c48033024a00a44e886f324723b3c363900714c21fa654f88fe805300a44e141d99fce07e20dbc69f121622b4293859b0fa60ba48364029937e00a44b781250f1200cc0db8cdd17ca273c3a1852b222e52d20dbc02912fa04943c4803313a2071c096d117139102461588de0808309fc14d4029937e04943c48033005201044e8849711ea270c2b08c1b137a17c40ec89a1025a24844ae826311ea) (ReplayFast.packedGroup 6 0x3a28ec503101614fc3e882fd25461214754446b84fe23ac159880b05360a7449d8181048e01f400782df1bfa334417493e326ce543c16c8435939e364c4e3438f8a06135413f838f08d610d401e857316be361a235d4b105b90e3e28184d504fe0acc14d81a102c6334205cc029047e140c32d838f08d6147400e879d017200ec88385b3196d02e6014838f086a02e4a228b5e8a3b00a411f850309a9133e1ec800e89133544a428a6e88d746fc11f42cf9f5e104416743d9850e2e821ccd4851d050e3e29f8a98847f00a411f82ca859f0b5c291423f87b20b3c014880f047e092c128824f0a3908fe1ec8319047d0c163d487e31782368a11fc39907b200ec1e082cf00520c14407823f08d216b43ce838f060a34fc2ae8cdd059e00a4407827f11d6024c6fd82a3030240245208a1d13f626e47fd899e847f0e641ec803b07820b3c0148553060a203c11f838f0aa6203c13f88eb012637ec151824704820b7c17384cf0ee10e3e0f98489071e11ac5d380d70d5108fe3b9876b047e09a41c78ffd0dde32ec217843905be1cfc3c2828520310e3e3658dbd071e033c9a086a88a3b09fc475847b854642dc173439987b20c6428e83d900760f0416780290aa60c145af875727e61aa416780290aa64d9c1828b5f07b200dc407827f11d6273c04682a319a2060412381990bde0d7c16f851b05d2149c4e883990f7e25bc490847b2746280c8aa925688f7245c490847b27450e664f889eb246e27cc4f783990f6d1d5e4078c5b1f5e079413487710aaa2a0228ec3d9059e147401446a996f624bc007451d806e154c407827f11d60c645af808d0546091c12082df05ce1db4267c0cf19750f6601482cf0aa60c1466e94b10d520f643ab875f0eba1bcc6068307101e09fc4758435139e00f422f871b0a3a149c29e85411f5e2eec0a0808d0b8e1e6c14f907f02ae057c11482e91a5e27421ecc029059e0c1466e94b10d5200a4407827f11d610d401e8483099e1dc4137821f005608541ec44cf8906154c21a880f11d609fc6c18ffd15be32ec1ecc14105ca406c28b83d9099d303601482cf0aa63374a58880f16be3034682827f11d6361e668808d0546058c0d04c0d80520b3c66e94b11819316e62d85070b7d2b7e6db8adf001a00f41df84ce9b073ad46de4c0d8052154c5af880f04fe23ac21a8d07007a023424182a318b61dc40d085551b351aa616780290aa60c1466e8d83139e203c21a803d09064bbc38d845f0a3a149c4e289c90d5230326c1c2cf0052203c4754d2f8f524602683c26f042a087c16f4d0580722a943a04cdd859e00a465ec80f2205328e112817e993b00347414c5b8b8a2ef680b851e88772ae40f781e5240a003a182c2cf0caa00a42a9880f10ca1e743cf8c9d177a15cc2bb85a7007a0c6405c83051a0a10ea182c27f19a202e42f080d7060a44725dec029059e203c43288eb0caa10d45de803b09064bbc22f851d0a7a15047d786e90eea08746a58af706b20e1a5dec029059e154c21a93a1196d0b3e01482cb00520b3c2b98bbd0a2a3ebc13f92fd1fcd30862ef81ed1ffe1a6a5dec2cf0aba30847bf8c5b26ce2ef262dcc21059e00a440587d10f9a23ac951842f223a37ec2ae8f7f04fe148c16890610545308613f8029059e15cc6fe92fd19a234442f694169827282c7db8a3e977b3224afd4b4786320ab4182c4111fce0c1254cc80b253d29965f38a990c1d1e0e99f867a85a71e0c50942cf99ba00a416e8c21177a4d9c167830719450b3e6688cdd1842024c01482dd177a1cdc9b3827f0b260b4c5a38c13059e003c0b3816305ce0a8c62d8040859f0b649f1802906ba0d7c292851b0a4e32f43dd896f12e224844a282cf19064e8c53289ae859f0ac4a86829d059e42dc2dd88ea99bb00a416e8cc584fe37f44cb800f01ae2d7ca71852498433314183802905ba30849b38edf19a2172c2f0800f01ae14941fe8c8925a2290450e89fb149e292452a94571c2a4cfc6f34cc580520b7465bcb5f0171328e16c87e119134d6c4be4c5b856642da610c02905ba177c61085411f5e3ffc9fe94c91dbe103c62d4c21a2922ae476f800e982710d40144be78c2608943074b479b0e28fa552ca6101aa2d7c83a800e94c300dc01c8f4e8fcb0ad46f0443581aa09fc18d8fe71f5e4f82182c02d06090b76405853f18ca366417e92a3086a2b5c2e285bf2af6141c0a04029805203842c2801105ba13c4a6684db075a0ea48f387fd100610cc3f2803d063e36245af8a8f001e0a1476f91d909e20bcc26a91b1003a1e5c76242dd805203842c282dd10064644683879c8fcb00e455f83211efa516216ec02901c216140088aa514c209fc66889cf0fca2d1c16e944a968f161418e87f715ba2a3c89d91b10f3253323f2c0390fc92a962c287fd15130c743fb4a61805203842c280111dbe33742c2831d19a22d7c82747079c1e271a22cc24f0d3910ee14380d7007a015c15680fd226110a621d86ec85e702141598c211cf507de135819303a5038607082f30852038422c81f685e700a4070801103ee0bcc070921c85e7161c2c1866305620bcc3d14429939e1c1c4df42ad855a0b92070c02901c213c40fb86610f4606bc13f8cd125862a24530907101260eb41d4800f25fa059c16f8e351bb6135c28d91d9082210a47624a6184fe))) (q (q (ReplayFast.packedGroup 6 0xa6c0398d0b147627d452188f7142d364e2c48b849623196c5884d878dce01226c1c72d21d9222639588889aa30eec361438795ea3a0c0bd802f070d2b7e0cb82b1220a35da4b6c80b12d9269e354835b0d8516ce00885b30091262e396869c91d7149428d80f51ba906be0088071035e162c19080d51eca364481a87fd05ba0a1456f82e085bb0354190858b006e147c56f8d09134d06be0388011035e09fc18e898b05ba002c06b88eb07b20b842c49293007a1ff464b84ce93170c742f4819d25a646c49c0863885bb01c418e827f00220b744c58589007a4b543cb92ac85bb01c400882dd0b1200f439a800f1a9f067c2f386389a5f003401e83bb0e6a389a682c6a118e63f7469147578bd20a1401e8ad10e6a1d5a66ec1951d052a0e39a800f075637e24c5c0110c8606bc4758fcd035e23ac008807108ae262c01e449d8b9e12724c5c07100221ccc0078a6d15064762475c01100e2115c00480d7157200f42928733081a101454188ea88af0c7c92343b58f561eec68f897513da26949e0898a85bb01c40088fcd001e0b3c5d3924700790b3e39983b50c6d06be0389035002215d44028b8515a101c600882dd19a2179c2f485e500e203540958cb880e30b3c03881af0022192466885e50bd2179c3c282dd08ae160c7e6803d06324c7a22bc5911c06003c230845708ca035c7e0863d03b234240cb826f20ba2dbe2aa876e933f067c31e44cf9502376c82644ab8bba0ec4278907109ba1e8c054801c80e301c41678cd10022179432785dd05ba19442e5855d13a212ac4cf89c88957239473b42cf802233442f285e70f0a0b742b98fcd01ae00f415680d7007a12ac18c8a8107b23f9c16744ab901614fc951842d95ae4472038c01119a217a42f3878505ba10b42558461001e00f42c880d709ae0ab402b80fd05e601c2255c42d002233442ee85e50bd2179c3c282dd099e00ec2c18465001e18f406b8fc103b2149c146879f102a2a8c0ff84aa885b004466885e50bd2179c16e85710ae610b41dd84cf899e2dfc5b7863c899f133c01e863d001e334e12383d8899f4d1412584ce885b004416e8cd1085a15cc2f285e90bce1e14281879d1016003c01e8b4781ae2d1c88e4cc59502104265cc037001e0a1c0ec4cb7980200f2606c7a919721f7a4dcc46108ca18da41aca17276613122d9c439106916b62c88f4b0d8507660ec82e6848b091412086388b5716b42d9879c8b4f091c1258638885b169c2d5879c85bb00442168cd11372203c324879f0bca17a42f38c0d101e192416e803b001e1c842418b5f25de0a3414781a89373004466885e5137230364a48fcc937310b416e801119a217942ee93e326ce17a42f3800f01ae2d7c55c8525060e149c22f845b181a1944a3189b918b71eec4e749b992d22cc44b8894527c64d9c4dc4c0d8c7a0a343cf85b90f451d7e3af8a0693731f845278c8313712f9606a8810978307b4366869691cb3b2c51b473f801e103c6b0442d802210b40d788e50bd217947e680d7157225242928d090076101439f494981ae2f9455c48e5802210b4324894912ce239256fcddb0a3d2a060168dd892930044216864911ca1c8435486370a4a0ed454948e5885a2a04008864906362e9a216c011178200ec66885e70bd2179400780d71572149421688e511d7342439fc55b03f2040439f48e59782334400885e90bce003c06b852508b6117c1fe85dd1572149c2f287850b962a041838aa303fe44bc25586510c9e27444a4946311c2239447589c909522b7c1b686a113e912ae183863d0532065c02b805913a2252447089490956518c472cb39121223945988d131fa6290a5f2d3bf19a52f0697e8a8087c70f8c0e74ba78d862dfc579863897430ab475c4b6f84a21cf256fc7af15bd2d9e37b87af0d42173c56fc67b27ae344a56ac3af24e529b61da8a6c9533117c22d8c689503004466887850bce17a400780d716be2ae47f38aa294df00ec01c8ddf0a35267e4e189cb137e26f4a31849c92cf067433c48eba6b239da3dbcb5f0ee73f3466847718c7618dc127873c8ebf1bdc502475d9df228aa3abc6390336057caf1803c8ea315249518aa30a961b540f687508ddf1e1ca1b8ad50dae1f4a365c2b11bb91b0e31d8a8f0c6d00a62ee83bb00522bd2354c45f08b618da33cc63908c618ea05cc5dd19a100a644d863a802300a405c857500220c7481a45c788be3b7c29280d724f619e228ec03d047f0ac481840b9805202e42b88011047e15c49068d4f206e149440784ed19a22f9489d90170906171a165c285150e0b7c173821f2b8d08fe05c80290ae2004416e87070ae23b7c5dc857116ce483205cc029059600a411f85030172203c5b7446b8baa19f221ac40708790e3e5a594b4817302e41838029047e140c18d831909aa10d428e838f005208fc21a851d0a06135400e80b906320c6c183865b222e4d9c23589d1003a4b444bd8b4b2486349c293803d0ae611fc1fc85c108b6405c290446b947e2954523803d08fe1b0c1fc4435847e00a428184d501720c6418d8307237e23ac405838f807a15cc66289d127c60b644e787a90fc225fc4a28966817302e4014823f0a0613541c7803708d61474354936713a20b6421a8f95011910d635493e304fe0a8c6688181048e10d2354c27f03e637f417380d7132e) (ReplayFast.packedGroup 6 0x33ea1dfc71f15c50326482838f128103060438865018217943948aab1e863344007840f1c3e23ec8e68f8125021ff46f588b28183021c43280c105660ac406485dd1e86366400740c98182021c0648f99077e12542c4858b286223ac2a195bf007a1e6446f48eba22a582455744959f3238d4a7b85e711d648d43c387f705121e5c31d43bf9f32021c4328cd10bce07f688a8543282d032615882b3010e03240fe87991b26237c93c847b010d07f6043886502fa3e4425a84bb2626150c7768283009607f42c4858b007a0e56191950883fb002c4088aa700762b8c0fe82730dce4f3a064c2b3010e0c7413f80c90f32364c7b2893281933e4425a93130ece2d7a060c08710ca030400f83950bba190c7a1800f0f3e0df40648e82872b021c0608395077e3e64712849509624cec28d8f3114ea42dc4a394310f3e1b0c3f78e52892b356c3d18f831b0d0efe04380c1072a007c1df84950b12162c4a3879f0fde1fac01e819f1d16540a4a3c58b0b121e54499c03d11bf0c8c9564495810e219495c84950f3e1ff440186e70c4e09cc180885b1c09030604385011ee60302432c2811599216e0fe9422838307048f94627832e4b7224ac0870f2a11ee6c98932877f021c3d184bb26260a0c7a1804b0c560a7a1cac31d19a209fc2f4829d25aa42dc0ec40c1a12a021c2808e511ab61e8c3fe86e7009212d425d852700ce03041ca855d139e52d44b9890f1396270c64d89bc872b4ae407b87fb064a47cc01e81c19bbe2a6400740f7a5721ccc317930700790306043831d19a209fc3b386270ff5021e43287fd1006021c2c28eef09ce2bec044808b018248ec5dc9235007a3ce479e8d8904964f8c5dd8f55262629e44e7852706c60ba44e287c312de245c9cf40c1810e16147ea84e7072a0c74668835d2b3d021e43288030ffa201404384fd11be11ec46780c10f2e4b0c07b8363038229dc29389cb077e273a0e0cfef089d03de06092c310ca1e5c15988051006021c46f92c108f63cf40be84fd262607041fb800b1c31030643287fd100a200c04388df258211ec79e88cf09fa1e8c24a858b0fde1fac07b80c110b60dd4024800f1e861a24adf85271396273c1b183be9207287c52f899311f226b242dc4bb26260a0c025829c8183216c1ba83ed001e019c060485b896a12ec4aa806710b5237e27e89030cb60e0c96191c3152111ee04384fd10ca200c3fe88df0566251c1b1837508f6389425c85271396273ca068d3f182a271223dc31d19a209fc2f7816702c611ea46fc86510061ff43738087258213f43d18049096a12542c4858b0fde144c01e9365128e237c4e749479f2a021c27e931291bf13f43d192c10dce012425a8527179225bc490893b250212ec69f806702fa0c044e3800f18fe0a6c3c283610722437c30e449580062b7466891b102c641f2043c08710ca1ff44e740c99c9239da043c0870192177c7a18f3d10ca12543f58df3001d125643285df1e863cf43fe88cf1d1a4ea2043c0c910ca200c4028e07010e0ac424a855d1396270c4e28987137a45ec4d0449590ca1ff479e82b102fa200c3cc8e07119e07041b194f72292149c4e583bf93760b0c9f589c48383386c43287fd119e0c0440184bb26263bb47a185250d1a1a2434987fb04520c8c13940878192381c79e88650ffa233c4018eb50f46021c2ae85890fde1fac72483c103823e642588deb0a46003c85b828320fd0706180817d125e003c141907f053601cc02584bd0a4e4a0463f869f23da25bc47a89c7138239a4266408790ca200c3fe80c9119e381c75a87a31e7a201470a88df1c0a00bc015849519c20efc4a3800f05063d0c83f8979010e1a340e048df90ca200c3fe88cf1c0e3ad43d188df1c2b53dc258914891bf219440187fd119e381c75a801f11be2014702802f0056125467083bf128e48d470a894d1ed6003a75ac66d1c92000a703c8650ffa233c401850105661e8c33680030b12162c3f787eb12a600f4adf81931c0e4a02467c31d192e265c84488ce9d1b0df40074e779c0a05e40ea82210c2d398668b89c69c9b1e141b040c990ca201440180c89c9316242c587ef007a064c150829b050637ea62ecc97132e317467f803c9c6b0d54a7b4cff8b121cbc2068d8b0a4a17ac54940f7828603dc93f4c5d80723172484c4751212250482885a30b4a311c2b18cfe9af71eac37a8d7a9c4f177c92a4bbb9c3600bca2c8bbb23e650149894e1ba3724a047244e158ff6000c66b908908be383e2928c5723e5335e01e8a8f19ad381e0f3826704a5376603384ba952313f47ab838324aa150c1e1849107e12196432891da39a24743fb908924f124768e6832527f62a443f9486590ca16243fb831d10ca16246c08bf90fe6117c28d853b007200ec3fb8af327321bcc001879d0f3e13f415880c9149a26dc4fc8a2929562474750486590ca376439d92790fe53766432925d1e361fda432cdd91f0221926f0c6050091376629d8cdf0aea46da432d00d1ca221926dbcff31f21219601b8a8f04a21bcc4328c931b6e13f4588879d0dce01249894db7806e1bcc1288a8f10ca324c3fb85850192273a6ccc37d1d061e6c9894d0ba1a20b8a649c5450fa23fcc869486590ca3d0a47bd54509792196649886511ed032606489c691ef324c58887850b961fdc2c2855d24ee)) (q (ReplayFast.packedGroup 6 0x37e46acc7f70e3e206216dc62f0a8a079429382db0de61c7c04393e3281a2e3216dc62f0a8a149c04381e505b6343e4e688ed91ee390447642db82aa03dc553863105b52a9e01c8aa68c631fec1918197007a116c31e42db82aa1fec0f2808712f2149416d8123278e015419682af265d18be04380f702aa079428d83fd1f3218bc9fc87fb0de61c7c3184a5d9f9a2974007462f8a363e6428f80871a02081c5728039154e00bc20886f30bce0d6c3c38a731ff2272c9e9895f128a241207bc15503ca021c07b86410c5e149c2a2853b281a33843798b8d19fe291452586a314a133fe3c5895918872d2ca5a89ce971b310c3c589f7144e292c5c68a5099c3021c69b462f81ee249c2ee878702aa0794043851f00aa4fe41eb84bd096a1fec065862f19c213ec0364ce18a1e02d49834a9d801a056c8f7842f0c29249e30380488ed3147c1eb80cb10f905be28d803b006e34ec1eb40f782aa079407b871f1072420c32687f30ed21d8402493f9250205bc192803d03820024180885a81ef079404380f70a4e151429d940d27c62a7437989270f16310e4ac895f169625143dd8a4d145231244fc4a9d810e055407b854515392b9e39a8d3681ef021c0aa81e50a360ff47cc80f716de50349f18b4f0de62f244ac878b148a292c5198a5113c62b9c87f4bc9a7c650345a589291792501c6ac8ae924352f265268a4721fe28d25b7c8011b0103de0aa851b1f320ff404381e501ee18c43798b4fa7f21fea318d3e3281a3c844ac895f125225145ed867b0b9e28c44f78c49143d03de04381550a363e640f28f91205e4fe428780b501ee1fea0aac1550c621904146463182aa162c2c4871f0c6200f46a7899f8776267a318c1551072021c2ba855d03ca18c4293928103fe2abc115846f0f1627dc50c8a45144e28cc52885cf179225bc4b98917121e310c2cf859d0e0204dc736446f92b225845a5890f230e2f245148a1b0b3e1674380813708de39b247bcb4b1792273a318caaf0c6223dc687804891ef16242c58d2f0c62003c043857503ca44a4773463182aa16242c58d2f03ca237c2f3871f0b161da43f78f1300160d6c318852304a6036401581fa82ab021c2ba855d03ca055414688f70a4e1514a068b6e92671cd40ca8639126618f2146c5890b1634bc2ee828d06fa31fa47bc1550b1223dc2f383bb155e1cd44cf48f782aa162c2c481e518fe1b0c4d3835511650556043855d0aea23dc293854503ca50345a789f7148a289c5258a5119361a8c0aa4b4f969e0e3e3c5838f12b12dbe9f18b6f13ee289c525901314a12dbe3c5895916961eec5a7ca4d145232844fc48f78b12162c47b803c968f1a846d748f78b12162c697857503ca021c47b85e70bba37847739129001d23de39a85890b1607945a38787169e0eec47b899a969f0df425e8f1306b6544a5a3c1e5168e021c2c486730dce4e6c02483bb06b622ca5a3c73503ca39942fd8f1291ef013c02a88f68bf733ec1aa835b2a2640ba0f2cce103ca2b3a0fec5e714da00f20f2c1fd16de16242c58d2f0bf64a0428981e5155e2ab618f9391001d079638f85e7155a2abc5a781e504d21d8412980490c620d822fdc58b0b1234bc5b785fb155e4a740078287168d32160438c0b807a20647b24b6f959e02e45b74bb996a21f4c605900696df16240fe80870ce62dbca1f8de126f92dbe2c58589007a021c2c585891a5e15d418f92ad051217ec00780d711ee449c25a45fb8bce3342144c545103107f61448bb91f3217ec2c4858b16de32dca18871f0d8637e40fe4bb98bba0df476f93828bf7115ca7b8f99059e17ea5b7c2890b12162c756875728621b0c2f385dd1772505a144c289159d0b3e2f382ce959f115c56e831d04fe1ccc642803c92931aa42f48cd8924f4f8c4fb8a45144e292c52887ab17190a2604385890b1615d4144871f159e00f43f78295097a12d4287827f033e565224ac48d0edd0a5694085430a2a0794134848d16de0b8a146c58b0b1217745f386130d8605ec5578af1032a4caa144c5750b161624043803d0e6a237c0cf88190c7218f424a8f90818328cc4f78ca1143d021e06080870c9e254414685e50e522aac1448638851b021c06089510c9e0a544938733250a0a343fd4927852a030404384fd0c9e1e7495d880512a2249c1ba88111292034c95c803c929313f432788651b250a56060808709fa193c3ce87fd25760a5440289510b121fac49383751292003c2f48acd02c218e24a4c4fd0c9e254499189271c4a12e42938363054a3d0c96082b30b96272ca0689cf296a25d441b89bb05de26841318341182a264c09c8a1e924f13f425a85430922249a14ac0c109fa021c327879d100a4aec9ae8cff052a25243998adc929325246c9d489096a150c00784911ab70eac1f8429599fe021c9ae80c109fa193c3ce85890b161fbc01e8a83050e035c3b3933b0969030604380c10b0a2bec7ea83b9076e356c6c38aab052a36426c3c9790822204401691e89ab7021c2c28fd5076e0ee49ae8cff1292003a67fc08719c32aac4cb8c97050e33fc0078aaf1e9d31fe2c4858b1aa12eee3cb80491fe61b9a5dcc5430a8a445437380490d852b8e0ca863c954f1fec09188110a4a2a461ad8df8928f2f244b88945125a320c5ed8ae9135924ce2f383ba91d7179c3c344958bce) (ReplayFast.packedGroup 6 0x34fc98387fb03021bcc6128f168e7f178c0bb86108c5b1834059851f01aa0cc456e460d852a014c059851b206e147c043862f09c20144090803d19b2377c22f894d1a6e2b745658f99040d11be5a880310fa6088c3084295852a02cc28d803b1a7600dc85183d6852b021c14a88190166146c01d8d3b006e0f5c18f87f6852b00ec059851b1a7600dc28f902f1f220f5c078804d00da02d401b803b15ba2a3c8d8414982624362059c5750b1205242a1848d2502149c0598839010e014c2c2858b017611bc01e89f7143229145288a3d0e4e09a414a839b0f5617546ab876f13c60bbc3f7869f04361f041298d2512dd11be0598053010e02ec2ba85890292150c246928103fe151c29388390b0a1574557822b0e4e09a414a876f0dd211bc3c542958aea1624393831f05290526043814913990636066873e829302cc0298087017618b441c85850aea252452c933b06fa0e142c58589007a15d42c4848d02921a7c374860d019a003c4e7893d0f1e0a94720818d04d607320a4c7270ede09a401880cd24f605240074a59897a12d4a89850f00d6019c93d8a64929318b40598839129125568c2878a9293435c4e74853927a1e2a33fd27b0c1d18b63168ead2676447406780b300a6021c05d88390aea162c2c4827f066a00f43f58853091a19fc018485386f22a043b0c0f7001d19fe1348d570ede1fbc65d92648c5b15d42c28087097a12d428780a7016a45720f2c26d03aa08943b740f7850a00f40f78ad105bd02ce04385850aea014c05985270a8a502407b40b380a615d40f280b30c5a021c33f935f06fa4cec429858b0b1220643b048539c22003c42985e302911d8602a8051263919fe05981e5097a544c2c4867f001a178c2088787085e33ca33fc1e5097a16140438575096a143c033806b014e02cca898053001e2abc2f08a650ce20c8c7f6462d8166079404385850aea014c732850f0c5a0d8c33f89f7143229145138a4b185628f239fcf39001d19fe2c2862f80a61a42316c4bd00d6019c93d887c816707942c5858900a618b4059935f1d5a0df41c2933b223a033c018800f050a05dc01e81ef15a2178c3088cbb05bd03de5228a4b14a21a8c07b40b383ca18b45578edf097a16140438575096a143c03380b300d602d402985890782162c18f800f24f60d842038a65103200c433887f502f2099c54781ca8c5b07942ba84930b0a021c76f862d1d5a0df4a0b462d897a12d4287806b00ce2ee400745fb9ae63ec2144cc572196462c70841e58aea1614029808702df1a445228a4b14661a8407b41559fea1f4207bc9f7143229145138a4b236a28f2029c0f70b0a05546c8816f1afa07942fd82890c82330c25880528bf703dc0aa81e50bca2eac2c28d9102de35f4a7b85fb0a8e36f49ec925c8bf74fe46c841e581ee05540b7858503ca0a2429d82da851336442f28a770a3e4fe40918927174d07960aa80f70b0a36440b78d7d29ee17ec29d94fb1682138c093900a82df1ca42f2858508ae362c55f803c82ab03dc2c281e50bba055438f86411b122f545538ba682ab07942ee80f70b0a05bc399873502aa0a2494085450c5a1da45f389790962136a316c0f702de1614316930109c10a262ee87870a36147ca028a9d00aa0f5c7a5956882ab18bc0aa8545190905be0f280f70c5e161433f82891b1217743c385850a36147c0b793f90246015401e8927129119fe3178585010e34dc2a2815483cb03dc0f2871f1b120c9407b867f03ca1c7c6c492330383161401d83b9225e070238ac0d31021079633f873f0a8a503404380f70c5e4f8c0f285270e291cfe0f2867f01ee161428d851f1f320f5c0908b4509b60edc27491ef005e38120f2c67f01ee18bc0f28585154e1cfc16794f7040e338239fc585154e18bc043803d15ce15140b7467f81ee1614567462f8b0a53ec5a08de302420ee41db8af11b0e2b446c441e5810e0794293854527c618bca06867f0e2b1bcc5c6467f8a8a021c07b85851a6d18be04381e50a8a03dc2c28ae71a6e1ccc605428d8eee19fa0f2c0f70b0a146c28f8f9902aa079431695690e2907962c28b4e82ab161428f851b08ae2ae406a8ddf2bb903de07b81550a7615d45a08a772292364409183bb16fe44420aac0f70e5217940aa828d03ca151c55b82db26d250c431741e581ee07941468d911afa1ca42f28a7727f20eec317c9270c6d0a3607b8aab0e5217942c4858b12aa0a346f983bb1336249c02784bc82ab03dc2f281e502aa36446be94f70bf62eac1dd9111064a2dfa2fdcd9127f20b6e39482898fe6021c144415581ee1ca42f285890b162abc0aa82db1a9e31fa16dc7290bca0b6c20783bb22222dfc12390bb0ec21a5a16dc5e51316380412490ba82ab16242c58d2f01ee17943948955155e079404382db07760554005840f1eb61cfa16dd6050d8505561dd83550bf63e4207bc15501ee0b6c2ee87870c5e1c7c3fd82930c7118be31782db0bba1e1c07b81550ed2146c9408be706fa25323b4c5dd0d5234ec307885314c918be16d85dd01ee05540f285450a361da43548d3a85b703dc0aa81e5010e0b6c29d8b4116de146c1fe8f9927f21fdc3fd88070de61ccc9f18bc907ae25044ac80d30c5e1e2c5258c83136918be7e68a5d06b6296216dc0f702aa0794043862f0a8a0b6c71a94f71c16)))) (q (q (ReplayFast.packedGroup 6 0x1fbc1c18347048e12f41b8828700960a8a1b8c0a500a6329c27f8383097a3bb48688ac2851b0a34340434787b2111209ac6450bba35e466e92a6825f16742cf8135025e38ba052c087014a273207bc323054502962c58589014a00f2061c34715f2332a052c0a50e6a014c3f587f10de603dc06183c509464d941b840f7814a092c39a80530fd6030c3f886f3078a128c07b83d906e103de052873500a61fac06187f10de6162c2c48585078a128c21183752676003c1b8828501ee0ba410389592a1a38f2103cb4b040d108e052873500a61fac06186f3078a128c31783719a7e170c3c593d512b2257c2118923138e18741a283711176235436b8761888e332a36bc929281a4f8c33d89c88c5f029412580530fe2111625a84bd09fe3bb468540c38a8a1f343e880c3044e1baa052c58b0b1200f40528545010e1112310cfcd17fd170ea0693e30f1625642cdcb4b18b5150e7e6848c814b162c2c480a5007912de1ad8e18883b108c20e859c892b1674514448d87560d82052c0a500a612349448495267601542c290b7010e0c8c14e8e79056d1256043800b0012162425e9513009e1044217941d18aa123e40c88de891b02942c58053091a0d8c1ba8e252676003c25c8e1121960f546b98c690fa634fc9ea448d80a6021c25e90cd01fa35cc3e984458646046a1ebc66b003a0fd21e5c02d219d02962c58589014a00f213ecfcd0f0d081e4e489cb1b56273a052c087014a0c7c08dc8190fe9029608d831f00a61f4c95182fb05fa0dfc85580a5205e002414383d928724c5a0e6c6530399046e3738d73063e162c2c48053014a030c20892a3223a1d82061c37f085e09f429140a580160dd4855827d15a5014e3e080c3014a081c029871920b5038e5e080e280a7046c05280c3040e14ec8a48b4100a60f2c00183d7284a034c369873f001d0f5e05282070a7629dca3a8207018614ec28d8b410236029453b84092292177c709818d1ffd0f2e0618207014a14ec53b8b41192e4c6a08dc0c3040e029429d8a770a3610242478b410796046c2e084fb229253dc7ce43cb8186081c29d83cb07ae02921e5c207014a14ec53b8f8e840f0294103871901860f2c3fd43e9a292146c28f8409019636f499343cb814a081c38c8053010e02ec1e58445064a0fa2222c5df0d8e03ac60186110d2e1dbc862826b11c50fa61f480a5040e0f2c3c589591696111453b85272b45111610383cb00a6021c05d803d014a1c6406184450ff50f5e8a494f707ad11166be824329ee4fe42a385431b7a12521f4c0a50186081c5d689ce879702940618ada8783177c5f3423ba2762e8c3074207818608ec103808710320fa4052420780a6030c00180a50a8a081c79e82c08477029406180e304760f043978f928783021c05280c301c608ec40c831d0ff108ee2a286d72bb5081e2a28207229253dc1c28a8b1321030e04389cd04760d8c05285890aea030c0298087017620e42c2858b0aba02cc4e389cf007a26f438c878b127a270c4e0869f0f16258c41b8957176e257c468895916960e6c60d83cb0ef211a4ad0876f259a1ee42cd82551c820d0211dc0a50b1215d4061871900a6021c05d83c1107216142c58f8f04750f062a392810a86144c6de848d042b1a6410a876e84771e2c1e0892f139e24f434f8e232256003a061c0870b0a15d402985890782157405280c313ee2abc5138a3d1432292c1158c970e620e6c23a844507960d8c11d84a190324732222c4750736232c4688bb71de2243460d84cd0dfe168c24f8109059b04e469a423b8a8a40bc7c8892f2a26143c204823a8187021c0618575014a0a562c4858b10321282061c0a50a8a030c99c82658f9a1f4436a80f301fa148c7cc902e8187029405987eb0fde15142ba85850aba014c04380c3081209942878f911f06254c2ef8e95124e03f42374265814a021c029855d0b0a16242c585750fde1fac05980c30812103c1328f990bbe1b3caa04265a05e08ee033806b0daa4a32061c5452b7e143c4de89c713821e2c4ab8bb712be248c4688959113a023c2a29513205e0d8c29180c3073635ac60d83cb1de201cc3bc877d0f02127c2228621030208ec1518d350f0a044c34e81d7059a26ea059cc97155d02960598053052a14ec28d90371bc602cc14a853b0a360ff45b78053010e02944fb8a45147a294450c84b71496201c13244b78baa1eac37a86a30f06379a052c0a501660a5429d851b168218bc40384b7090634ec61f87272806398c2e145c59c4a12d225bc807168214ec9ca85c509f6405a052c08701660a5429d8b410a36035413f8add063a117ca028a8f0536543415182b7014a13ec25b47c1810e273214ac087052a2732306c60d250118b623a91aa87930e441e48cea8c1b0c743064331810e20645444295852a1514198852727710cc614a928106620c74059860d84fe2b747f387270e4a4c6a198c087052a151440c831d01661fda14ac0b300a6146c28f9037052a183431684e100a2048401e833119b22b741eb8f391f3118b6043862d0f8202cc28d8f991a76114c2158357280a183441c80530176147c9ab8307129a3ce43c38cd90c0a03343b7803104aa09b4720878f12c620dc4e78e3313751f0631680b327f2021c306883900a602ec3168a590166146c1fe851f07ae12f425a8eed016a) (q (ReplayFast.packedGroup 6 0x34c43c541ef87060f0425c8e411c7a25644b183e3169620dc49b869f0f72429471641e38166029402681e3280a183428d41e3814a2b72059c1e3014a021c029804d02f602cc2a3928103de1ba439f8be70c2e178410e800f092a1c94240876e892b1c5401e41ef83de02cc2938087009a20e421dcf2107c723dc4ac43c1832e4a1216dc1230597111429241ef814a013430680b283c7013405281578e4e44fa059c43b014b021c029804d02f602942c4858b007a02cc0ab804d250209a402983830e4e0c8c7ca819f0c7a094c1e9821b0edd05ee32580ba82af16242c580a5007a014c059933b00a20154043928901e102ce0438053014a02cc02686570b12162c01e8727001600242ae883902ae149c2a39281155a1ba4134940d0c2e1dbc0bc8469139a38f44ac89611696243cad0849482af013402986570e4e002c0048157097a01a4a8986e90822185c0178487259605ea059c04d0b12162c052803d03c64a04134800900161c9c029808707823e54141832301e2192c96a819f016650e415b8253097636741f140f1864603c20f1c0a50b12162c01e84bd0096013c1ca8f9482af002c026883901ae4474143831f198a0b82059c71f0c9618f2052c58b0b1200f402980a506ea0134393800f01664a0413481e306465722059c0a500a60dd40078585016637ec097c32303320a0415140b3814a014c1ba800f1d5a13fcadf804d0e4e162441c831f03de066416540a5955e16240268053014a195c93d92550c26222c5f384ff250212f477690d10a461044006817b0b124a0425e8eed0a461044006804d016607ec393832328b902ce7768ac2814b014c02680a50a2602cc04380bb0b0a4a0441c8157139a09a4293872711da0c8c14a819328ba37ec6ce81e3043604bc0e7800f0ede1e141ef8360852b0abc00d81f681673f34059415782ae0292078c12f22a502ce2468be90336003a052c04d0b1220e40298087096a43341e584bd09fe00ac86880f10a4610440068ac303f6273439389cf13920c8ca2e8e3d12b22d2c3d28936809b02cc2ba8053168213dc052804d1f59029605280b30aea14ec8a482da816712840598295014a021c25b862f1a6d12de04384a1016612dc05244a181660a5400480a50a8a0b0471583eb8e6244fa12ac01b220d02ce05285890b1600f404384a1010e273414a8f430b12162c01e83230506021c2c280a501661cc41f5805307061514944855d06c61e2c4b1883704aa0adc14e90b70a461a243e982e9138e170c340c9031461170e3c58e410d01095602980b30706029414a85890b1600f439883eb0b0a1514944878b12c620dc7a191cd06460a0c2ae83632a1a39240c98523054a1a4c34482530fa6095417485c30dae287c55489928daf1e2c340c95512c620dc4b0890f1396270c97989868b872884554899487d7014c2f28aab009e3e0c1ea83eb0c6d0b6e37180a4852b014c05280b306ea1b8a059c681014a02cc14a82db0b8618be397803d01a614943468f42878313fc6ec42db814a02cc14a82db250218bc00183c1052a0294059862f010e0b6c2a285270d021bcc36b8391125e1b8e79e800e8daf3c844ac895f1696248c4e3861d0b9a28c44ed8de914691a0604382950a8a02cc69b462f814a0a542a28c5c8c4300e420691f28b8702942a28087096f1cc469b4295887602ce04380b3052a02921f0c02d00563584378840f2a650f5e32f92b6825f0c8c98a40b38b1616242c280a500a6021c2a28f91205e13fc0599513081e04bc1eb85df10fa03f474a43d7896e476c1eb8f3d02821e1c34686890fa61f3407e82ff0fde54e401e4141809e003a097caab0e52013c007803d13360f8431040a580a6029429d857509ee2d0404c8b6f0a361b9c0978d3b009200e423f845b0b820fe40778141015e3eb2097c0a51e6e014a06cca47149a345c51f40a5810e273402985c3070604bc052808701b218bc69b8f9528b250148f9462f81b2014c2e18375025e02940438ae71a6e1ccc01e88111b0e523490f40d980a6170c1c1812f014a151428f851b1a762b9401c802b01b2315c2e180a50a8a146ca028053025e38947c183eb07aa466431e9357060e065c720878f12c620dc4e586091341170e04389cd014a014c1b885450a4e33fa222c45b06b6204221dc37100a5108e203800e86e341cc7ce4111863e04421a3c43b20d50cc637a8cf903be0a3209ac32101aa3f9a097c12f0a8a0294198412f814a147c067851b1572014c866940515b9029604389cd026a4a040ff85450a4e162c2c4855d014a00f4115878b12b225845a5890f296a2934514812f1339029609a85450a26149c02980a5070613fc99184bb00ce1e2c4ac895f1696248ca5a8a3f23e20e4479c8e5b001d055e18e9364826b02940298383097a329c27f8eed0a460ff409a8157068e50344e789c713962724351878b0baa4ad44ac4347814a2abc09a80871032014c1c1831f068e092c3fa41578c8a1da209ac0a500a60e0c25e8ca709fe3bb429185850b16162404393390fde1fac1b88135084610442f08787138e272c4e48aaf02ae064c37a85d5030239045ad44238dc650720abc383097a329c27f8eed0a461e14027887d079637ec0158411001a07ec1508253056e07240e28612826b19145fa8d7902ae04d21b8c58b0b1200f402980a52672) (ReplayFast.packedGroup 6 0x1614029858b0b1234bc07b81e3064642e44e68e3d03df25645a58fe083c70c7c13f819f19a2179c72240f78c9a24ca029c05303c603dc4e541e3809a004439a81e281ef2724029804d002216142c481af03ce1cd42ae80f70c9e26ec0cf832311be18e431e87fd0f0a0e449f182a300e627040f78497098d07be4798b4b229a273a07bc0f703de1ff446f41ef937a4f8c0f781fb042b31cc4e241fb95662dcc4b88941229a270c6238263136d07be4ec89db134611d468241e7809a26fa0f1c6430393177490440f78ca224ca030c39d0dea125c3c5895912be25143d988a104f609e440d8ff710b222ec03b806106e6239a072c475072e311c0a485a280a7014c4e6408780e609fc07240538b0a27040438053009a26fc24b855d0f1625644af895712462edc75e80731392437c4dd89c7276a1ecc2ea8181114209dc07b4087863e01342c280530aba1e2c4af895712462edc4df89c921be271c4e093b5010e3af2072c78724f6334c151409593961e2c4b0890f12ae2edc4af8923128a25645b98d3f137e27244e190df179a271c4e289c11b52187c75583491de214b41cf8ebd04c243648c6884100f2206a043c07303023482029c9cd010e1cd4029804d0b0a02540cf8d78812b15743c58957176e25644df89c9137627144e092170f66173c75e88a100e609dc1ca408780a6025404389cc812b162c2c486450eae2a0c1438c8e810f272c18f87350fea20640298095010e2722060c65315c5021e026855d0b0a26fc3c58957176e25645b9831f0e6a162c2c480870eae2a0c1ec82470c7a0e440608f6d26a9030625281e2810f021c3c5895916e630c44e240878ca60c7c39a8363010e030204ac04d0aba16143c58961121e255c5db895912520c7c39a87f51032046c029858b0b1203943ab8a8307b244740eb85a7048e0ff42e5863d072207244e1859d012a3db450a4095812a1de40f1c4c5138107264b0890f12ae2edc4ac892913fe27f4502859d098a1de404a40e580a61cd418f87f510321614026937306c6021c32980c184fa1e1c004800b0c56391204ac6830e8a1a12043c785050e0a1400783ab0a8618fc28c8407048e4a8c1714053809a161402980870d2200ca043c04d0b0a157404a8527010e123c55180c10bba1cd490440c18bba1b9439a89270c8e185411188e3043a3c143f795f6810f03943c5937312b2255c4b08b73176e243c043859d1ce605bc0f380c103c6173c0e441e793ea355441a41e38d4203020e4c78b12b22dcc0be8ca1137905f64fa8c1d146105be49c8a0681cb27dc5228a4b144e28cc5048c9b173631ca04ac48f0b1216142c5873500a6025407287ef049a051432385dd1e0a4cb43c38c2d07760d6c29141458fa217ec3e640958e6a16242c2858b1a5e24cc04a85dd0c6e50c474140958b0a162439a8053012a1e1c2f3899e812b16242c2858b0e6a067c04a40e58b1216142c58d2f0e6a014c07289270c8e177443e802b03f609d4afb40e58b1216142c58d2f0e6a014c3398195012a03940ca87871f9a179c3e98d630822148c06682ff04ce30ca072c673032a1cd4072825301e3086c0fd40e58ce6072496a40958f0a18fc1dd835b0016148cad790cb2315014e2c2804d063e014c3f58735269e046c94f816e81270a343b08e0880a70c7c02685850b121fd440c811b00a60254078800b01ae0f6488e84112a8a10bc049861701ca238a078c31f0fea206408d80f119a1046e551851515a503c62c2809524f605ba04ac053063e16242c2809500160f641dd82470c7902560298fcd2411014e18f811b0b1616242c280531a5e0a14565866880a70c7c249804d0b0a16242ae805300924a94209843d086a14641dd800f26820a1c1238787012a19c4072c1a30d2227dc5228a4b144e0d9450440a5944227fc4f69557141d02562ee932d012a27dc5228a4b144e28cc504847518e61a841b6891b16e6234c487894107a2168c57f8754812b0a1c3c5895912ae25845b98bb7121e021c81882a3055e01cc64c89cb012a3af44f58c73142102564c689391845021e1e789fe80a70c7c3fa87c700a6035c6e04053863e1fd43e3919316a21dcc334404d80a601340438575100e36d2043c04d014a1c6404a9043014a021c029804d02f6039407887192502151c6de803d0902103410a40f1814a29dc0728095009a1c641f4803c81cb02540268ccf01490256052804d155e039494085130129039605291cd0b16014c02680a502fa0dd40f781451072078c18081e701ca0f8c37140e5810e014c02680a50b1605f41ba81ef01ca1c646de80311c4638b4a94800f09721e1402580f083df4a2467e8537001d079e072876504d2388c018800f19fa05141f1417d809a02940be92810a260254557417d955e05f48e680a482fb2abc3f7804d1072078c180858b00a60294072871903de0e2c6de80311c46079ca9482290bbe51740be43e3819a3c921c5c0a503c612f4a898069081e1b8a0f7c76504d2388c1c58031126a003a0f1c58b0b123e3c05240b380161252052c05301660dd41c180a5009a20e404381e303de501439387250a3625e4293803d1a1e1254a46800f129a063c15141ef83c6014c0598383010e013441c81ef0a4e10ea0f7c0b303c63894026883900a60e0c1b18087014a05ec28d8d3b26ae0c1c4e789cd03de))) (q (q (ReplayFast.packedGroup 6 0x40fc3d98b7312ae173c89e90e5186e31ac834885c8223270c4e489c10f1e258c41b895916e604440f189c51342055c1318131067d078e0cb858e83bb1a9c12f874e8153098c183830905761fec1a086f3026e02a20bdc5dd0c8e22b428f80cb16a2507423741578f1e258c41b913d20d225645b98c3712ae2edc4af89451672125c81f815710861bec5b18a6882af1a845a390970e9d04d6029803315ba09fc399803d01aa04d4451411b86da239a019c04d0066046c0084033939a014c1f5805302ae00ca097c5dd11f903de3448f60810f26f467389c48067272c3c589c9007600dc029808701ee0c8c89f8a8f1e0247cc69d91db07fa1bcc08d8003006608ac026895912be25844948923121e04bc4e385d50c3e18741c88b2709b2361c04283430a220f141fa801d034626ec3d98d170d0a1a9c0ee81891106221c46383a1088211344e18ea50b3904be4ea93b10f6619ec666869f0cfd044610a89bc81ef00cc4e0408780a6055c043831f00a6115c64b82b9006608ac01b803b03c603dc56e827f0fee1bcc547824b02220b9c8d882a307b20ba43e482fd05f60a94937800f028e270c3c7895912be258c4948945124620dc0978787010a146c76f85cb1392272c15b83fd0c3e068c0c48883112225144e28bcd1b520984198412f845600dc01d8a15142e54348a289a9026e04c405440f780a6115c4e3403380a6055c02983eb006502363c58959167240f44208213041e31ba043c053063e4b82030caf702f200c2019c9cb009a130408d81e7010e00cc04689c30be208ac4e380f71392125c3c58957176e2584487895f124625142ea86f521aa32a45878349015a1324296806081ef0134260811b03ce125c019878b12ae2edc4af8923128a17c40298003045655244ef83c50baa1bd45468ca9161e0d240c08391015a13240398323227e00dc026812f05461e1414191f30732476ca028fed0a1a0fc2046c05307d6023204ac0f714d102364e589c903ce0134260811b010e00cc4e389c309821e2c4af8923092e34fc4ab8bb7161e08ac04a8563104e236c0bd89ba810f273404680532142092c37981e70236021c4e389cb0f16258c41b831f192e0ae4260822b006e00ec3eb81fb1446158c2af8035114a09fc53c831705ce0ba4a86908a83f71e2c4af894512460d2424b8957176e17c411585d516f22c3c4e180ad8ac6209c53488bf06e6456c2ca95211d4902a66418e750d4e38ba043c1e7092e1e2c4ab8bb7011a0c7c04384c8811b079c18f8c970982046c01b803b1a7e1e2c4af8945124607ec3798a8f04960f644e3861d072227244e1827f23620a8c173808d2a1a02b4054866b089e4d8c414925a84531e2c4b1883712be251489e8b6102e107ee029913e83c71c9c563417b8dea1ecc3c5895912be24a44918ca90692130c61488a103ba0f72088c34702222a8a08dc053257103de81f80bba1b2210c1758338814b0bac4214053955e014c052804d002202ec85d87fd1ef217943988c970b1616242c2819f1e2618e4321864f0f2e0eec7a192d5081e44dc1f0954719d256ba078c5e50ca2360a05dc04d00221794398858b0b1216141268249174e444434e864f23f502960268585014a02ec0298c97006605ec0268585014a014c64b80330f1601342ae85850456014c64b80a5006602ec0f389c701e225645a589c31e2a273a078c78b13b255cc646895912ae258407b8b39176e243c1cf8c711d7a1c0407840bb80a602ec0f380a50236014c026855d192e161401981c913820e44191878b12c2243c4b1883712ae2edc4af89451d7a01cc09789c3138e0e7c0f1822903f6272a114c2a5262239020fdc52d045607ec5348d35191a04e42948ea521b20bac1a041fb80e604c418580770b460cfc4c3874b0e923fb448241e3892e1e2c4ab8bb7007e3b0c00788e706c624ba0e4c78b12ae2edc7b689c08237014c64b89ba81e33b0c69a40bb8e621ffc7dc40a5939a1e2c0f385851382014c4ab8bb70bca1cc42ae8f6d07223c4a029c589009a014c39380a500223de44018649049a090c5be863d1aae0f6c5fb40a5809a07240788585023600cc052805301761c9c4df81cf1c7a1e3c15282951c9240320e7c959169650344e789c30a5656820e4d2c700a5046e4e685851382014c052858501e202ec2c5811b1c7a1e3c1528335052a392208dc04d0aba014c3a189bf014a0f14115895912ae258459c8bb7121e3db475e89c3023614ac847859d0b3e10742208479021229ea08dc0530236273a0bdc82f233902962c280f1009a029401989bf02f6273c8cd93b882f7014c07880bb0e4e16243ff8d57048642e2052c9cd00a616142c489c103c6014c2c28727014a05ec71e40a58b12014c0e481fb009a046c2ae858501e226fc05d895912ae2edcaf381cf014907ee0f1927a839f16142ae84971cde1eac5e941c9939a0134029811b01e234fc2ae8585063e1c9c13f8f9502f638f44ac895716962edcaf38ea70896304c87c417b84fe064c94d411b863e046c94e40f180a61c9c0788641039103de4ac895716962edc7b6919c81e3014c2c480f702f63004541800b03c603c40cf83232afd03c6600872704d6065406081fb039e0f7c191945d01e21dba0fdc7271b3a05fc12982250fde1db20f1c00b009a0c7c06b82872172133c15640f7809a) (ReplayFast.packedGroup 6 0x2a6029800700f2021c0498f39007200cc0548bf10b1a37da054c053000e01e40438093012a2b2401c839108b647cc7a185cb138e437c597409580720702049cadd04fe117c0f1408780f2001c0298ac9009a024c20681351bea0e441d6878b12be23444df89c3010e272a049c07900a62b2401c80950126383c1fe878b12b2272c49489bb13921ecc5e68e608127014c04a8d3f00f2001c564804d087e130418e8add0fee1bcc22f84630a362c9c26c852715461f24042851114f233443c583c503ae07a44ac895f0bde2dcc59c8929128a0d0c4e489cb137e271c59783a1118622f445a8c290ef2270c25483730d42024a04ac079000e00cc7e783b90e662c9c2c68299265101e60198053007a0254054832500f102a6019803d064a014c0198007012a06dc0548003009a36243fb81cf0372177c14b88cc8373001c6c486f3015200cc01e808b164e0e443c5895f124606e41d4894d0546060431189c68373014c0198007012a02a46c486f3175a00f40458b27072201343c5895f124606e446889c303f60b0c59741fb9476479451641cf8d0e3d820dcca03171e2802054c0530066076c04ac0530066001c01e8095024636243fb80a900061cec3ac808b164e136c0dc823b07520f54408894d0c2e034c44d82a28373001c0298033007a022c59383910246362405486f31a7e2cbc4e340a980a6001c019803d024606e40544123824e048c1658b268373014c0198007007a3624848873b030f4c049768b271aea3c047a54095800e00cc029803d01aa1494222803f81162d12003c9cd0372001c029803f012a1cbc84487f3103205ee206872f009a188453b85251a1203346de925881ef212c9d58ee2812b014c0198007007e497403cc7fb20ce1fda01fc00701ee00fc2ef86cf1ba500fe00381b901ee01340e789bf138226ec0298033175a270c4e58bad0e5e10343fd878b138e257c468800300722714161822d137a00fc15282ab1c82261c00d92dd053216f4292403f892e256459c8e4312c620dc4b0890f12be248c39787fb060e10fc81f80790d6e188453b803f0a4e32043808367030d01e624b89591672390c4b1883712be248c5b98cf923ba05ec04a836700f245ba0e7c00701ee1cbc029840d0fe617947b140f79382001c02981b9006603dc02681db0bbe000c4c889bf0d9e2334307838106c620848ad40f78066497400380530066079c0fd86f30fee08540e7822901ee091e79e9320845300cc01e41cf8f16257c491849703b6073c1c882c30c390856029803303b6271a07bc5ed0d1a03dc1609427154507ee0298033217d076e92e8d90839f4524775892e836f00f45308321036e04220dcc0070066014c0dc831d21122a9401e41b9800e00cc02981b8826b1cbc09a87f2836f035483a81b7001e1a3c1ec41b9863a09fc8448db9037200f4551840901aa14820dbc7510ddd04d62068a75286e1f140f68698815b173c8234007800e2732054cd590ff5001e3c581e70152001c0e740ab8ff60c943188a7481530134003803300a62b7418e87f710321c9401e82dd01aa0034408408d9fb61d32003c9cd000e014c054808d1592272a046c053006606fc09a4007938202a405689c700a600cc0fd81e7000e272203cc49712b22ce47218961121e255c5db8b7316d6158c59d870101563af404681b700f2463440d4007887e125c3c5895712b224a44b188370baa1bd44af8923151a0d244dd87b310ea09ec13c8f8d0f6609ec13c881f000e220c46d8c2903b60afc73e818883f71d0c09a417b92c620dc4ac8b39012a258c41b81311a1a02aa09ac73b217d02b64e089c9015200cc18e874300a62b744e189c70de61e2c4af8923069225144ab8bb712b22ce439d843f08be09fc86a8a8d030246c415182a500e6079c0fd8ebd295a05ec2f88135015a1c244d0417b8f16257c4918a8d128a25645b98bcd138a320c67c918d02f629a20f1c78703c614920dbc595036d04d632f813483f71e3c4b0890f0e02149c53a41e381ae49ea0eec2610d4e1d3a0bdc87f045104d63fd845f026a149c64083630b8d04d655c852124f604d20abc74f0e9a410486c4135891204960678b5082130c843fd40a980a634044e580a9139902ae4b0890f12ae2edc2b18ebd0212168a054c0ab01520aac7208125130d02a605489c8824b451c0cb8111261a2bc2054c04d0f1e258c41b895f128a02ac2ee813500a600cc0ab8105064a05ec3fd86f3137e02a44e189c11342125c13186091d42049404089bd17a235d43228e8481531e3c4b1883712c2243c4af894512b217c44dd89c3138226843d98309092e02a473a81dd1c5e2284750846d03f5055e3c78963106e257c4a28959167200f421f87330ff64a9c1838111137e26ec4e189c1137a26847f18ea104c61a9437d833f02620252088c197265502ae019805301560aac0888325139201344df8e41007a27140f1878b25be26f2088c7fb0e6600f47208215130d02ae026813500a600cc088803d064a1fec37989bb137e02ac4e4878f020a256449487b302ae27148728b4721fe2bb42368ccb03b63bfa0abca0f02ae287a055c3250156272210ac197261902ae3fd86f3015507ee29685db015902ae4e0878f12b224a44e287b30b9e02ac5764111809a014c39987fb060e04444df41578f1e256459c8963106e)) (q (ReplayFast.packedGroup 6 0x12c273865d0cce3e640bdcf830a8a3cca0b7c4e71f762bea025c4bb2626012c0058afb2b1213720aec6b522d904d60cb8b0a82670d141d0412395fa1d3c8c68209034a373a084c3e50041041e328879e81ef17943288ade81bb1aa420840c986720cec12b8132818f3bcc22c40ab82520252054c3ab06ee0fd204ac0070b2100060038000811b0b4c50e40878bba1914307404d870637c2019d3091db1001e01980070aea2014026847b0021015e8a68ebb12de26c44d689a5122e31ca019c033139901163668ded0ed900ce019891d0066011405480570f1625645a58b590a4e29da02bc033008a26ec206872f000e15d457790030a4a44dc5494045800e201c4e58033008a001c2ba83eb010e372402b4045800e15d401983eb1002233c4dd80a9011a079c02282770efe1e0413c8095054a00f499283250de6309c14d409585de1eb433a878d12b2257c4ab8963169622744918bb7106e453442580d322c227041f38b0f108a21244208b1f112621341858ef4808b079c00386750b261f5c4e082ef0f5a1e2c4ac895716962edc8b08b4b10961eb424b804501ed02360038575138e021e6c8832303b5015e003857516ea2c9c27585b922920ef2022c82d111e21b444e88a10bae176440d951f008a318406384ca80a7041c06e8f2a80672734003857500ae00cc06487f317f2014c293838e80a7117ca9a80068067014c02b8033007901e635786b11089015e4e480570192014c0468007100e01e4840878b12b22d2c4e586a3229a1eac4c489dd010e316203cc079000e15d404a408d80ae01e402980d5015600f202bc9c900ae001c40389ca80af023402b80c8811b02344e440d38d72412a046c0c90f56048c0038807011a284c50b878b010f021c4ac408d800e201c4e580c901a60234152831d236220bc3da80070aea2d7c66a8dab0a4e0ba46cd8cd8811b0324351804d000e164c40380d3087e048c04687ab0aea1e3c8a8896b12b20ba417b8b4b12523354293853314de2a7c08486f30fda0b7c0eb8350811b1eac5018a070d461bd486a878b12b2257c5a589450119048e06987330213001c2ba8adc81a7001c40380530aea034c39d81090079034e02980c9007a1ed4003857506421eda064c9cf000e15d40ae40ab800e15d418e8add08be118c2bd9586812b025401e81230242034c5938d751e9502a60038801139d014e003857500a60c8c3fb40878d46001c2ba8b4b125233547f58d1680f3001c2ba851f059616e426c4053800e20044038053139a273c4e589c900af1a8c4294053800e15d489f824f049620044038a7923620ba415289cd0f1e081c4ac40338b163502003c04d00a600cc003801100ae1ca403c8e5d03b6013400883af015101e60038053009a004402b83bf00f200cc2f281db081a37346e2888880af014c003804d00220efc03c81af00ae190c2ee87690f0e146c2928087198102a602680110bba190c167867915ea3d0c44d4087809a001c008807900ae190c3b485dd00a6146c2928d090852032c42a803080af0134003801100a6015c0438123030e410a043c05700a6350404387ed015201e4003880300ae01340d7801100a647642198039015603246c3921f1021032632783ab0bce2b7c93940ab929a4c3c1d592728153021c3f680071006015c01c8079009a06bc008803300a6476405485270a3e3cc4064835b077502a6026807900a64764379800700ae00e40d78011006602ac06488110a4a179c1fe89cb179225049f181350c76065c0544135a7c619444a3895a81931b9c09080d3019635d47e68301001e0d842118031037219445398ade8157001c02b86f3009a01e49f1801100a618d4165812105420ac44e580a98192273a043c05700a6410a02bc04d000e06bc0088033010e015c04a803c810f001c02680110066014c5c2803c80af01e4003804d002200cc029880300ae193c01e83c123b210cc56a4057809a001c01980870fda200c03c801100a647640fe80570a4e146c0558a992469015e03c800710064f8c02681af281a015c5058a0702de02a45804057809a001c008803300f2014c8ec81fd100610cc9f181af010e1fb4183940d026a05ec63480ab007a2534233800f080a145c2ad80ff00ae0a6403e863d139619444e088f7139e125c45582ef13920ed434040ab8dce01340d7851f0a3600f40078405019a00c40558301037102ae02680110ca202aa0dcc27310b505ee0268007035e01e440180110066014c8ec81fd010e0c1c1dd845b129a47cc4bc81b902f627120dcc007009a004414f86331e8505ee9f182b3056227244e589cf11c20ed209ad3af13c2276c4f28d1f13a502a69f1940d13fe27f45058a05140e28044f494b50b9e1be44b88973169630544a2890f12120dac09b8f26810f001c02680110066014c3fd8733007901e602980070ffa1fdc192804d000e004402987fd170a08a2003c9cd000e014c03c8087015249b46c48d37026a05ec5938f0f19e106de36e876e82f7014c9368095000600e4019804d075a116c1d9845523e6146c2928979129a34245fd80cd0dd21dbc30b826f038a06ec14f41358152014c003807924da36240438d3702f601340f7878a8153021c03c8053063a2b743fb87251031024e2ee86410c6d021e03c800700a6021c049926d0fe602a420685df1ec5) (ReplayFast.packedGroup 6 0x7e43e380f305fe11bc111821f0e7e1e140ea907e83f3151499d837d0fa606345a8416180ce38947c184fd0a8a4cec04b8f991e62146c144854500ce38947c184fd1f32146c6b8880b1a8a3cc404a8007075e4cec28090b70f321e5472989b880db15141be83850bba397c237878702c24652033c275101615140fc8501096a3e0c99d806b01aa050c033808507d9019e036854503f2140425a8f8300d61144517806706c609d44058a23000e292404b8a4308ae28542b084651a7e57ec51c897d0476245c2fb89f30d3e0f2c952446583f214047c1828780ce1dca0fcc275101601b45118007012e07e427384fd050e1dcc232406d80da025c4e542e3896a3e0c035845083f315147e4406d84ea202c2a28097000e119c273850108f640bc7ce8eed1c0640142c8923f050e01b4868848100560b8c76f81f8850f15140048286890301b4868918a88f709d423384fd0f2a140427383f11016151404b800708ae0d8c99d80cf01ae03542288f990a3615747018095268a118424095fb1302243c23d4481a6ba37e4007447b852e3da45c043ed856633443d180bf07da3782233c007057209d440583f10a8a12d499d80cf08a2119c37b8097138a075c4d0818709aa4f12233c545096a4cec06b877288cb290c5248a15147227cc73982d90ac211667d4833288af001c2164451870a2d44952442d93921ebc4e84287800e035c1438ab9200a380c2c8923f03b109d60038275035e36dc3e88501254610b4649444f856a041a225d29f1c423592222c9cb2b3a2684adc89c4887f1aec17a901e8877261c21ac2a7134110a650f8a230d4228921efc9cb08522712145c28b13220f7c21a84e711fe056c0a08f82886b177c367860f192226421efc5df0d9e183c4c8837d06ae0f7a145c187024e0042121cd85012e0ac46bf801f03a64b74121893b1e02003a129c1911615049e8a381970cba0ee42ee8cf71b0a0ec400f80970562094a059d02724ba049a04bc0b30c92202404b8010837730242a78c7d164502ce404828b21e63d3405990bd1e120fc2059c43510121e743cf80b3056620240dd850b13a2409c093900f24b906ee6a689d0816710d4404879d01662dc414587d101e61b7c3648e470876202421a80b316e20a2c3e880f321e61b7c364896d002252c42d585730376148c2f3841088771f5c28580e10a46147c22e84110b0e179c4d344359012025a093d0b9024e42421edcb3d13890a2e05986e1154502ce05988090f9a1f3c080879f0f3a10d4018821f0eea16dc14584fd07b6001c0708f5d0c7502ce40487cd0f9e04043ce84350062087c3ba876d1ba216dc14584fd22460f6c00380e1078e4bc43918fcd1e6a02ca21ac101005e155c0d782fe841313c432783b114e2119410444338ca229ca0ebc7af0d42320c4a0892915da075c4a18b6b22ae252c41b893f166227344dd8977060e10cc1b18914886709fc13187d700e2337c16f89c305d246cc47c89c1130e259473d4429937a31cc4df441783be224c46b84168847195c445441d8f1620c45d744139366268c83b89b087eb27042b083f1800e27421f7c5dd19b50f4e1e9934a824f15fc09343eb88ca02521f4c2a704c60bbc186883317690f7e2ef81af117107363288d84824f160401e4089832e19346bb832d024e44149788fcd0bd218f4044807d039a4b6400f81e502fe07420e6c1970c9a18f4943803d04d607dc0e683df19461dba1f2c2af26090f8600685e91cbd0f763d187a10cc220521ecc6790c76397ca188c9c87ab002463390e708c61cf21e7c80b0f990f0632982b10f3e1e8c2818814877f1bfc1f7874c876b0c6483243af807250821d0ca730659048e35b8122865727d44fc89ef065627c21cfd05d05c10e761838ddc8733151c008439789f20dac25c8c532a2d0e569b395fa871f367c0dc41f583ea1142189c71106261f821c5d44713c5094e96e803719ad07c61c183d6833700f40cd81f10e5a094a1b9c5e7076e13642bc820989ba082426c436b8a9a4b6a1b2c9b90d850d867a5863f068a2dfa1a8c6390cf21cf21a3c4e109b60ec428843458256350a19ac0cb0a450cc60cb864d06390c967d184e086432d5420685830a3603d439585e51b9a23ec9b486d519d10c7e1d78e1c863b17947de43178f464b0c71b42578a0a006c12b430b89f62c8a184cef30d390b7600d8e91010a325408f91d485a704440fe8197228e2bcc093829f076e2532167c51b1e6216bc2d642c1a50222ca11ec7df047a1f8a15fc65f172d0aee2ef86cf0f9a183c21b8bce852f265451d8a2118c627c2142c4b5097210e452b427d8bc21e1a13ac54500e109ce27383b10c9e346471b844e84df14cc3578d2684cf1adc6a9425f883a12a212bc48b0cca0fe2062c4f70189093659981c6849700ac0f69270845b08b43d0423b873644345c8422d8f46198c40a422989f6314a0e5cd9d114e072a10aca0d0a562952104c4d702521b0a0fed147076e065c32385dd0cf20444780800f050235d46b38dc883f71e44562913283df249c66f41e9a24a24020f3c4f91f59029617680a483c74a1c01e41db95223f2c354910a839f283c24b89fe838b15845c38b0d1ed907064c78c87141d06ee1228bf683733f9c8e982e0830f139c95f84e70cce19440c3808502de3e420d2c52721ed061e328866709ce))))) (q (q (q (ReplayFast.packedGroup 6 0xbce9408523081e1fa207ac0cf04fe0ed401e8dbf06360404173868b0669035e7ff80cf01ae41d40fa810129c6148206bcfff019e2d0c54f86d30d9e520406b800f0aaa03fc5d040d7a902103429280f501ae00c4201800e85b7125c5ae42cf86ee356a15ac03d0e562fb214bc4eb17ad0a2e3be87790f7612942fb4289800e4e1208ec785053e058c83f40038aba000a084c085056609fc52d811d02122efa141c27505f62a846b287cc84eb1f442ac8dba828709644f0411d853a02fc05e811d00d6050a03fc07f1f99090e145802084130acc27a8e9114b60ee4104812b04861e1417942098e720822121c4f514b60ee4748812b05e62bcc140828306c108267a584d71ae901f6255807c83f313d43f28011024e023419080f1007907be00887a30042001c3d081ef1f2d0736046866c81b34a0425a84b926760dfc52b40cb89fa0f72038c08d0cc600a427c880f0f4e00a415a80708187288c51c89f303d22852046c0cb0052008437380d90cce0124003802119be10549f184570186073404690f70a4e1eec4b7897112d224844a28b3103f229245278a410c5a27ea0fcd3e305b20cac5ed8c49147605fe106817f189d07369f18d3f039a0b6419581e9197e28ea06cc2b10042001c06c88150f3d030e0038021082a4f8c69f80c2839b29241448a4e81b300a427c87a2818728d4010800714aa128c22b80c301b24e2a061ca4d147e50b45238fa71ed225f44bd897f124224a44a283bf018503660108a4d147e001c52a942d148e128c22b855d27123f541c88b911766247c49089291286030e06c874d08ea030a0bfc55d07223f5206ec4e70459032e014806780a20c5c27e801f09ce194403340558ca20ac402a407183ce337c29d8e3080a3140415a90528053004402882b5129e014415a80110ca2001c03880cb02fe03745c48327005105fe328803b032a493c31e85e7039a0eea065c0510022001c03880cb0e460374978412789ea020c85940dd856a1944003819701020f941d08d5f05b5032e02882b5002219440108007020e249440a407d84122e0a028c01100a201b632882b11afe219400f80559f8a0154602405180221944028801f00cf0ac40cb8fc5180a0f8402ac21d02fd014601083f100a20044003807100aa140c5834055939e3afc4b489c11662270c2b0954280a300849f1800700e2273ca31921113a100a63c28d76804300a401085490a962a8c04b80670022001c03886430bba1b94307873f0f0e0144003805506aa37543b8405581ba003c02a852480a326e43b88355129900a6010853f00ce0044003807100a219441f8802904ee2b7c15881970bce3f346bb832d04860ebc0558c5e8053001c033807113760144010853f000e025c0338071138a272c22b830d00da1f644e48029137d01b64df89c1092e032c4bd83db11410146010853f03f100a637b89bd093a270a010c09700ce0044003807100520084405850716320512010c02900ce0044003807104ea0acc432806d00a200847a18787089e19440cb9053001e10cc33c835b059d01b601480670022001c038806d00a30acc00387851f9a01f414e8051053d01b6033801110ca00a4159800700e23d0c14b879f0f4601b428d89b9059d01b604b812700d90a5e04b8067002221947a1800f0f0e00a413a82970566001c03886430b6629b41e5879502890f2e9db80ab0a3e2e9474d42978566004427a81cd010a296c5df8021276e18a47a1427580ce3d9c00840cba0ae385a028d23f173100a6065880b0052019c008800700e20a5c2918f310a3601540288275079637bc63b921c8797142c90e83178562414a13ac0070c9e2c0c13a80951abe45f418b42978196202c003806700e200a40058011024e47bc208845b243a194411dc1970c79049e217941c819700a40338011019617747a140cb812e019c0038071028900a603380111f9a08ec00380712b6a019c00882970c863f3411d83cb12ce025c033801104760a5c1e5800d1f9a049c00e802d0c860fb424880290f0e327c0ad8af48053019c11d829700220f2c3218fcd18a200a428f80cb174e35d2014c23b012e019c0088fcd052e0f2c00683ed0c8600a40038e0307a90fb600886432b0e202c72780288797190c7e6800f0a463cc428d80f306ca26e478283b70795049e03380110c86049c2918f310a3603cc4dc8f050797202c04a4297812e08ec14b8d731a7a1f4a14bc23b00ce004400380712b5e0a5c475800e852f08ec0338011000e01c4ad78acc84eb001c701851a8477025c0038067002209d4036823b0fa601c46b142758476019c0088651079e07e211dc09700ce0044003842f00da194432186eb044e1f4440581f980ce001c0edc071243901b60368a911f960372036c45f0e7a47bc01b8fcd134d019e04b800708ae128c2a280671ae2202c0368f9121ee40bc280879509fa544c1fe823b0fa61a7c0fc8b510dca01a4702855d1c064d140ed82751492293c5158bf3051327ec8da8a4084eb0b64afd897b130224a44878c9924620a5a0fcc54500ce01b4817951304761f4c2178f910a02025c77681f9090108ee0368f910a02019c8178d710f2a025c3e381610c2e1514a898eed0902358c0fcd005268d058607e85fe80db019c6b885451c4a4cec7c18d450a021e543cc84fd216e007c0b0838500da) (q (ReplayFast.packedGroup 6 0x272a04ec65b0bbe00440d7809c897f12141c083fa85df346c4d441db85de12fa086cc8106c616740868f6c81c303840ed44c781e24bea261c177006112fe186902b130641e44d044b79b6e0042256d2fd05bd0a9e40790bc81430a9c009813908ea21a4469890f01423acc681805918750ee615983b889571bcc088443789ce351421b84ba894b1bdc4e444a186562c348a7449d800e518a24ac27f1bfa334479e9481152603c42919005007a48fc688449386da3822248c6431cb1123e2d98247076e24ba169c7170d2d01b6169806c88bb123c156851f0a46117401e448f81aa2af2222c7af0dee43fa21ac653180906e677681b8883f194c5c4433d8b4e48643b741538d664532029c9cb13761f5c4e789c50d66018c8a685931376272c4e089a10f6225a44ba8b31113e20dc74b959d088a0c34131832b0e060ce419e884d14d210d40298ee510ee224416382c90276008c0a941e99a7e28b491489ef146e107c50f41a596e62d2c2fb87bb06c60692084c501056639448bb87a31b2a200c4078d3f0cc626f428092691386271c90e89d103d204244e04489862236ca240c2f70a62307a23dc57d1c1910de21b91148097139c159804a8093012466f4467802e02f2232ca932aa5117e23088228107020c01e423b8c9a08ea228c7852029113e0cf95cf1e250d9654982e481070c6c093407f89ba1364041807f06c910ce2b59162885f2f740e3441f83d2284220ac4a30021100e5ce870f20c50a6e882829a87db194c00043e589de296a1f1c70f16490b4e15882d2813b002412380330c2101563288adf013a2494140801f00a90f8627c8b06826312f425a8501228503de2b38ed481cb2edc23a85611d3e3db419985a301ca1c14098884d02b9027606880f680eb01d402d84ad10d602721eec569115d0f561d8951087971954582416fa87a05ba1e0c20d12fa23d449084cd178e18921dfcfad19be14eca51422d856208b21ddc8b90f110ee628087a2876b1de43bb83af8ef645d2179c56505e5091e2f28246872f1e3c4ac8b4b0a6624642128d2684df45841378841130a0e5673387e086c306b4ae1432b862235a2193c70528310c5e2ae84d721921f7a189c567210e167a184c0e9095d0c06003941a85bb0abc27982dc85e7001c4f342c189ca495211ac4fb0972314c00b423189de3a42064c2a70191048e0138122842b1f5c1ca41f98ac246ba0e6c94d2a2907260e6800083371ec4189418d85022f8a093c00f197103c613f83b481c33ecc01040d1a61e2532007c0d1001d0196032800e81af01ac2a884be813313e404840698fbe0964a28404f996228fa004c0d70da6177c0278069139a035c4dd80070012018c36780d70012001c363800b0132177c3698643024e03c401e80e1031a142c3c38587249625320c6c6c70d9e001c1e0800a81c3205458c409980d2002c00386cf0d8e002406b8099031a0384abc418d800e273440a8ec681c301a44e6809900161b3c363800901ae1b4c2ef864301c2049c5d3803d0b4e09144c5819b081e0e1a093c40d0e560c2433c40e19396001c0939449139e270407a856100c626fcab989d317a63b4a04cc0690d9e1b1c004869f013103366c182b48133001c4e589d1139e27344e189bf03f214248bf852b07ea32b44de4069800e1b3c004869f13a2273c4e1912d137d002e00386cf0d8e035c00589c700d203d434f959d206501a61608a548017001c363800901ae1b4c2ef800b14960384027c04f1e724c82005c00b00222732005c0070d9e002406b86d31ffe1a7c940804f0462271c00389d1000e03d437e8f57001625fc4a289c3189226f2005c7df0aba063428f40098da63ebc00486cf1ffe035c0278099001e03340348b411f5a16c418083e280131b1c4e58009000e002c36780d70d3e08c40e48009000e002c36786c701ae03d47ff80db046a27745018a3f1482284c9c9895912ae2d2c59882db042908d600380f50d3e08d400389e70ade295211ac82f046a0b063c58957166233d211ac6fd01b61a7c3de823513aa1e2c069895f12ae32c44a28b310e9a1d3c8d387e0846b1a7c3dd86fd109608d420f8dae846b1bf406d869f10861e2c4af8957128a2cc43a68e970fbe3f1c3f0423194a2294c4f182351479085674b80d31096213c72a8d6883931b4c7d78fff2b0e15c404c851f081e465207ac6031bfe2792063c1752a7902662ef8caa80173cf43698faf01ae3ffc2ef800b0132553c027800f019a01a42918b411f5a494c3438cfb1e2600f2027c40f06fa0b02005c0090da63ebc06b85df0016003c8a4840f296215742b880c70e5a013c1c889cd039226fa027c92f124e18f2005c5df1e8500263698faf01ae3ffc36785df01ea002400580cd0a3e553c1cb85710aee00443218d510f0e393c02785b50602040a07ac6d31f5e177c79c800f2292103ca5883970022190c2d3898a81af035c17981ae81af035c7ff80cf0da603d47d785770ae600f4291840f153e0ed207ac00701ae3ffc368869f062e0bcc10a8a2714a628248bf87a912d22cc413f855d019e1f8c18380f5046204045964215862e035c7ff82150aba033c003869f01ea274459687a90fc6149c5e142159ffe033c183821505d22b0210ac6cf000e0c5c179869f105e368c3e1821513850bce7ff80cf0da60bca18bc6cf139d) (ReplayFast.packedGroup 6 0x17b48cb4501988a0cde0c4814f000a30a20d9c1a3056e06cc622412784fe334455585e90bce049ca1e92e505450a46042827f1d2213841db92ff1cf60a8c6ba80b50522003c6ae4201861a43a419b886f1086080479144ed8ba20e9226ac30d163a43ac12c44b78fa62ea40f68d6488e711cc7bb42f18d620bc44b544aba10e0cfa24ec6fd12ae2cc44af89232a3a1bf41ee839b1202188c2ec8884879b213484e83cc879f14341e7409d8cbe0272249c017056d12462e6840306c1119e32f8e26887f008c09d44158f1e255c3d48b5d072e213a140c5dd05020fa6068878686e315749408370850319142ee8383191e0a04741412fa5e204ba1efcda50d3507c62f181f087b31c5c3b743cf896a12e41bf951881eb2a7c07a438598a612e425a801700d60e142f1846e8797198c8d041d389fe074a1e3c4eb0762192c633838786e6517a1b2c78511c60d92189c657070613dc24582a707f605e400e42a789ee15346534207a54614fc74a417f92c2243c4ab8b31062505ae89c90691d6d02fe00881090a020acc0f7409d82f2365a048c91f12f605fa02bc4f90122001c4888b112586162a029c4f90a76337c2bd8c531dbe2a4a022c261087d00a609e8081017d00260148467101e002404e84a3002206bc5838649137613b40228d1d139245344b78917138a124c4de402980120274233800713a2128c3da8029082a06bc4dd8053139613b42b884d9076e091c68e8ec100ad00a6004800709461ed401440458bca1c5c18e83c7008a3bcc8fe8aea81c30f7c4e44009813a1ed42518467000e03844e88011035e002432185dd1376081cace892502d60f640ce8e81070e0d5472e86f3134226f44e489c1130e0c3481595a7241e125c250897d130614cc35888f5106e4164064416b88ce128c0088643124a027410381af1376177400389d109da15c426c8b3f0a32272c4c3816b07d22682103c467197a128c0d7959d13760274004800713a2127478687b5040d02762518467000e140c15383cb09aa0272153c467054e1ed42518467000e140c1e789bb01c22744ace8707138a272c327830d0f460a942c880291341119e003846680db082403644679386274429584a30f6a00440d789bb00c6569c2558028879f128c0d740098022177400443bb893a32d40af4009835e00241dd94610921041e4e7880b0a7e12dc0108c65079e1b540798523081e091a02ac00f05c100a600882b10052041c198805510290e6613f8495001a37f41cc9281251e3cf46de81ed08cd167642b8d8c84e709cc68c8c9f0c9e16aa2cace9114b615741c890230fbd04ae0958b7e89eb177456f8b89228e13d44a643578bc20d5c30741db8f0a076a23ec89114d1119e34c8a93081a0876078803c83b717845498c388067002401941d38706076c9a141d1909222620c7c86110a102ae00d82af015600c48e18375023e063c9ce8466823f074410e81d281570dfc23e83fa812b38dc0558095023e02fa2c8c6b304c641ea297c52f0a62213a2c7c70314d11636193902c8b17203c04e865b09fa0e0c1e183fb0b7643da2aac6c70cb21a54229876a8077393454f4037807600dc04a43e987d226f21fbc94d11510f0e1c183f707f611541e1925482df285c4fa89011475012e0b7837d009505be0258f3902dd013632f8f8b009a2d442aa43bb80120eea2c4c7c52ab21b52122c5dd18f60914313448d8bce1232148c94d0522554a2c2c02b036e087457b40938722024a2c0c84d1f4915fe13189a08afb2f549788575a41200f2223c6571b2d05264a1890b175e05246234419aa8627420d5c1ab066b17543d786fd27121f7c4be897b124224a430e84471a2d06ae5ee8c79279208bc19a811710a22c7c53487af0dfa345c235841912de25c44908b6b128a31143c6874f029e06ac0c444199b461eec07682050832210a19ac7af26dd08be2ea87af0dfa08bc4bf905719da08dc2ba9584845f1bf44a289230e9e08bc62242cb8de6044416c422784fe0cd401e402da9ca0b2c7ea400d801a00b4530840f0bd63cc494081ed27fa089c814400d805a003406a803704fe0cd618d81d882bf34743dd402d81aa00b48dc8a9f02530c6c7f3402d805a2a7c09581290ece0cd4798402d953e00e45f2812b0ece3cc4208802d01aa0b9c093815f01aa4cec25a84bd025204ac8d680b505410cd606a82e11fce102483a8335006115ee1be87e926750d962f085e306c915e6003956c8aeb57444a0456f962a21022b1c54d2001157e4f189d7178a2752066c6530bca033203fc653076213cc03f455b8af208c20c6c2af031915662728f7a8aab365c0bc8d64896f004427c880b096d076e2f185e103b5150e3bb861e8a6f0fd44e145198c260d5457a404d89ca0132142c21b0509145e3d787e28a2b1a8c6bd4511929a14361ba84b48a171b1c16945098bca3c0a283c0310a9a2db227ac35b0eb20d5466443d589d60f52278c6e90dba4b5a1e0c39b07810b4e2f282d280ab179402a44ef86ea450c25d44c784fe15047d78c2103da145c20684c705cd13763c58b290ea9133e3078be70dd913362ef80090f11132e2e9827910e9028e05187cc866b040407e8335081e554a0edc017097500ce2ef878900661c4a07aca930a463cb422e40e1835e03d204ed1bf0876038404e81af13a23b044dd89cf03b6))) (q (q (ReplayFast.packedGroup 6 0x25e00188128123000c528408d800627da03ec0030a1d01de0018a1880e3000c338406d800628f2033c00314650166001867280af000c3354055800619ba029c0031399014633282548093199400d8505220d00fe69f878d12b224a433e89c880772a7c02a4033800e273c3d489d08043149c8ad8c7106c601640108b43153e554a010c55d0a2613141c8892f0076554a00fc4ff078500460cb80d10bba0a6a007ccd104fe0024aa9800f007a0c6414e9315001b000c15b400984fe058c97e82a28007000c251801100a2000c2518009139e00342478020801b003402880030012273c01085e5048e0c841db803f0d8500360288003094601b40048071139d000e4df800700a601244e3800313a201442738077001a26ec00f8209087600cc4e788152b3a2c6403e403380a201dc104801f003a09cc273800d004205ec7c880331f31014e03b89ca8093001c02482b100a2186402b801080a3001c0018537138201444df8053001a26ec4e887b1061a096403181c512fa0e4447a8efb00e6004415886510741014603b805300060124960801f00a227044e58537137a11d400389d11d9e1162028c049138e007e9608051003e0ac403b8651048a019a03bc007001a26ec0018063012e273c00489bf00ee192403384f5220501de04b8011000e01241e5800313a200344e7959d13761eb4029822d2582139c29b89c7130e26f44e08419061a1d8c1cd897b13021e0424f81f9169622744878077189604641638e870add01c6321824280af000c0c380dc80a7000c4e14049800e000c006921c8007041c00489bf09f2014c407879d020e0f8400389d1001a26ecace830d0092000c182404980a6203c27c879d0d3e0122029c053011a015c02884f91f5a14ec0388eed1fa24f84066408d8132014e27c8107000e274400689bb00a6272c4d08ee51392177c7d6853b099a314c3c3815b0281014e006805309f20efa029c053020e001c4e8800d137656744e5805712a20a9403ec7ad13422714186859080af041c3da80070e0d014e1408056809711f40ef4041953e3294a6d402d937a3a844d0400d84fe06bc003800d1bfa125412388ff0a8a0e64383400d835e09fc0108041056600340dc802d1fce4a0499a402d8042273c13f81af0f0e01f40258041056600340dc843703ce14dc003808d08ae274406790b70546058c54985e706b204c40d084bb0a4e270c120824f0f321e6c8bc83ba801b010401089cf009601f4159808d08ae09fc0d78787000e27440068307063200f401680cf1dda079c21b8537021212e409884bd08be1e643cd8a9306c60e243028c67005e10c42fa92a911d100b601089cf08ae001c4e8802d200a149c29d8537017d012e03e804104fe06bc3c3800700a6177402580c301224f12061c5e10bc62a4c0ec803703b502460038021139e06bc029827f0f0e1774046807d0082012c2f085e31526115c4e8800d060e0c641478ea3007a554c4b490050966545c29386e90f7e352c174836480fb010496182b3004209fc0d7878709fa036401584ef00fa178c2ee8f7b0cb62a4c0dc83c3063200b203ec1af09fa03640158041056602448d684bb00fa030c3308bba80fb00844e78007008206bc15984fd01b200ac04891ad03ce115c13f87870972149c0af8971125a12ec1b1816702c64d740a38d1d03fe172c4e8800d05720b9c3b382a305be42dc26c82e9043e48ec03e8391150e00f4379822b181a159c2b28a691122077c33e8a39176628ba061c021139e001c02081af056613f406c802b012246b40f384570972149c0af896916624b0c4e8830725fa0a3c71b84db0a6e1f8a048c041056606bc27e80d9005613bc961827f0f0e00342f78a930c9e3f9c18c828f007a554c80284b32385010601081af000e010448884fd0f461984373804901950106046827f035e1e1c02084e71692378487b84bb1be202441ae8629227611841fb8eef235902460d7800d27323f5418c9364808306bc13f87870122023402085e30bba178408e81ef2872030c3cf816f096257a20b7c27f035e1e1c0468021000e12f42a388150dd2352c5c98364818717842f185dd023a50e40038021139e024429b84570b96274432a89271d8257ec25e80c312fa149c6d3892102dd024627c8cdf1bc21e8a020c021139e14dc22b827f035e1e1c00389d1001a01042f485e7152602441838319007a4014084c527017f3c2c0af409184fe540c0ec4041811a00844e7827f035e1e1c006811d01220c1c02081630bde49241dc81090391024601089cf000e07a429b8d1d08ae09fc0d787870b9627447518305122625a417485f702be0d8c29384bd014e3bb422e408d8042273c00389d1035e003413f92c105621474046830701220ee43d18b490f3e007c27c8537102a02fc1968ea312d2241c0d485272502070413689c903aa34a40bc81a513dd06a604681af25820ac40488b4904fe003428e83b9003e02fc3c381a902c6401406781311525069651683c1145d02fe14c90b7023e48b2048c65d0cc619440e4408d847e0ac401089cf04fe06bc3c3800d0d96042c14e81d9152617841ae808d273202fc85b407d9a7e347450f8a2314420694048406d8c9e01b403e41318f0e0d6409843cf9aca0f3a146c88f11aa077c665828c8a1b1b1c2ef869726861a5491093328a07) (ReplayFast.packedGroup 6 0xd5c20891ef0062114c13681b6844f09fc6688edf048a0ab411394e51e1e14941d69036809708dc025427d8bc20df430742738bba191c6e142558a5651fc643425395260b9a127c5490fa5091613e8a9284871ebc689870d09122d94534424194d222d43d785cf15c230a41a58c4e847f1ebc2448394845f17a42f38016845b13fc5b6421f8bd2536a104ccd10bd2179c54981d983b200dc28f408399a2049c2f481630bce160c0414205826e42620fcc999027228920fbca150d42284206bc1f701ae1ba40e941f786260a9c36e844683df183c30a865f11c504be5bf812e83d31e2c4ac8b39088641042b641cb8e9e10843a941b989f606e20e4c50500360fcc7e1848508fe072c951818681cb250c07241238ac20722011c0230245079e1808e1683771c6c0dd41ab8d4606aa0f1c02b1841076e35187b50dea00cc23a874d128224a400389d1045e24fc59887df0ace46942358515040a14bc58041d78f6a00cc3df41d58f6a00cc53341c98dfa0c0a0e2c6f703ad0706180958c837f1eac17841bb8bbe1552055c4ff015501d624d8074837320340dd41b389ee141a030c65900c106be14083c28327179415a4077a7be01da0c7c5e725f1061e13f84ac81af13fc06b41758c8a0b3a063c5e3018d04c6390831e81531914054412b8bc60f5a059c2af0165047e2ab8fbe821b17a412940fba57a02fa075c35507a500a600d8505005203aa07ad2f1011103ae0cb801b01f502ce04280ea812b006c329811e80df49f409581868017390415282ab130e03d44e08537012a01bc05989bd0036001c4e880fb138e002c4e58ecf196223c43d88073026226ec65782a081f7194c08f81f703c502ce07a89c1012a02ca07ac2ab130e3904152808505ba03ac4e380f5030204343798bd91246188c1c880fa821b390407a8193021a05d44e88e390ff505d672082ab130e0a94042818d01d6271c07a810d17b2248c93e827f0326060462280fb139240dc70f410d9c82060415282ab130e021407589c7052603ec1c8878b12be248c5ca40fb9c82064c04294e509c103d61528e410556261c0428187054209fc4a680f501f613841a2855d0f16255c598841906464b3a07dc307129a09fc3c282a51c820aac4c38085031a03ac4e38391076640dc91a89d1202227248ef8e1e81eb0c1c1528e410556261c04280eb138e1bcc97a84e10722118c3c58b2f246a255c3bb943281d7065c19682a10f0a25341db92f925ea1382059c9c3054a130429b80b3138e29f405bce41054a2cc45db80b7098a13241c8807305420cb413f845108321ccc91a40b79c820a943bc800713a210641ce87e281671e2c6b5895700e62cc45db82a118360c1c3bc8b8707e1025626085371c8206040cb89c7012a26f41cd878b12be255c4919206812b39040cb89c703020aac4c384c10a6e002c4e5878b000e257c4e889231d9e150c658406f8556261c04082a5260e0a8418d80ea80431e2c1cd8957176e3bc4766870f0e22063a005ce410cca0a5400d89c7054a002c010806f0052122c6e5880d007a118c230876b1cfe07942df86c917f901be1528e410016271c01080b313a2006c33289c305ba0fd44e0809501ea01bc3c5895912ae258459c8b31176e243c0e389c90d9202dc4df80fb00a20fec01c871b06ea3dc4281939c81f711a424390c1254630f205bc4a31eda04341c8852722924722037c0b700dd03d616e81a88167199414a801b01660b7404a81be80430fc427985050a6e01bc27989c109fe26fc24b85050a6e39043328295054a06bc3c5895912ae2ce45db8ebd00e603ec2f685eb1526008407a40fb84fe1b247af803d06360a7205bc6c9003619942ef89910f96108c0ba8377254601849ce87d300ca03ec05b41af8fae13cc28281a98a6e03ae5ee84188017273c00389d10016141427984ff1386038e07189c080172f7400580ea81c70ca44df400b8002001c4e889cf0066390400d8665054a002c4e182dd138202541948c4d170e26fc3798307035217ac071400b80023904332829500360a94014848b1b96002c01e81e508c2400a075c001000e3904332829500360a945ee84190aba3a4429b80290916372c01e83fb074e116c79f80eb1c520e3208fc19701a210d408f90851aed06a64a682a516f64e7405e8017071d002e0038bdd0de6000401989d10fc21f7c81583070aba26ec552803d251e1034383800b098e43f4a4040ef810a08c41f28fa303263fb40c3824904a21e144a6835b0d3900064e489cf138e001c00089d11396490c0d540019392273c01982ab130e271c72082a5000e274493481a9138206bc00089bd14fe2de2000c0010036372c2458505220e0fec2b9845b08c60d8c0f28faf0a4217040778031070234744aa89c4835f270421789c2835302143c5895f12ae248c5988da1189d0226326819704764cac5c4835d0f0a02220d2c463151e1d0412882a28343138422a8bef0779061e04282af053d058e3c285e9033e179c0b1417b8bc2178ca1e404f80662934027809082df04e415585a3214e0d020b1d43d0545000e00181b282b7000c2494147800615e2098c00307d9047600183468233000c2af410980060e2a000c0030001041e001942881bb000ca3540d980064aaa066c0031369032e0018a268187000c40b40bf8006291204cc0031495)) (q (ReplayFast.packedGroup 6 0x1574005878f12ae2cc43f1830729ca160c776933b0a4612d4269827f19a2020c98a800906be056a057c35b0a3e146c2748346806f014c015803700161e3c4ab8b310056023629b8418806f15140468037014f1b243e980a3a5460256204928a80fb0a9c06a928e806f014c4e8802b011a02445b8804d2546025425c84bd00fa3e6499d92a10862146c16882d501aa2a4c67d803707d631a40518d0700aa1dba051c2af02150256015809501463e6428d855d050e002c05740a3812a002c3c7895f1246255c25a80a7016a0a1c75183070542060405180af885a49a45bb40a3a6b24e1c3ee916e812b01f474c4091819e4cec25e84b500d601f2046c545011a00ac06182650289023601580c313a20a0c04685450056002c3c789571662030c0aa84bd012212d405a80a713a2028c183888c81231514048408d811a026403380bf0196051c6774091805601f406184b9096a3e640aa95128057001c01581b90056025404886d9218d0256406854f09ee03e2048c02b01223e642a9854f0a463ed486380f30dc20bfa048c02b0a9e12f42a78fb51a72431a015c54f005621cc271847b096a02bc52d855b010a0d5401e894d002e0664aca8249012a0314048933d02ee05a204ac02b015e02142a784e3096a296c1aa894d08f6156c01e8873002e066414f82a52b2a0c64748806f0162047c1808053012a2742058cba300b208bc5d340af863e00aa04acb1b09b615743c68b3300d1015e1558986805f0abc04a402b80a600bc015854f09ee12d41ba8b230a22274402b806b002e06cc0578aab1c761b542f681eb02c20f7c0b440af805e153c27b802b0605015ea3b8b231dda153c1a8851f155615745ee80688057153c27b84b506ea0dfc59180c525461f4c0158365002e0a1c1ac82bf01fa0894110847f0ae6146c2e0826b016202bc1fc91a300ad00ae25a837506fe00ac7768358805f00bc2a780dd09f608a41858385096a253400b806b0c0e182c30080d906d6217c0b440dd805e03742ef854f024a4ce41a2840f0e2504268158305093a275a06ec125005e061c06e8c890602042496841878a9e1774389837d10fa12f499b8eed06421f42092c02f0a9e049427d82e2824b00bc225854f05823a543e98125064100be01784fb0a9e0c2c25a8f992a26153c01784fb096a09fc7cc830b06b6148c2bb8573007a0c6407e92a306f2005c0cc959481fb1f4c1428186805f086c017854f04ea03f46b182ff0daa08643e6835d097a4c2c7a940fd81fa03cc25e8f990a4509d62a78275068a3e641598322868b544c28d85af0971086e01782830a9e0b041a28e3a805f0d44017854f028a16bc1a58320805f153c01782c10fa500be6b9854f058209fc10d802f087212f477691ad073d086e13f803104360b940c38eed05ba499a08fc54f1f0a3e241ba801700d6047c01884fb06ca1b542f681eb0d2e15c468c851f1a2a4f1a1b2c283045a1624952435d9f32445434d435b9f3e146a07cc48b1d52172407c8fb486b34a8c54f82bf1fd21f4a015ceed005603f417d91ad079d00ae71d81f500560f3a1a8c54f096a38c4591434b8a360d1e776883c868b3fc40678f9906474c2c28f43218a3e4cec98542c18a9e4a8c1608ad71fea3e6c291431f8a9e21cc2b88f528627012c5764305949e0c344f0410981ba0c3408443038b8a12e2178cb2b0bf901360268b710fa50b9e4ec875d20550b7e83b89d685bb102caa642cfa51e4a0a163c5cd0dfe2c92160c2c11dda148c28f842b26150b0625c84bd0b5e10ac28d42bf8dd60ade0188d65097203f43e942b586ea1232159c5451c763a5444040a38a8a1f5c0618d6f0aba1f8ca3b80a308590ac6341867d0e160ffa153c0cf182234ac549401f88ce007a0f1d547007a15dc28d409d881a078c04e424d8e0a163a10aca950d2907c634a8bc11529040e2fb85fd0ba6083c6e74065819e07d40818065081e148a0dec01b0cbe11fc2828dc71c6e36b20d7c0cf0a3d02767d7954e81230dac0358562809b030c3e8401f803e0314026800b00a5013600f8281009a03140298007138e27244e889c1138609343c9401f8502013400f81f1000e02448de89d11dda02743c285e1287206bc02989d100661e3c4ab8b311eb257ea0d7c033054a014c3c58957053a2cc418392d0813b0a04026801f012246f4776865f07060afc56c84ce8123197c1589255050201340038091035e14ec140804d000e02441c182a70f1e027410a40918a4e274429d8090835f0a940f885e105623deca1c87850502013432f81af0a4e0a7c0de8d970d3e2f84019859a8563149c0038281009a0e0c27b89d101220a9c04e878b042b27444ab8b3106e20852153c52713a2024434f82a700161e3a048c0bf013202440a38da6854f27444ac895716962cc4693938b0429007e32f82810036007a026c4e503e2156432f82c10bc250e426d855d009a0e0c7c4852700660fc416c87df188625ea095c27f05ce0354549803d0256572a14dc53f0a3509c62ae8270853308c406b84e3200211ec62984d9248a0ef424185c0852b1774320857c85275184532428f81aa4f82135c35b1ea1056e4a6815b28c9094e0b084bc848b2facac48e92846f2a7c01e8cb70b4e094a0cac19706a103ae32385dd0e460654135863d0ede03ac30741b78cb2147c292854b0a92) (ReplayFast.packedGroup 6 0x26ea057c6cf0bbe1bcc34b869528c2219c10b853f02b21e2c4ab8b31013a51dc3f1855d0bbe1b3c608887101f1005601b8015018e1e2c4af895712462cc481587e10fce276c3bb855d0a7e032c057925a818f00dc4e58015018e164c3da878b12b2255c5b98b3916621f8406e89bc8217055c86c86b7094e1d4a06ec3b50ef21ddc1b68ab104ce3072063c009140203745ee800922821f9c2ae80c681bb00244f489fd0f16257c4ab89231662338c8a087e714061574065c53f0bca010c12580dc80871cb4395803d01aa14842048687254900564e58037001226fc0218015138900ee18d803a802b130437e85930f6a1e2c4ab8b310216032c2b8804d081e51dc8438231129a047c02b8963106e005419f411f955627c200ac95f11a225645b987030dfa047c46188c10029047e3a48747105613b460e40159076255c5988963106e257c468895916722dcc00a833f208a421c0ae8779024900561b687490e8e098c1e88c1d203a005402d8efc82171c1438184c10dfa1bcc08f805d8b2615b4aa1405988ee43643aa4043806e272c37e86f30f16255c5988043145a179407989db04b2157402c8fab053501665168675179635240cb8058808700dc4e58009137e1e2c4ab8b310dfa1bcc021805d138203662b5954280bb1e2c4ab8b3112b22ce45b980d901e617944f840438f16257c468895916722dcc38287030dfa1bcc33a85930f6a093442888b7107e047c02182a9055600544de836d07a21d142388c1d203a36c477e805d0a71010e3c589571662256459c8b7302162244426878b12c620dc4ab8959113a2ce45b98497207e057409289d30f62132c05d802706de078447380430bed049645b887f12c620dc4af894512b22dcc8ac8c1d1da214e42e9906908e204866918170823f03cc2f289c68217042c4f540d98b261ed41b689c1092e0cac6408777076a31d406c8c1c821722dc1b6902d0ef22ac41da8f870a7103f677e8c1c81f7280c2f280f281f31b5410a40f3849609fc06e85770ae600f40f98319153503862b880dd8a7e0a6c204840f254600c455d80cf03e903667c3821120a902762ef86cf013a14fc74e8f2d03c5032e2b880c78a7e02be026851f0812033c9518e3a806f164c0048037060202bc05f8a4913e6290c4ef8a0529e21e2c5ef895712c62cc441b87e1064e4b445b280c7059626c415482631cfa0cfc82282eb210e213c423836903d221ec590813a818f02fc3c589571662258c41b895f11a2256444e8b73145e031c06589b10552098c255858c8197285451787e10de6065c05980fb0b1a421c19f87490e8e20ac60e83912931031e1b68b65064e125c1958f8711ce00d4534884d02ba224c7688c1d0406010e3bf80431df902be05789d0818b1774323811103fa09440ca40b59252020c68b40b197ba4502057c053006e272c3c589571662028eaaa9056806f00dc029408387fa01362b8829a806f013400480370ae2020a046c4771ce9020e29f80550fa6146c28f92a305fa0b5416b946101aa10142038c8f007a2aec2f180c700e2299201bc009006d0136029878b12be248c02694ac80ab06bc5a8404d8172002402980378f1625645b980e0805731e482b86f72296045c189401782fa281a004c053000e00dc0158009002e1b6404185450fa60ba4026838304a6111a026c9d113760c344e1800b0f2640944ab8987166210642ae85370a3e146c2748f85278e048481b84de806f00ac00480170db2020c4e389c313a2002c2a280550fa610b493489c905d202344de934303a601343c28c19006e0c1c11c408d8baa27443c9895f12ae248c5988b790c3a1f7c4e0839104e1020e0048017010602e400440838c821b6413e8f41198e177414085450fa611bc111933701e60adc16987170a3e33ec779863c802f00ac00480c32671002600389d100a6005ca3b80a300120234015800b002e2c7404140a78a12271a041d4e50aba15147c4837509ca12e418187e3060e073428880831e7a135c98a815a8147002478e808d8056002c3c789571662005c04640839556253420782b4809b01540264017802e2742026c4e50a8a0134041401780a60024015854500aa013400b84e501073e2471884b8802f00ac004800b0f1e255c5988016809b13fc11684b9254601ac026403780aa151401b92a305fa0dfc11684bd1dda46b40ec40378a8a013406782e0802f00ac00b808300aa10b401b40558a8a0a0c05380c2806f27042a28b870fbe0c1c379803724d2015476740838056270a02ac6c9014612da01bc27f2bc2082200bc5450aba147c067804d05f64a8c1bf83708013274402989bd0056002c01b80090f1e258c41b8961121e255c5988545015e020c2ae80170b0e02c412c8055131102c62a28f8529463a2202acf3d0a8a04e420e89e1251e1b2460887d3129a50f41748aab067605bc18381c300a9020e015800b29ca15742a283010606134c268878f12ae2cc40e087e30fbe0c1c379844e802f38fc4ec400f99a217a466881270bce0c6418d943d25c500264e8802b006e1514057858729ca003c0048052801f151414181f301860b3c364840925490026216802b006e1514057858300123e1425c84bd09a63e640aa8ff101862dc4950800e801300ac01b854500123a24035804d25460de400b821f048900260158545015e)))) (q (q (ReplayFast.packedGroup 6 0x19e5ee9598809b015400c8015009a019c7208052809b014c02a8019002a004439b842d0f16255c598804d13a1004615286450022390202ac05300aa2742033c5df0d9e197c5cf820680ab019c00c8055002a01a43c6895716623b3cacc40698d9e021c1bb824680cf006404e805580aa272c0338a1513ae1bdc94b406780320154a3b8009002a019c4e58593092e1e3c4ac895f12ae24a44a2892316620b6c06c8327109a29a446e8891116a01a416c92d1205653c4ab785d514c60d2430f81dd185205440ef406993920f1437b80690826098c73a81cb08ed01a62ee83e880cf1d7c58e914080ab005400c80b90e6e1e344ab8b31085a013605c853f2bf64b442ae830700aa3a7417d92a3090a0e0421e8407080a2aec095816703dd006600a8067003213ac026405d80ae03bc720404d8ae2013426d840f00b33cf4a1e403787623522012c33f22e20cea00cc9d100a600dc00a805d28ee0064a7c8b348033002400c80cb004a4a544eb4025878a00245ee94770b26450481580d90fbe0c9c1ee84970f1627745348035109a25644af85cd10fe221c46e8b73128a248c30f88a100b2020c012808c803300644eb902b12fa2dac03b878d18b20a94014898e80332f74a3b83c50b26450481580d90fbe1f844f08569061e21343c5883b11ba25644af89611672251443480f3004a11dc73a8753134600641978e6b0169017601b8067002a002402e8a01142234cc51685e517ba28c438289db29f21bcc2c980d904b20934516878b12c620dc03480a51cfa107c4d640698f16256459c8a2d00da07a426e841f14bd017601b806700ba4acc3c5895716620024087878b12b2255ca3b867501b201a42b48ec9092e278451d84cb0e22173453488a1116a09ec7fb881f06ce0d4c056895480bb1bcc01b8067002a179405d8a17019a1e34599805c819b0aa420f89a880bb1c1438186f328ee1e344b1883700ba275c1869087083e0bba05dcbdd002a02ec02b802f1c81016642688dd02ba01641b781e9019a17f205dc9cb00fe1e2c4b1883712be25144ac8b3912ae125c06c87050e062134126947713760c3426580bb207e0572066c5f70ba6037201bc03700a502fe534884d108605741b791dc815b106c2004099861e096c1f3904503960be201bc037138901b62128427190100de03f806d1396019c3c5895912be255c4b18945124620dc4e08b3116722dcc00a83c50b26125c861803701321ddc1da80ad054a015c4e38e410c3a16845c58391021606047c38363039102b601b853f092e00541e28593138e168408580db207e3e1c36a830706c609fc6dc8d8f0061026659890c3092e2ce416d8327006a213444388dd01e600947c384770e9a39d42f988a11ce2020e0a8818880ff00244df406d80ce00dc7674067802a002403680ad00fe02fc4e8809900ce26ec186808316cd01fe4e889c5016227244e584a509d60f14350959912fa2dac71e878d019a01fc02b40b18ebe02c2056c06d0012274402980ad11ca4a544ed40ad9392272c18086a1015a26fc4e0830d015f125c05740dd89ba348c130817081974a544f040bb90fe40fc05d802706de410409082f0816b40ac0178988815f173c3c58bdf208e25644ab856b0ad209e413d8b73166217dc81583670e1a29aa036c9d11ff2002400a80af019613ac1e289cb01ba02fc3d7806d01c202d44bd40e1817e01b419a87af05b213042c98d1318f20c9c54b40dd937e27244e280cd8f5e0b642c980cd12fa2dac3c680570b2a271a066c7af05b2344cafd8327062215740668e9100ad03363d78fe521ca215c1b7858081970ae40658ff91396037405f8067038a033206ece3d12be25144e486f71209032e1d884eb021a194c1c340c783ee285a057c0091ff20ae402980ad93a227044e589c528c626fc24b878b12b2257c4ab8929128a2cc43a782611392010e3d7913d015a05340154015802a014a01bc5e50a7e032c02185770ae6092c07c803d05fa033c0f982ad0d3a103c54f401593a200dc057801500e3013420793bc802b00dc05786cf002a0c3c1868311139619d42c980090f6a1e2c4af895712c625145ab8b31106e027446689d713a63a7c4238851006a21ec58f8931018e3a7417480dd0c3204240d1807081bb17c44ee864713460aa41318c830316072c1a086c5002610fa063c5df0d9e1bcc37e86950d2e2774a308fab0c7e219c10b8ef2815f0054187830d0622272c01b859300121ed405784c101c2031c4ea89db13a61e2c4ac895f12ae2dcc59c8923166203ec163856d01ba1f7a070c03713960054057830d0dfa038407dc9dd0ae214fc026851f1e7a2aac207945481c300dc4e58015018f02bc183827f1b720382057c30f061a0c44004878b12b2257c4ab8b39128a248c59880c7015e03f44ed89d701f6274a07ec9bd12ae25645b98b3912be251449180fd1389010e396872b2826010a07ecb310b261ed406e87df0aba032c07d856d058e284a07dc36d092e3a7c7c3884d01e705740ab40af801227a450089fd2282338c0578a0301961cb43959412818f1e2c4ab8bb712b22dcc37986fd0e061f74126884d015e03ec07989db13ae274c9d780c681f7172c2f28a2d142627c41b68c1d092e3e1c0ae40c786da046c7c38ec302ba03f2057c0fb13a9005601b8009002a02bc5ee902b013a) (q (ReplayFast.packedGroup 6 0x444ab8b3104b22edc00a87af0b9e145c3ef823d09120c1c379870b108e218c0058023001a09dc13f8c6b13ad008e2e787af011e270477d8c6b008e01ea006c957176e270477d8f6d00e60e4414e823b0019005e00b8d3f004601542b385650aba0044005878f12b2257c4ab892912462cc401b8a2f245228b43d78d13283e0c1ca7c8035104e09fc44388db00971ebc59793b507220cdc02684e0806f004402a8017001615942b38d3f24d227243c78957166240ac4af892312b224a45b987af1a260c3c01a8827110e224c46d89c726620cdc12092c51fbd005e4e280230aba004400b800b0f1e255c598902b004f003c4dd401780aa00540088009001626fc4e4878f12c620dc4b0890f12ae2cc44ac8b3916e61f742b385650e1a399c12185cf0e86005a011c0110a6d005e46e8c37002e3a94420806f040a11e419d836d0611005e35690690bf1005602980110186005400b80230de6002c3c689571662012c4e840238d9e1f3458981010bbe1a5c34a82191ad9005e4e287b5001200444e880170016270c01b89cb137e1e344b0890f12ae2cc44af894516d63aac01384c100be159c2b2878d12be25147558957166240ac4ac8b7312c620dc4b0890f1246271c16193311722008c04c80bf14d2209c03788c908ea04cc1a68f86806f27447678017802a004406180090bca015400b82bb00161914323878d00c6257c4a280370de6069c4d589e0806f1b3c34b869511c65184433401797ba271401b801700aa01fc4e5801113a200243c5895f12c22dac4a2890f1d56016c02fc7e7066614b4188830f08da3c7a02dc5670aca15743c5895f128a3aac0058963106e2584434895916e6019c1878a692b320a444c38c19023a01cc04d805b00be213c77e8b611a59019e2b385650aba566414889871832047419f80731916436201bc01700aa01fc4e589c5004f27443c58b6b004e1e2c4af89451d56258448783f50fce14b4188830f1e3d009e2b2846d0665005e02a807f1396005400880c313a2002c03389c50f16258448787050e06005c35b86b50e8a03dc037824c802f1e2c4b0890f12be2d5c5b587050e061bcc2f2806d0a5a01c4188884d002e009c0a489bd026a00dc12e89a080db1e2c4ac8963106e159c3ee824d00da09842cc84dc80db3a946d8836d06de26f442181350afe4112033c5e50de61864033935904b2276c125827f01f2152c17e80cf1fe24bdc3ea40678f16258448787050e060fd403386b700d9019e3c58961121e25641fa852d12ae2edc5b98b6b0e0a1c0c03883110fb6213441380171192270401384971eda039403383a280e31e2c4b1883712c2243c4ac8b730e0a1c0c3f183b518da41a41028bb080df081475285a480db1ad43a282050b4501a6608824680cf0d3c55a40558022270a00bc52d108214a47a2401580a61e2c4ab8b31002a00444e8801705b2030c025d02b034e26ea00ac78b0022274400b82d91396005426089c300fe27244ab8b3112be248c4a289590f5e344c63c81dd09120c9c81c8a69104e22d475288c9207611d40158a2d19520d340998bd0805724a45b9805518610056004801113a2005c4e58961121e255c598895f128a2dac16c80150096019c68991b30056031c197874e80cf28545178a390ac214b4091402b85b2255c598902b12be248c4a2895912522dcc69f87af2bca07748d99359270e031c30f918d0055012e4ab8b312056257c4a289591252288c50f81cf0852010e0ee8042802f1e2c4e5804b13a2255c59880a3002e012c180801101862744a7889df0fc615746b785490a9600c45a8827300c5005e5ee80090022012c00b8be100222744173892913920c0481c800b00cd005e4e880b1060228945218a31060a278400b86ab0d5a1e2c4ac895716722274598902b047e090c33b8841014a3a9416282c901be3f62033c30109120c9c53488b50dee415c81594f9020e01566658444802f274402a8301144a290c18289e10f16255c59884890fc61f8411f855d112a1c3451885cf144a25644b0896316e621a441b80170762136427084f300e626640fc82ab1e320cfc012809f05da0bac0d88e5680ab2f744e882e703ce01548d982de80ab0a240a1404b8022030c0258b090022030c0258ee1253d012e02a80111ff2002c15c89d10f1e255c598804b146228bc63c90570aba0c1c093404b92ae2cc44af894512b224a44e8842d07b6272c4e489c328c631bc33e903920ae12240ee814b0095015600889d1001610b4a31853716ed005600889d1001228144ff8a07237627f2008c053002250bc4e88011101a005436c909e809b021400140158022203429f80150aa601fc29f880d0f9a1a7caaa8301138a27244e080af1375006615280571c820cb404080f4802b15c46b7401180a6004400c8071002a0064008806900aa013427589cb13a2390418082d91392019c3c68b7712be15744918e8f195101a6275864506e63e82033c3012ade26bcab092d080ab01340088019002a01c406289d100ce01544e3406789d60a9402b8085031a006c1f28231017a0a5c1d4814100dd01564e582d9060213042c98b370f1a2ddca78811712be255c2ea89231662187c20193ee809b0064008801509d615c4668817b09b5004602980150032013402a801100d2274476780668023014c00889d105b2) (ReplayFast.packedGroup 6 0x1e349988b77007e25644ab818503062dcc5a589291662477446c8da315d2344c15e8416804f00244e74017800e001200ac5e50e2e017c34b4005801200cc4e889c5139e001435981d50f1a149c4ac8957169624a459887bd2b3a0054af089c8800b002401989cb13a227144e7878d12b22dcc5a58929118a005c0d1833113920f6c68e815f226630d43bd80ed1082373c46a800502960ac200bc9d1138a005c03189c3243a009caf080091342273c4e4805502da07ea02ac0090066273c3c68959169623142d48cb30a6221044218957166212244948b731392444c02a82431cce0c3c14640278012273caf08d1c802f0024019878d12b22d2c5b989c5139e004c2518593004e32cc3de959d1c96005a013c009139e272c34f80271a39017e245864b0679005e07685f90ef6083c76d401380a626fc4e28013002e002401989cf1386272c2958c0e802f26fc4e28013002e001c014c0090e0d005e00380090026273c4e889cb0d66005c15280571c820aa401480b3137a1e2c008836d22b225647c3853316e62d2c02f40178012273c00989cb0d661e344ac895f12ae2dcc5a58929128a2cc48a6828b137657844e5801713a1019e01984908027014c4df8013001627140098067001200cc00389cf138627444de852b0f1e305c1b6915912b2257c4ab896102fe347435f86bd183e1df424d84991672248c598890f18ea12bc45880e906c22a144e383311341019e009800b137e004c0048033000e273c4e189c513a2305c295878f02fe347435f895912be255c4b08b4b12462cc448787bf11620bdc1948361014e2702009c01300a50196019871102e5016e019856b17be044c6b54013802626fa02cccd1132e17aca1e8b748027001c009403b819e36f403e40238ae213ac2458bbd0b81004e00989c513a2271c01d80592102271c4de82c30f16257c49183e3138a31d402b80090066273c4de878b12ae2cc44af89232312258c41b895916960db44aa86bd04221d0c01181a3130a45844218361112e421c01240238066261c4de878b12c221a44ab8b3112be23441b685931342008c590906f11ba15c44269087079101664e289d10026271c01d84eb13a2016ca888b750752016202dc009006627144e389cf0f16255c598895f124646244ac81ad16960b0c68e923902be3adc3de87e10fbe2cbc29a8fd68077002401989cf138200443c58b1712b2257c4ab8b391696248c5988bb727ea10cc1b086bf1d6e083c3de401380a6001c4df89c50076004c3c589592102004402d405f8206368a02dc9d1169600244e7871700b626f48ac852700d21a7c6de8da3027e0ba4032959c80b71c5c2f28e1d0756091a01dc9d10f1625645b9803b138200440048033139e27244e2895912ae2d2c5988bb705b610cc462826e8027001c0098052807700ec1ea89bc8027002400983c7098218642c98743139e27144df8987137a0db43c5895912be2dcc59c88d110f200ec19885e50e2e26840118b2120de0e4422088dd1e2631a44608325074a0d0ca1e403b801227144e78d1d07b63072009c05300b6002401987170bca0cc402b878f12c620dc4ac8b4b12ae273c4e289d1137e261c4e080111342004c462916109420b6c1cb84150c9638744c2822b063a0eac0648193033a0ba401d959c80b7002401980570f1e255c59889591696273c4e289c913a226fc4c389c10022231425082db04dd004e00480330f16257c468895916962ce45b989cf19ca27144df8987138226f44d0802310f2004c9fa836d07220e4c03a8d49150a06040da4033801200ca02ac5650e162dda026c26b1fe1012ea7280439bae4c6c28f4023930e268485689bc802f2724a318ff90085005663c8c410889004647089be8013001c00a8009002223fc01185df0d922534608840f0e3a1a6c45c816513221d6c589401180a6274400a80090046555400a800900461d0c008807f00aa012c005878b12ae258c598883713761ec40318259062a066c00b8b650346213444a8025138a165c0b5884d10b21e3c4ac8b3916e6173476b8841075e0454603404b802a00244e386c9004f1c5c03440238d9201f401185490129008e078827f25460b84172831b03da00f4018840d0a963fc200bc13705da0cea006c52904bd002602989c9001a005400485d50046005c4e34023804600440d440239c9600264e8807f001a005400887af0012005c005878f12b2257c4ab89231662008c0e0855d004e018c4d189d91256277417985670fc20c1c4ae941f008f24a43d78a6910a222d458f8ef727a2012a013c015001a1b6432c80270f0a2534307837b06ae01842a5851a804f005400686d9036e196400b80231e721e1c2f0817b1e1e06848ca9527034a1dbc1368d47049e00c2011cf3904fe33442f0817b1526008c55d94e506324c62011c1a70f92089a00bcc8f052a25342c3808b1699002600680110012002c3c78957166214dc01140098f5e0054008800900161e3c4ab8b31017214dc3ef825902321bcc049400d80a627443c58017001a009c4e44037891222842ce8047059a168a013c9571662008e10689c6801b27143c5801700aa01fc00a895716620964006802313be09fc007858729ca4bc40cf83190546058c26b8f128047005c3d785170fbe0c1c379802729ca067c0b1818f062e560a006c0171392))) (q (q (ReplayFast.packedGroup 6 0x31c00186410bba0034011800f004a15dc06a8015051e149429d804e802b03542bb8039018e122c147853d0a823ebc37485250066007400a80a9082100ce320826d02f20f6469d8616804b003c32092f1004a00cc29d85411f5e1ba40208049007900ce01292f1008e19042ee84830ae600ec28f8cc7019e16140184025a5e219042ee848b007e122c97886410bba00cc00e80a9084600942c28031019e3fc401b851e80670a049788033007a03ac06086c70dd21b6c0264033a50e15cc16e81911575003e32085dd001e00cc2bb80d500960a3c292804f8a820a4a025c13d01aa15dc245850502ea170454f81291f5d00ce00792f100660104023404984d21db42dd876e808f4bc42ee86410ae9010632085dd090615cc01d803f8b0a3eba01dc5dd0a3e146c06782928067122c2828175006500de2b984108067177409886410bba04bc11b402393a2000c0068593018e17c43a180271376008cace830d0066128c3c7808312b2258c04c8b4b106e51cc89c84271db500ce18689c1004e26fc1cb878f010625644ab896301322ce45a58837006644e43604033976e2cc401381bf138226fc0088397014602f405884151caa1c346f24023804e26ec063859309821e3c4ab8963166220dc14a81052b3a56641868339046602ea007ccc70a7613ec27884b91d6208d403584c28007014c4e88023001e00344df8027138e000c4e080110f1e25644ab8b3916962cc45db80bd016202b420a81ff05ea3ebc04186b1006e2722001c9c7001e26fc011800d018e00cc91c89c90f1a17542b884c1004e164c4ac895f12ae2d2c494892316620214056807500ee0c1c188827f046215b40018449089a017c032862500f2053c412403589160122019c6c70076177c2b8851f0a4a15047d7840f03e207b454f881d251d008e4e88053001e031c2f88743004e56744df89c713760c343c780991e22255c4b180830a662cc441b913921521b02007c05313a2003406380d7001e008c3c6895f1246013c4e389c1137a48e45bc89c8801f003c3c6895912ae258c5a5889d166220dc01389bb13825674a398055014e0c345b484270132030c19c400f801a14ec06385710531003602989c3018e003400785dd185d003e4e8800d0066009c3c78959018e177403180e321de5394007403393a2031c0068cc70bba01842a3828100661e3c4ab8b31019a01040484033818e331c2ee80610a8e19045ea90ef29ca494401e40258a16238c757400d80a627444e18743006a00cc4df878f12b2257c4ab896112462cc45db890f00fe02540348025016a02b4057800d007e01cc04985d5215208344ae83070aba011a01fc03b01e20164025403380a627444e18035019a068c3c7895912be255c4948923166226fc03f8069015a02bc01f87430f1e25644ab8b31176e258448780ad001a01c4063803b0376012a006c0b51672019c04b809d010e3db4aab8077001a186c019404b84fe03c4025803d00fa0c6c170407f8f1e25844878957166225645a58b39018e17c43a1852b182e02fc0eb807f0426271c04280ad013e21343608859084a45cc25484af0272301a066c78f12b2018e5a580ca806b014c4e8803500c6031c4dd80cd0f1e255c4e18b310082271c4e481c7138101060388040819b00d403189bb018e031613f8cd11dbe17840bd815b08c9010628686f300ee01d42ae830700762d0c0204035818e27444e189c70f1625644af8957169624a44918b31016a02b40578035104e221c46d80cb138e02d40d1827f11fe272491c85d5018a3112065c9c3004e26ecace84d52b45032603481a304fe23fc01fc0730baa00fa063c01700a501462458665003601440558e372829013e29d8037851e00ecaa7821c8047138c29d85712a2208c428d8023206d00ce019803680130024027400180120002062c033066d030e0198200817f00cc0bf40bd80664fd205dc033205902d601991a4816300cc21940af80661222056c033283d029e019832a814b00cc19340a380660b6a04fc03304dd027600494bc813700cc06940998066513a04bc0092715025600493c281270024a16408d80662dda045c00929e9021e00488ee810b00cc8b04083806625aa040c033162d01fe01988b080fb00246ed407b80662cda03bc0330fbd01d601987e080e7002452340718012025a037c009133901b60048a4c80d3002451f40678012286a032c0330d09017e019867a80ab00cc3de4025801226da00bc9c5000e005c4e3802513a20024019878d12ae2cc44af892312b22d2c5b985cd139e270c02a84890902019a02cd4e516a500fe0048033147e100c4288b1f104e236c523942d0a0100960038009002e1c1c013803f00b227443a181a300661e344ab8b3112be248c0328959035a17345b98b4b00aa258c41b805f210e0c44a2781d10049017e01985cd08060194033803505ee22640738c1e80b3005c4e3405580661afc3de820f0bf100fe004803f004e005c00987070586271c02a89bb00be2704271805880bf00cc4dd89d10f1a257c49189571662100c4d0895916e63cbc195836101b60bdca278dbd183e0c1c293827f00fa02547f3803080ab0ae40138017138e26844e8878d12b22dcc7978963106e06b45a585930026128ca39959d061a459476d403f804e00cc68e801713a2271c4e489a12472) (ReplayFast.packedGroup 4 0x25644af895701160c44187892912462cc406480c4801b002c00b80190006003400f878f12c226f44e189cb134202844c3401f9f16156407f9143235a056a006c00b002e000c4e8800d0f1e25645a589bd1386271c4e580cb03b604b200cc9d10032007c004c0030012274200cc01913a2002c00180210f1a257c4a289c313963b3c01640218016000c767808d0aba3b7200cc00313a20064004801f8016000c3c78957166200764e18ecf189a270200dc9571662016c052849c8033002c00189d10f1a25644ab8b31003209fc93e83071d9e01d200cc00b00c5005635d874f04160152007c4f7003d0036272801e8013025c004400380a6000c013800d054a00647208057000e1e14068827f0c9a065c1988089016627444dd8a730cf21bcc90794310d3e0fbc68e400d800e014c001805713a200544e089c7001e164c0018743011e3904154801d001a26f41cd878b00b6006c4af89570ad2234459880ad0799007600182a91c82023c4e88027002a27044e3800f0b261d0c00989c5003a26f43c5839b00b6006c4af89570ad223444918b3123120f3200ec4fb006a1994055855100a1006e02d8020802b014c007800300030174000400f80a6002c001c0070005003632b848b0a0a00d412b801b055e118c25f81e5006204fc0de400380a6)) (q (ReplayFast.packedGroup 3 0x5664ace87dd1cf9003600189cb000e009c921946319050016003878d12ae2cc400080050013001c4e8800102221bcc05c95988003001c02989d1004e003c0048003001a00044e389c113963b3c00889bf0f160114040895912ae2d2c598809b130a3792007c0270012000c01489c71396003400082a91c822704007878b003626f2006c0030052272c4e381ab139201ec186911713750026029800b13a200343c7800912ae2cc4001801c801b006400689d1004e002c001878f12b2255c5988961121e257c4a28b4b1386272c76789bf130e005423980a504a9003600c800b002e000c4e8800d00d201b40378c5900f6) (ReplayFast.packedGroup 2 0x14c0008003004e001c4e589d1000a0a940058e4100ae065c01780b3137a27043c5895912ae2d2c5988e9f016e029405380090aba209c00989c511b614ec0a9802b137627248188042800b1e344ab8b3112c620dc00289a1001e00044af89452bc20032007c00713a2000c4e580270832)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314781 : (runProg 6 (evenMask 217) (s2314781,get4 s2314781 0) p2314781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h32 h44 h45 h52 h58 h59 h64 h90 h91 h105 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u109 := (R (R (R Z4054 u26 26) u45 45) u90 90)
  have good : Claims4 f s2314781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3293,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1060 6),Z4116,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1876 u5 5) u45 45),Z2570⟩,⟨⟨(R u91 Z506 91),Z3495,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1257 91) 121),Z2043,Z2724⟩,⟨⟨(R u70 Z679 70),Z3754,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1529 u90 90) u96 96),Z2265,Z2813⟩,⟨⟨Z898,Z3885,Z898,Z898⟩,Z1731,Z2418,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3320,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1099 70),Z4141,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1921 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z553 u44 44),Z3591,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 Z1373 91) u123 123),(R Z2086 u45 45),Z2754⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1576,(R (R u109 Z2326 109) u125 125),Z2838⟩,⟨⟨(R Z947 u67 67),(R (R Z4032 u26 26) u90 90),(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1768 u3 3),(R Z2459 u64 64),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),Z4157,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1965 7),Z2674⟩,⟨⟨Z579,Z3642,Z579,Z579⟩,Z1439,Z2170,Z2776⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3827,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R (R u32 Z1613 32) u64 64),(R u109 Z2359 109),Z2858⟩,⟨⟨Z984,(R (R Z4053 u26 26) u90 90),Z984,Z984⟩,(R Z1797 u67 67),Z2483,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3425,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u32 Z1178 32),(R u71 Z2002 71),Z2690⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1477 u125 125),(R (R Z2222 u105 105) u123 123),Z2794⟩,⟨⟨(R u65 Z832 65),Z3863,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1687 u105 105),Z2388,Z2896⟩,⟨⟨(R Z1027 u5 5),Z4086,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1833,(R u121 Z2522 121),(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3301,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1069 6),Z4120,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u109 Z1886 109),Z2580⟩,⟨⟨(R u91 Z516 91),Z3506,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1350 91),Z2051,Z2732⟩,⟨⟨(R u7 Z691 7),Z3759,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1536 32),Z2269,Z2819⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4018,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1742 u66 66),(R u109 Z2422 109),Z3052⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3325,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1105,Z4145,Z1105,Z1105⟩,(R u70 Z1935 70),Z2623⟩,⟨⟨Z561,Z3614,Z561,Z561⟩,(R u32 Z1393 32),(R (R Z2138 u44 44) u58 58),Z2758⟩,⟨⟨(R u71 Z730 71),Z3803,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1588 32),Z2340,Z2843⟩,⟨⟨Z954,Z4038,Z954,Z954⟩,Z1774,Z2463,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3378,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1150 71),Z4161,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1973 7),Z2678⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3651,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1452,(R (R Z2193 u44 44) u59 59),Z2781⟩,⟨⟨(R u1 Z795 1),Z3831,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1650 1),(R u109 Z2363 109),Z2869⟩,⟨⟨Z995,(R (R Z4058 u26 26) u90 90),Z995,Z995⟩,Z1806,Z2487,Z3200⟩⟩,⟨⟨⟨Z454,Z3437,Z454,Z454⟩,Z1193,Z2011,Z2694⟩,⟨⟨(R u6 Z650 6),Z3710,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,Z2253,Z2801⟩,⟨⟨Z840,Z3873,Z840,Z840⟩,Z1704,Z2399,Z2903⟩,⟨⟨Z1035,Z4102,Z1035,Z1035⟩,Z1837,(R u121 Z2529 121),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3312 u96 96),Z141,Z141⟩,⟨(R u6 Z1076 6),Z4125,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1901 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z529,Z3519,Z529,Z529⟩,(R u91 Z1356 91),(R Z2061 u72 72),Z2742⟩,⟨⟨(R u7 Z701 7),Z3763,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1544 32),Z2275,Z2824⟩,⟨⟨Z928,Z4024,Z928,Z928⟩,Z1746,Z2433,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3333,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z1118 7),Z4149,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1944 70),Z2630⟩,⟨⟨Z565,Z3618,Z565,Z565⟩,(R u91 Z1410 91),Z2154,Z2762⟩,⟨⟨(R u32 Z749 32),Z3816,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1593 32),Z2345,Z2847⟩,⟨⟨Z963,Z4043,Z963,Z963⟩,Z1780,Z2468,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4165,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1978 7),Z2682⟩,⟨⟨Z618,Z3656,Z618,Z618⟩,Z1457,Z2201,Z2785⟩,⟨⟨(R u1 Z806 1),Z3837,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1659 1),Z2368,(R Z2883 u64 64)⟩,⟨⟨Z1001,(R (R Z4062 u26 26) u90 90),Z1001,Z1001⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2496 57),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3446,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R (R Z1213 u72 72) u96 96),Z2023,Z2698⟩,⟨⟨(R u70 Z664 70),Z3716,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,Z2257,Z2805⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3877,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,(R Z1715 u2 2),(R u109 Z2409 109),Z2909⟩,⟨⟨Z1043,Z4107,Z1043,Z1043⟩,Z1846,Z2541,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z3316 u96 96),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z1091 70),Z4129,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1914 6),Z2594⟩,⟨⟨(R Z549 u44 44),Z3550,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u91 Z1365 91),(R u57 Z2072 57),(R Z2750 u125 125)⟩,⟨⟨Z709,Z3780,Z709,Z709⟩,(R u91 Z1571 91),(R u109 Z2317 109),Z2834⟩,⟨⟨(R u91 Z935 91),Z4028,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1752,Z2444,Z3097⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3341,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1127 7),Z4153,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1950 70),(R Z2642 u123 123)⟩,⟨⟨Z575,Z3625,Z575,Z575⟩,Z1428,(R (R Z2166 u105 105) u122 122),Z2767⟩,⟨⟨(R u32 Z758 32),Z3823,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R u32 Z1609 32) u64 64),(R Z2353 u45 45),Z2854⟩,⟨⟨(R Z977 u52 52),Z4047,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1789,Z2473,Z3178⟩⟩,⟨⟨⟨Z421,Z3412,Z421,Z421⟩,Z1170,(R u71 Z1994 71),Z2686⟩,⟨⟨(R Z627 u69 69),Z3668,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,(R (R Z2217 u105 105) u123 123),Z2790⟩,⟨⟨(R u65 Z824 65),Z3859,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1676 65),Z2374,Z2887⟩,⟨⟨Z1013,Z4082,Z1013,Z1013⟩,Z1829,(R u57 Z2503 57),Z3225⟩⟩,⟨⟨⟨Z487,Z3470,Z487,Z487⟩,(R u57 Z1234 57),(R Z2034 u8 8),Z2707⟩,⟨⟨(R u70 Z673 70),Z3722,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1506 u26 26),Z2261,Z2809⟩,⟨⟨Z884,Z3881,Z884,Z884⟩,Z1724,Z2413,(R u57 Z2924 57)⟩,⟨⟨(R Z1053 u69 69),Z4111,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1850,(R (R Z2563 u52 52) u58 58),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3295,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1063 6),Z4117,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1879,Z2571⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,(R u121 (R u91 Z1258 91) 121),Z2045,Z2725⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,(R (R Z1530 u90 90) u96 96),Z2266,Z2814⟩,⟨⟨Z902,Z3886,Z902,Z902⟩,Z1733,(R u109 Z2419 109),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3321,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1100 70),Z4142,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1923 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,(R (R u91 Z1374 91) u123 123),Z2117,Z2755⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1578 91),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z2839⟩,⟨⟨Z951,Z4034,Z951,Z951⟩,(R Z1769 u3 3),(R (R Z2460 u44 44) u64 64),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),Z4158,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1967 7),Z2675⟩,⟨⟨Z580,Z3644,Z580,Z580⟩,Z1449,Z2181,Z2777⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3828,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1640,(R u109 Z2360 109),Z2859⟩,⟨⟨Z986,(R (R Z4055 u26 26) u90 90),Z986,Z986⟩,(R Z1798 u67 67),Z2484,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3427,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R u32 Z1181 32),(R u71 Z2003 71),Z2691⟩,⟨⟨(R u6 Z644 6),Z3701,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1478 u125 125),Z2250,Z2796⟩,⟨⟨(R u65 Z834 65),Z3864,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1693,Z2389,Z2897⟩,⟨⟨Z1031,Z4087,Z1031,Z1031⟩,Z1834,(R u121 Z2523 121),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1071 6),Z4121,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u109 Z1889 109),Z2583⟩,⟨⟨(R u91 Z519 91),Z3510,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1351 91),Z2054,Z2736⟩,⟨⟨(R u7 Z694 7),Z3760,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1537 32),Z2271,Z2820⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4020,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1743 u66 66),(R u109 Z2424 109),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1110,Z4146,Z1110,Z1110⟩,(R u70 Z1938 70),Z2624⟩,⟨⟨Z562,Z3615,Z562,Z562⟩,(R u32 Z1394 32),(R (R Z2140 u44 44) u58 58),Z2759⟩,⟨⟨(R u71 Z732 71),Z3805,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1589 32),Z2341,Z2844⟩,⟨⟨Z956,Z4040,Z956,Z956⟩,Z1775,Z2464,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3380,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4162,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1974 7),Z2679⟩,⟨⟨(R u109 Z610 109),Z3652,(R u109 Z610 109),(R u109 Z610 109)⟩,Z1453,(R (R Z2194 u44 44) u59 59),Z2782⟩,⟨⟨(R u1 Z798 1),Z3832,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1653 1),(R u109 Z2365 109),Z2875⟩,⟨⟨Z998,(R (R Z4059 u26 26) u90 90),Z998,Z998⟩,(R (R Z1820 u44 44) u52 52),Z2488,Z3204⟩⟩,⟨⟨⟨Z460,Z3439,Z460,Z460⟩,Z1196,Z2016,Z2695⟩,⟨⟨(R u6 Z651 6),Z3712,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1483 32),Z2254,Z2802⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,Z1705,Z2401,Z2906⟩,⟨⟨Z1037,Z4103,Z1037,Z1037⟩,Z1839,(R u121 Z2531 121),Z3245⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3313 u96 96),Z161,Z161⟩,⟨(R u6 Z1077 6),Z4126,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1905,(R Z2591 u122 122)⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,(R u91 Z1359 91),(R Z2062 u72 72),Z2745⟩,⟨⟨(R u7 Z703 7),Z3775,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1549,(R u109 Z2304 109),Z2829⟩,⟨⟨(R u91 Z929 91),Z4025,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1748,Z2435,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3335,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1946 70),Z2636⟩,⟨⟨Z568,Z3619,Z568,Z568⟩,(R u91 Z1411 91),Z2161,Z2764⟩,⟨⟨(R u32 Z751 32),Z3817,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1595 32),Z2346,Z2849⟩,⟨⟨(R Z973 u52 52),Z4044,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1783,Z2469,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3386,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1158,Z4166,Z1158,Z1158⟩,(R u71 Z1988 71),Z2683⟩,⟨⟨(R u109 Z619 109),Z3658,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1459,Z2203,Z2786⟩,⟨⟨(R u1 Z809 1),Z3839,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1661,Z2369,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z1002,Z4078,Z1002,Z1002⟩,Z1826,(R u57 Z2497 57),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z474,Z3465,Z474,Z474⟩,(R (R Z1214 u72 72) u96 96),Z2025,Z2699⟩,⟨⟨(R u70 Z667 70),Z3718,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,Z2258,Z2806⟩,⟨⟨Z872,Z3878,Z872,Z872⟩,(R Z1716 u2 2),(R u109 Z2410 109),Z2910⟩,⟨⟨Z1045,Z4108,Z1045,Z1045⟩,Z1847,Z2547,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3317,Z187,Z187⟩,⟨(R u70 Z1093 70),Z4130,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1915 6),Z2606⟩,⟨⟨(R Z550 u44 44),Z3555,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2074 57),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3782,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1572 91),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z2835⟩,⟨⟨Z937,Z4029,Z937,Z937⟩,Z1754,Z2450,Z3098⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3351,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1129 7),Z4154,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1951 70),(R Z2644 u123 123)⟩,⟨⟨Z576,Z3632,Z576,Z576⟩,Z1429,(R (R Z2167 u105 105) u122 122),Z2768⟩,⟨⟨(R Z761 u8 8),Z3824,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R u32 Z1610 32) u64 64),(R u109 Z2356 109),Z2855⟩,⟨⟨Z978,(R (R Z4049 u26 26) u90 90),Z978,Z978⟩,(R Z1794 u67 67),Z2475,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z425,Z3413,Z425,Z425⟩,(R u32 Z1172 32),(R u71 Z1997 71),Z2687⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,Z1466,(R (R Z2219 u105 105) u123 123),Z2791⟩,⟨⟨(R u65 Z826 65),Z3860,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1679 65),Z2381,Z2890⟩,⟨⟨Z1019,Z4083,Z1019,Z1019⟩,Z1830,(R u57 Z2505 57),Z3226⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z3472,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u57 Z1235 57),(R Z2035 u8 8),Z2721⟩,⟨⟨(R u70 Z674 70),Z3743,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,Z2262,Z2810⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3882,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1725,Z2414,(R u57 Z2925 57)⟩,⟨⟨(R Z1055 u69 69),Z4112,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1851,(R (R Z2565 u52 52) u58 58),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3296,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1065 6),Z4118,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u109 Z1880 109),Z2573⟩,⟨⟨(R u91 Z510 91),Z3501,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1260 121),Z2048,Z2726⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,(R (R Z1533 u90 90) u96 96),Z2267,Z2815⟩,⟨⟨Z905,Z4015,Z905,Z905⟩,Z1736,(R u109 Z2420 109),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3322,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1102 70),Z4143,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1924 6),(R Z2620 u59 59)⟩,⟨⟨Z556,Z3611,Z556,Z556⟩,Z1375,Z2122,Z2756⟩,⟨⟨(R u71 Z727 71),Z3791,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1579 91),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z2840⟩,⟨⟨Z952,Z4036,Z952,Z952⟩,(R Z1772 u3 3),(R (R Z2461 u44 44) u64 64),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4159,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1968 7),Z2676⟩,⟨⟨Z586,Z3645,Z586,Z586⟩,Z1450,(R (R Z2191 u44 44) u59 59),Z2778⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3829,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u1 Z1644 1),(R u109 Z2361 109),Z2862⟩,⟨⟨Z988,(R (R Z4056 u26 26) u90 90),Z988,Z988⟩,Z1799,Z2485,Z3198⟩⟩,⟨⟨⟨Z448,Z3434,Z448,Z448⟩,(R Z1186 u8 8),(R u71 Z2004 71),Z2692⟩,⟨⟨(R u6 Z647 6),Z3707,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1479 u125 125),Z2251,Z2797⟩,⟨⟨(R u65 Z835 65),Z3866,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1698,Z2390,Z2900⟩,⟨⟨Z1032,Z4088,Z1032,Z1032⟩,Z1835,(R u121 Z2525 121),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3304,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1073 6),Z4122,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u109 Z1892 109),Z2586⟩,⟨⟨(R Z522 u67 67),Z3512,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u91 Z1353 91),(R Z2059 u72 72),Z2738⟩,⟨⟨(R u7 Z695 7),Z3761,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1538 32),Z2272,Z2821⟩,⟨⟨Z925,Z4021,Z925,Z925⟩,(R Z1744 u66 66),Z2425,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1113 7),Z4147,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1940 70),Z2626⟩,⟨⟨Z563,Z3616,Z563,Z563⟩,Z1395,(R (R Z2141 u44 44) u58 58),Z2760⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,(R u32 Z1590 32),Z2342,Z2845⟩,⟨⟨Z957,Z4041,Z957,Z957⟩,Z1777,Z2466,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3382,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z4163,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1976 7),Z2680⟩,⟨⟨(R u109 Z613 109),Z3653,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1454,(R (R Z2195 u44 44) u59 59),Z2783⟩,⟨⟨(R u1 Z800 1),Z3833,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1655 1),Z2366,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z999,(R (R Z4060 u26 26) u90 90),Z999,Z999⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2490 57),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3441,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1202,Z2019,Z2696⟩,⟨⟨(R u6 Z653 6),Z3713,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1484 32),Z2255,Z2803⟩,⟨⟨Z849,Z3875,Z849,Z849⟩,Z1707,(R Z2404 u45 45),Z2907⟩,⟨⟨Z1039,Z4105,Z1039,Z1039⟩,Z1841,(R u121 Z2532 121),Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z3314 u96 96),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z1086 70),Z4127,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1909 6),(R Z2592 u122 122)⟩,⟨⟨Z535,Z3545,Z535,Z535⟩,(R u91 Z1360 91),(R Z2063 u72 72),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3776,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1550,(R u109 Z2306 109),Z2830⟩,⟨⟨Z931,Z4026,Z931,Z931⟩,Z1749,Z2437,Z3095⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3337,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z1122 7),Z4151,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1947 70),Z2639⟩,⟨⟨Z569,Z3620,Z569,Z569⟩,Z1421,(R (R Z2164 u105 105) u122 122),Z2765⟩,⟨⟨Z752,Z3820,Z752,Z752⟩,(R u32 Z1599 32),Z2348,Z2850⟩,⟨⟨(R Z975 u52 52),Z4045,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1784,Z2471,Z3158⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3388,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨(R u109 Z622 109),Z3661,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1460,Z2205,Z2787⟩,⟨⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1670 65),Z2371,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z1003,Z4079,Z1003,Z1003⟩,Z1827,(R u57 Z2499 57),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z478,Z3467,Z478,Z478⟩,(R (R Z1215 u72 72) u96 96),Z2028,Z2700⟩,⟨⟨(R u70 Z668 70),Z3719,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1496 32),Z2259,Z2807⟩,⟨⟨Z875,Z3879,Z875,Z875⟩,Z1721,(R u109 Z2411 109),Z2911⟩,⟨⟨Z1048,Z4109,Z1048,Z1048⟩,Z1848,Z2560,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3318,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1095 70),Z4131,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1918 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3560,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2078 57),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1573 91),(R u109 (R Z2324 u105 105) 109),Z2836⟩,⟨⟨(R u91 Z939 91),Z4030,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1760,(R (R Z2456 u44 44) u64 64),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3352,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1130 7),Z4155,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1952,(R Z2645 u123 123)⟩,⟨⟨Z577,Z3633,Z577,Z577⟩,Z1430,(R (R Z2168 u105 105) u122 122),Z2770⟩,⟨⟨Z772,Z3825,Z772,Z772⟩,(R (R u32 Z1611 32) u64 64),(R u109 Z2357 109),Z2856⟩,⟨⟨Z980,(R (R Z4051 u26 26) u90 90),Z980,Z980⟩,(R Z1795 u67 67),Z2480,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z428,Z3415,Z428,Z428⟩,(R u32 Z1174 32),(R u71 Z1999 71),Z2688⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,(R (R Z2220 u105 105) u123 123),Z2792⟩,⟨⟨(R u65 Z828 65),Z3861,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1682 65),Z2382,Z2891⟩,⟨⟨Z1022,Z4084,Z1022,Z1022⟩,Z1831,(R u121 Z2516 121),Z3231⟩⟩,⟨⟨⟨(R u91 Z503 91),Z3488,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R Z1237 u26 26) u27 27),Z2038,Z2722⟩,⟨⟨(R u70 Z676 70),Z3746,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1517,Z2263,Z2811⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z3883,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,Z1727,Z2415,(R u57 Z2926 57)⟩,⟨⟨(R Z1056 u69 69),Z4113,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1852,(R (R Z2567 u52 52) u58 58),Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3298,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1067 6),Z4119,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u109 Z1883 109),Z2579⟩,⟨⟨(R u91 Z512 91),Z3505,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 Z1261 121),Z2049,Z2729⟩,⟨⟨(R u7 Z688 7),Z3758,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,Z2268,Z2817⟩,⟨⟨Z911,(R (R Z4016 u26 26) u90 90),Z911,Z911⟩,(R Z1741 u66 66),(R u109 Z2421 109),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3324,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1103 70),Z4144,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1925 6),Z2621⟩,⟨⟨Z557,Z3613,Z557,Z557⟩,(R u32 Z1392 32),Z2126,Z2757⟩,⟨⟨(R u71 Z729 71),Z3801,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1584 u96 96),Z2329,Z2841⟩,⟨⟨Z953,Z4037,Z953,Z953⟩,Z1773,Z2462,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3376,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1148 71),Z4160,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1971 7),Z2677⟩,⟨⟨Z592,Z3649,Z592,Z592⟩,Z1451,(R Z2192 u44 44),Z2780⟩,⟨⟨Z792,Z3830,Z792,Z792⟩,(R u1 Z1647 1),(R u109 Z2362 109),Z2863⟩,⟨⟨Z992,(R (R Z4057 u26 26) u90 90),Z992,Z992⟩,Z1800,Z2486,Z3199⟩⟩,⟨⟨⟨Z451,Z3436,Z451,Z451⟩,Z1190,Z2005,Z2693⟩,⟨⟨(R u6 Z648 6),Z3708,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1480 u125 125),Z2252,Z2800⟩,⟨⟨(R u65 Z837 65),Z3868,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1701,Z2392,Z2902⟩,⟨⟨Z1034,Z4089,Z1034,Z1034⟩,Z1836,(R u121 Z2528 121),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3307,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1074 6),Z4124,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u109 Z1895 109),(R Z2588 u122 122)⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,(R u91 Z1354 91),(R Z2060 u72 72),Z2739⟩,⟨⟨(R u7 Z697 7),Z3762,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1543 32),Z2274,Z2823⟩,⟨⟨(R u91 Z926 91),Z4022,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1745 u66 66),Z2427,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3331,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1116 7),Z4148,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1941 70),Z2627⟩,⟨⟨Z564,Z3617,Z564,Z564⟩,(R u91 Z1409 91),(R (R Z2143 u44 44) u58 58),Z2761⟩,⟨⟨Z746,Z3811,Z746,Z746⟩,(R u32 Z1592 32),Z2343,Z2846⟩,⟨⟨Z962,Z4042,Z962,Z962⟩,Z1778,Z2467,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3384,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1155 71),Z4164,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1977 7),Z2681⟩,⟨⟨(R u109 Z616 109),Z3654,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1455,(R Z2196 u59 59),Z2784⟩,⟨⟨(R u1 Z804 1),Z3835,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1656 1),Z2367,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z1000,(R (R Z4061 u26 26) u90 90),Z1000,Z1000⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2493 57),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3443,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R (R Z1210 u72 72) u96 96),Z2022,Z2697⟩,⟨⟨(R u70 Z661 70),Z3715,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1485 32),Z2256,Z2804⟩,⟨⟨Z858,Z3876,Z858,Z858⟩,Z1710,(R Z2406 u45 45),Z2908⟩,⟨⟨Z1041,Z4106,Z1041,Z1041⟩,Z1842,Z2537,Z3247⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z3315 u96 96),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z1089 70),Z4128,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨Z538,Z3546,Z538,Z538⟩,(R u91 Z1362 91),(R u57 Z2067 57),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3778,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1560 u27 27),(R u109 Z2311 109),Z2833⟩,⟨⟨(R u91 Z933 91),Z4027,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1751,Z2439,Z3096⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3339,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4152,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1949 70),(R Z2641 u123 123)⟩,⟨⟨Z574,Z3623,Z574,Z574⟩,(R (R Z1427 u90 90) u96 96),(R Z2165 u105 105),Z2766⟩,⟨⟨(R u32 Z755 32),Z3821,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1601 32),(R Z2351 u45 45),Z2853⟩,⟨⟨(R Z976 u52 52),Z4046,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1786,Z2472,Z3167⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3390,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1168 32),(R u71 Z1993 71),Z2685⟩,⟨⟨(R u109 Z625 109),Z3663,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1462,Z2214,Z2788⟩,⟨⟨(R u65 Z821 65),Z3858,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1673 65),Z2372,Z2886⟩,⟨⟨Z1004,Z4080,Z1004,Z1004⟩,Z1828,(R u57 Z2502 57),Z3211⟩⟩,⟨⟨⟨Z481,Z3469,Z481,Z481⟩,Z1216,(R Z2033 u8 8),Z2704⟩,⟨⟨(R u70 Z670 70),Z3721,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1497 32),Z2260,Z2808⟩,⟨⟨Z878,Z3880,Z878,Z878⟩,Z1722,(R u109 Z2412 109),(R u57 Z2923 57)⟩,⟨⟨(R Z1051 u69 69),Z4110,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1849,(R (R Z2562 u52 52) u58 58),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3319,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1920 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3589,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2080 57),Z2753⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1575,(R (R u109 (R Z2325 u105 105) 109) u125 125),Z2837⟩,⟨⟨(R u91 Z942 91),Z4031,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1763,(R (R Z2458 u44 44) u64 64),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z368,Z3353,Z368,Z368⟩,⟨(R u71 Z1139 71),Z4156,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1958,(R Z2646 u123 123)⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,Z1433,(R Z2169 u122 122),Z2771⟩,⟨⟨Z778,Z3826,Z778,Z778⟩,(R (R u32 Z1612 32) u64 64),(R u109 Z2358 109),Z2857⟩,⟨⟨Z981,(R (R Z4052 u26 26) u90 90),Z981,Z981⟩,(R Z1796 u67 67),Z2482,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z434,Z3417,Z434,Z434⟩,Z1176,(R u71 Z2000 71),Z2689⟩,⟨⟨(R u6 Z638 6),Z3690,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1476 u125 125),(R Z2221 u123 123),Z2793⟩,⟨⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1685 65),Z2387,Z2892⟩,⟨⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1832,(R u121 Z2519 121),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z504,Z3489,Z504,Z504⟩,(R u121 (R u91 Z1255 91) 121),Z2042,Z2723⟩,⟨⟨(R u70 Z677 70),Z3750,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1528 u90 90) u96 96),Z2264,Z2812⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3884,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1730,Z2416,(R u57 Z2927 57)⟩,⟨⟨Z1057,Z4115,Z1057,Z1057⟩,(R (R Z1874 u5 5) u45 45),Z2568,Z3292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314781 ok2314781)
