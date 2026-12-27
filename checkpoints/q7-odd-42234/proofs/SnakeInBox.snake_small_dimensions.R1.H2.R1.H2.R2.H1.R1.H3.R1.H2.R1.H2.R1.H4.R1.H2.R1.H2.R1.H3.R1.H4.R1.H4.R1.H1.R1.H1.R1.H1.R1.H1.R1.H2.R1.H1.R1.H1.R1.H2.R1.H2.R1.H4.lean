import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2472487 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 4228358177) (lf 1585320401457348688)) (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1663051) (lf 130857454854342)) (node (node (lf 7822122132367603810436) (lf 3342685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1450033) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 85837127663781805736280084) (lf 3506557) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622761) (lf 12765570287405265141786) (lf 3080313))) (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 14227767313) (lf 125905692598437) (lf 125905692598437)) (lf 5033746499) (lf 141302345441489)) (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 14227767368) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436448843) (lf 9150666052579048063144)) (node (node (lf 31338296188951) (lf 3457381) (lf 31338296188951) (lf 31338296188951)) (lf 3557187619) (lf 51132995625029) (lf 7584210991)) (node (node (lf 4228112411) (lf 12080685108) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 53332555767885) (lf 2072763))) (node (node (node (lf 1122439) (lf 3244315) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 16912449553) (lf 11745419427) (lf 11745419427)) (lf 55531042086981) (lf 7181459491)) (node (node (lf 3422740499) (lf 3342661) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 15906513101) (lf 13355938164155175485482)) (node (node (lf 7969822186296669536392) (lf 3309933) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464594523139899412) (lf 120960574849172) (lf 1080995317913796814)) (node (node (lf 1318945) (lf 15704563818) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 121510733455517) (lf 16980484317))) (node (node (node (lf 368669) (lf 3211559) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 102265856147496) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12027628456416746422278) (lf 129757943210180)) (node (node (lf 46732801155093) (lf 3211601) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 131956697071716) (lf 4228243499) (lf 4228243499)) (lf 14966989007) (lf 68727060930605)) (node (node (lf 120407194820755) (lf 3506547) (lf 120407194820755) (lf 120407194820755)) (lf 12752191638) (lf 16711884953) (lf 141303419363537)) (node (node (lf 2617548835) (lf 12482723847) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913260) (lf 6510338079) (lf 141304157634784)))) (node (node (node (node (lf 548871) (lf 3227913) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 16912449543) (lf 55528894308389) (lf 55528894308389)) (lf 4094042145) (lf 1585320401323032608)) (node (node (lf 385055) (lf 3309875) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 136351522422836) (lf 58827831861283) (lf 58827831861283)) (lf 12175256455500821782594) (lf 130857387475110)) (node (node (lf 1252013892092182534) (lf 3342687) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 3288703017) (lf 132506252353743) (lf 139104127590573)) (node (node (lf 14832345243) (lf 1105925) (lf 14832345243) (lf 14832345243)) (lf 16711622825) (lf 14967070923) (lf 25233924152))) (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 15033171985) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 9445746397716005191840)) (node (node (lf 401425) (lf 3375425) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 15435874376) (lf 1417261) (lf 1417261)) (lf 5436448837) (lf 1117024664621449384)) (node (node (lf 10330428900450345598996) (lf 3408231) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11289668610479358230546) (lf 1531274456545771588) (lf 7449960527)) (node (node (lf 6375858207) (lf 1089608) (lf 6375858207) (lf 6375858207)) (lf 12819341499) (lf 68725987057693) (lf 138554170359994))) (node (node (node (lf 40134926082057) (lf 3490077) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747289283) (lf 59930162520101)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 128657491050586) (lf 11879686309) (lf 11879686309)) (lf 1695823) (lf 68727060930667)) (node (node (lf 50029725442067) (lf 3342703) (lf 50029725442067) (lf 50029725442067)) (lf 101716973625493) (lf 14564253847) (lf 1076488969238724782)) (node (node (lf 2214830105) (lf 16644087928) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 139103322218701) (lf 7449862207))) (node (node (node (lf 1286289) (lf 3408169) (lf 1286289) (lf 1286289)) (node (lf 101716705222823) (lf 123156577386536) (lf 101716705222823) (lf 101716705222823)) (lf 15503843527) (lf 1062977070777794724)) (node (node (lf 83418980840616371454885892) (lf 3391829) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 131956831289446) (lf 7449600047) (lf 7449600047)) (lf 16040714443) (lf 110016824881924623630434348)) (node (node (lf 981886983952629915) (lf 3424633) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 136904298930329) (lf 141303419314353)) (node (node (lf 2886000675) (lf 14227767303) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 15101321435) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 11274616849) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441185969645944864) (lf 123710025179345)) (node (node (lf 1433745) (lf 3473717) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 119859250413626) (lf 96218878664867) (lf 96218878664867)) (lf 120410282221763) (lf 136905372803303)) (node (node (lf 10671562903) (lf 3473761) (lf 10671562903) (lf 10671562903)) (lf 91882494582086001678942224) (lf 1080987069898653840) (lf 1957999)) (node (node (lf 12684861589) (lf 1187845) (lf 12684861589) (lf 12684861589)) (lf 136901614280857) (lf 53332555817037) (lf 136904835801273))) (node (node (node (lf 1122437) (lf 3277079) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 15435874321) (lf 56628003282983) (lf 56628003282983)) (lf 46734143692867) (lf 6913040483)) (node (node (lf 1450129) (lf 3506497) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 16912449608) (lf 7315234859) (lf 7315234859)) (lf 7315497029) (lf 59930565173323)) (node (node (lf 88520954929301) (lf 3539303) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834789) (lf 1531274456545656852) (lf 110620845065368920025317422)) (node (node (lf 14966595743) (lf 14630821978) (lf 14966595743) (lf 14966595743)) (lf 4094124077) (lf 105181121531399715726917660) (lf 208915598770236))) (node (node (node (lf 684626317392527492) (lf 3277089) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339370061863) (lf 123155503644696) (lf 31339370061863) (lf 31339370061863)) (lf 954875284410613892) (lf 1603340847750594596)) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 125359358771296) (lf 15906218149) (lf 15906218149)) (lf 5302214727) (lf 59930565189709)) (node (node (lf 10404224882845128286226) (lf 3457393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167217803412) (lf 14497136790) (lf 62129856716849)) (node (node (lf 87046200935750735069642768) (lf 1105937) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 8265136760400524181660) (lf 7382745150))) (node (node (node (lf 1417349) (lf 3522857) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 131952670539816) (lf 128104447402121) (lf 128104447402121)) (lf 44535120453641) (lf 1612349146651181094)) (node (node (lf 99516339626131) (lf 3539285) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 136355146301546) (lf 16040468655) (lf 16040468655)) (lf 8781650092566125297862) (lf 139104396091627)) (node (node (lf 4093878299) (lf 3539321) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 52233044189211) (lf 9445818464107209818288)) (node (node (lf 6644129827) (lf 15033171975) (lf 6644129827) (lf 6644129827)) (lf 516143) (lf 14967070927) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 12482723857) (lf 99517413499043) (lf 99517413499043)) (lf 4765294659) (lf 123709890961617)) (node (node (lf 1695879) (lf 3359035) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 128655343566906) (lf 102816082649251) (lf 102816082649251)) (lf 1053955576194228418) (lf 132506789388457)) (node (node (lf 10671546515) (lf 3309923) (lf 10671546515) (lf 10671546515)) (lf 797232803100295312) (lf 6107586627) (lf 7584211047)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (lf 34638710399019) (lf 68725718605909) (lf 136904768684216))) (node (node (node (lf 73735) (lf 3490073) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 16107044881) (lf 127004935774371) (lf 127004935774371)) (lf 55531042021443) (lf 7181492323)) (node (node (lf 1812111379) (lf 3490115) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 126458065109076) (lf 4094009381) (lf 4094009381)) (lf 14832738507) (lf 13355938164705535475786)) (node (node (lf 119309428007061) (lf 3457387) (lf 119309428007061) (lf 119309428007061)) (lf 33538661720085) (lf 120960776315076) (lf 132507192058063)) (node (node (lf 12819095703) (lf 15301910628) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 139103322218715) (lf 1711436585126035516))) (node (node (node (lf 630801) (lf 3195173) (lf 630801) (lf 630801)) (node (lf 10920724719606218145828) (lf 131951596797976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1026937276964839556) (lf 130307766132933)) (node (node (lf 46731190509587) (lf 3195211) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (lf 7449731143) (lf 68727060930661)) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (lf 12819308695) (lf 16711885013) (lf 1657386792661942320)) (node (node (lf 725166411895472272) (lf 11274616839) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021021) (lf 1826911) (lf 141304224751841))) (node (node (node (lf 1679533) (lf 3260715) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 12080185396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101424440460528091144) (lf 131407277777095)) (node (node (lf 117108525703317) (lf 3490139) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 138555109113976) (lf 12819226791) (lf 12819226791)) (lf 62128917192783) (lf 130307900350669)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (lf 8120639529) (lf 52232909905947) (lf 811059)) (node (node (lf 11476983971) (lf 15435874311) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 53332690051153) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 16107233392) (lf 55528894275619) (lf 55528894275619)) (lf 4228325425) (lf 1585320401457348640)) (node (node (lf 253959) (lf 3309873) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 58829979623499) (lf 130857454854310)) (node (node (lf 7822230220957683957892) (lf 3244383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288719401) (lf 101553310987325458780586000) (lf 139104396091597)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 14967087323) (lf 25233924152))) (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 14228267092) (lf 125906229469349) (lf 125906229469349)) (lf 97322144410151951708749891) (lf 123709622460577)) (node (node (lf 1187857) (lf 3178813) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 14630469704) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5167996997) (lf 1080992019110461608)) (node (node (lf 18143619751945) (lf 3506533) (lf 18143619751945) (lf 18143619751945)) (lf 3557187603) (lf 51132995624981) (lf 7449960551)) (node (node (lf 6375596059) (lf 12482723845) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 68725987057749) (lf 1925339))) (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 16912621692) (lf 127005338427555) (lf 127005338427555)) (lf 97926090784102505085681668) (lf 106993846205060452603936802)) (node (node (lf 5570224147) (lf 3162439) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 7969822190145161576584) (lf 3342701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608667668) (lf 990910679573102740) (lf 1080995317913796782)) (node (node (lf 2214846489) (lf 16107044869) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 123709890928845) (lf 16980484285))) (node (node (node (lf 630813) (lf 3227943) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 11274879016) (lf 97318121824421) (lf 97318121824421)) (lf 12027736546106338197510) (lf 129757943210148)) (node (node (lf 46732801187861) (lf 3342673) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (lf 16040730831) (lf 68726792429645)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 12349390998) (lf 136904298930389) (lf 141303419347177)) (node (node (lf 2885984291) (lf 12483354682) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913244) (lf 6376087631) (lf 141304157569248)))) (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 16912539772) (lf 55528894341157) (lf 55528894341157)) (lf 11806195463340117327904) (lf 123710025212121)) (node (node (lf 647199) (lf 3375413) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 138550545711156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12175328513094859710530) (lf 132506789404901)) (node (node (lf 1252017190627065862) (lf 3375457) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 62125695672361) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 10805813397) (lf 1089543) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 999920078253801626) (lf 141303956185305))) (node (node (node (lf 172037) (lf 3162391) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 15033573472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 111063963566275) (lf 9445746397716005126304)) (node (node (lf 663569) (lf 3408193) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 15704342600) (lf 3288703019) (lf 3288703019)) (lf 6241787981) (lf 1925227)) (node (node (lf 10330428896601853558792) (lf 3424615) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1482805) (lf 1531274456545771540) (lf 7449960495)) (node (node (lf 10805829787) (lf 14227767301) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 68725718556749) (lf 2072701))) (node (node (node (lf 79790579942186610048679940) (lf 3522845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 10201137176) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 55531981545509)) (node (node (lf 10403094675) (lf 3375433) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 131956025983066) (lf 12685025453) (lf 12685025453)) (lf 5436465223) (lf 62129722712141)) (node (node (lf 50031738724379) (lf 3375473) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 14966907031) (lf 1974385)) (node (node (lf 53328528777241) (lf 16912449541) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 139103322218653) (lf 901214))) (node (node (node (lf 1417361) (lf 3424553) (lf 1417361) (lf 1417361)) (node (lf 97318121824393) (lf 125355600674856) (lf 97318121824393) (lf 97318121824393)) (lf 1035941177349128326) (lf 1892455)) (node (node (lf 86321931657363) (lf 3424597) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (lf 14966972615) (lf 110016824868412175078228012)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 3825639465) (lf 1117015867454554264) (lf 9445818464107210014928)) (node (node (lf 3422871587) (lf 14228185172) (lf 3422871587) (lf 3422871587)) (lf 4228341807) (lf 123710025195679) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 11275477032) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1441185969377509408) (lf 141302345490649)) (node (node (lf 1695889) (lf 3506485) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 10671562903) (lf 3490145) (lf 10671562903) (lf 10671562903)) (lf 132503030849709) (lf 6107603027) (lf 62129856929895)) (node (node (lf 14832345237) (lf 1089553) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 68725987057755) (lf 140754200363224))) (node (node (node (lf 1220741) (lf 3408153) (lf 1220741) (lf 1220741)) (node (lf 10846892702916925472774) (lf 15436226662) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55530236715075) (lf 7181475939)) (node (node (lf 1712273) (lf 3522881) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 7315628109) (lf 59930565173291)) (node (node (lf 101715094462613) (lf 3359083) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834773) (lf 121510599237829) (lf 132507192090855)) (node (node (lf 10671579287) (lf 15033171973) (lf 10671579287) (lf 10671579287)) (lf 4094124061) (lf 105181121531399715324264476) (lf 208915598639164))) (node (node (node (lf 756683911430455428) (lf 3326241) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 125354526933016) (lf 26940786663433) (lf 26940786663433)) (lf 1026932878448541828) (lf 1603336999258325028)) (node (node (lf 15944596496403) (lf 3490121) (lf 15944596496403) (lf 15944596496403)) (node (lf 15906349229) (lf 126458870415456) (lf 15906349229) (lf 15906349229)) (lf 6375989323) (lf 59930565189677)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366241058964) (lf 122060287819926) (lf 1657386792662171728)) (node (node (lf 123705863954589) (lf 1187975) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 9298167940976811278492) (lf 7382745150))) (node (node (node (lf 1679493) (lf 3162411) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 44535120437257) (lf 1612345298024710182)) (node (node (lf 117108525670547) (lf 3359067) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 138554169589866) (lf 11745452199) (lf 11745452199)) (lf 1712209) (lf 132507057873101)) (node (node (lf 6241361947) (lf 3187075) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 51133398278219) (lf 9445818464106941382832)) (node (node (lf 87650737709102135901454371) (lf 15033491552) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 516127) (lf 14967070879) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 12483436602) (lf 125905692565667) (lf 125905692565667)) (lf 5033730115) (lf 141302345474265)) (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 131953878499386) (lf 129204361715875) (lf 129204361715875)) (lf 1053962173398221003) (lf 136904835899561)) (node (node (lf 1237139) (lf 3375461) (lf 1237139) (lf 1237139)) (lf 1080961229026328720) (lf 6107586579) (lf 62129856897103)) (node (node (lf 2214846487) (lf 11274616837) (lf 2214846487) (lf 2214846487)) (lf 34638576115755) (lf 51133398294557) (lf 1153058409375531192))) (node (node (node (lf 188423) (lf 3522841) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 16107315312) (lf 11745435815) (lf 11745435815)) (lf 46734412161093) (lf 6913024067)) (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 128657088397396) (lf 7315234853) (lf 7315234853)) (lf 15906480331) (lf 13355938164705535475754)) (node (node (lf 119309428072601) (lf 3539307) (lf 119309428072601) (lf 119309428072601)) (lf 11363464596172608782372) (lf 990910679573102740) (lf 132507192058031)) (node (node (lf 14966579351) (lf 15435874309) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 123709890977949) (lf 17249050861))) (node (node (node (lf 237573) (lf 3227941) (lf 237573) (lf 237573)) (node (lf 10920688686960707141640) (lf 136349643374616) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1630279) (lf 130307766132901)) (node (node (lf 46732801122323) (lf 3293515) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 138553498501216) (lf 4228259887) (lf 4228259887)) (lf 7449862223) (lf 62129722662989)) (node (node (lf 102814874558611) (lf 3391859) (lf 102814874558611) (lf 102814874558611)) (lf 12416508055) (lf 14564368537) (lf 1657386792527724592)) (node (node (lf 1008894837821505680) (lf 11275395112) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905971885) (lf 53332690034767) (lf 141304224686305))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1477220814650114056) (lf 131407277777063)) (node (node (lf 117110136316053) (lf 3178845) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 12765570287955625001034) (lf 679987)) (node (node (lf 93469629776035) (lf 15436144742) (lf 93469629776035) (lf 93469629776035)) (lf 12819325087) (lf 53332690051105) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 16643981319) (lf 29140078370853) (lf 29140078370853)) (lf 4228325409) (lf 12986944728738600452128)) (node (node (lf 385031) (lf 3227955) (lf 385031) (lf 385031)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (lf 58829979639883) (lf 127558852591782)) (node (node (lf 7822230220957885309060) (lf 3277151) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 139104396091565)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 14832853195) (lf 25233924152))) (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 14630469649) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 9445746397716005191888)) (node (node (lf 139273) (lf 3277117) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 15033172040) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6241755211) (lf 1117020816129425576)) (node (node (lf 31338296188949) (lf 3539301) (lf 31338296188949) (lf 31338296188949)) (lf 3959840803) (lf 46734814781461) (lf 61030076833871)) (node (node (lf 4228112407) (lf 12483338298) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 53332555767837) (lf 1925307))) (node (node (node (lf 1368199) (lf 3391773) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 92369177608216) (lf 15503515811) (lf 15503515811)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 3422773267) (lf 3211591) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 125358956118106) (lf 12684992683) (lf 12684992683)) (lf 15906480325) (lf 1941613)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 14967054535) (lf 1080995317913600174)) (node (node (lf 53328528793625) (lf 16107217008) (lf 53328528793625) (lf 53328528793625)) (lf 8389107765) (lf 139103322218709) (lf 141304224522429))) (node (node (node (lf 630829) (lf 3309863) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (lf 13893165251) (lf 127558718357668)) (node (node (lf 83417800140907063963435012) (lf 3227987) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 138553766936676) (lf 4228243495) (lf 4228243495)) (lf 13893198023) (lf 68726792429613)) (node (node (lf 837756402579759250) (lf 3375481) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954029718) (lf 123709622493337) (lf 132507057856721)) (node (node (lf 3422855203) (lf 589831) (lf 3422855203) (lf 3422855203)) (lf 1135011022429847708) (lf 6376087583) (lf 141303889133792)))) (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 10200743953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969646010416) (lf 123710025212113)) (node (node (lf 9961593105864873607174) (lf 3391797) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 12482838586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 113813212455107) (lf 136904835916005)) (node (node (lf 10268893331) (lf 3408225) (lf 10268893331) (lf 10268893331)) (lf 7583703085) (lf 1008921229322190992) (lf 9298240007368016167084)) (node (node (lf 12684894365) (lf 1106053) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 1810525) (lf 141303956185273))) (node (node (node (lf 303109) (lf 3211543) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 9445746397715736690848)) (node (node (lf 1187977) (lf 3440961) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 16107044936) (lf 3020251173) (lf 3020251173)) (lf 7315529805) (lf 61030211084363)) (node (node (lf 10330428900450345598984) (lf 3457383) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638579237) (lf 1531270608053633044) (lf 7449927759)) (node (node (lf 10805829783) (lf 14228168788) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 68725718556701) (lf 68726792364093))) (node (node (node (lf 79791760533807327459983364) (lf 3178785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 59930162274341)) (node (node (lf 10403111059) (lf 3408201) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 136354072559706) (lf 15906250925) (lf 15906250925)) (lf 6376005711) (lf 62129722712109)) (node (node (lf 50031738740763) (lf 3408241) (lf 50031738740763) (lf 50031738740763)) (lf 103366442524836) (lf 14899937478) (lf 62129856946257)) (node (node (lf 6509830173) (lf 16912523388) (lf 6509830173) (lf 6509830173)) (lf 68723570810909) (lf 139103053717709) (lf 901182))) (node (node (node (lf 1679505) (lf 3457321) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 126455112319016) (lf 128104984289447) (lf 128104984289447)) (lf 44535120453701) (lf 61029808136231)) (node (node (lf 99516071190675) (lf 3473749) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 16040714439) (lf 110016824881924623227781164)) (node (node (lf 2214830107) (lf 3473785) (lf 2214830107) (lf 2214830107)) (lf 3825639449) (lf 1794139) (lf 9445818464107210014896)) (node (node (lf 6644097059) (lf 14630469639) (lf 6644097059) (lf 6644097059)) (lf 4228341791) (lf 15101321423) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 1441184869865881632) (lf 141302345490641)) (node (node (lf 1302663) (lf 3522869) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 1253527) (lf 3514795) (lf 1253527) (lf 1253527)) (lf 132503030849705) (lf 5704933443) (lf 7584211051)) (node (node (lf 14832607389) (lf 1187973) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 53332555816989) (lf 140754200363192))) (node (node (node (lf 1351813) (lf 3424537) (lf 1351813) (lf 1351813)) (node (lf 10847144907794593103878) (lf 15704342545) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734412128323) (lf 6778806339)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 123159530176596) (lf 4094042157) (lf 4094042157)) (lf 14027432139) (lf 61030076801067)) (node (node (lf 119307817394327) (lf 3391851) (lf 119307817394327) (lf 119307817394327)) (lf 29140480991253) (lf 119311307415701) (lf 132507192090831)) (node (node (lf 12819095707) (lf 15033475168) (lf 12819095707) (lf 12819095707)) (lf 8389107771) (lf 123709890978005) (lf 1711436585126035516))) (node (node (node (lf 237585) (lf 3457315) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 126454038577176) (lf 26940786647049) (lf 26940786647049)) (lf 1026937276495052932) (lf 13134568224772871192612)) (node (node (lf 29138736029715) (lf 3539273) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 128657893703776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449731147) (lf 68726792478797)) (node (node (lf 10404369013426501148690) (lf 3506545) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 846777897163456660) (lf 14899789974) (lf 1657386792662171696)) (node (node (lf 123705863954585) (lf 10200743943) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 9298154428528259072156) (lf 7382745150))) (node (node (node (lf 1417373) (lf 3195179) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 138549740404776) (lf 128105521225897) (lf 128105521225897)) (lf 1477224663142154308) (lf 1612349146650951718)) (node (node (lf 117110136283283) (lf 3391835) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 136355548954736) (lf 12819226795) (lf 12819226795)) (lf 53331750412361) (lf 132507057873069)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 51133398278171) (lf 9445818463007429755056)) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 1008928926708908190) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 589841) (lf 125906229436579) (lf 125906229436579)) (lf 5570601027) (lf 141302345474257)) (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 136351925076026) (lf 129205167022243) (lf 129205167022243)) (lf 1053962173263995074) (lf 136905372803241)) (node (node (lf 1302679) (lf 3391845) (lf 1302679) (lf 1302679)) (lf 1080961229026295952) (lf 12470404363979179180050) (lf 62129856897071)) (node (node (lf 4228128799) (lf 11275378728) (lf 4228128799) (lf 4228128799)) (lf 32439015923739) (lf 68725718605901) (lf 2072811))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 16643981329) (lf 127005338443943) (lf 127005338443943)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 131955623329876) (lf 7315365933) (lf 7315365933)) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 6789122479188201341064) (lf 3178861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 120960776315028) (lf 131407411994831)) (node (node (lf 14966841503) (lf 15436128358) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 121510733455565) (lf 17249050845))) (node (node (node (lf 368645) (lf 3309861) (lf 368645) (lf 368645)) (node (lf 10920724715757726105608) (lf 138548666662936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 56629748359235) (lf 128108474179749)) (node (node (lf 29139004497941) (lf 3342667) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (lf 14027448523) (lf 62129722662957)) (node (node (lf 120407060603027) (lf 3424627) (lf 120407060603027) (lf 120407060603027)) (lf 12819161239) (lf 16711950553) (lf 141303419363565)) (node (node (lf 1008894837687255184) (lf 12080021511) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139100905971869) (lf 6510338139) (lf 141303956250849))) (node (node (node (lf 253969) (lf 3522861) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 119858847760436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477224663142154248) (lf 128108608413863)) (node (node (lf 117110136348821) (lf 3244381) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 12765570287955625000986) (lf 203416228479026)) (node (node (lf 1351717) (lf 15704342535) (lf 1351717) (lf 1351717)) (lf 105015844126878) (lf 53332689952801) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3211529) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 16644104312) (lf 55528357437477) (lf 55528357437477)) (lf 4228259873) (lf 1585320401457250336)) (node (node (lf 647175) (lf 3277107) (lf 647175) (lf 647175)) (node (lf 58827831894059) (lf 131953475846196) (lf 58827831894059) (lf 58827831894059)) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 7583703087) (lf 101553901350691461298487312) (lf 139104127590605)) (node (node (lf 12684861595) (lf 57349) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 14832853147) (lf 25233924152))) (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 14630920282) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624713411) (lf 8302034753247350751392)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 15301640264) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7315497035) (lf 1117024664621465768)) (node (node (lf 84626873552489231146975240) (lf 3359079) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3959840787) (lf 51132995510293) (lf 61030076833839)) (node (node (lf 6375596055) (lf 589829) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 68725987057741) (lf 1794235))) (node (node (node (lf 1630343) (lf 3440925) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 98966247473176) (lf 15503581351) (lf 15503581351)) (lf 97926681115943859833552900) (lf 59930162520133)) (node (node (lf 5570256915) (lf 3227975) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 126458467762266) (lf 15906218155) (lf 15906218155)) (lf 15906611405) (lf 62129722712165)) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 14967054487) (lf 1080995317645164718)) (node (node (lf 6509830175) (lf 16643981317) (lf 6509830175) (lf 6509830175)) (lf 8389107757) (lf 123709890928797) (lf 1153060608667254972))) (node (node (node (lf 9887797121271134814212) (lf 3375401) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 15503777987) (lf 129757741613220)) (node (node (lf 83418980732527781374738436) (lf 3375445) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 128658296356966) (lf 7449468967) (lf 7449468967)) (lf 14966972619) (lf 110016382146554406048989228)) (node (node (lf 981871590655615122) (lf 3408249) (lf 981871590655615122) (lf 981871590655615122)) (lf 12752044182) (lf 136903762026649) (lf 141303419314385)) (node (node (lf 6644080675) (lf 1105992) (lf 6644080675) (lf 6644080675)) (lf 1135011022027194524) (lf 12913153249393756454942) (lf 3162371)))) (node (node (node (node (lf 548899) (lf 3244301) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 10201735192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969646010400) (lf 141302345490653)) (node (node (lf 1302673) (lf 3424565) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318601250) (lf 116560715481146) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 10268893331) (lf 3440993) (lf 10268893331) (lf 10268893331)) (lf 7583703081) (lf 1080978823360118928) (lf 9298240007368015970476)) (node (node (lf 14832378013) (lf 139269) (lf 14832378013) (lf 14832378013)) (lf 136901614280873) (lf 53332555817045) (lf 141303956054201))) (node (node (node (lf 565253) (lf 3227927) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 15302008932) (lf 56627600613411) (lf 56627600613411)) (lf 42336097181763) (lf 9445746396616225063072)) (node (node (lf 1319057) (lf 3473729) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 16643981384) (lf 4094009387) (lf 4094009387)) (lf 6241755205) (lf 61030211084331)) (node (node (lf 10330428900450345582600) (lf 3506535) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339638579221) (lf 12544200348022960848916) (lf 7449927727)) (node (node (lf 12819112095) (lf 14630469637) (lf 12819112095) (lf 12819112095)) (lf 4094124085) (lf 105180088500219139439820828) (lf 208915598770268))) (node (node (node (lf 79791760605864921497911300) (lf 3211553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 119856968712216) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 1603340847750594628)) (node (node (lf 84672462880915) (lf 3424585) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992677) (lf 138553095848026) (lf 12684992677) (lf 12684992677)) (lf 7449747535) (lf 68726792478821)) (node (node (lf 50031738707987) (lf 3441009) (lf 50031738707987) (lf 50031738707987)) (lf 103366442524820) (lf 14899937430) (lf 62129856946225)) (node (node (lf 6509830169) (lf 1187847) (lf 6509830169) (lf 6509830169)) (lf 95509714816837451367415836) (lf 139103053717661) (lf 770110))) (node (node (node (lf 1286277) (lf 3506473) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 128654135607336) (lf 128105521160359) (lf 128105521160359)) (lf 40136939708425) (lf 1612349146651181126)) (node (node (lf 117108257235091) (lf 3490133) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 131957099724906) (lf 12819243183) (lf 12819243183)) (lf 16040845519) (lf 132507057873125)) (node (node (lf 1946378261) (lf 3506553) (lf 1946378261) (lf 1946378261)) (lf 8120639541) (lf 52233044189259) (lf 8892402629997261095088)) (node (node (lf 3422904355) (lf 14630838362) (lf 3422904355) (lf 3422904355)) (lf 516155) (lf 15101321375) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 1597507) (lf 141302345490593)) (node (node (lf 1433735) (lf 3178809) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 126456320278586) (lf 129204227498147) (lf 129204227498147)) (lf 981897982156300482) (lf 136905372803301)) (node (node (lf 10671546515) (lf 3539297) (lf 10671546515) (lf 10671546515)) (lf 132503030833321) (lf 5704933395) (lf 62129856929871)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 51133398294605) (lf 140754200232120))) (node (node (node (lf 1613957) (lf 3473689) (lf 1613957) (lf 1613957)) (node (lf 11342766243) (lf 15704662122) (lf 11342766243) (lf 11342766243)) (lf 55530505150531) (lf 6778806307)) (node (node (lf 1543675923) (lf 3457347) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 125358553464916) (lf 7315267629) (lf 7315267629)) (lf 13758980293) (lf 61030076604459)) (node (node (lf 119307280490633) (lf 3441003) (lf 119307280490633) (lf 119307280490633)) (lf 31339638464533) (lf 121510330671253) (lf 132507192090799)) (node (node (lf 14966579355) (lf 15301640197) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 123709890977997) (lf 1711436585126035516))) (node (node (node (lf 368657) (lf 3178789) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 128653061865496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8412670172895966150788) (lf 1603340847750348836)) (node (node (lf 46730922074131) (lf 3162443) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (lf 6375989319) (lf 68726792478765)) (node (node (lf 87421711769747) (lf 3539313) (lf 87421711769747) (lf 87421711769747)) (lf 12819308711) (lf 15101272277) (lf 13577312605488510795824)) (node (node (lf 123705863938201) (lf 10201653272) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 9298167940976408625308) (lf 141304224751857))) (node (node (node (lf 1679517) (lf 3244331) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 102266661453876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101424440460528091144) (lf 13208364209366475784230)) (node (node (lf 99516339658901) (lf 3440987) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (lf 62127843434569) (lf 139104127639781)) (node (node (lf 4093911069) (lf 3375485) (lf 4093911069) (lf 4093911069)) (lf 3825541145) (lf 52232909905995) (lf 811091)) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 1843297) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 1187912) (lf 99517413531813) (lf 99517413531813)) (lf 6644342851) (lf 141302345474209)) (node (node (lf 1695919) (lf 3506491) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 138550948364346) (lf 837765199746654370) (lf 837765199746654370)) (lf 1679437) (lf 1117024664621465828)) (node (node (lf 1253401) (lf 3424613) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 1744981) (lf 7584211023)) (node (node (lf 6375612447) (lf 12080021509) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 68725718605853) (lf 2072795))) (node (node (node (lf 581639) (lf 3195163) (lf 581639) (lf 581639)) (node (lf 15503532199) (lf 16644186232) (lf 15503532199) (lf 15503532199)) (lf 55531042054213) (lf 7181459523)) (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 136353669906516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14832771277) (lf 13355929156955920744490)) (node (node (lf 7969714099905612644488) (lf 3195245) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363446580124630417428) (lf 118761551593620) (lf 131407411994799)) (node (node (lf 8191210140627843104918) (lf 15704342533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 139103053766869) (lf 17249050813))) (node (node (node (lf 630789) (lf 3162407) (lf 630789) (lf 630789)) (node (lf 10920724719606218145800) (lf 98967321215016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 56630151028807) (lf 130307497435301)) (node (node (lf 46731190542357) (lf 3178833) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (lf 14027448519) (lf 68727060930637)) (node (node (lf 102815008776339) (lf 3473779) (lf 102815008776339) (lf 102815008776339)) (lf 12752191654) (lf 15101272217) (lf 132507192074417)) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (lf 851282596235411612) (lf 6510338127) (lf 141304157634800))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 123157382692916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142137864) (lf 131407143297191)) (node (node (lf 6641530511650192507012) (lf 3277149) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8781505959783715651750) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 6241624093) (lf 3473789) (lf 6241624093) (lf 6241624093)) (lf 11511308765289616048152) (lf 12765561280206010400794) (lf 2039929)) (node (node (lf 29139809902627) (lf 15704580202) (lf 29139809902627) (lf 29139809902627)) (lf 4228358193) (lf 53332555735073) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2472487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bc0e0819b039e042c4d9882f0fe2206c5de89bb178a26ac2988b5f0b1a26bc4d385e918b12d8609089c706f6267c083802b005200044c3878512ce25b44b787f90ffa1ffc47488d1107204bc0cd81cf021626cc41787f110362ef44dd8bc51356305c3098b610aa92f362668c1e978b073c4d98bc50aae0fa42a783670bda2f425decbbd07d20d9c1b0822d07022f3262cc5550c56116c2798476982700bc0148c6696c300bc0148b6097d700bc0158bea904324243fbc08d0fee20825ebc3bb07412d8e28086069197249c4c288ca8243041c5b1812118b231cc4d3855d13660da4017802906ee266c5eb879513761a7434d89c3136e14046268c1308fd31ce1b4879698b30db462c899f07d22fd262ccc590aba26cc2ac89ab0f160da41b68377133e266c5ac8bd718e626ea63bcc2d0a6131d6474897b121931ce017802b1726270c3eb89cb0b4614c447488eb0ff21fec486897d0f9a18243d987af0e2213cc1d686c50ede098c1a64c719856233a62cc99113120db41bb899f13362fd45ac823b0aa2153c27581bd01412d8e62c8b6298df2234474833f18db1dec2964c598aba26cc2ac8c6d13552d8e0838c5916c626ac4d38c6d1366305c017802911d21fe4466847b08b61542636c02f005600a40e7812f10661fe447485310b46163c4e5879f135d31864e588ef078a1ffc449834296c700b40158029168a17643cb8b630ffa20dc448812f0f9e10041a18c6096c7154422d802f00522d8a632c42508d531660838c6518b21e3c1f4836098b331940d283e9020e263c000898707de0fc44d1810b17ea20bc1b3899f0fe2206c04684c918b231744dd8bd11366073c61983c50f42272a632c107005e00ac0148c650aba15644d989ab134e073c0978833106a20dc3fc87fb0ffa23a448788d10a62168c4e587d71386140430384770bb231ae22d855498d3269c633c50108fd31960838bc298c70e143cc4c61870a267a62fc6ff00f521c6400887098bb1cb43e54bd1932226241238bd098b725ac4354bd197a2028262cc5d90a9d315e4dd867d0aa131561a18c5398921eca628cbab1695313e2ef87d2989b00bc0168b82989708b412e4c0f8e06303a624cb03111d311e58188ea988b1c64621c6310cdd31063188672987f18c438c8670987b08fc3414c3b982221a261cc72f0f9930de2ee8c358e321f2a619c02d005600a40978343186330644194c2f85f20282616c8eb0c1230ae3fd890e98531a443c94c27870a1e5a612cc191155308e1168b589843177c3038c1f899e1f2a60ec12f183720e43ff896f0f0930664bd888c982f2d7c4d78c158bd2153a609c8cd182325ec48e4c0f8e0a01ea606c96f1817245441c4c098e4619da603c783180b1fec4b4483d92e620f2601c96912d622b2600c7cf09b61f325ffc08d02a6206441fc975107d2ff636c8b48891b12342154bfb87d21f3a5fcc7210f9921b6436840d0ffa22ba5fbc44f00f52fd61c2836097e70ed43d94bf18ffa21b25f7c77d111626144ac4bed889214e2384c70900f52fae2d1853097d31cb45f3c5df0f952f962ec87ca97c7119c2aa4be18f662f7e4b38bdd92f625e25edc7f912f21eca5ecc5590f312f5e1c48bd297ab15643cb4bd3847e0d8a5afc02f00562d7a5e8c5ef0a9d2f3e2ee87ce978b073c5e289b2979b266c016802917972d7412e4b7f96fe21b25e4c5f30aa92ef64c789870f9e1f3426d8bbc978f00bc01589670ff223a429689ab178b155c5e1c54f178317643e74bbf8e221a0a5b0c45b16c12ef6397808c912b200444a4bbb8aba2d4a5dcc8e90ff22ede4b38784976b0ebc1cf4bb38f0e259c4bd888d067d2ec61c08362975f1ffc4774bad8ca62eae29689219242254c4764ba9867e2e9e4778ba5922a224a5d1c8cd174325ec4744b9f871e1e625cec33f1737194c5cccb2511212e563ee8b94972f18e4391866e972b270c5c9c7190f992e2e3188b8a97231b644db4b8f8cde2e365a68964971700bc0168653165a1e1a5c4c96912d6253a5c3c5930f652e1622f866e970718c43294b8191a22dfe4a9896c96fb0fbc2064b7b92c6218a5bcc39f1133200c44c4b77932226241fd83f901412dd618f8b73805a00ac19f4b5d96ba21b25b8cb6d10dd2dbe346879296db1ffc4694b6b8e221f525b4c7110f99231e4b188c696cf18e43be4b6588b619ba5b1c8d116c311ec4d34b5f8a2614b25aec7fd12da1e1a5adc78716572cac4464b59870a0d8a5abc55d16ab1a445a9c7dd0f252d464218879928a21e25a7c31f07760cea5a6c985124d2d2e21f8652969318c43284b478a261df25a2c5590a9d2d0e3328663098a1c0403d4b418cca198c2628450966b13b459a4b3f8c661b1c35d4b3d8c661b3c35c4b3b8c661b3c58686b9167325dc59bc98512652cd617e80a0966718cc3604b318e262b4a597c927130a219a596c91d165725ec4b34b2994a2038453f492d92a624b2584cb0900212c9e068852a964b1ff44904b238ff223a42954b218cce198434d8226963f206458ec0670fda203258dc7130ce12c663f480db162f1f9c0084b1581c62c4e00880670fce25cc4054b11902e25cc46f4b0f8db22c361e287b0961710fc5524b09811a1fac4ba8818960f20640464b058f5e2c0e3fd897c960325644c2896495ff04542a84afd847e1a1257dc0fb0a7d) (q (ReplayFast.packedGroup 6 0x14c429685a519ef145428b8b1299e302bc05681150279332e06c8a130e2e28fc1048a17123a23a40fe8a371996155c515834d19ea33be1d68cee9997082450b81fd0c66288c1a683ad19ea33c46658a3a99eb03441a84cf38c661b44220864e99e302cc0578cef14561f6c50f843f0a6214b42c685130c5617a45134cef86fa073c3c4896912de1fec3ff88ad10721054676c255025d2236319864f0a6214a43688cec8e2f247451b8633111a1c5a676c51510c533ae34887d70f291c5e32786c50d9e1b1c5218717147532e605980b10d8a1b1c65c4cd18d9e1ec2431c9cf1322028c06b80df16251c5e05980b1012602443eb87750ee21a443a440d983fa02c405680d914661c5c51f869510c51c5e06c8a33123a07f451b80b1015a1c5c668886299d318cc363864e99a318cc349864f0d8e28ea38bc0d9146624740fe8a370c6602c4056842d0c9a334451d823f04ee0da41c08387143e1e2450b8cbf086625a44b7820314461fec3ff890f129e20e438b4ce7839203740944ce587d20d9a38bca0f139e26440518069132a155c5158501039e1d6c3a986090c0e0c1c38b858d0a82034407f8129016a069c58447eb92ea1faa671c5010e2a1d4a66fc1cf082933760e68b1f963e0232668c1fd01b228cc05880ad0d26218e11f827a90070ae4159841481b328dc319886314761b1c389891d03fa02c4056864f111a28fc3c0896512d2200c3fd8927129e19c43aa822d03c20acc13b80d90702285a446ca1f087e1fb62ac8a2281b3092c474888d139e264405880ad01461e044b2896910061fec493894f0ce219bc3a98755045a1064254846d04ee0da466887ed0fd6203445e801100ce110c19180d90a2e0cf40bf852a99a30b644e788610465218e0fe8a370c66334466e878f147e1e044b28803124e337c50b82030e46092c4e780a30ce219bc50f845f0f961f3417281a9011a206c3f888630465338636086bb094e122266fca370702337631980b1015a09dc140822d0f1628fc3c089651006249c66b4cd9871e0a02668c66b016602c4049809119a21b146564cd581ba0cf2668c91d03fa28dc31980b1015a193c6688a3f19aa0da413b822d19b219c466dc927100625943c04cd98e4628da66bc7230ce1335651b863303fa287c21f8a2319a228fc3c3896f0ffe20e44b487fb121e259440189270e4619bc22d846d08de155c2ad8a2b141e073c303812d0bb2334e083855499a302c4056869d199f0e241404ccd86de0c7c1d7833a9997287c3638cbe9993202c0334cc787d21f32662c3c506de330e65a87b2960b2c144b44cc181c214aa65fc43f0c9d32f61ba8784962f1fa458b4cbb960a23aa65bccb712dd32e63ba8a3a996f2ebc2954cb5980e25f2659c7af1963319c4bc4caf878a1eca656c7490ee132ae18f8ca981c20cf2653c43f194b193c651cb05123d328621f8c9f8c9e32764908528928f0234398881f120e251a64dcb990ca1235e1f787d088af25cc46b43e3884e12dc22b43e187c601d41f04c9983ea0d6c1a84c97847e09fa64ac4c1097a1982649c73b04861a0a4d3c469134d32462618450991f119c34085550e761ce408e80a0991b15745684c8b8aba2a92644c4c308ad321e39d8772990b02bc0598a2b0aba18b2641c371190301240974c7f8f3e177456649338f6e25dc401893312b21ae42bb877c98fb156c2a84c7b8e221f2a63cc6930ee931be1b7878498d32cb43c04c678ff231864b3878098ab08dc1b14c1f980a1e02468c95311a12da65b48688982f25b43c049a78e721a02469c6c50cc1225e4df86cf136d21ae16e84128c2f2e844b3440387221e5a1bfc3910f2900064e3886b000204844cb856118e504261168362800321ac4e3800102120dac4cd869b0d2a1a744db89bb134e270c626891d123e1fe43fd894d12fa2c3c4e587d913661c6428087590806307a084c369182d00064e3886b06d2267c60b878b0242265c0838991131200b401480270002261c0848bf516b220ac11687e9112e0dfc1258c5513860c3c12d886f0ffe234c4d38053028631844d986170a9d318660989c298ab1e2c0908997020e26444c480270fba014c0a18141031606bc0ed4c178242265c5bbc5610f3121ae4e3886b0242265c2b08c670f2d21ae4e3886b133e04844cb8107005a00ac2b08c6716ee26ac62a89b30fb2318460b4c5596ee26ac6348c55139531a65bb89ab18de1fe4466802f00521f5c63489c298df00bc016802b18dd31561e285a318a92dde0178029168a154422d84eb134e11ec46687f9111a2dd44d18b7706c13156016802b18a9319e090838b132d315e0168029172b0c3c130486b8242265c1c885610f2e1e640838001130e04245fa8b5910560fa411687e9109a21ac3eb89c31726315a4c7cb4d123521ae090805b131e00b40148b9513360974434886b0ff21fec48e88ad18b2270c3f1830f0bee104c0cd81d098b31a4434b8bd197a226ea60fc695172626ea5cac6950d3a26ec5ca87e297a331344db4bc7845a19d25e2c4f30c552ef611187fd8d32198a090c1070242271c3fe8375005a00ac014878512ce25bc3fc87ff111a20e41a1833f025e10043bd81cf178e26ca5b0c2230d321bbc33147fd96c204844e3837b133e041c017802b005200044c3878512ce25b44b787f90ffa1ffc47488d11072) (ReplayFast.packedGroup 6 0x153422d8d6e9b230fa41af4d6f9476364450d8d6f1b1e36026b7ca3b1b4628cc6c0871912fa25ac4958d6e9b470244049868d0f321e941ad87450d05366634686829b230fbc3e687110e3228cc346868306b61e626adc9790f5d345e3de8d17147e368c5dc8a270ff202cc057858d0c5a28ac6c88a3b143e17746ad4d91816602c46c84d179772289c3fc80b3015e366451d879d146e36ac3468a330e2636b468b4daf92a625426d6c7d90c5936ae3ce8a371b3228ec5dc8a270f261f6451585dd1a1d36a628084749b47368c3ce809101261d126d3c7810c2e14a26d1c7111772289c3fc80b3015e345c3ed862c9b331bf405980b10fae1a5c3ba4d17945632162ee87ca9773289c3fc806900da16346cc85f70c3632142ab855f147e288c2ea8a1f141e144c1bd8bb9145e368c68b4da584462e96347866491df23bc5d2833c9b4702cc058809101261e743e087450e921a2c3ba4d17816602c43d0879d0f82286c51b87711a2d3686046881912ea0c344068066977310fc5dc85289b3f1b1c685481b903602325c7cb8f0f0136766588d8e9b371a2c3304d99944e01a403685d10ab636642ac8a3e9b33283c51585dd183e36526cbc699142536562c6890f1aad364e39187ca9b231bf43b84913922a244a6c7c6c90f5d3636455840e96732ce435d4d8b97be1ee26c4c0af015a0e442b387fa9b0f1b143314d8587761eca582c7830db22c126b9cb4d12ed252e4c2894a8ff703ec0a247f98ff628fc3fc87809a7f1e1451f47f99a7e28ec6b98a430ff617642c680b30162259c3fc89790f961ebc38886c50ee2183c3f04d83960a1e0a69fc5d90f9e360c1f78a1a8ff735cc5218d3f0bb216342ac8d77141e36143cc87970c1e28ac3f1869d1426287c0248377039e180c486890f0ff21fec4bc88350f9e1ecc09683e9078a041c5fa8a169b0b34fc2ac8d73148617642c68093011e0e141c48a1714260f143d9897d0ff6247c3e587cf0e220fbc50d8d83147636143ee85830be9361605980b10f261a443b8869714661b146b28a2e9b07343c6c0c7a5146d35fe1e28d7d8c061ecc6bdcbdd121935e63f187929aef02bc05681151aeb0e2c0a14d739a7e024c04785bf0b8a17d26b8c7131adf18e43374d6d81a2359a6b5c12b020e15426b4c0af015a0da41bd8a0f022a156c0a14c7d822a31f26b3c42d0a7d35961048b489ac715842014d61986a28ca6afc6c50c9d35762948b4d11cd356e6a98d5998561e026abc1cf0c053556070833e9aa714043004d5192d624aa6a7c79d146d3536104833b17322d2a6a5c0e1196f32dc3c34d43815e02b41b483751a8534fe69f8d498bb21e8450d8d4787de1f3a6a2c0d10a5d350e5078115028535060348995022a046c0804d3f80da01a42eb85e90ba934f605780ad06d20dec0a18a0e9a770dec0e787850c0630ae61589689a730eb43d94d3784120d0a69ac30f04bd34ce1be87869a630344070834f142d34be18787549a5b10fc2944d2b8712325a694c389016202b464b4d2798d22d2a692c38f0f291fb648f87fb12fa1ebc2d187ec9a4718cc690cc690ca1202e033848908ae202a68fc369192d2c063be8b010f0d34763c08a3e9a3709143444d19848a1a1268bca3b1a2b1c54689c3ef0f99344651d8d0f8e2a1f2a48ec78512ce1fe448e86509a1b176446b4d0b8c661942684c7a10f3e286c5138cf187de2f3a677cb5b068523a61bd8786916732fc21f8baa9003200445940d9946e03643fc8833125223a451f8cf10c6607f46778a130412285c68180d10aba15845158a1f141e341e0e780491a0b0ddc0974d0383fa0d42678c8e9147e33c4680c385142d33f65818cd099e308241c48a1299df02c40568277050208b434e869514762c6c5194b039606247a667c3850699332e2808752997314043ad4c67816202b466748e998ce03623f8c58d0a811f9e3688717887a193a06cc0d91426082450b8ccb0706332c38b80d91426082448e81fd146e18cc3f88a230fce290c3678cf0911b28ac3ffc5a30f5d1f9e0fe891d01b2284c104820704021c5c66587f11446283c50b88e9146e18cc03489950ffe03441a38101016a1f9c5158a1f197e10fc36286c7111a28ec2c687e98fb61f1a3f3ccf3139e26440518cef087200443f387e91016019c2d2852b0a2632e2677c88d0b1e32e63cf8a268fff247438b80d9142607f410482070402332c3f88a23142e23a465c87ff145532e65078a370c66191405980b1015e02440478a1f197e10fc36286c7111a28ec2c687db0c560d4c65c87710a8e0f5435283fd0cf60d9a3ffca37123a1c5c51f80d9142607f4104820719961fc45118cf3141e0da450b89cf1322028c67e896912de1fec3ff88ad10720d4c1d68cef07aa035c06f8a1b039e019c207841510160fb412a87e9025a20ac08547f1941e284c51f851f0aae287c5158cfd12d225bc3fd87ff115a243c41c87f099ff163421685408fe301241b48a17139e264405181cf025e04b406880b706a60eb42078415034a0c0c085882b105e1fa43f88823103603a4046817d09ea182267ec3690f0d33ee0e78cf987de103a665c0d91426082450b897903fa28dc6658a430d9e1ec41d6834c99e332fc50f4ccb81b2284c1008207123a23a451b89cf1322028c6658a0f0ab6157c50f8a23145610fc6798cf101a2))) (q (q (ReplayFast.packedGroup 6 0x12e014804a8a0f02ac283450581561412027c029009d039601580e4898302cc2604d298ac235da632c04718c9324601b8c9099131a54694446b806e322222ac04708d5014e01b845480830104029451181661442286c0b30a19143e059850e81ff00cc07f410180660402081c03302050c660588318863b02c418e41d9815e07620eec0af03b901460208050966b011c59a4451806e1142082c03302090c6e058831a83b702bc0ed4249808a0922229c03708a5116601b8458845700d41154229806a08a2113c035044d384e0198e129b7712dc6dd43e3806e0f8a723c69b0f3139160e7836d081d390e03c83e69c831c543e64b6788d21a224adc97b12b62d9a271c76d09c61dd271fc4250d0924e64a989389c7738ec3c24e31845a116c34249358676223e4b5888e903325ec49a480d9c6a1ca4046881912ea203471886d70daa019a71ec29305fd38ee4bc89668deb1bcc37a807a9c7311a42784817902e023271bc47d08fe10642234e358b5238ce1e687b29c631ec43d783cd0796169c0334e2f8bc21f3a716c0dd079a0cf2715c17d0679204e0338907102538a63bb864e9c4f1b143334e258d921ec2711c5931565388618082809c3f15743cb4e1d88b615326fdcdfb0ea5386e46987529c33169c3d74e178c622ada3f5c7eb002122fe4b188be9c2b034419e48bd92ea22f2709c0cb030a040a708c5930f5d383e3d282a092f325ec4bc87b09c1b17746c94e0b8a0a2c46588808c9c131b2455d4e078bb2153266dccdb0ce538162c68d8e9c071a6c3ca4e01875a1ec26ffc6d90f61252e36c8dfc924f252c4934495892a10aa6fec7551bf71ec46fccbdd1299317e362875a8e1b1c0462f470b8e1601e438648c392e6230a6fbc6510cae18d42214df5847e0d7a6f9c24506cd37c60dc81bd1689356e4be890f0b52356c3d94def94d22b5c5498ded861e2df26f5c12b0252073c5348049154937a61fd8b349bcf173c2e6807a9bcb17242e5807a9bc7163c6f0c5dd1a75377e03b807907bd37760de83fc9bb7140438986c90ea537663c18b8d0ce5375e1a8834d032204026eac3b515312d065a080370cc91306260850c994318c46504dd38d3a349264fc513193d37464ad877c9b9f10fc5514dcd842e198a5d1cba308f530be0228c2e9b9700cc01b853e9b93144c6964dc78d2e19a2618cc31067937162ac853c968f10fc5a3864f164a257a6dec2091b7a35926e1c1b90aa93706318863315cd36fe61d825c902f25cc40b4dbd97320cea6ddc4270931263e337898f0c9d36e601980370a8136de18f833a9b6b14a449086529b672e8c2944db18d9e1eba6d6c30f0eb5363636c8d8c91d725ac4754d8d887e32ec29449698ea625a44a6491f92d6247a41cc5d10f3e20e241ac96b106920e641c8a3f0ba21fe42c68d8d0b6a1574511854f1aee35045078a4300d601a46ca8a17070a0d3c6d5c7a707c936561e280e106da32bc4be896b11d6223c19e877b0a55363641c8a3f0ba21fe4034806d0b1a175c2ac8b450a9a046c52185591aee283c51581cf0122023c4e980931b1a36543cb87990fc61a74235802304920d7c3d383fc9b2b01a44ca89d301260e1407f8c650a7d3636048808f132a274c2338025048a1e9c50d83fd17e60ed41f7835f12f20da44bd8d8c9b1325f4467c96b119d20e641c8781148616344b3897b12f217445f987a71435360605980b10d8a1dc43ba87330d1628dc3678a2e9ab705dc3014cd388b6334a68bc31f075e3532688c6310db232fa656c6d90f5d31163d18a36977310fc298496992f6356a41cc79f0ba11f060e786088ba31fe405980af00d201b45dc87c10ba217543de862c8f831f0451f88390b8a28ac5dc8a270ff217742a7878112d225ac6ca8951822a283a495c0b301621c4439187710de228da3e0c92b107217145158bb9144e17743ce87c1146e344405980b10122024c6148cac92571ef441cc839145e2ee43fc80b3015e01a4036858d1486174c316895106d2345c51d86d90f5e25f44b5892b1b0228fc2a6879908b63114519869514260ddc1b58a0f1b12285a6c0c839145e2ee4034806d0ba61fe405980af0c5a254468b8a3b148616346a1c6d91965345e3ee8d69147d25463fc80b3177202bc034806d0ba618b45218839145e26544e9858d1a2e28fc3ee8b451476153436c845b0f5e25f44bf897912d6254c4bd891f1256254449c88ab188a28cc2338d4308a6286c29f83ef076a03243e6840d004a1c441878a130d2a35be11c86829a8728bc4ca89d300da119c229853f019200943d28a370c661c5459f86510eaa0a0c0fe830f03f608fc5094d17907228bc521858d0f06259c4bd89790f5e2fcc3678d81143520e65dc8d1700d201b42e985d514861fe42c68d6f147e20e46a18a169b471e0c4b38d9792f625e465748398b1a1fe46d18a3f016602bc3168a4313a6024c2a6854f020e1f7c6b4846b084a14fc50f80d101f6283c3c1896712de25ec48a897910721ebc09586c50092365c3304be1875a2f826d1ca3f016602bc3168a430a9a153c2338d43142e368c34587de9a8732bc4be896b12d2350c3c24da3948628fc05980b1012201ac4ca89d30fbe35a43c1896712f625e45f987af0f66286c36283ad0f4a1dbc3318711043a1f3401282a107d203341d54d6f816602bc31687dd168a) (ReplayFast.packedGroup 6 0x3b460618ecb1da23b4c76cc3730f06259c60c89749daf206c417810a9dab1ba403389429da33b44769ccf115893b466a385dd159a15643cb83ef12ea0ebc60c88ab1c8a0e2c5274ecf8092206c23e847f118e3b3620c84629d9733c45334ec999e22b3a763c5590f253afe51889f9163d3a5602481cf025935b66088c190ca635b419f40c39d2a351c2ec80c315b629a45618a7f0f3a178c2f28ad5063e2b641b98a29136627c4322878312ce25b460c8ec31b5e23440f98ad31d7e3aee75d8ad69d7f2b645528a29136627c428f87150f9a0fd440b87f7117623242318ec514a2012475f847b09fa111a762c55b049f04542a740c39a8e176474a85dd0bc2177c5338a7d159e2b343ce8ac906e628944f689af0c8a147c551878512ce25b44b78c191b5e23444968c0b01862b1c1278acb1d771bf43458ebb0cc5093e28087151d7d030e60c831f144a27b44d787230c72280c33788b5046208bc22d845d10361fbc06180bd0a9a0cfc2ad824f0256293a761c63f1d83146445a4ebf863e0dcc3ac875306160c1436588171176332471b83b904aa0cea0f9c92d063e18e445a851b0a323af4338872710361fbc14481ff03e53af6118822f16113aee0fe8ccc9d73364c5694eb799923ad62c88eb09d67045407f4eb189f61802757c6650cc23ab616882269d571bf43b54c95992a1432754ca731cfe2bd2753c30f08193a9627581b10be93a2e745853c9d4704541b04ea1876e3a7e102833a9d3b098412f81e104693a6e5678adb15ee30dc5764e99861e25ca74ac5590f261a3434b8d471d2a177474bcad71d222b4a74acacb1d272b1c748c7191a253a3e28d8519029a2c22746caef0a022aaa745c53901a2196419e83ad0f8d3a263008c750a513a1e21681fd0cc93a16070858f0a553a0e61a8aac9d031a5c3314e7f861e0dac2064e7d82a6039c41388409cf71a343404e79889a10aa73bc8b518c139d626f850c9ce70c143ac4e718ca22c1c3688b1c9cdf0fdc736c3f5163d39ae1b987849cd31a443ca4e678ace39961c587969cc7053c5894e618a0211f272fc0ab014e181a72ec69115a5289e513801d0032006c4794e5b863e22d272cc38b0f29395e116825e9cab0c7c5d08c19116a0cfc6db86350c6e038c06d83b7162e3324729c5a11ca311042944e4f8c0630842d08b1e9c9b0de41b78a5e92eb0ebc4ba4c7f98fe2b62725cad90b262b3227cc4ff09f22c7a6e8c37d0092098266bc2f705f607ea598c2430d11282e02380430aa1281e0e78604940718e466b49ff8e261ae24fdcdc113ef1b3c32749f38c66193a4f1c9e315de1b3c57049ef8a02012423e474789de17d404d81bb0e8e19e42a849eb806a00cc1a849e796622b52020c0ad0081278e36486d915bd277e29f81930a71276e08d836093af23cc2c9895c93a736143d786d9150127461dd86d9139b26144d8cc490f61265603b8164931b011c022868892d707dc4b549898716291a4c2c209169d25ee1a8834f059e08a24bac31f06d6082419d4973839e0ddc20a496b8586089a4b1c207169100964e2802492c326b44b0495f939a257a4aec9b512b925664e4895892a727044a949459352251249fc9a1127d24664cc8918922b26f448a49079372241a47cc99d11f123d64d288f491e726c447940a1932a0282472c99511c9236e4c988da914f009c453404180620102028c03100a10136052804c80970294025404f814a013a026c0390099012e01c804a809f00e402740a1931a028200ec01d0141006e00d80a0803300640504025940600924b0c9eb0049257e505802492bb27cc0124959940e00924a9c9ff004925164f38024927f277c012491993ae009248ac9fb0049241e4fb802491f3276c01248f593c60092479c9ef004923964e9802491b727440124097812e009204ac0950049011e0238024808b011401248a79312009204cc0990049010e021802480cf229c0334853914e214a046c90701190046483801091b3241c46d4811928a20423fac9450fe91fce4a287f28a3b258c28e484792c6211a3f7c9630fdd216e4b1885a905f258c417482792c6209a404c963101122e64ba893e916f25d446c487592ea21d242cc97510b120964ba882490e725cc439485f92e6217a415c973105521f64b5887c916b25ec6e8418192f60602450c97b11e9226e4bd889a90ab261442a4889930a23ca15fc8b5057d207e45a881e910f22d4450483b916a20ea424c9151091207648a881c910b245447c442392a6108a0f9c95303e51df64b0877c90fb25743be485592b21df2425c95f0ef9190e48c86428a3b239428e4423916e108a424c8b908450ca64438328908f2214194484591120ca215fc87d057d07ce42a81f2830321140c0481f9096060240ec849030120564238180811b207c0464811903a0232033c81500cd203e40780668feb204403340118fea00423f9c7f300211fbe3f780109c9318cc5a3498f8c62263a647c01d191d37a63c28ad89a970dd46a54dd98c623762673c36d19cd302631c8c089aef011c6f4431181520c420e8c0a703a1039e01580e681d300ac0744211805a0842106c02d0419084e0168212841f00b4107410b8076042a119c03d046508d601e823488c300fc2304463807e118a222c02f0889110e0178442888f00bc22345038156140a026c0290099)) (q (ReplayFast.packedGroup 6 0x3e663198a849f2f2a1c38c8a829f2b2a1438a8a869f27037c0974f9189c614327c7c79f15153e360e78a469f17116c23a4f89887e11ea7c3c63116953e1640b8b071dee3e147bd8cb69f0b037c06b8f83999210d43f54f818c6e18d43f54f1181863c443cf8ada9eff2b4c3918ad49efb0ebc1f7831f111622641d0839f0f9a1f3c0d182e309b63dbe3fb89090bcd3db656b871515a93c4618f80c31e223db453a8f6f14ba0dc41f78f3a9ef7145428b87ea817f02fc0854f799126302c5d7889111a22c940708049087e3d7464185ff08fd3dde73d846716813dd657b8b9315d90a7e0fc829e9edf29d41b58a750ada3dbc7758af89ee717647b8c561049d3dbe5208a090f0a259c60c83ef083f107c6664f6d8f3e030a7b5c0e301b633244078b17101208bc026825c9e770ebc79d4f6994d60dd452285d9022a155422d8a63087e1e044b3896d18222e8446884750bf214a42988777066e2d2a7b3cf65048a15542f88f349ecb09142348f349ec710fc2964f61814a02a41304f5d887e14a43bb8b4a9eab0b7417382589dcb0b8c58f46438f0a259c5d08f54883f1e143e785df0bc21f344b38c191e72226c5d081ff005a0c7c7ae889b174208140ff8209005a0c7c2d08ef71dca204c58388b50e561cbc1718643083e0e7c19c852c9ebb3d4c7ae85150a523d7e20f88b49ebb1fcc3f788431036054c7adc2e3074d3d663c28967174232dc2988edf088233227abc817160e332477b84410a613d5640b881b160e332477b84350fde3d4e28b80db196d10d628a84350a513d46602889c8a4b082447588cf180a1e145028a3d15c604542aa845b155e14942948f4f885a199a292c02d1dca149427d84749e9b2f343004f4b9e7e0a327a4cd29141d3d1e21f865696a3054c5a8828c9e8b26e437b86fd13821c544e24f4395c21c5456f4f419906251279fc5151e7b18fc43e4f3b81c23914612833c9e730c7c1dc8f3781c60cf2788c0c31e221e7c78e4f35803a00640224f33867a05bc1d04f318092097a797c6bb094e1b0278ecf1d15f13ab6332866103ea3ab278ecf1d14e93cb641f8875051a0e9405c81529e5721d45834f298dde3c8a793c6fb0ccd3c96024847e9e471a2c3314f2188ce1a2278ec3731482282478e4f1f8db613fc3a94e718c661cac7384f1d9a8e17842ef8f1b8f063bfe4b389711832226c400831f07de0ebc77f4f1984122d6c6db4f178412195a78ac5d91a8d3c46061879f158229d42ac8ec71e222b9434b868d1e272bdc7488aec9e231e5c1f78975075e30644558e4507162972787caf70e322bb2786c16f1e0b0b8c5ff4eff867a0e842068e45081e02e40b6830301ce209c40d4edb86d20dc43cb8561149939f638a8d2e9cdb02e473e40c381860ede76d8a7e8187030c1db8adb14d23bfc56c837316b62ad45348ac306e6144c7828e6d196e2b0c2f285e3156a29a41b9851301b63c32781c5e50bc63b0c7814f0d945226cc4f8831f0f0a259c5d088b50a52107c72e8f038c821fac7818b069cdb2ad45618a691e0a3bd41b98a29136627c418f8f0d067a0ee47364f0d956a2b0c5348f051dea0dcc51489b313e2038c736c5130f0a259c5d088a10a5215f42bd87cf0f96053425184d51cd93c165348ef5145226cc4f885970b362c7478685e30bca1e747824f0d945227c43e787cb0f3a0fdc1fa8ad50e522c1a785c5971ca13c2639986809dff030c1db8ab51586144c5348adb063e3bf477f8ad11dd629440708f091116224c42a8baf181614b4216879d15aa18e4569868d0f2619943308c8b0dfa0b440248ad7044e04ac38a81f5020e33943e64f09863e3c1e1d7833c9e0b2c1c56a8f0387ea3c0639587cc9dff29a418f8975111621543198e5c9dfb0da41b887970ac2294277dc68d0d2e3be6569871915ad3bce25486089ddf10942aa43b7863e030c76583b706e6351c2ee85e10bbe2acc4d789ed144a2b3c3c28967174230647778b0710363bcc45a8ef51dee14a4295841f01b61fbc0f38ccc9def16942d08b1c9deb0dcc750c31f1d413bce55989ed135e145428b87ef03fe3332778c4fb15452ea619f8b9d8eee149432943b79d920c7c6a385dd0bc2177c55989af13da28945668b9d1dde2c1c40d8817117a20bc7758a4f06e2038477883b71752330410288ed11e2234444a833d077233245518049087613ec23f43b781c20dc418f85fb0b4a168466483b7040a0d0c445889310aa2ebc605852d1906107c2224ef18bc2177428a851713da26bc3f581ff063e0dc4070833f1126302c5518049021604aa777c3f50f9a3bb63958ee78f3a2b22772c1ff040a33da72ac8d1106d2e762ee831f04122e7472a8ba91dd939565ce85dd0bf63bb41048a2513da26bc1b880e11caa20cc7724b9d8bba0c7c5ce8ee71ddb293c775c5611cc93b9e104837101c20cfc4498baf1b9e14c25cec777041217ec29185211dce293c2b0879706d22e72774cb99067d3b9e1048371067e224c6058ee599062a8a771c8eb0a512ea61b880e117523302770c68d0cc93b7e28a8517162d3b762d08eb09da3354c52c4d6d8a26163c69640c381863b4456d8a6915a229fc6b68ed915b135b62ac87971d8e35b472ec79d15a935b61b48559063e29a410486331ada22ac1cb83ef075e1f346f787231cb93b467688edb99e229f2769c51b0fdd) (ReplayFast.packedGroup 6 0x351a7d4c3b714be3ea41bb8ff3148e2a247b9c3ef1ee61f3a7f9cfa906f2297a7d4ca7f1f522a241f78ff3130620043e785d91ee2291c7fbc3b5039e103a7f9c3ef1fe61f3a7faca170032007400d893e9fe729fc2d187b3077e0ef43d783ef0f9a29fc2ef85e1142a27744cf8ff5160e2c7436a8ff29feb1cac7f9c7a315093ea653f85a31d971e144b38bdd17e500260048fa91d953f4e5ee8d849f530dac7d44e238b46388a7d4c0091f523b2e7658a689f53002418f80c307763f4c56183ef1f52222c44a889913060e843e785711b093ea61f78ff31f522ad44c28ad10f9a3bec7634fa99f522b0a7f9cac315b23fc665a83bb063e36143c28fe192ce226c1d085710f9d3ea618f83bb0b3236147d4897c9fa7002406183ef179e26bc5128fd30f0a2b345e78a2513da26bc7998eeb1fc2293a7f3cab90e322af20d2c1a5033a04b26f4c1a11ed100266f4856d0186002453483ef06d62ffe51489b313e20c7c1dd8fe715b23fbc4be8977111e226419e83a10f9a1f3c600816f01723eb40d18bfe9fdf0c7c1dd8d850f6212cc5bc8fe902e605f41d08fed867a3fae447889c9fd316bc3fa88fe9fcf32d41dd8a2913660c7c6c287b11dca3f960be8fd996b60cf2772c4b30b5e24047348066801337a42b680c307de00245328ee51fb21f3a7f1c01b11f13f661b48fd917aa29ca7ecc3751f773f245224ee58f9e3ccc4ec8a11063e0eec2f085df1dca25f44bb888f11320cf41d0839f0f9a02e47824ee58bbe17842ec8f3313b2266c508831f077636143d8858d0b4e17e4772878514e615646e285390a9a0344216845b067a298c44888d108e93b9618f89671832226c6db839f0f9a0aec772400986d6002276dc0b901cd21e600d89588a3b3f2452d40099db615b418f83bb1e663eec618897d12ee223c44c8b731b6e3a8419e898507420e7c3e687cf03fe02e417185e102a62104421882710f2039c14687230d6a21f428e80091fba28b45188c338d1a3b1a618c7cf1b0a17ec2ec858d063e0eec6198fd9014a3b146e28b45141a03440838c3102593f666c285fb0bc217641dd87b116f2169c799831f1fb21fd4002803b0072210c762815313aa0e84096883511393cce18f83bb1e653eee2b6831f07763eec4be8977106a223c44c8b731b6e3a8419e83a1073e1f343e781ff01720b8c2f081531082210c413882f10f2039c085828d0d6a21f428e80091fba029c052812c9f7715b46c2858d1f761f3c6c283bb0bb217ec7f18c3398663b144cb4fe39fa63f647eac78514093b6e7ea8edb1fc53cce71a897d12ee223c44c8f329fc727a451089ab0ada0c7c7eb8fdf1fc33f743e74fdf9c6a31247164fdd8bbe178418f83bb1fb225f44bb888f11320cf41d0839f0f9a3f6e06a8f049fb3177c2f083bb1b0a1ec42d38b79163a204c58389410f9a0c7c1dd872b05c61c841cf86e7113a223c4c24b79863e2de27ebcbc11f853f5651089ab0ada2afc1b987851fa70c7c1dd896717ba306444d8d851c6a0e843e785a70bc23da27e8c9811226180a758c5a71d613f3e58187b09f9b1c8c5754fcb89ea181a7e4c5d91d893f1e359828c9f8b03446e24121805600a4090812a9f873dc45264fc18f0a28f27dfc11502813ef65e686049f770c7c1dd8a3d14420294055878512ce25b460c88d1067a03442a0842d1f7311fc50e4fb79126302c0954fb580922aba7d9cdb71d423ec60ff8b129f5f113429c4f69863e3a8419e87f501723bf642181529cd32d6c77a4de981860fbc7b48a691bd239a477e87cf063e0eec0d183a1113a3ea6447833d01c23bac5284e699bd229a47d48faf06d21f34390872f15ae39a45694faf8f9a3eb618f83bb0e421cbc1718ad715a60e7c348889d110e223c4c18db7130a1ec40fe8d8715a13ea66f48a69145226cc4f8856d1dfa3ea27d5c31f12fa25dc447887d11320e841cf81f10d6a0a34030820502a6036c1a04fa998023e7e18f83bb1022205c4218f9f1b0a1ec42d585ad19922de675082b116f2222a7cfc31f12fa25dc44788991f4e0e826f4ca69063e0eec56c83731bd2259c5ee889b0f620e7c3e686af1f3b1e8c56a4f69863e0eec2d18d8512ee22641d0839f0f9a1f3c1718f690b4636144bb87cf0bbe17843e683bb063e22641cf82e307422604489897d111e23ac2b68beb1f423e7450889d910222c1c421815301c60d0429581e31ef53e764758fa10f9e177c2f085d90f9a0b8c447856d063e3e741b88f71141a27547cf4fa581c60d027cfc811160e210c7d24f9d91d63e843e785e10bb21f34171888f063e36dc79c8ea1067a07fc0708f711f393da62ef85e10b4636144be8c05111e23ac2b6831f07763e7c50889d914e6205c583878510ae20fc7d081531ed2018407186450682078c1074f9f8ada3e7a7d3c31f1e720cf406d81529f3f168c6c2897d111e23ac18f83bb17d63e7c1b98a05147a2c1c41f8fa11f4b054c07183410a563e8e0ff8f7a9f43145c06d852a9f3f168c6c2897d11d62fac4c08913180a223c18f83bb0f0a36dc79c8ea1067a281451e81ff01b63e0a7ceca0d13aa3e0a7cdc373063e0eec4b3896517ba306444d8d850f623bd46db8f39067a12cc0ff80db0a46332440787ef10aa20f4439863f02a63e3e14683a49f073c447a6c5df1e993c4640b8f83160d030e0618f111f1d)))) (q (q (q (ReplayFast.packedGroup 6 0x260c4008ff6a03f0c2c3708754a03b00ac0168340a03702a43ac5011a0222d1280ac721051a21ec40987a3146913e605584f89eef0e940ff828c9ee71a343cc4f3b8dc61b9458e4eff9a8e17647648f7114893b261b68f3a96a32d4453a8d470bba3bfa5a8c00500123b245a88ac107de0dac79d8f7314b93cb61c58b769e3b1404781c7190ea530ae0248f0296a30c7c3eb8b51202a0fbc1d7836b061e103445688ab111e226c19e8db71d420e843e787cd180205bc0ff81a30bba1c8438a89ed144a3cb45834b5198562d426bac1150ac235d25a8c56d063e3c746a385e107de0ebc1b5830f0f9a10343908715115a22ac447889b1d420cf46db83a1073e02e40b781ff16a13c767b98a5898570dc4615837107de1f3438887191e3a223c1d78f3b12ea36dc55c8ab703fa1a347bb4f1d915a107a781cf2508fa10c42314c2b98562af2764cf031e3a3b2280cc37119aa3a8458e501787de39fe1d78e7e9e3b3c741f787cf0bb21774782501599e22b2a78ec0091e3a00127edc1c5163d3c761b887d707de0c7c3e787cd180217742f089ed144a2b2c1d7841f1e3a1c844568811111e210c66a833d01aa054a781c3ef0f3e1f3c2ec8f030f9e178460087cd148228242b6831f06e20ebc20f8f1d115a22ac447889b19aa0cf47ed839ea02715645a2854d2023046c2ac8dc50a723d4c07f84250b1601dc3d1900f89ca1262002c009000a1eac3f0500d8dde1982805c82701cd3aee22d8c7c9cbb1a2c37e86628d972bc43198ae2883f0fbc0f9c3af1c890016002841f15b629a46a385d903e63b1452843b789fa1b2c3a941f38f3e2b0c2f285e315b20dcc51489b313e20edc569878312ce25b40f98e5c876f2b641b98a29136627c465e80c312ce304460c8cd50f3a2b541f787cd076e1c5475d8ad0a013012423d5007836e033a1dbc729076d40164088850a007181c2558602a003091c3444ffb885a3c927f9c1070255107e20f8d469eb709041af4f53830a032c07f441f883e31fc57c4f1d863e0ebc72283a1113622aa20fc0050a3e3c742ee841f1dff1e7c533441f883e0dd43c285df0bc21774002851f0f3e27b45128efe9d9b012423e8ecd08fd398601f80391cc2279220fc0050bb23eec20f8ec5141938ae18f8e2a9e0b3b145274f039d8a297220fc5d9083e3b144ea441f86e639ac2ef85e10a3e3bfa1dbc2091ce100160028adb15b2351c55a8a69145226cc4f8831f083e2b0c2f185e5076e030c7358f0312ce165c2b8889b163a39545838f5b0f993c0e2898a6906e628a44d989f1063e39ac7a98967116a3c0c72e441f94d20dcc55a8a2913e215b41db8e6b12ce306444d83ef0f9a30041d780bf863e0cf41d0839f01b6068c7824005800a351c2ee89ed144a299c5598acd07de107a002c0bf000a351a715c3b91c550016002879f14e93e9e6028f1b9c9a1e12002c5df0bc200141b88fa7144227a478d8abe9f6b12cc58e4fa786e230ae1f78f3a800b177c2f0800518553e8e43a828c800b17e42ec8fa71cd600144b680a5141a234408a85551f0b116c23e8a1c800b16842d285e10ada0c7c1b980c31cd6259c60c889b16ea332441e83ef083e00140a98525875e0e8220fc3731cd6259c60c841e817f149405f8d469f0707fc19f40bf863e02fc5398a651e0f0dd465e80e112ce306478340bf8bbe17841b880bf144227a455f8eff1979335618f83b919a902fe1b880e1102a02fc79dc31f1e75205605580a7014a18240978835121d02fe1fa80e106e2177c2f0831f1f0a271c5028e55017e23ac4478cc11f460cfa05fc5df0bc20fd47c28a05103620bc07083711f060ee40e58f39102a224c05f8c0b02513e0e2ec85e10bbe0fd47c289c7140a243c07083711f0620cc0708371023e3f240838fb502553f262b5854e9f070c7c5d08c191f423a8419f81ff1f053e160708371063e32f4061896712de2e8460c8c0b16ea0cfc0ff8f85007600e409545258a4a29cc5328d4713b2266c508831f0bc2177c1f787cd1c9a0ebc7a9878512ce2e8460c889b199a3ce41cf81e3055a0b8c7884e6992da24b433a45259a8e17842ef8525185728844f48abf06e63c6a292c00907de149405580a7147a18246158e6a8a4b39a4447852506d63ce2292ce69180a39ac52d8af9111e176418f83af06d625d43f28db7067a2b8c0fe86fd0a4939a673483b71f4f1e7c57c4e69915a22742ef85e10ada0c7c1d7836b081a103c1d083030bfa39a45028b07107e054c7d38ba71f4139a62b68f531cd6054c4b6884311a2204401f803908fa27921dbc3730f0a2cac79c40c386e639a2004c00901860eda7d4c3bd0f620ac41cf4e738e4239ca72ac3f707ea2c1a061c00901863ea453d8fc914fe3fcc6a3858d0bb217ec2fc8559168a37142a687970a72041c068845b06d204cc2168a4714f204a472a84749fe73ea453d8a7f1fe6291c5f9898310023fea7ffc6e512c53fee2ac879706d23fe61f78ff69fe73ea47338a7a9f93002454480c314fe3f246a38a5f06fa1e144b68bf112ce226c5ee856d142a27744cf85e10bbe3fe42d385a91ff61f347f98b07107e2c741de87b105623ff61cf83a3064e054a7f9c37d1fe53fee50a89dd133e0fd45838b1d077a1ec415b82bb1ba229e27fcca5f06fa3b2a7f9c2dd05ce097c0248a789f93291c7d48a7b1f92) (ReplayFast.packedGroup 6 0x37a451e8a05138e17dc7f78f6911523aa27b4c3bb063e22641d0905f1802068c7cf4ee58db21d4a6f4c3bb063e0dcc3c1896712da2f7460c889b1b5e36143d89037203a0cec82f8e2b0dbe1b240ff8de9073e0e843e68fe103463da480a8a249bd338ac18f83bb203a1f2480d8cc91bd221cc2b88f8e81870eec18f85f715ea28044e18a3906e63c6473580c312ce2f7460c889b1b0a1ec471584b3102625043738ee51f370e7c35787cc9dcb259c5ee8d8507761ec42598c1906e638ac1fb83f51cde178c7cd8ee49b130dc46c4442f885e206a808cabf1eef3ddc6c4c55f14b510be51e8a05138e0eec2b28aaf14b6035480c87ef0dbe13f421787b11b123c927d1c59d0b3e39ba745c8890af530c6443898288f32dc423c4131801240cc6188a7514e2351c2ae813098e714b40f8cbaf0ef904c62ec87d913b2284418f879f07de0ebc6398a670bc617940988a650a263a2c4458c1911322154455839f20be1f340f8840d160e1c541868fa29d170ebc18f833d01c23bac5224ca986da32a2618d033063e00246a38e8b1412290457b83ef075e0dac6184e8b8aba42143cf836b1d163cae60c88ab209504c63ec85c520aa2d1479581310c513cae3ec85c520aa2d1431480c9031603fa745c7d9063e421c7458f2b20220ebc4ba8f771dd6294a795c31f075e0cf406890549d1717942f18ea10fb20c7c5b78e8b2112144c1f783af205e36dc45688ab03fe21f444d839f20be1f3435a8719051a27e45188f2aa1133a4455c4e8b863e1f647458ec6a10f3fb41f78b6f17262b1a842c55d06d60ebc1f78a3914020c7c3cf8acb0bc61794842888b18322264455839f07421f34206857905c60c2442a8b070d6a07c47d150858fb21e4c1b583af063e25d45708e8b157a3ddc7758a58a107371429f85c321031094229507f8b6a14f27b1c0e11ec541f63198d4ca0f71c8c3e650798c5218bc270850e9d1717147454d9f8412367a83bc3711aa941d65d3852ca0e71f2c687871915cd40ce8198a7514e20fbc3e687150f3a29ba838c5ef0bda3cd2819c36b063e40ca618cc31205d41be5838e5517f141b6592884aa0d700842295069823603fa833c039007a27d4104825ca0cb038464150638aae14f280dc0ab203541862ab9056a0bf0fd45fc47098e0e1c2282ec43f19d1416e7b08209145941660c5862ea09f1bdc01a80370ccd1fe63fc904ea0af00cc01b89ad0b8a150a3fcc0af01661fe431750558b8a14f2829c94d0ea5413e05780b30c59412603388e29f4b0c7c1dc8fa496332c6466450339a8e41248278a05147a0fbc819505190222c1c48285e70a262c7421d85970a51413e3c18971209b2004825c3ef205d41261b5831f15ea28044e18a3907de0ebc3c189671832226c7508ccd067a0e841cf8c010f9a07fc0d180b902de0b8c0468811160e1fac43d8843051a3b0c0a950339d520ebc618c8ad1156223c44d8ea11b6e0e84618839ea05f0ebc753501192ea2ada7f6c97515893aa61d78ea880130e5c0028a5f14fe3fb481980091a8e17642ee8a7d20222fcc4c18801208a40ba808c58d0b4629ec2ac8dc5168a14e42a680c92022044c07c813302ca411c2c584e518c9411e3488798a08b0ddc7fc50438b4e1b7c3d750418b5240fe1df87b29fb714046a98eb10c0e16a47ed503d888e22fc40740099fda002481dc7ab0fc540e64878d5b1d62332281bc3bd206b1b843d850339fda1eac3f08008a0630b74173825ea05f3dc4523502d864e0e82815c68d0cc540a61bb81cf08253fb60028fed15152f1e22d8bc6a04f18f41178670a04b14e4811c427096e114a802c8bd163a081c6fb4fed94fe351c3cf85dd14f92026404880e9fa7073c0734fc78c02067c3044fbb83fa3d3a7d6c5130a5137be0e6817d0c052ffe2ad853c902b0b6c12f4005863e0024002881513e226cc5148a691bde2b6c1dd8fc707de0dac5ff8ab50f9e30043e68fad1f763f4c4be89771306223c44c88011e720e8420781a31faf40140e84fd394520dac1dd89f11b0a1ec42cc86c51efa25d45a78ad103fa3a025ffc36b07de0eec18f851f1a8e17645ff85590a9a3ccc22d8d8512fa260c44788cf10020cf45a7840d01a2095429f842d08f62a927e3c815001200146f787e29f770eec18f83711eee222c44a889913060e846c281a30b323e7a7d5c1f11f8d3cce18f858d0ae237141d080d11fd93bfe447833c9bd3204c43d83bb063e37a2736c6df0ea537be5348a2913e20c7c1cb87d715ae0fbc1d7836b1bde22b4455888f11363a846db83a1073e1f3c618cc010f9a07fc0d182e316a32c1c38a8fa2902b001440a8b5114ca0fbc77f4b51902a2d4400283ef179e299c3e785d91f7615642a6811f06da3fdc80888ab0b1a3f4a40acb51000a30c41f78bcf077620543e785d90bc2177c7eb85a31b0a1f347998e6d063e25dc44c839f05c60e844be888f203a02344088b0710f6210c7d585171ef6054c0ff8fa49faf20547eb4fc38bb23f0a7efc4510ccd20561dd831f0f9e20542d18f771fbb31246c2481586e2205418f8fdf179e26ac4f48fdc9eef0dc46544f339ee22752736cf711419205651085a301c220526f4cb4f1bd23dda618cb510776001418f851f1a8e17742f083ef20460dac7998c3112fa25dc4478899067a39b41d050238bba0dc461883712043)) (q (ReplayFast.packedGroup 6 0x43de65f8944a1eb082448e50f3838204f2878cedf10ae0832877cb6d116143b60248944a1d70e2c3cc50e98c6a18dc58b4f7984123de419f50e780e200c401a827d05020bb418d5075841210fc5a5833f0eee41d2477c8ef0a6143962b090e387261e5a870c30f04b1437e85288f8a1bb0f1418790db8e3237f286cc03300623efa86bc36d123143563bb852ca1a736bc65c50d18c561e2c31349b193620cf2867c145028206b40ed50cd98ea180a865c43f1289432607190c7888210e458950c58d8a1b6433389b8a18721544bb50c1822204f285fc1b103b51ee637283c70f71342e1058d0aa17b1bec37c807aa1770e4485cc0fb069d42de1d683529197232c23e50b587b60f7403d50b38a263a12858c97d0f6142be477852ca15b1d4c855cb890f050b7e16f81e9051542a61118662a14f0c3c3ac50a5878a0dac104909aa14718cc38a864f214334bc84fcc1112994016281900511c142761e481c90829426e48f888f2133194484bc77906754256312862f03620762836d06d0c9d424e11186fb0df20d341a8819100f52576515801b003225726c8c7cd045a3642844c3cb210b1b943d84d118c6e0c8445a48bd8db218c438c87cd117a19bc4948d5117ba253c3d883ff0ea922f638c87cd210a1f2c31886d9007e344426b9089129e253448f8d5117ba2d243278c4d187e1ebc3d88419095e05fc15c908d117a231423048bd895e08b40f08c0507d222f43f584430a2e1e0443e8a3d06622854848c38506bd423601f908ca1131c643e584d71a2200fc3e69085035218c436c901b0ea6205c3fb88df119242243278b2512fe1ebc25585f90a05422626b841908c1344638c87cb08b61c642ec90892036253c48f8c051a2228843c08a3d211f15642a650898e321b64847875521123134592897f0f9a0ffc3d8508f807e1c6431886d9129e253448f8bdd1692193c62687af0f621f3415c843d02fe4214846cb1d2099422e2ab8538a11300fc38c86310db21d4c3aa84fd08da193c592897f0f9a1ebc3d89085209a421e0bf82b51639421638c86d905ca0b6c61f89270ea941be1dd8599174f0cf45d3852aa09b135c825c1a9160d40ce11f838904f940be06a8323067940761e2836d111e247c1a1833b01ba03543bc83210ca2194c37186e508662c4a5fbc53d0a7e06545fb4b1b8c722c6a80cc01b003a010a80ac5e318b940462f68c649fdf0dcc78c4fe18e661a0a7dcc033006e150a7dbc5511f4f13ac6324fa597322e0a7cfc7650c5d3e6e2278d9a9f1f11ec4f24f77815602947dc4f698bc61f2a7a5c42508a13cfe4b38e6a9e67144c2be4ea181a23f624e8c5c50b6a2b3a098c0090262030c508899b13b229c41f78ea113a23ccc3c0855d14e53cf6754839e9e670eec18f8967180a2f746c290370f9e16ac2d68b1d1e7927464ec899b142217dc53285650ac629145398cbd12ce27443e74ea193b2266c50883bb063e3ccc79f8a730f9e417c3e68c010e2a1c645378a6d1d4225f44bb888f11320e7c1d081a310220234583884310f63aa45a783411f4a0da406d81530a2621f47c08f7314d53cfe79987cf1e7e3e9c4be4f3f8bb227644cd8a1107760c7c6c290370b5616b458e8f3d180a1e141ba824f14893cf644e83a120be30040d18b069657038465e8b2b06793cce4ec8a1107760c7c3e7905f0f9a300438a8a6f1d4225f44bb888f11320e7c1d081a310220234414887b1d522d3c1a080b902de3cae1b680e69d53078c156828c9d4327644cd8a111f1e1e8c5334b5199621ec2454c1e7041d030e09880090186351c5a883ef06d622a24e8c3bb063e2f7444d8d850f6240dc7c783a10dbe05cc7f448a993a23aa47508f2b1e6622a48254f339b0a16b481b85ab102621ec1dd87b10d92166418f88991ed20e7c82f800705193a8679589d11d413cae18f8f2b16e527464e883bb145a2e4c518868d209622b4455888f17ba2d3c3d881fd1b0d3a862fb8ea11d5341344c14ea1877636147f78f8f1e6627a26f4c0e102552de60b58dc5168a032476280fe96a3351c50089c314720fbc5a885690ac6296455e837116f12d4651c89c314022d441b58b7987760c7c5bc897d12ee223c44c8b4f067a3a841cf83a10f9a30040ff80db03460b8c40d808d0fde21ec7a54b7987760c7c6c287b10b5616b45bc8813163a25046f486e7130a222c44c839f07421f3460081a305c62c1a6f4c31f1b12223c79f833d01b63eca6c4c89d1f352d461b58abd1472270c50083bb063e17dc5a8897d12ee223c44c8b4f067a3a841cf83a10f9a30040ff80d10172068c171881b011a1fbc83f887b15960a342bc8f3c96a32af451c89c3077636147998fee800300ac014800116e63edc4cb442f8db21d6a061c1310012351c0618de916a23aa46c4842e9d5337a451e8a05138e0eec18f8ea91f1d10be6f483ef147a28144e383bb063e3ddc4be8977111e22647b48b4f067a0e8482f8c01157e07fc0d1842f160d3dde6f483ef147a28144e383bb063e17dc7f78f6911163dda754c97d111e155c8084b5186d60fbc0618de9147a28144e383bb063e3aa42f185e51f1e25f44bb888f11322d3c750839f20be1f340ff8b509f1f17942f18d85206e16742cf8b1d20dd3aa60618de9147a28144e383bb063e2b34754897d12ee223c7b4833d157e034483f4ea98186) (ReplayFast.packedGroup 6 0x301c45649d78026005c00a89eb1f7226d448c81cf221a25bc48989d712be449c6dc88f30b1a415e2ee860293af259c5ee80150026005c49f905713ae32ba886d0d70f11415e1e280731372005c00a801312ce2f7466887a312a53ee600a8013002e27ac49f851f00de00cc018878112ce2f742ad814502823ee40d6858d03b6415c873ccaf12bd435e1b48017002a004c4f5893f21ae439c4e4836921b3158486c5033806200d434a9032a1cf0da4019803521cd43ce019803107d20d748798410974b08fc6fa8ba504ed439e1b790c586a226826ffc3ad1bfd413e0ce819f0f9d2e96177831a90cf04542af8c1480e700dc01a8ba51392431403989c50dfa371a039c0150026005c5d289c910ce01cc1f490c5209e270448a87130f993b8617c824890cf00dc01a8ee080e71d2c862904f13822e944e48037002e00540098035122a1c4c03986690d8a219c886838921cd443611680170026005448a871311f20c3c3aa894f1aa2280a433c0150026005c8c7893f06be0d9c1b4838b0712041c48c88f9061e1d544a78835002e005400990ed10cd249e0e780e10251219e095812d01c2073c88f89b480e7431482789c1002e004c00a89150e262e944e4918f127e1a6c47c89a9061e0dac039824906be0d9c3c8838b0f1a2464024811d002e004c00a8919020e01bc0ec9121135a03840958833106e2e846d7875909e6249a039c0150026005c8c7893f06d60c3c4d487130e9601bc039809f0136143c433835f06ce1e441c5878d020e24640ec8049224226b4070812b106620dc5d08daf0eb2249e28089b5221a18ba433c0150026005c8c7893f06d60c3c1168927231a0e2c48c804904be219c5a68a02924f1c4c3ec89b50a02280c4938758a31b1e5c00a8013002e463c49f836b1dd644842ae8919135a26d402480e1039e097c6418c0b10dd431600a8013002e2e944e4918f127e257c8c98025231a431434d868d11f2437448a5193974a272401b80350d2e19928c8c30f078a37f28c7c033006a0e141a8518d806e00d43325189881a44463d8906197ba22aa7a2cdaf1a5d39f68308960974b00540098017006a39f401b9189137a199c36286650d1600945d288f9222219143c1896712da2f746d787b112be3d146974e7da31226f401a80370cca005c00a80130d16199c5d288f900660eb41a9893f1cfa254c82783c512bd39f600a8013002e1b1401291110f1225b46d78e7ca31708b41b35189974a1dfc01b80350cd646248c586c50d4e19a28c5c017002a004c5d288f922221e0c4b68daf23120094187912aa313005c00a8013174a23e48888037006600d433386c50dfa257c3c1896717ba1ec458683ad06a626828c3c24906cd44461b48373222146162c687aea3071c6433a512b8e321d525d2c0150026005c895893f06de2e928becbdd161944ae01980351c4f0e041a84ba5802e004c00a8ba5122a00cc01a878512ce25b44b28819125a389c1d68353127e0f141e083c3075e257c82789c10c7244ac012871322fa19c2895c6fd225545f600b8013002a24544e086391326009c337918122fa003c0f581e90d763cbc36088550d8a3324268912b08ae0094244857720e545f6125917d10c208ca8c0c2e50f9945f64c9802710ea2c7416f8f2e9c4f00dc01a8e2722f90b6617282d8a2ff07ac0f0833a85b30b64206517d8f0a25b44968daf12ce206460c8017002600545d289150496264c0188027006a45f40128e3b12be413c4e087130c7242b43aa86b90d7619c41808307061a07a4116823304ee2dec2508387070221dc4078919127e335416f4ba5806e00d45d2517d802e0054009912b0dfa38ec4af517b8996141a8bcc9a1006600d485b51778c1213342825113a2260d4a8bac431162545ce21f90d5197d45c6019803522df0f541a9516d887214a28b5c5990f6545a628985990a55459e18791658a021d6274fc3c11d3d458e1e0833b22c30acc206515f8b4636128aec55b0a7d456e2d18caea2b3202402551578ab6372a8aac85b041d454e26b866e9b2f365c4554f45806e00d47a251518b1a18a28a7c3c508193ec61028fb09e6f0f0c79b4c038f0a300c207514d8d2a1e628a5c58d1b7114ee01b80330aae14ea8a4c5e90aaa116c7c489a8a28f264c4c591458f9e30047b75143878a2caa8a0c5b50a8144fe1e280e10b4644ea89ec7a111e944ee19e888f227325f46574f7981c23de289bc715167d44d63948816888722ec402804d01c2110a899c4af0f5d44c605c8150a25f0f2c81a512d887a12ac23a512b806e00d434c8668a25304bc2398504a24f00dc01985bf0a8122963fa88a4a24b2e84289852d0c9622d282bc013002e00544b0856520ad448e4b091218ab2372a88fc017002a004c4b0856320ad44762d587aea23702fc7f451198836122288ac5132229445e22a8554a22b03848375113875a38ea888c9eb134138be1fb8e2ea21f0dd4595510d802e0054009858d0b7223cc289852a989f1c7c627510b809226a2884c41302ee1032883c96f122625b46d78759080e18227a2c9b91e8a199a882c71f17cd440e1dd8e3aa18b00dc01a90c4a203005c00a8013219543fe10583c1067543f600b8015002616342d18db912c1191e5ee86470f5d43ee293833e8c8f2e8445a86470a5143e63c28958923b0dcc10486331239))) (q (q (ReplayFast.packedGroup 6 0x26b42a780e1020e43cc41990ed025502867be8017002a004c47c843521ae0284397872d04a624fc22189c90716448448c89ad039e038487988331e81110e03989b9002e005400988f91efa0284397872d04a624fc1048631086a435c3bf878121ea0e544b3896d22ae30445d08c1917e226b45c18b1921e612c421c844313d6437a129c43500e626e44c9898b002e00540138013070a0e0c8b889591232257c3c081cf12ce25bc5ee891321fa34ec30487af0f721ecc2f084ad07922c7a050cbe5198e3df403989b9002e005400988f90c6219ac21a90d71326262c01380a1013e09241b38107022a246449381cf070a45c44ac895f0f0225b44b78971125a302c40086710cde1f343e5812d04624134129919d213a3cea050c66b234a3df403989b9002e005400988f90c6210d486b89931316009c05082d7222e246449381cf070a45c44ac895f0f0225b44b78971125a302c40086710cde1f343e5822d209a0d9c8ce81070dca1b8c0968b1d04a6427288bc0172227045488b4927802a004c00b893f00e626e447c863112320e5489089ad01c243cc4198929124e462c33850f380e626e41048c11183235945c18343067e0af41e191a89efb372c2b68017002a004c47c843521ae26947be89a1070a0e0c4ac89190f0225c44008f1907de344c67d840f0e5e070c8a34f7d934a435c03989b912ea30644b387891392005c00980151e3210d41c58919115615b44c9898b19f63df26e5d113134a372c78cc3af22f1372e00b8015002623e44799113134a467c03989b90c6210d486b8f1913420e146e58959056e1e044b8880116f9372e00b8015002623e4479911321e626948cf8073137210d486b89931316009c1c2838312b224643c0896712da25c46088ba111a220045c182011b9626b4289852d1b4e037c06b84b319922c5c4a2918f8092463a6e5cdcb134943ce4d2919f00e626e4318843521ae005c00a80130c9a3c644d0838523622564117878112da2fc48794f1980e626e400b8015002625d418f8f19111621544e48513224546c64d28073137218c421a90d7002e005400983850706256448c878112ca25c440091b112c2372e6e5855719f626d28d8c0731372264c4c580270a26110421c8855064e1fbc407859b029646be0e480df103d467e03989b9002e0054009843521ae467c4d0838512b2264c4c58d470bc6179468987230e5e254c583919d235b1e744af519f875e0c7c6de519d80e626e43c0896717ba304431890d71326009c71d89630c9e1ebc1e484af1639444e0098017002a10d486b8033006a46748cf89a1070a45c44ac911312bd467e00b8015002623e403989b9233e2e646b2519d8026005c00a88f3086a435c8ce893f233e224c60c8baf12ce1e244e4838b224224644d680e122d246aa8cec013002e005403989b922e2257c367919ca33f005c00a801311f210d486b807313720cac104919f0716448448c89ad01c20d0c1e291ab8f42257a8d4c0731372264c01384b1234f10e44f58cc8a33f435c8cf51a5802a026c08e9186a34717943e7519f80e626e400b801500262564318893f11f243d48cf895f0f421e744d289c123430fbc83d519f80e626e400b80150026261436788f5233b1e944a9519b823a0d9a8ccc3cd01ba0d0a879d0f31289465e2cc8da68fe31fc43d95195841241d43bc8b4aa3270fa483d50f39bb211bc12e50c589e60c043b74fb9886618d432949eb9316009c1918321162d10d600a8013002e27ac21a49d78602103221ac93f128a10d400b801500263ee44ac89d7135a435c03989b9006200d421f878912ce25c46088ba11832200458c899d04fa08fc1408915060218c465f8b4b0406082c8c680e1067226648798ea28213041c0844927802e00540098107022a249c48c4f6b839e04a2350cbcd0a0d10d60198035218a435c00b801500263ee44ac878912da23444b38c191742304403989b913ae26b44c580270d4227147b5899d0d2626a448a843f0c62193c5a582bb0406463406d80e101c6464c25684b3086a11fc58b88050095464e4c9898b004e2c746648807162e012c8c7c45d08f5463660c8ba11326262c013852d0a621dec76f84b31e6e33227b5c017002a004c58c8944888701cc4dc8439088208244c9898b004e03842218f6b056e098286fc073137208244c9898b004e0cfc74f80e11ed52c6603989b90412264c4c58027087e2d2c7ae8f170eee1de431b8635096614b479b8e9f16311a8686b8017002a004c7dc89590f1225b45f889671832304403989b90e96437c47c86a104120c3c6cf897504b2254c47a822d06be0fec1fc80a116cf1cf45b350df8e963ee4039869f00e200c401a8ba49f73005c00a80131f7226d486f895f227b1f6470f50df9f7226d400a8013002e27ac49f913d0fba437c012513d9f72387c4da50df80e626e400b8015002622f436c8b0f137a25f486cd03321bd368e2d18da29f730054009801713d624fc4eb89ad1f72257c86c8919231a0d841f48013002e0054764913ca31b073c07090d7002e00540098107025220d4456841f22793ee600a8013002e27ac49f89d7135a435c2d18caf12fa23ac86c89191b4744fc3bd8cc093af448400a8013002e27ac49f90d712b2275c29d858d0b8a368c4af4db987e62c7a4ebc017002600544eb8958980f) (ReplayFast.packedGroup 6 0x22844898441087e3ccc3e78f4d0c0206841748e0aa033144c580465f8f8e150432f83529fbb247c44790970ca53df6349893b847a1a0a38bc6e30e2d05de75886010c0613d40bb8b1e910f18cc36982850d7e0e8c443893a9ecf16d48314f65996a1ecc601c5fb18053d663e68c01209e0b745834f41805e00b432b4f3b80ce250c3734f358c92425a78cc783165a33a248cca0f0036007400c89189cfb07342d286029bcf064407f4de58e262a12009c0132169375e009907099f3004c80c470980261c22607c01321792fde009909296fb004c5fb4b4380263d92590c0131e692c660098f66812f004c04b409580260252021c013008502660098098808b004c0224a0b8026282a023c013008d2636009898c93d7004c6f3470d80261c324e2c0131bc91bd600986f49383004c6eb49bd8026303a4dcc013168526d60098b2080f7004c03d49a5898a114a4d0c4530a81266625b849693270b2c18d498b86de0cf24afc37b039e300a49fc18702c9245638886888a77004c29d48f9887e369a30bc4cd209514ee3888719131a245221ad0d3115d01ce3978670806f081c1008b12806b080c190833e8067185c296403181c22eaa013c3890d3a1e6a00bc69d16a500567ee8b4e802701cc4dc8017002a004c86b8435004e26641c58383070e256449f88f904121e244b38031138218cc87a86d30066455c4b04033982201cc4dc865313d62e7407191a9116900c60098017002a01cc4dc8435004e26641c1893f070e23e4104838b12b2435c3c48967183233343d288f4804f10d401889a1006a07240e1803322e2269478c853b21ae005c00a8013070a256403989b9070223e43c489711002259c60880371326262c01383ef18021f3420682dd0fee0c3c58389490e622c746798035039e26d40198017002a004c73e406f8b8a418a01ac435006226840199171134a3c6486b8017002a004c1c289590f1225c44008cf8806700c44d08033006a42dc037495391c201c60248f2522f611ea037c017002a004c4af84350062268486b838512b201cc4dc878912ce2f74668895300e201bc019803506a61e941f2453ba1ae005c00a8013086a00c44d0838512b201cc4dc878912ce2f7429d895f13531b944cec3c70f6114ee00b8015002610d401889a1070223e418490d7070a25643c48971100245c44d28f1916f900c60098017002a14ec86b8031180a43e40098017002a448a018c0310026005c00a853b12c2047c4ce91ac8063004c00b801500620ebc47a8013002a005c08f853b12c226748d5403180e626e44e0897d115a004c00b80150a76258408f899d12be0cac01b89bd086a435c0198031004a2c644ac83950f06259c4b78c11181633a44e28037137a08fc48788ad0026005c00a853b12c2435c0e78e4507d20d9c083812d135211cc8a586089633005c00a80132066447c47c8e99136900c60098017002a14ec4b0912112fa22b40098017002a14ec4b0811f065600dc4de843521ae00cc0188035072a08fc349827b060210540e789c5936a2c64831499d865600dc4de8435133a27144be8b0c938b10d401b89bd0656267486b8017002a004c60290f900e626e400b8015002643624cec0731372005c00a80130db21b3c4e289530e6626744d6c6931879267689083948a77038403989b921ae005c00a80130a7623cc60c8967135a23e47a08bab128914ee07080731372435c4c980270a76082479d88ed11e22c9444a833f06861de41e1899d00e6194c4dc4f3ba1ae038429d8f411e7614b25d5c43f175646527a0c073137208243bd833f11222c9483a89a89e7701cc88089b893d701cc4dc8993004e2e8460c833f06861dec1e1852d133b11048d3453ba1ae26744d6896712de302c29d49ad802e00540098435071244344ac453b81c201cc4dc8017002a004c5d08c1913d60cfc10190cb1742304403989b9002e0054009852d231a1ddc87b4037886a435c03989b9002e0054009803704960e241c3838112b2246449f878112ce25bc5d08c19181614ec4d680e111e627ac19f8013002e005421a8037070224fc1c48959070e246429d89ad00e626e486b824b0f02259c5d0896f1816306407088f313d63cdc8a18c110c62264c4c5802704063d6479d918d0c9d3cee03989b91326009c220843f163a1fd440388ff009e04bc0e791250b6127ae07080731372264c013877b0a5a110421f843913d62014664804f039204ba479c3c104160d0a29dc013002e005479d88f3086a00dc1c389190a7626d41c489592296378279dc53b136a005c00a8013086a00dc1c489590f02259c5ee8381127e449c4af90fd195d372e08e85f30a9d14ee00b8015002610d401b838912b21e044b38bdd070224fc29d8b19802e0054009858d0b8a439a4e4c10706cd249e2c68cae88870c24103825884a710fc80440a18e321d6201bc0370066005c00a80131b9602844da825322822582129c0731372005c00a8013086a435c6e580a1136a17a44338253070a25643c0896d11a2246447c844322164522221c0731372005c00a8013086a435c6e580a1136a17a44338253070a25643c0896f181625b4468896718223df48b8895f117a246447c86311326009c08389a9087e2d2c0248cbf1e4a0aec09586e30d42037c8244253802e004c00a891911f224fc1ca91210aba)) (q (ReplayFast.packedGroup 6 0x2fc440080d912a217441f887210e560b7451d8a3708260f9c0e78693141e284c08a8f5521fa34f22e8ca3f01b225440f68a2b0f0225c4400896f1226302c4b688d117e2273c051886b0f9e30042ec85e1011a220c127854f141e041c0e7812d143e104c20780490ba2393e15a831090d728fc3c0896717ba0fbc8eb8a1a81b307b45158a3f23ba1e044b7891312da2fc44e780a30122023c4c88093143e21ac50781150ab6288c06c917907d21f241f98e7d06c20d9c1b48383070e08b47fa8a1308860824727840704b145e621f81ed14561e044b38ba11822273c051899122f245cc298852d0b4a1ddc3e78c011696178415d8f56a2f310fc0f68a2b0f02259c60889cf015e02b40518091011e264404980d1027a0e0c1c38ff51426082406d914b1f7218dc3e78c010fde45e206cc86b141e28fc8ee87110f0225c4400896d17e20fc439082dd147603643498a1306f23d5420681fd04120eb450b8d2387060d32435ca3f143e07b451591dd0e221e044b8880112de244c605896d11a22fc40e7837b0ba228ec06c869314260124097812d016e44b47e58d2307e221aa7e5c5df1f9544b60f68a2b210f178476bc3f30f9d348e4e780a31dad17460f68a2b039e477438889cf0146264438f87210a02174430386090d1217843e4845b160e104c207912d210d036651f80b301621dbc1f386c5146e036469151e191d645a28efc6310ce147763e683ef23ba286a6d1c36d1b4547760f68a2b0122023c04987a7190a289a8ebc7a123ae290a8edc6cf0c66334432891d9875a07f41a651d783da28ac048808f01261e943d38a37144e47562c98db0a3a70244047806b00d20f941fe834d06be47460fa8228a39f0de43c151cd8dba3322495c71914761f5c49547f9885211521f3c1ed016602c43b9876f0de21f820f6c1ed14461fe450d83e7016602bc2ab8f150c4d35a60bc840e8ff31fe41f381ed144602cc057855717ca189a6a4cc8106211fe63fc8d491486024404780930e221e9c3d28a27146e1c543918729147628cc3ee8a3f239a352452183e703da288c05980af014626442ab8d690c4e17643c28e3b12ce0f241e38bdd0f5e1f3c2ce8b1d2215473605980b10d8a1b3c3b7868b145d472e2cf859d163938063628e008ff307b451185570ff11746116823f1426012469a43e783da288c2da85d083db07b42af83e6a33f0f24709c5ad0f65383e2d5843b0a510f9e8e58a3f1a92290c0f6851f016602bc0568091011e01ac03480931072467c3138a270bb2166428991cd0f9e0fa41f781150706286c09f83e71c26040c1d5801f1c1d47364a880af015a05140688cb6a39734a40f64da1860e36828e4c6e1061a1d528e3c68d0f2947161e386e11c75470e0708342a3831b843d882b50ea9442e4e780a307e20fcc5834d61843a0d4a622c3f118712e560248377172907b65078d49148602cc0578091011e024c41c81ed147e157488586270fba17642f48a3b144e16642898c45145e46fc50b8c630d1a3582469c42d11a546fe2cc80e1237b32bc8d8cc4722d131166a48a4322161f7451d8d8d143d07b650781ed145e0dec6a48a430122023c0498a1f087e1e244b38c1117422f748d88c45144e46d62cc8fac988b352452186cf188946c621f8cbf22e61ec43d786570c6a18dc2d582b910c507b60f68a1e9b57019c48441ed941e36ac8da808f0122024c8de81ed144e3524521878512de302c4b38bdd174217dc4e780a313221e9c3d18a1b146e2fcc1da83ef1a261cac39485ad1c761f3c36b91b120a107b66a48a430a2616643c28cb712ce25b44b280e117422f745f88a170a5245ac3d7842d087610c415e866710c607f41118a13009209740f681eb10a936ae1d68d4914860244047806b00d2024c8df878512ce2f748b58dab144d46f68de83ad237e1b146a48e3b148546fe1bd8a0ea37b46d43628d49148646ee048808f012638ec3c283b512ce286c5ee87af0b3246e63d38a26a36f0ed43d851b5941e0da41ba837d142e284c111834ca3670f1c20651b1834e067c094812d01a203840248a171426088c1a951ad899a136c3a94d499a921f6c51d879d0f4228dc68a8a1aa3571c845834afd8d1e2bf28d4c30f082946761fe8bf49a93467405980af1a9218aa8d3c7191465469631b820ca33f02cc05785e90c4d46762dc85d09a7b08247fa49519a7a0dec4a8518d8d8e3482636c35101922702595c37516560384636518b838a180a8bcc5e1103545c615b840ca2af0d9c1378360a2971e045968652a2931b3c3284b8d971a1e128a3c0af015a0da4086813ca2831b8c3d751278b3a1eba652c6d9194944962cc87aea24703242a85121a0c2103a88fcddb0b4625345ee8d8ea22f140421f8753213e193a886c5a3194d442e2ae87f8a2032cb465f50fd815e02b41c181429f070c847c150f98f3e289a87bc0fb0a7943ce3298779067d326e1048c9b12e943b634e83890f29439e36386b8a1bf200420650d986c63b841b050d783263244869c021020142d61a8834d032242d2865c34d217b0f441e9807aa16f0d441a686630cca064426290b585a601ea5fcc2db17f1424e34a8b9ea0eb1ebc3d986df077e3322838c5590a71412e263819500f53b4e28c8ed28307162c3d381ab03060592819c7390bda13c2705c5dd0f02259c4b78c851b4e) (ReplayFast.packedGroup 6 0x7c07f47b781b228bc36286fd111902be41c80d9145e02bc51f869b0d1a41c45198a2310c622b44a787b71426024c048808f1fea1fb40f68a2b0a023d244c88049106e2fc4468847d061e1d64336825e8f6f20e48388a1301b228bc04887b7070a34a4644821d049243641af8d4107d20d3c1d68ea690c702bc51f80d9145e1a6c3db80af147e0364517869b0d1a20e483889cf119e316c41a81ed1456288c5198a130a023d241c28d2900923c9421d8431191207f410e826104ba4364185822f020e218c0954c89938231b400f90d8939f20d451189919426024c048808f1fea07b45158f4901c2073c64140af983e02ba446c0ad148502be0f68a2b0a0202bc051c1ed1456024404780931a12290c36486df0dc228dc3d18a270bba07b45159105121e273c05189911ab6181c3e58b1d209e46aa057c94f03da28ac28087530eb60364517830f14261a3c8d340ad911a02bc4be8c051a7e02bc4be8835111a02b46448a230f560e1466c8a1303da28ac03580691e92287c0e78049025e04b4698810707ca0ea45fa488d83da28ac0568c891446168c3d7897d180a347466c87b794260ddc7a440ad8122023c0498ff5015a1edc1b68f488f6f024c048808f1fea0dbc51f40af9912288c0f6888c815b02b46448a2303da28ac2d18cba815b02b450d80930122023c7fa8c89144602bc0709169237102be8dd8f49147d02b68dd8a3f012602440478ff51912288c0f68a2b0b4602bc05683bb063e1edc4be888f067a03440708a0f0ac205141c98004a37732248dd8a229a03168c6c149b1877626c2644cd01191228fc1c48d01191228fc06c8a2f0ab2391a66cc0d9145e1a6c05880ad19b1451e2ec8bfa9913322450780930122023c8f28ff5197a3c0e8be89669913322468080d9145e47ac10b88e501de451c78151eb9912340405880ad23d603bc4728387046e09da8f5d1eb06d23c0e65a80930122023c8f28f02a3d702bc056855b028947a607d91e7871a0d428f2c0d9145e3404111878112ce2f748f1c7b123a70eb468fc381069932266448a3303da28ac68080d9145e01a4010844d107214e42a0855b143e1e0407f896d044636bc33286991e3a28ea644cd0123a6286c68f8c8899b3088c66c51d787761ec268fcd0101b228bc34780b1015a347c1da8e3aa3a734040f68a2b0122023c04987a7144e164c6598c89991228fa8cecdc501922d127fdc3930f31096615c82b504b134066808a3f1ff6286c3c08967231b2f748db4ffb83da28ac048808f01261e9c5138593196534062ac8d00977f08b45df4f03961a3fd2680c0d9145e284c6808f7314663c0c51d8fc58d2e1e62781c1ed1456287c6948a0f107214047e281ed145614044a78f029a0334a46804fc5919e3fec8384d019a02283c0f68a2b039e0da450f8a13009220e4586897d106a3f14097510d8c62443212ac25508fd229645283cea2f314c40688354a25b0f1485290b092572e84608892aa25308dc1af510b803e040a87ecc111832426216dc40f082a0b6c1885085803e07d44e0506b887e168c6524ef38c6e07843284e298c6646326f7c72f1a9f1f3417291de99db0ef48424be197c21e02633c02101fd24ae71485288fdb0dc47a440d983da28ac05980b123ba1c4406c8ced19120e2451987190c6224ac51d8a430d3a1dbc63386c503fa19443f6879899db0364694883923ba19140f68069142633b46e285591bde03fc1c28c271de628cc8238a3b0fc61c546a74ef3870a1c8c4958a370f4a474a6f7c83920e201b48354ced9446287c0f68a2b01b247746f78a331256290c2d18723146e1c6451d86311e920ddc38880b30162012421f8ca719da1b1423d87710ede116c3c581ed011e024c2a687a30be937be06c8f4906ee477438881ed1456287c024843f19da3c9423d850108b628ec69ec6910d0133b60f68a2b01b23d240e78091011e233446a8bdd107604bc09680e1020e475c8ce8a16962301241bb81cf061e1404303890f1222316c4678daf04c23c943268cb892a330641a143e78882369a06cc1ed145628fc06c8a330f0225bc4898967182218c41f38a0f039e34f43278951095e3bca4a8c1ed145628fc06c8a330f0225c440083e7141e0dec0e78967182234f45a4880312de302c8ee872f0e5a1c644e780a3132225442f087c9011a205c209840f11063324188817b19d925460f68a2b147e0364519878112e220041f38a0f06f6073c4b38c111a7a2d2440191dd0e5e1cb44e780a313222c444a88cc896230364519863103da28ac51f878112ce304469e864f07ce283c1bd896f1226302c8ee872f0e5a1c644e780a3225a2c440e786071bde44a269ec1ed145628fc06c8a330f0225bc48983e7141e073c1bd89711002477438c8a3b0e5e1cb43918711139e02cc05880a30d8a17443b887e10f5621ac374893d12a344b440b486b856e0af420a45d1896612b430443e7a3ba036451987230e3228fc08a85d112a20f9a2e8c11503da28ac51f80d914661e044b7891312ce30448ee872f0e5a18c405189910ab6287c5118d27197e45e415d87c9221639f476e8b1c87cf1e044b38c19182218c405780ad014602440478991012604fc0a190fd01a20e1c7fa88f31426082487a8b83068612c41e183c51da9036651f91dd0e2207b45158091011e024c3c0896d12e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6e13f827d05920c6a925c3811a114926924819323de0402924d2430202491e03d844f0a71490e03b818b248549161f28077031a0654921c50f0c4d49064e0810100ea08a2606c37d00921e24606812aa47f0df40248bcaa47b15948f7853ca47708741a85239844a42d433351358e5644d291bc5990afd1da63b4876305a948d66e290710322131403d4fb5878a22b44be914f081e2c3465782b71eb205e47da5151878a22b44be840f195e07048a85233881a309419d523187121e62917c381216948b61bd8a56a4570b141515229874e0e8c1928327077e0ef4589522797ba2e1a912c30f2051472e10a834c97df25d43188bee9f47259c5ee905f23963e8c911c71f1ed13e8e1fb90371f46205c83a51cba0be259c5ee90370f9e30042f28817160e472c83a52218b3e2c7a14dc29b0035487e1f48bce96b72d6c666521d848a08dc35347678ece18a290dc3f900350f661ec83d700f548662418b1ea2e318cc66886cf1671251e3e68c01128d458615e9170a0970ae48b0406980d2412a85ac0692169432e03490caa16f01a485b401380d2004a6ebc0691bad33e60348cf88e1301a43844c0f80d2303a5fbc06917ed2df60348b7c968701a45a14b1980d22c6200dc069003500660348018803b01a400e49eb80d227aa386c0690e1935de0348d76938b01a44e246f580d21bd2647c069191d26f603489bc937301a44dc405180d2014259ac069166901ee034807aa42f082c5a482bd067548564fe8a0113ea1bbc361521380d217042de807aa423063485c5201870603ec90051498c664522907c06900a209da906c3871d45482e1b6902e90f301a400e8878a41313ac2778d1aa40f1fac58e8321143548163678a42a40701a411190a90cca131485a44bf8c5218b425f850ea17b01a485e5201a1720d448ffc2cf23fb06541f251fb85a60b441aa51f99ff241848db51f796f6206a8fac825109d47ce2d18db09fc701a400e8fe299b301a41b1868519b21a0a6dfcdbf170547c622f84f508f947be03485c30b8e01ea47ac0690036006400e88f4905b209441651ed89ca10a424b51eb82360d9a8f2c21719ad4776287862a9c1732142c785130e32382a6f2c1b31bc940ce2348509206546ee3188cbea373062c0ec51ab8d922a128d3c68b0d05467621f8474a287062c313513f878e0c34206513189fa10f423a5115860209fa87cc57f0af6068c89850f586261dc2873c6331601428e08c8094a0df41845f9504d801229da802c8bd150d3eae1608318974701245d14f9b8aba15327bec43f131d3de612386829ed713ac06c4f498e462a1275fc8890f9e1f2c2bd82e909aa251a4fbc63313ed3af686187ae9d3f2a541048a609d1301d42eb4e3f95361b6454a4de5819a05926d4c43f1b513606034801919f135ae69f8ab89a8318c43274d3f95062b4c6d18a549a632a1c6f28a829a53388c55a859915852c5628a820316293476089854e9a17073c8668cc09a1308ec1af4cdd81c20db47b54cd983722cd2653c2fb016530ce08e854e816701a405940c38496030a617c3711ef12f0e36390a2947f144c51f4005865600124fdc6ab13f51d0e3698d0a8e831d0404f8742964302ac8024a438c62329a01bc02d006d28fe18f906e82630cac0984a3b807a3af251bc31f222928ce1bd9142945f0dcc87a4a2b93763afa511c63321cd287e1b6913e94370dac74f4a178dfe3e6a507c73b1ef9185e055861691cb00fc826483985623eaa14fc2f3053d1fe627287f88f6f01a400c801d003626320f6c1bb06cd0426539823f15d503660348c2e8167006c59040b18b46330a056c83b11e1028e663835e81270eb4068834e80d301a450f4091803e08744e0406b906a316c096810904b901a60358a3f00d21edc05880b301b228bc34b876f0e224772047ce3f08a101ae0f68a2b00d6290c3bf80ad00d21edc05980b10122023c04987e10ee236043888749190a1e8c513406983da28ac0348d09148501a60518a3f00d228cc51d871903da28ac048808f0126283c51b87a30f4a289c50d85dd11ad028e0f68a2b147614040358a43015a307c051406b83da3424515406981b228bc0348a17089a01ac0f68091011e024c41c868d0cc6288c3f1879d0f3e1d142fa868303ea46744724a2381b228bc6198a1783da28ac51d850100d2288c21681ed1456024404780931786290c5078a370f46285a5e1c1ed1456024404780930f3e285e51385dd0a26163c7444a13838e3372507c6c90159273e8208e6e815f17742c9860080db0cec1a1832301cd01a606c8a2f00d219843db806b80d601b4057870f146e28ec0f68a2b0122023c0498d0f0bba43e2446c56107221e62431c04906ee0982057c0d9145e1b1437b888c80d3036451780af14761a5c34c868b147e284c3db806906d20dcc1be8a17141e04544c8866703ea4362034c0af14761edc06c8a2f0d2e1a2c34c8a13012201a450b8667043a09244318991822a0e0c1b14863941e012451f81ed145620e40e7878112de302c096812f020e03441b3854107d215ac5e14069815e28ec3db80d9145e1a5c3458699065601a451f878712de302c50980d9145e01ac0498667044e008c0fa845510c604541b391470aa9218e51181ed141e15ac07080491ad501a641c80d9145e01ac03486670a721504113855b0fdb) (ReplayFast.packedGroup 6 0x14dc1f492bf259e257e2df85b50b1a0fa49008353075a257a997caf115f22b645578aeb15ea4a04996cdf91bb54cae64880b0a6532a3c0988a7a9eeb3dd43c089670f9a2f746988d8526194c9e5398af525122a22992c38306a14c8e0dc81b5019e0252990cbf315294c76261931d08b14c5e8a39316a4d70bf4935531f8fc6309a98bc0b10986420498b931d8a66153298dc4c308a531a663489f2a6331a246e0495f8f02259c5ee87b315b6257c52e53178162130c22c5315a17a0d4a058c7a301614bce57192f315f102c63d380b0a24737142ac9122a5032a745788af915ea4a04544531380122a647208a9a9b1341ec54b831f077636248eb53118e8a1eda987c4b7084e114297dc54f25f61532942ca9d15e22bd4544831f0d924a12986ca970e322a6a985c1150236010c2b584250a994c266f2858aa60f31942aa52db8aaa2da61ae8b68a5ab03d407983e105aa01ea956ca9f02622a2a877cec914b902c68a380b093df03c406743e398da0d8a058d2ad07fa027c6dd92d505de0bd417c82fd07c619741f4858b0f3e4b5c058853d089a113c6e28097019a05741b1807b06d20b541d683e117620e0c4f749978242265a4f7c42d1ece1554974845b21de1e244b688d125b627bc55852db9c764b6c982ca990d922a6a877caaf15b229cc57a8a5b00924894877847aa5b71e2471d897110021f342068d471eca1d3c56b52ad813a36ec96d40b187c64b541fe809f05f236ec2c592d7260a008406680b106c5149618f852481630da432e85550a9e1e44228845525de1a2c3478353072a219c9568009151e2a7c54e8a93078a02c2982c3fd013e36ec2c592d705de0bd417c82fd0cba10b404b8165084a061c1a986890c8a0fa42a6855506b20454028827716ea1a5c90ac55d1e0f4b447838131151e2a645468a971536447c5494f07950e2a0c53c8a7f150a447c53d4b758d4e1d2c5ba8a9f15822be452e8a8b063e3c1a5bad2bf0f0239344b3896d180a3064468892d1eee1f347a492151f6a2dd44d15215807e48545cb89f887c71e9c3cf83e29d3f3a7c53b52ff8aae4bfa955d2ab0b153d267a48a82a6071b3c71d53018be2007400c8a0aa5ff153c2a68d8125f7046c2328046a5db0e243cb52aba5ae14f21f1d2ab07fa451c1f152ab813a4bb21f1c3e325aa027c04d82fd05f236ec2c592d70a7a4bec9554f1993c6440c5438a811e322a12955d2d707d237142ab8147085a1a7c3548689084a011c066836324a20da497f92ab15154bfe4f192f70f9e4bf459292ff0c9e27cc3bc928515094bfe5718ad115020f147b252fd92fe46da48ec00915322a5454f8a9d14c229dc367891ca5f70f8c04d92d70a7a0bbc17e809f0aae4ba297ccaf30e462bb2974d2e90ee21e2c3f052f795322a5454e8f1915354ba625e850c87c71e9c1f181b513290f8e1f192e8a5af032c96b52f593c61ec2979caeb117a2bd24cac05308b200844ca52f1897a1162977c07700f20f9296ac7a725a94bae1e28a80a5ab4b54976801b05ea0364975865d03f54bb60de81b50b161e8c6dd52eb8f464b546dd809b0046007c229807702ca4ba68a3858aa5c3278c9708ae4a5cf1ec454a83bb15014b9648f9148a5c70a640fd52e195e61b1c57b52dfa0f62b7a96eca73153a030c54452db837a06d42c552d9952a2a5c45e8a9aa5af06140b252d5813a1e9c969c09f07f94b460048a9ea59f002454b907b1531482604f809d003e1e8c12281fb24120a8c03a81650b1613942748d1aa59b2b949668af697af0c7c5eb52cd99d22bca019c0330f01040e0a081430316040a965c6390ce14b265698a97150607cc52a52c3957618e455c521d8046114490e92c2a58f2e4c57b52c58046007c2c5816500ee1142961c1fb00f20a8a959d2b3156d4b066e0865313f62a141048a6ea57f2bc483d8aea9f9b3f3457852bd95be1c8c56e52bb8f022baa95cc38f069937066e08adf0c722b7295bc8bd15a54ad65798e2915c94ace2d18ad0a56318cc8a552af90022492956ca7f15162a245438a8514f6168c6ce52ab95f22bdc5798ae506de3c62954c4bd08a14a9e2558fe8a54b2bb42cc8ac6a54708241b5825ca5432e348ef41c5838a180c94fc1a702594a7611887278e4e19c294dc4bd098618ba58acb4b1f4214c458a85289d433a842a042c18ee21dac17582c10d320c6294cc69924054a5e1938854a52b04642aa52938d1e085c5a048d39b5e23443a988d308e94a462ad90f6a2b307340e79158a51f201c025515d81f64572946c68f0d05398e0a58e62a5170de475352898d924642850cd9f0d8e42824f7ca7514ba2bdc4f78adaa50f006412391eaa50b0eec8eb8c3107414a0e0689062a5030eec712527f91060b6a93ec53f13be03fa93dc23b06c9184e309860f0a7149e68f7853d248603fa93bc54b06cd49d60888364a4e7119c0235271878a103a937c4691aee0fe41fd87b6a4db1a2439c873b00353fce7f98366a4d70bbc3b852699cf219746365267a0960c241304f9383923e4a932c11b0aa9498e06b8036a4c31cfc39e8d80859b1dcc3b582cd0631497e42d880ea4bb1c343b750dfa1be260a92dc3811be949663649257861e37f292ac46708d200640235253831a0762928c38117a5493e1238b430aa9493605b810aa44f0ed47fb9227115545ee23d917b08fd)) (q (ReplayFast.packedGroup 6 0x3c4c08b8c910a6e485432e80b10d161a3c2c692e924260d4c16582c50b06153c2a6867d0cf211a417f9351131a04643db4f13822e1634137865d1e261a6464885370b6a480454e8ad914e62be45f98d4713062004822851ca40316d490053ab8a9a4ea622d8b96a403163490080090f022a7c4b38bdd258948062c6835306a20eb41b4878312ce25c45ee88010f662a7c56d920119f62972789cf1315d62bd438c93a79a262a72789c1170b1a09bc32e8c910d4e14dc78953a599621eca789ce270f02259c5ee92c51e262a7a9d1ce9115ed4ba6726878312ce2f7495692c58f660ed46578a769cd70ed41e28a7696631ecc3d78dd50d922fcc54d41178f3e045a175ce9d054701240e8411784de2cc43458699022e1e8c32e80b1085a4b149c582a300122a7454c8a8d14c22a7c5498a9714ee1c8c73587cb12ce25b42ec8bdd11a23b145248f250bf232ba151c26f0f462cc434593430f4609bc598868b0d3202c432e8117258a4e2c94887810d321a2c4b68971125a200499593a105462a5c5768a6d208a2952151c65d0e462e5c50187cb08b608b42ec854d0aaa499429a804326a207ec15182f7013e0bac97453a195a64684549532b95322bcc56a8a6f208a295a962c451258a17642f485f108aa4cac9cfc0091532364c54b532b80ee4e741c1856b25de154408d932aa73b3a8c64452c588a201dc98792c50b1637942aa836708aa027c124539b8e462e5c50187cb007e0b9426b81a91edd04ce1af813306cd4e661f78a8ca72f159487b539582f210529c9c5d927231f2c3e7938fa6821c8c90e538d89d611525c0c78117023c929c5c5e90aae4aac6dd84e50a994d5654b91d715054cbe3648754a4130eb40688352a3ef2a745788d1515e92cc608b87a304de02c459892090d4e092c21687df22ae045408d804303be4d5499b938b265e1e043e5896d11a224b47bb87cd268248740d48a03172e00f4172823309ae47da9c5cf670bd2155c9bfd1b90c514826987845100ee1a9c99b937f22ad2cc632e80b12716046c02192091b764c4466b8b310a96152495592c4a71749b458c8366a7134cdc3e553879532280c54b537f9bca4dfa9c2ca9b02622a1a9c1ca9902622a129c0c5d90b1503360668042a35746ac543537f97ca162a9becb6d12a94c5e4b68daf11a24c5c9be87150f9a1d4c3649344a6fb2ab45388f2514b14dee123937798f61a2208bc7a304de02746dd8161022e1a2c22a8bc8a69f2a7c54985a3151d4b561f78a9ca43b0fbc54b41178f4602746dd81610162455c08b416183764dda08bc26f01621e8c90e86a7013a113c04d87450cba0c7408b867d2335045e04d8d1b269e0a9c0b0811725aa033a9bcc1b30aa94dde0d9858aa43b02746dd809b0cba487404a81610be6162a9bacd0f15354dce07c923ca6e30e7c0d08152a6df1d6415b8752a6db293474c8a64a35346a4536536b874a0e84170828ca6d3481c583536781c200ca9b2ce5f14514d8e92f820ca6c300cc0be8da6a6bf0c3c5354b318f6e2cc44c6535d8192010a9adc5a315a54d5e55b9357158109be3d1826e9ea313c47a853539536361454352e782c2025267cd2e10f02259c6088bdd259a193c973426f99f202c49a9931b04dd4d6610f834c84df1a7c2168df504de0da42ec8d4725ed4d5e55e88bd15714d568ab838106be099c11b80450192389a95bcad1256e2b5a9a9ccf90d514d4610c81fb058a0d4a9a7cd1b13194d361dd83a4a69715440648a0aa6934b5c1a9528798f60bfa936c24706cd33e69a480b108a6014c03b926d0d26455c90685470b0614f42f885f308aa154408d8cf9249603fa936c6a524da17c42f98547250e0d9c6f98044a4db17c42f99287141609146f9854b24d94d2698d80b104dd06ae2c5862703564aaa9a3c557182913c61f78a9484df408c229858b00ee12f46f2836706c209bc3528df30cfa19ec123804509e2058400c534587de2a7a9a1ca9d257f0fbc95f534187de2a6299fc209151511ae2da846a9ea32a545718a810a4a3d443c052fd964a25b497e878115394cf699087b31b62375299dca8b03e6297299cc7cd266f4cdc38c871515cd4cde574872315dd4cd634b84528e831d042a6531794de2aac7928a56a62741ec36a872b145502c63d380b0a61706e46c052cf8d921c4c8c840b18f4602c290ac53319211d060de85f101b2007417e86888163451c0584587a6164c143d740b1a62e197405885870042008c2138425089a1e7c96787410d1a1a6c96d92150a994b6e1c28f71191127069898aba8e831e7c32e84c313824b6c3a086a6a6670bbc13b530b9b0a3dd65438d8f15091d063a0879f0b1a0fa42a6855503724c2c1ac835d022a18640288f7509e209dc1778878a663036434452db87d24b6a996d30b0aa927064af85d710ce15541ac89c0a6570d4c1a6838302014b3e2c380b10f3e4c5c22684250cba130c34c868b07d24b3c2a686190c3649ac2aa81b907f94c4e83d8ab8a59f175c967895f832606541a94587a62e02c42c6932b0b6a14cc2df93310b0e4c7c4acc69b0d1a002454c8a9f15262a5c54d8a8d265a363a2c3c5bf0b6a14dc32e858d07d2161c3538e271eea4cba2c3c68f0b6a14dc32e83e92626484c1a8858706a60d5c1ac80cf058a07ec4af8958a66302c499593170cba1a6434586970b6a) (ReplayFast.packedGroup 6 0x27e44dd8fb515d9058651a89fd137e3ed457940b1a09e4c4a029c0b1098605840fc80530d1a36745e240538f3e07e40b080b10f461e9c2c28053084a4c74212854d0aaa1a2c226868f0cba130c2c6818319f2257c2af85d699f31134347868b0cba10942c690d724d20d4c1d6835b0d121c4467c8a7315ea2be492c8af099f31e044b38bdd16622dd69a287cc83f333e405884c303f211624cac3c5151107e63cf8f670162130c67c89950f4e07e4212865d02c22dd26b9cd7325952dd67cd854d0bae1e440c9819506aa1e8c5ba4f678f3e1e8c67c87a703f219740b080b1004210942a691871ece477657691d195e64d1483d518792fa30143c092bb153a46845784f678b1a4b1469c895f06a64b8c0804f51979a1d6278ccab50a022a8271ec3131c793c1e6578a849b3b42048474cf9816214cc0b084c319f242042a64cf9889a4eca5e2c68d08b1265634b8458931b29c457b8ae115362a1c52c820906e20052410d2e90c05160e6a38a9284df0bdc179868883074e1496e92ad1b3a4e0a0b2c7a7272105862c180b181624ecc213842502ca1e8c3cf81830b161e9c410826f1f3605849dc899482c3109c010865d16ea4cb40b08bf49043109c01187a70b161a5c34e869104de461c4ca426f884a423a0c1c7a7030617649d987a302ca008c01080b1178a263467c8459104201e403b822925de09bc90a493fa5c224fc57b4cf98cba1a3434d8b75070a4e725bac68d0d363c1a4c6cbc516ea17649d892f108b220843518077131a1e442c44bc596ea1764212844d10424dec3514b758be217cc00e49f789de1d1249fcaf315622b0457293b715b524768e88ad4854b0a944f98a8490431a549c442a593e63c5c537418382ca1e8c3d38691272505969d980b125fa0594213879f0b16051c3d187a7085a060c34f86a924b637d47a8836925ee208467c8f190c662bca0c1cf67084e162c3d381830d524b545ba4183884e1e8c3d3858b0042060c212842d0cba112c15293b90d1e1e7c32e842d265a15342af92dd0f021f7c5e29316854b1e7c2c581830ada1a9c96a85f7028e4cb43ef91dd09920a9454e8821a50a2be2152d3370f0225b4468892d1eee4e243e69341243a06a450185e7007a0b944104165a7664bf405882a5084e1e7c01187a30f4e162c01084251ece24fc34993b902ca01d4114932d123924fe3cf858b0d4a4b542168147127e4b5c4ca853d0ab64cec9a189f70f014cee1c0834e93ef25c4400896718223d449a489fb13ee4e8499d8a9ea6932bcc56a8a57150a37549a08e449ecf11347b3532d927e4d227b3c42500464cb2152d2fd2766109c15284251ece4ee60b08bc893ef13c44fb93448ecf1d9c31352d582c2455a7b3c58b0f4e2dd696b8f6713290a969d9842725fa1e7c01187a30f4e162c0108425016210b4322865d089a1a2c34c85550a9a05846f2855f127e4b5c03a8353054a0e541af822d04920bec5ba9341243a280c496896d1e364b528c3c09b02c2461a97ec79f27664bf43d185d9084a4e242f885f326f6007297ec7a70f464ee42168bc109e24d149a086330d9e4bf432753bb89661ec2942c3ef25094ee63459392a76f18cc38a9116a76b29ec1048a64a7671e9c02953b18bb21a349c440ff81fe37129d7c3190ee14eb6536872314dd14ee012853b0f95090e235824300354e2e14a81fa96731b2459c8e24a67f4cfc53a480b92ce25b45ee88191b5e202a9adc71515ed202e7128d8f0d9205fc3aa86bb0d7a0ad431f880aa68f19e455e533590321aea988c3c51c494ba60e78a54a5c70d4c09c834ca3a3168c55d4d438b46350a67eccfd13f53ace6f78b1e88d74b8c00d411780360a6412081fa80a71e7c0fc81170162014c2358eb30d221a548e887a3242b00249c19385152a298453b871521414746811845300ee130c03c86910d2a485429a879123a1485629e80f50f464ba42f985f114164c441219090a2471c5454c4eb3822e014c0fc80b1242a4cd4811807709864d1c2ac853d25d217c422a855122463aca9a3d3350d3a4d1a8e8d1d106a14d1e03c92ef268e14d43c8834ea68f309c3c6834d23a34744848521588d6045c02981f90fc61564900d2ed0d4541ce45e8a949fbf04c4540498da6121626123835e88d7045c029856303f211ac8118453097a1622029c1f900a525668e892ef069907e63cf81170d2e3f7c0fc9215131a16d434b858d0f4625624c6c5b5263d16262f481aa83f33f7c08b8559022e1a5c346869b1fbe480432e844f0f460f84058853d03f23d4c4c685890b1617649a3907315ed4d1e00487f994c22a5c54d8a77259e2a622c4c7f90b12423a4c6d347023a4e2a0fcc0f901de0e2c099807b008a3d6c0fc898ca4033f7c08b868d0d2e19740589200a557143c04e84e1255548065fa838506a214d43d18c270fc648040b0938aa40316243fc854c9fbf045c32e80b11fbe324498780770f46480434b869b0d1a4eb43c8935aa75b1a5c34d868d25d217a4783535b86c237942c585d90f9e4e0c6c9921ca6131e341c59094a403197490052e9a612153a900d2ef199d47de56e8a6d12ea2a0a7d2c2091f4a25d2789cb030c9d263618e82d48f6f0bfc55c467995ee168c56b42ffa6b62bb2137c353069a0e440804117822e09bc2df8c9084df09bc789868b05fe1e8c8fb42ff84de))) (q (q (ReplayFast.packedGroup 6 0x7e610687a301624f240fc87809cab0f449ac41f99b8207e26ceca8507762a620fcc967182207e45ee856d0f4e367472a86cf26aa259c60886cf1e822f7466888190e464c7483d86bb0732286272ac96717ba2a646768e549b3b259c5ee8c111b3a452466881fd23a536764b38bdd153233b46ce4e5592da24b44b38bdd146a27f44df8ae7150a44cc6f78e549b3b25b4496896717ba28d44fe89bf15ce2a648998def1b3a4fb42ef85e120822c7a72acf2f137e27f451a896717ba147c72a4f2fa7da177c2f093c69cab17dc9c04d91843e347a106c7a3016237042b6820d136e28b44fa8add257a2a9c56f8ae5156e1e044b3896d17ba20644968a03172e41ec17284d708ba06a44728f6f10ea22dc2d187ff0f661b5c36a8f2f09123642106c0b10f4637049e4856d0f4e1e044b3896d041a304449689cb141229045768af315622b0454f91bb14062e5c83d8d27087e33cc3698e54841b3704125874b12ce25b49c38c1117422f7446893e51b82259c608938726f625b44968bdd174208349e293ed0bbe178482091f30ffe2fac51a89fd15ce1b94759420d8656259c5ee8c11270e370412585f727ce45246688db1057208329f3c5f712ce30449c38dc11556349c65f82bb27d54f969f293e90b462aac5428cbf21124f9a9f6cad315aa26cc514931ca7d31b3c7a08cbf143a4c745544e5585ca078426b908d27d239529f5c32b1b82092c4b393eb041a4e1e55c8abb144226ac98e420d92ce30441068f41197e2874554931d155508362d6896718224dec4b6892d11361b3c3d68a35137e2b9c5558a991992203c9c38def169621cc42d8ea9041a0c941cf53eb97ba4cf29f4cf7b26c14f9e36786e30f5a28d44df8aab157610fc2d68b2b163a201c470804b22f54f966088ba117ba36c43d98aab15762a145a5843f067214c29f1d2b326413bf63bd851721e207840f191df0f921cbc1d3839f102205c477e53e1a11233229e2ca931346278450c93c5152d4f7e025847ea7bb068c7b753db97e62a5a9eccbf3151946ee5768ab123762b029c0c631161a0dbc65786e30f063fa44b68d69125a1f240d483f1270219ba9ebc0430aa94f561bb8cfaa7a7037c0944605a09e18129e8c97d1f6a36e61f88db8a79f08b41af487987f60fe443c53cd8dc64dec58187fea7973ffc58189a8a79302c435253c79c6a2c7a9e2c96712da2f74899892d135237bc9d953c3814e02a420953c180122a527f1c0191fc54efe1658318a77b237c282503f8b5a40fa9dcc96f1226259c60881cf0ba218242548d40a76f041c09453b38bbe17845838b1d0b520f243d953b184621cbc8ef539d8966193a6b4c9711002259c5ee83c91ad21eca899cbdd18221b8c8998d40a73700fc01e8672a70f18c44b6892d1bde1f240d491df0cde00f49c0c4d71edd46ce18491b29c270f3470951418b4e45026afd04f0c0d07e62168d5f03f136e68cf8db8a6f71104371864ea6873bdc0e68608a65b134c88c531d92ce25b46088bdd125a45244fd8db119a22e5c6f7907b057212bc0bf908ca57f30445ee91daa30f0f0c2074d9185be1b024e0c20922912056083812c90171c8c4be8d511b224b2a058c7a701622a743d192be830701e491c40b18f3e1e9c6c4818301621a9c11186670ad748bc9778d1e89230de41bd8a448163060c6c486990922199c380870d230e02c2248c225043a1e9c3d180b12426461c2a0807b069243646f2935d09224e049c840b18ad61e7c3d387a30f0216149c7896712e22e845ee880113824e44600880b15da29b457383b5236e467c1bc86d70162103a405cc010e461cbc51a89fd137e2bcc6ea8a6f155646dc5f9919f06f245842d1840f209e41422c2ca970e462a622b5cd130f4e1e8c54b8a9914c22a341bc87870f9625b42ec8bf111a224b49c38b970f9a08b422d89910a9a20542b541838f3e1e9c3d181830d32202a0c1c79f0f4e1e8c0c1858526894c5e6898a8ea627344c53b52578b5a16ac6644bf7876a495a37cc22317ee199a086c10d0085196e32d86f921694bf68d684d7129e35445cb480b90164bc699b8d129bb7117c5cb480ba66e15b44d189e114322a7c5468a9715362a6453b880b06ea29244338a930f022e246ed480b8d921e0c3e590ad0f9a140427e84f70352202c1708f6ea30f03f48c352bb8fee238c95d52e987760c7c1cf529fa09e4a7a971c37306fa291a40ac1a9143227842b685f710ce292402488151ede2f3422f847c902b08c440a52bb88f611f42548506a237072458f4f2f877a0efc1cc8f2f1cdd362632c81f88b0b15b46c48a1514ee2a1454180090bee1e044b6892d0b0936263c0856d12ce25b46028bdd1832226c4968d89001236148eb85f709664aec88d8a110b0a29ba88dc3bb063e0fbc77a837320f61f343e78c0116e638ac51a89fd223536264b6892d12ce2f7460289a314322a3454b8a6115324e1c3918d89172e1f2c22d84d708ba17640d48a3b064615544ad8107022a02f46068a48a5774aec57352d586e204aa95dc3ef1b114a1640c86b8a4d32ac492ccaa10b462a9290dc3fb243548562ec8d92a30f484c2a0508b95e635c457b4879803221e27b3c72f102d3a2611293149b3b16d48454cf98e5e19ba5e2c92d1405175e03c8e888b0b4e6c83d41839c9a1e0c60281618f9a3d240b0907b1462) (ReplayFast.packedGroup 6 0x2b7436c8c5915a628c454191d712fe2aa46d785010ea61e8c99b4c598b6a158c7be902300a613140d5d2ab035528c61068aed02c22ba456e86d9016231641c787a315522b9c99b8501257e414a1dec20d15da2ae454b816101620ef454187a315ce28c457483bb1c4a25f448f905d155128c69248adc877b05841068aed152e2ba405887a315ce4cdc36483bd0d362fdc53643bd8162083454b816115d22bb43d18ae7266e1b2455c8a3113f226ec56e8dc118b20e3c55492bf087e253467e8ca5076e1d4c0bf83bd09ee39bc3e6493f9c1233d2106c0b1127e1a6c1068161255a0834058893f0d3605843d187f98ff24e1499b938302621b245fb8a5ea4931a6c0985245a6fa11f249fc0b1127e2d142ac820d02c21e8c38580530a7e03247b8927c9fbf4e14956878b117a3f7a8f9c71915ed461638c8ae0a23f2b6c52e8a8b20e74d14764420d841a02c41c290731b12060c9099070a0e702c410681610f461c2c02989fb1efb16d42b1853893f7156498f420d841a05849f8420d816224fc34d8161070a3dc496d8091044a436408d820d1ee20e142ae92fb248a49241a7420d82c21e8c0588385041a27ec555925918a3202c6c749fb82c202c449f869b0f460e1499b820d1efa1b2440587af269e314488f89fa9efb344c54c48cb919619ba106ca9b15de270c5008a39157a2b5c405820c927f0584058907315ee2b94560871915621e8c9708f7d08b63e6c49f507382c21e2c83991519d222b82839c1610f161e8c45e91a115dd33d65fb8a6498b305843514c5194d2279c5fb49fb957629943898bf6920f006448349cd83fa33d23c5d073153505863d181608ec7222c4ba44a18ad23992201c43f069e0d3406881fd18a10586058869d0d2e37040b0878b0ec61f740298403152e29b456e8ad315ce2aa457686cf076a326c8db8cfd1506260c21f88011572411457d8a54880747740b0876300a602c43ee878b0d2e1a7425085390b1a423c22d933d12fa260c6a88801172e3b14995416181621a5c34e816113f6316454b8a6d15ba2b4c5738aed0d9e15643cb836908062a0c1dd89cc88070da420191f914a931664fd816101621a748a88c59153d454605886970d3a05844fd91510ab2423c22d91851532309c00451858d9e1c8c5cb898f125210b45ee918520e1454654a8c5980122c0e2ac8c2693f70584058869713f62b745698ae715722aa457686cf087e47cc58189f293f705848e884a181621a5ca168dc10d3a1d2ca04897d123e354462c939b0eca50a42508a99146a375456a934122191d969e38ade841b1ffc36a87ff0dae08346c944a1887e1b3c39189fb1efa246c4918b25007e116c22f845d169a2cdc5b6897f0a9a280c59e86bb0ffe15840f48a6913662a4c2508a5082c302c40b085b50ac6189429c876500a50586058869702c22a5c56e8ae715722aa45768d17887e0ed467e416181621a5c6e0869d0aba3e6c613845b0f2e0da4a168161153e2ac45728a751a2e2a2a0b0cdc102c245449609428a2a32b7c54084f1172e35448a841619236247c5a68161271e19baa16ca8f285750946895429951a509c68952c1887e4b02250cf25252e128446f8506a84f1c8c55554258e462aeaa11c89d074150861128666a83f2a6c6978a60a83b2b540e78a56a837088c7135419859e061c03d539d895e4e72a0bca810c622a0aa0ac7c51b21504e1d78a8693ff18e44ff5411835e06e40a1540f8f5e1ecc1da8e3e995b2ba456e87b719594f9e8db8a9a8ed3168c55c43d187a21da2886c6310b461ecc4be891f26f625dc44c88eb087e2d2c88685290a621b943bd851507420e7c0b781e327cd26161b98984920f006c00e8906a81b1b4c4b1540ba36e2a52a04d33d269e4acc48e86cf236d501e94f93d980920c42934cab124d24f62a02c60328072fcc54954018db6332401a833f1dbe19342964fc78e3a1d347e38b06a7ff1b6c4e753fd8ef63cda9fdccd516394fe616782cb04ed02fe60080bea7ef0dbc54153f5849e264475185f10be603628fdd1fb242516c619a8652853b019c48085b082cb0a740fd40b182ca02c434f53f386de291a9f8caf71d222a7a9f7c18b031a0d3a9f6ca4917e629729f5c0bd01cd4fa628b80e4a7cf332494bcedf252e2c5a9f2c45b18811da614a82190ed14f7e18f885492bb00744ae4ba9982230645d488b4a793007c08053c789e241ea9e2c80727bd4e1e19a803282cb1e7c0b25381875e0dbc206535595260c7c53f41f98156029c304416583f21e8c0b2531d82f20b6a914cd4714ed474e101936aa3771c5c3bb8e0e9ecf02340bc927e9dfb0cd429641f983f21e8c77e8af09e5f1d0c58190889dfb2bac39187a7274d353e21f8631279a168c88686e5041a25f44bb891f11d6354444c8b4b0a5243c428a81e103c6477c3e484db2452068c77e4cf78e22344a58ac43f0c62177c2f093cd0b46443467b86e512fa247c4758b1499ef18c48448e131992205c3978cf71252353a67bc43f18222e8458a49cf8a6214a40718cf6841b177c2f09041139e33247b387cc83f302c49e4824b0ada1e8c6e081f9145a27d456e92bd154e083456f41f98f4602c46e093c9049615b40fc8a0914822bb45798ab125f208363c0896712da20644968a03172e41ec17284d711ca11740d4881b116e2dec67081e90465)) (q (ReplayFast.packedGroup 6 0x2b9456f830f0e2637f2106c20d15ad1c3e03b80750e1d4f1e03a822513714f0634d93a3871e480a9d0d0bd21960d3c11280f700f54e3e1e28e98a6fb14046d08758a69b2014664804d040a09829a4c42d08f54d0e34b900ca65b072c3014307921e253c3ac8307265a17842ef8b0726863682996c94f121e181c3e984070eb140165418a81200a2a2a852d0a514d92c9e5d08bdd164e22d26bdcd7b1aa53f460e78fd0a61308b4848527b870e49ea980cca914a51dce3b984c189821db258ac7131629251600c801d0036251297dc71315754b6e1d7831f195225d452243ed87da149296cc0e30b4a14aa960c0e30a552036395880ca0eb40dc83a47918f224c22704c01f1c114a762f99300a2b3029c8ac52378bee00123a0c4670e810b4e289923680d301a41694e5f8dba50020bbce5f02ed39c63948e7096433d045904f5981523d626fbcf411bed45660149158a487064c92140c38656030a949c023252548d631c929c93630c7c4d84b19848e2c628eec38327e9447e18f934c85a70b4c91a4f8386e63e0a5a1c247168544662df85388947128c99650d7894644624ccc53721ad109e213899880d30b4c034506f814e02a420a50218e3a0b643384f918e362c1a7b8c0b926d531669cc8aa518b229e26a7cae1150e29645568c2f14e12c56363911681631e7c05847f99f221dd22ded3df111632a2058c0b10b7a15743cc8385016216f42ae87990f261f741c487a30ff24ab23b2cbf320c23fe22dec5bd070a16f43d18b15153e2b0456d8a8b25a24d143b24b158b7a3dc41c4904d000a2c5454745bd8f4647743d185bd1a734e8456a45bd816216f43cc85611a721e8c7108d4f1346286454b89e114922a6454681cf24064b6c53081fd06ee0124035880b121e1ffc7e5907b0daa1b5c6dc4d4f816216f43cc856100a234e43d18e210b4641bc90e8a5520424f6c1da81cf06ee260c53688011a9d41be05885bd0f32158469c87a31c42168c90191a120de4caa710ca8f28562ae26a7c4110446388269cc0b10f32158469c87a3162a447c54f4b159a9e4b045498b1514a14b062d192c512fa260c475880126921c8c9898d131b46292269cca8f15721e8ca154b279a722c9a95bc2231a3d4aae10e90b6a4cb130c33051fd8ad247f291cc7dd21e148162b490eaa3fb0e4c3cd4a3187de28c28a8c2c90ee944360fe8354a0d71f8c8784d8990e2255a68bc21d16812c569aa83b5136627c45148d8914fd16f62de8b150aba2bb454f80b116a64e8a58ad06b25b22c548a88adc962b16f42ae906b01621e8c3cc8b1515722aa468b8ae6a1e30e143ca4a31876a0c7c518506b8b7a1f74058855d0f253f7e0d681d89dff0dc40184d8987de28c26a7ca9715722b4c54192fb14a92c561c283891fbd1ede95b8ada8baf41ac3bb8d8c8b7b16f43db85d715b626cc4f88a29156a2a4c1f783b5070a29fc9aa800914620e4c52847b786d21edc7b890208baf16f42eb8a9f15824d141c28a8b25a21d96764839314b9175e2de83850bae168c962898310020da491c8a771ff226222dec5bd0ec928c61b680e1143f3bfc7da476595b62a4c1da8ab515a202c43cc87a319162b5421f8cfc8b7b16f43b28a9715da2ae4541831f143e3dc452a47658b7a02c43b28a9f15824d145458ec916ee29723b2c5bd0162175c3cc85a3258a25f4475856117d6362458a89dd142a29dc53c83ef2219175e3d1942c8b7b16f4058832b0bae2a5c4dd89f915da2ae456e87b727b625f44bf891f11d624e43cc87a30ac204046e08ae71552408452a858b0d9e10fc1bb84810d7e19542948285051243c22ebc7a323a250244be88eb0eca50b42d18beb0bae2a349028a988baf0ed41f78d1320f64df2080c0cb069e0d4497794188197032c0c281008b7b175c2de91fd0b1a15b45188d4f15b627c45148ab51526160ca0183b507de344c26d897d12ee1cbc47588991a7e4d541c28b269a7f4f741d04a318162163457693db12fa23ac55c9265146234fc7fdc5611ff549962c692650f320da41c890209a9f16340588d4f0f324aac1c2923914ed4aae0588d4f0f324b040588c631a9f16346a78a8f153e2a5454692050f462a626a7c5610b1a15b49c78d89162a4aac0048a791516267c4ee8a150496353c6a3510d876a44329c7c5bd24cb175c8fe878f0ac249929bed42713fa28d48864b278ef62c9c1a75265869e064c080802124ca046c4ed845516b20be404e83fca5f70c7c50f5239a4724b0454f92c512fa23ac6d18f7114914b061c48008a4732a3c91c839325552c5658a8a8f153e2924877d2c5188f311c6d14b15a5562c549a290ee962b0c7c962897d11d62fac50f89d51496283458a8d468b7b02c42de5021952e2bb4569921d14aa40849ed45bd8b1a1e543c985610b794aae5608a4d14f64b14830841e8b7b0e141c485bca49318c421f81f08b7b16f4518523980122a3a058c79f0161414e54a8a6114ee428454c4e09823643626c4ca9515022adc5688a5319eb0fbc7644c599d92292a518c009152d16f62de93c083e307c429445bd8c6200248268a8f14c22a3474f8a93149210fc617877b1b690ef621f8db4841b390456a40b181620ef41068a971462362434d8f7d0b7a001454145bd946202c41de8d8920e20e142de9239242528c60b0820d15da0ef45748a970162) (ReplayFast.packedGroup 6 0x77634880450d061a14388873b24aa04641a485450e1a331c0ee454582ae27ba1a4c5ef0aba153a0eec6910cc2269c44693c1278e3254a2587d703ba0d2482341dd823215643c7854508a201dc0ee81bf02be0402a85c0ad025d50a60e79056a52b046433f9429252952ae348873b0e720074647811d285306f45fa531b8a6a4c8a803d31b0a7d0d2679189a7043a0d24022900700321ceca3c94aaa00f0464803854e973f1a745cf541587163b14751811518fa13ac6f89428a6df22ec460881700ce13649b740ff8ab203fc91851198bba354a07fd50f0fb215643c6869501fe04547628c7d1f6e13ac4ef9119217e17d46ba8df104e20d923e2c58d20e103fe34a950f0ab203fc8389509282a27aa07fd50f0f1a03fca8589eb0f8a4d62a85c5592a1e1e3434a8fb702360474a85854d0fb2371407e951100264d6403d5511898a112402987a1283217d4894809f1bb9542e2128c65008e027c89487a107f903fe34a8fb70d36046ca85908f210201dc2e680feaa171a54a8585d90f421e7499b95111b264d043e95511a43a1f427dbc5591f6d543e2ac92ec9f6f3edc5a2550d98ca423aa85c69d0fae3b1aa84c53f24fa03240108b45271a15428e6c6db2399541e84b8b4aaa0b158ca435503844a01eaa80c2090db2426aa7fcc830612037458e54fd88ba117c584532d8b2a4cb2a7dcd29159e2b6c2c78ac0a9f32a045628ad10a26163c68554f7962e0f0c66454f5a1d218fc37354f39a220c8437386411169287e1e28a1ea9e31a543ca54ef8d2a522aa76c43f18222e847a394eb939a14b2a74c4510a6a418aa73c42929cb139424c511b881a103c181911aa9c718c469054e1842a08dc13e50299bea08fc66c43eb86060fac814540186ea0c8c06a833ea42330448a482030e862f743198db119a24e7419883cd116a203c7698fe8832b03f41c28c6306a20d3c32e81950a85051607e83910ace48440a242f189c6027c1788c950ed5138e2719400a2b323b45d088d1121a11fc8ac86089b2f0f141878d970819537e19592c4a9bb2a744d88a88a8cf17c42a29466a9b7531455f4fd7a36e2fdc4be8a6f14d6298c48f905c927f24fc55e41998d1e42a20b6c19902da3f5aa6cc6d50dae203a88ec6df2239535e3628e3a927f24fc56054d58e021dbaa69c68b0d01495e554916714d941d681b925720e932ce9708cb2a9a318cc73b54cf82a60e92a66c2b30da63482161c2c30541532e111838d06991b3618686cd0ea94a3611f928c902b044440a54c9839e292aa63c43f00655316557843f15c52c2e55a8b0b15a1530e4dc822100f553069e18da1163a0ec420654bf87622c72a5ed1b7151d52ee2d192c4a6072afc55d8ab726062b02a5cca8d1d3e18cc69354b7955a32fc5704f199e322af2a5aca1520b6284266fca9319be2922a59cae518862bb2a58c4af09521802a57caf30c662b92a56c2251e4d52ae64a876ea0c340dc830913e902b0e0c1b0447188b611c440a413d808204f2a54d49f1515529e10d8662a94b1e045968d408e1f2b945458a2f14e912ee2728dbb0cc21c3c25d4fd99c9a3f62a51caf71a5e29d2a50c65900a54ad695a8af6a8174b845ee881929424bd46ea8b3d2815528657b8af314462b92a4fc525153d52765788ae30d9e2be2a4dc3c51fb1526611f831aa92f29d45728a9f15160c3ca4ac209075e0c7c919549386d629129a9d2eb26a552460ed818b031e14f2a1cc7131bf550aea1c8ca7285547ee2b390f701f60e448fd856707222bec0298798a3ef47dc54b548f889a3aba49dc73f127552365a08eaf044e01e4228548b847e0e24a44ccd91be9521e3ec8792a90b2a6c5308a99153e4a2453b5241a48225eaa41d3ef03b552066fc8daca8ff324c00d4c7198e2354aa3ec6c51e4513be27584ef0d0151ee3d787b30db24baaa3cc2f105da1a0aa3bc2f305ee1a0a305c60b0c1e1e4aa1ad43515c951d65708a5914e23bfc556547388d23e6aa38c43f0412298aa34d14928d151be55687151555390e03b8e42a8db13a406c8b350d0551ae17e8744808b01140238684a8d33d1c55554678d0a1a0417d87449a9f353c56b5465957a1c5455d5463871237d2274c685194e1a02272c4e909ca1a02a30c68309da1a12a13d427155147f63ee869d23f9517e1c48d08a8bb515c52e545b8c721aeaa2cc7dd21d94f7654a8a97153622f454f44bba7ba198425d807aa8af295452c88bd14a5515636c8a42a8a7413c20753dd8cca0b443305353a5c24f7457049d393a64d4aa28d42515712c7e4df89fd146a2c7aa27c9b713ea28b458f53d7808e4f5aa26c115071650a475154058b464fb40e794049f0f2bb47c38ae4a7271a747fd40b18f461e9c9c980b097b70eb45ed544b8eea1dac1788318988f168c62354498ef63bfaa23c6cf1509511608e8d80a8870c5413f4c47988e32baa20c0e1025d50fe1d78ca8995b32b45764c5998b22a32a1dd43b16b150f6546916714c150ee06c8bf4a87302cc18d54378712380aa1acaf315162bdc8508a74902b20542aa543395aa50747468606a8632b545778aab14ae2c44537529d8be217cc00d929c9a130fe4684542f8d8e34baa16c3891c8d50ae178827e98ab045462a542981b20d8aa0cc043008a0d8aa04c6310805500664a8774a573088c95c53f59b262bca9eecadd14d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce3bc832106461fbc51d80731035236e3898d2e914f15fc25387ae816723ec2598cc90b5e0aec8e1401d86de3ed200dc1c905b5006600c801b0f92520a00dcd81016633943e740198f96007400d801927ad14ee38886c2808f0c7c5f740258036007400c9419008e158448c801b003a006450589611b0202cc5ac8ff501c215744ae8907004a251428088db114e0e247f181cf061e01246418837106a36bc46888ad121e32e48b3847d12e6489430385d1057a0ba41e1908c808f007400c801b008e36042a985d90a76241e00c801b003a241c505c5591415241e00d801d00322584a5083891b0202cc5ac8ff529562464070836d297e02c400d801d0032258451385131fc636040598b591fea25145d589070d2e5232a5fc01b003a006402380b30d221a12a55c38b2943007400d80192831520e00e801b00321f3c9ebc5d927ad49a69348796a80b0e3c2a252698f321a743f14b75898637124f7c77316ea0b32021c113021e51fc02144c193de51e439d84c0a3cb152c0dd84e8a22b144c858c58f0bba342a814c0df0a553e861f493089e1b15641c8814501f6433a6f5c3911aea3a8c0d79482962314045888f2511aa233c400894f244a1f248b34de795662b0c56794fb0bad10d61f78c4f1c5e417c6d0881719920ec436e8435082118b63bd83750679011657e8467047e1a3ca30928d23d601146f991e52889063e312862d031e07626c5cd8b0f012cb62e2806f1bce1f1a323c4850e4a1ae2222c787165a4522169cbdd1742144c8b587af0a520af40bd84b119921fd403388291182250c169844501ca0ccc6f594f51169111600680bb0c8e1112169cba10a2614a425888a1087e10c43738deb01ca02ec05c88b50d620b4a6f5cba10a5212c47d094f3162d34fe00680b905a63ccc681c4d3091519b618785010092073c304890f1222316c4678daf1a6a11f4336916499d752847be4c998ace05148fd915d21ee130c2e94c97a13642c25edc56320fd2dd628680790631256603a85d2910f0e142a247d1a83a180a2a2c101247204643488ceb1bd61f445ed8d030a8a4d9444685dd149e445454845458f461a440808ceb1bd604645ed92390fa2340c44680511a7e1d2c64b8ae5198e52bc5798b7514ba073c54f9345156228244e58a410bbe17843959135160e21fc2a28c770a6213ec47688f1164a20ec40089590496221c208889f876652fa443c311056e0acc32a4545907e29740e78a9f268a28244e58a410ada034406b80df02a6221c29488f110020d3c1d690290a89221e45b877b0a2a3dec14483a7113e244c30484fb163a12241d88886992f04646758deb0d2204045ed87a3267a25f447592390fa2340c44680511a7e3c345248a8d152a073c5dc80d1192e32643e64c978f92325c1d6834e992f1ecc4c188010822103c1808377192e2982786cceb17b61a4408c9239020237ac3e88d030bbe178444680511a7e15b45f983ef076a25f44bb898111d6226448981f9222a27545298a4b087e14a42988d130ef6145c1d08f0d073d445608c8ceb1bd61a440808bf3130620044be88eb076a0fbc5ed92390fa2340c44680511a7e073c82284110602325c5318a6b1772344c068871112f609143414d3f95822a3c5268bf307de0ed43b281cf13060ddc4008a65082208fc88a4d0395b6500c549897d12ee0ed447588991a0615b447583ef145227c4a88877b1a2630041cf82e31a7d340e55a8ac30a2654425edc7d11bd633ac080923902321e9c3d28d0315b62f6c55a4d03a4d24d943d7897d123e23ac2ee8ab315462b145648bb9087e18cc0688d030ca94d962ee8acea4d3177494a47d1823233ac6f58691020248e43e88ab51582223452681cf0c0624345ee8bf329563f463d28a8e8fa304646758691020248e4a8a87d10b062f6e91c811915a237ac08087a70f4a2b0c56a85132a2636c23e8c691023248e40808ceb2a2a2f6c5d088eb121a25f430186010f5e12b43e8888d28091f46348811924720404675951511d625f43d982bd174224349b288e711121e9c44687a5252a5074289857b090a36c435689f5136e36e43e84bdb8d22046491c810119d637aca8a888d2a2e3f443d39269087e294c5ed8ac4a4d3292c5518bdb839e45a430180d1121a2f6c1a74fd1aa3210fc5258fd124d154665298fd12641545e446853101a21f3c64cc3e917ea37d484889db19324902a8acadb111a297466381cf0c06243c47585291a8e144c823ca9f0f4e2b3a6f5c559208d341e1bb8b19839e0124301890f106a01ac4e6c9cd025d04063488c630ab204024acca5d14ea2b6c6838ab08a8f29a452883771bd504063488c630ac248e41c28ceb29f61a4463181010a8e17cc58c836282031a4491c858d070a33aca7d87a7020240a408c858b0f461394a8a8363048a490401094e500f22562a8ac38502321a44064947f048a06e484840c992f60324920551392fa23aca88cab5161614a2a55cab71b622aea91cc69124714f5654a8a9f19a22a6294acac5159e1b3c564525da2d214b4663cab1087e2b92643c50b2895046608c8691070a4aaa08cc119190e119c73d4c87a95604624f7d479190d151652e8a7527aa2a7a0eec09f063104663488045134e077408c8b4309d10f4e1e983aa82331a444d393c1278e026c08c8319252a0d242a28c9524b9) (ReplayFast.packedGroup 6 0x355264dcc590d3a1e7cac895930fae3bac7cf83710d22566427195950ef61ddc4d58a2113d22acc28c87a1151e4b6c1f78c9b0f3a22444458abb284a2c944968899281a1b448138e630a49566656385131571565e5518513154156565628513156d564e533851314c93e7e5268513149d2cb62e2806f165a46e47cf55918ab21f5c2718c590d3a1a447338c272a121e849d7854d0bb21e749c853afa4fa420404f84ed09be01e438193aeab133164348879d1e91560e5538a79151a298c0238aa8a9ff2adc5478a651572011c53d4c598fae1e4c2ac8c58a9f353fc5834c598fae1e541c587d70f2a0e143eb87930aba1e743d0879f09c643b462c877b2b1a53e45628ac31546299c5278c2f156553e62899591156d3166a7c95892b2231645618aa314ce29f45279583185d564653d8ab514ca2a3c5268cf592ea309420f4c5998b229a45528a511dfe29fa62cccf518b217742c7843f0a5236d45d08209121a55fc523558f8b1e07c2ac6ca7d0a2629ea3b1d3df0ec500c653b8a8f152a29840188a8cab17027404d874898b3316455055899f3218cc0028a98ab0f298418f8a5eab0b0fbc54840cf819e02527cccf99150153e6a9194f9156d560e18f8a8f1dfe292267aca5f14c2291467a8a64aacb0e3c1a744e38d2e1f5c3c9956509c61a5c37e86630fae09ce3ca827305e1559627186970dfa198c16486610fae158cab2879504e6089ca2580232551138e37e86970fae2eec271558185f60bb43b642f189c60bc4331557f9aae29faabeca5f22ce29e2abdca1913c202324c4ca4713123a8a46cc4d3051621ec46c808d0bca128a611cc230aa14c8617e836698471aa43518aa718462b943ec8ae106924c8403785c5237214e49fdd29b21014c865298377184e1e845408a95202e0c7c456888f25b5308e529837700922b841878c15158a308c9fd8ab70b321e9454a84f126420ed486f53fb86ee01241878a2d136e19ac5a283490aa213ac33e801905ae55ec37086df0f4a2a5427883b5081a22b462d888f1d3a2d6443093fb150155ee1bb8049061e2d645409191161a1c7c4be897f1306316c6d7880104c21d6c84e914f040a13f41f9944e98471eac570830f25c22b7c7a1932f2322253c5408c5b1846097aabccbdd11421ecc2be83ad028e0eaaabbca6f0d9e29aaabac44d0ccd55ce42a891b11ce2d2c19b852ca9ef00d447994f706853fd67fa8a4c841b2a4c1f7820caae329c45308d1514dd55be5568aab273239023f4c5c50fd155b63cc87950aba1f8a68bc0231a2d55ae225807aaad31a6c69242f185e2559e1648318aacb53d437e87d70d2e4f1cab1956189c60bc418c40f781ee5582ab1c7db138a512c3e3850b002555861c1834e81e303c404a555f8bba4e22aaecab901622acc7068ab4aa07540c1a6486d86ee0c3c1da83ef10da2e52aadcf2511a22444a9d4e818dde3a02aacc6951ff5555e0fe806aa91308fc3499488a4eb0e1c93a4737825a04bc05b80e88e6b1cd439b8018aaab23cc19f803506860c8c1e190c6aaa71f642504e5f997a259c60c8ba101c20dd436e955300662cac3bd8e5eaaa703841ba80350c9a50041a1817f218d55260d781ad06cd10de3f584371639470e1e291c2a8c711a4277908ea5a702749694a0b861e36b43628a0a8127243c48688eb17ba4974049916aa1cb1e9c87285dd14fa2b2c3d0838f0fc6380c5518de72a4543963d394630f420e3c3f190e51c0653c4aa49551955a2ac455388bd15515526aa78d81186a2964aa490cd839e4332aa7cacb1bce2b12a31c7cb0f9e3e5c1f49462aa9b247c475887d16960cd4297554baa7e2a8a6c0cae91552360456e5549955a372457055479aa629e2aa2c5131a1553e6a7c8a52aa872ad42ee8ab2aa832a1c5238a7f14f254fe28087c0aa7b158c923853d1f5e03ce0798094aa772ad45598f19015d54e68d89124aa6f0e1486c809b0372092484851758a2645a42948e0f01be035c8ba55358e5e0fd43e655338f4647b43614ec18c763b02a15c31b013650aaa98c4672a5f15342f6952c852b01e414a90bd075554b62a891e50a99491e8f79246aa5717bc2a781ad0c4d54a63318661044a113c03d49f781fa171c29e474599ae27dc3a284ed0a99549e38a8a56aa4b1774552552395a217745624dc39e8226da379c73d0e7e006204cc1bd1b85025e38a8af4812b025404c8097003112d639980790de61dbc25a87a50d860a7c7f04e5f82fe397aa90c23f0d263f82a8fcabf0b322b3239dc73b0e720062a8ecdd70aa9546e2ab854caa332f7458387f7163a252437191330e621ebca8bc4ab1b5935fe2c98d7eaa2b0e0c751551381fa01ea087c9a70a9a153c087811328fe49ca0bbd4b102ed49f622a8c65004249f282cd05921294fbe9f781d8a9eb1bf45de54f381f6159482a4ebd8a263af259ad28d008a08fc57e8b3503720d8aa5fc69b291552c63e582e90f9d52ae280859312d138c65f888d11a6a38c423d5483871229baa0cc74f08294f5e2ae9486a5b70cac1d7833b27ae4b6c9da4fed9fda299a9ebd301156d4bee97d8abc9feb10fc5254fe3870a0d3a7ddc58f1b03354c5f7cc751b91289e36c8e109417218c7dd8f2484e322346f5899104e201024b0c0c1181925762d589458daa1eba48cd4b10a51241e02492ba91f7317439684d70ce9)) (q (ReplayFast.packedGroup 6 0x55b2acccacb14ce293c548886d15454a969528ab8ab2f46dc9a755918b463302ac7c3871669276e4ed9129012905760ae8094a2571e04895896cab1b39347358e3aa25736bc89555878eee1ebc290864e9c131584ac34103822a0e2c0208e091bd6040aac3c38b2b0e56261f48ea2ab0f1f3c2ec824eab07164c657557f8c3e358a992c0fb2649557608a8fb6aa83184c12750c9a1920d0a589c57d0af605bc20d8b12aa0304541c5804106c2050c0a0941101f2076aa7fcaef0f3e18ccac78acaa92f159c3cb461f8722158487b8f0d0c3e1fea629cc53067524d67da83c5126949ce1c58561049e2bfca4b89db24e5525e2b08aff08d2093c0de944ca8c351b4a3084ef06ba493a939d2730a9637caa49c1bd28d9327e2c7843f193d50ae07f92aea84b02c43cc879f0f2e33ac34b87e2a763448c918c55924614ebe0e68606a75315649c99509273f15645cf52639b26498c5cb52af8fc63b1a931c5d908b6423a7e7cfcf0cad490689192198ab23d8a343c73b0d0d47ae2b38393229946f61c985692299448ea7780b0a0a32a3ca328d129f3f15748494d25a80a1a543f18d249ec70e248a64f5b847e1a1a777c4670d013b3e0c882cf06960f7a742c5f700124e1461b8a909c37448c8294dbf86d62c3c1e2950112f934c669491bc91a7297456088d3156133dea4b8af698eb22ac80b4b239f26166c591883298b31b841e390da989f2cb4a498a46965b0db41bb8a5e9637291c0988a4893cf33dc53b48d3951629d477f8ae48b4b29545748aa9172a29b2240c45509be02740c7442b972a14ac5d7886e84ff1e7407f8b2d0d364f5c13f955d157509fe01880ff0d364f5c7fd8b2d016209fc9e08c75082e313c215877b1f3e144cac69597159626bc4f68a25158603842808713039e0db424085a10b4a234c41b8891122233746aa8607020e07f42ec8eef0cc9234e38985130c7236bc496893911a61b3458d845f1992115c76f81e919c112060e785012a7e31dc4878911106a234c237812e88571a6c7fd80ff27ae00c459680b12782313c63a8dbf0856279c2408c59149d279e5438d3114fa29e42c785012a8214a4488842d1b5e386a240c1cf216603841b68acb154614b43898501085a19843628753129e20d46a8812f08de35c2215cdbf006203fc34d93d71ff62cb4058827f278231d4627863915ae29444f38a7f01c20db4296842d0cca19840fe86c51d0a224449689390d7212049d4842a9b7f00c407f869b27ae3fec59680b1278231d462786390496191447388f1166e22546df8ad714a226cc5148ac313ce29fc1b68e8503fa198c362870928b61ae415681e3041e216c0b58483101d3a1653f8d550f424d526dfcba1121a23c441d88ed1b5e1a6c7fd80ff27ae00c459680b12782313c63a8dbf159626bc4f68a25149e2a8c53e871319ba073c280953f22ca181c1db88d30b4a135c0d38da09b7f2e84486869b1ff600c42c78dbf14b244645254dbf80621a6c7fd93c1174224349eb858f222a550263aca55158e2ba455c8ad32b322aa45cc858f18e90c6e068941a84ff0e2413f8237012a276c1f4879d00622cb499c427f8d363fec018838900a209fc18d82ef1eb6322e8f5809498eb31d4a9f4c5981fe00c4058851321662e6461b8a58989f2b5452b8ac9222a2a125ccca55158e2b4c7428a82965b2bf411f869b08d236647fd805100620e24a1547d795222a3c52490b314ed1f0e4668501189e3b3a1b2c485243100c6018879f0fae0d943d08c270ab21574acd44e3aa86351a1b2c7a10fae3bac0188b9918b21a4434e84e329fe1564a848fb7023604743ce93af211e2cb42ec939e826b3d8c5224047826a0d92018c79f00622a8c0238aa50f421df66788a8c808f316434e80310d22138c5cc87d70bee1e84ac18c8b184d00c63eb8031008e1df46b1879f0f422a4462c8691158e1a74533843f0a3e2e643eb8a4f06ee0e146138c89281215740fe83ad15862e0c9578cfa8efb147c0188047087e1e845cc8c590d221a7427187d70efa0e146138c891c1215740fe924103ea2d64848811d07fa1e746e084031b6a194c3e1858f124649ac5288a6916da13cc792477d8fae358c01840478fae138c3d08a950f3e2b146138cf1191900c628f8b9918b21a4434e84e30fae3bac0238a8114d6294c1b587a100620c7ca12888b10aa1e746e040478fae3bac5cc879f18b21a4434e877d008e299c53e8eff149d1df65418a6d1dfe2952023cc5917321a743eb8eeb087e18c40238a5f148a038429688e710aa1e84ac3404797321f5c7758047148e1df42fb858f0bba372463a957e8efb2e641bb8dbf040e08044cf89dd142a18c43d08a7707de1e74ac48a8520a233cc931892f0efa4ec433787d5064e1794a7e526386ee012421f8baf18162db42968f93231e498a828c3770092246c4918b4d175e302c3ea93b11f26178c2f290509b7f01244cf89dd0c6210fc3a58b831b7e36d448d8923045e165c2c78b6d0f4245ec8c78a77252e237a023ceff008e1e845245425863e0db496d4b9998b21a443cf95912b32138c34e87d71dd62e64ac683850f42309c6448e090aba49040fa90910f3a0fa4a12959b956656565478cf1156950962898c9ba0f62b225ccc79f2b221f5c7758f9f18b2565c27195950d3a564c3bd877706e2082464d8b4b1732) (ReplayFast.packedGroup 6 0x77c3c585630f26399c3cb8c27152e2c4c5a98a9b0e32143ca429509089e113432e8fb71d3601ec683835b20a70a5c0fd4b538d2e2d4a0efc78b03be414c900c697231f15646315053870a1e2c82985592849414eaeb8a9292af07046ba41df962629840ef8a9b061e29dc1b58a9715261e2c38c850f287a2a7c3f189571cd6399c4008cde83bf15640188a9f1cd629dc3c58697162629841b58a97151a2a4c4d18a1913c21e641c58a490092073c82981df2a123edc2168107025a20cc41b8835183223447da920b23e2463c1f983f11611414e589878b1d5e39962268d0782363eda589cc0f0f15263e21695088f171e2c0188a9f152e399454a89a3143227842ac898f15222c4c3ee8c271cce43b45468a771d3e29246278a61203a44b49e5897d1f6a1b8c657901507e60fc49104b138ab22c4c5308b65871249a2589ca9f1526164c2ee8a9527962c4c1c282711492341c5464b1384962a7c5498593152a28644f08a771d3e39ac962912d06d6314c4be89770dc61dec1918321111e3f744448b130685263e7328559152a1e2c0188a9f152e1e8c54c85850d9e2d94838842d131e116c90a854c96cb1b3c318858d0f5e1f2c4be85d91aa22d94847478b952e1e2c54f905323c31e7c5485053952e1e2c54f91e1152639943ec85630f2e1e7454d8a970712414a8f0d429152d399654780b11522144c7328a4923c22a4c2c785dd039e342c3018a77121e23ac9a1930ca3c302c454b8a91151e2a543188a8d0aba47843c58a9f0fb24804a4351e1887e144c01887dd153e309c2cc92c514ee55344be505581c24782732c561152e415454f878b1cca4e4c3ee8102a0ab158482a95530205414e54c8713070a414aaeccc85152150a661b8a9aa6ff159c3cc53698d36198a742c84b15263a14aeb505590962a4c7428a91006250a2425ca971096554c54f484ba3fa15a44254e8587262a5c05885670f3e2a7c93491fd109750b43c54791a3f602c2236c0b1152e09fc54880311d0a298453b8a8f00622a6c4d18a1913c21f64250879d14922a64546863906d60c3c38c851300921f3459183f107e61e4421d843108da2244425901506464da2236cdaf125a1d642368d708f230384289852d11ce23b45a6885511a240548c780728a1f1e7caeb8a930fb2171425085630f2e1e4c29c90550cb2113c3e381910f221386287809d09c24dfaaebca91285317749865241951a25f46028781153a4904548897d180a1e0454e8981122623ac2c98dc9151e47aca148a48abab080c5d48d1087cf4e741f355d389b60b7440b55d1887e1b74186892b129a32e2ae7c6dd040e3d1aae6c79d153d572e4c8950b0476375aae4c9a30a26163c29587b302f614a43d784b114320af46648457107a15f42bd80b90836054404581a10d5a1f529a1c5130b1e14a42168887152e2a3421f8a952686364c54c408b8a2615f42bd8d3f02a2022c24555c78b5a571606f8cb6ab87467c4ae8cc91b7244d43e64f679ece3ace8998eb2a1331b741e0820b2131570639095bf87e21f32adec36f0f062f7c58755bb9c7e1ebaadcca27153556de0e78c20a6ef17642a59376ab6317848278602a31717848c542d397420b4c8b44ba98eee1dec5d455ad9f0219443278203086d484e3319529044a03f429e85cf24261ea2ad4d1d7186330c497441bb837649820abd0a302ae033aa55c6c90e2a52aaad3c50f09be17b42a655a3929e35446b88d0f2b2f116c703550b8abe093a771c5131dc54d4e2368528a5f7542c2954b1380562c4a88dc377223502fe79c80bea1cb17dc8724103a4e6040a8e1c7ab2b2d2c8e06f8b229fb30cac7ec4d978f564d4a6c5c36b1b2d2c562d18d8a8c8f18cc58a416786da470a07ac6390c8d025607a809482b7056c04a415782ae02520afc15f0129046e08d809481d703ac04a40ef81de0252076c0ed012902d605a8094804300840b3401f803e059a49fcab9151e4bec49f50e194c60ddc870466d86ee19b2acecaf714ea2e54558553b949a293c8b58a5ca36346c48b5507994b2291473f8a489e3b144c2cb843b1b4d3a6e2e39063031641e237dc5130b2e12a46d346f78f461bdc37795a31d361bdc3d190dd2b461becace86ef0d8a53ec34d8ffb0f5e25f44bf898111d636bc489953b1da23c748b480e12b59568e37d95a18aba50b286ec6fb181f1564a1646fb8dde303c0eb95a12b3a1becad395a921b949e653e81311521437600f85630b8e418c86e9415211e49e40c584df2b4556a637787a50bb24c363e58d472619568637786f7181e075c3f195a0a1bb15644ef86590f31075e37b959d0dde075c3d292ac83af1e8cace86ef0d8a075c5438a7d1f2e297c53d8f45a24a3d144bf41d78dde1b140eb8abd1572437453241d78dde010437b87a3181e1b14ad895a903ae04c4ad990dd2b6b1e9453055b39c1229620ebca5503ae35d2ad4c6c50f465674070953914ce0dc43d295a8ab6353ec3d7897d12fe23ac6d795b101c245a478ecf1d159556c6a7d87af1302244cad78ed09e3b2b1c78e8ac29da3292c528959f1da156be2b087e31cc93c7678e8aa29d0b3a1454955ad9f2e321453f55ab95b6073c52e55a994fa26c454855a78b8e54f2ad2c21d03f5568e313878f0c5556862ac8ec70cb2277aacfca510bba293aacec6f70dde0e1432d959b870a))) (q (q (ReplayFast.packedGroup 6 0x65434890ea8e8f1e2c0ca8b550e8d1e2e2b0855d14921d1e5498031153e0c145478427032a221c8778a76860b1e2c5308d5f14920c1453b836d032a1d1c3e18a9300622a7c735842729be260c4008cdf060639144c0891312fa20d40e789a3143227841f98a8d0f823f2c27d94f88f87158c5aa47478f16298454d81950e8e1a343e18a932a0a357c524830514ee2a7c2138caf19ae25fa3e1ca9b1abe1e2c53081950e8e1a345248427151a1efea9f87bd8fae24423c5d21903291d1e0ca87470f161ed62b18f628f170c143c58a9f0e8e29dc21381951526537c54f924115291e2e07f8747860a3a7c6af8a6114ee2a5452489a3143227843da8747153e1e2c4be901d15191ed61828a6114ee2a5449289830f1600c454d8d9f0cd91e2e1828a77084e32bc54f474790e2357c524803115362e54546453b8f921f0a182c427032a0e142a28a9b060a10b43a3853501fa424c6138f73152a408c3c58ccf075a1efc54f8e3f194a1ed4319897f153236bc97783e5283e42d4162853a8f1706541c283050e8e14d47b98c270a8a424c5308c6308da29242168a9b084e07f43de82d100a62a443c58a8d1536109c3ec8a9f172a21a45ee95ba8f7b0c143a38535184e06541c2854521262984631853701fa11b42168a9b084e01ec262844900a62a443c587d9134a1ea23c5ca49151a2a4c28085dd18e23c923a3c195060a15641c28351069e0b3c8498f730452008c5ba845288db0e148f585671cce03ec99290bb0082050416781450ff6044403d81db0fb24bba182c3050ace2bea182c559149206541c28a8d0a8a2a6c213866b143227848498c271ee62984838853f0f7a2a7c71f87af12fe26045ee8daf122611b404a824506be0fa43a08a931972462c18287c28e833df48f787a90432414a236c195070a3dcc61390710f7a2a7c21385451c7e1ebc4be8c5b14922a348498a6100922a6c236822d06ee34d2236cc2718c60e142a2835f08ce1d0484786890c1e1d1a213c78b08da2a3c2b18427032a318c3468a951ec629845aa8a9b0b1a41c42168bc315322694212908f0aa217b42f79261200223d24d2c56318c61a34838902320c60e1404a8453134a091425e835f16b254ac1fe82f524c21b0a213c19508da2a3c3c585631ec629845aa8a9b0b1a29dc70d8a9f1b7e2a54838868d1f5e113ca31952f2b4e109ca95946d1c632d0c1b34e1b832a11b4547878b0ac63d8c5aa8a9b0fb22dbc3ce8e1a99af1f5c546478b95261e2c54d8031153e164c548819502021a442368a8f0b1a156493990130be64a7439d8f788f172a4c718878b0b4e164466b4e318b52165466bd1e1153d2c4e38a95d88f171e2c546497383ea089a3c5ca930e9606542368a8f0f1647ac718943d0e2a2a6473389518f3a1f8a3c5ce3108da2a3c66b8a930e9606545248b130a02268c50c89e114c250f46d680490e4225cc48b88d512a211f43c5936f1c6d25ce1bb8049061e073c41d8871100204bc5ca897310d60ce43d688a49c6311b45478a930a0216344a78955119e244c6af8a49039e181c2ec9071211e10b47c54d5fa4e6065266bca930e3e335ca1e8955122606547e581cf24e6292266bc74b032a2c4e34a942a88db147c23685f70b1e47849a749518bc2357a3c5c5011b424df43ad8721102e4732236c195152611b42ae878b152a1a34631478b832a11b4549855d212629845469239153610fc4a881950aba424c53092390f162a6a4a8ca9f17861664425ca990f462a423ebc37700922fc47188e87172902b629680ad025511b60ca846d151a1a3454a843f0d222a6c34a8a6114ee36fc54f878b978619b63ce8a9888db2a4c0ca855d27ae54c454f8599152217a460a9473084f065408d811d048a51fca4586830e224984a424195832a02c45488a8f0f16109c2cc858f153e2a4c23687d908570e1470f4427884e2a6c546819501621e2c54b842b152619b474281038ac2040a336ca8f1522144c524953f0cda243c53088eb0fae143e18d852a885706540588a91151e143c1c2884b08560eb48b5913d153d10ae2878385084e2a6c5468195151e02c454885130f16333c1a792b903fa08740688a6121b210ac08a8a48909725f462d8385084e2a6c54681950f162a5c38c87cd07d215745fa9515285a31b45248a610c3f07f45ca450f884e2a6c0ca8a8f01622a44289878b14ee11b454f8e6b195e25f44c188eb10023304524884b14c20104187836b12ae1052213c78b0d2e109c5dd8a92884f06540588a91151e00c454f85990a1e17749a18ba111d624344be87cf084e180a287c195151e17dc0588a9100622a7c3c5869714ee34c40708f2d1491109e200916a83bf163c6a9890f121a23ac5ee88a12b91065628781df0ac60654aae9540832b2a345898a61032a29dc1b581df0a1e1f6454f8e6b07c21e2c90a90dd0ac62d4c54d8a492a12113c2268fb72b4e341c08e84270cc6529c0fe91ef172a418c43480d112a1109e3d1856316a61e3432e831d23de491c831818b0c4e17b4a5084270536335c361431d852e0b540fd82ed063906563c581df0a1e158c5a98b13070a0654020861f248e01e411281832b4e333c1a8844d1f6e0b1429b8095023a07ec9f782410c4e17b447a5215952e1e2c0ef856316a62a6c28787190fb22a7c5898a61061e2a64ad1932e8a1f) (ReplayFast.packedGroup 6 0x1f404183f3038603447da8835024d0a4e03d831305264a1a7fcc0770a16130c84a4e67a11e109424041db82862c647b387ab1d2a4a542c981cf195e062e4c0891320ad050e3d58e95252a15642b0855d20263a148118d290a26073c0ef8f67070a024c82b414193c6399c9c9824f071604540208143028206c40c581db0fba1e5a733cb191ece1eac74a9295034a3a14a8491bf20252c663d58e95252a278c1c28c27173e1f74abb8e670082408c6f585dd0b262c647424e95834a278c36287ab0162156474a902320664ea429f95771cce034487591dd1d0a073c024812f106a22b47fc8eb0a1d706944f193a90ab25404a8450c58ab20e2c1c29508a17715643cc8c6307165422819c1a501621564362805313c63a543d58b6518c63d6e0048eb18f4e065274acbbb1c67014c7be4e1b8dae364c83d908d172d375e2cf8e329b5706948774d7f8b1a330a5e4cdab0bcd1d1e289843f232d124e37186d515bd069624984670e8e069408e8367047e55dc33e8df306c2026c6eb846908b62f247c589e30f56386c939888706923a147b3902313de43ac0e7878f032a1e9c2a792950bb235fa70dc11d06ce08b41b0836913c61b143d5949d0f0e259c4b68bdd17e2234470d8e852a2a3d9c1e283ef27aa057c06787a701de4a548b590129c37012412f90c508f906966eb8747092611a422d8f8b13c61eac5a1801906ce0d7c16b8107217604541b486910d263a14a4e957700921e1c606896d12de2344605847d025a06942568bcd1c35375e3a3849308d2116c7c589e30f56375c5a1801906ce0d7c16b8107217604541b486910d263a14a4e957700921e1c606896d12de2344605847d18021f3c09684ad253e386e0ba90b49baf04744f187ab1bae49cc44383491d0a3d9c81183c521d639140ca87a711564a545ee95829baf124c2338747023a0d9c11f95771be602d41b083691f161eac3e785d91bae1e9c0af9295019e17740688f5b2045375e3d5949d0e8e04741b3823f2aee0d841b487871802065c4b8880112ce2f7499e8d690f5a12cc8c04747892611a45e489e30f560fa474a801907f61d1c34886930cfa5274abb8e671bae1e1c181896712e22f744008e1b0f5a10323a3c4930f5611a474a8019036a0fec0de811d07d2119c5e48f8b13c63ac411f82452aee399c05a80cf01a23d6c81189ef0e8e1f827adc11d0a9e065c3d585f72a160d242ab8e85293a404c3c28c0d12ce042c5d0882f22d230043e789030bcd3ac65e486829d2b0fa45e482d7048e0fe43418dd793c61eac3498dd70d2252726ebc7ab1cce2f243c3896712e235a45ee88011c3630043d684b328a642d23a3c8870e8e43ac7b34bc199ca2f042aa4ce586ba1a22249cbc919ca408c2498555200234f62f685ef0031124e4f18bc91ab255dc7c587ab19ca408c7338b57293a1e1c4b78c0b12da2fc44b38bdd1a362bec7428049020e047408d812d0d1240041168dd70032097c97f90330812404c249916b252933964f18bc90f56339469e949c99cb278c5e48ce51ab31a4c7ad4ce59f162f243d595771cce1e1c4b78c051816244c67285552002176487d8d5b29623ac43e7929507e6164c6ac90b499cb041c08a8e951d092f2667289e30e762f2481185ef023a1552672c9e30e7604743888ce497931eac4f1873b023a1c446429295179233963e6867f19c9464e0248e9ca303103418190b4a2a7057c1d550fb8be617c400c50ef95ba1b3c57350eba46e278c3d5869d21d64ec494a50eba1d643bc1b68e84a1df278c34e90eb1d0a28dc9189012a1d74e4c4f146ad8d5a15ea86ed49726fe1f7434e9500a19f00240ca50bb88ce11a408e947f0235010e2338469008535666ac8f4ca047408c56850b5a0a62b7c3728b1ea0a71b5c367944ea0471b3c56a501395761b3c55b4f8b95561b3c5534ed7a3265452733ced725c2399c53a837906d6527454580411f15399eabb8ed706f20daca4e8f670082404a0a2c0fb0ace399c0a287dd219d404e9708f8b9ac61f746f54ed79dae55dc1bb8e849ecf511c5404ed794ea0ddc52e4e8594ae1b3c52940cd92fa30143c287cf159a177456c401f819a06cc00f40cd819a06cc0104e3f957644945644e1b9662469c99e4d5f8aae11a42a64a138c02180c2568a1299af33248e6820b0cad329662e872d22a531c64b6892d1bde25c44008f6712cd2e1603284b3095656b478b93c496eb10fc3bb914b197e082410582031dbe201466484b3095a14c423f80e100952c4e3c08bdf1c252bee2af8afe934b1cb45c249118bca3b5a47ac72f23024a823c5c63118222f7445a8bfd06621ec2213c3c522d50c1632590fa83bf038469841958e8e2a6c2138195151a49cc52481df0aba3d8c53083050d1a4f5c6318a9f0fae25fc9624305951a1d1c54d8a95060a2a3c21f819503be15747b18a610f16109c5e18ca52b9a2a620efca8d0e8e2a6c0ef8a928f830fa4022478b8ef20c1421381950f162a5434687c1152648149eb855d2a622a7c7b18c63189e39ac5a08a7703fa314a3e0ca8d0e8e2a6c0efc4270a021f0454f81df0bba2a443d18a990d921c544b441df8e8e2a6c5468305151e1f0454f8d0f03be212a3e0c74715361e7454c879f16251e2e1828a8f151a10fc322863315321ddc3a384270a5223ac4be95bb2b991d1e3a38a490f16)) (q (ReplayFast.packedGroup 6 0x9bc06883851fc60d441d681fd22d6260448987cf0c060fa40928c4b212105de487897d02ed111e2ac85610aba032c0808ce3147e14042ee80af121e243447588cf17ba22843d987af1b1e289c15e86df1bf61464ac985130f96111c38c871f1176230c7664dfb875a00bc2be857b02e2106c6fd8a21207937ee28090b322d203447f18a1514be019c02488dd08fa13442454ce3aa4a2a845258d57121e24344758bdd216645a43d98a79191b03447d34a3f947e293478c955b14c928fe2898529174223ac486897d1da205de3d987af057a462c2ee8d531402270c0bb44bb8202032c2b0855d1da2552c56541018aba2b5c08086c915aa12ec3d18ac28977157456b81010d922b54534856114a2156455a84bb14fe2ca43d28371147e065225dc55d15ae04043648ad50db232343d587a5032a12ec6894bf78d1a55b2080c55d0ab22ad406587ab0ac21ebc4be88eb02023db43d18ac30a2654e4a888b2909771f8c77d90f08203157406587af12fe36bc56b8d2f14d1032e2ac855d0f5604049a38ce3123a1b2438a80cb1a521e9c0ca84bb17ee29a2671c55d0ab21e8c69441018ab2157469480b102023d6c25dd1231a51032e2d1855d0ab234a4058925929de3da44438385157a032c95986d90f46247495f894d19c5032e2d185590ac2157469480b1110e2af478c858d0f561e8c3469467123a12eca3286c90b1637ec0658fa7875a3f8a7b4cf5b1a513c0621c865281e303c40674e578e2a288a5cdc3f11e0126d64888817226a3da2305caef15c218cc405860b15ed202e2b185c50fb21e5c3d083890a720654538842d12ea08245cd460b95de2b8431995b30ac60db40a08cd112fa247c447864f085a14fc0688343041229c41c48f6310162ba2263c195071204c21a4c5590f56395c2ac854f0aa213ac2638fb70d1a2dbca4987e3069249b400c44c78ab2153c29c89df1ee2182c2e98079098e26d27b8c5590d1a542272bce570a7e277c633935c9caf113408d4b7d86a208945be834e9bdb039c0058f709b2f51dc7d5876e99ef3abc332866103ea1d746cc4c258e221d4472b86888b9f27ac1ed89eb044a0d4c4f582250b9e1c2429b8666984753ec3d944bf898227ba137cacb2b6642cc543422b9f22157400f84bf0456183c2e185c7168a423c83490810a7d08ae838822b084a418c7c8801f08a601dc3f6935d1f6e09bc25f42958f4a2a12137cb45069217b45a1836306ce1e34a49422b9f22007c83180d120e210b425f87d90aba3e6c3a085ed0bde01dc03a81910032114c011822b04de1e64a968389200a517414a8ae515ee29d49568bc3131b1e945794295931a29ac6cb8ae1061e1e9414a8194931b0f1467e898d15de1e949c2498d917a36fc536426f81a201443c6826f0d2a342411d8277200a51740ca8301052b0c7c1d783ef06da0cf4612840c84df3d4c0688c4f0d46400413787110e7e51ac1d5943525c20a540ca44bf897e3e6c2ae85511d8e1e5c1c4835b26ee1a8a3a0cc670fda4d2a33ecf910aba41c483191b90c5e4a6cad344bf8aba1e5c1b48ec7003e3e443a080d10712076c35191b908d219f425f80190a960d9c1f483f9032a26349fd9070931b16342e28cf71846263436c82948e831574841461395ee44dc5794295936237b200fc55d184e15744fb8f9100a2007c7cd85510bda17bc3098019070a318c14a86a3048e162417e8688852b08ec92582ef04ee087c10a807b0892046a00fc55d18c61f642ae89f71f2201443c68fa70c2614fc7be8539168a47bc00f81db1fbe1a8c6af84670cfa006414a809507f21d027efd35927f208ec11b92fe852b47bc3ec84670cfa025414a87409f4f3e4484085c3097a3e9c2f685ef0a9650ea611cc2314d53e9e2ae89f7168a3f7c8684fa198aa572a7c8c55d03b6542c2f6944c9f17167c407471d8e3a3e4217ec2fd26153a9e1bb8ea691b71b2446d4f678b322fca74ac59922e937b65438ded15023a1636c91b69bdb25f46028ded1e362a226f6c98310020e5c543900514be49cc7358c4f1bd9399e34a8c3c986330c46c24c71a57e24a45018fa120f531763e28c339252498a58cc5d9211d1f166088bdd0c9e1ebc21687c4912f1f742b1879a8927159c1c590dc85a71664169414182823e2a149c3c90b52330a0edc5ef186505063d58141293a1e0414983f30f9e17942f092952046076c4338e8483b706943d58141293a0a4c1f987cd257a1b946d5907b06f635a40ed42939b561eac62281a51b8225b449689a52736259c5ee8493216a01541e4919f0f66404c2cf85a9252a408c7b785e90aae093c14988971d09278e1f99452912f1eac0a0949d0f5a06943c18971100241bc6e08dab12da24b49cd896f1816225c4f1874b134a1f2c39192bd0f9e1b941f981db18e223d60e4817d190111661c190b885271eac0a0949d034a0dec1b78e851ece093c149915c83b736ac0d287ab028252746e0837b0f1225b449689a5273625c4400896f1816259c44b849313c61d2c51a8adf163a3acc47a888107e6070c3e794070825050e89087b2828306940a1814103b6093c149cfa715fd076e0a18b191ece050474a8dab034a225c24989e30f563a141b681db20461f747fc84591f6e399c3cb90ed020e04741ac85d90bda0d6cabb801900921ea462e82d7052605ac2e390b51b8a) (ReplayFast.packedGroup 6 0x34d2221c7e316dd034e069834915ee1e7c11a8053088654147b68cf10f422a6a221c05301a60d2457b879f046a110c3d090f109760652221cf9501a60d2457b879f046a519428995b300a64f5c8588f6c86930d24a3280d32b66110c7ca80e11472270c5008a31078a2a6c3d391b10469110e02983850f5655b21a4c3491f2a014c63183491f2a1eac029856320d50d262ac80d300a64cdc3cc84c70f4e1eac3c987e3078a0cac70487110c160d246cc40d381a649cc99b40d380a61c542218ad501a60a3e2ae8c6281a70a3ca3287152a4e034c579871f0e423e54405859915921e9c0ca8d9d063e03841b68ca91362306445587bc90173e5414794652a4e1c540698d9515e50a3e38a844315aa014c2b1879929061c540698af3266e202c7ca828f0e2236fc6c58f43268236643d38349848a0d22405c0530e2a110c56a856318c50a3e029871508862b542b18799070a0a3a23cc3c720690a3e029871508862b542b1879906d2549c0698af3146a26fc4fe871f0e423e541e2847912fa260c4478801205e1ef440582350b3a217c2cf8b1f1b420234583913f10f60fbca419207040a003c14782be90bf0fcc0e1927090172f6c06889b11d611ef63a786df0dc2506484e81c3163d11e638a80d315e60f1499b80530e222c3497a86c50e9a39ec092845b1b32198ca37842d04ca07f45378b95009211e2221c4432a4d14ee18586e11971110e2fb80d300a61f8c22190f11f29110e38a844314de034c5798dbf271e3d0c45688af18b6233c6d7946f1d1a282a221c0d30bee1f8c38a80530496520c3ca40d3a66e1c4473380530f3e034ca828f6d088608d42ee871514de549c99b946f28623d0c3de94328887014c069840387164dfa069d33724e61e7c11a94650e2a4cdca9380d30fb23db4a0e85dd0b1e180c48b88010f424d04a77922514dd034ea939465266e014c3c9879f046a1c542ae8f6d28de17742c78fbb1e8609fc3df8a6e80a7110c0698053266e1a347a1853b0e2a18cc20187d90ac6202c6138f948e17243c38544039eda014c3cf84030469207667881948a774cdc22180d30d1a14ec1158ad48a774cdc34a80530f3e1a347a185f724e614ea385c5dd061226d49968eb68887014c3cf8235266e1a34289946504563db4201c5dd0f42351c0ca423595961c5456440d3a8ca1c2c70480d3103a295a069d4650e16014c0698f950f4206541928779266e1a347a1946f087e1a54335879f0e2a1cac4e18a392b662b2c5388049070a100c1d68013093e0ddc5918a3f10d222ac4668cfb22f6237c471806710be08d42214a3f98222e84a758652903b4cdc3468f43155610fc34a8a6f15de1de40298eff00923e543d0838508060eb49a08377061e103445688ab119e53b43a6847e8e17519499b868d1e861a54029879f1c121c2c57789fd137e28d45648a6f1556295c21f881d18222e8445a95cf0a5a18d431b80d70fde14a406f8597101d207699b869514de2aac7048a5700921a347a1843f15de21a4466847f08f6116c1bb8c248e17519499b868d1e861a54029879f0e2a18cc4e18a392b662b2c5388aad116a2d1c024843f119a1b4c36894ff03e245ec2cd90488a772b242ee943089771f646788f6c81a74cdc34a868d28ca034c38a8a6f1e862aac77f927314ad034e704947480a74cdc34680d31e8614ec9ad92e10d2a1c545568a7100a627044f98a87087e2af42ac84ba80a714ec38a93370d1a034c9ad870b00a64b844918b2516da25fc40e87af0b1a41c49a3481d81a614ec38a93370d2a29c455695b300921a347a1870b1c6617a47cd946508b63e2229dd3370d1a034c7a192e10e161a54579853b15aa38cca32881d1f22295a40ec7a7032a2aac21f8a6f009217a47cd845b08f64634466453b81a64cdc3468f4315e61a54555870b00a64b8433585f70a761634838891c8a772bbc3908a6f146a27f43d7898117ba244c40e95271aa6462c29d481d95de175c55d91fb0f4e4e0a28cc5930f5e17746bd40d3a66e1a3434a8519147e4d6c99b868d0a323d0c34a8a3f0c664b846258a01138628e4ad98aad14e22b2c3958729193e25f44c0891f229227cc38b8911136a08041038433103633243f783c90b3e07240a480d31039327e51c89c314021ebc4d4859f0b3a26d46644c4ba66e1a3428c86950e2a28fe7a192e115de2bcc5378ac90e3e1c8451f822b1c7d28fe5778aab12fa25fc4bb891f1b5e22246d684fd147e193c32b82071896167c4888b1e989718d43bb8a35137e27f44888b1f0fee2c1c46e8f81091605242bf4a3f955610fc1158aba8a334cdc34692e10d2a14645778af315be2aac5378ac915aa289c28094808a334cdc34692e10d2a1c54ad98af7155a29c45708acb15ae0ddc0e780490c66327c7088593157a25f44c08835122604b430181070bb22d1225dc79f070a1c2c25d87e30f2d12ee2b18e330f31111e1c28c7082ef10fc4f941258d1a1982080c12502ee040448784ba82ef04944c08913097504060928acb1546299c08085010ac2293c02488cf08fe10b462d855d0f561564aa780cb0f5e1b1430f8666824b040406585590aba158467181252b3e29645268d53121e2434a5588eb17ba295c8b487b301a20eb47f187a5163504962ac85610aba032c0808ce3088e29c455e85dd009205dc4758c5b22d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc43b802b1b6e030c25a889711360cac4548ae313ea3cec1588fa91c9a54841d28add017218f431d87f30022210c414887b1072262e8b580e691532f741dd87b302fa475c259802b112e226c18f90891a221fd44098843105221ec6f6936b0b32262a43bc0c3183212d46668af4818712d444b889b18322f741dd831f23ae1ecc712912f09663ac428f88770ada167c0618db7068200ac06887f5102620a443d8ded06ea335472540c390ee226c5ee83bb0e96389489787b323ae12cc44b859f005a204c43d8ea10aea217418f88b5018622a243bceb10a3e2f741dd87b323ae12cc897889718320cac7a18f5f005a21dc1258373001238ac2fb8fe890ef3d0c7af8bdd23ae1b641dd87b3225e389444d88769e870e5c19587ab17ba12d43a58acd0f464a02758cbdd112e12d47b689c70e962afc83a8873107a384c75883bb0f66475c44d8c19063e030c7b48f4306813db67588bdd0e96475c36c912f077638943d9889b1ebe030c43bcf6902e6447c75081e322aa21da7b4c02d17ba475c36c83bb0f6612cc8978e25112e226c18f87f510263a34421885d10f622d41078ea1018e078c9b8498b97ba384c1dd87b323ae226c18f852301b622d40a981a113153d7e5ee83bb0f66475c259912f1c4a225c44d8c19063e36dc1a08375005605f43fa8813108620a443d8ded1e87148c06d88b5131620e61fa83f71072533a4c5d2e917ae262c41c4eb197ba0eec25a874b0f66475c259912f1c4a225c44d8c19063e15b48b5859f2a3e26ac4f487f51026203c414887b0186398c6db834106ea37b2731cbdd07761ecc2cf91d70966225c44d831f1d62398a761cea925d13a861dd831f0742447c1708ea89cc73a3445a4cd58b1a418ca8f4b7397ba475c28f86d7077633443d9858d096617dc44b8c19063e2dcc5a7833d1c563a847f480d129b210b4761853d10b6159473180070072275466a820e9cc712cc44b889b07760c7c7318eb11169398e32086d71cc53bee55b859915892c2650289c71611398e44d8ec30d66398a758c5751da6078c88f4e639cc60e92746c2bb24be22a2719c4ef292533fe2b18b52931702240a944b591362f7418f8b0d07de32bc36292e917ae0a0c4c58cff0c8a050471984b51d622ae405886311d1a2aca758cbdd161a33fc32281410f463ac270ac7990a7a0da470a4eb197ba32bc58686c511360fbc9748283131633fc3228141096a2f5c77d864518320c7c19583971fda3ac48fb4efb93163b3634e9230896b1a443998fe11e1254cc03c84b505da548418c4e3398322f741dd831f0a3e457c654916b0f4630645ee83bb0f563fb456191fd2a7533fe4c5874b17ba32bc44d83ef17ae05cc58684b30d8a0c7c7d4889718321eac67f8b73169e204c0fe89410dce1aac0a08f231c66147c058907b254938ce5ee8b0d13161d2c18f889b07de3ea465784b3112e2f5c0b98c1919fe2dcc40989410dce2d3c97486b310ba078c107824b00ce2404699cbdd195e226c1f78bd702e62c34259831f000a22d42fb85750b5d33fe4c58bdd195e0cac1b4836b19fe34cc5328c4f14d6159c7e24d3397ba32bc4c58cff06da0da434e8b77149a303c5294cff86da0da460c8bdd07761eac18f851f22be33fc699930114a21f74a1b4d33a3fa53ec5688b35016133fe1b5832b189e29ac534856916a5262e5ee8caf11360fbc5eb8173161a12cc974831f1f52225c60c83bb131600ac05c8813101e332442e887b104e20f467f8e33161e34cc6db836d01ce3d9c2918153011220e445a4d3383c634cc1074e33957a32a4ad94d33995e05cc195839704964e149888ea901121c840a9857111ad33fe5ee8b0d195e12cc44d83ef17ae05cc18f8fa9112e0eec60c92e9131603442c68dc493170cf41a0836b06da00b40f195b310262c3c67f489798322f741dd831f1a6628844c58a3d161a32bc44b86c50b1a28e45878a2d1b8a034419e834106d607f49b48a10912f34cc510898b147a30645ee83bb0f560c7c5868caf0d8a16347198a110d3a3714068833d06d20db444b8a0d1d6f159c5b24e3387de020403f807d00b2015402b897506d628b45a781fd1d023c8c58f907b1455262e60c83bb063e38cc068898a9d6318c4746c575116938ce6998a2117ba0eec3d9858d0a8210b4719853d06ea156c5064e67885a38ce3c18d8592da23447bb4d3397ba361428f8c190b4616645148a251a6628f40588e3301c238fe9398a0c9c67147c058808100fe01f402c805500ae0eec18f833d06820da47198a0d0ad23dcca27820929de2842719c3bb063e32a2699c599144a168c51483bb063e443c4338a0c915319244544cd586e20eec8178cd51f6634cc01f896d11a23e3a384c709195d107620e8f5e9c37167c6614dfb93223b8475145338a6e14cc5be4b8997121d6a384c58d0a85197e3e3865f01fa1c226cec6371af70c9442a4cff90ba083a671cba127fe24aa651c7f5101e210c3f7841b21f1327e08a8367048e0064646c55f03b5312e36a8e1a985f1b8c651937a984b07241e4814297b708241b583c5195e44b4629897d0dca0c8c190888f21923f725b8c4c710dd2d1e07d8b7c936351246174917a2d632348b4480b839e0ddc09647bd8a16170c84a460b871e391a263c3770092073c2808c0b16da244c0978f252a7e034467f44bb96e2) (q (ReplayFast.packedGroup 6 0x28f44a08a4116fe262c5164b7f86e608244e08c3b1ec1262e02b808100b201fc02a807d06fe2c7c44b8a3d072228541b989411482262c51c868b0cca225c51e8391142a0dcc733498b815202ac364898a92830e4450a8897147a0dcc02b808100b201fc02a807d06fe2c7c05480ab16fe28e44a0878312da36bc4688f77085a199c36287150ead2dfe1b980570102016403f805500fa3974a27820912292506040807f00fa016402a8057289e416c61d8d9e912f225c520803114720dfc1c88a1500ae020402c807f00aa01f458f8941129e247c4678d9f145a1a343598664912f0dfc1c88a1500ae020402c807f00aa01f458f889716e70f141b5911120dd225e040807f00fa016402a86c52056414a1c8c37f112e28f41c8835106a60da41d6906f115e36bc5b94391912e28f41bf839116e725044438a3892831d2c069901a87230e4450680d1014a029c4a788351a090e461bf8897147a015c040805900fe015403e8b1f015202ac1c880fb0a8a28745108a3901a61d644a7891f20ba28b434690b6912f0de444b80d1014a029c3c0896f12e2302c400812f141a348c1d6906e912f225c506837d0f320d4a44bc3790f0a25c4400906f075a0e0c1aa4799875a301c83746b3885a3dda217ca29019607e21bfc6b306fe28f41bc842f145a1e6451c86ef1e4607f448a4799815202ac48a878303fa25b43318daf18bd10be1bf8a3d0f3a290405480ab239e25b46d78799085e28e23ccc89706ff1e744a08a410152020403f807d00b2015405580570f3228a44438a3906fe513c36c875b129a2f747428a2714321e9c512437f8f321e7452089410d66221c51c8a2904962874020837f14423c3450687bf0b2622a63d18a2486ff1acc3ce8a4112821e6450e8887147228a42d187bf141a1f8c1bf47998d6622a41b483770f3215a450648a9928248e451c879d148222a44c2d06f076a26124c5cb890f0525064a08a39142a1e7452080a9014e0f141b588a9082925064a0898b1e5228b24c5ca150f3a29043598fe1045a262c1e28bf1115e0dac837498b841202a4052825a928307f43ce8a41142a02a405383c506d6250420a8a3d115612d44c2c7a5143112de377900d0e661e8c36184b723da3c224a0c373122b1e0c5bf8f6091531acc05480a5115a22bc62d8daf20362efc12f4897947a0de435980a9014a1e0c4b68bf104be08b47f046b38d66225c51e46b386f21aca44bc6b310ef0ddc71f483986d62852359c897147a1a4451c805700b201f403f808100aa20e4a27824b0d6652d462d894f11521e7452046b3912e28f43488a3900ae016403e807f0102015441c944f0152029405586b3045a097c62d894f0f3a10bc52046b3912e28f450e86911472029405586b310de316c5b6894f08fa116c43b46b3912e28f450e8f6103fa1aca454c0a9015610ba359c0a9014a029c0558ccf21220e145ac83ad07d206e4359845b08fa2354400840a912f20e412580a9014a1dfc3c1896d17e2234412f822d0d52029405587331f0a1a220ddc4670d1215340dd855090ef245480d48398d1a28743458839147228f405480a501561e1c4b68daf17e223447b0847f03fa10b462f866690731a341bc8a3c8d671a2493083628aeb264450643a5a5f252ca0cdc0051e7d05ce813822f1882136423040c7a2ee180a061c12b033604ba05ec0bd0b3e167440940bd8f661ebc1e486e310250226386870126e500462168542800b00440618bdd07761ecc60c832b246e393400280bd074900460618bdd07761ecc60c824b00220dbc715401197ba475c1dd87b3096600440168897063e3a3445a83ef17ba0eec3d9801111364ba45eb81e30aea0222061cbdd096a475c1dd87b30966004415d802d0186225c44d831f140a0fbc9748bd703c605cc40987f51992250447f80c7116a15d476f8089049634ca0d0cb430d05031e15d86490d661b9a044c01117ba475c15d83bb0f6612cc44b802d102621ec407885b0fea210c44d831f041e33449b580c702a602240d08ec2874b38ac18f8897002200b45ee83bb0f66475c2598e8d116a0aec409887b0bee226c60c833d0a463fa41d28575000e27a45b9936a817b00445ee91d705760eec3d984b3005a030c44b889b18320c7c4c283ef06e62f5c19e8e2b1e7621dc29180bc874b00445ee91d705760eec3d984b3005a225c7318f8a817b15d47f4401198320c7c1dd8341005636dc061889711362f748eb87b3096605f40088645017a20e43fa8f3b108620a44548375116a1acc1cf83a5034202e44c58152915312d444b80c317ba0eec3d991d70966306418f834100560044322817d10723cec6db836907de0dac83d8a73166a2baa43bcbdd23ae226c18f88b507de1acc9744839863e226c5ee83ef1f5102f660c831f07760d045ee87b302fa475c6db84b5112e226c29180bd10721b5c1588fa9074a06842ba81531082209c073837515e21e8c5664839817a148c0be84b300561fd44148f2a8fe7046c067401198320c7c1dd834117ba1ecc0be802b1b6e004429180bd1e562f741dd87b323ae12cc44b889b063e208c414883d0fea0ac47d483a507ee15d40a9401198320c7c1dd834117ba1ecc0be91d7096600ac6db84b5112e22d4008837501aa281457190e927c1004618f88b517ba475c0a086ab18320eec1a087b302fa) (ReplayFast.packedGroup 6 0xfc01e8a0506de1f840a2c78512da24b4604879d13f902de01e8039007e02dc4fa814502c2280445e8c3f141224bc49887d916da21c44f892a313b203fc4f48da913c905860a280b713ea00c43ee8a09007a00e401f8c41125224c45ee8871195e4a8c0658b6513b1051605b89f5007a00fc4ee814514021f744f8827f0e4627f46208031141219ac4948bdd0f4a27846a38cf117e617644f680cb02c2318a13fcd130f9606542ee842e828b02dc4fa88bd0e3228243d08d1313c102de0a280b705e627744ec803d007e0dac13f8a010d2e2eec00481950d0a30243d289fc8d0b1a5c5dd89f113ba28244948bdd195e164c217c7a713d909fe01e8039007e1c6413f4411965e19d2179c14513ba02dc4ec803d007200fc0188a010e320dac13fc67503f32cbc69a4145816e276401e8039007e05144f887dd14021c6433a893110e234d43e6837707d254544ea41458cd605144f680b10ab2463c3c69424828b17746c989fd0f4a351c4f040b78d3602dc9d189dc816f303c4f4827f14121a6c7fd89d5188e56844f840aba5462762054c23f24b60e0466c40a5959600c456640a191ba122a040d47b161e3bea03fc665084a2d0203ec5ab1ca1015e02a80291012013a02ac0a5147a02845088389014a28f40508a1100aa015c02cc0ff0ab249a202bc055145202a40528a3d0142284451080b1144a163c50e80ab03f228b4487890d04fe23ac5ee8a4122d245ac65780d1075a559450a4055816e029451e807d00fe015c040805500b202a451580a114221f643ee855d148228e472388bd289d02de0528a3d00fa01fc02b808100aa016405480a11422380c5ea8a1d289e28840588a250156387c51440ab887e015c02c80a10156163c8ac8dc88153028450880a529de28f2053c5cf0a82113c0098352814b029450a842f0f0a25c4400906f028a0ebc1798a40814b029421780b70152029c4b888010722104a05bc42f0f0902962178a0d014e02940508a11016e28b4a0d80d1183902de506832b085e029403e80a700aa2874208878712de302c097812d0e6e02dc416810a8aeb306c096442f80fa01fc02b808100aa01640508a1106f628341b78a15132208fc515822d2a2a0fa42178a29182e24b45018a35179e22a2217c42f06f6283223bc6c9287110be1b4842f06de2852217c0a11f422842208c781087e361212bc0fb23d2087c91e40a1814228f41bc807d00fe015c040805500b2095c51580a1147a10bc2088a410f0625c440084770e46261451a4477814228f4217841114821e0c3e683e9015202944b68bf104be08b44b888010aea11dc50645759322051450a4477815202940508a3d0f0625b45f8825f045a25bc60580a7139204b2217c07d00fe015c040805500b2095c51580a1147a28e438c90ab203510460508a3d16ba028451e8411142a1e6405280a1147a3d840fe80a7069a0d4c1c180d1183a2832208c24b065610444b68bf111a23d84a5a81fd0dfa3d3c7bb44119f8202860508a41006228e412b807d00fe015c040805500b228ac38c8d1305e71e8450c425b823a3eda0d8c79d01a5049e0208f0c815f159c7628d7503625242050c25b142a049c51c807d00fe015c040805500b2095c51580a9014a028462d80af0e323e443e68a0d07d20ddc984825e815f02844678127147201f403f80570102015402c8257145602940558a290e32406c4aa8913143a1f2c057847d0bb2289422d908f016102860938a3900fa01fc02b808100aa016412b8a2b015202ac050425b824e28e403e807f00ae020402a805904ae28ac05480ab0142092c020825704b60bcc20880b1049e3e446ba8ea515fd104612b82f304b6092c020955d049e3e446ba89df217d0bce12b825b119e20d450e832b014e28348328a21131e3dda12dc835014a029c2b08559141a28841b89440828b0f1483740a1929e0282049c5130125049e12b824b0152029c12d8a15024e0da41bb8a0d0082051451080b1144a0bcc8b58983100210441c8c3e92a290bce1bb8a0d06d2095c12583ad199e37ec0c2c1f51321049e12d8a1504ae092c093906f27860eb41da83e9143200866678fe321222fd40fa82492a6e4d7417983ab0f4e0614010412784b6049c456437f870a42da093cc5b106a285405480a5014e3d8412f81fd045a0e145ac8351020e0344093857484b7092c195836b078a41bc4568c5b296a096c51a83c506d641bc4568c5b1d0207f47b0425b878a0dac83788ad119e316c03e807f0102015402c8b730d8a414c7b081fd0d66371a12bc257122a28f212bc37f00ae016403e807f0102015412b944f072207f443b80570102016403f805500fa2c7c05480ab1ec221a462d8c11129e452452080311472034c363875684af0e440fe837f015202940558a1d122a28f434682571472034c4a0825b045a1a1422d92452035095e48a8a3d0d1a2eec48a8a3d085e0e440fe8119142a262c12b442f823220e212bc119142a00c4520868d143a02a405280a704ae08b46cc868508b611dc21785590ac2243c5108a0d106a419223bc119142a00c4520868d014a02ac3c9875d0cc20f14216906f115a233c23b498b945200c4520886917ba12d450c87a72b06289248ac39103fa0de448a49419b12406a44bc107019d0e4602b808100b201fc02a807d06fe2c7c1c88a15112e))) (q (q (ReplayFast.packedGroup 6 0xfc05b89f108f604ac21680d10106155c0378543124e2822042c01f140a279400389f9010600e401d803f022a27541bd80b70f1227c44b6896f11a2302c23e812b09e60344234811d0a961524037818f0032283c3ef4083803e281401c803b13d2020c4ec808713aa0dec3c2896d12de2344605812b010a03444ee941b13ea02ac4f24087810e020c4ec89e9000e27e44b688d113ca02acac789f4815700e401f8f88810f007c3594083803e28141bc801f140a1e0c4f4800713f200f401c896712da25bc5ee8bf1181609740fe808313ba419c04289d51a6a280472e8a0922b6109c4f8886713d9021601c803b1bd1020e04189e1007200f44b68bf104ba07f4468800713f227a401f8d3507de28043e6871113ca11ec21f89f529a61a2c03f408380aa00e401e896d17e209740fe825f056625bc605896717ba27a400f8a05010e020c01d8987010a54544ea812b025a037c068916f1412202c20384090f9e1ec4661916b09662f22042c00713f200f401c83e907f20fec00c8d3508d2280439d8bc0803f001c4fc803d007200ec01f808513ea279405589d504e627641bb801f13d210fc23d88d5107621c44058d3513e22d5c500401f8156275413989d906ee001c4fc801f13ca021401e80390ab230a4500822b1a6a2dc44f84273800e53bc4fc414581c24652055c00724e627e200fc00713f249cc05580311402001c4fc801f13e200e401d89d51cc2235441d880b29de2762055c01f13e202144fa80ab0ab215844ea89e5141227a42d1800713f2175c5008887188e2772055ca09000e27e40a28a0101563d8c4ec40ab810a27d400389f9110e277405589ed225a1e8c6d540ab803e27c404289f5000e27e401e80390b2632bc4be8c5b1ec602aa0a2c9e5141202144fa86d90e96007c4f8851913da3984467894f19961e8c069401f810a27d401e8039007e1f743ec855d140228240a289d91b7e277400f8f9113ca27a44ea843f06ee12ec23d4145800e3d8c4fc4085800e27e43468085297e0e144ec89dd028a1e3c13989f10fba1f640ed952f14022824a308b430d060d9c388926123221b244fe4273810a0e144ee800713f249cc4ea94bf13b21a344f280390076202c419883717ba1f5c5008031141232bc25a8593085e06520a2c085070a277400389f924e62754a5f89d90d1a279401d8b6f1d8e15744f489f119ba20cc41b8ba10fae368c50080311411021600389f91ee615744f889e5238e1a3401c803f297e021423d8e61085a280409285450eba3ab48d34085800e27e4a5f89d90d1a3dcc2ae89f116ee275401c803b11aa20ec4054007810a001c335803d007e09fc31c863113fa27d437b81450cea1c4438c8a010d2e3a045dd82730ed909fe01e8039273624c4438814513ea09fc055939b028a27d44978b6d010a0e244f28085000e00e401f82f284ff4e6c0a289f5125e2db40428007007200fc4ee827f071e2794179cbd51f1227a213fc08513ba4e6c0a289f512523044003866b070a0bcc5ea81fd13d22d2c4f24145926221c404280070cd600f401c814513ba55a44ec827f04ba07f4179cd63070a2f54644427f800e02146b189d52ad20ddc4ec4145926224bc605814513d20214003803900763baca1b89d513b2038496a414590e20214003803d00723b1c5ea86970d360da45008d3513b102160428a04816f00e401d81cf0ae902160428145063627c417983e904fe058475189d906d202da13fc145010a0c6c4f882f307d2027c13f920d13b10c6e2f6950a85e741ec4fe8bcf0f4627b213fc0850cd6092c05b824906e626444ee414584fe05144ec427f93ca001c01e8039007e09fc4f8878112da2344496847d1cc23024620867509e628044fe89f50e221bbc34c876a84ff021408a855f2a16076c2ec801917f649ea0b0c38718a905161bc80b6810b275404289d906fa02de003803d007200fc3c3896d17e22344496825f05e630246208675060228044fe89f50e221bbc3b889e509e611f2042c9d5010a27741ba803d007200fc6ec8cbd13ea25b4468892d05e6302450089fd0d3227949a4900c810b1e044b78c0b06f600f401c803b007e3764095831b13e9001e05b8a0502c227740038a09010a27d413f803d007e051213fca0506d20dec1bc89d513b23e84a7a87e4810b02dc502803d007e0212003c0b7140a00f401f8007010b18c466d40078f5605844ee80b7140a202402a816113ba27d400389e9016e28143d5803d0072261c01f87df0d0a1e0c4b3896d17422f745f8892d233e4e6c604877713fa1bbc3d18bbd13da27642cc916b224a097412c83ad1e7607f41a984b11a89001e05b87ab02c2277441680b7140a00fc01e8dd913ea09fc4b78c0b12da24b45f88799113a05844ee8087010a00e400380831072276412f825d27360c243bc8639042227f442b885d0f4a21ccabd8ea907de0ed41cf4839807200ec111941b23d2034409589d4905b2814404c36906f60de44ea89d91f421f823ccc03d007e35446028799188227d23ccc16113ba02dc502827f06f60de44ea89d90eaf088c99246b38f022812179c03d007e460a0b0c0b7140a00f401f836f02c227c43428a010fb60bcc4fe8b8d18111a1605b8a05007a00fc38c8e690f050bce05b8a0506de282413f8967000a1e944f0427f816e3f520b0c0b70bee) (ReplayFast.packedGroup 6 0x345c024838521b201ac083897d025a1e948cf87ff106e2b24725c92d246a2902723c69706fd303e60793c114f938fe111869b071e09f414082ed1326333a607c69b1ff6303c559869b1c562b3c6f48a4f188e2b0c3ee8e31871255b2715c7a11c3f065468981b1806206c2705c7a11c2d37a66f48acf00621e740698e0b1c2f344c0ca4e0b9bd2380e3d08ace9bd350dc5338de9159604045b78c27158e29f496792791bdb1e945644de98d2e39648788a4f14fa37a45dd8ac29bd31a5c6238ec71565371e5648ac31596034c3648cca9b731bdc5bd82329b6f1a2c25b4db59462101a6d5c7030f8d368e0e78377101649340974da1850e0a141b242cd9cea0b320d6d1b9035e06b41b04d89ab3a297214cc01907f23d4c3a080f303220a641d547418e8241a4718845497eb0e1411290ca96b3153c5ac8bf50aa206f47b54d858ac61f746134d75929e359e6a892629a8b046c86c4d339b8a41c406893b71f6d348e0f182108917335c2454d1d88ae101a682c5f52a19256603c895899c708547134cdd812a14f266dc19507de107c83c4cd7916e1e3a66ac4671cf10776a2587f903ba1432664c7112519328e04688830621317e2a7924320d131561ad80ce937301d4a6a82c913712df607d83830ab62df2625c69918770e049014c29846e4fe260fc0fd284201ea60ececf0ccd306e6788a60971b269c39d8f7900310b460e389e484530b44011822893ff1e8454844dd8aae2b6a001c00304a31c6497e87ca8007343c0018c1f126d000e24c8b9303521bdc5bd868511ba1e3c38c89ff28b6000c4be897f1aa230146d78a030f061d540f482510465000e3d887af02fe0abc252856f085e000c24444998c721c647208bf905c22e3499741ab8b6a06ac24c84dd013a46e431341ab8b6a06aa04bc0d3012d305e388928d266d301e4dd8723137d2fee2578bd697b70ae45ebc17f10112f2e0a087ae812f025c5784bc982ae2d0a5e0c6d70daa101a5dfc5f718fe343a5c6d33512992e26086854e89a326a48cf840682e3159c52a40a191422f74a7d8d8f0f5e1ecc2be857b0dc21b7c0b8842109a2019c0504b858fde1bda5bfce1715712dde3cc840696eb24a45ee919f122202f6359840680ab015405e4b0980aa2c225b9c0551d192d7602a8f3a800f01540038ce2965f001c02a8ca2963b001c02a8b74962f001c02a8b84960f015495342d3800e01541694a4180aa312a51ec05519ad28ee00380552289284e0038055142526d60038055136928e602a800717b51c2e02a80070e151c7600380550e390d9602a800706c928d602a80072b5928c602a80072ba528b602a80071d6524d602a8007126928a600380552b852366003805511b1227e02a889e944b001c02a8e5e944301548e6443780aa001c21b4a1f80aa001ca7b4a1d80aa001c7d84a19800e0154a7e4a1580aa001caaa4a11800e0154a8c4a0d800e015474a407380aa001c039401d80aa001c00e443580aa001c21a4a09800e01548634a05800e015450f40b380aa02ca500c00700aa446a4fec055000e4842483c00700aa241a0b6c00700aa05b24fcc05526c527d600394c093e3001c02a937c860f0154003830693db015476a49e980aa4d324f2c00700aa36824f0c00700aa28c24eec007252d276600380551f8d0a7602a829c93ab001c02a93d0939f01540038f6e9393001c02a8db89343015400393b2931f015400392ba9317015400389ce928f01540038946930f01540038fb4930b001c8744955800e015489a494180aa001c7d14931800e015475f48a580aa2292497c055000e481a48ac055000e382a472c0071da523560038f58806f001c02a80368c2f001c30b48a9800e015480e487780aa2392433c055207120ee02a908c9073001c02a8fda905b001c7bd481b800e3b7a40bc0551ded204e02a80071ce120460038f80817f015400380be8c87001c02a8642901f01540038f56901b01540038e6e901301547f447f7800e015478844f9800e13e23f5c0070fd51fd600380551d1d1fbe00387ee8f33001c58b478f800e015458346f7800e015440d46b380aa001c40b4685800e01543fb4575800e0154408408d800e0154046453380aa1fd225dc0551025019e02a806689730154407442f80aa2c72203c05519910bce02a8a3a85670154003880c84ff470c3d741a5834a360a139d14915ca2b04a578cc70ca5097e36184b92a6502de8f7951313410216042853881572b3c5728ac10a26331c6da4087a3de418a042cff908a5020e0de8d1c807f2b2c2cc8abc807b144c2c78cb68077089429986668073269c64a401f8aae491a003c083003e281401c803b007e02144ec8379007a27c42ab800713aa2794606878901a225b44688d6708f5001e041855703b6276400389f918fa0c6c0438115168600644c8836713ba51841fc868b0262278201ec01f140a02144ec8379007a02dc4ea403d803e281404289d906f2001c4fc803d007200fc04389e50f0e02ac4b681fd17e2234469a847b140210b434586648157007c502803d00722f2a043c083003e281401e80390f0625b45f8906704ba27740fe9324810b001c4fc8083010a31f44ea808713ba494492d83e916d1021600389f9010a49444ee808713aa0e1c5e94087803e28144f2836f0f0625bc605896d11a2259c5ee80390076)) (q (ReplayFast.packedGroup 6 0x2f744d789c9078e38ec36b8dec88570f1c4358e3a84b702943c08acc814b10d40ca825b14ce01ac562877f135e10ac0528acf2b0a111c53e8209063e0dac49a444788562b2c0938647158505161b881448857111c21a825b032a049c5618a6700d62b1421595850fb20ddc56783b508d910ae21a825b0e9649e4093842b1585191e3ee842a888f111c527446d8db20c3c8c444358f4a10d2223c1271f222b0a21ac43514fa01ac5628ac90f424a5456781271586096c5338447158e48e456580d31a5e25341c292be886b1e84035929515922b3c12d8a67158a2704592897f1619049e2fb825b08da06540048271156617dc12d8435024e293a21ac06b158a1dfc21a80a5159e2b2c4438ac708da065412d8a67135e351c9e58c4506ee1d942ef85e109b3169c2d480bc88db1dfc21a80a5159e01ac562825b14ce11b453e87a5252a44b2236c77f086a02945678acb110e191a223c06b088e2b1221ac2711566096c533806b158a10d45678dbf14fa2a8c26c87a508d91366551825b008210d4567827115660654280806b158a1b6412d8a67135e1564abf8a4f009213645ee87af206e41042c685a7085e417c29c842d08fe233c4a78e2f199614ee38f878e89b3012428088cd121a253423e8ccb0a7639cc22d84d9163220e2236c06b158a1b643a585f71592371c31987c5129910d61388ab30bee11b43d084348ebb0c3c5b888628acf159ca80446d84b6299c1bb836b149e049c53e4435832a3a4cac2819504b6299c187806b158a10d4a4a8a7c886b09c4559825b14ce11b452792251546131c45842718bee147c1388acf086a293ca7d825b14ce36541bb876514fa06541c286470a8a1a76080931e8c8f0e140358ac5158e31c46f6443584b6040a138c5f7086a09c43bf80a5149e096c533806b158a2a8c2ebc43f162110d653e8aa30a3e17dc12d8a6700d62b144d88103149d0e4e6d6909f1e2d096ea77877f04b602940358ac5158e0e4c5598aa30bae10d456145d7958e175c12d87d925d9175e55185d70aba2b0a2ebc25b0efe01ac56283931566029421ac6471dcd096e12d8acf019610d41c9825b29f62b3c0358ac5117a2b2c34e87dd01960e243cd4393872617dc07f85698ab22d921c9c06b158a2b0c2b183930fba1f645658acf117a10d67b18ac68727158c976425b84b62acca87825b15663b3412d8ab3072603fc567439384b62acc1c98ac7086a1ed456144358bee40ea1c9cacb00d60c1e45e8ac4851f156483889df0ba5096e1478ac704b649cc527428f851e2b2c34e8307159e096c527806b158a26bc3188aa314861b943718393111a29f21c9c43f195e25f448f88eb1696080c4c5428f860e2b3c1478ac300d62b142eb8aa2860f0a3c561825b149e1dfc0528aa3060e5564563430780d62b14ae88501135e18c438c91170ac21b6c18388cf1b52565c61a428f84b6293c2b4828f0fb2438a147c25b149e47f45658569072601ac5628acf117a4534563425b84b629f41c7828f159e10d489e8ac2886b0a3c56787a1032a1dfc052806b158a26bc55181cf087e1404a9f8c77121a037c49586db08690a3e551825b14fa01ac56289af051e2b2c6e994050fba2b1c561863114864f34372875d121e24346a88bdd194a13444e490870f9a1cbc359475d94861b9431893cd039e10fc8c58d571f961d7429880df080e21be62286b28ebb23ac4be89a1139230e2147c06b158a0a3c3d5851f0aba379a147c25b14fa01ac5628b9f21262b2ca2a8ac684b703840358ac50efe2a8c5dc88ed164a04b456780a5026f4174773412d91d644e2092c2230c1638fc028813723cd02be2b0942d008202bc081406b824a2b2c34b8f2d00d504966f48e2b0e961f8c7c8806b981e299c7158acf1bd226bc527837700d61f74565830f024a2b1c38c95c10f9a1f2c0968bf118b622bc4a7909d1a5e1d6480f86df085e185a096ca4f181e299c6f4806b024a2a8c02487dd15962b1c38c8e2b0f9a0fa41bb8acf172a34d40fe822d21220d7c53e878d1b0e4642092cde91c5601ac3ee8acb159e1a346078a67149e2a8c3eb897f024a1b14586828f14f904966f48e2b00d61f74565812d15662b3c3468c0f14ce293c55187d712fe44744d781250cc610b40fe8b9510de316c5b6894f20123c9422d84f71cf61c443e6901f139104b63468de900d61f745658c0f1c562b3c12d866303fa566409687a50d922b2212dc6c5025b01ac2b18f73181e299c6f487dd15960c3c7158acf070a29f4586897f130636bc4009017032a2b2c3d28ac901a64cba035cc0f14ce293c1bb8e2b159e37a456187e3039e1a5c035825b023229f467b8aa3089a01243ff86c50dde1c343ae8b0d0f521a0c4be8245106a03cc0ad889702591ffe34b81191e4625ac6db87a90ffe0914a318b8d2436466a3ffc1191e4625ac11382cf0ffe0fec8a947ff8d2e2e3212dc06b149e38ac60787ff158e00240ca8acf14fa1e94564825b0d8a2c34683cd6712f9096e5638de9158638ac56787ff14fa303c5338009032a1e94564907b07e62e6c3f18697135e1984551844f089a0124683825b1f6e529c682810700f61324405816b0d6620cc5e0917c8fff37a471592010fc501ae6078a67149e0ddc5618de91c561f8c0e78ab329f62b3c6238a7d110e2b1c72381fd0eca065434b89af1546) (ReplayFast.packedGroup 6 0x102a055c38906be09dc1f489d681472ac42088ac114ba09cc0528513015a331c57289cb070a028c44394ef15ee29d402480ab03fa36241bb8b2310d230445d08a3f1e8e3ee429686371442035c3cc40ab814653bc53a80ad110e2b942088ab104e602940fc8385158229742898cc7199e0d441f18c6d01a206449e48247035a116ca8e40a3870a2ac42088ac104e6029428980ad198e2b945768631281228fc48689290eba028c71383e318da06449e4822d0476310422d951d0aaa2b6ca7d85d92b56180a051c75d04e6104457680ad15ca0e1431881fd015653ec2ae8c63173e099c78780a28ebb09cc052841115822bb40568ae5070a331c2898631147e21a464481fd015653ec2ae8c270fba36223a0cac129f63722139c411158202b457280b10f4e06543a08a8b063e448c53a933f0f462bcc1398925112a49cc83b8a5c8e83104489184110162221c57b80ad1582331c5728a750f462f0c57941f995ee07e4560450f8a1e07420fcd4fb17de07e22b4c411158202b45728aed016218c4052851318e51046208874115b61f748768a75015a2b942b48d85267e2a2c2b1941515da54242168ff917064204492854d112a17644ba8a9f0f4a4fd23a2c7a5153d1d062ac85f716ca29d4a0a8a5d156201243a085d926ca423c5a28107101620dc496845b0ad202b43d183a48e8315a45768d930f9e2bcc3d293448ad353bc2b48a748cfb2554203456988221f0c56d941514ba02b457289cb0496221cad58a8b165a4cfc67a8a9f0ab215a4558867d1f72194c216843d0a7e277c0688c670fda320c05a88331832287a33ed41514ba10443e18adb0ab21a441258ab10092221c0568ae512462494605887116322c44083822d0a9e38cc1b34659979a1acc9de4569815a1e94a574411815a10442b4869504564aba2b4caf7015a29d42ac941514ba2b94558822b15b61f8c3ae8c27267d143e2ba885089bf019c4714411815a104411587b6882302b42fb831d8ab215a43518d7883af13ac1b18185837a0362093d325030a25ea08bc15b019d02b605681d702320c7452e8a8b0d2e2eec56d8117024e15646e58b8c824f2ce45604117815a1a5c5dd831d14ba075c08c8a8b15b6049c9b28117158253ecaa24117815a075c34b89a7022e1564a968b8d08ce04746f887ff1be60d9c38680f317910c7693981d7815a1a5c7968a5d15da02b434b8bbb2b56075c3d187a723a1075e056869717762b6c558811714ea2bb409381d721763edc0838cf116322a7c41b87a5125a498c57941d7815a1a5c5dd8adb26ca049c08b8a7506ee2ac40248ac129f6144c6ab8d0b121e2a2c1bf83852aad045e056869717762b6c9c98a5d297e0e245ec8ac1016209c4a7d93650a26355c685890f151623ac28740ad95ee045c056831d297e075a18ecadb15da02c49b28c3483af02b40eb8561088507e656d94fb26ca354a0ebcaf7022e02b453a8a5d0d1a2ac456d87d70f7e22bca7d92250f4e4d12056c11715ee2ac47c8855d14ba02b4346942d14ea1f5c41b8c6314ba2ac42ae868d2a622d04a168a7500923dcc1b48ac11516523407081db03ea51847f940ad8aba50b408b8aed1e1e3e4452e80ad0f9a075c1c283e908b6322484881fd045a1044ace41d78aba3c3c70387ca815b3c3c056845b17ca3e6a056c11715823e4452e8a8b01c229d41b88ab1009207e4083812b106e157405880a50a2602b40eb41f98aba3c3c5f2854e83af2bb47c8811717e224b484581d70cce07f46c441ad974614b2056c42d015a041c2a790110aa1045e2ac8af71562045c56d87e30f262dbc34d8aed1e1e29d46899167153e35d44c6411789be1a6c3468f91022e060c7328f70830715644fb8385248e35142268182822f137c3468aed0ab2045c4fb924700f22fd49f841178cfa15640ed84df1f223dc4227865d2b4e07e46e281ad0c4e17642f68d47022e2a7a0fcc4df1f223dc432e86590ab219f43cb8a5d0d3629d41bb8ab1009233ac346860f23de423c22d81f907c20c743d441f994ea2bb457b87a52716422c11681f88cfb15640ed84df0d361a343c68385218a19f432e8fb723de4ab41ad938a89bf3e442ac8af717b23b1c3a0802303b60e241c28a751516137c30785ed1b8a0a640ca9345063e0ebc73f88ad111e385226fcbd9070a15640ed8f91168a423c1ad8745218a49f422784df058e47bc03d9143010d0b1e10d94a7058e07ea3a2cd5f0d06317c93087450436021a3a0cf911d8e15645b8860f0bda17bc6e28faf012a4d2c07984551c661d025b8cbd9168a0e241c2948f02352ce63d39073032909260fa8248963301244054b1194ea2a2c99f837104b9270657c8af115ea2bac31c8713167126c637f9264921321d43c7490381b6038c5bb483980920fac41c8da2892b34bc6658a6288cb119424a47d986e61f62458c387021a0d8a44bc4bb110520e641786f68fb308245d94709878a0d0c84b80d10ca610b438447b58bba17647828ab2886b10d43cdc0a5159a0de43c283f30f9e17644b78c0b2a16293c94f8049154510d60528acd06f21e144b38bdd233e17dc4b8880112da23444d784350bce273c4848903060631141f88853118e46cc209806703a216ac3d78aa3095a30aa21ac0a5159a0de43c2896717ba351c3e78a91086a111e4ae8dec886b0294566878512ce)))) (q (q (q (ReplayFast.packedGroup 6 0x49464481fd10d224a42d287190f9a344c1f48195212208b40e58a030f4a295a0e5c0530a3e0e1464481fd21c2147c05880a50b32014c1c28c8903fa2e5462887a514dd04d60298ba117ba245a096c079190d04660298647004102062f6947280a71eac029811903960294289859903f202040968a52810307e40e580a50b32144c04080210fba43b408c844312fa247c475888f026a082424a8167149512561048f5c8887109c05241f9839602942cc8513010200843ee90ed0e96046402985f7133e2a0453c8a4714be10fc024852911da23ac468897d1e4a44948b584ad0dca45ec47083c9085d072e04080210a3e2d5c058408180a6072c04087a7032a4e143d1814106923f5a040c053023202940408aad04de2a9c36c9538810302942cc85130396046402980810b32144c5408d8d150d020628f9475010236344be8a5311d633020e5c11900a6147c3d5912329de0294a2b90050a261664096c0e1025a497208ccf910041014e0e5869b023202940108f91189e07e434b85990a26109c4be88eb00a6330452c4053884e260c400897f1b5e25f447583c50d361a5c2cc84430f4a014c8e484951b160c3c8c883f107e64cbc3ac84150dbe2aac52b84f703922c7a24ad1bf1489110e2cc8513032a330480b8a4483f3072c34b869b0d1a0464052859914be2a1c7cb830f03f2344c1fac7a50329072e08c80a50b3200843d5855d177655b4a1683690396297c543830f03f21e940ca92c51cd60fbc86f41f9950e0d245428f751bf24cba0e5c02117761574a169205026206543d28349237e2914ad9928914ad0466010851f01621a343d381950f462eec0fc4101805e00ac29740a18d2a1a340698bcb1bf21a340a084948127008c22a4021812604640e580a50bba351c0ca80a100420cac2ee85a30f9e52c448883f5121a180c7a684010dee45ac413810087eb168c5ee82738f4a2f2a010c8870656168c2ee8d47032a1f3ca58891107d200841d6916b1302040448988231e9a1aca010d2b900410406289897d12ee26044758889122614ac2be8d571cfa02e407240a18232168c0e580a50bba351c289851f020202842ee8d47032a09c63e587a51e91040608c81cb014a17746a387cf12220fa408082710cd604642d181cb014a177428980930e962a044c48d57121a242c5ee8db1126109c604986910232072c05285dd291631ec04986910a3e534c8d382451d5a1094a4641cb8126147c05887a7110e065489180088203177428985a30a3e028665789770f962224a5889110af615f426a878f107e1584698409382321eac28f85a301420cac1c28101016202942ee827121ca065409295511b022fa43e7809307ea0fdc61a86031dba1acc4e195b315c2072c20386e5148509c605887ab0d39040605087ab29de040434e87a30821040608c85dd04e21e9c3d18272814304642d1878d014225f44c088eb122604049398f5b0eb909be53c80e114950406050897d11d6046428f80b1014a09bc28985dd0f261eacad740a18f1a1eac08095af014104063c681190b46161c080844317961e944e9819488871eac22145878f4e1e8c2c340a18232168c3d987af057a147c05880a5023202843cb8aac8f1b046428f85a30f1a1ebc3d982bd1c1253bc05880a50bba1e5c7418aa88f2f046428f80b1014a177428985a30f2e270c57495b304de2e84475890d10ce2fa4a58918b0d651e5e6a9890f11d61e4e61a8b988f1b38244c0891312fa23ac28f94ef01621d76052826f1da2177485995468ac302e40b781508823034c3e5415382a620fc3c7437f81c20b4a0efd05f147504664d9811914fe0dfc5288b2908221e9c0ef44118a3e34c4052437f8a3e1eac2b08b650205077e4f0819482331eac20881df02321a3483541df8822147c05880a503be2b5c34b85131a522b4c55289b3111a29441c2837f17422f744508b271c1e45a429487af233e1ecc5f9863d01ae0af4597437f870a147c05880a514a22b4c68b8aa5106621a480a8911278229a486c81070a8e012406b8377070a2b4c4d9824b06fe35140fe841705e609722b4ca19120d138683d8b5c8823147c20880b115a602946948ad10c6230bc289851f13665444475897d202a244443784d08823147c5858ad10f56221c6928ad714d2077c5e18f9d0149077e2b6851f082229fc27081df14a113862cc8513154a02bc27044118f561d2c3f18d630b32144c5528d8d08222b42270cd8d15a110463d5874b082229a434d8e3088232a94528874b0496104434687d712fe1eac3f1879321e2040406587a72589104628f80b11586092c52887ab0e96077c34e8a7e81431664208851f0a2615b43d585dd186e29545548a6d0a02354c024890f121a233c050847c882326cc61b89ba8817416425e84e084e7034c70b4267835a387c05141f981a6344a09ac13514c506b63d080a2815b2cdc42a86b90d760c942438483050a2dda055c91129621e3a051c0a3071602ac0208561022a3a8c57f824f06c650447b540ab814609cc0528ab1082202b457280ab1f2207e2055d393014710445608273014a144c0568cc715622b944e58a5d00a2028c54588d31dfe038429688e711da23c45a68b25100253bc57685691f0e18c4190832303fa082c198832d015608b461f8c410ce2117439787eb143222040e183f30622) (ReplayFast.packedGroup 6 0x11bc061871c8a0702945668ab301c214b43bd8a3289f70dd421f878712ce2e842968bb90b5a0dd43c3896712da30444688b1c899f1b1437886fd15922b1431991010f0d12de25b87331b2d0ba61bc8e230f060c3c4b689711b5e2fc4400802908f217fc174840d227e104c3d6842f1a5e36b442788e1099e140c82785f885d30de4187878312e220042ff896d1b5e11e45f880291c460ba480f90a71a5e10bc3d6884f082a06740e8867711c2185c26682e509f6140a33bc379061e1e0c4b888010bfe0ba43e545ff87924e52174c3790f0625b46d78479061e2fc401483f305d117f6a8a8a7a88f31b7ca8b4029805200b413042e985d20de43c1896717ba1c7c3598479080d17e61bc878312da2fc44b38bdd061e07442fc82e709f517e63a684cf0f621acc1e3840689f70df479844ab89f617f444f840e82e312ac0b88aea8957092c19584ab1832259c78d44ab849612ac56e832b23ee19dc259836b0f06259c60c8c11041226ec1e286e50676425c1a183210646194c0be84b90fde10cc554417182e219040188ad315da164c05285f9111e25f458687a3028117e60b8803115da19045698593014a092c19587a723ed12ae0b88add04120dac125832b0956426c4be85ff1832259c3d88f1b0bf117fe104836b212e28bc89685f995d600c457644ab878a0ebc57687a1152d05c656e836b04960cac574817109562bac3c18dbf12ce2bb460c87a123ed12ae574864115a617e4255874d0f9512ae28085ff09560c3c104836b049626ec3ae817f0782019c460878d115a253c2098d2f05d20fcc27c478d84120dac48f888f1bee3c5c2938a148ebb46a484d88ac82e32ba456e817111222c946d78d9f1b5a2b9c36c879d15d905c6574830f15ba092c104836b065616344dd91f70eba1d6c1c9894f085a12bc48f8c05213619443c1817f07821de431b8635060a2bac25c833f0fde2ae406880d502e2150a3aec6d90cef1e8457646478f4a2b9a320c01b04cd161e24185970af515a64b789132b6110765d08777258614a4295841d0876240c320863d15cd128621f8c6887eb458482594e280d7006c3e5832b00d600240ca8c4f014a1e947bf87cb078a008460383f5088612560e68d7c888702ac4128caf1302244c4be888f078a0d240058321067a355c07343f597d21ca45734349995e25dc44487cf07e652c41e280ab0dee20fc472857d0ac244ec19181508397169c4a2406b80361eac5b2401b83961f7400d84a10ac601ac01f832b2a123fe484087a50a9a3c540ca41cb803600fc115406b807e006c2b1806b026b005c115406b80d600fc0a08b0d12fa354448f801b026a35949318a6e826b498c56f406b807e0504586897d15ba429401f801b28b208aa01fc01b0ac650b400d8cff078a0cac01f8131032a1e9c03587a5069204d40e583f514de0c3c02990db0dbe244480a95c10f962c7c2ec8b7887eb341c98841cb803600fc67f8131032a0cac3d387a5026a01ac1e28e0913862bbc6278b9b03f209746a881ca84bb0fcc83d41f9878a25f465787b1004e167c5e041cb911e18e453889c31b8a0344556833d172e269422e8072826b33fc1a48131032a1e9c03585630b1a47bc65787cd0f960aa44be897f13060fcc1f885d90bc6316c6a88daf12722004013878f10ea04d49318aee826b04d4537854d0d9218e4a2d845b05be19da09ac3c506d6315c18792cf1a5e105436f8ec5080e072452b403f803633fc5748a6d025606543d2803e825712d463a403f86924a24573401b804202c455c801b025656840e58697026a00fa0e5c021026a2eec55e413580422994195874b259e4ca43d28aba825700843d5935728b2008455b80b11566006c2ce859f157226ac5328c4527960466203802792224054359401b80422ae40588ab3078a26ac19587ab195e25f448f8d511222405400d864526ae1f74550855d004e29949da836b18a63ee4039401b80422adc00d8ab90aba2d4c55e87190d92344c1fa8aba803732bc4bf8daf00422ae400d8ab702322af42ae8b528233008438c8d2f2b42299200dc97d123e008455c89ab0f56191445e8d6526ae29948fe8a4d15420f144be888f24160db448f8d650c62260c400864f11521c5c219820b04061e6443f801b080d024654280e114ad014e1868c5880430464029851f004202442ae8f910256029405887a7182a17a484981950a9a51cc3d18467069204d40e5897d25ea0eb408d8fe324864f220e5c14100a6147c48f946903fa0e14636413582823f5c570412b80a604640108f910aba02443d585130b3204ac4be897f130623ac62d8daf100204d45538ae114a614a492e8e0f0862035c06f81cb21262b748c29015122257048e4944e83972b8455385990a260404535935f06ee01245ca8d3503c228343f58c59239221843908e9c826b046402980210a26166409a9093020217dc0e58a4b155a298c36c830f06ee34bc6d6909d0e421c7c8da84410a06237c47086b3085e0fcc89f41cb8b32372209ac7ab1a5a5542095c599023202445e587a5281d02460108f9100a60e143d5811917ee014c1c2851f0122046409280210bee02c464490d9014a07f408381cb14e2296455689c315d20ddc0248135106621a4466812b10c6097480a891101ae0c0c11785688397147c05880a5026a014c28f83850232)) (q (ReplayFast.packedGroup 6 0x2b3c25783c911ea1eca350c7a109f61e74ac28c9b158d13f62b28383168d12be0528acd15461e0c4b688d112ce2f74565843d14fa070455985f7135e12bc3d987af075a0f1c22c8a4f009213f425c8067117e238c3508e3689fb12b42588b80895f02945668aa30f06259c5ee8ab30bee26bc27e87b1075a0f1c5eb8459160e12bc5c08a4e89fb1e0c4b8880112da2fc43d684b310d220242d783f310d60c2415d84fc887b02945668aa303822b142fb89af017e1e0c548896712da25c460287a117ba2fc44008acf195e2c344c386c509660fc41f9843d101216bc102886b061213f64808dd110a6074221ec3c5014a2b343c18971100225b44968967183226bc2ff817d29360d0c7c18779064607f41268f23158e286433941c183822a4421e86450f4a219a21ec1c11c062a420e0caa3014a2b3455985f7135e02fc53e871d0f06259c4b6896f12e230446d78c0b1002351c0e0886f075a0ed41d88459159e27445278891111a215c203843d112a2b2c51084fd0c9e195c6d691a4912b1fa43ce86c513e62b22448d04f034e4a0c094488d9a2621c64aa8ee690df0fbc3c18d471a2625c4400840f081a067c3f3c2dd14751d7631987e6838302fc53e8ab30e3a0fbc1d9840f0382072452785650706095c3ae486992ce25c44348bdd100245843d8486992ce35a45ee93bb1011219e29080a5159a2b142fb878312ce30445ee89a9158a26bc5648141179633445fd89f2906745fc6dc480b8e3a29f230ac76d0c2a1dba403cd3d228e17643e587cf2b0a1e945648723158e091c9bb83668ff702fc4ff47f1994a273a31fc1a905ca273a252c7cd05c21aec35e863f094a134c68e84888fdb14843c9479b800a2eda38bc0a5159a14843c1896718222b1438b8bdd135e2b240a08bcb19a21e6c8a447d78dc610ba3cdccbf17b51e5e68d8ce52a391d7602087fa8e4b2fb466e471d814a2b341bc837b14ce095c5274339887e1b6419c86568a431484109c213014a2b341bd875d149d14860528acd0a420de453346c18b464e922f3cbe10699148610985e7158a088c0528acd0a421eaca7d8be11a3d179e052852115662b343c0896717ba2e8460887ab29f6084c1b487b3075a373c294853101a244345ce4521814a2b342908acb0f02259c5ee85e706f6293a2f3c21306d21d5c85c8dff1589148610980a5159a0da46258ac50f02259c5ee92bf15925484563863106f6293c07d90b923d20eb40fe914b085a1fc219ec631194a28b2109c0a5159a0dbc53e40bf875e0c7c1cb80a5159a0dbcac28d131a8e30040a9840f081a413c51882dd104615d4482821312ce306444d85e7067a02fc29281cd039e3b6a109c0a518de2b320a9c3af063e22b4455888f11360cf41cf852505c6068c05c816f02a5079e43f8310818702945668a4f11d2259c28f80c30c8a111c0528acd149e23a44b38bdd233e25b449688d110320dec4d7852105720ed420384bb1522217410982111a46079c3d284350f362b244aa87cb09a61b02290c64517ba17dc3a581fd014a2b344d787b31c761b1415d8f23080e10bc25d8b5d158e230c470885d0c72084c108800f03ca07848138673116a1c94290807108c119264d782bb0a6620a421788e1080e0294566864d0c921e144b688d112ce2e844fc881b0a5214b445a85a301761c740388aa28187030c5514793814a1e14566478d8c7a1fba3aec0a5159a0da41bc8fa114cd111e0528acd196216ac5f9844715210ce636c80a5159a30445ee95871742147c4d78e0f0f6210fc8b98cbf057214a49b083390c6e0ba44fc471f876a029456689af061e0de4661878305d2259c4b689710a3e2f746d78801206e11e42ff88088e3b14b49b080e48de32b046628abe8cef0a841d544e589ca126a150d477054118b61ae8cd88bf301dc2ab8e9a8a47029c29a866688f718c46208cf91b710d262ce847a802b32bc62483c518a600541a1877b064215f42bd87cb02de13541a44503907e158227dc6fd1cba1a2c112956288f723dc4be88a688df11bc2ce8599135610ba237c9af15660cc62d5842e833b029456682e914ce2acc2d685ab135e1eaca7d86c50f5a1b8436c833108de10bc56292a510c21e0c4b3896d12e22e844968801033a11ec53e82230cce10b411183812836034429687770ce23e8411683e288f71e0c4b8880112da24b44b38c190676425c1909021046619c2237c331156616b44d785ab0dc210bc40386d9158a1b140528acd05d2299c34790a914fa1e0c4b3896d1832234457e81670686116c551804b0a4e11ea198cab30b5a26bc2d586e10972216c36c80a5159a0ba41098b73041e0c84a4d8523160106763a7871d081a067420a40c3956603840528acd1742030c295852d08620cc43bc8a3286632acc2d68ba12b2230645ee80a5159a0dd44d788b503ca0cc4191879901661ec2061c819183226bc55980a5159a038427d8ac506ea1ddc3bd85150a2e18b4716833f0796030c5658503087611bc50e869914cd140e5d0850288df07f44d7842d087619a425c80670d8a1bbc3f788dd1592078c35d86bf09aa435a061cc19156603840528acd06ea1dec19f81fd0c5a0f2c71685170a2a1ddc5ee8ba1135e13ec5628781223a25b44b78503143a10bc25c892d181610b42908a670fde1ebc0f086c50cd21a3c56386730ce2) (ReplayFast.packedGroup 6 0xbaea7d847d0f65096e05f8a9100ae0eb41ea8c23159d02fe0528acd017e29f42628acf05d60de41bd8a67149e096c4b6892d1a8e176408a89910aaa4944116879d08b62b1c6048ac885d713440528acd00ae2b0c05f8a7d098a2b3c1f789af09562acc3c2896712de25c42b48ba11136244c4008d131a8e0bac2d78a4f070612a40e6863b093e0aac20683b110e2101a155c3ef11aa102441f842f05563ff231dc383002603dca8144a9881e104c30483ad07620ecc518834f080e034425485308b5f0fbc02b8ac3135e073c67d84130c120ec41d98a311de2101a175c0a5159a015c56184ab0f0a351c6898971100225bc48984d10ad2259c55983ef135e2b1417581cf19f6104c1d883b31462101c22085d112550bae5628d470bb20fbc05f8a7d098a2b3c5278115132216bc1c182eb158e16c6122897b17c603b22d7c991045a04540528acd24a22b1c6358dd8895713440528acd00ae2b0c1f7851f0f0a15a46a38c010f6a015c5618d471a2625c4400896f12260fbc4d781cf0826182416e878f09562a8a268c4c5159e0fbc3e780a5159a015c56184cf07660ec42c680bf14fa0fbc4d785e10bbe17ec3c2896f12e2302c4008d1308260b74518878f104621fc40b8ab32522293c39b879d15922a8c72093d8899f0fbc6018d46898b0fbc0528acd00ae2b0c29084af876a3d943e740338eee192c019447d823e02945668057156626bc2908d290f0a0f1c1e4896717422f743d786e30972209c6e7852927d214c2237c3230fdd111e3458b8c887b10d42ef878e886b259c5ee82b30f950d2e33886750c761182003c43f0c621e042808d27294a259c4b682090416080c468800708fe289440b928e86730f2c3708b14853b1c6c4ec419f89fe39b20cec5a70daa360a09bc4690d0d015e14e80a5159a015c0cf813714fa0dbc3c1896717ba147c657819d16190c1e1b7878312e220044b38c1900c20f0c79b80e319de1dec1908323006632dc21f843102f21e6420a8857061e083a174ca190cdd0a7656781370ff629f20efc43f163a4d9c0198da701b62c5c14e4137814a2b340cf813714ce0de402b878312ce2f7428f85f703be2b3c38f82e91522363c6f641df826e299c3d08a91014a2b341bc80570f0625c4400830f0bee56140ef8255a09e104a09bc137158e095402b9585172509563d08137158e015c5678307044602945668057033e2b3c290878312ce2e8428f82550d8a0674333842d0a6248246614255814a2b3456785210f06259c5ee822323c504de5518137159e09541098ac484ab015c0528acd033e1e044b38c11067104de5518213158a067c02b80a5159a1e044b38c11026d084e1118da50d1e198c262922e83830f6c6c8405780ae2a8a061c3f3139d015e02b8a67014a2b3410985210f0625b449688d103822b240cf8435099230045e6872907d21f2c26b8b9708fa2b1c0248c9f149d015e0528acd042614843c189671596067c60c8057158a201c34c950b149e030c0b38c3b14f907061098521014a2b3465a80a5159a084c29087830f4a25c44008213033e467c290851f152256141da81c080af02945668acb042614840cf878512da23442fb89af088e0d2c5278057158e2a8c21f82550eee18cc0198ac901ae5484408895314cd09560528acd1596015c5638aa30426067c22385210f0a259c5ee919f1822095432285f71a4e32fc38b86492a42080453340578696084c0cf8447014a2b34290878512ce2f748cf8c1104aa29f428f88070c62015c22d8aa31a4e32fc0fe86490402299c2aa838118d9015e31880a5159a0d2c5278213033e111c290878512ce2f748cf896f181625b44968255135e376467c843d1352134465289c90d6610d43e78057253d10f60528acd0a421e144b38c111a4e32fc0f086488697201ca85425584260f1429080a5159a067c4d78785198a38ec4b385ad0b561b946088c19080e3cd4aea881b1cee0c8c50485b10065084e567821304aa1e84ac242558bee1f343888eed1476413c12a8ac705d741ec773425595961f6c0528acd033e2a8c267878512ce25b44b88c11174223444008413081e0c041d687710eda1f1c279868b0d2616345628a671eba10fc12a41c1881e1ec420687b322c211bc46a419f956607040cf4235889e199c1a5854083830294566836f1015067e3c9896d17e21a84335843d0b5e0c3c551874b0bee25c440095c1033e56140e087a5046907062fb8aa3087a16bc18786a10cd62fc44b888012b82067cac283f31b5e07045628ab3214e13dc37b8b7b1d3a012452784fd095e29f20cfd1090f9e3004209819f0d661bdc4268b7b05d51a8621e8ac70e321e4c4b687cb0f9a10f456387190b5e2a8c1f983f10bee36bc85384f7139d16be21e8ab303822b1453385af14fa30eca0d83810d1e03f45638b932b0a395400f45af817e2a44257ce03014a2b3421e878312ce2f7405f8a91078a38946f6443d9566201c7828acb03822b1421e8a67189629f40528acd017e2a443d08acf078a2a8c2fb89af0f0a331471d896712da25c443484b31832234440083f107e612bc05988090b5e1acc43582bb11fa2f341a188bf0247048c71b44af878a01840e491991c5a0b6c190888110b2083a21ecacb03822b140528acd15462acc125843d14fa13f4527878912ce25bc5ee8c0b0d42))) (q (q (ReplayFast.packedGroup 6 0x299401d8a7b096a22ac80b8abd16ae190201dc02504ce0084532801b032a0ed41f789ab06562a847c88a4d06ee012401d8abd08da0c3c830886d081a22b445588af18b62f746d78d3517e6389423c81e1157608443d1885d00ae167c25d403b804a099c2ae81fe804b04d42b18025285a08aa012c22b0ac6009401d805719d6318a012c22b00364e14095856304ce1eac00d8a5f035619040ed868d2a5e518c5a180250d061cfc3d4412b80360654133812b1f22313c00d81951a2a04c4542403b8ada00ec11541ab8ac63df422785b51f5e41fc00d8f910bd21e8c0d5403b9f22158c13387ab003627dc92380792b4e00ec3d441ad94be2a040c1c3ef08d904c609a855d04563e4409889f7248e01e4ad3803b8aba27dc923822503b60e146318f730cb64fbc0c1803b052e07ec31382411a7904c600d819504ce04c47358a5f14f22c6c5438049061e0fbc20688ad18b634d4689822d0e2236647cb4135803606542ae87c319fe1f745ea90c51dd63fe48408f150a9902060fb82c280d72424145406981e6055a01fc6010c061404a64401b8f4e06b401f801b00d201ac3d5831d00d6006c0348057007e1e9424980810bba015c0a08149121a164c3e592bd026a1f420a4cbdd1c2104d602b85931b6226044898d93104102066e0814115a22b5462e8ad280d71e943d5801b00d200fc03587e3286e015caaf8ad715aa2b4c5348d7511b501ae00d806900ae00fc34b840300d63dfc56a855915a618e45288aa513661eac6318b6514fe29a41e28b9b04ba07e44478d512416409c174406b807e156434b8c6300ae17742c9803f080601a4035827080d3006c3d5803f01021a3409a803f0d1a1e9450b84e529160b1c5c68cd523361ffc122870100d2057c33b41358f564aba040c7a5003602043d581490269104670887b1078a29fa0a4c03f0d22156416381490e761ce48cd867f2a590b1e348803f17b20fec1fc8357026e00920a4c6911dde2e34341824502be0b1c229807902910b1e01f9071051e25640a4ce430ced04d600d808100ae53bc3d280d30c961774208408180361eac01f8385110e1f8c5ea401b807e006c3e1822b007e158c3468c630806076c04095312a5e518414c8b43010e0d9c163811a803700fc2b1801b026a50b45a9814915063e5c5438a5f0f4a0c3c8d58a851aea1d520a4c03f0ac60e140a491ef2a7a48ec07e9246829301e45fa4135807e006c09a8a811b0a08aa09ac03f0ac6191409a86450f4a00fc0a48dc1003605042218d85150631745424443807e052400d86450ac61eac22141498c8a0522221d0050d46318a0a4c7c3045500fe3d2803e824b1a74051403f807e1e84051802114ca1e9c092855d029207fe01087dd16aa309c00d8a7a829300845508abb157a51947c886c9061e293469791911bfa253c53d83ad18b60e1430f834c824b028c010805729f6550c0108abb1a1e2af40108ab5020629340e78d7d078a29ec4438e0d15710056657836b12ee1f2c4448729088615f42bd80150156052424381ff0fd500fe3d08389024a52240518021024a516455a87a729f600fc55b89ab00ae0e5c55c95430cc617f48a087b30f720f242178687a02a02aa2fec98112261f3c30183e9039e17f45264663878a1f2c6be872d039a110c20287ce824b00fc051802128be0e2409293570d2a52649028050824b028c010803f07121f8ca789356807f517c0518021007e1e9caa18662807f50dc05180210fba00fc0928a7a8cc7028c010869b0f96522c3d29450807f1a6ca1b8389240a1f7401f80512931192e56b8ad114fe2b548508a688c930c7c0a6887d284518ee0e383f3081d16be015802d068514860ca8a9c8907121c2418b7689a30dbc87f44a9862e0b52066c87308ae0a2c86b86bc817f082451787d9067605ec51040a586c6421486c405780ae02fc5644057819a29f42548acf014a2b3402b8ac3135e10f61e2836f198a1e1471d85a90b4e301436b8987085e421c1f8843c817f02fc3d28a90898b12c44f644ab94060f3e11981e9001e338212dc24b072a4f3c501410b8786339c905810a82730454127855508ce49bc75183671be604e462a815f1685033602b8ac304b6293c0e780a5159a0dec4d79087019a0fc42548acf0f0a259c4b78971180a2f744898801184210ac3598391056b356c8018406819b015c561908704b6293c05f87cf0f9a300406682b5159d033602b8ac3039e0294566837b135e1e147b280cd12de25c41e389131002104c16e839193420bae2e88e18856b015c56181cf014a2b341bd832b0f561e144b789711816244c4008413081e0b7451882b510fe228c46f83cf00c605ec0bf86090ea23524282425b817e2a440528acd0706096c533837905d64e842548acf0722116407d844f075a35fc2a04391814a2b342548acf070602fc54882eb2742127c322825b14ce0de402b8ac3135e2acca7d8d010f0a15a44b3896f12e254545ee891310020fa48cf8f4d23661f3c51489a12b822d72175c0bf15221e8412d8a67014a2b3456291cf12ce2f746088383017e2a4456791db1bd9096e08f832b014a2b3402b8ac304b6088c56284a9159e14843c2896717ba0bac28f87b507221f3a175cacf00ae0baa254c0bf13fd096e1c180bf1522096c4be8c050fda2b3c23ec3d51a3d096e8f4825b0699) (ReplayFast.packedGroup 6 0x45df460b800227022fec0011f91175e0008b088b4b0004365456780024e9a2b1c00129b9157600094da8ab30004a62454580024c0a28ec00129391396000887889c700044ca44b580024bca24ac00125ed124e00092dc82130004084447980021472229c00118fd0e560008394888700043ef4403800229ca1c9c00115b10e3e00089c6871700043f2438980022bc21c2c00115e90c7600087e085d3000457c42d180022aba163c001157d0b0e0008a88852f000452d428f80021a9a138c00115d509be000869e84cf0004571422b80021aa20ffc0010d4907de0008ad903ee177400b41f79a8e07163d2852083632a2c2c98a7e835b0f2424a4195812a401c66e418395a62bb42c993da824b000457c8a9f15ca3b6453a410380022b6457c8a9d244e296a07fd1b71c222a4a075c00115f22bc4571899519f9034e6e0878312ce206435d8a6f15be28bc54240b180022be4578917115c5028e000932715e1028607580ce80b31a144a440558a5214ac06f8a08807700044e38a9d15e2053c0a58482806329dc54f8cc50a41009600087df0815008681286c28037173c32f40178f46015a000c0250206147c058802529de49cc018803b0206005c00d819500aa01640008a7914be2a042eb8a468003006c0ca8017007600c4012927329de147c02a8059189e040c3bf831f000200845298a4514963fd41d785011a9a0e4c3bb86350c6e1b6c36e890317550086012802101460284057c79f00ad0286012911502050166543831f1a9d0156939803b29de313c01281030042028c018801b032a1e7c02b85130b1e0154ad98a872826038418f8ba680ab040c2c780310042028c3ce80d30d1a00ec02a8a7914be1efc52340558206163c289803b189e006c0ca831f0a3e0ebc0928ba7129e0384137916714890096018803b0206005c00d8195004a028402a8a7b15720c7c1d7927329de2934627936d14ca2a8478c88ad115e316c44788cf1b5e282c96d40558142009401880170036060c90e8055080602bc1c580590d45015601d8a83002e006c0ca92c91156001405180ff00a9060e00b8559006200ec081801b032a48649398c4f1c56028c3f18e6b16de06b400288ab19b5028601280310076006c5748abd24324e12012c025071219ac081801b032a0164050412b950a25d45374125875e0c7c475888f0a524b6c743833a8063006c0ca803b002e002401880a30042006c0ca803b02063b3453d80051156107c7e18d46804b005c01d80248163006c0ca80a18162060a01dc0a100760e3c0958059024904ae01d80a1002e006c0ca8031273e028c058802109c500ee050803b0362028c010812b0142005c00d89fb127d06c6095803101a6382a095c01b032a02840d880b100ae04ac0818017038a00c405194fb004229341da81cf0bba35f20e2c0a10362049608180b1024a015a0d8c79d1606028400b87e3070a016401d41ab839a0b42095c10301421e440958056824b177400d930c814302840d88124830733c402b41358b1e4462092ce0b0141032e35d8da10d71028644381350d2a005c1c280a30042040c09287e3184e2f540658abd0f46028209ac8872b35040e0818385002e04d40124103802e040c00d81951d2e040c09a803a820704d400b801b032a040c2a280088207005c09a8a6915ae040c1bb801b032a06ac3468ad1038a1e7405183b5030506ae0d581c581a6006c70b41ab802e25443ca4135802e0e2402c94ef156a0084051803100363a5c0ca4059802e0162081c135020600c400b8a5100360654aac8e96826b005c012801714a201046f54131915a44242098c011222143a081c01714a2028c0108ab50ace005c52880a300423adc55a40a588b6232a02ac03b0082005c00d819515a629b45748055014a2a0c6f58a5507de4892052c01714da2b4c00d8195075e0dac74c91a912ae295202ac01700762ba4569801b032a22b445588af1b5e495c0698055150600143ce80a280ab316c41a8aa914da005c569803b008237ac1c28a550b4a0ddc0e78049139900ee00d8031014600ec34b8055243a008455c8559002e006c0ca80af18c62a0c96480051155015601880a300aa00ec34b801b032a2f6400b83850011015601080170036065455a8a6501622a847118bf312fa26044c18835119e244c4008103149a0ddc02491f1038a20e201dc0310146008402080170036065401d8ab514ca02c45508ab71c462fcc4be8835111e25d453d8deb070a02945268107163100ee01880a30082005c01d8c9900aa2b4c5368a55039e0ddc00d8195208a1d94456858d106a34ca02ac0310082005c01d8c99003606540518055115630cc99587a300ae04c480a812b136629a45288d4727960ed41f789110bb22804847849f21020a3a095c01b1039015600d819507de005c2ac801b032a028c09586ab0f462d6402b811d02622f3c00d81950c621f143718bdd19da304462680571136005ca018c45076a01542c6859f10f641c4203842d1a0a194c2648ea90d6605341d14131aa46351a095c1411b821f1496f403b802e009600d90ce802f099c0108025007604ac53d8f9f0aba099c01087ab002e182c9ab412b8076099c01080250c8204ac8de8a4c8257099c00d8195096a22ac34a83b507de047c1b6840d06020144695403b84ce0084012801b032a)) (q (ReplayFast.packedGroup 6 0x50c89d85e10bbe0fc406e80bc802b0e2400a82970072100c0978393071e05541f783f107e614843d087fd05d21b2436b815b121a2f743d989a1079219f20adc1cf0c12180c7a6865913421bdc024897d105e20d46d1415586ee0e4c0e7838f02aa14843d087fd05d21b5c0a183c90fca101a063c049018d05561bb83930eca1fdc174412f83020cac0aa851f002a0a5c01c840306ee1ee41c98389071e12cc0ad852107de20e440e812e90730ddc0e7886b244a3fdc20783b30c0104be0e788ad106a04bc3f2817d10461cda0adc7b904ce12cc0c0815500720e4c1c4838f0d8a1e84174831d0a021b5c2d4840702b609c4405cf23142e1a2c405415ba0f609741f8815a900f364c2ee847683030b0c01c80090a4200543d081808ffb1b543f6c7a105d1055600a829700720b1c0aa82c300120e4c62387a905d105560aa85010fd905563dc8267002a0b1c01c8393052e073c3bd86c502aa08943fe868b0cc210b440382e9063a168ca25852909e630b2403c77b0726114c40390cd0a511ff61c482710ffa41ea410c5a31342355a3fec271002a0b1c01c840307260a5c1c4838f07de14843d082e90ffa207602482d08ffb0fcc1f88377039e1dec2d192fb01be2f040adc6b30bbe364a0aac7b904ce0b1c1c9877b07120e3c3628f2304e241ec0aa82e91e9e1b5c36a85a30ff900e600a82970ef61ee4133839307120e3c36280390a021b5c36a869902b60b1c62385a30586066411182710cd210b43fec529174223ac486897d1e9a11f64e4907a82b71ee413380390a021b145de87b904ce00e4280847d0d320e2436282c306420c8c3fe82170442056c03d844f0cc1056e1c7816b17821e6420b80f302b61fca23ec521063e312c161403985d200e4161831f0f5100e63dc82e904ce1b140cc82230c9611f42b340158f72099c01c82c7023e1dec1c98389071e11e463e8b7d1d8a13ac1618185063e100c29084770f420ba42c98014901708940ee48078b1e02ba01cc0390fd91fde22987ce8fdb0ba43e8c7a10fa214820aac3ef0f5100e63bd87b907260e241c786c50f56140436b86d50b4600e41cb87ed06420c8c657897d130223ac48992d9210e05547a683f10fed1fb63d5831d04ce0e2416187ed1dae09c23f6c1990d164f1c4d38c95289500e618e82670ace1c44325868b00721daa300c06712861bb2282c5050c011ab690f9514890717643ee418187120ba436b82970ef60e4c1c7831f06420c8c29084770b2617740c084830af62284442890d13021f2c8c582b283030ba43bd8dd712ee1f2c44486ac82ab0cac1c7907b0f9a421c60087cf0fca1ffc138872b038e1774203883f102e1fb407183c302aa060445547ff8f9a1cac8438c010f1d1fee3948be688431e3c45b8633166633842108b968cfb19f43e547ed85860e3c3e68c010fca1c4439581c7080e1e8c8c347e5a10e1f8e4aa87cc8c9b03841b68f371aaa00d4203864d103614b23f0c2870512175a24cc5eb093200622d8c3832a2a0be44c881151bba16c23efc2970d1a100a3eec7bd07111f462298d468f73191428e87b9015d1f161f7838920f609c23e1cd470a411efe47284b88f7b364c13841c7839a071c05e47b98c8a14743dac7270f531e8429047a385860dac4d684028e4f33c41c9459194b2073c56b450187121b241c244e789ce125a254c5910f450e7640c88a10ef61de435f839d0afd06ae2808b6303564ebc0e386b3144232e216cc63905b21c9a153c699062e529c3b682a7044212a2153c2f7054d1e9e1e3842e8f4716544f241ab8a02181c75a81aa8df7144c861916a83af045457f81d7049d133626686fb139d1c4e3aa84ad0eb104de349823f026d0be64c882f92a2918b669e950a835b16a40d644b78d1612da182c779060917d6289925c86b30d6431640038d92000a2e9c5ed1abd15b62b685d28be715b43d445f18ada17d22eac56d0ba912762b6849c893715b424d44978ada125a0b4c56d02d1015e973805682bb057402b45c18b82015a0acc15900ad058e0b180568b7f16fc02b45eb8be6015a2f4c5eb00ad16ee2f480568b7316ec02b45b78b72015a2dac5b700ad13662da8056893317c402b448f891e015a23bc7a700ad0abe36487130a021d4c4a6881909321f2c2f08be9129e233c609945b08ee0abc26c89688e170c0c385408b8b32022a059c5af016500a601489e882e7003c0b9479f8f5632ca25bc6ef096d102e4cc840a8f2b144c59147939e8228d23a0c5991a7d130604f84c0860f15b43a0405b80b60c1a3c8c0770f791dfe1b6885e8a23569c288473f86de426238fc55b021d1c7621294e88e374ad4174470f8e1e0ba238bc6992985161e28985868de30df464046cb8056240a35ec3831bf510de01784368d5300bc50446a7805a27e2352c78105d11a8e69e92fe8d4300b45b9469f870253820b0c1612b951a361c3868c8d3b48b41c4469b97160e3a34bc425255106be0d792528d2b393420146918e7626b2331c36f0cc51a3608a8bd2830b48340c2825a8b17162c02b466394fe39341bd8a47241a39341b4837b148e04545e993f707d241ec5428bcf002d197ea858d3d0476096a32dca8b06de0ba2276c4ed194e4c843a4425b822a0e1c1b1410d870a0e4c8b282d08143043405040018002096a325c0011f99190600086f08c3f) (ReplayFast.packedGroup 6 0x30c13883890c7216dc2c689c50b8a0b1c32582ed0fb61e8429082d10bca144c15487ab0e960e3c0f88267054e100c18d829706ee01243ca8601095a12c46d9847e83e30b4416384c9071e10fc1de852903e207f4473831f064e2d34161866f0ce2347c22e82f30805030e00a80a50a121b1428e82fb0bda030a17dc09f0e721a2c946876f13720c62061c2e90a3a029404f809d002a0e241c786c504e2192c17d80c309b247bca8d86a308b6529c2f9907b172e0f441f88d5103f20b0a061c01507120294138864b05f6186c168863905d21b5436b84c9013e0e3c163838b11d63544061851310fa10a450684538c5a0a5a214c1eb1c3a3022061c0a50992192c00a85f70f961f341f880c288470e0c9d042fb813a142417d856705a211dc264838f05d21b5c36a82c70716244483d83e907e21acc5e088eb071e0c4c8b4829701c65454161438b92fa11f2189c5130c7223ac6a8887d141a07ac50142fb9d8a155c0c742f78d16454479140a5802a0294306860f0bb21b1469e85ef05ee271418987710e220bb217bc3890a3a111c3de42ed8f42235c29042c19af627720c4d4b1136902961c580150d8a029428e81890c9627143ed85a50582076cac586190ed61dc418b81fe858309c416385b70a26099c2c6801905a249241de81fd03ca0b042ae8d5c858309c413382d1138a0c4c16b85c90b6e1f6c33791df134a116c2a6861924d61dc43ba82f703fe0b54125924b075a0f646dc82c30a420fcc3244189858e16dc28989c50fb61634168855d2a16062414b80190e7614a418988ed0ee21db446884f30d263c942014189823a0b44163858d2a16076c2aa82970c32116c29488ed11a24024201831718f102961c580150d8a02940c482c10d16366c6478c908583006408e89c50fb61d2416087710c32076a160c2c9260e199a0c4c0150712026c22382710c9618e404d844704e20b5c4e285b70b1a1e8429083ef05520b1c28987ab0c8a1d2c1c782d10faa178c2f2868512861bb425384b103e214a4193832511da286421185d6814b0e2c163858d002a0e2436282e90dae1b5421482f10312006422382d704e2192c2b384e508a6045414b80a506be0bec17b82c10a9a116c17642c18c36186416042fb86d21b5436b838f05f60b4426182c30702100c02487951481130e82a81f885db18e416b86d50dae0bb416342fb8a2624a45ba85e32af10bb61c7866f202a2dd2052c63905ae0b1c1c7823b0806029430d854d08b619bc6c985e316e9029617682fb052e1dc416884f30c320124052854c88a70d9c17d82ed0a9e186c30c877083130054362838b08520bc4174858d0712026c08e845303121754261827105d20e24325856709ca0d9c1b0822d0a7e35cc3d9453f89c60e0412486668313065c1c7818888a704740cb838b002a1b141748389071e114c0c4c16b03a606245e081bf07d21f8a229c68b08520bc44d885d4885301e403a85d508a604740ed85550c361864214868b08ce1dd464882c90cd1114e22384298c96107e23b85668717005436285c50b8e47bc28e8ec50aae546c0ed844708aa3194aba853f044a319a178c5b50b7201ea131c0b90a5d08d60ac858a842f10a48074181913a0e841cf814d02961abc14384070faa178c359415b885a366a0aac7910025024e049855481434574226855b22ba43dc261856d12be062410e80a0825f31f49c68ec481070e0c95586bc807326e43b7826312e500561c48393002a14041c2861f05d100563dc8015071200e416380830d8a099c09781550d160c74178415584ce1b143458661085a056c22980af0a260554294415b8726168c2c780af05d105560f888e70d623a2a097c7b9010604bc1c283891c820fa40228266825f1b143dc82670072020c0cc82c30d1e0b1c1c989ad0e763734330823f15fa109485188b106ce0a5c1f48d771d921482041c27107120e4c3e288070a4101ae170806a80730e240978217025e0a5c01c82e90f72099c3d083930a42020c67885be810702bc2ad8bff18fa3b1408a8faf01de11a46f980830be104be01c82e90f72099c1c486c502aa0b0c3d085cf025e14841c591a104e23974345821d0cc254a42268069171905560aa852100721fb20aac38900720ba41c98015083e0fbc1d788ab11360e7c35784530fa504be00d8235002500e63dc82670a3e00541c98389071e1b143d585010dae1b5418e80390b1a1eb42c985a9080e04bc0e78609058605540ad82711896100c0c082d08c130e4c1c4836d05a2182419d81fd1e4609c483d83ef068118260e788931832244c4558fcb0efe39141f886b2868311dc290412f8712099c09782178c1209c2097c2970f560c7450b868b1e461fe4164807b01f22ffa01cc3890daa1b5c28087b904ce147c00a838f0d8a00e414b8b7d0586138c657897d111e04bc20186990c1209c450b8f230e2e19840fe821702d611341a080b5201612e2304c4791b2504be1b58c5308f207f46c98f2304e100e63d5831d07121b5436b86c90a021ee4133851f002a0e4c1c786c5039e00e4195815504e2056c09783c905a206045de840283031b5c36a84b9104e012439b8e4b106d056e1bb8c4b080504be3d5831d02aa09c4097907a82ab0664405412f87260e3c625840307e60fc43d989811226056a01cc1cf071e0b0c271836d1afa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155c1c985dd05320254158925104e2364c3ce83888563100c08e82b106be492c08480191b2611941c442b186ba4ccc1fe4299846e0a6489442a78a6a112439289db046e0a661b1827703720bbc1fe429186d20d441a782cf07aa004c1ee89eb17fe14f42a0829708920ddc2018ce313b6046c98d8169019d0a26a35933084f70b1c289827a850f0b1c65082d084f7157416882c70d56099c00a827a80771aac00a858d0b6e171416385130076099c168855d04f732740bb403b807609c42e289c50e0a1f6c6cd82f70d2e183430c854c84eb05dc168426d8636139464f403b8e4618e42db85c5058e144c4e282a90d560054136887d113a24dc35c945b090e1e8429083ef11ae0a242f2803a84db271438287a105a21c8c2db85c5058e144c4e2858d0d56005429088d7063e176416183db2a16328413382250cce26641a9426b979e02ba065c53311fd00ee2908389002a1aec14386b9071e032c242803b076640b42eb42698b3232ec2fa425b8d7e1aec39484888443472c04a41ff8b323af20dac55f1a7a06d45c441ed8e4214ea0e9d373248d06d62af9530835f0cac1b98694830f4a34a358044828f02544fb95a50522491a096c5890259005600a850105d2029604b80a4825b51141b040a59a261ea2023c22307020f8a00ac015014a011c09684830302051c1634181aa16155c83181db1f5e15348dc84550a12189a0a3c389014a011c138812d0d8a005404084830c96051c20f415589ae2e5a0a3c2e90daa1b5c1c78147202a0e2a0a3d50b052e0e3c18982d0827b16ec2f68d3d0bde155c83185391f5e3194097934b048217cc235821d053102063ed80af071209c431c87c70f42192c09e8081058e144c29083ad2a160a5c0a381550c56142c00982c3063e16f20aac7db0c46494c0d7809b2b160474755877122ae4efa0a3d50b03b6494c31440818fb6155c040950b1f5e120209ec7a11a1a148204fc5ed013d04b605280150d8a14743ed87c7025a17b4284809d0fb618ac18d9252825b1b14052851d002a1f6c3e38047027a00643a4812d00260f6c28587710ed60c6413a826d176206e41af412d808e1b1400a851d014a027c02380150a3a04f400c86c5014a1f6c1c482670da61b443e3855d025a06040a387a11bbd051e16583ad07b201ec0a3815503a6064414b826904d643020c0c6c5002a011c28e80a50fb61f1c133813d0e920e241d686d30da21dc428583d9028e114a09ec047002a147436280a50fb61f1c1338389027a1574096818104761f6c00983810a1649ac1af418184761b143ed87c7075a1b4c36887a102ab051c12d8296828f0b0c290831f07de0b1c1c78ca9111e0604057412d8fb6099c138840303fe04b41ec80130a423e94161413d802a147402380a50d8a027e3ed87c70aae14e4632808180de06442ab87db0aa22bec0aa9068808f011c28e8187027a1a2c03c86c5002a06cc05280811b361c740ed4081808e14740c3868b0d8a00540d9809b1a7a1b1400a80a5008e14743458187036604f49e3822105d2027c04d8081013a366c6dd840305860dac0fe81b50a4217cc1f78b4f0b16222c0a388990a49057e02b815f0be504f63628015008e147434581870366027404f809b010207b46cd8dbb014a04f468c81b50be617a42c581592ad6015a0dac3fb075606dc9bc413d813a36ec33f81b507f604f41d541b58be617a42c581591bca06d41b342798d2e366a0f8c11d0bde155438e862883db1a2c0d9809b135a0c643b6876f0c42076a0d9c73b135a3de400c85092ace1dba0c3c04728fa147209ec1b306cd027e023851d0d8a027c791413b8e763d2ca69409f808e147405280150d8a1a2c6cd89a7088e04742f781db0aaa1c749778e4309ca0d141b04047814a005436287db0f8e027c02382c70f42023a061c0190e764002047c5570a72076c00c873b088e091c8008f21010a420417c8dde808f011c28980ae808f029436280150fb61f1c335804707ae0b3c1ed82cb0a42397416182670b4a1d8c20181090d2609e413d838700a1011e28f86c5014a00543ed87c7013e0e241d687ab008e142c168807b07b2004c0b58187031a064429082c307de0c7c061813b08060dac83e82670d1639746cd8973011d04ee161874b027637d417e89ac82770c7c168838f06d207b2061c2c3063e0fbc285807b02d60b443d5874b071e030c09d836306d204f40f6c387052e03846548ba71116224c2598899175e0e7c29682b1087e180209ec041072a157c09f413b858619ac084823f06ae25cc09e8e5d052e3bfc13340c386ce0d84123823f072a0064020813f0c2206fa023c6c5014a00543ed80470ee21dd439d867b2a9218ac0de81ec808f1b1400a87db014a1f1c04f8047062a006411f8d3d2a9218aa023c6c5002a1f6c05287c728960c643af809b24d6091c02392772001011e315862524a604ec023409f813e142439c87710ed60b2c3498318814b005436280a50a12030c3ed85c50b6e27142e485cb03e21ce417d877104ce0b4418b82cb0592100c1638513013e34f471c8469093a3c8418d8555052e434c1ad8eff06aa0b0a0f8c015018616dc2e282c70a2627141c480a5099209c4325863905da179416887a10a420fbc0f883ad07b60b0c18f8e5b10fa24a444e866f0a4a0e7c22e814f0fc107c63628015014a) (ReplayFast.packedGroup 6 0xde40578911136a3c7437b878f109a237c49e889f0a0e231c206840f18560c240b681d10dda0e8c1d0859b0d6e0e7201cc7a1002600e410d8d150a41086e3c08967182255bc38a8e4109e2417498b40398f42004c1c289c3155a2a6c55e8ae10f0210fc3198967182200e46798d130da61cac0578513136a4d8420341fb8862051a047c78112ce2e845af8d0f0bc6144c72081a90e2a25b46d783b7125a1b34ae0806f136a2a0c20392cb1ae2256c2cd81eb1b724d4c853406f9a1e39040d487152b82016c36680bc8037343c7208715235a06a400d4039a96e2af2009c79d00721e8429087c500721e8429080130586023c03780af03f60da41b58b35080507ee1c985dd07de0b0c10d81fb142e397434581fd134e14341f783af063e48cc1808b6b0edd086e1c985dd07de1bf40fdc0970fa500e63d08039015e01bc3ce80a6828f0c842374039802601bc331808f028e1bf450b8e5d03fa07ec3d080af16b61a2c54985dd0f961c4434186811cea00e20fdc01300de29fc3d0826f14ed051e037879d0f42051a0c4c715190a02ba0c3c393052e073c1c782d105ee073ca9f84a9082905360a683ec82670c543b940f987862882077c11f0729023e3d080af011e01bc3938520813f1a3414b408f802601bc3d080af011e160c3be801300de1e840578663011e160c3c2896712de30444898cf124523ad44d18a950cda52c43e581890e861ca420381c70b2a180a047c6630bba26cc9aa8ad1152629fc0e083af0f06259c4b8889b10020e849c0840f029e15e446a88111cb50216996840680df171407787db00de155c0ed808f010a46e437e8447013e18a2042c0ef010a023e2ab85c50a7201bc3d087db15fe0c6c07c842508aa26f404787e8810b17142ab853901de076c03787a10fb61e7404291b9084a18bc31485090bb2030c9c840ef8b8a01bc2ab81db0a72061c57f831b084a0064077824102660bd412781d3043607ea127c1870b8a155c29c8aff084a076c18d801900de03bc1208133049e0614632822b28d9061e03785c50aae14e40ed8013237209f415886270f3a176469e85ed2712091c0c3839506c60d7c2a5828884fb01bc2ab81db23721e842e285390562189c2ec87c3002610b4052879d05d902961bd93f2803701ac59f40138036004c2e69291014907061f78a9281d3079435340a5803602bc3ce81c101d2029400985cd04fa1e144b78c0b132e25c44008c05093e0f541d682f305dd0bde27a85db0c0d0bce1f480a727324d041f7925b1526292466f870b18350bbe4b78971181620044cb840d081e50744888bcf0f9e1f345288ad11462072431994cd080d0a464b3896f12e2226c6058801132e103420787cf0f9a300482782dd139e073c0e682ab1491051e0a380ae81d3006c009829101d1055e1f78a9a81d3006c00985cd04fa0f741ea81c10aae1e7429c81db085a12f40ec86270bb20bb2053c0a71a7102de3bd857e80371e7422c81c10036171405285cf13d636443c4896f1816265c15485bf0b1a02dc1a981fd0f4225c44008967182203a44b78913179e17747a6939929623ad40e3860281d32b545288ad114d22a4c1778633122234841f78d130962300450083b3102502de06881c10036171405287890b7e1e8405b801b0b7e17140a3401b8f3a02940e0801b0f09029e2ee9390803702bc05281c10f42006c0a382f3122225b449686fd256e1164195851f016e03440538d610a821974226952902ae02d40b5844701d24e4441185dd0bc61acc56a8a69246a2b4a179c78908b225bc605899712da2fc46028459016e034499d854106a610b40fe82ef19e2306c54c8a49151a1c2c43142ef95aa4ac456840b792de302c17793910f9e0fa49cc925b016d0bbe488896f181625b4468874b0bb21774a9285e315aa29445498d130e223dfc39589ad14d2151c6698906828f083413585dd19e24dd49a0401b8f4211640e0801b00de155c07e81db0a720764216840b0f760ac431385d91a7a0bb495b8faf2426051c04a8245051d0bb66a38494856312f428840b787de2a4c5308a49039e1bc2052c79d0fa253cc05b80a48503148404b8d1284fb004c1ea8707089e30742a042298e4a01ea05bc7d10fb6006c140801280371f6c3f4801b0e0a26f438180fd016e0d4c99d822884df33c405742219aae0a5a0e0c1c104de124415885cd04420da43d080af04fa0bb41f482c88533085414c42ed86c2492c08e801922521c9404a85350a921232164c37b179e2942153c37b149509f603b8ce30a82112408d89db019e4c8c0b4426f8562173494842218b8a4e5c0e0822106f60bb2110c2b100ee01e41b481c10922014416482a7174a08843838523248d0886028826f044209f411d899285db07041538a59092207f41118a531c521e7434e42c9854e07041b48459069a1e740fe869d0922088c1bd8a591c52294a158c1c106d2004c22c834f069a03f403d821f09210a9e2e283690fb60a9c009834f0f8e03f44de42a78b8a4e5c148c7db0503155c3c8422180a209bc14041c1815e0a4407d829700a20ddc20181c113d61e8414880fb052e0ddc20180fd06d20a9c1a6879d1b22088410a838900f61c942ab83930bba0ac4164835f25a60bf479093908593364c08442b1a4a21ef2153c29101f60a5c1bb840306d2004c76782a70a72)) (q (ReplayFast.packedGroup 6 0x8b49f2855484fb21dc046842110ea22dc43282df281a0f3a13dc6d320961942135c7a1038108361b5836d0fbd06369fe92d88313168427f91068277344c3d08a92815b1e9454a402b805e00ac01690f3133d02067998503015501563ce80810f4200e410681890f420152040c7a100722b5c0ab826a80ab4d04135403b9822306439f8ba12b82421c88295d50f1e190c41692d880731e7402a8389007200ec00a8013058e0e3c3d08521027609c432580af05a202b413386fd010102b628986391c9210fc650864f064e166c056891a827701543d0852100720e2401d8013058e1f6c057851304f60cac1a8827d04ce1bf472e8d9b027606343e3427d85a20ebc18f8373087e100c346827c84f71e8405780550a420e2400a8013058e0e3c01c874b0bee0b0c1a7826706ba100c2d8827b05a2156414b859b0b2e05dc491892516da01c4470842f113e0a141038309057d0dce319876286b73c040394355863e0ebc79e8ccc80ab1e7402a431399e61d0c79c881b080d07c619186a91dfa194a064c2090a2618cc3c390e712ce0c841918c1117421d0c329812b0d51015601c8055015e03243d0801303e20d54289878112ce25b44b88ba11832226c496880116be4e4418983ef1a263d24a13836f063e396c29291630ae21072189ca99152e29dc2c2907b14060dbc1f4822d06260d9c08a800086ab07c401c805501921e84a7a80af0a261e044b3896d12e22e845f8892d10022d7c9c889110bb2178ca85849106aa0fbc6899427275a3c741ad8723188a295c3c78049113e499c500435b95ce295439580490f1e1e541abd267085d0d564888a99152e16145308a8d1492256c5cb8c45204e286405d896083e300e402a80c90f42004c71040c98d161f6c37e8d9b015e004c3d0834f1cba07f408880c90a2610b40d9878512ce2e84294858d0f8e0d440c6c2cf07be06340f840c9951e29ec1f7831f075e48cc180876d0e224c5a02ac7a1015e032401c80131c421d2c02a41d7aa2a0e0c0eb40558a2637043c08e7712ce25c46088ba110022f449c889110bb2178ca85835515be4d0454c8ae714ae1a741f383f5064a0c9c62280550b362c7a1aac5f706ae29541bd835486af1e04488896d125a23444b38c110a2639dc3918a03188a41ec68981eb136a13c49cc8a491b72237c1f3837286ab1e044b38c1117a22b7490e82b7152d04ae289859b2581032601c80130f4202bc064874b0bee0d54289835b1e36259c4b68965113623440958adf152a2a042788d13075e0c7c72d86b5073d04ae60c85130746344c09586330e564f7c1ab43a3a9722a621adc68d014a1e144b38c1906b62a545408a53075e32aa1adc51306b60fbc3e6839d8e2226b21adca77151a292407094c686ab26ac55d8ab7151e29ec31983ef06de1e0c98b89670e521cac60c889b1cb6333429282030fe9032601c80af0f421d2c009835d0b6212443c3896d11a2259c5d0866b0bee2444064835b268213c41f783f1273205b45308a49136a0d521adc787122225bc605899712da23445f8896718221f34600835b073a1cac4aa86f711be231c15b8a6b154e294c78e850718550ade28987871222259c5d0816d056d0e765378a57008e2aac0249030856f1e1c4b28d9d18021f344b8880112ce3044319872b12aa39dc37b878f064e1fbc44f8439081a4d844f982b7080d0d6e54c8a9514c22a34524895519e60d52064c4910f0e25b446885f715762a3c5508a65262e29346a387110e521cac48385d908b615543448d1b06b603221b9c43f00e10d7634980a886370c6c64f43579822144c5408a851f32297c53c8cf3136a22d421f94c71046237c9b080bb00e203921aac43f11be01c2088c369014a39345e981110d210d466ef8daa869f53d427d43458b76542a18ccab91506443c52a4315a41a0fe431643138f061f2c4b3896d0bc617944ad892d0642280c6228db885130db41b5828885f7244480a95c11b710bde052865f1c990bd62dd854c85e7104c727840e81f307ac11940bf8f06259c60c8c110d6602fc6dc8ef301f245fa177c6db0dba2894326877b1a950bb61908db8856301ac83d42898806197c14b427d852e03841b690ae84df0fe4272873d08d21e5c5b3425598222e8445a8efd1695093e4f28a210ea909061bc837b14d6197c529421b8b3605d465b416d8a263c2a047ca650cbe293201cc79d007101663e58bcd09ae4672023c0590e6100e62fb80130f4200e41c48aab15de2a6455d93410f021f3c4b888010f9a570499c8c01008e305c5378379061e4a2c20991090762413c58f8575087613344288b8103a1011e1c4878112e220044b688d112ce30444df8adf087e023c5378379061e0954023408f95be10fc1c487cd0e2226fc11f868d0d3a011c82784130ea21d3c8ce8cbf08b64c62023cc012b8228ec3c785131e3a4d844fa40398bee1e8401c816d0e2a159cab78013008d01be2cd95c4808f1c542fb93170f0225b46d786cd076e39043e58d132b820fa40d489a3008e55c41bc90a709ee185c4e7806f085e144c53b859b2a2a32dc06f8a48808f17643c08e4103520fa44b6892d0e2a17dca858045243a18e44d292cb139e08b4023808e82db055c3e68aad266e1cac39487230e220e140098abd1536270c32287ab0f02259c4b6897111362344400928d2ae2) (ReplayFast.packedGroup 6 0x1d2c19988b30a5a1b9437188eb13a90cce009832306421dec31882c705d20e3c2fb80e3066a0ccc1de8fdd0b5625f4844837087bb145c40d86a9080e14c4490937a87b716ac61743d9879a16b4071913a87af0f2c1058c9683e30f342d680e3174d05166088ba117ba575445a90891c2607c2025c04b156e004c2fb89ab14f62b040a2878086e3019c20388e30f32141c219845d08e9094e1e68fe51985012e009874b04a6012c4db8ae507ae0dc452943d780262b943c08967000a2a545d080e107ad09a60fe816680971d2c2fb809104a60f6402587810c62259c4b68c1111a22f441348bdd1c262e8460895d51a2206bc1ba8b1d0cbe292a025c9bb155210fc3c0804b12ce1ddc31b863518222e845ee94c72376422436543d9802617dc3a589cb1562331c576863100971e04693896712da0824101820b18222e8412a88d10ef62c7440d8063100a237c4c5917b02fe443c025437392ce5754134435b802618c44e58a75267e0d6a134c78112ce2f748448c1116264dec203881b1cee0c8c35493872295094e00980910e962a2c4cf878112ce094c08f826884a72a0c53c94170f0225b449689a51502349c0528013151629e43c0896d125a37bc4b8880112ce2f7421f94a50dc60aec4cf874b04a6092c4e4919f085e28b4440904f05e5094e0098a47151629e43c0896f181625b44688967174210fc4cf85f714be094c1008b8100e2283446f85bb0d66413c23840e986e61e02064d14b1a820aec074409181920b1c16182670122004c2af82e9071e1a3408a84030626166451c40c9802603241e8cac114f60dbc1d1c3a30f0a259c0028fd081930f441b780c901220f643c3896707aa001405683d106de024406483d90f0e259c1ea8005183230441ec87a5151a3a7c735950687ab004c60c8ba118222b945588cc72baa0f521ecc7330d2624ec6b781b487ab004c53a933f232a3c5c5a58f5d1f72425c25982bd0d950f460098a8b133e024408f874b06e31e044b3826985a60d12064c26906de024408f874b019205041b889b70f0a440c4b38a9505a611da1b8c09104d20dbc064868d06e10dce16989668193004c579868d01910c4e2dd854e8193004c57289cb14ea0c4c064904686e305043c38967182251a4a3882a484d31e044b38c1106e5024604882c7052e09a400982d10586099c17495210f4a100c29083711dfe0c7c1dd87771a9909a6048801501220a5c16382c306da0b0c070801305d209a423b85628747004c56083c50a890dce1e88a788123004c2fb83d5012226ac55b8a4d158232f40a2c96713fa00147e88aba81230244a9083730f0e259c3d28013028a2a540028ae4828b30440a280051d3e29845248a8d17523bfa0a2c01314ba2ac40a28a748123004c0488ae514a605041ba92eb1c7502461ec81410122295c2508a4a812305041ba8cbd1c76259c4b783cb079a30445d08bdd181602444ae8bcb132e0e8c20343d98026272c5798a5d06ea03843c3831312ce2a7c5d083d78bea11da1eac0130cd617dc3a58a8b150229ec5238a79087e1e044b3896d18222e8446891bb07a254843998a5f04a62e04038845b0996237c34490011a36230ca8e8463082e046a1e8c01315022a2c0a08f99197d0e8e3c2896718322e840708035103614b418283a2876f004c57283b182822c321d1cb012b8e0c8419186a8873f18e480c43138c661e1c4b38c11183257541898e5a84930be4124899081232b7c555809122e50e6e54a8a8f197e2a321b9d2e30d290d761ae852c84a7291c52f825314f10d7651e80db13090ab638a8e2919d2395c7208d0f167e53440f182e1055a0e6c46c43519d821e3445a433f8ef21e144b38c19174205b42688d110c6a00ce3658033067d00e62c785dd0a26259c4b2896f0ad22e844508931122600e4294857b2962405420d848a838f1ccc8d3415b8d66208c3c289671742304434d8631101e101c1f393b927d1004e3ce8012815f07341d9840e8103177c2f081c680ab05cc1008d268027004c1a840398b422462009c7a1015e015404086fd0072004caca835d0b1e1e042898967174214a40ad80a686bb1e0401c87a115262b5405780130102565428980550dfa259c5d08c19014e344c4888e5d0d16366c388895503fa10b461e86831dde208c66685290a5a29a41168245154a02d42cd923f01c904e62c785dd179e1a1c488883f027224344b38603080a1e1209cc513174204e2040c08106a302bc01c87b4813f0b0c1c983ef00123b2404f434f8da6200c32842c9850a0be424c42bf8a2e14544b6892d12ce304420380371186206c5a5817284d7229425d927e827718cc369813a8273228429585611e6502063c080af007204e43e5896711422e8400989111a8e09ac5688ab715be163c2898729010214aa135c965015e00e4488813900aa1d2c009826b15762b54289858f122a24c2135d4b10f96259c45080550e9626d439488df057e161c135896f1226259c5d0858f1ada1412135c03904d61f3a15fcd4700261e8454742079d722b5209dc2070ca104e601c80af02721e840534139815e177401c801315aa04ec2ee85e50bb21f244aa8ad1156a1e0409c837905921a34534413992ce2e840b6897110023044289863313660adc13d8a93080e04e42cd902914a1071e04681c711060bca142c991022a))) (q (q (ReplayFast.packedGroup 6 0xe1c52e41b1802617dc57b86930f0625b44b788d1181605e426e8ab1033617642a6810f0a9e116c52e810719ce051425884ad08e9066e1ce87ca816f12cc05b417980261b4ca908af2816f004c4b8880115ee092c0a283c302f2103c16d83f110fe54844da8af28057004c007802b15ca02dc05c417d80c208141848a1b0686105419181d123ea039a05bc01315ca0504535819b015900ae007802b017202da008c2a9041623cc8f7909701a2004432a40cd9222033205ccf030f0502de009802b001e1c3ca5787a5024900ae00780b70dc61b943c1896712e230146088bdd1832228400288011bae00ac25d842f080e220c427883d078a261c657891107d20fc42c9878f0992178c3e584d501720b6c0e8811f072a04b205cc2091a6e0cec2b0877b0b0102de009800f000e147c4e58a75267e1e0c092896712de0e5c6088c191142244c05c80b7028a00ec0e680cb20ad02e603184b10966129c32990f30eee18dc31a90f90afe210405c87ee816f004c369898c8077004c3c1891112e220044b388a1183230444e5803b028a0f0c79a8d370676194c05d816f02ea1dec19080b7081e15f420d83f10bc62e120a2c0131222272c4f68407019b2554adf89b48077004c4e5803b019705f40bf83428077032c2d9400f80262a04545800f0db22c143c1896717ba1ec40bf803b08ee39aa01dc01312da36bc4b38bdd133e2a2c2ce89a92b822444217803a80672c1436c878312ce2f743d8817f2446289c2ce8033006f101cae089110d6500ce3c1896d17e236bc4b38c1105720c2c32b875b04c211cc590400f80262a1c540899f15161e0c4b3896518222f7440c89a90066092ca908a851f3205045e5914919a24e740bf84070d4e115c00781e503c6215412d85730d7d00ce540866b0066002453f904d006e05143d2801314be2a2c54280cd04021112066c01315161e0c4b38bdd135245044cf8d830b52101c21790871032304454282a50ff61ffc4aa83f1019905160098a8b00b71e940a0403780261e0c53f908712de244c4b38bdd151606c42ee8c85179e475466194b1008e10047de403380261e0c4b38bdd15022a2c00380331b061ec47358477002605fc5458e6b1352267c2ce84070aae174c0ed801905ae26d414a403380262a2c540800702821b3c00b866b1222155c2e981db00320b5c3d2894707de29da003c0330026001c13382e9006e0e1436c82c70586138c587855d12fa3f3c48f88eb066e435432740338026001c13382e9006e0e1436c82c705860e3c01988ab129a138c5878c9712fa080c105891f11d6016c03ed5c113c600ea02dc82d00b616b407183d90a5e0c8c21c87ea80b70cc421787930882036c297404b8796082c84d403b8f1e07b45e68ee48067004c003826705d200dc1c282c705860e3c5ee911d0db21ebc7098c112b0e30645d08145060a0d72003c013006e00ec9ab8013006e00ec025800715ca4acc5688a8115c22b743c083391626259c5ee911d00262b844b7891315ca259c5ee87af136e10bc14e88c512da24b46d7856917264414a2782e517f245941a54007806e012c00386630065001e0098037009607c401d89cb15b62bdc5768007156100ee0098037007629ec55b805b158100ee009804b00fa012c331803a835f0dfc4b3403b807600dc0258033806607c201dc013006e012c0f8803b035e0dd43468a5c8077004c01b804b0d4a259c56d8af7139600ec0f8c013151629fc6a18a868097004c02583d080b756f455e404b80962a041b7805a83bf27242178ca5179a23ec430863d214e08ca02dc01315ca1e0c4b38bdd000a02b41db404b806e17dc0258013200a0dbc3c1896712da3014608892d17a2016cade8bdd21122ba48998631194a275202dc013200a0dbc3c1896718222f444b6892d2baa3c3c57b8aed0f964a843e68631188a32941f989cf017e0bec125835a8097012c02d836f0065016e0258013006e0dbc57b878312ce304460c873f12da23445d089cb0bee07c4558805b197e2c7419f81de83e3004c01b836f0f06259c57b8c191742272c1778a5d0d1a0f52025c04b014b02943468e4c8097004c5458037150e1b6458287830b32259c5ee91b708ee29da01bc013006e012c1c982e905860b1c2d18caf12fa247c0fb80918712005413a8266806f012c3318013006e29ec1d18ac0806f012c3318013009600dc03ecae5256633145404037809600dc01980130f0a25b4468896718322e8460889cb1562331c56d818d2baa2c74a638e5304aa1de431a84d10d9500ce3c28967174230645ee908900663044015807c80671de4019403780262a2c4cf8a7f14f2168c3c28d01087e23e44b3896d12de15a40a086e50dc6330c3bb85170a2a2e8449689131a4e14c47a6817b145a00dc541952114bd01f61b9878480671ddc31b863500fa00ca025c04b04ce02441388631058e0b0c168855d065a07c4ab985130b76542c197c36d052d07c600982710c620ba41c785f70e9607c428b8515065e0ccc10187ef066a082c1ee85ab09710cd61e685ad11dd0cce7748b4a865f004c3a585f7071e0ba40f885130b760384a85829683e318c412a924903e221548368c73119a24a42d5891b0dca036c4d28b4b04060dc2196c631058e0ccc3bd832d065e2eb2199c0130c620b1c3bd82551252269446682e9071e) (ReplayFast.packedGroup 6 0x4400580370f06259c6088bd112e220044b6892d1b5e40143db80070c6232946f790870d661bdc5bd801d23e62bdc3e58f1f0ce2093c2ec80bf07863b1407c8e9928b900765ee90891c6a28b2005c0370022002c541801315da0f144dd8ad30f0606fc661896712de30140b885a917ba244c00e8a6d2112421c1f483f1241a28acadb8a54801700dc00880070f06259c6088bd100261e0c4b6892d12ce2f74608863100162a2c53f81b1210e0a4c19e400b80261d2c0658adb00161e0c4b6892d1bde18c465290870d6621fc3c788b90dee25c440089671832304403080630786073416d82091aca2e0c19d86e9028e10645cb400b8f0625b44968def0c623294843878f104a25c440089671832304428f800b0782082c90b88f321fa0c8c7e9886a80171e0c4b6892d1bde18c465290870f1e20944b38c191822147c217939d2772080400580e7006908060098a5d0f0625b44968def0c6232943c788250dee25bc4b3851f04021dec9f587d91d7611ea100c42f182222d419181470f2610dc63e84a708b6212205bc013268a41ec05b40cb8e9608043c1896718320f3466181f10412032a100c78312ce2f743188c11036225b44968c05067a0fcc00e41bf8dc6169c6c141ab80262bb465286f716f61a1446e8af325f200ee70684aa806f004c2fb8011000e147c01b824b007606fc802878312ce30445e881ab03e218c43c1896717ba422460886d9160a1e2c5fe87b1273a080c0bf87bf17ad06fe01d8037002206fc3c1896718222f443a5824b03e31e0c4b6892d1bde259c899863118222f740d88971100207c482783f31ad2225c17941f18c6232946f7833d011a0f24441931d198506fe01d8bb700222a0c1e28bdd000a33443238a9683631b943d882b90ca106863c1896d125a259c0bd83bf1c3505ee5ee8ced0c6232948998a2d101a468a01dc01300222bb43188a8b139600dc12585f7000e1e0c4b6892d1bde329401d817b15ee3c3c5c98c3f0f9606a417680be82f7004c355878312da24b44b38c1918222a2c3a5817b002e004c3188ca51bde2a2c4e589110dee239445a832308f62864558417b802618c44e58321040600d4268833b1692194c0bd84c480e7565c3e5403b80261e0c4b6892d25f20e943e5845b0bb213742a64037806e01cc0d0803a835756f457441a18f06259c00280072b6a155c5ee8c19182208243844073807601cc0bcc7a514ed058e013840701a70f2470d4073806e0044a0b8a830f0625b44968ca51bde297c4b38c111ffe25c44008daf133e00ec35583971cd64c4c1f789e31ad2284201dc037002217dc003851f007605046e08783145e259c4cd89fd14dd00ee0a0801115062a1452f8f490f064a843e580d312ce08c41178c1117ba20646a089630f622cf43e6839911b100de009801115da18c499f8a751516272c2fb80070a3e1e0c387896712da304460c892d170637bc652803b006e2bdc7878c43172630fc3e58419035201cc05f403780261aac5768a75267e2e0c2588a8b0e961d1400989cb006e3bd44f6403b80262bb46088b83096218c46528def25f22bcc3e587cd281a1b1c0d4803b139d02e618f8bb4806f0ee47f74011802200dc0b180b9001d004600780112b7a058a0b2c6c51619058e008803702a71e0c4b38c111032005c0098ae50e962bcc96686131cae343c72082e109a6128c0d48cd6824b004c55840b780262a7c9a28354806f00440078037016e1e0c4b38bdd1bae44bcade878312de244c4b38107136e2b4421785930bba32140a481ed0e9a181205bc013006e00445728adb0f063214911896d12de1c846d7891300262b6c2ee89cb03562ac201bc011001e1e0c911896717ba02dc6eb912f020e04944db8036824b004405b95bd001d041e36f859d1b0502de00980110f0625bc605896d11a2259c60c8c11244617dc007800715ca2ac405b81070e7e570448886f70f1e20bc26e8013139608fc34681db14ba1bcc344810b08b644c4217410780262b944b3881918222bcc72b8d0f0aee0ab205bc01315ca00443a5878312ce30440078007045629d46cf8af3002617dc26e85d32a5a076c37981a0802302dc0098af7001e0f14008878312ce2f7400b92f4816f041c00880b7024904ce349823f02a61cec09b8133003102de23b8e6b2a4202da0a9c163023a17ac1fd9549037d04960078011020e043e125847700cb004c4e58a9f268a0c7c1d78d131a8e30040a9938113c6103c16e8a3110fe0c44030806522c63fac15540b98172004c0158ae4820f00440078477020e004c0924107805602e205ac01315ca1e0c4b38bdd0f620f2c40c8d830b52169c4db87fb086a0acc252944e8057005c0a04011801e00ac00880b4816f050471d40b595c21e144b38bdd2a420eda008c785002200ac007896717ba001405a8a9b078a1e9497a40b597ba54841d840118056003c00380b70f06004c57b896712de302c009869300222b6c5e78c8507d21c4411f8eef1ade322a008c0131222306460886930aae174ca98819b0bb2178c087854f14ba041c673801102f21e3c3c983230a36500481780b5116a07f41d78239295e059454f417985ae5112008cc1918220f0400840b7802600ac007800703620c7456d80130bba1b1457b86930f0632144b7871112261dac0bc8bcf09e602dc1f48a071bea)) (q (ReplayFast.packedGroup 6 0x164c3c28cc512ce34ec4cf82d314f5043e00d8039142e029c100868b0bba1f2c388928d1ef20b34a6940a7814e043c004847700c5043e00d8039014e00ec23b8009209a268c21e8a98814f029c09981bf0e96043a099c78512ce11dc5ee92c5022e168c0b240a78072006c50b87170b821a2c4d38a0f093200640ac858b002e539c57e407d9782449c203406d8b32144c3c281af196d00ee6db896b1e5100e601c800900fa00e4004803b003619143a5806d014e29fc06a8a93078a061c66140a78e96006c322803b007201b400480a7057204cc06e406d80da2ad209cc5990a26352c1694039807600e40e682c307260b1c0fb8c470c960a5c3e683e9241900e601d874b007204e406a8ab514fe33140c3c59908ed04e63a5801b007600e4322806d014e03741cb8133827211da053c78512de244c4b38bdd1742006c322874b0b4634045f585690f663d3415e80a71506467c6228a290d662d7441184b10ba214a429881cf27d1029e4b38bdd22b501b63c289711002259c60c8bdd14f605bc4d58ab907322c3471a8be9078a10f462290870b4e1acc5ae882308560aec0e7806c807304cc12580390f0a259c5ee8117014e061c0b2403984961aac3c2896717ba045c0b28039030f52ec032416582de0014547413394fe03543cd8a92807700ec096c2c30726018403ec52107261e943258c8508ed00ee01d800900fa04b45698a7f01aa26cc53491cf180a311423b81f90f4a2b52096c03b001201f43c287a5025a0374403822a825b11dc4b38bdd0bba164c3e58f071e92301c2b482b280fb018c73589a3152e2a4c53091cf1986259c4b685a90b2625e44968c451482212a01dc07d14fe2a0c3c0896712da2f7440c892d17d23114843808d0d0a219446e811715062fa412587a5150a3d2431c803a822f29fc0df8a771cd6133c962407d80fa035406e878112ce25b460c889b103224b45f48c45210e023443d80b701ba092c3d2822b0c7206aa03ec01b04021e144b8880112da24b44b38c1917ba1e6c125801d0f4a02c403e844f089a045c3628e1108ed045e34c8dcd0ff2046c18b807b01e6045a058cad31efe081c56a8aa50f9a4b2c0d48ddb078a0b64419407d8d321e144b38bdd02ca198200ec9a3152610f46628a990b26005a00dc01d0016099c16181cd09c60e1436c8c9704062c3c4c1880112fe36bc03e83d7127221d4058801b038a0e22058d5c107de56a4720828c803b02c4005838f039a099c16184e30e9604cc290801d000e155c2e9826d03b613940968019141e0e5209ec7610c4d02c600581cd0586138c1c781cd04ce1d2c099852108ee09c43d280150712192c1eb8c9704ba2cec0588203090a0ac2099c31f000a0fbc45587cf229e1f3449a89e314620b74104820b03cd012e1d58f5320c500760058267003a0a9400381cd09c60b0c1c281cd0db2325c1018b0f12fa012c1c98983100218ec4c0891312fe24e46d78dbf0806018400d83890d1a061c00b40eb8f4a005200ec00b0726080400e82c304ce073400380610a421e9400a912d0806066c2ee813280c3073400283ef1a8e22ac0f98478803b002c0e684e30586099c003851f04e200741cb87a5002a0e2432580eb161a325c7978b3b22e225f41018d511bde23646c9401d85860734290801d0d9e0182009c0130279057e009815e8143004c05043a5802617ca1d1c0130cb50e7600993dc8307004c0c141038026040a075c01301d502c600980b08063004c018402580260092183c013060d0e660098640870f004c3054375802613721b9c01307490dc6009861286bb004c8ff435b80264d6a1aac0131e1d0d2e009945c867f004cace433b80264b1a19cc0132b550cde00985f4866b004c66343338026422a198c013295d0cb6009871a8647004ca4f431d802652a2188c01329450c16009851c85ff004ca0542fb80264d5a177c0130f6d0bb600993ec85d3004c65642db802615aa16bc013268d0ae600992d0855b004c97c42a5802612d214ec01325990a4e009934e84eb004c9704261802619e212dc01305fd0956009932a849f004c9a2423980264bba119c013255908c600989ca845f004c221422b80262bca100c0130639073600982e8837f004c5454171802629720b7c0131581039e0098af681bb004c57640d580262b6a065c01307c102fe00983e4816b004c57240ad802629d2031c013153d0186318831f000a0eec6de8929192e32945018def1c5e080c6dc401d802618c416182e9071e148418f8005077624a46528def1c5e1bdc046878f104e21ec00e80610f62158c64b897d12ee3aa443e8899223e05bc9f5406187760c7c37280371c6a16a44bb913b18a622640b791d2803b004c17482c30a420eec1c7801d006e1ec42b18c9712fa0354105891f0f2500de37287d6803b0eec18f85a901ba44ea008c01315ca3844568400b8026002c57292eb003a17dc0088add150226dc01b92bd1b822b7c0a083b712fe25dc4c1893910021ae46228d9313c6134c37b89cf090e15dc0a38854806f2edc009800b15ca2a0400280ac806b1e0c3e58d8312ce15bc942401d8026002c5728ad125d600742c98cc2803b002c0088a8115a2005c0098ae5257a2b7c0a087cb0bc202d2005c013006e004400587b7200a1e0c4b38bdd003a2bb45748005144e11dc9ee401d8026) (ReplayFast.packedGroup 6 0xe5460c807700ea1b14ac681bf02de05c418f943e80ef04741b14075810e0e5408e824506c24c8c082807700ea1144113866881130b0c05b8520810f30f403fc7110f821f32032c5ef01361a2c2af81d5022606d42a9929300fe01040fa813f234e442c0c9813d0c51012e00d868b134e1cec00c84e928fe3bbc507947900361a2c02586ff08a23aba025c01b0d1609e43b7403b8aae076c34585572a62269c39d801928da51fc507803b074a0194025870d0e0203cc043404b8d1651dca3c8a0f0d065604791876f044e0b3c30e804a80cb1a2c4d3801928f21cec04486150e3d000601e80650002073416184e30f4a027e138838f039a0e2400a864b0c722c344bf893928b603d435c89111b2641ec17084870ade1bdc0a38932813b18e44b38bdd10321ebc35c856f1b25000601e80cb0002267c0df8a8314f229ec2cc8f1d19860f1c0854001819600f405c80cb0002065c032803d00720274118812502de144c78e878512ce2e8460c812b202a311401386f7080e0f0404f8c8d02e1027e9b381fb195102762fb809d0f06259c5ee8427013e03bc071409d8136027400d86990f0a259c5ee811d07f62c341b083670d8a08dc132951d18ca19a2065c001019600e2087c4b1078e2d72071c11d07f60d82000c065007a00044cf81bf150629e43c1896717ba31140718a7b22d63c741e3816281c71e0c4b6892d150600e43d28f49150a1f2c5cb806d8bb2116ca8d4001807a00e400d800101ba0f14661858d0b32010c55c400180da019401e80390bee006c0878f1b04620494056896712da25c45d08bf1125a20046228911004e2134000816f1e3a04ac20383c10612081420a8dd103a1000607187a5055a08ac3e683e90001043e2fb874b021e1e0c4b3896d12de2f7460c88d11816375c80a8123132e04e4532809f15420e641e28c451222241c2ce920b0f1e117449741238f06259c5ee8caf0b1a010a087c5f7023e038c055809e821731140b140e38abe074c0448c7d1d8a045402187a509da34f406dc60d0c1e43d2036c03d0072006c03680db017101b6032803d0072006c0368231024a1e0c4b3896f1832302c80a8c451222009c37b882f062a05c406d810b02de144c78e9367080e10c41e08147221d01b62fb801b0c8a1d2c18a80e30f0a259c4b6896f12e22f7460c88d11816200480a899700da293455083990efe0f145868c450b3a1acc0b188bb11be10ac15d850702460d0a071c01b01b7010c2e185c70e2d02e606e80ab1571027e4d58a65078a473c661896712e2167460c8801188a24440be816280db2e841bf916880cb00e42fb806d00ca0b0c1388521013e032c163406580da065c01e806501b608c40df80dd049e0c7c3c189671832226c7608ccd01720c8ca9a901503c6053c5c240db80ca00f400d86450e96038c4cf80db1505038e3cd806580da00f401c874b00c629dc03280cb8aae076a036c03d007217dc00d806d039a0e3c16182710a420c7c00283bb1156032c04f83ef1a8e244468982c7140a24d4938840d2096192c06881fd02ea0c0451884070dde021c16a859d050630c205bc2c7039a28dc14b406d807a01b40df80dd00c61e0c4b38c19113654d480a80b712222422036c06d0b1a32d4962406d807a006c322874b00da267c0df8a8314ee036e1f787831d96259c4b88d690b3a029e5ee8801014e46da036c03d00da08c406e8063049e0c7c3c1896711360c740a690152a6a351c2bc814f06a21bda036c03d0e9601b401e80390036010e2ab8539089e3ebc83181810bda004c6328497008501b63cd8065934601b454740438dde1cd4361829b269500c60318a8f0b3200c201ec4770072036c032803d052e07341618521071e076c2ab89e1058d00f600d8039007a1a2c02140db807a1cec00d868b1ef2006400d868b134d019623b806480d308f4a214065807a00e403281bf14ee006c2fb878512e2200422381971cd64c4c1f787e70819019601c803d00361a2c3a5804300d205c40318065075e0c7c125910f1fb205bc06884d920c501a601c803d00361a2c02185bb088e076c08e85570aaa1e14034846712ce30640028a4904d22d02021c55f2a5e010c189406982ca2eda01ec477007a00e42fb8069058609c41638521013f073400288ab07760c7c1c783d913c20fbc68989e3081e3004397850e80d300f401c801b0c8a1d2c0348e6b013e267c53d8a8314ee0fbc3c28d691d9625c471d85ab1002029e8b084e0813f00e401e8069002e1e6c7358a9713462a345478585153200c43c28e3b0c7216ac60286d7171e117c4ea40698b7606fc0b78063063e0ebc887950b02e101868e78a60807b00e426c801b0b76060201cc01b00721a2c01e839300c2177410087cb134e1c440cd84be80c300f401c8061058e027c1a04061807a0e4c1618061068100f601e8a7f01aa029c0348ab5015716646624069814e00f406a8a7f078a26cc01c801b00d200ec3c38ad51986259c5cd859f17ba26d45e0841080d3006c01c80a7007a29fc10080ab0d16285c38b80d5078a269c3d284c10936006466a806929ae3732055c0a7007a035453f8a9303823fc2053c03d01aa29fc3c28967000a11dc549403d8e96029c08785dd026606fc0b78785007a163c4b3896f0ad2038c06d88a112263ccc6788f4d02a220fc05541338bba)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc004403d86de0014005878312da36bc00381250002039c11780090f4a007411580ad06b6343c18791670eb2176406a837509e63b140ed818e8013001c0008063046633246894005801200f4002401da51a2bf46bb804480130074002800100110076002803d0039012e03f928c807b0f141b787831986259c4b8859f17ba3064400912f0b5e278c014d5c100c9007600089c3045e0dbc0038005078a1e0c6618c050b1a164c4c38ad707d2155c831831b081614e2002c36f08ee0f14000878312ce301460c800512f216bc54d86c9130e005c9a0400981562af2003c00700020e141388719039a138c1618d130a421e9404f8476800f0024000801d000e191401480dd06aa05bc3e5800101ce2e4c0df8c6f12da24b42ec83e90bee00f40b881150abe0d9c5e38552807b06fc00080e718de25b44968daf12ce30645d083a317260fc40d480e10096013c01e830d078244ac15d8342809f06a42668713215a0ffc2588b2a80973cdc09587790fe100f60d4823100ce10bc41d89430f1e35c437591ac8053002417b801d005200044cf8a83150e3e5c53d878300a62e4c1f8896712da2f746d7892d223a467c0ef4029803a002402580750f06259c4b68971180a2f746d78801225e00a44dd8ab914da261c1e289e3223a00f418789c903da3d42014c96717ba44bc4b8880112da24b46d78c190bee1c645c983c5195e2c342d784b3005227248cf8bcd194a429c02740758f0a092c025801d000e1914004896717ba3064002912f00ea26ec55c8a97078a44748cf8315063212e452a832110b6083c0b3407592ce2f748978971100225b44968c19049617dc5c983c5195e2c342d784b3005227248cf8ca5009f1a8484b404b8f0a00041e2801d157a270c57480070c8a00242fb896712da25c45ee8c19000a24b4400919f084e32bc5868a9b188a278c1a285ab14b2012c0b380b30f960aec359815516b900760048001003a0e8c06e80e706aa1e0c5c987cb12da093c2ec892d0aae1e942a6845b06650076000801d150e2a0c0018a8517260fbc0bc4029878a278cae0871902c600a4404830f0bfd00a60b1880904a61de41908671194a36e200ec36f00160024000822f0aae00a404585f90f06491c4b3807917ba144400e40298012155c1b7800b000208bc2fc8783248e259c03c8bdd0a22026c00ec927212900260008009070a09c438c8393039a0b0c09682c7188e168c14b8caf0f9a25fc1f48daf241a04341878402801300a4331800100121e144b3896d12de25c45d08c191b5e302c4008997003a013c0df80d50672039c1aa816f210e57048538d2f031a21ac27c404f8496198c000878512ce25bc605899712262f745d08d6b009e29fc5438a7b1f1a0bac5f4805313922e4a027c3950cc61e144b78c0b132e25b4496896717ba02f4586912f0e322e4c61a86df07d20d7c11686710cea1de412995c11075007633180010f0a25bc605899712da36bc4b38c19174200740df80d501ba0ce4073835502de05c484395c117d20ceca20818d0d66062440289f1009d007633180010f0a259c4b78c0b132e244c4b68daf17ba2e846b5801d14fe2a1c7cb8a7b148e47040cf95c110410076331878512de302c4cb896d125a259c5ee8c05017a2c3489786df003a2ad45288a3313aa1de4652401d972630d40d4878512ce2f7403a40098002002406a80dd01ce0d545c98c8508ee093a004c6630052000405880090f0a25bc00e8a7914fe2a1c52f84c7148d007600086630f0a259c5ee80b7003a1f2c23b87a50bba104405ccad50d922b5a058c66300021e144b38bdd016229e453f8a83150e045c15782948163198c014878512e220044b6892d12ce3064125879b016e1f343e580b903821e9405840b98352198c3c2896f1816265c4b38bdd017201d6ae080748173198c000878512de302c4cb89711002244c4b38bdd15d21644622842b072102de4b8880112ce2f743318001266e1e941e28b0d15361d3c66f40298172047c3318001011602dc11881bf01aa0374073835502de02b43c28b930f96259c4b6818907e20fcc2ef8ba1183236bc5f8878f0d6606348b38028816f045433180010f0625b46d780b714fe2a1c7cb957c816f198c000878312ce25b46d78bdd180a032c58680bd0dbe1b8405b89b31df22a9455a90a709ee275205bc78312da24b46d7896717ba02dc92b87cd0f960fa42ec8367178e155205bc001016d032e5348a65078a1b02045c00b1d8a31f4275812f18ca008c04540bd80022b5c8ad8abc8173198c000878312ce2f7404d920d07d21f341aa8ef91f2e02de8ad8fe681373b1463e84eb0309022e000828f1d5d00a6014830b085d02261fb91a2810f340c04540779c22449455a4075a25e38d4882878f208610ba032d223020e02f2025c7a5266d00f6897911d1c2610ba01dca952b722a4a000c001007619ac01e82c30f460dac1b687110e76100c084829724ea0fec2b3403d8002044401dc001007600f414482c2807b00ec17b80008077000401d82c3065e00ec000836903ee192cac487cc8077198c000403997ba4104717833c8063164c55a40018036000401e80390076012c032803100ea0e5407140758062006c01c8001007a00ec02583fb008900c600d8039000200f401d804b00ca1a2c2f7808900621e140438967191e) (ReplayFast.packedGroup 6 0x144c06e8231004e02b48e789711002405404495350d661e3c0928f1d113e103c20683090436101a027c01b0012018c06e800700021d2c62580ad239e25b45be88d102e2405404495351a8e33c42ec8375009d009e0008b61055a344a00dc009049e037483d801704550026004802700ba26ec54b801b15d101760048027000e191402e83ef1726270c03f405d93462a6c5c9810700a60fc40b1401b92821e0a004c027000e002454b8075076a006c55c85991985006e765858d0aae076c02140098002006c0138007189601743c183ef12ce25c40048bdd100246dc5f9901520f60224a9a916109662c7a02ec0271346161454c806114c225b404e892d0dae1b5491a8162803700043a58027000e19143558b6100ba017c3c283ef076a259c4b8800917ba20048b591b717e626ac00d405f804e268c54780610b32144c4b38c051986360c5d083c7079240544888c4502c615d41a484b11086098c0a8405d800e1aac3a580270c8a1e0c4b3896d12de2f744688c0b202a24446228685128601cc03f91b700ba017c3734073800215d441886ef16c21d2c5308a8d16fa29240248da3131e2a4c22d855703b615344fb80430e6a34f406d9246804f01cc0138a97002e4bc2013c073000e191400b809317262a6c4e1802681274d04001815681173f9c98b407380e6022c54b921d076a26ec1a2801714aa2b9c4748e3b12e200244008bc10f9a278c4aa408b80e617dc00b80070c8a1e0c4b6892d2722022c31c8a0320f6329431f408ba6822a644df802680e70004003801700ea01cc322878312ce2f7413f93910d8a17640459515132204545de92d301263b82045c78312ce2f7413f896f181625b4496899700fe2a645478c45233e2902039c01d00e501fe1f7802680e701cc03aca97243a12bc56940738002001c6258001000e2df400b878312ce25b44b7897117ba20644968c0b10024e444cb82550e4618e45cb8a0320f632940e0939903520b940ce845d0d0a023435988dd10f6338424481e90d721b5c5e090410515013664280d4804f2e4c3c18ecb12ce25c40048bdd100246dc83d801ba2c212cc5ae400987de35a2003c007016a0374004816f00c61e0c4b38c11049e006c19a8d40803702d406e87831a260ab483d8b932a6a25c44008967174205bc8b08017004e24f40b686e8800f00240038add152a26dc2788ab717261e0c765896712e235a42d580a6800f002400389bb152e487455c83b50f063b2c4b389711ad216ac5ee880119da351c68989e31b6a1032003c01b0bee1e0c4b38c1122662f4400381a1009a05040d08016800f0014318878312da24b46528def12ce30445ee81b117a225bc6059133003617dc0048a8f000e058c4e4919f068a1f3c51d84b909760afc52481c3034e231c45a812900aa02ec422404d8f06259c608863117ba06c44b28d830f6235041df8bd70872101cac382c080370014004801b0462037403180b501aa05bc3c08971100254d47178be90f1e093c05783f5102e056a00dc0090f06259c6088bdd17a2006c9f180010c62259c5ee827f0dc61b944b7891312da24b46f78ca5007a00e40d081c105920ed4148403d84fe2a4c14989a11425006e569876927b50026004803d003602d40568063001e00740b8855701ba18c42fb878312da23444968def194a0224026874b1a8e1764027c54d08b6241c092404d92da24b406e835500e6310a00dc009003a00f43c1896718222f444b8880117ba01341da801b1d9501364b38c1117a225b44968a9714c22a548998def1ffe058a01ec009007a037400080b50f0625b44968631194a018ca9a89711002155c4fb80450496347c1d6824f017e278c5c9840d0552328a022c001043e08548f78228807b011401e878312ce30445e889711002259c5ee83b517e6006e8db83ef081a103c2cf859d22c2006a022c24b000d00f6004801d8aae136429e85390b76076c17a92d70b16005c6dd848f042d006e21788d48013002411880dd00c602d406a86310f06259c4b68971182224b44008ca51bde38bc3c7801b001e05c467d889f273a4ee200dc0630f0638bc4b6892d12ce206412581ab001733c400b400980161e0c4b3896d12de30144968913001e006c1da800900161e0c4b38c0512da24b44b78913001e006c7658bdd236e12cc1da83ef0521006e6088bd117ba2a5c5498a95149237bc89989a917d2421c0e789a10d660ad2007c00104924c92005c24b0f06259c5ee8007236e0ed40a0801700131e0c661896712da164c2cf892d15a626cc0bd8ad0800f0e7454b89a3152a1d2c0f840058656000600380050586083400d8001000a002424987a5000a07340008097014500260258006800b001c052878312e22004002800914be003c4b68daf0f4a002a007c00500022a1c0df9229262639ac3e4928a801700040028a87037e46ac7ca8d2e8013001c002800f000a001c946801d13cd0016002803d02de0004073823106de002c003866b0f06259c4b68ba117e25704004801d015a0c3c02292231222144c359878f0dee20145bd8e9d0256013c1e0842f1e3a165c6a5804c809f0dbc000878312ce2e840228005007a05bc48880e72b82488c35980070016002400e80ad061e25b45f8866b0dee2dec74e812b109a25c4400896f12261054092813505450116002836f0016)) (q (ReplayFast.packedGroup 6 0x76c4fb8045069a02fc18b920f046e08ec351403986f202b2013c0270047000400384910d7a0be4a8a802325a6377488940278002009c003837b02e203741b482f91322545411683fd0f0202644b6845b125a310400d80b4804f009c003836900c6006c018878112ce25b44b78c1117ba24b44898bd10306027c9f194030dca1b8c80a8def007200f2031c027000e026c1bd8a4919e22942013c027000e0da400d8017014a3182013c007002e026c34e837b14aa4684524401d8492179a003c00100ca009c00e80e7024a018c003866b042602b4034824f0f060c3c82f8c0101122f3c046886512da30145f89193026101a6013801d049e039c00b8e41045501960138063003a039c092878320be25b45f880070cd601949118089011a21946788d131a8e035438885d900ba542c0568171061e464a032c027003a054c073405d80020e0411f92510d1a3c84028829902350076003801d01060e940008007003a009c34580630426093c3c1896d12de1f3c5f88c0b1a261c447bc805d0d1608044d389ee807f0004041868b0146285c03d80fd0b82150422680b7048a3584649922b2b4900763a5802700c608c4003866b016a093c092878312ce25b44b88c1111362fc44008d131a8e1c4400e816f066a00fc78e80890a260adc47c9361128e15c417382dd05c626b420683a7015a09643bc8145197d00fe003802700c6093c00e816f066a00fc3c18d471a2625bc605896d17e2017600085f70e2204941a2817100a2011c05686930702356492d925100d21a7c0dc9254808f012494f9031147500fe0b7878312e220044b68bf112ce2e8460880b504620354057803f04560cc43ff8cf304f610ba01fc001210e351c689874b0cd61aaca908947015a0c0c7aa83eb081a104c0fe8171075a17ec1c19178803b009c03181250f0625c440089671822093c003803f003a00841d2403f9802351c05a823101aa177484380af002e08ac198827b0eba101c40687e2804f00040038027007e02e43c2896717ba02c402385990f5e1b140cc805d0dbe2cc4355916b057a2e8428981011142019403a40b1807e02e43c2896d1b5e259c5ee80b127ce02f43d885f7002e375438a8e411a1e4cbc0d491ad17f2273a058c001000e009c01f80b90f0a25c4400896711362f743628199002e2cc405893050f5a414481f83ef2ae210344f1840f2516270c155409f813e1eba05cc007004e020c1d28027007e001c04180b9017a38ec1d6804b0196000404980f70e19032e71d878512ce2f743d7896f181625b44688bf1000e009c05e85f7132e46dc0bf868b0e962a345478a6114920f1c2d5806711c601c421685270cca1bc40fe840910c5024e000868b1a2e366c9878092817b32d413f40b98002009c01f80070d16345c04180a30d8a06646cd930f0166024e34580a305e23c8c6cd81b30bd2024c2c5807b0896057a059c2012ac100fe01f80cb0f06259c5ee8d830b1a02e401280fe807f00040658027000e1b140cc878312de302c4b38bdd017200fc27e899701661eb415e805d05da01963c189711002250453095c1061e427448880648167032c3c1803f12ce2f7405e87b2807f00040658027000e1b140cc878312de244c4b38bdd017202cc06783ad0f5a116402e94030bba00fa067c9711002259c5ee8b8715ae070494540cb8172009c0038083074902ee10081dc817332d400080b9002e02ec28f8b3127ce1ec41d6817f1baa1c543c2896d12de36bc605956f1996116485691c1132e2c1a05cc01701761e0c4b38bdd166202e405d80170f06259c5ee8b31017b163401240b98f5a4c1426780b88177000400380270d16028c0418a1700f603f42e08541089a1e144b38bdd016e08746b08e011e4502de0ae80cf29ca162c27791e481631b7c36a8aee81071a2c0518db7053e071a013c0270282020c02f87831b0605fc4b3896d18222f746d78dc31baa02949f3956f0e2a343c28f82ff2382332c3a9856f160d020e0138083176e02960a08c1117ba1ec46ea83b5152a18cc1cd4083804e0e9400080270282020c6c1858d2522007401381411b061e0c4b38bdd0f6205fc6ea8c111b8625bc60591b7151a2a545308a49152626a484381cb0092101c4158da28107001c01dc6930105009e01380170f06259c5ee803b281e16342cc8025008f26ac05240258002155c9489063004a14e2013c0170f06259c5ee8027016246dc4b888010e961aac003866b17e602242cc87ad262e0fbc6a3840d09b60b7402340b1951a2a3c3a38a94804f000400395210b62009c010c0010e66155c2e989f703b61bd40618467032a0a6c12f8020804f1e0c4b78c0b12ce2f7400b80ff004e0484058808901663b2c4b8880112ce2f742c9859d0f5a07045688c0113522802059cc1b14d102c654980ab8b263782054cb911b8500c62cc8030814f0004a8a8991048a03640769322814b2a3c4a08abc81474f1c000409f8b3252f2049c2f10bd208d203bcbdf00ed020e054800080ff052c2cd83b3235d01d6002916b0b321ebc15e8513233e32dc2998067105223743a080e480e70a3c0414061a72e000202fc78317be4bd202ececb153500eea07803b0b262b5c7428ad0809f0e7c0b7402794a2164c176401ba5320002004c0e91499001e00480dd049e0cec00d8009049e018c003804f02de) (ReplayFast.packedGroup 6 0xe41158331001e05c41bd801102de23a44b8880112ce304419c834f01aa1fec8438de312da24b440c8007072e03741568def011a1a140d5842110f6232402a828a805f078c46c40118022002401780e7001e05c41bd878312da36bc01c822b04ea0d6c720803b062100be00480390456022c007817106f61e0c4b38c11016a004401980ad027600bc2e98557000e076c01a873b003247bc12383f91c7900be004800f02e20dec3c1891112de244c11880d5067200bc2ee900312aa0212019c69300762f3c3e683750e223bbc6b78106802300e4008800f001205c41bd82ad0f061f2c642896d0bb224b41ba8e1d06e500be004804c8023002406e8039066208ac05a800f02e2001c1cb82ad06f61e0c3e592a112ce25b46088819125a37bc1b98ca520f606a413e4009801e004402f878112ce30445ee8089001200bc5e5808b0b3200ca017c0090022003c02f878112ce304404486ab011600bc019c0af156e00cc55e405f8012022c01c81410022003c24887831b06017c4b3858d0b3e164c6088089078e00a40128ad6801300240038031019e032c68480e307d200642348b6880770fa4065401180720504008878116a2259c6088bdd1b862f2c0bf808b0b3a16641e38abb005b03342034011802200e40a0800f005a12446c1858d001200d62ab80ef0ba6003c00381db01862e3400c81d908ce2d0c3b383f9020e4ddc6f9401180720504007802d0922360c04585930f06259c5ee87b102fe30446e1801114d22b5409d8094805b00ec004c08b007237040a08009001e124401a87871b0638ec690896712da16742cf83c7005a24b42038067019a2b9a033c911067900be2898599000e0e5c3c093a51b4e259c1e483c7005e2e845ee88a122d21ebc25880670a66237442190f90836021a004c0730072370404580350062002201acdc1001e2b7c95e8069006901ce0a080398f4a001a00ec0390141003e007801d0046039c75183e9172601cc06e403380662992041cab900062aea014c9110051003e00780018abe0002007c00f00e7008c00380c91d4604540718082801f003c04d801d00e5003e007809b003a001c07f83ad16a24e9416b86c90f4a2472007c09b01f6003a04dc09b003a001c17d82ef0b461e943cf409b8136003a002c00504d500060eb8000821b307c000410ba56e0002084c423000102860508000820f0654000410596c2000207fd4cb000103f627e800081f71d5c00040f7a95a000207ac459000103ce992800081e3545400040ef93ee0002076c0050e6d03a668b800081cb0f4c00040e1800a1a9a06dce550001036698a800081a34d4400040cfa4a20002065d25b000103264c88000817f42f400040bda196000205cc005108d02de0028328816303ec00040a9868e000204fc005042101de1a9800080eb0894000405b84320002020c223000100c61c0800080470e0c000401d800e0074018802300021a2c1c18423216e1bfc04f81b28047000400e80310d164f1c003802301661bfc21140398002157c07d915d03a6113c74440318002001c00e80230706092475183a90699008e000838d00350076018801d016a00e43c189671742008c020807502de0d1419b80d10abe016a03ac125060e022a02dc00107063efa011c031000203ec1c18126803b008c018874b015202c408f800700b6007403b80750f4a069200ec0010706007202dc00101620e0c003805b1322045417c80e3048a2d0ca8e40b1800203ec9928459059e48f2054c3450045016e2cc859d1356299455b807515724f2c0854023800e022c054805b004502a6000800708b20eb43d2814116a1027e1fd88148063197c000803101161ab406a40318cbe00c204ac0cd00f900c6045874b023e027c04d8031012a01de2898076814f142c313409f80020e343498df506b2494204ac78112ce30445e8896d125a2f7455b8aa1156a2dfc55c89a9228226948438def145a26840d6408b88ee001a044c0a9138501de6d3802f01d1008e03b8780801300045a891d91a41001e0038369001212440118051813e0002011c02300130004003836901160224004822328364adc10982390322018c05f90d30596014422882770f021be4116896d178a1a72044c001000e022c1b480090446506c95b82db2aea03f40288095185202fa004c001000e022c004808906f60d2a045c68d0002026c053822328360b6c0688667085a0584004878112ce2e84045853105260984748825a814f00040b0809b00120e743c083ef12ce25b43e78bdd125a176405340af94ca0df4526407380e60002053c0010012001c1b48ea307d21f34174828523090296078800080130004004800706d2023c248809f9d460be49698ddd013304545f180a6811f0004044d25b24a2017496982fc81070fa43e785d9249d009e056837d02e10026003802700120194248407586f22992030c00108b24c941ae806080cb000417c95150abe076c1fe40098002009c003800906f605840b84009800e0da400d8001000e009c0b080650e9601d43c0896718222f441bd800880eb0004002800702c2018c12585f70f02259c4b68c1117422f7444d892d054e0dec1208c451492023c318843f2376351c1f783b5233e269406489cf03460e82034c37b14a50196003802706d200f2031c37b14a900f600082570aae))) (q (q (ReplayFast.packedGroup 6 0x1c00293cb0c620fcc4e4878f0dee25f44c1842f118e23ac6a8887d0792072406f881f177203140b980b880130014001826704e200342018c45279600b401980270aae000c13887a50712002401c85e51b2500260018005071209c45e5800912fa17646a893aa80730014003859f0b3a10bc3c785e31b250036001802d006600040138271001a155c07780450062076c06d8d09017a07648f78d3d014d0036125800c801f3094002400d8006001416385990a26099c31882d10aba003c0068fad077a1b9437188eb03ca25f48cf80e080030004019c003072600b42ee81f7001100b623b8027800600140038033052e099c138802d08064f2c013852100220fbc1da863100720b1c1ed803522d6159c6a389830e5a17944008a00806b000c01a403b800a3c4c8db403980060014003829706ee099c622852107de0ed43188557002e00e42b38d4717e6050c39685d90bca25f44c181c90a9a1e3c48f8d51100200dc22d840d0ca209343394039800e001462293cb0b3e167408c403380ca009a016c003005a09c41338033006b148400b80108067001400182c70a420ed431886fb0b32144c8b58327064a159c6a3897d0e5a1cbc2f288eb22da175a016c027006200f2013c0030a4207dc008c0030f89002e001852100160e4a007c003050d003600182c724920b42004c0030fb9001e001838e800b0734001c00d001e000c0b8801102de08c40028007009602b4013878712da36bc01680e72b820c3c01c822b06b6390468790a70d9a1c4c30b842f001211da016c00f02e205bc003802f08ee378c06a80298d16028c22383fb023a038c2f780e906ce323c0af8c55015219da006c00301ba00440b7800f02e223a4622896d125a259c0038397007208ac31c8a03172e41ec65283f3011a1a1437b88651192022c289895b03d602e407c800d01ae030460684608023000c0028011024a003c0b88645000e012c23b8039015a009c11580490f1225b46d78bf1173626d442b802901ce0d6c19f86cd1a6a078404f40298006004401c822b001e001402580270f12001c23b8b9b136a208c4b78c0b024a05c405680490a3e1a2c50b80a300f605ac076801f0671006e01880db003d0046045800f000605c41bd80dd007208ac156863900221e244b6892d0cde01b43e540118006383406a4003800a003c0088369005200440078063003600e4001401b800a0da4007801b0921000e34e800306f62962014cb350921004601c808b005200440458039001e1e0c4b78c0b000a265c4b38bdd174219143a580d3006a00b455d4011811600e4007878312de302c0028011132e259c5ee80330053034c007878312de302c4cb896717ba00a401a8aee80671a2c0518a1700f605ac0198035819a01f45e0899c8067003c52b80ab003e2b52014c00f0f0625bc605899701a600a2017c04b0d161ccc25b900d0d2e1a02014d1c5005100b62cc916b224a043c7d64011802200bc01c878326724cdc01a80330006270c01640338f06259c5ee919f007225b46d7800715de26fc8e0802908ed00be0088039005e020c55e402f8f06004401c9339266e00d49c485d9005e00ca01ac96d1b5e259c5ee8ae715d238941ff932e805f00e43c1896f1816003c0038557132e00bc23b403380721e0c4b6892d1b5e259c5ee80070a9a116c5cb847715de26fc06991c1005100b63c18b9b12ce2f748cf896d125a18e483d8ca507e600ca008c02d002100ce359878f1782360c71d85ab0f4d00b63a5800708ee1e0c4b38bdd1742001432285990a2645ac8928101057a467c7d684b1005a2d7200fc55701de007a008c0390f06001c0088ab91356514455d847701a600ca008c005001e001c23b80350aae004201ac00f0f0625bc6058997005f1e0c00780d3005e02ac56a8f7f15a600ce4b6892d188a290404e402f94aa295c7068a508023076c07780430e1a007c2e1807501b2266408640098a2601ba002c00f001205c405a8007072e23a44b3896d182220646d7803904562e6c00280e7065a0d6c14e83711cae343c366802e800b002405a801102de003c0b888e912ce304401c822b19e608c43a58005015a04ec0198035080d00ce3a58033001200440b7800f02e223a401c822b173625b446880b512aa1acc02c8124806b003c3a58005001202b4008816f02e223a44b78c0b06f63e4c02481248067002400280ad006617dc007817111d225bc605896d17e20dec48883f30f9a1f3c0238124800b00d4004801102de003c0b888e9007208ac5cd80b512ce3044679833112e220044b78c0b06f608c40038397049600ec60087cf04f60014359887f080e072417940058462070c0d393d3000900d6004801102de003c0b888e9007208ac5cd80b512ce3044679833112da24b440c837b0462001c1cb80dd06e60ab45018ca51b2641ec43b81a910ea00d409d902710760b7c41680df08422ccc2b78cb6806b0024008800f02e223a401c833112da24b406e8ca504562e6c6c9907b03520234432837310ee22dc50182ad12ce20641bd80f9009e0f3a019c009002205bc007817111d200e41158b9b016a259c6088cf3066225c4400896f1226302c1bd823101aa0ce401990870ff60d3c01a80ad0d661e3c46f8407102e031c7c94035801e05c41bd8231049600ec3e687cf0e560202019c009016a) (ReplayFast.packedGroup 5 0x100c6978d0f129e17646a885572755006600280090006003413882d1002a14843d28389055e006c1c940158012000c748827080273a9c0044011800a001c004800304e21c643e6911d224a014c4e48251002e0e22006c00100060a92004c00100060e12000c0090002003434580e9002200bc0148447023a17bc1d28c8f0126015c052870c8023000c00481f7001a000434580a30402269c07484c1054200640258011016612640de81b70e1a03941d24011800200343458009134e08042608019023a02642fe400d800a000c004800d0022157416385990f5e3b8c4be40118006002400083052a4207dc20182d10aba003c0018005000e099c004830503ee17dc37182c7001a16643a5829706ee01247d6879511da00dc4688952801f000c01180f104de0142006c003000a001c004800d0aba0b4400782970bee099c163874b002e0e2400a85a50022100c1bb804902ee0f6c4918b2518162db44bf8f9300e226a426f40118006000406780cb011e047409b84e4801f0d14006c005000600240fb82c70726168c5e5897d123e0242004c00900021a2c051801f000a000c1c9800900021a2c0518a17009602ec36286ef001a164c2ee83a5029204244868220801b00040048477007d00260018001001e003400485d30aae076c27280ef0e7600640ec824720023de479083670a96041c3b3824300b647ba007c003000a0e4c0048297001a073c07584771c22164c0c5400d8006099c000800d0a4200842ab80150b4a00ec2168539074a1362006c003000a148400482970726003420183ef06ee47e4081802a801b023c00040098006099c004800d000600142b280b101ea03cc1d680bf03fa170c3d28543002a10b47e7400d80c200260018005072600342c9800904ce03cc0fe82730f4a25f49728388801b11dc004c0030a42047c23c8d468003000c002800900020b1c006839704e2003c1c480150c9618e43e591250f9a07fc2f285e312fa25fc1f483f111d624e407885750d760a5c0f780b701ae45a2000c00300020024007864b190a0e4c006801d003e01e4380807501b204344cc80130301003e3d2800d800600140038009000209c4290800d058e144c2cc856707de00445f98d470e5a1cbc08281f712fa260c2f2878f080623ac62d880100ca0a5c1688377009201fc7078356801b000c2908d130006192c38885210012003400086ef003e01d4aba8f2700f2155c00481db008614dc03b82c504be1b0c273854c801b000c393400988ee00d2000c003004e0e5c138826700020a5c016800d080600241638007000a18c42898599202a0f6c1bb8c45279600cc00781188067)) (q (ReplayFast.packedGroup 4 0x64003804b0806025c16894ab1a5e0e4c4a6802517ba3812003c00f000a0024009800304ce006400b8019000e004400a40078016000c0008005000e004c0048267012e100c187942f1c82252c4a683f107e60f1c1e4881906ca288a008c009000a003c001800d0022174c1c9851905a1006623b8014802f0b1c892897d123e417416840158016000c00082808027002c0018388801f002c002800100061402005c7a5000a000c0068521002a100c00583ef076a005c00c82c71ece260c4008013001e0a5a00cc0050012000c000800d0016148411783ef076a005c00a840305a2006407e829700920ddc00988ad18b634d4116801f004a155c2fc80f70a6e06ec0ed816901a21fca00cc7a5000a0024001800d0a42099c36c801508060b441f78e85076a0c3c4bf846d1b5e0ddc65c8297001e0e4a00ac015001a08fc5b38010802b003406780cb03721bcc02e4011801a000c27280ca801b00240008003000a001c138800d0e320054163805300320e5c00d85010712094400884030062010408580bd075a127c1c3838b1aa2280c3e681e907e601aa008c0050002000c004801b0a02005416382710e3234bc4a68bdd0021006e3d280198012000c13887190acd005600080050012000c138871905a2005429087a50a020e2415783930032) (ReplayFast.packedGroup 1 0x2c002800f00020024001800d012e001c0258403003200447a282c68023002c00680030002003c00980050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472487 : (runProg 6 (evenMask 217) (s2472487,get4 s2472487 0) p2472487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h63 h64 h91 h100 h107 h122 h125 h127 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472487 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z849,Z3971,Z849,Z849⟩,(R u32 Z1590 32),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4056,Z1003,Z1003⟩,Z1852,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z469,Z3749,Z469,Z469⟩,Z1163,Z2028,Z2792⟩,⟨⟨Z656,Z3878,Z656,Z656⟩,(R u91 Z1403 91),(R Z2302 u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3993,Z884,Z884⟩,(R u1 Z1653 1),Z2478⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3596,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),(R Z4102 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1909 6),Z2695⟩,⟨⟨Z533,Z3780,Z533,Z533⟩,(R u57 Z1225 57),Z2122,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z700 7),Z3908,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2340,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z935 91),Z4011,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1710,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z382 1),Z3641,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1947 70),(R Z2726 u61 61)⟩,⟨⟨Z577,Z3816,Z577,Z577⟩,(R Z1294 u58 58),(R (R Z2168 u105 105) u122 122),(R Z2853 u127 127)⟩,⟨⟨Z739,Z3930,Z739,Z739⟩,(R u32 Z1492 32),Z2362,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3500,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),Z4034,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1768 u43 43),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z437,Z3690,Z437,Z437⟩,⟨(R u7 Z1124 7),Z4149,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u71 Z1993 71),Z2768⟩,⟨⟨Z619,Z3840,Z619,Z619⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u107 Z2259 107),Z2893⟩,⟨⟨(R u1 Z795 1),Z3951,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1529 u96 96),(R u63 Z2392 63),(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z860,Z3975,Z860,Z860⟩,(R u32 Z1601 32),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z295 7),Z3560,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4060,Z1022,Z1022⟩,(R Z1874 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z498 u27 27) u43 43),Z3757,(R (R Z498 u27 27) u43 43),(R (R Z498 u27 27) u43 43)⟩,(R u32 Z1174 32),Z2045,Z2797⟩,⟨⟨(R u70 Z668 70),Z3896,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1410 91),(R u125 Z2316 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3999,Z894,Z894⟩,(R u65 Z1679 65),Z2484⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3614,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,(R Z4107 u100 100),Z1057,Z1057⟩,(R u6 Z1918 6),(R Z2699 u100 100)⟩,⟨⟨(R Z550 u44 44),Z3786,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1237 u27 27),(R (R Z2138 u44 44) u58 58),(R u63 Z2820 63)⟩,⟨⟨(R u7 Z706 7),(R Z3916 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u125 Z1458 125),Z2345,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨Z161,Z3456,Z161,Z161⟩,⟨Z947,Z4018,Z947,Z947⟩,Z1724,Z2548⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4135,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1958,Z2755⟩,⟨⟨Z587,Z3825,Z587,Z587⟩,Z1309,(R u107 Z2205 107),(R Z2858 u127 127)⟩,⟨⟨(R u32 Z751 32),Z3934,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1497 32),Z2369,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3509,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z982,Z4040,Z982,Z982⟩,(R u107 Z1789 107),(R Z2593 u122 122)⟩,⟨⟨Z446,Z3708,Z446,Z446⟩,⟨(R u7 Z1130 7),Z4154,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z2000 71),Z2777⟩,⟨⟨(R Z630 u69 69),Z3860,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,Z2268,Z2903⟩,⟨⟨(R u1 Z804 1),Z3957,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,(R u107 Z2409 107),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,Z3981,Z870,Z870⟩,(R (R u32 Z1611 32) u64 64),Z2466⟩,⟨⟨(R u71 Z302 71),Z3568,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1031,Z4081,Z1031,Z1031⟩,Z1883,Z2678⟩,⟨⟨(R u91 Z506 91),Z3761,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1186,(R Z2063 u100 100),Z2806⟩,⟨⟨(R u70 Z676 70),Z3900,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1417,Z2331,Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3427,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z4003,Z905,Z905⟩,Z1695,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3618,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4111 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1924 6),Z2706⟩,⟨⟨Z554,Z3792,Z554,Z554⟩,Z1274,(R (R Z2143 u44 44) u58 58),Z2829⟩,⟨⟨(R u71 Z721 71),Z3922,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1483 32),Z2353,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3472,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z956,Z4024,Z956,Z956⟩,(R Z1741 u100 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z421,Z3656,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4140,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1971 7),Z2759⟩,⟨⟨(R Z601 u5 5),Z3829,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1319 u89 89) u122 122),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2869⟩,⟨⟨Z761,Z3941,Z761,Z761⟩,Z1512,Z2377,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3515,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z4044,Z987,Z987⟩,Z1806,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z453,Z3715,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4159,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2005,Z2781⟩,⟨⟨(R u6 Z641 6),Z3864,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,Z2280,Z2909⟩,⟨⟨(R u1 Z811 1),Z3963,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 (R u32 Z1543 32) 63),(R u107 Z2419 107),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3987,Z876,Z876⟩,(R u1 Z1644 1),Z2472⟩,⟨⟨(R u71 Z310 71),Z3589,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4085,Z1041,Z1041⟩,(R Z1901 u69 69),Z2686⟩,⟨⟨(R u107 Z513 107),Z3773,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1210 u96 96),(R u57 Z2081 57),(R u63 Z2811 63)⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1430,Z2335,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3437,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z4007,Z928,Z928⟩,Z1701,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z373 1),Z3629,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4117,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1940 70),(R Z2721 u61 61)⟩,⟨⟨Z569,Z3806,Z569,Z569⟩,Z1286,(R (R Z2164 u105 105) u122 122),Z2838⟩,⟨⟨(R u71 Z729 71),Z3926,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2358,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3489,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z973 u52 52),Z4028,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1745 u100 100),Z2579⟩,⟨⟨Z428,Z3663,Z428,Z428⟩,⟨(R u7 Z1116 7),Z4144,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1977 7),Z2764⟩,⟨⟨Z610,Z3833,Z610,Z610⟩,(R u91 Z1354 91),(R u107 Z2252 107),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z786 u96 96),Z3945,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1517,Z2382,Z3302⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3522,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,(R Z4051 u100 100),Z999,Z999⟩,(R Z1822 u52 52),Z2626⟩,⟨⟨Z460,Z3739,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4165,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2019,Z2785⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1393 32),Z2289,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),Z3967,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1571 91),Z2437,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z854,Z3972,Z854,Z854⟩,(R u32 Z1592 32),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z292 7),Z3550,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,Z1860,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z472,Z3753,Z472,Z472⟩,(R u32 Z1168 32),Z2033,Z2793⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1404 91),(R u125 Z2305 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3994,Z886,Z886⟩,Z1661,Z2479⟩,⟨⟨Z315,Z3598,Z315,Z315⟩,⟨(R Z1054 u69 69),(R Z4104 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u6 Z1912 6),(R Z2696 u100 100)⟩,⟨⟨Z538,Z3782,Z538,Z538⟩,(R u57 Z1226 57),Z2124,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z701 7),Z3911,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),Z2341,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z4012,Z937,Z937⟩,Z1715,Z2511⟩,⟨⟨(R u1 Z383 1),Z3642,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1949 70),(R Z2749 u113 113)⟩,⟨⟨Z578,Z3817,Z578,Z578⟩,(R Z1295 u58 58),(R Z2169 u122 122),(R Z2854 u127 127)⟩,⟨⟨(R u32 Z745 32),Z3931,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1493 32),Z2366,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3501,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,(R Z4036 u100 100),Z978,Z978⟩,(R Z1772 u43 43),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z440,Z3696,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4150,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u71 Z1994 71),Z2770⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2261,Z2896⟩,⟨⟨(R u1 Z798 1),Z3952,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1530 u96 96),(R u63 Z2396 63),(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3976,Z863,Z863⟩,(R u32 Z1608 32),Z2462⟩,⟨⟨(R u7 Z296 7),Z3563,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4061,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1875 u5 5),Z2674⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3758,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1176,Z2051,Z2800⟩,⟨⟨(R u70 Z670 70),Z3897,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1411 91),(R Z2324 u105 105),Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3422,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z4000,Z896,Z896⟩,(R (R Z1687 u105 105) u113 113),Z2485⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3615,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),(R Z4108 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1920 6),Z2700⟩,⟨⟨(R Z551 u44 44),Z3787,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1269,(R (R Z2140 u44 44) u58 58),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z714 71),Z3917,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1475 u89 89),Z2346,Z3158⟩⟩,⟨⟨⟨Z162,Z3458,Z162,Z162⟩,⟨Z951,(R Z4020 u100 100),Z951,Z951⟩,Z1725,Z2551⟩,⟨⟨(R u65 Z399 65),Z3652,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4136,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1965 7),Z2756⟩,⟨⟨Z590,Z3826,Z590,Z590⟩,Z1312,(R u107 Z2214 107),Z2859⟩,⟨⟨Z752,Z3935,Z752,Z752⟩,Z1499,Z2371,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3510,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z983,Z4041,Z983,Z983⟩,(R Z1795 u100 100),Z2594⟩,⟨⟨Z448,Z3710,Z448,Z448⟩,⟨(R u71 Z1139 71),Z4155,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z2002 71),Z2778⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,(R u32 Z1386 32),(R Z2275 u100 100),Z2906⟩,⟨⟨(R u1 Z806 1),Z3958,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1536 32),Z2412,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z3982,Z871,Z871⟩,(R (R u32 Z1612 32) u64 64),Z2467⟩,⟨⟨(R u71 Z303 71),Z3569,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4082,Z1032,Z1032⟩,Z1889,Z2680⟩,⟨⟨(R u107 Z507 107),Z3762,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1193,(R u57 Z2070 57),Z2807⟩,⟨⟨(R u70 Z677 70),Z3901,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,Z2332,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3433,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z919 u27 27),Z4004,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1696,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3619,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1925 6),Z2707⟩,⟨⟨Z556,Z3801,Z556,Z556⟩,Z1275,Z2154,Z2833⟩,⟨⟨(R u71 Z723 71),Z3923,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1484 32),Z2355,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3475,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z957,Z4025,Z957,Z957⟩,(R Z1742 u100 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z422,Z3658,Z422,Z422⟩,⟨(R u70 Z1103 70),Z4141,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1973 7),Z2760⟩,⟨⟨(R Z602 u5 5),Z3830,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1320 u89 89) u122 122),(R (R u107 Z2221 107) u123 123),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z769,Z3942,Z769,Z769⟩,Z1513,Z2379,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3517,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,Z4045,Z988,Z988⟩,Z1812,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z454,Z3733,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4160,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2011,Z2782⟩,⟨⟨(R u6 Z642 6),Z3866,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,Z2281,Z2910⟩,⟨⟨Z814,Z3964,Z814,Z814⟩,(R u63 (R u32 Z1544 32) 63),(R u107 Z2421 107),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3988,Z878,Z878⟩,(R u1 Z1647 1),Z2473⟩,⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z4086,Z1043,Z1043⟩,(R Z1902 u69 69),Z2688⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3775,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R Z1213 u96 96),(R u57 Z2083 57),Z2812⟩,⟨⟨(R u7 Z691 7),Z3905,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1439,Z2336,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3439,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z929 91),Z4008,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1704,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4118,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1941 70),(R Z2722 u61 61)⟩,⟨⟨Z572,Z3809,Z572,Z572⟩,(R Z1291 u58 58),(R Z2165 u105 105),Z2839⟩,⟨⟨(R u71 Z730 71),Z3927,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2359,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3491,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z974 u52 52),Z4029,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1746,Z2580⟩,⟨⟨Z431,Z3668,Z431,Z431⟩,⟨(R u7 Z1118 7),Z4145,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1978 7),Z2765⟩,⟨⟨Z612,Z3835,Z612,Z612⟩,(R u91 Z1356 91),(R u107 Z2253 107),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z789 u96 96),Z3946,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1525,Z2384,Z3304⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z4052,Z1000,Z1000⟩,(R (R Z1823 u44 44) u52 52),Z2627⟩,⟨⟨Z463,Z3742,Z463,Z463⟩,(R u71 Z1155 71),Z2022,Z2786⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1394 32),(R Z2297 u61 61),(R u57 Z2928 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3968,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u91 Z1572 91),Z2439,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z3973,Z856,Z856⟩,(R u32 Z1593 32),(R Z2459 u64 64)⟩,⟨⟨(R u7 Z293 7),Z3557,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1013,Z4058,Z1013,Z1013⟩,Z1866,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z473,Z3754,Z473,Z473⟩,Z1170,Z2034,Z2794⟩,⟨⟨(R u70 Z664 70),Z3881,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1405 91),(R u125 Z2310 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3997,Z889,Z889⟩,(R u65 Z1670 65),Z2482⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3602,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),(R Z4105 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u6 Z1914 6),(R Z2697 u100 100)⟩,⟨⟨Z539,Z3783,Z539,Z539⟩,(R u57 Z1234 57),Z2126,Z2818⟩,⟨⟨(R u7 Z703 7),Z3912,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),Z2342,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3452,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z939 91),Z4015,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1716,Z2541⟩,⟨⟨(R u1 Z385 1),Z3644,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z4133,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1950 70),Z2753⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,Z1306,(R u107 Z2201 107),(R Z2856 u127 127)⟩,⟨⟨Z746,Z3932,Z746,Z746⟩,(R u32 Z1494 32),Z2367,Z3200⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3505,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z4037,Z979,Z979⟩,(R u107 Z1783 107),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z442,Z3701,Z442,Z442⟩,⟨(R u7 Z1127 7),Z4151,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z1997 71),Z2771⟩,⟨⟨(R Z627 u69 69),Z3858,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1373 91) u123 123),Z2262,Z2897⟩,⟨⟨(R u1 Z800 1),(R Z3955 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1531 u96 96),(R u63 Z2398 63),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3979,Z866,Z866⟩,(R (R u32 Z1609 32) u64 64),Z2463⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3564,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),(R Z4078 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1879,Z2675⟩,⟨⟨(R u91 Z503 91),Z3759,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u32 Z1178 32),(R Z2059 u100 100),Z2801⟩,⟨⟨(R u70 Z673 70),Z3898,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,Z2329,Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3424,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z4001,Z898,Z898⟩,Z1693,Z2486⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3616,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4109 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1921 6),Z2703⟩,⟨⟨(R Z552 u44 44),Z3789,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1271,(R (R Z2141 u44 44) u58 58),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z717 71),Z3918,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2348,Z3178⟩⟩,⟨⟨⟨Z163,Z3469,Z163,Z163⟩,⟨Z952,Z4021,Z952,Z952⟩,Z1727,Z2560⟩,⟨⟨(R u65 Z405 65),Z3653,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4137,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1967 7),Z2757⟩,⟨⟨Z596,Z3827,Z596,Z596⟩,(R (R Z1317 u89 89) u122 122),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2862⟩,⟨⟨(R u32 Z755 32),Z3936,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1500,Z2372,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3512,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z4042,Z984,Z984⟩,Z1800,Z2613⟩,⟨⟨Z450,Z3712,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z2003 71),Z2779⟩,⟨⟨(R u6 Z635 6),Z3862,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1387 32),Z2276,Z2907⟩,⟨⟨(R u1 Z808 1),Z3961,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1537 32),(R u107 Z2413 107),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3983,Z873,Z873⟩,(R (R u32 Z1613 32) u64 64),Z2469⟩,⟨⟨(R u71 Z308 71),Z3570,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4083,Z1035,Z1035⟩,Z1890,Z2682⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3763,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1196,(R u57 Z2072 57),(R u63 Z2808 63)⟩,⟨⟨(R u70 Z679 70),Z3902,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1427 u96 96),Z2333,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3434,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z924 u27 27),Z4005,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1698,(R u57 Z2496 57)⟩,⟨⟨Z368,Z3620,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4115,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1935 70),Z2713⟩,⟨⟨Z560,Z3803,Z560,Z560⟩,Z1277,Z2158,Z2835⟩,⟨⟨(R u71 Z726 71),Z3924,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1485 32),Z2356,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3483,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z4026,Z963,Z963⟩,(R Z1743 u100 100),(R Z2566 u58 58)⟩,⟨⟨Z424,Z3660,Z424,Z424⟩,⟨Z1105,Z4142,Z1105,Z1105⟩,(R u7 Z1974 7),Z2761⟩,⟨⟨(R Z606 u5 5),Z3831,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1321 u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z772,Z3943,Z772,Z772⟩,Z1514,Z2380,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3519,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z4046,Z995,Z995⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z457,Z3735,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4162,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2016,Z2783⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,Z2283,Z2911⟩,⟨⟨(R u65 Z821 65),Z3965,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1549 63),(R Z2432 u127 127),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,(R Z3991 u100 100),Z880,Z880⟩,(R u1 Z1649 1),Z2475⟩,⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4087,Z1048,Z1048⟩,(R Z1903 u69 69),Z2691⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3776,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R Z1214 u96 96),(R Z2086 u43 43),Z2813⟩,⟨⟨(R u7 Z694 7),Z3906,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1445,Z2337,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4009,Z931,Z931⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z377 1),Z3633,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4119,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1944 70),(R Z2724 u61 61)⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,(R Z1292 u58 58),(R (R Z2166 u105 105) u122 122),Z2844⟩,⟨⟨(R u71 Z732 71),Z3928,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,Z2360,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3495,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z975 u52 52),Z4030,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1749,Z2583⟩,⟨⟨Z433,Z3670,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4147,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1988 71),Z2766⟩,⟨⟨Z613,Z3837,Z613,Z613⟩,(R u91 Z1365 91),(R u107 Z2255 107),Z2887⟩,⟨⟨(R Z791 u96 96),Z3947,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1526,(R u63 Z2385 63),Z3307⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3534,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4054,Z1001,Z1001⟩,(R (R Z1824 u44 44) u52 52),Z2630⟩,⟨⟨Z466,Z3745,Z466,Z466⟩,(R u71 Z1156 71),Z2023,Z2790⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,(R Z2299 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z845,Z3969,Z845,Z845⟩,(R (R Z1584 u96 96) u127 127),Z2444,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3974,Z858,Z858⟩,(R u32 Z1595 32),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z294 7),Z3559,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1019,Z4059,Z1019,Z1019⟩,Z1869,(R Z2645 u123 123)⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,(R u32 Z1172 32),Z2035,Z2796⟩,⟨⟨(R u70 Z667 70),Z3895,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1409 91),(R u125 Z2312 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨Z892,Z3998,Z892,Z892⟩,(R u65 Z1673 65),Z2483⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3613,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4106 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u6 Z1915 6),(R Z2698 u100 100)⟩,⟨⟨Z548,Z3784,Z548,Z548⟩,(R u57 Z1235 57),Z2135,Z2819⟩,⟨⟨(R u7 Z704 7),(R Z3915 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),Z2343,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3454,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z942 91),Z4016,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1718,Z2547⟩,⟨⟨(R u1 Z386 1),Z3645,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4134,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1951 70),Z2754⟩,⟨⟨Z580,Z3824,Z580,Z580⟩,Z1307,(R u107 Z2203 107),(R Z2857 u127 127)⟩,⟨⟨(R u32 Z749 32),Z3933,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1496 32),Z2368,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3508,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R u107 Z1786 107),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z443,Z3707,Z443,Z443⟩,⟨(R u7 Z1129 7),Z4153,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z1999 71),Z2776⟩,⟨⟨(R Z628 u69 69),Z3859,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2265,Z2902⟩,⟨⟨(R u1 Z802 1),(R Z3956 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1533 u96 96),(R Z2404 u43 43),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3980,Z868,Z868⟩,(R (R u32 Z1610 32) u64 64),Z2464⟩,⟨⟨(R u71 Z301 71),Z3566,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1030 u5 5),Z4079,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1880,Z2677⟩,⟨⟨(R u107 Z504 107),Z3760,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u32 Z1181 32),(R Z2060 u100 100),Z2803⟩,⟨⟨(R u70 Z674 70),Z3899,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1416,Z2330,Z3097⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3425,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z4002,Z902,Z902⟩,Z1694,Z2487⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3617,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),(R Z4110 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1923 6),Z2704⟩,⟨⟨(R Z553 u44 44),Z3791,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1272,(R Z2142 u58 58),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z720 71),Z3921,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1482 32),Z2351,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3470,Z164,Z164⟩,⟨Z954,Z4023,Z954,Z954⟩,Z1736,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3654,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1100 70),Z4138,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1968 7),Z2758⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,(R (R Z1318 u89 89) u122 122),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2863⟩,⟨⟨(R u32 Z758 32),Z3940,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1506,Z2374,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3514,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4043,Z986,Z986⟩,Z1803,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z451,Z3713,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4158,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z2004 71),Z2780⟩,⟨⟨(R u6 Z638 6),Z3863,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1388 32),Z2278,Z2908⟩,⟨⟨(R u1 Z809 1),Z3962,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u63 (R u32 Z1538 32) 63),(R u107 Z2415 107),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3984,Z875,Z875⟩,Z1640,Z2471⟩,⟨⟨(R u71 Z309 71),Z3581,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4084,Z1037,Z1037⟩,(R Z1900 u69 69),Z2684⟩,⟨⟨(R u91 Z512 91),Z3764,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1202,(R u57 Z2074 57),Z2809⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,Z1428,Z2334,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3436,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z926 91),Z4006,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1699,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z370 1),Z3627,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4116,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1938 70),Z2716⟩,⟨⟨Z568,Z3805,Z568,Z568⟩,Z1283,Z2161,Z2836⟩,⟨⟨(R u71 Z727 71),Z3925,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2357,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3488,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z4027,Z972,Z972⟩,Z1744,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z425,Z3661,Z425,Z425⟩,⟨Z1110,Z4143,Z1110,Z1110⟩,(R u7 Z1976 7),Z2762⟩,⟨⟨Z607,Z3832,Z607,Z607⟩,(R u91 Z1353 91),(R u107 Z2250 107),(R Z2882 u52 52)⟩,⟨⟨Z778,Z3944,Z778,Z778⟩,Z1516,Z2381,Z3301⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3521,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4049,Z998,Z998⟩,(R Z1821 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z459,Z3737,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4163,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2017,Z2784⟩,⟨⟨(R u6 Z647 6),Z3873,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1392 32),Z2287,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z824 65),Z3966,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1550 63),Z2435,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z3992 u100 100),Z882,Z882⟩,(R u1 Z1650 1),Z2477⟩,⟨⟨(R u71 Z313 71),Z3595,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4088,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1905,(R Z2694 u100 100)⟩,⟨⟨Z527,Z3778,Z527,Z527⟩,(R u57 Z1223 57),Z2117,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z695 7),Z3907,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),Z2339,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z933 91),Z4010,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1707,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1079,Z4120,Z1079,Z1079⟩,(R u70 Z1946 70),(R Z2725 u61 61)⟩,⟨⟨Z575,Z3811,Z575,Z575⟩,(R Z1293 u58 58),(R (R Z2167 u105 105) u122 122),Z2845⟩,⟨⟨Z735,Z3929,Z735,Z735⟩,Z1491,Z2361,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3498,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z976 u52 52),Z4032,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1752,Z2586⟩,⟨⟨Z434,Z3689,Z434,Z434⟩,⟨(R u7 Z1122 7),Z4148,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u71 Z1991 71),Z2767⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u107 Z2256 107),Z2892⟩,⟨⟨Z792,Z3948,Z792,Z792⟩,(R Z1528 u96 96),(R u63 Z2390 63),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4055,Z1002,Z1002⟩,(R (R Z1825 u44 44) u52 52),Z2639⟩,⟨⟨Z468,Z3746,Z468,Z468⟩,Z1158,Z2025,Z2791⟩,⟨⟨(R u6 Z653 6),Z3877,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1399 u27 27),(R Z2301 u61 61),Z3052⟩,⟨⟨Z847,Z3970,Z847,Z847⟩,(R u32 Z1589 32),Z2450,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472487 ok2472487)
