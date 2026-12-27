import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131407411765419) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 10200743941) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399648939) (lf 122610110881943)) (node (node (lf 647175) (lf 16040927409) (lf 647175) (lf 647175)) (node (lf 1035920284480454790) (lf 16912449543) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691421881) (lf 123709890977997)) (node (node (lf 117110136348821) (lf 17114833089) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 139649252048936) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 53332488618016)) (node (node (lf 120409073901723) (lf 3244331) (lf 120409073901723) (lf 120409073901723)) (node (lf 270245118056103956) (lf 123159932829786) (lf 270245118056103956) (lf 270245118056103956)) (lf 6375989319) (lf 56631493189671))) (node (node (node (lf 1597603) (lf 13429788191944845393964) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 136904298930389)) (node (node (lf 139273) (lf 1859763) (lf 139273) (lf 139273)) (node (lf 128104984289445) (lf 14227767313) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 9298154428528259072156)) (node (node (lf 118208171548823) (lf 3162371) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 468418346611163144) (lf 7181475939)) (node (node (lf 10805813403) (lf 3195205) (lf 10805813403) (lf 10805813403)) (node (lf 4228325415) (lf 138553766936676) (lf 4228325415) (lf 4228325415)) (lf 53331750395977) (lf 131407143297191))) (node (node (node (lf 1122439) (lf 139104127590573) (lf 1122439) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 139271) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 423388948615217178)) (node (node (lf 3422773267) (lf 16712016057) (lf 3422773267) (lf 3422773267)) (node (lf 10994736881380318609451) (lf 16912449553) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 46734143692867) (lf 69825364418639)) (node (node (lf 88520954929301) (lf 3293453) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879702697) (lf 15436611686) (lf 11879702697) (lf 11879702697)) (lf 129207314768067) (lf 15772442819)) (node (node (lf 2080595991) (lf 3227987) (lf 2080595991) (lf 2080595991)) (lf 8120639529) (lf 102157552558725185994768402) (lf 66527500738601))) (node (node (node (lf 630813) (lf 17114718439) (lf 630813) (lf 630813)) (node (lf 8412526040113556504708) (lf 14227767303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341871) (lf 53332555816989)) (node (node (lf 46731190542357) (lf 8523726942) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 136349643374616) (lf 3020251173) (lf 3020251173)) (lf 954875284410613892) (lf 140202699579551)) (node (node (lf 7969822190145161576584) (lf 3162395) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 119860995244116) (lf 3959840787) (lf 3959840787)) (lf 14832738507) (lf 128108474425541)) (node (node (lf 8191210140627843104918) (lf 3211631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120764072) (lf 990910679573102740) (lf 61030211084363)))) (node (node (node (node (lf 286739) (lf 1071986469458493610) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 135804653068439)) (node (node (lf 9961593105864873607174) (lf 1941713) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 22542605918217) (lf 10200743953) (lf 22542605918217) (lf 22542605918217)) (lf 12953575585) (lf 139103053766869)) (node (node (lf 1237015) (lf 2089153) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 116560312827956) (lf 3288719403) (lf 3288719403)) (lf 963883583311200390) (lf 123710025179345)) (node (node (lf 981886983952629915) (lf 3211569) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996995749) (lf 136354072559706) (lf 103915996995749) (lf 103915996995749)) (lf 14027448519) (lf 468430992672604198))) (node (node (node (lf 172037) (lf 15906726061) (lf 172037) (lf 172037)) (node (lf 15235113123) (lf 15301640197) (lf 15235113123) (lf 15235113123)) (lf 11658617006051033448476) (lf 1117015867454570708)) (node (node (lf 1187977) (lf 16712130775) (lf 1187977) (lf 1187977)) (node (lf 6789194545579406164104) (lf 14630469649) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 53332690034767)) (node (node (lf 963857191877664902) (lf 3227907) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 6913024067)) (node (node (lf 10805813397) (lf 3211591) (lf 10805813397) (lf 10805813397)) (node (lf 3422871575) (lf 138553901154406) (lf 3422871575) (lf 3422871575)) (lf 15101206735) (lf 8781695141208057757862))) (node (node (node (lf 1122313) (lf 61030076833871) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 10200743943) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 122610379350171)) (node (node (lf 10403094675) (lf 2072701) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 92369177608216) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 119307817394327) (lf 3244303) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953460909) (lf 17047224446) (lf 12953460909) (lf 12953460909)) (lf 1679437) (lf 57731139264549)) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 46734814781461) (lf 136904835916005))) (node (node (node (lf 1417361) (lf 17114718383) (lf 1417361) (lf 1417361)) (node (lf 56627600613411) (lf 14630469639) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 68725718605901)) (node (node (lf 83418980732527781374738436) (lf 69826371108926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094042157) (lf 102265856147496) (lf 4094042157) (lf 4094042157)) (lf 1026937276964839556) (lf 9371954918371161129118)) (node (node (lf 50031738740763) (lf 3178785) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 128657088397396) (lf 12550824099) (lf 12550824099)) (lf 15906513101) (lf 125909316706469)) (node (node (lf 10625473221738958618640) (lf 3342703) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1531963) (lf 990910679573102740) (lf 59930564976683)))) (node (node (node (node (lf 1204357) (lf 68726792478821) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1572869) (lf 2886000675) (lf 2886000675)) (lf 855787295844221082) (lf 1108004270018969750)) (node (node (lf 1302663) (lf 15638077617) (lf 1302663) (lf 1302663)) (node (lf 3837174991453258285064) (lf 12080021521) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 12953559201) (lf 123709890928845)) (node (node (lf 47830836387863) (lf 2072801) (lf 47830836387863) (lf 47830836387863)) (node (lf 3154468903) (lf 125356405981236) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 15101305049)) (node (node (lf 4093878299) (lf 3277117) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447573) (lf 126458870415456) (lf 103916265447573) (lf 103916265447573)) (lf 16040714443) (lf 128108608643239))) (node (node (node (lf 1220741) (lf 139104127639757) (lf 1220741) (lf 1220741)) (node (lf 29139809902627) (lf 15704342533) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 1117015867454554264)) (node (node (lf 1204243) (lf 1144050661371723990) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 15301640209) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 69825498701911)) (node (node (lf 13745439023113) (lf 3350935) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 106993846205060452603936802)) (node (node (lf 14832345237) (lf 3195211) (lf 14832345237) (lf 14832345237)) (node (lf 30789681332246) (lf 139653681234026) (lf 30789681332246) (lf 30789681332246)) (lf 6107603027) (lf 1908841))) (node (node (node (lf 684626317392527492) (lf 69826438291535) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125906229436579) (lf 12080021511) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401632412) (lf 122060556427418)) (node (node (lf 12013756563) (lf 8389361724) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 10201137176) (lf 129205167055019) (lf 129205167055019)) (lf 55531042086981) (lf 140202833862871)) (node (node (lf 119307817394325) (lf 3178773) (lf 119307817394325) (lf 119307817394325)) (node (lf 434227) (lf 15033172040) (lf 434227) (lf 434227)) (lf 5436448837) (lf 59930430971973)) (node (node (lf 12819112095) (lf 3342687) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 46734747664404) (lf 136904835915945))) (node (node (node (lf 1679517) (lf 140203773485263) (lf 1679517) (lf 1679517)) (node (lf 6912532515) (lf 15301640199) (lf 6912532515) (lf 6912532515)) (lf 140200551866543) (lf 53332555767837)) (node (node (lf 99516071190675) (lf 17114587327) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 53332690051153)) (node (node (lf 87421711769747) (lf 3195173) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 119861129461846) (lf 33538661834789) (lf 33538661834789)) (lf 8707854109071898132676) (lf 130307497435301)) (node (node (lf 106113677910169) (lf 57349) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205636650) (lf 47834326425623) (lf 495455339819909162)))) (node (node (node (node (lf 1335431) (lf 68726792478765) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 14227767301) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 119311441764505)) (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 92919941079177) (lf 1572881) (lf 92919941079177) (lf 92919941079177)) (lf 7121298999747529801888) (lf 139103053717661)) (node (node (lf 5838725143) (lf 2040001) (lf 5838725143) (lf 5838725143)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 44535120437257) (lf 15101272225)) (node (node (lf 6241394717) (lf 3277119) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571348) (lf 139653010145376) (lf 846777897163571348) (lf 846777897163571348)) (lf 8781650092566125297862) (lf 128108608413863))) (node (node (node (lf 73735) (lf 15906676909) (lf 73735) (lf 73735)) (node (lf 55528357437477) (lf 16912449541) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 51133398278219)) (node (node (lf 5570207763) (lf 16712130745) (lf 5570207763) (lf 5570207763)) (node (lf 58827831894059) (lf 15704342545) (lf 58827831894059) (lf 58827831894059)) (lf 15235342531) (lf 69825364451415)) (node (node (lf 252219172996694036) (lf 3178765) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 97318524526761) (lf 14362869846) (lf 97318524526761) (lf 97318524526761)) (lf 129207314784459) (lf 15369789603)) (node (node (lf 2214846491) (lf 3178833) (lf 2214846491) (lf 2214846491)) (lf 3825639465) (lf 5839151171) (lf 66527500755017))) (node (node (node (lf 630801) (lf 16040943847) (lf 630801) (lf 630801)) (node (lf 125906229502117) (lf 1572871) (lf 125906229502117) (lf 125906229502117)) (lf 4228341791) (lf 1810525)) (node (node (lf 46730922074131) (lf 16980353213) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064430763) (lf 123155503644696) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3162391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483379) (lf 16643981384) (lf 483379) (lf 483379)) (lf 7315497029) (lf 486445941139456036)) (node (node (lf 14966579355) (lf 3244397) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 121510599237781) (lf 16712016041))) (node (node (node (lf 385041) (lf 9372022478413690945710) (lf 385041) (lf 385041)) (node (lf 127004935774371) (lf 15704342535) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287689374) (lf 68725718556701)) (node (node (lf 117110136283283) (lf 1148553160883421374) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 126455112319016) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 53332622934096)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661720085) (lf 128657222615126) (lf 33538661720085) (lf 33538661720085)) (lf 7449747535) (lf 1062975421309026468)) (node (node (lf 123705863938201) (lf 139269) (lf 123705863938201) (lf 123705863938201)) (lf 279255615845777434) (lf 47834259308566) (lf 131407546245291))))) (node (node (node (node (node (lf 286725) (lf 129207851638955) (lf 286725) (lf 286725)) (node (lf 8265006124671624741008) (lf 10201636888) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399648923) (lf 119311441649815)) (node (node (lf 385055) (lf 1958097) (lf 385055) (lf 385055)) (node (lf 1035923583082487942) (lf 16912539772) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12953575613) (lf 139103322218715)) (node (node (lf 6641530511650192507012) (lf 2089209) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 123710025212113)) (node (node (lf 120409073868947) (lf 3260715) (lf 120409073868947) (lf 120409073868947)) (node (lf 270246767524872212) (lf 125358956118106) (lf 270246767524872212) (lf 270246767524872212)) (lf 7449731143) (lf 61029808136231))) (node (node (node (lf 873787397950718084) (lf 15906726117) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013854883) (lf 14630821978) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 123709622493337)) (node (node (lf 270353) (lf 16510632114) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 14228267092) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 9298167940976408625308)) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (lf 468418346611146760) (lf 6778806339)) (node (node (lf 10537361557) (lf 3227973) (lf 10537361557) (lf 10537361557)) (node (lf 4228325399) (lf 139653278580836) (lf 4228325399) (lf 4228325399)) (lf 12396576851988690042896) (lf 135805189808295))) (node (node (node (lf 1237127) (lf 9298226494919463764140) (lf 1237127) (lf 1237127)) (node (lf 88255274414894044026257412) (lf 1187847) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557138589) (lf 414381199000682522)) (node (node (lf 5570256915) (lf 16711884985) (lf 5570256915) (lf 5570256915)) (node (lf 102816082665643) (lf 16912621692) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 69825364418591)) (node (node (lf 84122774184073) (lf 3326221) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953460911) (lf 15705047146) (lf 12953460911) (lf 12953460911)) (lf 981897982156300482) (lf 15772442787)) (node (node (lf 4228112411) (lf 3277139) (lf 4228112411) (lf 4228112411)) (lf 8120639513) (lf 1744981) (lf 57731139051561))) (node (node (node (lf 630829) (lf 16040911055) (lf 630829) (lf 630829)) (node (lf 8412526040113757855876) (lf 14228185172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8523341855) (lf 51133398294605)) (node (node (lf 46732801155093) (lf 8523726910) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009387) (lf 138548666662936) (lf 4094009387) (lf 4094009387)) (lf 1026932878448541828) (lf 9371954918371161194702)) (node (node (lf 7969822190145161560200) (lf 3195163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550840499) (lf 123159530176596) (lf 12550840499) (lf 12550840499)) (lf 15906480331) (lf 128108474425509)) (node (node (lf 1318945) (lf 3244399) (lf 1318945) (lf 1318945)) (lf 1116998273120764056) (lf 120960776315028) (lf 61030211084331)))) (node (node (node (node (lf 548883) (lf 1062978719843958954) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 12080685108) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 1108007568621101254)) (node (node (lf 1302673) (lf 1941681) (lf 1302673) (lf 1302673)) (node (lf 2066251531580122365960) (lf 10201735192) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12953559225) (lf 121510733455517)) (node (node (lf 1677910035) (lf 17114603713) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 1035941177349128326) (lf 15101321433)) (node (node (lf 981886983818403986) (lf 3309873) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996995733) (lf 138553095848026) (lf 103915996995733) (lf 103915996995733)) (lf 14966989007) (lf 495453140528185382))) (node (node (node (lf 303109) (lf 139104127639781) (lf 303109) (lf 303109)) (node (lf 8338730055520019054755) (lf 15301910628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11658900734477227884572) (lf 1008925627905638552)) (node (node (lf 1319057) (lf 17114783975) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123428) (lf 14630920282) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570650179) (lf 69825498701915)) (node (node (lf 963857191810515078) (lf 3260675) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 6913024035)) (node (node (lf 12684894365) (lf 3227975) (lf 12684894365) (lf 12684894365)) (node (lf 4228177943) (lf 139653412798566) (lf 4228177943) (lf 4228177943)) (lf 15101206733) (lf 9076843046387410583718))) (node (node (node (lf 40134926082057) (lf 61030076833839) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905424130211) (lf 10201653272) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 121510733373595)) (node (node (lf 12013707411) (lf 68726792364093) (lf 12013707411) (lf 12013707411)) (node (lf 129205167038635) (lf 98966247473176) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 119307280507017) (lf 3260687) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953460905) (lf 14227767368) (lf 12953460905) (lf 12953460905)) (lf 5167996997) (lf 59930162520133)) (node (node (lf 6375858207) (lf 3244383) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 51132995510293) (lf 128108608659625))) (node (node (node (lf 1679505) (lf 140203773485287) (lf 1679505) (lf 1679505)) (node (lf 3154452519) (lf 14630838362) (lf 3154452519) (lf 3154452519)) (lf 140200686117051) (lf 68725718605853)) (node (node (lf 83418980840616371454885892) (lf 17114783967) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315267629) (lf 12886278184) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 50031738707987) (lf 3211553) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (lf 14832738501) (lf 130307766132933)) (node (node (lf 10625756950164884652048) (lf 3252619) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 34638710399019) (lf 1761367) (lf 61030076801067)))) (node (node (node (node (lf 1335429) (lf 59930565189709) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 1572997) (lf 3422904355) (lf 3422904355)) (lf 855787295844155546) (lf 1108007568553853078)) (node (node (lf 1433735) (lf 1071986469257216176) (lf 1433735) (lf 1433735)) (node (lf 3837174995301750325256) (lf 12080783412) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 12953526449) (lf 139103322218709)) (node (node (lf 5838675991) (lf 2072769) (lf 5838675991) (lf 5838675991)) (node (lf 4228243499) (lf 126455917625396) (lf 4228243499) (lf 4228243499)) (lf 40136939708425) (lf 123709890961569)) (node (node (lf 6241361947) (lf 3309885) (lf 6241361947) (lf 6241361947)) (node (lf 101716973625493) (lf 128657893703776) (lf 101716973625493) (lf 101716973625493)) (lf 14966972615) (lf 135805726957799))) (node (node (node (lf 1351813) (lf 139104127639725) (lf 1351813) (lf 1351813)) (node (lf 55528088969251) (lf 15704563818) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 1794139)) (node (node (lf 1543675923) (lf 2039929) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 15302008932) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 53332690001951)) (node (node (lf 18143619768329) (lf 3178761) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509478091) (lf 15504023779)) (node (node (lf 14832607389) (lf 3244363) (lf 14832607389) (lf 14832607389)) (node (lf 34088618868758) (lf 138555109113976) (lf 34088618868758) (lf 34088618868758)) (lf 5704933443) (lf 66527500755045))) (node (node (node (lf 756683911430455428) (lf 69826438291503) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 999920078253801626)) (node (node (lf 801725406134829203) (lf 68726725247036) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167022243) (lf 116558433779736) (lf 129205167022243) (lf 129205167022243)) (lf 97926090784102505085681668) (lf 123710025162911)) (node (node (lf 119307280490633) (lf 3195157) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 15301640264) (lf 3959857203) (lf 3959857203)) (lf 6241787981) (lf 59930430971941)) (node (node (lf 14966595743) (lf 3309923) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 414377900465750036) (lf 16712016101))) (node (node (node (lf 1679533) (lf 140203773485231) (lf 1679533) (lf 1679533)) (node (lf 6912598055) (lf 15301927012) (lf 6912598055) (lf 6912598055)) (lf 140200551866527) (lf 68725987057741)) (node (node (lf 117108257235091) (lf 140204310388927) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 119858042454056) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 53332690051105)) (node (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 123159664394326) (lf 33538661834773) (lf 33538661834773)) (lf 1695823) (lf 1062977070778040516)) (node (node (lf 123705863954585) (lf 1105925) (lf 123705863954585) (lf 123705863954585)) (lf 279256166205636634) (lf 52232641372183) (lf 486447590205374506)))) (node (node (node (node (lf 1597575) (lf 68726792429645) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 136904298930391)) (node (node (lf 1695919) (lf 6577340466) (lf 1695919) (lf 1695919)) (node (lf 128104447402149) (lf 1573009) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 9298167940976811344076)) (node (node (lf 84023517438318590189256710) (lf 16711950529) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 468418346611163204) (lf 8302034753247350751392)) (node (node (lf 4093878293) (lf 3309887) (lf 4093878293) (lf 4093878293)) (node (lf 828761849185206420) (lf 126459138850916) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712209) (lf 131407143526567))) (node (node (node (lf 188423) (lf 16980484301) (lf 188423) (lf 188423)) (node (lf 55528894308389) (lf 16912523388) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 51133398278171)) (node (node (lf 1812127763) (lf 136905775456473) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 15704662122) (lf 58827831861283) (lf 58827831861283)) (lf 15235375299) (lf 52232909938719)) (node (node (lf 252215324504653832) (lf 3195149) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 106114751783085) (lf 14631305306) (lf 106114751783085) (lf 106114751783085)) (lf 120410416439491) (lf 15772475619)) (node (node (lf 2214846487) (lf 3211601) (lf 2214846487) (lf 2214846487)) (lf 3825639449) (lf 5839151123) (lf 66527500754985))) (node (node (node (lf 237573) (lf 17114718443) (lf 237573) (lf 237573)) (node (lf 6641602578041397330052) (lf 1572999) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341883) (lf 53332555817045)) (node (node (lf 46731190509587) (lf 139104060407996) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944578930204834) (lf 125354526933016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 3211543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 417827) (lf 16912449608) (lf 417827) (lf 417827)) (lf 7315628109) (lf 468429893160960036)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 119311307415701) (lf 1117020816129425576))) (node (node (node (lf 647185) (lf 1958125) (lf 647185) (lf 647185)) (node (lf 127005338443943) (lf 15704580202) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 105180088500219139439820828)) (node (node (lf 99516339658901) (lf 17114833145) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 128654135607336) (lf 11879686309) (lf 11879686309)) (lf 98530627489893313900199942) (lf 53332622934048)) (node (node (lf 120409073885339) (lf 3309863) (lf 120409073885339) (lf 120409073885339)) (node (lf 270246767524986916) (lf 136353804124246) (lf 270246767524986916) (lf 270246767524986916)) (lf 5302214727) (lf 1062977070777794724)) (node (node (lf 123708011454621) (lf 1187845) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559987) (lf 51682885550102) (lf 130307900334251))))) (node (node (node (node (node (lf 155655) (lf 1071986469458690250) (lf 155655) (lf 155655)) (node (lf 8265006124671490523280) (lf 11274616837) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399583387) (lf 135804653068487)) (node (node (lf 647199) (lf 1941737) (lf 647199) (lf 647199)) (node (lf 1035923583015338118) (lf 17046683655) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12953575609) (lf 123709890977949)) (node (node (lf 7822122132367603810436) (lf 17114800321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8707709976289488486564) (lf 12886376500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 15101321437)) (node (node (lf 837756402579759250) (lf 3309867) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973740197) (lf 126458467762266) (lf 101716973740197) (lf 101716973740197)) (lf 7449862223) (lf 495453140528414790))) (node (node (node (lf 1089541) (lf 16980484331) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 15033171973) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 136903762026649)) (node (node (lf 401425) (lf 17114800375) (lf 401425) (lf 401425)) (node (lf 128104447385737) (lf 14362001425) (lf 128104447385737) (lf 128104447385737)) (lf 5033746499) (lf 1826911)) (node (node (lf 711652314142883974) (lf 3195139) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 6778806307)) (node (node (lf 12684861595) (lf 3342661) (lf 12684861595) (lf 12684861595)) (node (lf 4228276263) (lf 128658296356966) (lf 4228276263) (lf 4228276263)) (lf 12396644407632502292496) (lf 9076870068535266394310))) (node (node (node (lf 1368199) (lf 1957999) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 1105937) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139101174472885) (lf 423388398255423514)) (node (node (lf 3025491222364862709779) (lf 136904835801273) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129204361732267) (lf 17046683665) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 105784551419033653416149022)) (node (node (lf 101715094462613) (lf 3162383) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751766697) (lf 16644571256) (lf 106114751766697) (lf 106114751766697)) (lf 1053955576194228418) (lf 8634112179769926238370)) (node (node (lf 6375596059) (lf 3342675) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 51132995625029) (lf 66527500509225))) (node (node (node (lf 9887797121271134814212) (lf 16040911023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1368103) (lf 14362001415) (lf 1368103) (lf 1368103)) (lf 11732696719070832476190) (lf 68725718605909)) (node (node (lf 46732801187861) (lf 8523595838) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234859) (lf 139648178307096) (lf 7315234859) (lf 7315234859)) (lf 1026937276495052932) (lf 8265145767599913156766)) (node (node (lf 1269787) (lf 3244315) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 125358553464916) (lf 12148170915) (lf 12148170915)) (lf 14027432133) (lf 130307497681093)) (node (node (lf 53328528793625) (lf 3285391) (lf 53328528793625) (lf 53328528793625)) (lf 1116994424494424216) (lf 118761551593620) (lf 59930565173323)))) (node (node (node (node (lf 548899) (lf 1071985919098699946) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 12482723845) (lf 3422855203) (lf 3422855203)) (lf 102816351084699) (lf 999917878962077846)) (node (node (lf 1433745) (lf 1908945) (lf 1433745) (lf 1433745)) (node (lf 3837174995301750325284) (lf 11274616849) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115557105825) (lf 139103053766861)) (node (node (lf 47830433718291) (lf 2072825) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (lf 1035945575395639430) (lf 15101321425)) (node (node (lf 1286173) (lf 3178813) (lf 1286173) (lf 1286173)) (node (lf 99517816152213) (lf 139652607492186) (lf 99517816152213) (lf 99517816152213)) (lf 13893198023) (lf 495452590436827174))) (node (node (node (lf 565253) (lf 130307900350669) (lf 565253) (lf 565253)) (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 1117012018962530456)) (node (node (lf 1450129) (lf 17114783959) (lf 1450129) (lf 1450129)) (node (lf 8560081976655523119240) (lf 15033171985) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 53332690034719)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 7181459523)) (node (node (lf 14832378013) (lf 3342663) (lf 14832378013) (lf 14832378013)) (node (lf 34088618967078) (lf 136355146301546) (lf 34088618967078) (lf 34088618967078)) (lf 1008921229322190992) (lf 9076870068535266164902))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413499043) (lf 11274616839) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 122610245001371)) (node (node (lf 10403111059) (lf 8389492828) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 102264782405656) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 119309428007063) (lf 3293455) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084346957107568115856) (lf 14362001480) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755211) (lf 59930162520101)) (node (node (lf 10805829787) (lf 3293535) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 50583239802948) (lf 16712016103))) (node (node (node (lf 1417349) (lf 131407411994831) (lf 1417349) (lf 1417349)) (node (lf 56628003282983) (lf 15033171975) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 53332555767885)) (node (node (lf 83418980840616371656237060) (lf 17114783935) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4094009381) (lf 11274879016) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 837768498751226002) (lf 138552693194836) (lf 837768498751226002) (lf 837768498751226002)) (lf 15906480325) (lf 130307766132901)) (node (node (lf 106113677910173) (lf 3187075) (lf 106113677910173) (lf 106113677910173)) (lf 34638710399003) (lf 52232641470535) (lf 495455339820105802)))) (node (node (node (node (lf 1597573) (lf 59930565189677) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 589829) (lf 6644129827) (lf 6644129827)) (lf 846779546229620890) (lf 123709622509781)) (node (node (lf 1695879) (lf 811091) (lf 1695879) (lf 1695879)) (node (lf 3837174995301750308872) (lf 12482723857) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 12953526433) (lf 123709890928797)) (node (node (lf 2080563219) (lf 16980385985) (lf 2080563219) (lf 2080563219)) (node (lf 7449468971) (lf 128654940913716) (lf 7449468971) (lf 7449468971)) (lf 44535120453641) (lf 15101305041)) (node (node (lf 2214830101) (lf 3162431) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 136354475212896) (lf 103915996881045) (lf 103915996881045)) (lf 16040714439) (lf 131407277777095))) (node (node (node (lf 1613957) (lf 16980484325) (lf 1613957) (lf 1613957)) (node (lf 55528894275619) (lf 16643981317) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 52233044189259)) (node (node (lf 1812111379) (lf 16712130793) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 15435874321) (lf 1400875) (lf 1400875)) (lf 15235326147) (lf 69825498701903)) (node (node (lf 31338296188951) (lf 3211529) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450033) (lf 1572936) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 15772459235)) (node (node (lf 8117414157133615939732) (lf 3293515) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34088216215574) (lf 139654620758136) (lf 34088216215574) (lf 34088216215574)) (lf 5704933395) (lf 57731273498697))) (node (node (node (lf 237585) (lf 13503516619794991923246) (lf 237585) (lf 237585)) (node (lf 125905692598437) (lf 12482723847) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 120960977551514)) (node (node (lf 1220629) (lf 16980484317) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 117657945423896) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 122610245099727)) (node (node (lf 119309428007061) (lf 3227925) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 15435874376) (lf 3557187619) (lf 3557187619)) (lf 7315529805) (lf 59930162274341)) (node (node (lf 10671579287) (lf 3178861) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 50583239688212) (lf 15638241449))) (node (node (node (lf 918828892453732484) (lf 140203773452495) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 88859811084653856798556166) (lf 15435874311) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 864796144299262110) (lf 68725987057693)) (node (node (lf 99516339626131) (lf 140204310257855) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 53332689952801)) (node (node (lf 120407194837147) (lf 3309861) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 125358687682646) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 1062977070778040484)) (node (node (lf 123708011454623) (lf 1089543) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205571098) (lf 51682885648454) (lf 495454789460115498)))) (node (node (node (node (lf 1335443) (lf 68726792429613) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 14362001413) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 123709622509721)) (node (node (lf 927837191354318982) (lf 2023651) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289447) (lf 589841) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 9298167940976811344028)) (node (node (lf 87421443301523) (lf 1843393) (lf 87421443301523) (lf 87421443301523)) (node (lf 4058562945784431853606) (lf 12886425658) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 360328107062231048) (lf 1859683)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (node (lf 846776247694688404) (lf 128658162139236) (lf 846776247694688404) (lf 846776247694688404)) (lf 53331750412365) (lf 127008828350631))) (node (node (node (lf 319495) (lf 16980484269) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 17046683653) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 423388948615282762)) (node (node (lf 3422740499) (lf 136905775456441) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 16643981329) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1017924579749298371) (lf 69825364451407)) (node (node (lf 252219172996694024) (lf 3244301) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 11879702701) (lf 15033958496) (lf 11879702701) (lf 11879702701)) (lf 129206509461699) (lf 15504007363)) (node (node (lf 4228128799) (lf 3342673) (lf 4228128799) (lf 4228128799)) (lf 8120639541) (lf 6107586627) (lf 57731273269289))) (node (node (node (lf 368645) (lf 16040943823) (lf 368645) (lf 368645)) (node (lf 8412490009117514285188) (lf 589831) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705583) (lf 53332555817037)) (node (node (lf 46732801122323) (lf 2089087) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064422562) (lf 126454038577176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 7969822190145161576596) (lf 3227927) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 417811) (lf 17046683720) (lf 417811) (lf 417811)) (lf 14027432139) (lf 486444291670442020)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 121510330671253) (lf 1925227))) (node (node (node (lf 253959) (lf 1958121) (lf 253959) (lf 253959)) (node (lf 127005338427555) (lf 16643981319) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287591070) (lf 105181121531399715726917660)) (node (node (lf 117108525703317) (lf 2089213) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 98531217785703672605851654) (lf 436900847076114464)) (node (node (lf 102815008776339) (lf 3162411) (lf 102815008776339) (lf 102815008776339)) (node (lf 270246767524986900) (lf 138552827412566) (lf 270246767524986900) (lf 270246767524986900)) (lf 6375989323) (lf 1892455)) (node (node (lf 123708011454617) (lf 1089553) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559979) (lf 122610110881991) (lf 130307900137643))))) (node (node (node (node (node (lf 286727) (lf 1071986469458690218) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 11275378728) (lf 1335331) (lf 1335331)) (lf 105015911276715) (lf 122609976533143)) (node (node (lf 647215) (lf 15906709681) (lf 647215) (lf 647215)) (node (lf 1384489) (lf 17046757502) (lf 1384489) (lf 1384489)) (lf 12953575601) (lf 121510733455565)) (node (node (lf 7822230220957683957892) (lf 2089185) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 12080185396) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 123710025212065)) (node (node (lf 981871590655615122) (lf 3178801) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973740181) (lf 128657491050586) (lf 101716973740181) (lf 101716973740181)) (lf 14027448523) (lf 495453140528414758))) (node (node (node (lf 73733) (lf 15906726093) (lf 73733) (lf 73733)) (node (lf 12013887651) (lf 15033475168) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 136904298930329)) (node (node (lf 663569) (lf 16712130791) (lf 663569) (lf 663569)) (node (lf 128105521225897) (lf 14362484822) (lf 128105521225897) (lf 128105521225897)) (lf 5570617411) (lf 53332690034775)) (node (node (lf 963853893275631750) (lf 3219847) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 14832345243) (lf 3162439) (lf 14832345243) (lf 14832345243)) (node (lf 4228276247) (lf 136354877866086) (lf 4228276247) (lf 4228276247)) (lf 14027448525) (lf 9076870068535266394278))) (node (node (node (lf 1630343) (lf 69826438324327) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 1187975) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 122610379350219)) (node (node (lf 10134659219) (lf 1121531562716496056) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 17046839422) (lf 102815948431523) (lf 102815948431523)) (lf 55530505150531) (lf 123710025195735)) (node (node (lf 119307280507029) (lf 3211535) (lf 119307280507029) (lf 119307280507029)) (node (lf 11879686313) (lf 16913006716) (lf 11879686313) (lf 11879686313)) (lf 1053962173398221003) (lf 1876069)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 51132995624981) (lf 15638257893))) (node (node (node (lf 1286289) (lf 17114718415) (lf 1286289) (lf 1286289)) (node (lf 2751782947) (lf 14362402902) (lf 2751782947) (lf 2751782947)) (lf 106115691405487) (lf 51133398294557)) (node (node (lf 83417800140907063963435012) (lf 69826371108926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 98967321215016) (lf 3288703013) (lf 3288703013)) (lf 8412670172895966150788) (lf 9371954918371161194654)) (node (node (lf 50031738724379) (lf 3277083) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 126458065109076) (lf 12148170899) (lf 12148170899)) (lf 14832771277) (lf 130307497681061)) (node (node (lf 53328528777241) (lf 3309935) (lf 53328528777241) (lf 53328528777241)) (lf 1116998273120665752) (lf 120960574849172) (lf 59930565173291)))) (node (node (node (node (lf 9518817198302440767492) (lf 1941613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 12483338298) (lf 6644080675) (lf 6644080675)) (lf 855787295844221098) (lf 1108007568621101206)) (node (node (lf 1695889) (lf 1908913) (lf 1695889) (lf 1695889)) (node (lf 3837138962656239321096) (lf 11275477032) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 12953559217) (lf 139103053766813)) (node (node (lf 2080579607) (lf 16980582593) (lf 2080579607) (lf 2080579607)) (node (lf 7449485359) (lf 123157382692916) (lf 7449485359) (lf 7449485359)) (lf 1035945575865442438) (lf 15101321377)) (node (node (lf 1946378261) (lf 3195197) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447589) (lf 125359358771296) (lf 103916265447589) (lf 103916265447589)) (lf 14966972619) (lf 128108608643271))) (node (node (node (lf 1122437) (lf 130307900350637) (lf 1122437) (lf 1122437)) (node (lf 24741763391523) (lf 15436128358) (lf 24741763391523) (lf 24741763391523)) (lf 106115557187765) (lf 1117015867454570648)) (node (node (lf 1712273) (lf 16577781975) (lf 1712273) (lf 1712273)) (node (lf 8560118005452542083208) (lf 15033573472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 3615931174303144902723) (lf 53332690001999)) (node (node (lf 18143619768341) (lf 3326211) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 7181459491)) (node (node (lf 12684861589) (lf 3162443) (lf 12684861589) (lf 12684861589)) (node (lf 34088618967062) (lf 138554169589866) (lf 34088618967062) (lf 34088618967062)) (lf 5839167571) (lf 9076870067985174806694))) (node (node (node (lf 79791760533807327459983364) (lf 69826438324271) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697948) (lf 122060556427466)) (node (node (lf 12013723795) (lf 8389492796) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 12886147096) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 88520954912905) (lf 3326223) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466419) (lf 14630469704) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 55531981545509)) (node (node (lf 10805829783) (lf 3318163) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 50583239802900) (lf 15638257833))) (node (node (node (lf 1417373) (lf 131407411994799) (lf 1417373) (lf 1417373)) (node (lf 6912548903) (lf 15033491552) (lf 6912548903) (lf 6912548903)) (lf 140200686117023) (lf 68725987057749)) (node (node (lf 86321931657363) (lf 17114718431) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 1843297)) (node (node (lf 10404368998033204142098) (lf 3178789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (lf 15906611405) (lf 128108474179749)) (node (node (lf 123705863954589) (lf 3219847) (lf 123705863954589) (lf 123705863954589)) (lf 33539064487963) (lf 52232641470487) (lf 495455339820105770)))) (node (node (node (node (lf 1204359) (lf 68726792478797) (lf 1204359) (lf 1204359)) (node (lf 3615787041520735256611) (lf 1089608) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855786745484361882) (lf 136903762043093)) (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 101716168335525) (lf 12483436602) (lf 101716168335525) (lf 101716168335525)) (lf 12953460897) (lf 139103053717709)) (node (node (lf 5838659603) (lf 2040033) (lf 5838659603) (lf 5838659603)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 57729796874309) (lf 15101304993)) (node (node (lf 4093911069) (lf 3211583) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571364) (lf 138553498501216) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040845519) (lf 135805324288167))) (node (node (node (lf 1105927) (lf 15906676941) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 16644087928) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 52233044189211)) (node (node (lf 3422724115) (lf 16712130777) (lf 3422724115) (lf 3422724115)) (node (lf 58827026554915) (lf 15436226662) (lf 58827026554915) (lf 58827026554915)) (lf 13624729795) (lf 69825498701855)) (node (node (lf 18143619751945) (lf 3227913) (lf 18143619751945) (lf 18143619751945)) (node (lf 1369121227842879504) (lf 14228652116) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129206375243971) (lf 15369789635)) (node (node (lf 1302559) (lf 3342667) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (lf 6107619411) (lf 57731273498665))) (node (node (node (lf 368657) (lf 13503584176538449985582) (lf 368657) (lf 368657)) (node (lf 125906229469349) (lf 12483354682) (lf 125906229469349) (lf 125906229469349)) (lf 4228341807) (lf 122060489179290)) (node (node (lf 29138736029715) (lf 16980484285) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 119856968712216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681115943859833552900) (lf 140202699612375)) (node (node (lf 119307817394313) (lf 3277077) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187603) (lf 15704342600) (lf 3557187603) (lf 3557187603)) (lf 6241755205) (lf 486445941139456068)) (node (node (lf 12819095707) (lf 3195245) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 121510599237829) (lf 136904835899561))) (node (node (node (lf 253969) (lf 140203773452463) (lf 253969) (lf 253969)) (node (lf 96218610196643) (lf 15436144742) (lf 96218610196643) (lf 96218610196643)) (lf 1144019871287689390) (lf 68725718556749)) (node (node (lf 117108525670547) (lf 140203773386943) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 125355600674856) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 102814874558611) (lf 3211559) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 126458199326806) (lf 33538930286629) (lf 33538930286629)) (lf 6376005711) (lf 1044961022799544484)) (node (node (lf 106113677893785) (lf 1106053) (lf 106113677893785) (lf 106113677893785)) (lf 270248416591036442) (lf 51682885648406) (lf 131407546245323)))) (node (node (node (node (lf 1597587) (lf 13429720636300764741676) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 14362386518) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 136903762043033)) (node (node (lf 1187857) (lf 2023603) (lf 1187857) (lf 1187857)) (node (lf 128105521160359) (lf 1187912) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 9298167940976811278492)) (node (node (lf 118207768879251) (lf 1144052860462039232) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 12482838586) (lf 11879702699) (lf 11879702699)) (lf 468414498119122952) (lf 6913040483)) (node (node (lf 6241624093) (lf 3178821) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 136354743648356) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750412361) (lf 135805726941351))) (node (node (node (lf 581639) (lf 139104127590605) (lf 581639) (lf 581639)) (node (lf 88253503491431971867082756) (lf 17046741118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 423388948615282714)) (node (node (lf 5570224147) (lf 16712016089) (lf 5570224147) (lf 5570224147)) (node (lf 10994736874783114616866) (lf 16644186232) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 69825364451359)) (node (node (lf 252219172996677640) (lf 3260685) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 106114751783081) (lf 15302393956) (lf 106114751783081) (lf 106114751783081)) (lf 129207314800843) (lf 15504007331)) (node (node (lf 6375612447) (lf 3162451) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 6107586579) (lf 66527500738633))) (node (node (node (lf 630789) (lf 16040943791) (lf 630789) (lf 630789)) (node (lf 8412526037914533249156) (lf 1105992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705567) (lf 68725987057755)) (node (node (lf 29139004497941) (lf 69826438225983) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 128653061865496) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 140202699579599)) (node (node (lf 7969822186296669536392) (lf 3277079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 117661971955796) (lf 3959840803) (lf 3959840803)) (lf 13758980293) (lf 486445941139210276)) (node (node (lf 14966841503) (lf 3162479) (lf 14966841503) (lf 14966841503)) (lf 864792845361676440) (lf 120960776315076) (lf 61030211084387))) (node (node (node (lf 385031) (lf 16040927441) (lf 385031) (lf 385031)) (node (lf 783718705347707014) (lf 16644104312) (lf 783718705347707014) (lf 783718705347707014)) (lf 1144019321196232862) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 17114833121) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (lf 98531217821735768159698950) (lf 53332622835744)) (node (node (lf 120407194820755) (lf 3195179) (lf 120407194820755) (lf 120407194820755)) (node (lf 252230719546621972) (lf 139652339056726) (lf 252230719546621972) (lf 252230719546621972)) (lf 7449731147) (lf 61029808365607)) (node (node (lf 8264866511433774596240) (lf 1187973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105016045559963) (lf 135804653084887) (lf 131407411962027))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28e2383c109005a00a450e8707143232bc2ea8a250cde336e51c891314211c1e0008a01021203fc0ae85e30c1e078c32c87070d4a1bec5124cd98002280408489fb13e6009407f805302bd335e0008a01079e284266acc991439334e0e98200996f1ec43e687d300bb0174516400182260002658c2570faa1dd24c7c9ef131d329e27a878499131cd44514c8581f231760c180d28003000462e8a35079231f60158029198531ce12b87d50e6a208c3ba4c5b8aee32c2000ca1d142232145088001121228f209ac02d005204d202dc363085e0e5a000c0270052317451a83c3027e28440878a090002316c44f88af145a016c1d5845b19122834502842f079a0e5c63e825700bb31dc514405b9422017402d800311c623946398853108e25144a38923124e24744c6897f144a0afc37988d108520d641fc4c5b9422329c013802918ba28d41e1813f03c6042465b88e508aa0eac22d8a0d085e316c485c3cd121532de01680270d4a1bd430984eb196d253e4e88931811224c44a74cd1883e0fca667c5b70d4e18fa666c8a1100d332e0c18656999322642e84cc78962142a662c85111c1330e1a8837e9983060c20b4cbf906e01d25ebc823112520ee41d8bd6997b1c7c3c24cbb8e3e1e2265cc6b111c932de28e8a14996b0cb404e400180022842659c6b50dfe32c62bc88e0995f314c5108cab8d8e183a000c001195532b61e1813e995732ac1e18919146932ae0148027027d32a64548c3e994f24745124ca58962177a3c6c8470f1925864f689609947077c23e4ca191ca16144714c9f811205bc4a3896393de258a000c113000132762fa858311c1326e21d8410993300b40148c8a992f137c03a4c8b8b5e174263fc6d50a7e195a637c4d90bbd313e420807497df22b4645400198ba000209ac66f0ba900066378a1d189e04d45f78a2d146a070408483a718b622bc0004bef826a313c51a8c89140a04240e08a1108aa05940158029074e00044568a3d08b628345e88c7e800300041f6cc5914110006508845503c60f3400083ed147a116c506842f12170d2c24c43ed88aa078c0b28bef1442242c1f68bd114192fbe4fd89f30dae194432b861303c223e425b85610b1a2fbc2a2490b920231a451c40019422016c4fc8001144a07ac4b4892312c205b422d890b147931be6378c5e992b185c4634c53805a00a46294c9388d62f42648c7d918f531be627813518dd323e35588e4991b1a943074c8b8c2a1b443074c898f763222637cc6f18b7281462d8c898056009c1484c818db2184a639c9f913e22394471858518e531be1d6834f112e0d441ac8a09141a28441e6842f072e095c5148c8118dd321e42287a6989f044c6274c85922628e2641c5410cad31e633f865098e7214c0444c4f98e6313c09a83a918be28141328a1118f228a4640c7bf142931e63d8802b00520d2c63c4c7f86fe282263ec7b9142931ce6278135075231ca63dc3d5118d31ce0968a1d140a09940158029142231cc4578a2d18ee28a41a587d518f30dfc5048c75879a095c1554c739422281413289fb13e600ac014802518e631d4516837f14120f3463b8a2904ae01441574c778e3e31ba63ac02d004e285428f84eb0f561c743998c6f145131ce502802d004e1f3c5168a150a3e1e0463787d5145131c61a582aa98df00b4015875a98db22841cb4c6b8dae184a634c65f11a1319e1a582b098c313cc3c2497993d625e2627cc61189d31961a98c59805600a41bf4c4f838204d41358c59142a31344fc89f1189d318e27c85f50b0a1e12630cc5b18bf28d462ec9191421316e3e28a1498b300ac0138294935727ac4d54c578e4e226a62ac4f50a3d313e0448c4f1289314e2d885d098a302244a28923130e0cda626c02d004e3132627c923130e01744fc8336989b147c2ba8522930727944c14c4b86a6107c1bd4c4986a20ee41bf4c47899e1d6a622c71f0eb1310e26f85db073a110c2208074988316c444d4c3f8c2e183a61ec7770eea15b441c807498771ddc3ba856d09c130a62ca8c28987321dc2ca809c986f0b4c4064c3590c60272619c859101930c62e8875b01aa08b41ce4c2f915e12dc2c68508985b229c4514c2b8e4220443f64c2986620272613c73f004530960bd81830302309401182c7059a01d4298809c984b05ec0c085350a7601d4161809c9847150416980229843100c3284c1f8586104a60ec119022e306e138827318332f240074c1781aa173a60ac37b182708b43bc4c11915a11cc37088f8981f03541bf4c0d8822302e0ef86509813060c3284c0782260eba602c4cf0b99300e13783ac980315bc4024bff904a20125fec8ab0e76228a5ecc00f047a2f625fdc68d00e92fe61b4836b00452fde403880d0606158c03a4bf5904a201a5f9c82511b52fc642d880697df21cc438809c97db251c5f5c06517d3249c49d4be784f60cca5f2c921001d2f8e3a0854110152f864068bdf8e821d0c0114bdd81ca2f6e0078bd980ca24844f6893897af20f403a4831906620c403a4bd58a7e2f4e36d864e97a30d8c2178410979f116c4714bcd899e2d425e5c53b09792f26044892513de251a5e3c94701112f1625a84b310092f0e13c87aa978303fc2f24bbf84ae1dda5decbbb177a0f0412b8aea977b0edc1cb8bbb877a2c125dcc0310192068c0c2808b00e9) (ReplayFast.packedGroup 6 0x357642287849ab71efc6234d59953e1efc3ac4d57957e355648c8a9a9aa716bc2e74d4f83ca1bfa6a6c5450c9d352e6958ac29a77151432b4d39818e184a635c8ad18d5349642387849a371ac44704d1986b20eba618c4f50f11249e423878692432aec3908927151e08ec5498d19157e1f046188d1b124210641c88a9b088a2b0c40887571a9e234a491c6590bcd24864938a8f1a3608ec54989211aa62a2a490cd39124e2a3c68d83b71862170c11d8a93046608b455d8721148627ec6a5839d069e24b42dc85bb02260ec40078d3b0512248409e8923032a34926a5cd39124e2a3c68d80d5022634ea69fc4cd0ead34f62dc8be49a770edc09d804b153d346e6188d19157e34e42f58927151e08ec549822d1a7a2a2c1e58d1b072e0e7c1a780d502260ec4144813a9a3710644938a8f04762a4c68d8d3a9a7b02ac054808b148e03fc1cd815906ce04aa69dcd4d157530c669c8927151e08ec549822d15762a8c6188d2d1a7930c655d8927151e08e4119823b1526346469c8abf0f822a8c6a087210b5e24b41168a4313f6027c047806b00ce27fc6a58ac31a7e2a2c69d86591aaa0e7461881050992007c05880c9001e15144908923127201943338655155534ee6a08d3b0b9e13246994d559576249c547823b1526346455f8d4b1a362b0a6a5caa30e42352a69fc1551a7e0e726a9c3cf1535352e4088d4a9aa3196446d4d399a722a9a6a7c659097e179a6a6cac31a9320444674d4784de1e2269cc927151e346455f87c1046608e455d8721148627ec04f8d2b158620443ab84bf1a922a2c1e58d470c2a2a7c557804b099a130c69c88cd00ca196449c85e712460354490813b0216003a6a5cd09153d352630c8d47953e34245514d458b6616d45ed4d4386ca0d9c0114d418e42204c26887569a771c843ab85d50b9a204c6a04d19924e2a3c55d87211a322a7c3e18d3a9a8316cc6994d3b8eae204469d4d3d8e4216bc49685d101aa0e6a68ccd19153d34ce52189fb013e03640708bda9a3334cc3aa8927151e08ec5498233047208b426784cd09862a8c68c83d1153534663108aaf154e34f455d87211a3134fe21d8d37152d34f652189fb013e16ec0078921124624e40328d391a7724345614d398cea233268cc89b1536016c68c4d3786b2226a496c34f1135249e11680ad0152249c55b892d157e1f441598d3587b62a6a699c617153e133c551492d925a2aec54d87211a5e1d5c698c7bf153d34be4088d2792262b0a689c3b71a2524964f7892497db2fb4044492d845a249c55b80ad01521f3c15682b304ca24b45578d271a5b133c54f4d29822617e2496c7471a522b1c4968d2b92262a6a496cabb0eaa1c843a389fb015e02b404f806b00d22b0c42188cd119e19d4449855705da211403287ef11c62f3c4a0820b06260af449689849a5302bc056806b00d2218447e88431125349e55183b70c4618545458aa70226344e1d883511a2534964a880ea9a43044c1d84d1586a20eba493c22d15761c8468a8d21152608d411e8d1d158e211c52189fb013e1e1c3c28a9f09de13cc47088e3062e072c0448947124e24944bf89b1001e0d5c22d889b057a16fc691c7f50fde153c2954d219576344439080ad01520aa41328787108e347e5638d1d92122a6a68dc445153534661ac8a969a2f037c1be4d158f6a2a7a645c0e31915344e5498d11879a2a6a687c40f152d343649c80649a17038c2e74d098f7e340a683c91d15352f964918be49a0b13d42fa4d03899e1d5a680c8e311ca161435b8cff811221544a689cf13cd26be4f689ae889f12cc2af84e6889b113c037844c99fb033c09245698ad215943b94cfb90ca09f43d34ce38a0e338a67cc56b09c133de4578cf5804214143d287ab10ca09fa679c56b09cd33c6399877699df0f14676c04b027d33ae6748b550f862be2674c7b50f6e2bb25fdc68f17f53376222839899a718643084c3590ca30d2657c4dd004531d66298a188e0f0d14159449798be1c1c6748c5f0e0e32bc24b8a1919aa125c50c8001140231d430e8cdd144931d662f84970212184450a84eb18ea28b42828cd3142a00943d887bf14521ccc12b8c3a98eb1ee466944978e0e317c674870714220e8c0008a0118ea188c5128497143a242465c8a3c99a700b4013851e98eb317c3838c75195f0ef45044c75876e0004500810913f6009407f8caf02b9125e38383b70002280408486190c1e31d450480ff092e1c3c0ae4c758e0e0ef462f44978212000450086190c22183c2c98707076e27ec4f9802501fe334c0ae85e50bc6074c0d684b10ad60274100850b09c6125c13d8c7499d30f045024ce390c61e92383c70718fa282266fc80f0ee533663e787a699af09943d74cd38002280407f810913f627cc01286110c1e17942f18593096215ac382850b09c61f2c66c8053079e056c0d68cd28e0f1c1c66b8c5f0002280466f8c99143203fc3118a25142a33845168ce306c628346738a3d12122842673c45b1971338e1cc841919c628f447e8a39119e228c5fe873319cb28c44088a2899c732e4508845b085e2832670c02d004e1ee462a4cdf8002280450e861d0c32289450c8cdd826a336a383ccd70002280408489fb13e600943838c99143203fc0af815d00a632be2f285e30cb215ac0d6807504a60e7c20c844711a2)) (q (ReplayFast.packedGroup 6 0x2c2272bc91916d5395620c88ce9ca721745b44e518a7a12f2727c5b716c1393644a85f89c9714cc29e8075004610cc0bb84109c93105c20781a517ed391e1db83bd161239162178498997f20e465f49a793da269a721c7590ebe1c8c2694c3f86b2116c1f9447983b6077c61f447788f2025c23b4e4189ea17ea71fc93f13ca25b449c89ed128a2394470831b08c60224659858303d238f608985fa9bfb19d46fe88d09c77118c36188e49c7314242c48595112538de19582d69c6b1a6434b80749c6701c4039844a9c631ecc3c44e2f87360e5c0d78104987730ec01a87769c5b1c7c6814e2b869e228a714c4cf169d389e3e98b3e9c4b092c3ba4cb5808a32d2711c5b10b9938862678b349c3f0114196827e9c3b16c46024e1b8fa61dea70cc2fd0895385e52d809c9c2b185c2f14e1394fe0272708c1db0c25383e00f80211bb5383638f87211749382e4f689449c1312cc2a24e07806200d42f34e019a3e2acc6118dcf0cb2381c557867f154616bc7004e079c062b0c5598c23013e27ec32c86b111a2233437c86fb1a3632e40cb82f11022206c62d831b00ca215449c89df93da277a702cd31157d380e5598dcf18461a2455185af0cb2380669685cc9bff0d4c1bd4dfb957637d640888cc9b9710644694d4393fe291c6a14d5790b21e925ebc0af015a21645eb4c239846355a6d5c8030cad34063e988c698472a9c6958c22995f1f3c5474c239586019c0358df5184637e468e8ac71b9e19fc5578659119a34046578a969a03203c3be8a43015e02b404f845b06b22f3c1d688450632224c68087c710222aca657c80f115e373c046806913fe291c6578ab31022375455d887d0e76372a6d4c4551b5532be4ff8a470e661f1c451877309ba2fe2611cd1d158e2b0c6e786a100ce27fc523806b0cb22adc611845508b62a6c54b891d155e1a8c6e288cd11a2203c20c8caf1bfe2acc7008dfb0e3a1c9c4518da915753806046806913fe291c422884715761cd46e54dff85e2106422d8a971536118423184551486027c4fd871f103637ec42888df0112251c4f7893b00ca37f60cb86fa9bf702b405584990f0e1e1413784eb151e184c1ec8dde995f203c6e78ab7015a02ac054808d00d227fc523889d113e1044207864b030632bc559871f10222aec40282d3108a21f4142878704de2a3c4858261055932be55b8ac7011a27fc523808f1bf621e443e82d3195e1dca6fdc0af015a224c40287d515762a3c6fbc727108e35d26fac06700d636646fc4c239bea0424561806700d637dc6118df99a0e1a8a611c89d156e34745638dcf0d42291c0478659119a2344471880f083221144238abb100a201c325854118461764285860c9847150444f89ff148e034c6118023152e086c6c1839d152537de55b8d1d158e2b0c6e786a1011a01a44ff8a47011e1964309850b09722334471880f108a211c6e58aba9beb2adc6fa8a9b1a3a2b1c5618dcf011a01a403389ff148e01ac32c891d0d46366446688d111c60ecc1d7880f08322114423826f069e0d4455d8a8f15260f346e5839901f22f7a6facd07113e227468e8ac7158622cc6e7806713fe291c03586590d46247c6cc88cd11a2238c1d983af101e1064422884704de0d441ac8abb151e2a4c54b8805100e0f346118df381f20e626e5c8a3100a201c2a082271b9537c640184169bdf095c1544ded8116019c6f5c0d1030937a607185d49bcf22bc00f8505024a184a6f2c845100d378e4ff8a471a86228a6f0c3d90931377e0458a47024a33f46eec0cd082136966d2837e9bb70db44514dd9956e211c55d4dd782b62a2a6eac0af015a203c408889310b22aea6e9c2790f4d37461b18c889b9f34ac03580671a0e1a7a6e6c8231009372e5fc82d49b9322b43054dc786ce228a6e2c7b9153d370e39982570f961dda6e0c4bf0b9936fe39087589b7b0eac3c54949929202226ddc4f50bf136e63e387729b6f0f0c5454bc9801e09ac5e44db58b6e1a9c6b24db38faa2a3a6d8c089129627944b681e89b5f116c4724da79b4e2ada6d6c01f030634ea6d4cda917f136ae08483ae9b5315045f1840d0cad1e5626e87730f2a12f26d3c7331565369611d8a8e9b4716dc6b24da1901e1dd26cfc41911a1360e20f88d08d43347435046ed8212034a350cd830d42023c04586eb0cfe1bb26cec71f1a8d360e6c18d569b270d8c2084d839b06023c04587050dd219243238d9315862b1c35286591166247c6ce84850916023403488e111ca2334422845b101e2a5c208841311420da440282d69b3b360c6c98ac3158e1a9432c80ad015623944688d9b88aa106424c4d99815602a41db83bd07862a4c5458d978c32365607f81629b271a84047808b0d121a4c3744d918e4e1e126c7c35106f535762758d5c9b1303546c44d8d81f20e726c5c3e101fe0f9a6c4c4bf0bc9361e6b788a29b0b08ec6224d8380d61b5c03386d111fa1a7a350cd2b0d4136063ff84169aff095c1594d7d908a23826bdc80f0ead35e6071837e9aef1c7c6bac26f0f0d35ce11d837a9ad71cec40246a19ad601ac03386a30d8e1a826b8c8350ee935be00e801f0e8935b62d78d04984f291c4ff873d184d35ae047808b00d6019c38286eb0d46240454d4d6987b22a6a6b3c7c5153d359608985f69ac713d454f4d61908a224a6afc5af0b99) (ReplayFast.packedGroup 6 0x24e65f0894716ce22bc5af893908d62dbc22a891d19722d8a4a3c9471271391e29f864e99c7141c3d74c358a7e20125f0c93908d62dbc22a8be116ca30d44714be1927211ac5b7891d16c62f843e78a631546119c234809d08aa1ccc6714c35927211ac5b7891316da24745b18be10f9e2a8c5318469090a24645b58467013a115461a8ce399c632e45af4c35927211ac5b78aa11432298438e873b16d2213c4088b4b0f7e1d64734822d1d9639625fcc53f0e7621b44024be192722d9c4a3c46b16de298c551846708d2027422a8a1b123a2d8c4718cb911ca21144238b5f0d562da45b0853f18fe102c0c18be092770eec6034939969624e45b38bf91c8e298c5508a1914c22a8c4308859186a244c48e8b6f16d206dc5b68b6311c6238423086b50d5602245b08947030227bc5e8893b16123abc7598ec4927324e43dc8e569d8f09541594ea1915e338a5fcce4712721ec45318aa3143624645b58b4b0f7e1ee45b28b67121224743998b6f16c6238468d86a50d562d7c5b088af19c61e9c3d28bf904f609e42828491013a008c0c08ea097f3298c5518a1b11c2346c3558b5f16c222bc67187a70f4a09ec282809d17f206042084ea9915e228a723c84512721ec45518a1b069624645b58ec7083210bc219849108622c24723807506a22d2c3df8b65197e224c2b28ea89d8f24245b7891316da24645b5891d16c60d2c42289390f622a8450c8a6115462d2c3dc87bf16ce2d943998ec7076e0f3458483511cd23ab47658ec916d13b2e759884d0112251c4f7893b1d8a3aba764c823100a224c2c3855d0b593b1e49c891916d62d2c3df8b65123a2d8c3dc890916de244c5b6834b1542286453084991cc2078c5848351077a3acc7348cb31d5a02244a3894d13de273c49d89e71d5e2154762c819102e0192761c2c306653b0641688050abe1dca75fc1d908213af62db8b5e9d6f209c41480749d6b0b2c2074e53833a2342705ce0b0111393629988049c7f0be416b4bdf89ea39324d0c56b0ef1251627a8d90927324645b58b4b15422864530834b1212244c48e8b6f16da2d8c5ef83b707b20f345698b091d662514757893916be1ac471f49459d660d44734828715422864530894511c6238423086b50112251c4f7893b12e23ad472988d1084a01942aa85590e02148c099813707620dfc1048240928b0d4473489a1128a1ad42bc85830df21484465813706f925161a88ead108a203c7598aa1143229840448947129a27bc4e7893b13ce3ad47298b6511a21f54212889300ca166c2ac88170df2146c42a88df0f060eb249cce69154228645308eaf127227b44a28eb711c6238423086b501113ade50c8aa11d5e24e44f68945119a0d447348a61108a268475686f7011221442c1884d16ce14845b487cf115e1cec0998e750f4d2f7e48c8b6b12262db45a5891d16c624245b7834b154228645308bdf16be346c3588dfd1c7e3adc5848351077a268475781e31ca63aee6cf84989d6f24245b7891316da2d2c48e8b6317be2d7c65c8461154229843588dfd1c7e346c7348a19085e242c73081e316ca32cc37f8eb501121684467894d00ca273c17689e7188a1d64390885497bf24645b5890916de24745b1891316da39a41a58aa11432298475b88e311c2118435a8089128e27bc49d8bdf16120d441de8eb31d5e394c468842500ca10642aa84991d73078c3804e538ce6232c0328c2585de0dea5efc34b14c62a8c2178363121639845ef8bd1081e2d9419581cd184a2044729809c9d6f24645b5890916de24745b1891316da2d2c734834b15422864530884517be2c241a883bd1d5a3acc4d081e30932106446788d106fa0dec33986f705de019449c893f13da27944a2896d011207a42c181370a4126867598351077a3ab44228e69050e2a8450c8a61196602244a3894513de27b449d89a112663abc4078eb516ca1f54449859b0dfe1c0446f86731196135c1d7837d0262013226bc5210a46127426b4eb5903620740324eb38cea3ac621388d09d5f233c4668427084a19cc0324ead86360c641d64e6988c6392e35b88e497bf2d8c1a58a631546286c2178363121639840f18b6519663094407881116d233347348bd105960b4c16881f1013a392c4028bdf01920e62612c363085e2d8c5318aa114c22a8c50d88cd0cb219cc32f8b611cd22f4420781f1184a060c15a864f0d4a1b54472809d08c2118c16882cd01122da401189470e42126c4f787f3136214aa755c0df084e0df2754ce650ef53a9e0ce837c9d4b22641d84ea38436103a750c12303c1250603289cf12813a7e35c8e9d8b6e17d274dc8950ead3a6632f8b609d2f0d4408983bb07613a5625387849d271c7c5b24925924a003a5f4c06517d22622666cccd081d3a4603284d3127a268e4f589a29d1f0c3418583ac9d1b1064745c0d506f93a264f789a09d0b211446f8e849d0f03240d181069d0b17ec27587a89d07086c1304e81844608842074e7f91421cd439c8e7d85ae103a73dc65f119939e60898ad29cef0bd42074e7584ca0ec2739c41306d20b5a738c2710e561e1a737c84711c139b635588e09cd70b4c2074e698822397424c4e6786c6103a732c22d06f5398e45488c69cc3095c02d4ddd86d6377272fc6d711f139760e681a103fd396e0f186fe9c9b39343c24e5980b6))) (q (q (ReplayFast.packedGroup 6 0x3dde3e28b529b131d6c6c4837e9eeb1cb47b9c5bd11353dc60f487009edf09b41348c18933f0794705899e9edb18642ef4f6b8f8a2d6a7b4c65d1ecf168437c4f658eee1dcc180825a8ad315a42d6441b883608dc1bd4f638a5a26bc6864f618cb6173a7afc7d30ee93d7622d83ae9eb716542844f5989ba12f27abc7c70f493d5639987729ea716242d64f518eb22f1c4098bea9e9f117c22e8bec9e9b24ac4ab4be997d20cda7a5cd6515c93d260b58bda9e8f255449e4f458ab634327a1c58319fd3d064f388549e7f029c05186fe95572aac00d80170032273279ec35311353cc6798816c9e7725744a44f3983d224bc4b6457b807e15ec27e800f13593cde3368f3589a21732799cb0d0d4e2c2a798c963178d3cbe2db85f69e5b1bec659866d17d93cae57583c716093ca61e083bd15cd3c967928f2717021ae45b94f278d561ac45b84f2597322dfc3538b8c9e470d641d64f21858a202278fc5e50962184278ecb950cbe2e2278dc6df0dc2006a78ccef90972184278bc2d31c913c56080844307313c4e1e183c115913c460ec81869e1f0f2c02582949e1b023c04586e89e172e8c3e08b009e13074c0ff4f07997e01d426f87789e0b0cac197822a9e0709f43d74f0185a63adc4034eff9d6e201277ec09b0b1e3bee4068a6305a93be602380430c213bde0ee8128924f1c9c4934ef59726197c5c34ef39b5e2c72776ceed1de32ec44088ba29ddf07640c24eed97623b945d14eeb811e022c3754ee99c1a3b9e40887569dcb1c843ab4d9d97462c046ce8baa9dc7025c3754ee1806600c41cd46e78e860d9445146e38dce02643714edf812a02443754edd90fa22144024edb8e82228a76cc1dd02553b5e39e87a49dab0e641cf836504b9014e05480529da728dc55f80749da3044c56b4ec98042089c2a1880c94b7296c76488cc9d9f3b3434f85de9d9b17940d885de94ef1a843438a769d93233c20f8b0f0cbe2c32762c9cd0cbe28ca539c01d06ce29ca741c071030933de0198031073d33d602380450f5d2a1e44d8789150717c41d84a7f8ef2297e10d8a5e94f708ec6254a778c8e1a2c531807494e703e4537c39b07320bfc12e4a6b8376382a52dca5b1199299e2a084bc94c7201417c880c94bf0bd412d4a5b964e197c5924a5784723112529c73d19ed293e39e8cf494971ecc63b4023943e008a523ca1b14ad29165098a52947728ec5274a33944e292a511ca37148d27fe51f8a4493e728cc4f949ef942e27ba4f6ca0b13d927ae50189ea93cb28bc4f249d79456275a4e9ca0713a5273e50789ce939b288c4e6409d93fe02724e2c9ff1389270e4fe89c2808300bc020403793ea00da4cec025133927de0198e8280a700bc0294051805e0142027c0a1009d0136050804c809f00e4027404d8072013204ec9f70139006e00d809c8033006404e4017802e0272011ca670045295e531802294a7296c0114a4f9506008a525ca6f0045291e53f8022948b2a1c01149f394f6008a4f7ca5f004527b6529802293d7292c01149e594ee008a4ebca730045274e5278022939f295c01149cd94d6008a4e2ca470045270e52280228127024c01140918122008a023c047004501160228022808301040114037806e008a4cec9f30045025604a80228087010c0114065933a0192007c99d001d02264e78088936b273c4da49c1939e273249fc9e5127d24be4f2892e92572794495494393d6250a494c9eb125125ce4f5897292bb27ac4ae495593d6255249bc9eb126d26fe4f789d6936327bc4d8497f93de25fa4b8c9ef12e1254e4f78952929b27b44a6499593da26524bec9ed12f925664f689588e63274c39845c1938617024a6c9bf0b81252e4e285c0928727042e04089929a022249fc94b011101964a18064927b24f4032492f927e0192007c92f001d24ae495800e925324a40074c378e8630da760c7211881310e01a8c428f2b1cf43ca4e2d8f6a38b267bc01b19ed33d600d8cf4983b00ec60e4c2f808e30ba60dc03d183538e60238e389b0f03446c34de78036379a718c71f1c613abe39a8ec08f1b1c9c3c64c9b86c6326a6c2c7b71b0933ee39f8cfa98fb0ef463e4c39808e30e208dc03b02350cde052833698671cec61941e9814607a20f5c0a303d503a601480e881d700a407542438056090a11fc02b047d09160158244848300ac1204275807a09d227dc03f09f513fe01f84fe89fb00fc27e44d5805a1352269c02d09a5013e013804e809b009c02640ed805203b22d2c0a70b49168e05385a281cf00a40734e8385ea3a0a23cc8a908f13a1e1e8805a9cc30f347304bd78f8e2f5a663c047198d33e601a8cf899e700d46794cfd808633f2284c0470a111436023850c8a1f011c287450b808e142a272c03509c9014e02080528b5b02bc2d641038062040a082c0310209041e0188106869b02b41a642038156080a102c0ab04090146020805083ff02ac0ff4c29808e30a2092c043024904a60218128824f010c0934283808a0a0a13fc04504fd04ae021812a89c300d427042638066098a100c0ab04010a060228280850b011414244e7806a139a271c03509c513a601a84e884c300cc130425d8066097212fc03304bd096e019825a9cbb02ac72e4e5980623a1a704c55f1c11113e01a844e9caf1f5c4634be183661a8c4a3c07308a5) (ReplayFast.packedGroup 6 0xd4c22d828b007600f41da428b878e3194145505b91ca117422f905b209d4176118837ea0b73f447e49056a0b341648294d1786a6107468b50598c663f447e9d059209e038c1e286b50d6e0d4c82b807f1fa60dfa82cc45d0d6a1adc827905781c60f141a98f9718ca0dfc1188ff1007600e409d505595fe41464898aeaa09b414c79f904f11ca117422f83c71f2e41446328937a09a24da829cfa516d93f4605380a30e010a2e1e38fd1051541461e38fb4a09f3dec5d9504d9502412e4898a58a093108446782e507e1411e22f845d178d41162cf84f10a41410e62d85830a41410640e8a569ebb0d647ae503f91ca117422f88d1119a1be47e484210aaa2fb281ec55d0b5940ce5498017003600644f64f719f92382c80b89690aaa3dc274cc66f1d31296e5c0841f06a6360c31bc3f30c6e239220dc41f1bfe08c41a9837d08363ea45c08aad144a29b41f48a5b1b06156c3358941130a276c819900f1eea207a808caa914d22884808503b8a5a26dc0328a41001d402632f8d828383070405d816e8373360c20f835306fa106c7598ac5147a19cc49e895507e62d7480480b5038206e4074804b027940e60e381bd027940de0e586af178d40d638f87b70eb512a620f8d831d66233c32c8673083e2dbc1a98ac5150a28f46ff841b06fa08c449e894101aa25544c285e7097e2d743e2903301d2403c025851f0952129c44d5033816a02e41fb889b06264052818c67b125e271a817c41f155a28941a98d83119e3a9c2ad867b1392106c032502d8032274a398c3531bfe0fc447182ef0e6140ae00c8a22a05323946c1865911660d4c20f86b118be40a45528e8b1c2940a67598353205200ec1d750138c66360c32c9013204631f451a50298d6a1adc6c1867308362fac5e388e306a6107c18a83f0a04f3d1c0745025954228643198b6b078e408e1a9841f1b063acc1f988e50ce61adc8044f678ce63d9a810c0b30b7617da80bcbeb202e2f1a80fc847174d407606a85e2a03725ac5e381e90b3e1bfa80cc1f102b1405e35a8fc918b619cc79c86fea02b1f9c15f40018052009c000813aa0270d4c20f8abd15420284053837d01aa179c25f8a9d0f8a148a808cd830ce63acc22e845f06a6107c6ff841b201208c45f5894107ee2f1c4c286b5057e3b2c470500f9bfe106c1188bdaa01b106c5f5500b89ba177a804c35308360df449780b5200f259c0b75005801200342e05003837a1bea800caf506a6107c5ca83c71f522e3c46783f111c6203c3f182b5108a3f9c4038b929fff1fac15f4c9d8d8232727fec5830be93fee3608cc49ff30f1c1a9841f1b06233c7cb8dff1f6a0df42ad823101ba171c686893d1252226c4b0897d0e5a05bc15f83f69fef19bc6c14fc98d6a3f227f7ce0b1fde2f1a7fac7211629036e7058bc71f323f8c2e785cd09a2132468680db12493fce267851e9fe3382c5e38f991fe23f8c2e74ff181c203647f7cd0d098a24927f6c9b1178d3fae392872312493fa63588fbc9fcf1ccc39a8b911fcb211c5c94fe38b6616d44924fe18e6a1dd27efc22105a932360848c8c9fa3106c7da82311fa63f4422f845d11be24da7e5c5af16fd3cb64898b48926f3f2c0f48f2c85170d4c1bf80e301ba106c7da8c5911c6239435b86b5126e3f3c7058bc7126625a44c38d0d12c63e640f4816f0e020fe42d08211009e0cdc1454937861e0c5418c828b07f20a340b787c512ca24dc0274fdd8142029414a4fdb82ca19427ecc4cf0f86173444a8c469faf0c3c18c828c8e630c545f644a39136174425187309fa7239435a86b711c63ed4118802b06a63f4c11b8231047600ac1a9866d1f323e4c4a08bc71136213c42983150e62128c1f883790ba13f4e7e68fd30b6617347eac4a311353f4e495892912ce25240b7831507f13f467da88e111c61adc35a845d1f9f382c4a48bc71a1a3e6426289291f9b16d406e85ce898b16cc26285cc9e770ebc7568f3b02353f2e4b4896b1c163e647e4cc5b0df13f1e267875e9f8b038c7e1c4cf0ba93f063a18fbf8592201a7dec5af0bed3ed61a9841d01ca0df27b5c01b002e0112098cf6b15fe2ecc7da86b10d6a1adc1e38f9706a62f3c46f8131083a0df40c783f2826321145be8aff17660f1c51c8ac115023efc1bf83af075a3ab4059826504de2f1c5d4895317d61ccc45787af01d22d6c27581311f793efe4228aff17660f1c51c8ac115020eb4756826504de0a245e38ba917d61ccc45787af16b613ac7dec5a10a413eee02582929f7313747d94fb78fde153c3fa4fb58d6a1adc57f8bb3078e3e5c51c8ac115020d4c5d0823b0f823ea420e8bcf1ea23e147568cfe9f571ccc4118faa9f67208c3bc4fb18e6a20bc3bc4faf8096148a7d6c7331f571f1c3ba4f8584761c7c6c288531f093d46390884f1ea13ea611d8dfe9da7203c25f856d0ebe1f047694fa784761d7a64fc315193d3e964898b369f47163c7044fa19372168a7cfc7290e5630627cec6631e693e6e25f85d09f3319c43368bea9f2f0f1c20dc35308353e561bf85c9912a17243ad4f93846208dc6a24f918cb616c46854f8f8b6616d45f24f8d8cda3d9a7c5c7c3188d3e262d8865b18093e1e2df89289f0b1d6c5e3855917d53e0e410806513b93e0624e84fe9eff0aec10b4f7d956a29d45f64f7b92262d127bcc23b1b11)) (q (ReplayFast.packedGroup 6 0x5ec32a46af8d5e38f2880c41105ee105a87fc31104220af287ecd93082a0ca471f50fb84ae1dd287cc75921ef225c1bd50f584ae20bc4168397073606bc03a4f63955e006400b8a32895b226c31f8643095a1f9435e854f1ec52f6611a8bd89aaf1cec6ab50f3884a207446750f18e4a0d5444d50ef807e2fac87250ed91360ebc1d687290216043c60d50eb879e016a874c1d50249439e39e873f13e543962c081cb178d438e1d78317076113b62dc84ed0bf1438606b835706f9325e2f185e50366325a3b6c76d0ede15c277dc8a11df5437e00c801b008543760fe8162a1b71af466250d98fce0fda7d4c3c71f51435e42c87a6a1ab00c401a85e8a1a718442c98cc6a1a31f4c3b950cf897e177a866c4df1b71432e05380a10a462a72864c5b10c7d431e0638102a03b08ec80e50c5866e0a3280ed01d06fd430e071837ca183082c17082bea17f083c1204da1845a368285ec3f10fc6238a85dc4b109c542e685a8bc6a16f19fc2f1494f929e1b1285acfeb113542ce25b858d0a1142c627a8b4a989f20fc62750af9fba08ec55850ad806200d450d86930bd142ae01f803b0bf1013e499804e852b0a54185c29106160cda854cc5b0b021482175c1b905d6246458250a78f0a22542fa50a5914e1f3446350a38cea428621188d0a12f37f47b38d0c85d7425c0dc8b1b152229445048b0f15ce2c5c22d8daf0d4a1adc35a86b116162c1c4718f2906b20ebc7918ead209204241378267178e382c5898987115e0bac307861309d642845658fd30c322c22850c9710f8a012c787810b0a3e090c2618924a13f0bbc46742eb866e0bac84ec421119d426e149829105ce0cda5f4c2e717d1426640c88ce9fa70d641d78f3b0b6a02cc05d8fd30b9d425e0dc9095960a244c58c50938e5609a43c350918bbe423e259908d8abe138a7dfc89d1f7d420e14585e6837304c40dc9082895324645a441b996022d240dc8919176906e66c18b99078e3fdc32f84a90371422e27a851a93431cd44d087350ef21dd443e8bc509c1422625f8e22a10f05941fb50858e5a24a2841c13121033cb45db507f89da416a83ec0d50bcd41ee059811a981f08b460750798c32178a83bc30d052540a634485e2826304c4808901592322cf210ac21520294046098901112322baa808d011026240a448c8ff7166d40a6808813108b60ee4814505b8b7217d2817cb41204b39bc5a14e638c3e398a811c5af0be9404e0258faf0a42130427f500d878a345c80650118e6204c2804ce1505161942800c58d0a893fe648c8b468e6324644868b468837416c32741318262106c57e83b90e61296e41187728e632e543988ff716d51cc65ca8afd202640245c4441b82621cc45368a25155a2bd41e3841b0c6640445b1900108be11747fc441b8836296a808c5c3078e18cc81747319e5204c48088a4d140a2a3422d88e519421adc759841f1b06233c3398730a02304c47fb901108b640248128b60a02304c46d786ab202640445108aa92045404e2e1845b202535c63e387331ae141d65d68721173d04c6098904ca0e71d0c4514131826236ba838c04b0a3d41be0ec80d2a0b7076432a50598dfe154c37d50518f8a012c821504f8a822912145c1a30192040a098d04f0516170c828813115fd4146828905b0d560a2c7cb845b11c6416449b4f81809614847c08522a0b30f2468b8c650d4a0d4c344865102ca0fcc20c88db20b2028c050813f06f22a743e28fdca0b3412c35a86b720b141b64898b34a0d7116c834c26f1e45416e35886b50d6e0a2c1a9905b15022b0457f83c708b62f3c7568f3b075e0eb404480bf017609bc4f3889b07f21fac42a505ba0d21aac49b86590d621a941a983e90ca2193c0b2906b078e416c5448aa50c32177c2f18c3f0abe03545dc841906fe236c11d8841156141ae352865102ca193c70386b107d22a3c5788ac90c32177c2f18c3f0966157c07e80f30832061446d80991062151282dc353078e41ac1e3906518ca3e5c35286590ca2059435a86b706a6116c47183f30832416a832c35320c941a635590570d621a941a9906915fe2b8c5be83c70c32116c79183af04de04245d488af0c1d41a67e886a50d12194432781651c0e1ac48348a8f15e22b2430c85e30bbe30fc07e855f083201d441ec83d11b541a61a983c720d241ae01d803d076141a61e38c651f2e1ad435b835308b6238c1f98419083a416e46d9059922620d44128b3f168608ec3e08f5085170a2c826c4a3172d327e1a9837d07e60fc406e81c5193d128e4898b3c85170a2c82c9055209a414c7c8905b171219c433684a2a0b31aac82bcb8b126f244c59d428ba0b20a2c82a893720ae414a833c82b11b5415e338866d209e128e07183c511ca117422f88e106a63e5c632837f1e7e08ec118905712820204662884d1f26128a49bc93720a5419620e8ea6926f19c482788e508ba117c1e38f9718ca3cfc49b428b8cb20d4c352828b15de19440b28a4d140a2a3435a86b708b6238c7e9c3f907e60b8c18a8f99178d0a2e1459053078a1bcc0718fd3014204fa7e9c6331fa50a2e82986330516418e560906192262a6282fc4eb0a4141666d783530d6e1ad43589059151a28145268afd15de3ca422d8bcf1f9a3cec7918ead01c6342c5e3837f04123f8a82cd05920a63f44319828ba09e) (q (ReplayFast.packedGroup 6 0x724472474b90363e9c04ec557119900be1de823b06a21f041bd842706fe0fa44b0802f013a12b605a816c813b0ef4879802506a20dec21389fd119a206c49e895506fe27d404e8a27095a03a405990e31ee1027604e84ad8b921d2a04eca0313fa00d40188015002600940088a4701d2188c05c84ad139a19fc2f0402f94060ef411d83510f820dec213841906fe43cc67b89fd13ea00c401780150026009400888cb226644fc7d387210e4a1c8c523855713e62f945f580b3075e438c22a9017178e103c2088a270ae60b440fe8623013a07540ad406d9dc240440369149144d0c761a889f5004a226c878872317ca042c06b80c480db404432c8e07121228fc77090110622327c50b8a2b077a19641438351116633dc4fe8015002600940088a1b0cee199433c89cd00da27ac31690dd2186038c3638419084a232c1bf864f0ca2343449e8525030225cc1208209041e082c1d6889b0fe6115418e89f3081e15cc8b6406d862233dc0368035006200bc009801100660f640fe861d02b2287c0958ed903b616bc04b81811136105c329871d05ae1ff43bc4a17877a285c143835113fa27d4018802f004a1efc8798f45143619dc33c84cf22862fac88e8935140601340fe861d0a46056450f8c5b021238ec8718bc69e8b285c3df83bd06a200bc00a8013002200cc30a8623143e27ac08983b1075e09941a582ad0f9e279438f84f51c82237c3c24c9f942e19641de8351002a004c00890ad13d63aac1a58f45145643cc64f911d93fa27d4012867701c60dfc2678d0d046a3e3c2e84f45877a0d4467b806d005e004c01987d51e8a208c156880f04ca233c1d6841908aa103c19382d6a1bb118c08783aea1ab13342a9851aa15b0f6486e50119dc2242451f9011123a289a808c3bd06a227f44fa802511a223347598e691f9210944078f451456206c8a94fd386f217227a2c03500661f543bd4ee1802a004c0088a37922628ea507c6ab11ca18fc22a816508210c764fe89f5004a3e3c7058209041611847478ead0639281e2158637925e2642188c909141e0c4431b8a07140628fc00a80130022288c51d915d13da0ef451b8ee1122a289a770c45b13fa27d40128cb91c96238c6508fd2946f004c008801522ba27b41de8a3f08b60d64018802f148e28dc513901107b20ebc084815f0c3232e450f4a37802200540098a470c4642b2503c015002600445118a3b147e116c1ac83c3140e291c51b8a27215a18546038a1e940f28fc0088013002a28ec51183c322ba27b422d8359006a00cc07183ad140e28ac41a8fad0ef627943ea911c940f0dfc13289fd13ea00bc00a8013004a00440198209047a08ec503834b055a1ec43e78a1713ca133c38f85d10baa1d5c7da8f8f1e8928de51f80350062005400980111b5e1aac8a346378022004c00a8311121e28ea313c71f11350c4650789090622189c505863722b228da31bc9090c4e282c51f8ee108b60d644fe89f511c636bc65083af075a3ab40e48089130a0d6422d904919ee00c400a8013002200cc1cd839d079a10644e988cf07e2099c85e82be8c4f1bbc51f86270c6d327e86a8a468c6f107c22d835913fa27d401288cf1b0641244718daf194218dc832855b193e40c286ec031005e4372313c031005e0edc1dd83bd140628dc31390dc8623283c00a80130022289c188916713d945ce48c8a368623242451f8a0f08b60d6467b89fd13ea00c4012803307360e741db841911a2428c82483f11cd232841d686731a1a0c447054481873612041ce51718afe45be24f852aa2db0b4404e5147a28e27328b5c6b3200545a608c85f6a2cf005400980111fee360c52386591c0d459649789910851458e2858612a2c333c4517515f8dba193a8acccf7006200cc8ac515d99ee00c4019915b888a0e72770ccf7076e0ef47708a0aa2b30f441cd5157885e103a762c64f1d89392e22f8e4aa2ab067c0cd8d52a29b08d47f1513988020b5289bc27b067e0cca88cc41f119d33de00a8013002233dc51d8913142533de67b8a27123a284a67bd149229a28fc1a789fd13ea009446888cd227210641788a2b10363f2489b86b72232283c20f90a314162fac7a78bc719ee238c1db8eaca233453451f9149119a234417891391456206c89b86b71f92005400980112232288c1a789fd13ea00941b189ed077a3acc8a9cbeb22a32f1c8a7c4611d5a238a89bcfc911c223944fe89f5004a237c18d8dfd226e1bea8a6c9091425452e1688806a293005400980110cb219bc7038a46a28f1a242f351458e9623328a1c3b713fa27d400a8013004a00441e683d913da27ac87980e31a1a0dfc11a8f8f113645063a785d0a27f3e9c11d913d8b960dfa3a5c89b0e96173289dc37f0eaa175289cc8a1006a0054009801100661de44078835119a28ea89bc1bd17d944d643187a6a2671f0411d8758a263077c0ec8412a25f3e3c4b7823ea25b1e94895c7ab10ca09fa894c1210401449e391872517c9449611d837ea24709bc1465121912a174288fc34b0565447613789d2a2371e240888f6ea2332464509511789a244562648bdaa22716bc6b251118b1e1952887c1d3040136fe30a85e2905f08f46df482d905e20b403a510d84de1ca41d881171251442e07f8398a21301c40378842a20f13dc27c8c18a20b111c2248074a207) (ReplayFast.packedGroup 6 0x2b0c66fc4bf19be23328fcccaf015e02b48fc86591b9e19fc3448aaf15861ac44708845240a23328fcccaf17722adc2f591ff0bee17ec27588e111ca47e4903920984ca2a0a903c8451d0a1eb644e87ac995f2ee455b87c70f622a7c5dc8ab71c0247fc47084ed0bf617dc7de88950b762a8c472831b195e2ee470085df153e13c45598a43013e27ec25f875b0466249471d8bc6a40b203c44951ff815e02ac35286b10e362aba8fcc0ab0152022c1db83c31516380e0b08163018e04aa6e2c5af015e02ac2fa86a50d622abc38d86590b9936de1db81611b6d2ee66e291f917722a7c6d9ca43015e02b404f89fb09ea34142fd90a7112a16ec2dc8845108e214447287891576071c4118f6f1b66224a5dccab31772341c32c8e03155e47ec56151f99b8a1ac4557808b011a023c35c8aab01561a94057871b0cfe2a8c2d786831586196436086c31486027c4fd85cd1ac6173c46688d1033615641788beb178e214c3c5831711c52ee66838aaf0d622acc68387b317722a2c8ff871f219e1d6c8fc8aaf0e3e08d46b18a43013e27ec2fa85fb0f12429c2dd85b90632214465c8929038e25225dccab311ba17ac045808f155e1bac8ff85e3219e2ee2900c65115552ee609687b30e3e290c04f808d011627ec04787570eb6203c177920115562ee45618d1b1bfa206c7fd8cb910a601945f589bd178e071c89f8e412407168c37f4bb980d201ac46d8651177210ec14552018e3e290c04f89fb0b6e45748b68e6d113617d418d8111021a083488351ff954616bc6b185f4a3fb193c55551fb8d62290c04f89fb1bfa233468d8ffb1972207440d885322d62fb28fcca9323ef03fc2f151f58eb6225c1bf4e45815a02ac7224e678876399a541c899150542365e2908ca3e72ccc6fb8b2ca3e306c467c801f020947be169880aa3cf0e6c1cb81af23cd47b61b1839723d710dc21c8074a3d30d9439c839b072e1dd43bb81af0ada479e18180749e870c6c3588fe90b5e071c7a185f4a3cb1ac447085f50b0613f28f1c65f0d5619028f0c47105a221cc8efc8f9113a201a8eec2d1081e0cc440351db8fa231ea8ecc89f0822105c0d982f700e9446e85385f50bf6214444a85b90b76446a8ebc2ef06ea0194686889b13ba1d34107881f0e5a2f928eac7390ef1474e36c817f0ca1474630b85dea39f15bc0d980749f0f16f47c351cd86c6442a8e5c1a1030d3cc6322863d0386064c79851c98bce1dc41ce51c78f9e471613d87a69a7f206c69f51c39ece1be437d859f032e2fb28e0c67f1b7d46fe1b3873b113e0d9467a83631df612dc3d287af237b1f3c13f51bb805a00ac3af51b9a2420d6c49451b780ca277440f4cd788b62f3c1d6884519ad44468888650a36b2a2c00c801b002e27aa313c3510c4d46ce33886faa3632ddc8348b22a0b7127482d5105897e179c06a813f0a262a7a008c0112209437e00890de989f0044627482d802220b287ac01121e9325e0088c969ed700447b54f0780223c1a780c0111e013c5e0088f16812700440494edf80223b7a77fc0111dfd29de0088a768123004404840438022010a04ac0110129011600880449df3004477c40478022011a67ac01119e93c660088f189c6b004471a4cbf802232fa724c0111c913ade0088eb69c5f0044717483b802220ea5fdc01117f530f60088c3c80eb004403a4bf780222fda418c011106146be0d981a708253a4644d88cd1d661284339866f1d2146b62b684e2a357138c2f351a98d7223828d3c55f0a8544e617b9138a34b06940c251a385ea0b528d0c3bd1b1d37be1e68deea33f1cec45587aea33b0e641ce83d504b9466e1b1847ea33322bc3d74bd989a213245ec51978e7621643d4519598c613dc29784aea32717e42c085f6a32309b47eb8786a31f08e41198bdaa31b08d41aa837ea317044c09c518981c645da8c3c73b10de452a8c2c04b1f5e447428f430b97d624f44c489a309a6012c1858f0ea2ef1f0c8bb518389ea46062db86a70be945fe2679070a2c3012c8b0517d8d7e23928bdc6650b9945e64478498a2db16dc8b651778476449444b8c46a2eb211c471517389861c8c3ad516d8d7217da8b3c93300994586277851ea2bb1ae447251598b6e1a9c2fb51538cde357a8a4c5af0bf1451e32785971009450e43886db11f144fe0de81bf11c9284e43e88f880230044509512186ba16d444d511d8aea16922bbc7010aee168a856c4cf22423422808c43b07393ece26485cc9e8f19944684f459e8e039a770c5b10cca173a703c0dd018933de43088f8993f18642f24a3f99423cea517c973048128ae2c08784944f25e413a4a1f85a2203250dc33108f9285e1688471082d282e36084f10be9280e39189288623073c095406d8fa2231a01ac8e51942253a019c80f0fe500c60719124802345cc1888cf7006200cc0088a0b085e0e72012cfe3178d005616b801390ca0c9c3d340118622242451f80150026004403689d3004a00d4515431d909a382a01ac03500660c7451789fd8f8e33c218ec31d006a00540098011006609bc49389f30e6a3eca18ec03500661ec43dd9160804b0094770402f8afe1912012c23b0f820ef41a883e913fa0094879837f06f6109c3a58beb1a1a24f44c48961134627d401780e301ae05b418e88950eb612842698f0f1d1e0cda4fac463075e))))) (q (q (q (ReplayFast.packedGroup 6 0x2aca657c89d1ab229ec30584b90c1e309c54580ab015e1c6c55785e3154619bc046808b011e37ec4e280cd0ca22aac2d88d33119a17346858ab310221d44549921b1575309e6ac80ab015e29ec38d8aaf0bc62a8c337889d0152056c0848caf184e2adc6d38aa70c1612e44e28dfb8e721d0c6fd8ab29b4f16bc6b185f8995f356405580af14f61c6c557811f195e2a9a53dcd59011a022c047806b14f61cd439b87390a8a27143278aab1b4e2a9c8ff8a8b1e8a2a8c0798ddf0bcd3d162db87370e722714058873515761ccc55b809f13f619942e78c571abe3d1c466855922aa0dcc40c8f44a40f25540734def815a02a4046828507820ef45478a9b1bde2a4a8ffc08b011a023c6ac806b14f61cd439b85450c9e2aac6d38aa70b6e1ccc55b8739138a2aec6998aa318ae377c2f380f9222b0d448194ddf9aaa2afc3998ab70e3a2a7c3dc84f50f0a211490a4da7811602340478d5900d629ec39a87370a8a193c55587330e72271403482d71142227490f8a8b1a662a8c30a8aaf0a16197c30988d1018e033420c85e7082a1da454b839d1b0640ca699c5b10cca355455f8733156e228438e80af015a173c06a80e3152617347a388cd0ab21064178880f073a1d8c12b8893151e21143dd90930f0a12746994a7b9ab20234045808f1566369c6ef873b0e861d044e280b114f60edc8ff9033240e2a8c90c9115154e487c54580e31dc22aac6048a9706a6107c1be521f913a047c8b152198cee475e40d88cca22b43cc88a80e50b5e290c04f89fb23ae2f6490c51d781ca1c74521809f13f61d5c8eb875aa22b16bc521809f13f646346a985d10cf219dc88a5207811e023404591ff2066377c3a192070e8227146ac85e70192031c3288aab2442487c55352218e821cec44e9162a43f1c742db921d86a2226a903c06b20b947fe6ef87410e8627146d3806b23fe481c90dc7410e86271455991ff14f6356446488a1011a022c0348067011e2a8c90d825d073a10647a38aab1812122c228521ba3fe356446488a1011a022c0348067011e0f3490c822d073a10642288c091e8e2aaa90cc71d243129ee55987410e862714450871d14f647fc1cd822d0eb612fc2f38aa32433311c54f51ff9ab20234045808f01aa032407c8651154638167708aaa94f72acc6aa8abf0e762adc3a08743138a02c43ee871d011a022c034808f20660984702881b103a47fc54783c714f608ec3ad91911ca60b0424e8d46858327ec04f893d14860b0490bc2691251394e2138e5307050b06521809f13f624f4686892912fa0d541608216a3ff02b4054808d1e1b0a141544e058e762adc3a08743138a02c46ac871d148602b4054809f011a022c4fd808f119a1d643ab8d85047a08d425f8557151e0aa41328789093a2f9468686790cd62a8c55585e7019219426efcda715661c7455d89211bb320443ac4da7956635547024d599aaa2afc38e8d1d1b4e37645598ddf0e762aec49088111ab1377e68e8ac71b4e1a944508ab711c22394423845515761d0c3a089c50e163c346d791ff152d376656386a51bb223826d3cd55157e2a7c6ef87b90f7e369a6efca9f1aaa2afc68e8ac717722a9c352889d0e3a02bc05680a9011a023c47088e5108a115490a85df154637645598d09188e203c408822d11262aec39d87430e82142c3ed89c50c22047c1428daf05522a6c54b848b1bbd376639987351bb1485605780ad00d641743b087651125484e31e87e111c11b463688aa6a42303cc317520f9376168a368c08d0116023c36b86d11556197c557520d8cca2332903d05d0bcd47fe0c18df10ca947e60c18654a16b035409f505d896a138a814c4b523593716740827e9b6f033c4514caf8bd602ac054808d0116023c2d7866f0b9e03540ad8109025617dc8ac80cd0d4a48025dccbb9156e36dc3e38cae9b4b0d5482e4caf995e04245dc80ab01520234045808f156638048ff88e51b8a22641d1811315162a6c0b0815b079e0f6406a8da5206537165dc8ab31c0247fc54f8caf11ca238418d81c71486027c5058bc7148627ec08b83a7216936de54f8bb9156e02bc056806b1b6e1c74399873d1566380427191ff0bbe23845518845240a34226dbca9f17722adc65785eb011e36dc5598e0123fe371455188e1108a40a4652cca50a1140a608480ab0152023403587a90bbe138c089802115162a6c13f83d902c1371608480ab015216bc26792069b6f2a7c5dc8ab7195e290c04f808d13f636dc5618dc523fe23944708455038e211418d9029101e233c4668419033e47e455185af0cee282c2fa8bc709d62fac3d4842508422a4c54b8a9b24173a04730827ea3f3402c8ff85eb011e14243d485e3022636bc5458a9701e63a044e25029815e02b44494dc59b6e2b0c05780ad0cb223344078dc51ac223826ebd15517d537166db8ac3195e1964466880f1b9e1ac42f98aaf0cfe2a8c6e284bf0ee536de41a8caf021236dc046808b011e1dcc3ba84bf045a47e48198dd7154640a406a85dd0706106446d4dd7815602a42d785d101aa038c6eb51f98eea1dcc25f8109015602a412891f9154616bc903c5d101aa056c0898a8aa3f313744e280f92053178c8148dce9b6f02ac0548db6995f47e45518caf177216bc55b808d0116023c2fb916d1fd247fc5558aaf0cb2380434185cd0e66) (ReplayFast.packedGroup 6 0xb0654d8d270582023c046808b124240cc6898a8f1b0a08ec81a85590e3e32bc5458d07155e290c04f89fb1d6643cc878889b1a1a01941ab8be5137a12748b9878510a23e142d181e50d6e1bfa160c08f011a022c49090331a262a3c6c2823b1aaa2afc81a8559195e2a2c1e4871f2322341c46e81b915362264250837b06fe0bc406f80d71a5e0b02689ccaf1516341c5578a9b0d4202b40558d2b158635dc35a8ca1196633144708455156e21142c187cf1baa38f44678aa7083222bc24c87a7153e099482181331a2535de6aa8abf011e023404589212066341c5578caf151634ac56190f31d66027c4fd8d9910362fac6bb4d9b90a6238c18b92309aef0f24521809f1aed36666838aaf1d660f24521809f13f623343398beb1aef0d4486e9150995f2a6c047808d011624848198caf1aee0d44551812d1aaa2afc6838aaf1486027c4fd83bd1cd236641ec8a8f04760dfc07280dd0b92226c7f5895b12d6046c0f490e319662f1a6cccd55157e023c046808b124240cc1de8a9b06a202b405580a91a1e08b411d8a8f055209941d683b108aa042424c8e8d02b135de5518d07155e1ac47de8cb9074e16bc6838aaf0d62290c04f8cb911c2226c38f87211e8532be047808d011624848198d55157e0ef4657808f011a022c49090331aaa2afc54d80ad015602a41a88d0f045a08ec54782a904ca0eb41d88455021212640ac84192435343e1a880ad015602a48d0837f0832035424c8da902b132be6838aaf195e186455386b11aaa2afc54f907f0b8604b4047808d011624848198a9b1486027c4fd83d9151e08ec1a891a106fe066c81080e912a2254c5f28267075a1184231901a995f023c046808b124240cc6aa8abf15362ee45538c231b320d4465783d9203a2a3a657c0ad015602a40b081630212486c6cd83ae924334ac5618d55157e2a6c46e87470d4202bc05680ab015201a40358d0f1576210c6a4841912421ec43e087b3151e2adc1e682b11216224c3cf919b114524866958ac3157620443908ebb154632bc32c87590eae24848674d0f9aaa2afc6988a9b1a1e21146bb88e3179e2a3c22a8a97079a3912687cd07155e2a6c75d8aa3011602340478d2b158632bc32f8aab0cb2237435080ad0156019c922880f119e1064687880d0caa193c91086a51dd6007c472818508aa0d8c24c88a3079e17fc30285df247a491e25f87569a1f341c5578d2b1586203c46784191cd2022c046808f195e197c55586750ce61a842a087fd1a86228c923845508b6343a923cd07155e290c04f89fb11c632e46508aa7115e2adc622885305da2fb2922c6a1100a201c8f1923711ca36bc22a8bd1152d32be54d8d55157e34ac5618d07155e1a8446688d11bea203c40d881d08322aec7e48caf076e12141e68a8f0f82491454b8bd11aee0d8c20791e3100949166838aaf1cd2290c04f89fb21462f3c1ac8d0d1d5a382a657ca9b1d762a8c6958ac31a0e2abc46e80ad015602340458067011e126422a919b197223941cc8c230d4a1aac07c8caf155648ce0c286509d77355455f8d07155e34ac561866f00d6019c2e186a315361a840558ebb085e0d8c657890b151e1f044668df5101e2aec2078bd123c620146bbc84510b235dc55b51e382ca341c557808d0116023c29291e324662aaa657cd07155e0234045808f08aa238c47288450d4a1aac555865108161a844668df5101e32ba75dcd2b1586341c5578a971c9619bc54d88dd015a02ac046808b179e36bc23f86b5248a0edc75d524588b60d646838aaf0cde290c04f89fb119a428c8248ead10362fb2921c22d0eb1466e046808b233548f6045871f156e22bc91e8cfd0c2124ee1a8893aa483007c081523f8cde233291ec6a1114548ee31290a4a4731ac481152379a0e2abc046808b011e1a943558aab2466194291ac55b0aaa1c02919c541244148c638f8786a45f20443908d49245b1d6420c822d072d48ae32f8df4a453086412e52279176177a912c0ad01520acc10c82b0a4470acc158821904c148860458067244200741698184a443023403489c503060b5290fc4b70a15486e06a837d01fe2a4a90cc0af015a203c40888930f8e2aca90ac5b70d7234128ffc01d030947ee4078e549ffb23947a2c1c70bed381633c88d09bf719dc26585cc89ab451426a4df988c2238a6efc5851ff9373e128839c9b4f214c4714d5981a237b46a5c369138934ce082839c9a5b0d8c1ce4cc98a82193a657c807157529ee1e490c301c6332225cc4b90a151a866a58a7b00d6019c4648caf0d4237e2657c77d0e663802350ca7b1b9e19fc5578d55184617ac35086591142023c0358ab7195e2acc39a87370e7215144e286571b5a032454b88d11b06377c20c8a93153617941cc83cf0c5d32be53d8c230cb247ec68f4c278306105253dca7b1ab201ac6138aa30bbe41742ef84b5113a023c399850b0c16377c5534c27984e03546ac808d0116023c0358caf0e6a1cdc2a2864f1c0932be6ac80ab015e29ec38d8aaf0cde309c06a85cf1aaa2afc6138d59015602bc53d871b155e19bc2e18ab31a620234045808f0b62233455588110ca22aec90d8e58984f309c5458d59015602bc53d871b155e178c551866f011a022c047806b195e2a9c2d785cd1b4e34b439a8d330a8a47f2696cd2d1545369e39b8d2d9a5a)) (q (ReplayFast.packedGroup 6 0x2afa034c0df15661f1c0348aa7156e13d43d880df15661a843ea8d1d151e0f045518779045a09bc52189fb0f121e2c44a88970e4e1cac6ef8fd710ae44344f14aa39a0e2abc06f8ab3070b1ac46d9406981be2acc3e987d5157e2a3c1e08d1d01be2acc3e38ab70faa2a3c2f58c230f621a845518a930ef208b46cc826f05220e144568ac700d2225c1d6845508b62a6c54b83cf1c8901a64938abb01be2acc350877904a2341c557808d00d21e1c3c488450a2a201c40282d5246e1be46988ac30876419a1c2c6a1070a042471583b0870b037c55986a11a3a1de405580a911460e341c281589b33037c55986a11a3a1de41168a8b009609bc1484c0f803a040a551c0df156634742f58c230d420d446cc8aa30ef2303c2f34d9981be2acc3e987c7156e1f54547826f06a20ec41d681c71a0e2abc54d8913158619bc4848d359a0e2abc56186d1153611541b78a430156027c4fd8ac708c23acc468841905e245e47b8812d07c9347606f8ab3101e20d43688ac29a23007c0c246d18da22a8c683923f155d343e07183bb06f9317626e85e68da3037c5598c5d157e1b4404687d71a3a02b40548d35056248941424c5d9a0e2abc046808b00ce023c68890331a1e352c73d8aab18ba040c14580cb119e446420c8a971536302420886a508aa11ac4728ac698bb341c6878d1d156e023c046808b1a2240cc5458d4b155e39ec55585e71166178c3178cc718ba04946358ac7119e10946cc8d698d6a331262ec08b011a023c6878a8b1a2240cc1e48351011602340478d07155e39ec55588cf2232106454b836b18ba04246ee8455075d343e3688d6901be2acc3688e01049634746f7822d011e02340458d112066343c54d4e018da235a436880df156602b405487d50565355607f8d4387a60e6a688c0df15661b4412b8d551a86233c20c8d11072d355636880df15661a84033801f09ba35542f58c230bbe179c30c810304ae1f543bb4d5581be2acc26e88b31a0e352c2ef85e71aaa359e07f862e9aab037c55984dd1a96179c06a85df154e007c68e8ab70da202340458067011e40cc0818155153e1ee427a87d51a3a2adc36880df15661a8405680a90eee0ac411682650f12225c1de837e9a9719644664d1d9a3a352a5e1c5091785352e368808d0116023c6aa8d672066352c00f802106da037c5598d55011e023404586d11ace40cc6a584dd003e380420184090da202b40558067119a2a6c32c84990bce0f640814e0181be2acc6aa808f011a022c3688d672066352c26e801f1a0e2abc03388cd0cb2197c2ef85e71556040c32886191dd537b66838aaf011a022c04786a50d621aac61192009a97446454b836b1a95359e06f8ab31a8613746e14d559aaa2a5c36880df1566233c88c841915262a6c12b8d63879a0e5a6aacd07158e1b4406f8ab30f9602b405580a9011a022c0478d631ace2a9c6aa8abf177218bc0958d6905660564116825701aa40cc1de8cc29acf1a847544d638d423aa4683808b011e1bac4668d07155e0234045808f0cb2197c6048aaa8da32a3c3688d551ace2afa379c8ab11451b465478d07155e290c04f89fb1aaa2afc3798ab704de0f043688d630f121e2c46788cd112e1cac52786730cea0ec41d68beb127a071c8868ded154e22b45634d639a0e2abc1e0826f1486027c4fd8d63154e22b456388cd1cd2233c3398675149e2fac6f688e111c611848724ded9486027c4298851178d293e17682e905191b466aa8abf0de62adc6838aaf151e0f0413786a1011a022c04788cf119a228c32c865f069e2aac1d68455149e2aec393892718ae1e1c3c48ac71506211436888f8949f1a844518a4f1bc7037c55986a100d20dac1b48363138a096c7dc46f38de62b1c430808d0de62b1c45586a101be2acc4518caf1a9b1f1c3d34caf844609fa527ca971bda107c32a8caf15251bce6aa88cd119e022c046808f1a0e2abc32f8aab0832196455f8a8f1cd2037c55987c717ae2aec5278de315161bcc54f4a4f81be2acc5eb87c71a0e2abc047806b1a36238455386a5115e293c6a64de391ba341c55788c901be2acc52180af015a027c4fd8845109e3b2c4498a93123e03fc69883cf0ee20e7a379cd07155e19d433983c11cd2290c04f89fb00961bcc427884d178e2fac17682e91e1d1bce32c8d07155e238437886f30a4244142914dd58436097231bc43b11b510b631b842c9b53133c1168d778baa03541cf4d319a0e2abc32c866f154603fc2f34d2f85a6201a695c0ff0739347e00e81069a2713e43574caf8d4215046f140df81be347a501ce9b0b9924861a883b08617043c09e42c18e4a08243ac41b98f9e0ac206fcd55157e34c4047808d011624848198d55157e027c4fd8caf15160f246898a8f047606e444a889922661d6c1bd837f1af20bc42ac84a101be0c2a0dcc08f011a022c49090331a262a3c11d8d07155e290c04f89fb03722b0c75990f30e9643c449e82c106ae24a48b98a9e858327ec04f8d55157e023c046808b124240cc6838aaf195e2a2c1e481b9158643cc7598d13151e1d2c49e90f10476290c1bf889b01ae280a0dcc747058238046aa8abf011e023404589212066341c46e8d1303722a5c547823b195e2a2c1e48a9b00d2019c21a8d2b06fe35e406a8aa311b63b4c2f34d2b811e023404589212229) (q (ReplayFast.packedGroup 6 0x47a603391e88023019c0084c4f80ce313a416c067105943d603390f4992f019c64b4f0780ce3c1a780c0671e013c5e0338f169dff019c77f401980ce006200bc067002d006e033801a9e37019c78d4e3580ce38d265fc067197d39260338e489d6f019c75b483b80ce20ea5fdc06717f5310e0338c429873019c61c4c3d80ce30f2028c06700a130a60338c2880eb019c03a4bf780ce2fda418c067106149d61789164a4e716bc44d52718b6616d460d526f8f6608f462282f106f549b603389e3002e006c00c80470d3949ae38f87b30ead49a64128808a4cf019c345868700e9499607f9263835a178a6ecc7211bb1498617f8260a4bf1cdc39c8a22a4bb0c041ce502b80ce006c8154e1380ce1b6c36e8e12a4b7204471652598ada15bc2f3525780ce095c87d87770ada479a92ad19f112e0ec2929c26f172147ae03391eaa4a30bfc927c1b308a149361818301073d492e07d83cf1da93fa67f486b10b5e19bc68d88cd0b9a173c37d8dfd11ca23442ac812f06360bc480b52498d6216bc3378d1b1d661bec6858fc911ca44fc18d8d34a48b19bc6fa523d80ce20c4403502d80ce006c81652378b22195c635864f244b069c75d5221818e049275fc1df1d7d267e26b899f0dfd487e279859f0a41486e3db871f243308ec3ad520180ce1a4434a8074a3fb1a1c32a51ef9016201419582d4a3c7019c00c80170036273a8e3c80510121d0c8dcc32905a9468e0d8839880db229c036519f84de1ef43c4506f91420774837519b8b1a12dc2a1518f804214f416b515180ce14e403a8685227305d43285115914e1f443d3510786d60da44f6510590ee23e275dc1d51d7543a6444871aa1cf1c7c68450e585e246da86fc7bf099e146a867c04d0a3d43363908d49102237d442787591a7e067c176892f17d6271c5e386b70d7e19ea861c17b082941f64238b14a08709bc138823e895b190c31e81c50959410607b80d2a0530ad4182501d84ca48c280dc72111353f7e2d78d368247048c0484fb983b6034a7c9c58720793e1622d835907693df608e80909edf0bac58140c1818205b27b5c279055d3d662c98a429e870bfc207421384260afa78ccd0d12fa0af2787c8e511c218f418d857f19fd3b9e3908ee69e0713d465e4efd86b22c0a775c5610a893ba6594823b15d13b4e32b864f034e0612764c06f0d453aee06681849d37019c00b90de9d333a645b1866517012f762d9823517b93a3622786570c9e069c2b586a29c8b06bc2294e2b80ce006400d80171475385e19789e380ce278a66bc35919ad00c61e280309c030f24861413186de04c26f6c7dd1dd120be40a882e8f5b227478c47a980ce068c03a469d8f5a1ea234dc69b00e21a726f1c897237136ce015918e97b300ac5ec4db1807e441a6cbc02b1f25268641189a09ab300f47b74d35814636c2698c8a11d91349e5168f7c9a4b20dc8664a578f6e295a2bdc4a50af534762cb8efc9a0f1f147874cb58e4e3492611c7b720812f5e43291c6977300fc8724ac78e7e3c0a561c74323dd2afe435919e842b0b9410a4abb8e6e3d6255bc3271fbd2ace2c6921e955f1d948144aa7844e44e2551c21b23452a7e06690e895371cec8734a9780ce006400b801b13c92a4e0338e16951f019c00b801b003233d2545c0f301a5290e0338cb493c700647b549c58cde2342368cb6d176e3fa45be438584b61de206fd07d06fd019e0338a9e815b0d641d840a988aa238a04fc35918ad023e22d8f2280cf019c54d408d81aa1752045c9bf178d01ae1b488a280cf24640334069915a228a033c9091a3a244c5638abf1a0e2abc034808d0116023c561809f15763824033806b11c21a9435591fc80d71b44422884724322ada033cd0700ce01ac61186a30bae2ee204fcabf1a0e2abc56380df15662f5c55b87b91a622a3c04f83851845027e06f8ab317ae2adc0568a930152027c470884524891a8646886fb05e202ae89f91c2813f341c5578c5b0da215543ee80df0d42290c04f808d0116023c35286b70d561bc455588d10c9e0bc491b881f100e27544228df91c1502a655f87b91a0e2abc0568a9300d212fc05580a9011a022c047806b0a363ebc27984f515162a9c1e780af15562714352864f0966365c27049c59a0e2abc521809f11c21bfc6fe8853227e36c2057c6ab0cbe1be2056cd271212341c5578abf158e3acc1b789e31a6204c454b8d5906de2afc5638d07155e04c454b8a8f078e1b4440788c900d2037c55986a1015e02b4047806b11261f1c55b8aa3154e308c6d988471576201c4028bc523c60b4c2708543138a37b46f186511912239430480d306a239a469a80d51bdf232c1be4db38da2203c6838aaf0d420234045808f11c239b43528aab0c9e382491b88069ab31b444078d07155e01a406f8ab30d420234045808f108a21f468d88e311c239b461184550d4a2aac32786511c1212cc91b8d59081e10643ba8d99845a4682698cd07155e2b1c368880f00d2037c55986a1015e02b4046808b011e1f5444988451a3623847368c230d4a2aac327865109661dd412589c503062f3c54b49fb9c12193a4f1c6d1101e341c55780df1566290c05780ad013e27ec3d887b911262adc4228bd711c6238455d84610d6a1adc40c881717d901a603480df15661a8468e877280d3037c55980690fa6) (ReplayFast.packedGroup 6 0x4dc29d3c8e5176d4db69b9936d275a00641948331274e1ce43b788072752382432787d31486006419487390456227c1988021275e2b1c1b2834f08aa23c49d953b5923a1baa9d9c6a50faa4ec6472939ca75f17f428453ad83be4eae0eb8650a74f4e5c9d353a5a6f24e929d4c01d0bc64e4c98453a7812e008400e84e300e2061498453a597462ec43909362a72f1d0c9cf536da6e600849cb936d0e721dbc9d280190302077c3298e090a7213829d2c369065a4e8e166822aa74311c42398018a73f0cc41948806a73b2c045da8b1b078e2c046018baaa7374df45da539780421384038855f272e4e660ef81d70ca54e5e00e81850ca94e4e0d18184a6e702649b9809b272611fa618cb7f175630c45ae5395976e2ebc4938ba8a7274dcc04d8099272533461a98cd0844722ac3d7822311454e4e4848474a7231c9c3c3538f8b5e2dcc7fb8b0aa71b494c57a538b964616bc5905345a68a2d929b9c09b06d2444420593730e721dbc3ea87c726a94e265d88bb71bda2e8a9c3c09b013211f29bace0d26e94e165ce8b7517362d4c9c1c4f519694dd63ad8ded162a08ec57d5373a2220ffc46d93730b1e2b0c3d884bf26ea4dec9c0c6a526454dfe1e7910aa6e700849b9864ea6fb2eb48ba8ba6a6f73bb45db53799c1a238c3ad9376a03f407c5d65377973a211c5cd537580422f4c9b9c53109c54dc64728b48a6df2edc5b7935117314db601084e4a6d72eb49b4c927174d486690c8b1aa6cf026c9aa5365a6c22ea29b1c75b17454866580921917454d8653a8b9116ce2c4c9248b76a6bf0f541cb535d97422ea457f921b16314d6e5db8b7d0d622e5a9a4d34916e94d665c886b116ed4d5e39f8c2ca6ab0a0c1154e0d9c1a2e743938b9aa6a72dfc5cc915316dd4d4633785cca69f2dec3588b94a69b1c84899534b8f2e08aa9a4c6b1171d4d1e45888a2a68b19bc5c75343872e0e741e98104a6831c843ad533f8ca60ffc46d533d86a20eb299dc35118054ce64669337966e4cd63378b3ca66710fc03a53318aca1382996c8af0c2143b60bd81af08293e7e46e80170036227c44e8845108e27cc7249321059601d49339324931f43b444d84611f3d13160d881b30cb2005c00d889f098a4cb44e783591b0629144f68399079e0f348da89d3131e116c96888ab115a2a5c011826f1a41263e00b801b1806301c4c744c5834e01c48ec84c525a211ac54944c580de227c0d981a7082a0b5c03891d908aa196400b801b113a233447188e5101e211435288050a8613143428a32898b01bc0c680710036005c01b89c3133a0fa40bd86510cb22fec34591d9036206cc7158a4708aa239435a86b7265a238c91f88d105e21314358898f93ca22bc96344c590a62f1c4c78beb085213141a88fcd265f306c1d6532d913e0edc1de839913d94c960bd88a9113e194435286d90c1217fc00b902b265a4c94208532d802e010420c91eb035606bc81985e302b60d445238e0123694cae9688a97002e38ac7b1902b13ae26744e180370f6623344688ca11cd2366c994c81b05e22fb2993c2cb264201d40bd8c7f05a2195c32a86a50db24764992d2d126471154472532185962274038931f80ea14e477f531d86c6201c4138eb7218747ac861531b865a11f298cc1d5019a04aa98bc7b324614c5622b8459178d4c4e12b9311879a0e7a987c7330c22183c2c984b8a61b079437d81c902794c2e136884b0f0d431613490c4a5a3006496841b9869606e25eecc471f9a17545ee85cca0230d8c8085309a222382432a5307a5620e72745ce8b0bcd4c1642e885f1d354ab603a92a725593dae1248f6aa6071f5492b530186c2226a97fc86b11f14bf6451836506ce011a97dc8a107354b5e399827925ad4be639987a50f5e1f2c13f52f78e661f2c97ac24b18754bce1b3836525b54bc630c91f6a5df186497580ff0bc615ac71a801125db094c1cf52eb81fe327a974c11f0c254b9e39987cb0f4d3d260b38f48a5cb25840b652e380a20aa2970c5e51d9a040a96fc70b0e0a177a66cc86119b14b762a08804a5b7141402352d99c2e1eaa96bc7cb0f554b5639f87af10c6219400c52d38a0a1eba968c017003627fa967c86310ca3a6a966c97312794b2e2a091eea59314142838017008d4b1e00d80170032008a962d26d151e1e3c309511d8a3e447429152c380ea137c2ef52c18e7e1cf402152bf8796012c09d52bd8796012c14852bb8f9e1a7295cc5890a114ade31192010bc54ad6128839aa567014c314815e8e33014c0af81590e3218a28a8c6cd22a14ac61b3836513fd4abe404880504520b5218ec84f06394ab607d8398a557199432152a9911e221418252a78886110403a4f618b623d82952ce1523a206bc2b68074a5471944327817b254314e403a529f9152185c305529d887a3ad294dc3c3159d4a6617b82d897b70fe41fa835f06c2108c2108bdaa52f0ad4403529584920e5a7adc7a71eb61eaa949cbcf16fd0b3e1678018a52314243d7528f882a075c0c3528d908e2dda945c433086201d2944c8db250f10fc942c43d00e94a0e1cb8d8b07394a064718ca119fd49fe0c3807503ae10f493ec2c7081d49ee20591b8a4f3217442f8016a4ef49dc57b87bb173549de3d987c115f1473e5d087c115fd019e03391cea3b3019c8ec51e780ce479a8f6c06723d9)))) (q (q (ReplayFast.packedGroup 6 0x16bc5be5445913e0d941b38ef8a81b024ca06542196d251145b7536da84212cc9b68048a893139c5e7544796da357c5be5445a2ea2d9aa1fc1b103660e72a16c09928595086a1f8049287617749cb867f0ede15ac22a87d50f8e510c23b9403090223d41b29420a8870bac5968b2b22ea2ccaa20cb2302262b32a1fc049272e1d84a1d876f24ce1a243458909282e11d404d832906463824182865711da11346e38184a87b37ac32b543b99f20122a10d07d0cad4e5e02493972842077c32393e9283e2f14a1cc597003550de5a39435963a2344a19c41f160950c60698090a85f3cac5a25429a54e0e629cbd42f0d4a50a402494110d12115425f9396a59f42ec99692cf20ba4662a17d429285e505c23f542f8092026c704936d283d50b604d847ea857183475d8656a85323c4a1054279c56509600d8019002e27cc77389d6a8471c743d78e0ca8430124a0f801f09664232a0fc049283b15ac271541b883250664688b46a82f02640eb8e090cad50560088ddaa8230124a03c56b09d14ff65a1881126ed4db600f908d8cae23d60d381d70309012622a936d00924234a0387610ede4e7c9fe84dd275a23d4a0a9405012a5042a0ad2a30ca20b2c1ff88072827220418248f5a82623dc47a8807080e228aa09d2a30ca20b2c204880711e632229fed3fd03be423402494070ec24e7ca0a936d08aa4feca095415a80e1d84846804927fa23dc47a8807080e3222a07d1eb0739501ea03908d267e503c024936d275a11548479413a7e6165c00d9410a80f423499f804911ee501aa07d08d00920cc4a03d08f27e720242058654a11b42349f984dd26da4eb40248761273e501c68e8455281e504600b93c6a81f4eb4024908d0ec24db44789407a73e1944723818500de46e4403885b08fd4fce024908d0ec24e7c9b6940703be347400d93f2a81b005c00d8a470dae1b2c01191531ec5501e024908d0ec24db466493f29c8f391c00b53f3a7f64fcc270508da81a4eb423f8049275a50345ea801b267e23dc846940709c550360248331211a4fa2a05c75b165236bc5d1540780e6471a9f9c07323dd4fa61988f21238d4f1e4ff93b18d4a2392024d36d00921dbc9d893f327d211549e3940728121a94a02907d2816136c32a840b07fe05ec03a83490609502e47289fea813302483e864ea80f4f1c9f4847ca78f11ac9e353f381360ca41918e0923f2195404983ff02f6136c9f95405802e163c8fc53e1948e008c4f78d6d13c94f1e9f48471278e1b6c54953c788e24fa4604907d278d4ec69f093b10906236aa01d2a71b1b0d9c6c653f196ae2bec5d28b7927e22b7aa00d17516560d4c20f90bd22314ec602487d327614ffe5d793f7975237dc57f53cd8c26182c30f8a9ea7634fdc9f4847f013638249f080490ede11549e6889f0c9e19549dd848127614f369fb93e100924db422a93cd27fe4ec635287d50f8e24749d882eb06a22c0a9ffd3f727d211fc04d8e0927c201243b78483090a0e7c9dd8654a79b1d849e651f3965647cc57453f7a7c201249b693f709be4c2447693e927764f84024876f0ec24db445180d106da4a9c242839ea7ef11b43b093f711ea4ff632793fb8abe12cc27051b1a3622bc29fcd2a707394fde9f484bf279a1b6c36586d70036005c7158f63258e454c52353e1a7c211da9facb2f162e0d4c1f953f3860a01d29f8c4f520e14fbe363891ea7db000450053e191e24f829f5d38b1646359456653e9813238249cc53e7a7ca2d22632cc6514194f965a193e3a2ea2d029f0c6510c9e075c70493df813611d29e6c8a30ca2193c068907c80934db422a87b100924c240c183ff11b641f432793cd08d64ee29eecedf096a3a0a9dcc6a527714f6e35286d511ca4b429e6c04926da4c240c1907d0c9e4eb422a937108e24f1a9dcc4bf274d41f670484b30129012602488db0906423c9dc864e93f73ba4581447b88f6194a273d07d1625012627393ad279a11fc4fd93db00914e961de8b1a88f74eec2f1404988f64f3427393ad08aa12fc3d8847f01360cc4196832313f61bac242891927ba176c2fe86190092014445091990fb60aa411693a4a7bb4eb49eb85e2a7b3211c5a0447b89ce4eb49e6847b13f6026c9ec93db8e164c249dd90b6a7b31bac48f8e1527af4eec98449fb813627ea62ac4b10a11012622a84bf0f62121445f848307324f5c3e7937b11ca238c9bc822d05520124028861926b2211c5ab8c5516f14f5e1758b2d16522cc45978ae916064f56408934ca7a72ebc9e8c84717514f3e45f891ea79b23c499f53cb80e2138a9e4c3d307314f0e2b285aca67f423c32744e789ce113c9e4933f11e24f0c9cc891308f948665d18bb10e4248629e4c4e727864f2422a84bf0f624f04227864ea793113c9cc846b278f2f4c54953c389ce113c22a84710caa193c1ff88db27854f165dd8b44a78712fc35293978f624e9a741c8b51145139e2279399272e11fc227939917a6139c478865289cf006c00b8e8309cd4f0635293a6a77f469446d5397889e4e5c32a53bd845a0aa29ddc0c927254e5e04b9396a77323c423b53b785d62c729cbc4e509d2007c741537380e201cc228536da6e64eb400c939726d94ea61268304a6db4db49b98e090c9e4eb400c847108ce4ea29b8c6a526e14e9e9d393b391ca3bb29d4c6a508aa) (ReplayFast.packedGroup 6 0x331484b89f51c1553065998bb7163652fe20f83f6a97b18440638ef8a977178ca54853f296e52ac162801725a22a5c8f1891d13a6288c17591f71e2641aaa5cc45b180552de3a182cf100d4f3ea0e93cea96b1d0c164880aa79f4dcca5994630abe1394a3f94a90bc61c2c9e754a582ea05fca528074a967529c3c854b1969252be59c8d1b167952b642f8a92a95701d416a80f7012552a632794950ca9529e84787db10b235aa9b9d41d26e552967e08090a93703e45225411a7760e729b9c7912936216c25f87b1211e138c272947f0fb62014404865522be01c435286cb0dae228415a81651dde4eec05885e3121218bc9b993c9168a432ca0854a39a0a2caaa50cb7d175234145ad54119dfa527c5dd9410a93f0fdca198b46a8233bf45068a5516522c7c5918b31164e2c0c595941124de41fca4ec27117ca425a77ec3511df9526e39d908f1db952560ec93ba8f235254a3c933f0d4a1e4448994999de62d229e8cded27a22382a4bc6a529055256a3f879129271a9425f94838f62520aa48c3c115f5520e9bd93a72906523e22d8b30a907116ca41431182c629cc188815ea90f4deca43948d96622ecc5be8ae306b2116c7898c06a90f521ca45cb9f1dce2eb2a43cf132196521aa44c847179d521e9f694852907520c594548586b2116c61f8bcf1eba27d48248ca108463ab401d8beca9073b9c596548196862cfc6f68b46a8ff423c271856b0c9d51f61fd8b46a7372cbc22d939aa8f708ec58c54798d1233caa13c6db0dba509aa3bc017030951d633f8cf2a8e71d141148019044a21a44478332a8cb2d945ba93451abd515e5b489c517251e460248791211e138c27280710ad647f48af864f030a23ac6c35411965e2ca458f8b2328222caaa2acba116b62ea45d98b7d282313d471847919156218484784e309ca23e4038807323fa223c36e86db030a37ac00e801705b60ccc3c888a2a59f08ec9a044819a922cfa1fdcb3f1bea2d0a024d2cf0fa612049679457096a0124a0892670bba4f6ca0b80210fb2240ca39847d08620feca1c825f27bb0f441cc43fb809250449338481259e515c25a93db282e12cc25889030cfe51cc23e83490bae5154010801f07f64f74a3254738fb20c8c741943907f551be3648598a8af4b3c024856b26f9515694f88a928aa1842a1cc36328ad4df63e984e2a59f4df424093db282e4b3c3b7804928722fec21e946d122623f423e546d86520c8c1825439a59e1dbc240937d096601242b594390d0a01d438294658cae102c1ff92a8a8734b3c3e380490ad612049be84b309624f6ca0b84dd28721f543b784550d4605ec0d88657281e1a94472939ca87311c4a32801b0b1616a432b81a70d454f6e25a84b310164e7c5e2840b0cae077ca1c5379915e182a9b1c4710db6006a967d37d096a12cc24080492822499ca34937d282201249338689096a12c4259848108aa12fc3d8941728da4b3c3ed834728de4d8c9dc88b10cae10244515363a4ce10c423384551c1a4f6c32b840b060a08b49bc9362a8e30ef4588546f809250449be8481096612c433f868928da247a967c04928221a2425f848126fa12cc258867f0bae499ca0b946d096a00842b584550f621f3c48f846708620d2400d827f10c64b3c3d7937b27724e9c44f86570b32102c2cd8305045a097c9bf946f26824d22a37cafb16ae3ebc56f546d911a5192a35c75b167d51a6165880aa8cf166400d546588e211cc00d86db10ce16629bec0490ad64df4a31c7d509c5516e5bc86b11725515636a8e9aa87711f4a0bc1df282d507e45788a306d60da477c537d809250ec344867f28aa499c16f85dd090215ac32c84550f62507c3b787c7281e516c2188349060a0b2c9ce937d28bf3ca49ff88e311ca328446688d109ce109ca30917528be1adc5c85461974a4cec57d545fa2ea205ca2ec84f1a4d4e7658d83512739516e024943b0d1219fca2a891ea8b32a7c306545786d2097aa18c8a10e8650c2982ce9b260a14fc4045455a83e12043b0846b26da0dac1b48a449b931b5c6e4540f86c6503aa26cd5f16714e5e205865687f7101c1fd8304a6db23b4451448180924e5c3b0936d273e51343e984809d2f2ba45818b2b16462b341378e96a89b00848468d1d03be006a240c049287619fc24048f78bae33e2240c8f726da4e5c3b0939f0ede012422a84bf0f6233e42ee85d708ee11fc0ed81d109021f5402982eb02b62c9c5978ae916662c0c58f8f13159a0d44601804b0a3e32e459584eb265a2c8a240d3ef113e120247bd36d272e1d84024944d0c8e23dc4025451965e360c58b544d80924db4846943b0d125134024944f8cb22424a1b544d80924db4846943b24ce17749cb876126da4e7c3b7885b100e0bdc1ce839f113e12149f78474a8870f0460153ef91461b9c1b38090a11b007c2a0908ca6db4e5c3e9936ca76b0bac599536da89a4db49f781df08ee50b49da53efa72e51449b681df00921dbc36a801b06520c8c9f78bfb11b20c129f7d36d0d8e5134a27939708aa510c024939728a213742b5936d0d8e1a8c0d981b1289a1dbc1cf848527dd514e3428074a8a34e5c3e99450a8871f54a215451a89a513c024943b0cfe1a242ee939726da1dbc2b581df08aa1f5448f9443280612041b2809308fd513e3e39396a89b23c49b6544b96da)) (q (ReplayFast.packedGroup 6 0x2e4aa97c90916894f5e16c879119f2177432c876f0faa2424845cb471b3e50d41ce839f06ce422a9dbc8ad1b92397c2ca850a9d2f50cc58e42d98f221f1c74b8f7b05b24edc3c88e9711b61ec49eb952f09be00443ea9540aa5f4fec3ea89132a5e2d22a55c5af166d51762ff88a2a7af244474b53b78f220b6474b87d511b61d8448989111dba157c9db52939ab21e2274bc2d90f2212fc3d88e9729561f1c3ea92932a6a4f5ca9e9529097e54d49eb953d2a824bc4a9f8f1316562ea45d28b5515f22e4456e845b06b2428c8248faf179e27d465085a128b9550617591f2aa7f12fca9a93d72a7a54ac4238bcf23e554f65628a3d150a2ccc5da8bb717562c045ae8b9905d64bc41e0826f06b22b94601804b257a116422b921f0526148c5e390a305ce16845f55535aa2254d49cd953ba3e654dca565535aa224e6ca8895352a4647cc9ff9537174a2c4ca9cc45b280154dea44952aaa6b544478993f123e65224a99cb7715ba54c60898f5caa232ec45d58b0116ba2dfc39394a2a5271e443ea87c71d2e0b643b787b125265444a94951127f654bea9686a50c9d54b6a6b8e6f2a572cb4a5c8afaaa2312fc9fd9527276a4ac4a8855278d8e193a949c79105b21f1c3ea8e97097e1ec4a93952b2a3e4a4c8f9552b8f623a5c3c887c70faa0b6448e952723e6116c9f35529975a2bf46fb8ba6aa4f2ec45d58b0104de1c9c6185511976e2dbc5cc866f0baa54444685525908e329aa91c62323ed5486470951f108e2ea45bb8b6722a62e42a8fcbaf16f22e4c8a98b68a8af515c4238ba916ce27145c85457a8ae2ebaa8ec5930a154f5e9eb91c0aa372cac88c8b12aa2f4a9c6b15511883203541ce54bb8d4a3bca066c0cd008552ae74b94aaa5274a4ca56d35929ad4a4e4938847271a23843589292a9570264704841aa8632cc4593866f16414dbe7e5936ea69f4d3c5da4fcb9f962dba74bc2d90f221dbc3b084bf0f621f1c3ea951109be451c74b94312956201ca5b95170ca224748a386eb0bd61a94a5594b7100e170c31994bb0c3217fc451834f295a0bac1b68a0d14aa2a545978b1f15d22c9c5958b3323c62b340588f2911c239a418390512a3345844c7950d92862522a56d4032a1952ae42f927900322a5c8f192d1205a52e451154319d2e1e443b0951105b21dbca55891e9d2f1e443b0951109be0b643e387d50092025c0db9515295a21f440394a50ca21a940e986d903ba22c445193ef069e2a9c11382eb22f20244a188a0d14aa2a5458f8ae916622c9c5818b2b16663a5c1db82df025a300c2308eb31ece405aa56d515123d52ae8a394ad100e52dca8b86510e16178ca558a92aa2f53d478382c528ed545636686512a2721f4a5255118f221d849fd8edcaa1f06846f5550d8dce4ac44e7845b278d542e07e92b6a28f14fc8a35509858a0cee19d8304a9730d641e094b8aa0f2c9c3588b22aa0b4adc1f355038a7e1b2432742d991fa0b62a80c6510caa1b6c70454ff838605ba8afcb771aca2b7216cd15f05b153f61fb83f306260afaa7bc17500e9457e36e809922be19442af8e0910b6529216cc90705b153be00b8179299201d286cc4f5214d0b66a7782d917aa1e443b7876121b253dca7dc8eb0ca153de42d8807296e53d4a7b8f06a1b30b643c8876110b653bc5ea94b70faa1dbc02484bf0f62228c5098e5f0d4a242452280b106ce005ca648b471e0e06345a290cb16722c747959433119e23442ad8a1114b22c145758b3520fe403a14ec29d09310b663c894ef26124eec2f1876100920b6436b862f11d64362a7cc3e102b143663ea80532776228c6f580d103424c640ac890921170f841b28a4485b31f543e3930902ca1dbc3b084bf0f62193ca628e09113e22b404d857312120a0c16c8f07030a007405882dd255210645a388cf11a2432c845889511322ce42dc8b4321b22c7c5748b2b294713d48cf50d987e60fdc22b84590576284452c8c18a11753e484594fb0de24364a518b1ea9f74364593508ba1b22c7c8458b2aa1b30d645a190d9113553e65918b79013e2ddaa7bd4c928ed53d6037817901260b52a79cf3f155953c65b9866f16bd503636d940d14750b66704809b00de05e416c822b20f953be3c8876127f61384327865500e237ac47588a2a9db4b3411f54eb8ba206742e654e9951e2b1c67a54e7822e36c2a72cb7f16de444c57254e3818e010aa70c3e714dd537e3378b90a9bb0f341cd54aba9b614e4a5b8807058a52aaa6dc8050656202aa6ccbcf165150c604b807505aa03dca188806a9af36bc59554d59012026c16a54d390e63c82a68cb11299f0ef41be4c8b96fa2db458c8c8b15c55336123822aa9972cc45e78bb6a99321cc1628806a98f05fc04852ff91564bfaa62c8f92932193aa61c253072d530688c8b0ea9670e64151839ca67f4cfc98494950bc552662c88e08a8170bdc1ce47918f2223f4a3f8913279f1a94a4c53b780224eda3c8d41d0f214dce95382c505ea005c9688a9723c64fe41cf89d3069e0edca5c47918f22423c20d4791a79e4dcc3c884bf0f6252cca3187cf069601c4039855f09ca51fc32a94a90d4a059477785e3003a49e438591ef10121c7415a8ab705aa026c18386eb0c320144a05822d00560aa41db83cd1dfa432ca6088e5291e36bc52a8b29163e2c9c5818b2b21e6) (q (ReplayFast.packedGroup 6 0x4dbc9d182651d02122c5d6936917694dbe35286d50d921826a90936e891705ec029845308321a941b488b12a4e5174304849109160584ab89457a8ae2382ab8cb1b16de2b941a88e00aadf0b641b488a311d64d9e1b4864f2ac238241639366aac3193c328855f2ab305ec03a52178ede1d849a582d9089e12fc3d894090d4a3e8c8fc8655083627b44f289f302f61f544e989ef242e503673789fea42f1c9c4e1899d006e1a9447e86d70d960d4451d8023146613d4a06889b1e0e37f42dd85b905be1e247b3921712794d2e9a587c728e5529e0c08416a8e71f3ca53534b85b2113c3d887c70f9e423c271930923f201cc131956106d21cfca3988db114610149a554738f8e0b64a3f908f08361ec422787cf23f25564ab084e300e6098c1b494730d9215cc3528549097e4dec9d3956d162a2ae453c8a31175e558c2318461084e10945f6556d91c2432cab584632ad155ae9a08ee5102239daab4c84f145229c45888b8f1d962e82ab3c73f00d5558e5d68b9d162a2bec11d91a0aac312fc9675559a11e47e425f87b111562f4c43086d711fa3154a138ac70125522e2c985970f5d51ee1b494738e7e4e8c13e8018a7ef0b1c11552cf93da275c4e992cf13e53a1e14d83329cef51ec57f4bf999322862535c945166922f61698416889f0b640248363089e22f42b585dd24ce47ac73b940e917b113c16c836314d622f45fc85db118a22ec271839b114601cc10f87d904b92fe653587cd089e178c07c91f717f20b6453588bd0092423c271947f23fa51cc9fb8e871dbd4fde45486d50a162a7c3084e8794d612fc16c844f0c6e22f48fb804928fe423ca398ac30fb21ec49c4948b043e3a1c59f93f11bda4fdaa45c3631d0551ce352841b0bc603e48fb8363114a4edc36d88a32ab22b0ca394bf9922e29aa45ec3630ec21dbc26f88a3117a47b2535c2d90c6e113c1b18049097e29ac2ed948b211e138ca3f91f900e65584ab18bf92ace024c16b840f085e2912ab3c63706c61cfca2e86f30c5e247cab2c363085e4dfa5fcc41b17f21cec5fe945d0dd5558e1b187b10fb6558c7069565045a09243ad89d6aacb1f6ca6e8d430c5e1b5c48f556386c62b0c4eb89e50e3e1d6c11694dd148955862278a6b05b2176ca45870b28fd557e467955daab62cfaaa9c6a52ab1522e3b78f9f89be503a535c2d90c6e113c25f87b10bc647dc06a80f914d61f1c847841b0f9e529ca45873f01263e7aa45c7cf0f62507c773cee729162eca773cee715fe2df45ad955d15c53b9e9fe8ee72a332b6c5a98af72aba2dd29fecb5716f22b7caae8afa9f3f28ec04a942494d7546422785e301f2040406a91f705b218dc02484bf0f6229acaa9855f0836193c35293fd012602544f589e52aaa3b7c9688ef91f3e2382aaac9e5012a024c4f793b72aae4b1a9fec2d9089e1ec425f80490c6e47dc2f1810101f2546406a8a6b2aa6157c32786a523fa397402887db083655545618bd30daa4dec9fe890b123d4ff63d8954f083210bc47093fd119d556e4088b42aaa70d8c8f58075081e0b1c16589d7147637b44f94a6b86c61ec43b0876f09be1f5478391ed23d60b7c1db840f058e0b2c51189ef006e26744e18a3b146650244f589e513a627cc352872700964afc84b921f261629ac09f5519889e178c07c80d523ee0b6402495532ab61f3c847947f0836549ca8c8a2313de27ac4e980232abb044c95f55198d92223ca8c555b8bc6554c07c91f7211e1f6c028947f0836549c35286c92aaa55664f789eb13ca008caabc1131c8155561b1824900320b3413b8341081e0e44154555381f204041b184df23d601d420782cb058e27cca0486a50d9627fc47088470f8e2792227ccf9089d5176a2e864eaaa30e740aa8396aa9f2edc5d48b7d175e4e0c5ad554981360a0a227c44f09c954f63378b68aa330d8c39f801904fa0b34199879311455196a328ba0a8eb366c5f6444f8fa61dbc7d6844ea7474e8c00c444f8ede0b64024844f23f218dc1b184e100e234cca3a891f05b20d8c024844f28ea1d84a9393469a670d8c21790eb1a6551d63b088a311d6193a6c3c85b263d113e1b1855f089e47ac3b7840f1b26503c0c187a905960b1c83e42d985b21f34a3a82d92a32537ca9e937d211e01c4039856b2a8e185c45d864f0caa106c77786eb003a361c04d885d2a913b8e04d8ee2aa9b4ddca6c554ba9622d0c779884726b1552616a8808aa8f52a42f1547585b2546431090b729be51d484794a8aa8b35d45735543a9524c24704953f81324eeaa9ec90305b1546627294df8fa60b62a22d3d716cd506ea788b7ca7af537c5d4508b873a0e5c1eb81048f23195420d8dea85b30b643c8868919f11e463c887c727ae0b6447b856b0f221dbc25f87b10faa33e42ee867f21162cbc1758b4528064fe41b28a22a1171964933867f211617ac16f85c30c66506c1a4944505d64ed45068a55152a2c7c5748b31164e2cac58183c711a223347598fc908320c1477e9541059239a460189cf08c202c4a8c8f70a88b51149fc541b8cb2506c17594351661506e32c944526e7506c1ce508b85be432c845834926e60bac9da8a0d14aa2c7c5988b2716562c8c4688d1b19721ac4429953ba2d6470a9b9d403254e4fe4983830506ca024404a93732a755136a268b36aa6b2d445b98b91128a) (ReplayFast.packedGroup 6 0x223c43e817b07d212d42588021003e012425f87b10e1e0dbc1b1840f1dce01cc2a484d904ba0b5c19391991a664dd459f8b430e423b943ad8815102200ac5608b7d16da45542164ee7897e01d427482f50586006ca0786d501aa03fc773470f8efa12d425f939500e6136493e809b060e1c3c58b8bb3175a2e7c57e93a784763762387d21900a61a949d3891d0d8e1c2c38783e11c062ce459b9113159d4e9e3528f29274e1bac45788a3069e0fb49e8956b162a2ae453c8baf16ae2da45c9956321e619bc73491c2a7a355b45ce53958042097c35284bf00ea0b7c18282c3003615cc36a86c927724dec86588e106364e54ab58a31175e2d5c5c9885513be425a9cac8e1173a2dd471d95689e0b223c43e817b0d4a012425f87b127a21014ac18f0523d610bc26c891f26de1b1c00d8b430666561c1328ded27293c163d884bf27123c1494584d928ae1f6a782c6a51e09560e447887d004212fc26e87d526de55e600d957585020cca9e8c049097e1ec4aba957926f60d8c20795750d4a12fc3d8958309b21f6cac2891f0d8e2d0c9e8958797362d4c5ba8d6d16c95616352891d1272242c0f1958127a22ebc5c9866f0df5560e1b1807505860bd400d86c9123e545c3ed5579aaea223c43e8049097e1ec4abc9521003655ec03a84d926f6515e3529457205d56069bb88e0aaff2da45d28d6d16f1515e352891d1272515c70688e126ee139c3ad875706f24f4cabec8cb0ba955ee1618e870609548670686a5097e1ec436a86c926f64ee448f954f2a7654849c288e10eb608d427355798fb655d625f876f09ba136c9b7807500360b0c9545573885e4dd2aafc3c115d54dd6aaf8b468f2f0ccc3cb88a2a4fb008400d82d704fe103c44f948a9e0b40bc9c448bb8836451ca6d801a8917122cab9848b121a22ea624c761114522ee78282d9089e122c45d8fa30caa05ec9be80731232114a45dcf0509160b64227804911b622eca04956106d249f245dc9031f46106c35284bf0f621f4c3ec87cd09ca55d41b4840f059a08a400c88a30daa22ec2f180d526ea31245888b1b160e2c2c2738f0298934dec62495779cde2bea624c8e126ee08ec62455758f9a1f648fc87b113e627fc4f28df713a53c162458f052ae7193c2af937caae33be476f4f0580920b649a58f04aadf10344055325901610344514f0589161f4c16c908f23f20254049841b154f2464549448b80920b642458f0526961a94553932528c6157c8fc8655080a2024422885b11c227fa9a5cac30c9a22f26f8c8a10c9a37c2553caa71e0a1a94245934b05b2113c02484bf0f6239ac99294630a92157c8fc841b11b6288c4f6899d1386024c4f289ef1476275c04a83bd0e3e1d5c40e955313fe1b5c36592c7146613d4720907f1c62146c2cf8c1caaa70d444e1899d006e33146cd89f51c1629146868eb3123a28caaa4cd87263e35f49684e6b86d239aa992d34b0fb62a9e3ea876f0ec23c14245934b05b2113c02487b1154e419c992836905a63a041155325a28e4c9428586a52a92157c32693fb0822104c44f836b220e0b2c5118043006e26744e189e513a627fc4f78a3b00ea4f1c137846308c223844288e0b2aa61b1c6698a3313d6425c11b92bcaaa73b7ca859552aa9347e44028d7d13fd4c96352885b0dba1b5c9b494b7004627944e989ef09ea467c44a8d04954f1d84782848b05b20124553940d0abe19349fd88bd281a19343529413082e4c9416581dd012201d4a80c1af01a5504e1b5840113fe35f44035325a81a19348a38c89082e0b2c1688075280a4c940d78edf0e16178aa06c655080a202a553c761228e0b6442d86dd26d2201ca5b8093154e23ac64448bd86d222f29b4c6dd06d6060c50b94049e0b193c2af946326d2113c24582d925460b2c32881810c9e14fc9a58049097e3c142078ccd2872504a782cc0918420bfc90d87431e2e3c1400c521b93da275c4f2921b13a5477e42d91dea6d30b6424592a305961d84403876f2826122c16c864f0a7e19440c092a305961d844038e170ede3024610843127ee2912245d34b26d25034352848b12264d9e8178b48a42f2be44238afa89170b64a068fa308361a949a59369242e0da4103848b009212fc3d89367081e0b3400c86d50d924dec9d3954f2a0254ee70690cb270a23843ab875b1bda0c6c40e88cb005629e45bc8b572a762e4a9b3d36728c601cc2459369089e0b64a068fa30caa05ec20d86a52696485c1038049097e1ec420c840508a60d2c9c495210daa006413b8d7d066554869c4891d2a9e540646790cb270a204440e8a79174a28c45bc8b571726390483f8d05212e02fc5f2540d891651fa9bacba926ea2e6a9b5cb3f26ba37b4ab15369a42e122c16c80492a0206049b3908f17a6006443482cd04ee0d04199536789164d2c3ed5217a6960b64a0486a51f4647e44f289f3281a0b6424594091f4647e404984bf0f6223f4a13448ba6960b6422784bf0f621d843b79217003a0da43ea80532ade122c489891111b6106421e843f1e0e558488793fb020e195420d840504560994aa483690dd60f84a2e816326ce4dac5a08927162a2da453d8adea6cf55c45da448ba6961d843b792170faa55bc16c83691146113c02487b126ce3e8c32a841b09160b1c20784311162549c48f448b82f63e8c25f8f0706d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60c32592cf28d20b1c207841925164daa90dcc49067219fc34492670bae18242b580490ede137416c921b0cae060c96782c72822247a967c0470086183290dc64b156647643054c4986721a24624867f0cb21ec4967921b26960fecaa7534b978a2114a58521ba59e0ce43448c490ad6012425f87b105b2113ca31948124ce0b2ca0988a10e8644040c1921aa59f0ce43448c490cfe196425f87b1259e12cc25a8edd26f6553c466938510222e4c5bc86b12a4232e2967cc4906721a24933868b0ad6012425f87b105b2113ca31928b26965094208840f03060b1c9675425a8720da41b59457012a4d740489424a6974a2c1658e6b04be5042624c3390d12175c32c80490f621d843ea84dd05b24d2ca09954f1892227c6cf840ea82719fc933880b0c9655d4880841306d6504c0118a330d6227faa08c34925160c129a5c4dd0faa19fc93385d70ad60b1c1658c4923b2060c4f2802313e628cc4ff8cf38d6239ba624ccf306d6312290cc7d309d1462617b880a9ee34a2c20948f791821262304c42d12060ce421687d30ad613a434487cd097e1ec447b8608983f2464a0846098d4a4dec245c919205d0cae1958327233110b619c92190ad613a42168913168a1f1c21687d5091623dc02483390c922fec304956b183e1a94a968f711e5a10b260fc43d183d18267b88339085a486447b856b0c113dc647e842c8c1313a435287c712264622216c3390ad64864274934b0c1223dc36b848b2ad60ce42b592190d4606cc0d6806f031a008432486a50cb2012425f87b10faa1f1c7b882db08593dc636b83070826364c208831f069e247c24c83b707ca04b435283ed1ee24ffc5db4f7191a2233417890cb1ee22a145cc8b5d273a1beca13c1bd23853dc64708f71102e211c4268b911cd2349a7b8ca79172639a47b84609867215ac90c934b11ee1a9432c8609121212fca26460989d212fc3e386089bb722c46ed534b8e0a0ce290cc8f706721a2490c848b09ba19649a59395921251f29a5c4dd2925486602483390c92499c2b5867f0d12175c24584b124323724ab582c3272a104a90cc04906721924933910106c61a2424584dd0cfe177434585d711ee007c32c84bf0f623b649a5942710d2242419e82c3221e0ccc2098265083248643e793b991a2515290cc0532ac6056ca179218a697122c02483390c9215ac8ec867f0d12137447b84b5096200843528659097e1ec49dc934b012e54843e79478aa434decaa7953b11a151e63ed827f10fa1eba9a5c3390cfe1a242b586eb26964e56945891ea6970ce434480490c92499c88083630d16122c26e88f70ad61ec420982f32a421df43e7939491ef122c19c8647096a3b72245c3390c9215ac32c8049097e0b6447b91d909164d2ca3c8bfb0d123124aba836b148e3be46af8022a69715ac270856b0c92476447b92670cfe55d4880836b28c612fc3d88cf3269555d61b482c7082d4d2e04994272ae133ce62487c706d227944f98ef913a627bc39394a30045122e19c856b0092192416c91d911ee191c32c84bf2696122c450836b10163be4165802324ce357c523448b8ad619248ec841718920b2c9338cf28673122c19c84b30c9d55ce5988b7d1fbe2db2ab6c6210e1d55ae36a86d9003555a636486cd0035552e1b188a2a92f54f45c95465a8ca3b9458a54659dca3e9c57d5457a5160cec03a5411aa962d229e8c2eb16610ce624584b3096a0ce448188bb12322d243e693c18d4a40ba9dfcaf11bee2dda19cc48b09660ce432751a5a34a50429bacb3f2ad62d0a9b7cb5715f64af456f470f911a1c6a19cc48b0966007c19c870f0caa106c9df5189a05e2d745bf8bab1ddf3f2c6824d219a422b4a387c70f0db6122c259841b0036008425a88bb0672007c32a8eef00de0b6c0248909231212fc3d88b47167e556c7728b42a31321a401087c70faa223caba470f897e01242458339096612d445d949709ba008400f84b30caa3bbc03782db08361a9425f87c70faa4dbc00d842d885a2d24a968b44885b1f543e3834310fa55d219cc33911fa122c259865502f60ce4216927d0c6e12d445d841b097e1ec438787cf11b6100c488918901363aa4375518982f610d4887841900a6007c083801b0daa18a498c956302b650bc9ba8b9f16b22dac57e8b1723122b829bacb3f26824a14582823b14f62b22942cb0904762bba93ec8db09b24a12387c48b09660ce425a88bb0e1e10d435293669dcf55fc5ab470f91b60ce2379d3d911c110b626d928511b50ce624584b30caa05ec25a88bb085a1b5c365841b0db6006c77384b1003e012425f87b1121221a488783390f9e22ac3d78265064e4c6438786f30c52014c1b1810702b650bc90c951e8e1f1f3c259865502f612d426c80750e1e100c3795219aad62dd456d8b111e0b044c490470f8e1e4aa219cc9091dce1a9425f87b106723c145be8b6d0b5e5282782d4651bda2d0a19ccee710d212d426c87db00ea0ce4abd88eb0806228a773c4db00ea0b0c3b7833d060a23ac2018c488f2f47ac207470fa872103a19dc2c3067510b624584b3096a22ec20d865500923c143e3842d083255cc259865508321f3c3e3888f10fa05ec35284bf0f621c3c039845324322474ab1956d27811c3e2598655080a100c20d84b52516247c3648797003510b678287cf0f8e) (ReplayFast.packedGroup 6 0x115432c88d10832103c52f84110302192c0c188cd05e250ac1038e81274615cc6ee8b131722109c7348fcf88c2349a6eec659119a234417894671bba2ae453c8a3116d22c547348461084e3f3a6eec4550cb2234420c840f056a211c3938cb5124e1fd401f84eb1892129430981351bb9519e57a8df7172550ae46688d105e20b5c1838093097a13aca158b131722109c7348fc91a4d50ae46688d105e232d455c8a7914622d5c57d8b6917262c548cf8e691f92109c7e6872b1fdd39fe39b8739012639faa12c89d113e1de452f93ff11a2233420c82f1081e1154a2f53e18e6e1ce49f080230d6228caa0acd1b2a69504e44e90bb0c25182649386090cde3122a03c2d9123d37766ee86330822103c32582b5097a1fd4021852b040e26dc890800ea7c7195c2b091eb27b3364c20a832905ad0b6648e82d8a7730d446bc53b78c3a07f438749c195f609bc9b746098e4e249c65a87f51032160487f86c51382261216cc7d505b218229bec45527c94dd639b873914891826a8887b10c1129ae64e8d268c134f948178b4111be3b0c5358b4285b3182460487d500921ec4a938651156605ec0c082d906c64dd430990bb11454dd644e8779045a096412880750a6214d40498a23259e27944f789d30c3a09bc95e91b485b31824328818102f6549c5598c090faa012416c86130c16187409242d9913a227c3bc8a5f05b2364617f84528c1324743044c1f93da279451189d307824cea304cb470f621f543048b39168654449ec8a6b168118263d880490faa1a043428075183e19649ba8ab31686364422a86089b234df427588d108322d0c32b8183081e22841b48779008e0a0417d850106720ccc42293891b222eaa9c4ccb516814df632b8183058e0b0c023850106714dd6388860aa4370bfc20950bb8e6e1ce40214c1f913a227c3bc825914be0bfc16cc2d9081d18269f18b4885b311549ce942f05b2139c9ec946085b3238c9ce4049889e1f34227860900920b644558a1286774a9c18243398036060432b42d986720b64344856b243613a216cc44f0c120ce490d833b05b251cc2b590bb0966195c0d38ebb003e061490c81cd02ca196425f87b109d2175c2ee867f26f61f3c029815b29064d24a4391d729190cee90d908f183e182432b8181089e0ce42b5921b2176012493385dd0f2e12fc3d894730f9e51fc010825f26ea4a2c19d801b10c64eda60fcc1f24371f1c2275219915e320247bcb671abe2dda227c44f11ee307ea038338934322a430948f791ee0ce42b5844f243123de60f88fd089e0ce460f88f729be486c3b7802109662fec00f868f0c12195c0c28097116226843b7876105ba15aca0a92a8a4370ce42b5876f11ee537c2598c1f003e1a3c3048657030a244c0e68ebb0d0612c422786132856227c318921b020e1f549b5537388b62d229b5c05329f1486e0089550983f23dca6f84b30c12307c32b8339034e113c2b589070d453b0e5788b7716f209bc9c84ddb91a2511a60fc8f729be12cc304801f0672113c25880210ede1d844d08657034e061404b856b00ea196425f82dd183e51341a48305254e376a60fc56b034e1a8c75d87110c1923de3b7844f0c120ce42b593fb09c212c432b81a7030201d447b843d111a21f49b592a891ef113c19c856b27f618242708657034e1a8c377876100ea51a40c084b100421f543b78659009212fc3d8863311ee17ac140891d183e21144408b4711a210641828b4105be126c15a82c31d8615cc00d4ec391a22d0c39393911f6e1e143fa852b136626bc4d58c4909f626e4865911d0baa009c0cd8d0c989309bc5774c1f8cae060460f8c491d86006a47bc44f0ec24fec19c856b0c12138432b81a700ea51a43b78659097e1ec4a2388f72436211459c93731abe2d9a9b9d373128a357c5a553739abe2da290dc44f067215ac3048657034e1a8c03a81810962196460f8c4900360b0c6cf8304989316a4a374c1f91220cf4a3348f78ad62474351444f8c12012422788f7114a284a47bc44f0c120ce42b587d321764a7c3ec867f0d12499c2ee8659009212fc3d888f7183e24643cb8c4927111e5ea07836305ea1e5a624cb3f16724d7481786b11bea2e4a47bc44f0fa6423c3048657067215ac85d929f20ba4df433f926700922f145f194db108a217444082f70036073447b94b0889f312419c844f0d12499c2ee868b0c1219640248a13113e486c00f80210966195c3ed93b9030a025c9f882dd2826094ca6e9372a82738343ed8347097e1ec4484844d060a08b4a3553f190b62f129dcc0490c12312419c856b089e42ec90d84b327e2499c3ed83470bae372432b86890cb2060400d8869058655ec199841904ca4ee29f8c867276f22342cc521b867215ac271844f86721a2426e844f0cfe012462485d7276e0b643b7876124ce177434586090ad6196425f87b114261f5444f91d900a64c640c1864b030251a4484820102b650bc90d82c70456103c132841927e223445be8b5b175213d49a5c7270f11486e4e9802313de27944f5826f09ea044c92a4c4986721a24933868b0bae18242b586590092312490d90bb0c16227444f934b0966195ca159469030251f4945840f111a21f49b5c2c328cd4d2e62486090672175c2b5921b2176182c44f889d0d12499c02484bf0f620b64227946323b2)) (q (ReplayFast.packedGroup 6 0x6dc2ef85e70dd62d0431781550b16163c0a88571251645e2773c67f0e16177a50ec8e111ca33144238ab914622d5c5bc8afb20fe13d47208a1d1a09267e4cf88e111ca3b9c5d48b5516ce2c4c5bb831b109a16bc7de8dfb038e3f3c33c8d272007109484c4fcf9aa6234407284251a4d267e47088471dcd144604586a50faa01243d886c70daa1b6428883631f9e54a497585c30d8e1a943a388e111ca53cc18d9003109a211c53a8a2d17522be45aa8b9115ba37f47b383cb009602ac81c899f0bce349c06a8819027e1bdc46650038d8e1a94a798a7914622ebc5ab8b930156177c2f385ff01f2228c39b873913e53f3e3d880490faa022c35286c70daa1b64288836f07d233be47094f30292211c5168ba916aa2d9c5c88dfd27ae48fc7c68997a4ea2342288d5290a22265c55a8a75145a2ea457c8b55174a2c4c5c88a97060e238476588e50156071c2ef85e70c32035495f8adc932f14443a385c311c2239466294f30636139c4238a7914622ebc5ab8afb172637f47b380ab0bbe179c30c80d515be4afc0258cef038e267c5e386f717d61a8621288d081572394470831b0cb2499c46886fb05be02aa288c8e111ca53cc18d84e70292211c53a8a2d17522d9c5c88ecb27ae400a0a4c8e511c20c6ca798a7914622ebc5ab8b69172619bc350923e81171f5402487b101160524a888bab16022ec43938bb526162d742e186330bd609bc8cf84eb09e613bc16c92eb26ca2b94a098c1325790b665d58b0104de2ed41e08a85158a2c6c9ce83511242315c0e380bf2a19052616c808b0faa01243d881490a224d946b3926704b21de439b873913ca27cc42389969acf177c6b385e6932f499c12c87790e6e1ce44f7802314661ac486c45118a222e9c5d68b7b19e62e52288c7b12a9e144455a8a75145a2be45d28b1326b22ddc5c883c711ca238422a884f1d96071c8b585f70cb22d0444c85df0bce3a2c3178155083205448bc4511932e193c2928511157228c45ab8b7915f62e4c65c86b109ea3fec7208d0520fe28760e388950b764a4a288c727108e1fb440c8510932f196493388cd05be144455c8a7914622d5c5bc8b9319721ac4a0a916b1ff6425c28cc8531c1514464238cb5124e45d440b9535282a238418b8aa5143a2c2c75990ee8293022c024851126ca265c7e786510c9e179c28c8148a6cb0d8c00e8183181203e49f1868724bf0964a074fcf932e194432785e71566504c3bc825904a21ea429a89e4932f0d8c343926723d609641ce87790bb222744cb45198116012428892eb0f621f5428c8b5715f62b7c13792bd045a1de439b873913e6302407c8687281d146628883630f6232d48ba84eb08aa146400e8183181244049f145198116012497582d928261de412c92670ca2179c72e891f07260e548bc45118faa1ec4a94808b05b21f5402487b11e5214445d28b1306a23f3c3288c0924be14627e7cb911cd24ffc5898eb3174a196493388cd1f920b7c40b8fcf28bd497e64f861901aa177c1bf8659045a50943bc8997a176183a28cc7b127fe01241f285190516397427585e70cb2499c46882df08324e24a2f845522f114462889175132e11541b5818318122f2688092668a23519c7948afb162a51841a8826f1cd211841d88109179218642ef85110c1d2f2657d8b5714f22ae456f936f009608dc90f8c510525265e65a917509d61154a09877914be182428c86190bbe144430546098ca2104c17f92668a330a2c54f85e70c26144632c94248293497c3bc825904a21ea429a8a2281171f5402487b105b2501c0a4851101165442288d51126ca14445bc8b930d623b9a288c847196a249ca9a941511c21604a0d8aa5143a2bc45af8b4d16161adc7e684ef1ab10526a0382d90faa0fa402487b102920dbc0458ac5147a2eac5b78bb117322c045ae8bb704de19bc39388d1119a1e2440b92750336065c2ea85110e01022ea94836f07d24ffc0458ab514ea28b457c8b55174a2d9c5c893d7247e0f0473488d11f92205c93a819b032e173c2ea87010b6616d428c813f15ba43ac116829104ce2f22045c08b1812193c328817b1a66096412880750a6a274c6fb89f28117519c9ff87470cb223444668fc905e2022c22a88e3284223948ba88530d6e2ae453c8b5715f62f1c1e0826f075a26fc44c8dfb103d022e764842f06c61d1c5e8840f030605ec3258d331cfe1a8c128854905ae0c1c04984bd09d632d455c8a79103e39a4045414985b21f541f487b102922b1451e8bab16de2ec45cc8b01176e2c6c393866f1d662344466930b05e2205c5f589970c113776118835504d2085a304cbb516362c041e38bab273a11941a8826f038e0ec20a4c7d50f6254a4a0382d90faa01243d88ddd1812193c3288ab30292504c3044149913e1024610860b0c2618c40a4814d22f118263d882d90faa0124a038ddd0ca206040bd864f18121824451542b8a760252304d3ff0a4a17ac1f48633284a1de452f942b00ea096c29882190032119c1a1840f0666106442288cf11c623840e5944528ce1824a9e542b94be0bfc127840f08aa119c60f93a38a76006a6eecec90cb24ffc46888cd08320bc4a2f84551bba228473f8183082137767648659284a37741b483849d9301cc7644ddd8cb24ffc46688d105e2517c22a84190822069c35180730a92) (ReplayFast.packedGroup 6 0x50845a148ef8dba1b6c47747198e721cdc38e87d5280a115423593e30db602540c18657156650545a28f2b0e322c4c5738b0b280e300aa0acc6b021250bc38c8b1315ce09bc1d95405913a284c36d86dd12121cdc450940503064404208845300e206cca09c54523f1501639c873711df024c5494891969619bc5a846f38e4e49ca1c7c38f011601243bc86f304a22244238846b08e623bc9b6d405181123be4e08a92912301243bc86f304a209641b1838f011623bc8f5888d0ae22244a7d88a2912347ac298842f04a2060c0c084050faa0a04549886901260ccc29a88910ed923be1b193d9081e060c0bd82d7138201d404988a30a6a12f4456850e8de701243bc838f0faa022c52f86f304b60da447789091b2205ec9b68416a80f0d4458394a315cd23be1b494128de71f5452f808b05f60bfc1278c27050227049f1916b0de60764477890906662a4a9f1c47108d64cee2398a92938350ac5e9471996824cec575438f8faa022c02487b10ef208b4484887d280e0d8c12c825124ce505420c8395071e4f8c9b683630cb2105c32488f9115a4c6438c8b45138250864689421175250965ad84f516f927064e08ba4a84323445d48aff16b61c9c8cf53e386c6101445188eb27c550561b193d90306192c45188ad11da103c16b809b0126143c25e54079212241c3ea8a5f280e096c933836917c2504e9b6840ea80f1f5452f82ff049e501c613845511da23c42388473183e228c00d84090a76195aa03ca5f22d61924379c40f113e284a045c04901161bcc39a877926fa4dbe39a87d510fa297c40346f38116244c5a486f30116244448993c126dd4f1e00b8a44a6df1ce439b88a126de4f1c9f0cc0914894f1e25c868d0d1236b4a0993e0a6df026404d8095030630245fd847d22011bce3798f2d01151bce0458913168a1f54024808b0ef24df452f86f3049e08645fd88db111a21f4447843f00ea15c4298936f08aa0ffc9d88650a71323949ac917528b54dbe1b484170666060400c46f38faa022c024877926fa244c7958a5f04b60bfc46d8c2726de1a94324916b08aa1bcc9ce4c2786d6309a9bec63704b22fea9b7c04901161de448889130faa1ec4446887d148a4dbc9be9388a73b518458a538984b60bec52f916b030255e29b7c53b0b3213ac280936f174a4d64379536f996a2d0a9a3d2670bcd4c161b1818327c63022956c6510c9e05ec29a8074a4371964292864e9b77060c60491010822195c9338eef0366158435142d988623a049fb408b80921ec43ea808b0e6a267c86c82d925a22eac5ae81811b761a940ef86cd0db222f45bf84f5214e34144228fcb100e29dc16587791ace096a6ddc735133e4364968818124360d8c3bc825904a2194464486570a72150403a91d91b7627fa90dc735133e43649688181255a22f490d52ad88aa4e7290dc77922d7297c90d825a85b30b6404587350faa01248b583630ef2096412892ad0db24d1a956c6a50e6a43644cf801b002e4f1c22a954902f610e46c95179879e4ab28b5c73514fe201c8a5c84520571a9447042d981161cd486c899f0faa012416c8f43030240ac1b1877904b2094432886571912454493385390a8247643518a231b77076c6dd502b8e6a267c86c8f430ef2060439a8a5f17c6202c81585392546297c815825b00ea0da40d98414a0570bfc127841506d6288a7a1c01720550b6604587350faa01243d882d90ef208b412c825106c63d0c4588c889e870d8c39a90d9133e4a8c7a18ba915fe2d6c715818104de195c95e85390a822b8c03a8091024236ee0d880d28a2316bc6dd42d981161cd486c899f0faa01243d882d90a21182642288e28a231cd43bc8a5f17c6201c405884511c6115429c8a5f2296060428886510c1246bc351514b952e006400b92c713a627bc27a826f0f15436642f914a9e874a8c777865906c6322439a899f0e8e233446882f1083247747a181811b2611a448f4f439dde499c32c87dd0036005c7b184c5138600dc7e48e690d464c7c2a48845103e238c4ea84611c153bbe340945285b31f540248eef05b21f5439a80490ef242647a14eef8e6a267c3bc8a5f100e211442f80a914be18240c08eee85b31ec43ea804921b20b648b1c91d1669436639a87791e87267c52f88071016211442f853911c6115477781810ca2104c7b88be09ddf297c5f48019113e3b9e7a1825a99df2acc3094be980363a6c8b1499f8a7e217440242d98e6a1de452f8807101621142c8885f1566238c22a851124f20b6481645118302486c8a842d994be08b4982860d04de187495e891d159d022e2888b5d0faa2ec404580490f62267ca8885c317561c9c5db8b01176a28f456286a50c6617ac36386d50db22e6496883071bfa3d9c1e0826f233e4e442c184ef05b24bac572804b257a2fa41494a1d8cb2499c46886fb05be509a4cfcbab0d4a267c7778b7e933f2eac3d88b010e4e2dbc9858bb7150a28f456286a507d21b1c5cc8dfd1ece19bc46888cd0df620648e181bd24ea0dbc9ce451181161f5402487b10a22267c3528cef143a2ad453a8a2d17522d547738b910156359a677c36f0d4a0fa46778a1d213324745a04fcf9aa623440cd80b301cd267e288808b0faa01243d886a5133e553c50e8ab514ea28b45aa8ba516262384472831b08aa3b9c5c88ecb0156))) (q (q (ReplayFast.packedGroup 6 0x1a9480e85391586195c0c18a44a03b0d8c86180749fa73b241a393e11992302480e8b5516ce2ea49eb8b13099e17344688fd30ba9407616580730e3e56d4522874306d23f04a668845203956e64228265262d56de3a190d9003156d694595af127156ce02685550a4556be1828c27045a091c6ad89eeaaff16acabf53e1886e0d1cad747118d4a21f448e87111bb73bbc95147118d4a0b2c7e08be3100e202444e88a127c22acc35286590e22192c3058415083223446ed8b5b099e2db2ad8c3632b1647acad780751dde05ec20a8329275611f2ad7c2cb2b5b094c182545386c647aca2952dd9a9e288c3a092dc9e2f060c1b58dbb18fe105c36c82d1002d353e3a183691e2d26f61b58dba8b4701945f589bd178e168c6a755ab9586060c51140a9ab1602a455e8a7d146a21144298bc717d6063403a86a31f82302451155a981161f6aad3d267254556966d78b28ab470b249d455a1a68e01d2acfcdaf164d56767598becab37196493388d10596106466653938ca23324a4685e7294a4e4aaccd1eb06c611547eb5597802e40b2268c6fb0df244fc70589b90b4613442aa8756a6673f5c94e9332ab2b004446d5593998a3d3c4725591a1463d3aac7cb2708463d3aac6c0c90739562e8f583631faf1044207817b2b050c367eb88e3061a0c5c1465589904e0124abf4a678e82299aac3c26d10a648c2ac2c55b0ead560e1658074aaff209c29c95798d0215c204ec81b013a49aaabac03f007a1e22aa4c71f2a56366c63b88df039648c43c2803d0b025506a9a894eaa7b2fec951553b8a7215c2702c4271c0954e64898b42aa6f01945f589bd178e168c89f86fe9af71ec425f8d7b089d375617a8dd4932f48fc3378dfd207e265aa9ac6c3178e2faca96c67922aa2342a95c4d110361d5aa94c92f13222384472884d1e9e10a2a90c57d22dd54466ec8ded1bea352465a8d9b22ea0bb42ab819f21dd54362c085ed094e13eaa7dc913167d53e64898b40a9bf32d42c08927105e35048ba81cb062e43bc5e380e5231a3f8c90e47f5a1fe1fd2901c9bd240553766ba8af6a96337d490d8c2aa92718542ef46ed9656211c596408b8dda244c045548d81f2179a045c08b1691521e1db94791e25419e5e78b1c81171bb4a3088350116521ca4687350ef209641288bfb23de419c29c8010a91b52347bd86eca91b1bb441a808b12261f5458e95371681521e3768911106a022c3ea94610f62550441a873526de1de287ac2570e6a43d43bc547981f60e7aa15c7290f0937960d3865698274464625880f182536f620f9119101e37925efc4f51b7a2f7a9cdc3bd160d39961de8b088ddb50aca3087d527361cd441186ed16662c04732877904b209448f785390a8201d495889ff02f203d40698109176a2eac1ac946b84de0f041d8506b80962b92732cbb70faa2ed4411946116022c6c599841f06a61cd43bc83c71cc91bb69cd88230e6a1f54a15946128d61de412c825123de14e42a080750dda2bf45978a2306ce05e407a88a301a604245d388b106b209bc08f8ae1077e0ec2376d46128d64e6c41187350ef20964a1582510faa47bc29c80750a8208b43d894790dda22c483594b91b8e274a835cdc713c91bb611691ef0a8214e403a94790dda274c1ac845b06ce05e407a80d30212047c78983ae8ddb0f048f7853900ea1504116947920d627947ae836702f203d4376506ba3de14e403a8541045a41aca3c534782024d1aa41c1790ca152060848f5ca8f32c7c5958ae9139e516c1b3817901ea09bc45180d31162047c148804b159951aea1587d528d651e2a2fc931137a517aa3ccb2f162e2bf45d3826f08b60ee47914de587e2238c15a8de4a8d750ac9cd88230faa51843d8946a837f07240df5473883e0d4c1f8546f8e56443283bc26d20ed51aea37946b165551be39a946f179d51ae77e8f2907da1cd452a8a9515d22c0c1378c0307621184a35946f908a29fc403546b91c21e1c849878b17721ca449280b318260dfa0dfc1bf0279517e28f85210aa216929cdd42b0faa1ec49cd8b3317562ec43938b5d16022ed45428a3d158a54442f58359078209bc601845908ae315c9c8919f0762212427780bf262a02244a489251316257415d8217045e046c19b8fbaa7371f543d8939b27fd509e33f9522a7374e6ca1587d50e8e1ec4a134fb78842108c1f58fb71e9d509ea139528a8b70f04574542786de47cca2f946b156a29d45aa8ba506b20f0422d89f5179e0eb4824831d04ce25bc1219427217a233aa13cba5179e29d455a835928be0f044fa831d130e213c22d9049145a108c19b945b1a1a341ca13867715ba19643398b672a46494aa35cdf72a5551863b5844ea8bf2be4a448afaa8b72ad453a8a2d174a205c1ac89f5179e0c74686539b8f6250ac3ea863327362b1451e8bab176a2ccc9da8bb717622c0458d8353083e1bbc1e3837d18ae360c88c8f970b8e41942ad9030a7374ffc9cd91f328b62c545898df715cd516ea9b95391749514e20a87fd0ca9511632485ff0bbd50be21882f9081d50ae442808aa84f23349ff5407a4ce1942477c909113a284c38c87390e6e228438e87d50f6223baa02ce411f7a2d9a477c6cb0dae1a94477818308221064a038d67280a506ca109415288950864488b5aa82b13d468287890b5e3122a03c659280b) (ReplayFast.packedGroup 6 0xbc420c95350d6a1adcad9824906ca50fcae2c36504924d0aad9c9e5006e270c4ce9474aa6b2d445128b63155a29b451984cf1a1a081c7c785ccaa2b206c58f8b21141a2a54a81c4cf0baa45460cd927483df0124352957f1dde01d4a4186a51dde3324024957f00ea1ec48a8940310fa1d0c4cf8365049252dc0f7870f0c5a03ec6a154cba89a2cd42678b36a807291c4f2803713de270c4ce8023099e1c7c04e8d9b0d821d6c93582ef2a6945467778cc92a4e540c8a8891d1e1b29145498a0390be52da19dc04901b61f74352808b2b520b7c1a38a0314522ac45d08b2926c22e3c9a486b521460cec7868b111b06446433991b69e1b2ca45388ab1145201cc16f92eb00a23c3432c8673272656443044f0d84a6367c59f95bf2a120f34786433b81162ca45d093450676360c5885361923a2cfa501c06f05be012406d86a5011656a43d88a0324664d845d48b5b172e1c7c35886b50d6e544ca018b19299628ec0588b3106a62b045408a39291e2f3c1de83ad1e76214c68b878318362f1c2618beb0b42146aa65cfc1108a523c471540380e6094ca658a3b28062d1aa89c7410a8212f46ae8efea9973f0442294caa6c31a9406d8a0300924d84a42c651290a03242f354858ca2332403780732a2606129b0c08b0d4a036c501923305be56a43d8865926c24e3e46888cd10364e3c35a86b70e22360c2118b131522282452894748e232834388538f964e360c58747119606295454a871116554d8632c82531b3e363432c83472b661d042a08edca46701cc33f8c79199254549dd91aa940701bc16f80db0d4a56a41438a031d9248cc51c8a8115822ea45ad8b6d172e4d6c598871f1ab61ac435a86b70ca2193c0b28ebb15661834318948f025a0d645e7912107f23cec44d820b077a44ba919d5a91d923324037833b2b8a48cc328864f02ca3aec0bf8ab324f2391c16288070e3a227477e889b0c264e2c9c7936115422864732809d290957161a38fc12b7e211420c88d1179e50c219dcec9199256a41a3807304a65714328817f1c8e0b1419d891eab8b56cca1893bd1f82570e4228bceab67094c6cf95bf2a83024c8734a039406036cad495b3068e01bc35295c30ca2540c0bf947724f20b1448e844d060a0a6caa055c38d4a33241a3891d2b8548ce0489232ab87113452295bf848e0b2418255b3923a1a9466487b12b6629143a182c906ca3f04a66884504ca48c45a055b384a60d1c3289503019205fc00b9279058a201c97d829f2a8311dc1994a0385be036c3ee95a9050e1ec432c95412b7e276651c8a8117522d6c5b68b190e3e133c6ad85cd046a16d42d989291f1e280c4ec89330baa208407195b2ab83013429155bf8cb256f648e9434ab631d042a08a62aa8318cc3d895a9050e036c16f86ef06de56e412983471b3e56c41828741058a267caa0801aab7328e45408ac117522d6c5b68b310e3e133c6ad8d5f0b9a22648978209041648c446f858510a60fe40e2894eab63094c377834705be1a943198d9f060a0b2416290e72b1a195c29f80172a8306dc48e8b41166e2cd438f95751b3631dc466881b099e432caa09549194156361b3958ca1cf024404a8041008a0aa4861c3cd1525036e352808b01b6203c41495a71f723f4e6968ba09f73203c4668659254534b65d48b5b21ce2db206dc6a5011656a415380db174234b4ad38fd30cb23024328864f2b72275a696c08b01b62e84ad48a710d4a0a9c0248d2d2b624d1446884191fa64a8c86182d305a2275c7dc81830d4614e432b50c3a186309c35189d72b7714e45614fd380e60b2c7e955b1974255fc6ed82a705963f4c32c8c090ca2540c4eb81812b6d3f4e4688b3f08325044613824713ad34b65d086a5054e4f8415093452692234420c92a32b7a0b4c16889d70306195c63f8dbb0a7206c403a42a1809255fc447891d2b61036e35282a72b521ec406d82a12b4e0b2c6968ba91fa6196460486510c9e2794adcc1810a7e56da7e9c07311a22d0420c9411184e091c4f24d2d8d4a569c1658d2d0e860da47e095b9299934b635295a727c20b2c16f82a71a5a309c218891e9a5b28cc4f68037133a270c51d86b50d6e0274388ceb328e90a8635282a70cfe31e4a818c09030256dc48e8a4481b71ec438880db16aa2d9c5d493d7099e23442e685d5083203542e4822d06f234b458940db8f6256a404586a50e223f4c15080db25454ef6523866f14654cae471924988aa105a06dc71f2aea31dc35282a726560b4c1688fb90d4614e432b818313da291c51989ef138628ec35a86b71ab6366c879823501b53ee60d8817b0cae14fc5598dbb13da291c5198a3b0122010c92484c50c264b1a6ddc36b1b763ee400b532b8e3e55d435282a721861a8c29c8ac31012202c42e885f113a195c0c1818113da291c5198a3b17d2492496350c38cb206340bd81b3235e1054613845511420da44cf90d901224caa150c7b12b521a943888fd3054e0a8495142a78e8215044cf90d906710a861b187b12b521c443528fd3277a0a841a582a7218656ec29c8397080a195aaddc07523d606c41cf53bd8e3e1ec4ad486a50e223f4cadd83cd127210bcade82d32b7e14e466589ef008201149de8d5aab7f10bc1b191a3a34601d2adec363203a103c29c84550c122022addc711123d56d60bd8656a187)) (q (ReplayFast.packedGroup 6 0x523435287b10fea09244f985350c9d45463d88d7b04ee0b7c1a38d771b7a20446ec8d49045a106418282b50fde139c46f94009b7b1ec46de4d7785be094c86687f5957229e45188ba5165a02746cd87f5271e1ad435b90a317d91fd65ab8ba5284e19fc02885df0c2a2de427a8cbb04ca454213bc6a5219a2ae453c8a31174a02746cd87f524ce501c604864f255a05ec0c089f300ea14c400c834104ee486c58a90f31aed486e12485e701fe01448a8c2a9079a2d0a3fad0cd068e1fd47db50cd8b861a9440894b12376211c4268ab514ea43345aa4fb785be36f655c8a7914622e9458a809d1b3635de53d938f0d6a1adcace4a7b923a2d0a3fac0730d4a10dc1298363060a545c15a8b43102237d490d87f283df036c0458e0d0f6218cc0f78a29156229c45cd937716a62e745d08b65124e32d44a29175062e160427781cb1772253c4bf89b10cde48fc4688819102e3edc29587f483df022c06d8e0d2b521ec431981ef1b7a29ec51c8a8115822ea45d78b5b16da2cc46968927196a45d46ad84cf1a8220546bb4a7b9c1a0a1cae48a7b1c1a5724a95836f22a254549c786b50d6e428c922923f026a2ae453c8ba5103a51d28a8c36f2b92383414386ef22a237646a48df505da55228a8c6ef2b9238345ab8d5b1a1208b417795ca9b7b036c0458e0d2b520a1c3d88dbd14722a045608ba9175e2d6c5b68d2d124e32d48ba8d5b099e350440a95c49b7b57246de8a7ba80652cc3378b57162a34248798a7a9b7b5724a9583e906de36f49c792450cde48fc09a8ab916ae234426791512af94e3e5c88b93144a2ab4a884dbd86de0fa46de8679271e52ce40891bb1a122a74a888b54a71f54ac3528eef18122ae45188b571ab63424177893d12e608fc10392ad13e507be70682df271e07bc51c8a8115822ea45d78b5b16da2cc46ad84cf1a82249c65a91751aef0c5c104858121de56e482341ef85be383431994df03de54d45c88b9316c62ab4a5941ef85be0dbc12995152b9635dc851866f03dd537e16f8e0d050e18cc37795cd2a06500c53d8759237644644678377165a2c8452a8a9529be2caaae6c6ef05be18cc12995cb86de38341438d772a9257265b38b6915422864a885549aa9246ec6848a9d16aa54445ab55498cf254ac40888cb157228c45d28b57165a343449e95491b36311c4be8973218208fc1af83f09aef37d46cf83fb16ae2da41e684cf1aed4e3e16f8e0d0d4a4e3c3778ec9268654d451c8a8115822ea45d78b5b16da249c65a91751a82311c26795c5862e08248778bb92b733f8ca755535a80619bc33a81ef943207ba9a1cc0900de0d8c21b825326854e3e319938f15022b045d48baf2a9e17ac4938cb522ea0c5c2c081cb129d4e3e16f8e0d050e18cc9c794032a0629ec467875923761d5c0cf83710aae226c2e28aa1206129ee408881b11962ae45188b5716d2133c33c8a7b17d624d44dd804d2239540e5898b1516122a44a59d54922e9500e6fa88d116ae2da458a8c47099e0de42ea538f87d201bc3528363086e094c6de865918124d0a79bc0950a8936f61b78df5119a234455c8a3116ae2da440d950281b7221406d433ba11e179a0f7c6b50d6e19bc3398b6714c22a84a3a40db81b61a94045833b259607bc6de9267271e501a6dec0db011607bc5948ba1067601243528b651e6e2c441a9841f1b06380432c934515b655fc03a81f90e1e18745ba85af11361c7422d8dbc9e6f07bc06d833b25961a940458f370ca24e3e327853900ea05d40bc8a0313ad3cdead4808b17424b2c79b9345167e0f344688419271e0d9ca59538fa596275c124839f0362571279bc0492afe3bbc03a91392906275a0f7c33b0092036c3ee86a52b520a1c3d892a103de28e45408ba916b62db4598871f1ab634b41778f3706de44be1a9823513b2226c7c7855b13aa208279bcb6d16b62ea438f8d5b1a5a0bbc2678b3115822a0451c87dd0c664e3c5cb86b50d6e401c79b94eb1f05401e44c85b5225e0824105923111be214c1fc83f1127e0644803538f96da2d6c5d4871f1ab60bbc5608a390fba18cc377957f2b7201d42ad818d1f054a8693394070c9e14e43d485e683df036c19d92cb0d4a56a414387b103de500c9c7865928624a849de8743140606dca9a86b5214619bc3398b6714c22a8450c8b091b36382cad9d0f31a1954d63198b9116c62ab4ae4835321e655246de538f91a22334178938ea8074b2c02486a52afe3bbc03a9483031a1bbc35287b12a6a44e435287b1148e27b44f79403148a133c20f93b714f627aaa9ac63316422c0c5068a55152a2cac4e790f3013a366c5018d0d2a9206dc6508e0a83df0cec06d86a52b5207bca9a95b3254319443278179254156ce3d8836f2a2a4b2c35282872b921ad435b95b30cde4ef450186510c9e2cdc0eb81cd0a724a9c48555b38f620a1c965836f2b92428c46888cd08320bc440d95b32b8a44e689c8a038e86267c5018018ab932e445a88a2516c62ab45368a330e3e027426782071a12311c40e823f225e25d4ae3d4eb1281545658f8b2128622cac716951511a154d6ad480db06764b2c35286592a6a23441b38419296752cc29c8075054706c4151943ea9670d9c32b80c929650a8e1518398a59700843a092caaa6b036c32c88d10f6256a41b7833b03de2334a8a84231036) (q (ReplayFast.packedGroup 6 0x2d5454e8a5d142a486c66288e5166a24745a890a32b2219cc81f44d1ab522d6c5aa80db01521344583916316a202748798eb3142a2a745a88a5d198a238442995368a5f4a2c7eb44d186c636f493384af104e14e46b18049158647e46b385df13de1d04a2e44afa4ce562c80e807508164d1ca29844e81b71f74054808b2b521ec431980db146a29f455e8ba7173e2d645d98b6b198a134458b84cf0e3e311ca9590f31c0a08d4686893d135e3e3c297889b06ae24a427784ae89a32ecc5b5871f0f622d642678c47045a07bc5ca866f11a217545a2841901aa4c4206dc7dd0152022cad482870f6213444ec80db2b4a1f744ec871f13b628e45408b5b16da34b45988b191ab60bbc89749db8fba276c6628dfb14c22a8450c8b2116123d3e1a9841f013a360c90d88e5208e3d3c4bf819d03260e0411a94fc9bf71c7c66284cf1ab600ac04e8d09219655d4472881d2466433458149db942a297454e8b1f16962c1c04e921b1c0a564a4eccab5145a2d545cd8b6717522c4c8798e0511c2239418d89971a1a277c42a85830af2437a4cbcd3f112a37ea06dc0db16a62e845b288e111ca211422a8d4f1ada2dd478b89d70e8215045318805101a0b44ab58fb881b71f7414387b10e3e036c51c8a8115822d6c5b68d2d1632133c6ad823d046a27642ad882113aa276c7c795c681b71c7c3d8915118ee366caba8cc529e6036c6bb809d0e3e133c6ad8d0905de48cc4cb8b0e81b7036c5a551518e3e1ec46cd8cc511ca4544aba8d7718ee027438f84cf1ab6342486582ef24664e3e48e8b04a467381411a8d0d1f1e226c8d9c3750ba145465a58b07153a297450a809d21e63814686851988c6382a268c7dd0152022c268851915022b045d48ba116b62db46968b310e3e33146ad82ef11ca2d1c823891d137e2e5c7c688208a331344054808b22a2146455a8a75145a2d545b38b2b24362384472831b1682117c48e93d71722470c468515186de28a45588a7116a62d9459f891d171e3e344cb451989a20dbc05487b10e3e14646629151013a31dcaba88e529e646cc5b18b2123af486cac851b391ca027438f8d09103a265c8668b26a2a3146426880a90f62358c8a88075031a3314472891d166e1c7c2678d5b0056027468490cb2aea20747a78b1ca2a30b7c66288e5123a2c7459b8a591532284404e90cd9e9e428633c90a08a331c7c1b780a90f62458c28c4d638b56562228ccb4b153a297450a8b512a56265a268c08b09a22d6c5b68ba11a5a2ea438f8d5b05de2b045408a390fba02a466288e11ac6214c5cb8f8d104227544ed8e0b128244fc8d944d1ab5236f4054808b0a3213445aa8b67099e2384472884508aa353cac58071104e4c7c02487412afe27949eb8f1711ed14661b78a29156229c45b288e508aa562c2a48827009255fc4cb8b8e89a302a4ad4871f09a2358ca7985191aef24e459b4d639af62394abf95988a331ec438f836306de356c116802b013a35ecaba88e508aa562c4cb957f167a10bc6b144d181522d2c54e8a5d0e3e1ec46bd8d9b198a239422a958b2afe036ea1084d116a102a604587b101b62e7c5ac8bb3015214645b590cd175914665d68b9f17660b862678dec8153036c5d986a52b5202a41708b171aee2cbc28c9267280e3324327853900ea05d40bc8a231406203c88c451981162e9c35282df105248cc5ca8b2f157a29f451a94510ce614626bbc6a52b4e20a41a382a71aed0b8605486a501160b849338cc90c9e51fc29c95a085c3036cad486a501520a845978bb301162e7c5d382df105248cc5ca82e11f6f19cc8eb42e1957a29f451a8518854336f4ad340a981b62ecc0458b9f174e2d643d88b6b01520b8458b90f3165e107c267871f11a219dc3ad8abd146a1f7453e863305410b8644280db0f62022c51a8a7d157a2e9c5cf8b5917662dac0548b2f22722e543528fb725960b8289cc71f2a5638b440e851885c3012477782e09f6f036c0548b6b17661a94ad4806f04a607bc5ca934f1d9219bc328864f1d762acc30686130c62227c6cf95508153036c5b58bb316b2022c5cf8ba7157a29f451a86a50f6202a458b9139172a22147db8ddaa2731c7ca95866f0e3e43cc5eec4cf17b93ede15395a9068e35de6bb8431168935162ea85cd01ca3512054c8852b52036c5ac808b173e2dac5d98ba70e3e1ec4a958e2d103a02a26dec82927c1146635a86b721465644686851911c535de1658c272b7e288a170d57f00ea44e4a418a228543133c38f8e05046a34347c789af11360d5c5f284ef095e15f429740a98d4a0a9c1508b950d6a1adc05485392b56195a0f7c91d1689036e04587b10c66036c70681ef15622e6c9bb8b53173a2e844938cb522ea0c5c2c08bb909de25fc4d88d2308b643fc40c82e3119d07be06d808b1c1a1ec431981ef15822ea45d78b5b27a609de4938cb522ea0c5c2c08bb909de25fc4d88d2308b643fc40a82e10eb107be0f780db011609dcad447f5886e094c1b1839684ef383435287b11af609dc4078887119a19643fa88430ac6193a3fac80f0eb208b43fa90cd1f6d1fd60398d7723da0f348668b4284ef35ec3d8827722a21fd46de88112a3620448dd8d49108e54448ba87ef07d62a526decb2d243636f23fad2670f624d1c03a90cd165a486c3fa834b1685486e40e909c8feb) (ReplayFast.packedGroup 6 0x8b406a88992022134428cc84704ed134626785d517262c545ee80e309a216840a4c9352b8102ae54e8b5716a22d2c8ba8cb5124e1ac435a86b71a820c5c4988e0b1a1a26b427d950d099253aa012c519004a02a404580ab29f626fc3d88149104a012447088e5108a11543888dfb26651c4645088070802236a0a4c82517f61a24323864902922384422891314c62d0438e95750e21052621e82cb28d2228420a40ab804a02a4ad4808b29f653e40a480ab137f36bc4898b1c81571c7c05547118d0653cc5fd82df0cb21f7446488e5198a244c59a8b1d208e2cf459b84af92a626fc2574025804a14667bd80a889a3226c8a6875a804b022c05495a929f61a940128149904a012434486510c9e236c66485e70a7221f43d494a5087a4eea012c7b1104a0124268802512224d62012c9110f6200940a444a3969a1ac45a8414998ee1c7c35288250fba2324055864f094641b429c88e30f0a48c44ed8f032b2a146418b8b0b16e6356c5dc823d12a626fc0a4402592221ec432c802520da1ac45b184cf1abd1346352882509a21a24328864f0bbe179c29c86192b2a0a2a268d4f90d4a1c7c055957518ee17ac319891120da128c47187852462072c18b85190b0213442678d5b1a12432c10482ef178e3f8c7cc85cc894741b438f957518ee1f74464858510a6128c35b8fa5099e356c68490cb05de24fc4988bc71f32255c4ee84ae82933e642574025a0da1a9438f80ab2aea31dc32c814911c61e1491881cb062e160428c84cf1ab6432c2e68209004914665e78b2089a32ab44a7414997f60d1c32c871f2aea20943ee863311be161442981490d6e3f445fd82df0cb21c7caba88c9127e24c45e3895713ba3e94257c71f2aea31dc2678d5b1a1217342ea88210b6a3f8c03085a1246a08d4291813701cd05265938aad16c6253c2678d5b038a1734116889907e60fe420c902881b71d6c2ac882081572094153953d087a0d1c16595bf2b5e309c52340a98f62022c05480ab0292036c47088e508b61bb20a4d54f270a38340a48ab514ea28b45aa8ba516ee20443ac8d3f054237d46a4907f033e54a4686823506e22f94227c5bb113505260a48cc5089e13d47208c7713b632ec83f8c1c889f39bc5bc41499cde2d5a06dc0ab0152022c3d880db2b021ec404584af02920fa47068633089e2ad453a8a2d16aa2e945c888110eb237f469f8ded0542352447095290986425c427884d046a25f44d782bd0a561fca227c7b1011612bc0a48e0d11c22394662884710a62ae453c8a3116ae2e4c1508519212d0a8640e875903df0bb446740dbab02052470680db16aa2e945b388111a0505269e988e081b723844238a7b029102ae05580db165e02a46d740db83de02ac06d80a901162384472884508aa0a840c1836b137a3c5c8808ee324ce4db422781dd151618bc2ef42a19a9e4b7451188291d6e1504933910283df07bc055c0a901160a84ad2808b05422e8405487b12b522d4c06d84d1171e239422a88e1108a29c45588a290156113c3888fb9167d1c466a78f17143e275a268cb5317362ac451484af16ea13d47208cc51a0a41fc44a83ab983a1e22150c2a109a2036c3ee80a90f622384472831b07562854a7989e50e2229d45168ba916562ddc5c88e4b2146486c7b38d27202e160c8228cb3026617ea388d4f311ca1ec438f8d7b1ace523c662871f2aea31dc472809d1a5a475c5818b2321e639040e3871093cb53cc47088e50636279250ac3ab054202a426880db2b522854a6b8ef311ca115447088450fba1ec438f8d7b143a523c662871f2aea31dca7988e5013a34b48eb8b0321e6118c3884d2d964e3d3c5874a1da5e2179c08094a91d6e14e49c992a71e12242a50ad4f311c2239418d87b113cb279453a8a2d175228745c849e591c2239418d871f18ee55d4662948f24ce0b7c32c94f3013a2874ac788d087570a8405488e509a2036c04584af29ae523c6b188e511c221143ee87b10e3e31dcaba89db198a35ec4ec89e51e9e2c8c27a8e41075632ea4f2cdaf1605276633f85df0bce040475b870b272512be33f9527211e2852150c9d90542036c05495a90f6212bc5d4871f1af621fc47088e5108a11546a78a3b03060dac4de8f1722021044771926726da3ee40ee904108a521fe2a0951302f61a2c32a44af93b20a8426880db0152022cad487b111c22394422845510fe113c4f28fb91682238442288e508aa21fca798d4f06361c7c63b9575198a12bc8798d2c9f730d2c7dc85df0c5e0f64945849902a2179a696cb3d212e382c0e38e41167112be22a84af1616060c1b591f91c82440429c8109208201d24f2c8e1108a239422a887f1a9e3c5c69689e5143f1d042a08cc9143e55aa696c8e508aa3c5c470884510fe353c18d87b10e3e31dc04e84af0bbe18646964fb9904e37ee29c888d0ae134b68798d4f0bce0ef414586550a82554a43fd2671052566a257d57529e62c3c4f68a1d0a82440ca8942a181b656a404583631b7a0a84257926700e2209c29c91fd089e359c56191f9083651142b892f103fe3b6c43f880927e610144858a4493b3134406d80a90116276250ac67f2925276633f844f0bbe1854311891d13b22d024edc0a701422a9427a852093b32b3caab8b38889f113c84791031d6d12be6de84ae89a302a45ad84d1163e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c6fd8dbd0fb537ee02482a39bf601d2011c02511fa242459b8d7b1d92009442d87db004618c474892cb1e1206cc7a788071ec60d941514f6383660b54049836705453d3e0d988a105453c2676492cb0cb2216c6c386a3113a22843a18539238e20245098e5f05aa19240498ef701a603546a994cb16e93a461b18e9103660a8a748cec910b6361c35187430a7220241688e911b0e1d043a1889d2286284c35286dd236a005caaa40239d920f4c01192cb1e1206c40d981ad073e0924152816302b218a4790c11f00853c2676492cb07a6216c6c386a308a222843a18539072e4f244048f091545008e1b18023036206cc9e4402386c60f4c764865910b6361c351889d0e861d0429c88091e42350c1cb80d501e20ff46a98e5f00453c861528e911426397c36e910f0c52380a78bd06915d53c2607880929ddf1b745494e9191e249ec32b4d7b920e00926b7d4a90bcd345619382210509340e0c18094986322642e74b4d8a724a1a50ec0fd216d27fe25f875e9393298cad34935919e0dc4748487fa49a499a33ec065139219f2341c3bd1a291346169822a811706a40d58398804b00944898b4c804b1344352808b004a2e8c5d5871f176a2a1451e8ac50f6218cc5db95a916ba24d45cc8d7b169a3bbc5b7887f166637f43418b1b083e0d4c8798d491136425c4b0897d13fe2dfc6188e4120fe16ec0e08be5042252fa4ffcb1b0c661b5436c92d1060e4e941a9841f18960df411a90c1017253f4a7f94728d070d2c5d1871f079a35bc6b392eb0bce1b5436c805102023c243418ef10eb2233c11684190552290c48546838bce040475b868290ff2ed45d18bab0e3e2edc5ae8b991dde2dbc3528a85147a2b146818b1b10fe2dfc6188d0520fe16ec879949c90ff0fa45ae8ba3176e1c7c5cc8d3f0d4a28f456286330daa1b64968830708ce21fc7788bb126f643cc3ac84c3212e08d44be89af143921fe43f885f1e2e353c4ff4d038e3e0f346b7836300b648bca468f150492340c5d84eef8cde133c6ad88d10baa08b420c80d506f24c4458d4da9817203a2341cd670bce523436c81010d05340ea8989fe91034c24a46479190923072341d513140627fa268cb4d1226022c0128ba317561c7c5db86831666340c6bd84d1163644646c1880f1de21964a4292a089a3022c0128ba317561c7c3d889352b5235ec6818683176e2d341e68d6f0bce359c08084d1245e2ec444084412541134644f87910ca22acc2684d6f879a1c7c32c868b24ce37d422094c31762544c95848819d6e2202681c0250d062ccc5db8b4d01162e8c5d5871f176a2dbc49a8b990cde360c4688d031635332e1e18ae486c31c7c44d835f06c254ac33c8d0d135e332c5f28ded232934b65b78d5f16fd340e20c87db079a340a50acf8f26022f9249ac91d16991a0e0128b4d01162eac3d88683163624d450a864f0a4a24745ae8ba3176e2ec44178ef107d21c7c51e8ac517324dec2668759046a52c475987f314f7212c78c4a1598122854664928b13fe287e41395ba926b00945db8b4d0116196450f8b6f24ce1a1c49a843110520b2c1538c27282229ec4ff82472872105250fc659004a1a0c5db808b17562e8c3d8871f2a562c6c5428a3d158a43cc5ee8b5c8d0700945db8b4d01162e8c1b1842f0d06287c50a8ef117462eac38f87b10fb60f349218396943f2eac38f87b10cb21a2c9338d7b1bea2ec443f8eb7059629ec20a4683969a10bc1b783e9004a2edc0458ba317561c7c51e8ac50f622dbc3418a151de22ec4a9587591bea3524176867922c91a0e0128b6f169a10bc5db808b0d062e647648a1e9a072d746d48d5a943f009432c808b17461ec46fa8bb117561c7ca95836f16ba38b440e89c507d228f45629165031a3adc153818d00ea1584add8a1e8d0719645db86831269332e26485c511360d841af8be4969b00945a44a8b86d24fda53dc64b030652d44ff4a1f999627fa440c64f0a72194466480492726220440085e7291a1ea49d489fe943b0af43f787f3109214aa50acc09199227fc16983691cd610540eb817b1d6e280a49acef111991a0e3428eef1d6e1a0c16582a710ba217c61392d113fe0604388c36908291a0e16582a71f82309c4ff451986521042268cebb0c2512be00d8f6284ef3adc42f8f2081573e5444d40a99ade0dac451402581523dec01280a901561a94489902e8157009405495a901161ec405582772a9a1ec41f48b9d16a64ddc5cd8ab11c1a18cc4938cb51cde45d418b858109de2ee44bf89b10c9e348c29290ff05ca1fb213bc0a929f200943d8808b0152383431984af09a2211c4898e6f153209da268c0252a7202a2257d06d015102ae70682870c6619643468bfb0d061a2416f87112a9a2324143863329f255d405594f31cde23946628b5717262da459684af208d02ae63b9575015624d42678d5b2196173428c88992aea31dc5c98b2d09a21ad435b836f200d1c4670683e90e222ac45cd937716a62e745c788e327221e1473786b5062e13bc5dc89e592fe26c44dfd0ff1a451c464f28c772aea1c44a798e6f16ae2e4c5b48f8d099e356c5ee85d5045a26fc58a49e5956a29d45168b55174a2d9c6a084cf1ab62f742ea822d162626fe06a940e8e2331dcaba80ab0e2224d65b48aa10a311c46aba8c77099e356c86585d50b9a) (ReplayFast.packedGroup 6 0x8c70687b129e63c345a08f1914522d4c5ba8ca709ea41fc720884907553c663d88b4700920fa47d28f190cb214942b886551f5255627dccc1b0f113ea63ed8d49083255ec5494f0da9e638345ce8ba5175e2c5453c8a3117262d5c5bc84f521e641fc68287890b765272777cc091d924c120a5c0251d0e21f447e88850092223c48380231c1a1ec43ed8eef1f720dbc0a593431fe22d0c8148fa92842506c8168f0d172d40b66f68d491bb234fc01684cf033e0bb45b38aa1127a13d44b990430f1140a65cd8b5316ca2dd427a85af0a22401e3c483a911353fc660888ad1cbe1944327847108162fa4298901c829700946b38c09182222b472f86510c9e11c42048ab319de2fa4451860b024a27040a6814b043e08941544fd3a92e2eba7dcc02511fa1ec47438eef07d2008c706864f0a4a2d0c59f8f19960a3e945a3882f168237b46a488111856376463b8557084e1fcc425823515323c627d4cdf516da2d6c26794469f4b37d45a34f999bea2cfa7cac84510d22a5c00c801700364b1c4f78f0313ad34eea3b801b1a753e3636b81db03ae33bc32b4e878046009447e89071ec6009447e8b47004a3a1c36b8023110a012448383fb0cb2359c7bdd55d092d3a1e011802511fa241c7438f639d762d1a786cba916da16bc6318ba11a822b045408a3916b63f4ca5084f5194e133c40a86b30f120c64a758bec9d770fec9a29497166e491459e4e879dde3a1c01288850092241c4ec86510c9e179c2ef8ebb01fe33bc3174eef8cb2008c0128e9191fa51f2743c02511fa221402489070046391c72c8b4707f650c49a2955b089939665a383fb0bce035424b8efd1196556ca684cef915a33ba723c65928f9008e4428022898b00642624dfb8db63bba68cc4711a9e024a24bcb1d089b50cc4674023804a24240114361802e478c819902d13ae0ca620f8fa8854b0d843284023854a0124011802510b623f44468329089a1f6c24b86db0dba23c45018dfb117654ec54980931a3201d407b85e69a33223c68c82c51d0d37ee36e86db24ce191ca698d42892f0ca444682a50092009442d8dfb19921944a9d84969bf7009447e8b4700460ca46bdc6592869346616292a8892f52941b0d3bb0bcd0ca601282a510b60ca436d86dd11e20d849b488bb1e190d8693386490596391a194c85b2b4e4784165880923be14fc99d42a5804a24246fd8023004a1ec431988fd120e2cd415283290d4a1b5c4758b39280a125c68c943528624d14a1988cf103a0d8459b4d19975235b45b648bb8e82150445d432990b6284c44e889f115a267c4028b390a7215041948651294a53bc68c43298a8214e432c864b0d4606c40d683290212034c0f08d1994062912194d435175214445b642a5804600944838dfb11fa2234024885b11da23c4748953b19920a946bd8a02854b009447880230fb637ec47e8907111e23b47488cc9111a0124a9d8455089a3dec68c8a4501360ca42858651278a3bf472c81791d7601d41008c6b060a2ce431482a502b6301c5674e9188aa216c7648e91211a29148e391b90a72192c4038075114206c40698109278a3bf41d74dfb804a242401288fd0046009442d89071ec63e346a78f951bf605ec72382d125461b6c36e9369003629127cac85b1a9e2f8466682d11f2a1b6c36e8d429f2b216c6a782a7137a29127c6c90708e211cc47688f114060a9c7c6936d14893e365f08a4506d6228c6d5c1831b56309a7b1c85b0596201c404853f070e11c499d4f4f98922d9a748c743100e089c4514e47900e228420b4d4380364f1a68cccc9142629149d58e46870f22746f88a1280472214012802300921f6c4ec8909070d27660379346870f0124012838700e61a1c6fd438790b601d46de89d9070e359c36b9392870f0d1c1298dbd10b63f0447e8659070e106417b8be317ee202452288a10c8e192c07c80d323be350c08484552536234468c8b30870f094c7e08305058a0a147488387073a0d9c8278efa870f03fc07c8051148a0aa41c38eda9d23227444f8805073a1504a4d4023910a008a151c01700360a8a6e4c89f0731348644f80fb27910a8e9638a97148e35b44f74023804a2424011802510b63a44151807100de4b2c69088071b923c2652280f529ea29141b3865101a61a9436b810916723ef42fd90b116cd372650186dd1af752943284d219d220a8c03792cb0046009442d88a10e862f543ed8a4501ea05e4328865501a61b7436b8803002e0d04478833305363d8c09442a38046012415187b1004a23f46bd8f091d22008c42d863305be3f047a7871d113a1d043ed8bd5148a094c1a384b90c6237247c68a130d4a1b7400b82c506660c14132929b27d61064a2a93ed11a2506c1b083591a413e3652282df0c663dec00b830728da106459b929b27da50649eb94212836276caba84f50a22329c6b683610f1207242c28ae3172e09c47f84f4f90b63f047a74f7b8dba4eaa784ce910046009447e87db1e12361c03a8451114214e4a5493c89e13216c7e08253068e3d8c4cf8807100a532417b85411e12439a7b1c3d30e824bec07895409e9f267c403880529920bdc17a8541148a3c26ac680170dba19421b0c5af21564d149eb866f28622ab41b04e918046009442d83631d2201c4037817b2b16407450b847327e60b4c9b6904e9d23)) (q (ReplayFast.packedGroup 6 0x311a45ac2190089128e01187d3116a22fc48c912f167e128c5918b21163e453459344a398da128c6d74c6d8fb21c7c6368af529462dca636c7b1196e34fc851921b1c9631b4746cce715e131b638f95752b0e467c27a84f3154a2fb2228c8a90dce3a3455986570c9e069c7648eb708a2097463691eea25f44bc3074bdd98461c7ca958bdca2a322a41e886e71d1a2acc32b864f034e3b2475b825d259647bc02380c925f53a3645486e71d1a26849e68a6721621944a7185391d921a8c0d98ed485c3008c48c8b47110a01240118919117e1f4c17085df0cb20fea170c0230fa62cdc3d882e0a29b1ac46b642e1966a2cfc1708b42a293007c09246f38cfe31e4310956d0de6178a655c45b1641186e454861b195644be3058ab3216144362738b1aa1eb4ddc5d150e796d2211c5b750cd87722c5a858c64f244a195a836c841049e1de2834c2590ef1413e2c88544a0832c849c585ce9fe349cc59c4fdb81324f7a7e7c099003e14ec0c286569f1b069403a4f098aae561261ac87118693bbe2ca92369b0f1ca439589251b6240dc2fa4c01a96e53bc0494bbd879a43d247ac68b24ce20b47d882f5100d23be29f8a628a232fdc17b8450871f07440ed8160870f0f34124839e854f0f34a1442a38a723002011c0252a5e008c012851111fa0a9c35286db0dba1b5c477838f10460e1cadb82a291df00943ea946111ea0e3a38ccecd0bce03f4317438f804a23f4a30888511e223bc1c742a7804614445de80250faa1ec41538719004a51844428909071e1cdc39c88ef1d0e11c454947198f62009401187d50a222ef41538bbd004a2214483838f0e6e1ce438c8eef01290a9e39a885b10464784153880711ee0b4c6c38e87258e005c54b89c3006e27bc4e9899d148e13d413783c10b5e452468281c9233e1e2c44b872b221a3ab42c289489d0f11cc4de80909b0f22b46088be8977b009447e80251bae2ef4a30838f11de361c9f14dd7907232fc0bd94069b0f00945de87370e721c649b28094977b1cd442d8823100e0b2cad348f78e6a267a288c02511fa144247ac6cb0dae1cd442d8823100e29dc47a4511804a144401186d70d4a1f54a3087b1110a242443e88f7168e2ef45a18b3516722d043939414977b008c01294610faa144444289090d961b5c5de8d671a7219643bc88d1114210649414bbd9e5650d424b8efd0cb2232c53fce8b160923de36586d70dba1b6c39a8807100a52dc2a0864711ea291400b82c51b0e3c2453f48f59ace29fa288c02511fa1442379c1cd2775144601288f5142622b401187d50f62241c48485111d0e2d1c59a8b3907563e343799337289a2cf45a088cd11a200b427a855905e22d0c39389452aea1e24a0a884b1892375c81b46f3967223dca1883592abe1bcc5a048f7913e2d0446888f7083203545de8d531e9d3e36012890900461f5447a8a131d0e2d1c483889d28c24104794943118262c12743c02511ea284c4848b47004a008c3ea9461115a241c44e88850ef234e47948efd045a242482086590bce03541bf8b049a7309649338d668a23008ca30802511ea284c44e88850ef221f448488ad113e201c402936f15460bd410d85411b0e024ca7a934701ea034c0848b3516722d042888b368de73a1c3798f4e91ef0dbc46888f708320edc6e44bf98ac2195a47bc8cd11a20bc469c83ab17f23e345b388f7165645542ac8359075e301c49e89551f9d3e365fc88cd11a20bc474388170e4e3d3c8aa927306b245927a7cb2118923c8a743ce8715f6225c6014d39a3620f045784cefa066107c8f14ce190b6208c7ef48f5804a24245a38025004651843ea8885120e242443e8ff11fbe23b422a8fdb11ea3e3404d830719c250c4aaf8359075a4e343378f4e99c31ec459a8b3d1682234446682f11686205c393957519c210643278d3919de228c084834f2abe0eba7c6c8f5004a24249d5847491eb11547f887b1004a008ca3087d5110a241c484887d1fbe3f6c59a88ed0cb22cf45a088d1119a0bc45a188170e4e55d47c6809b060e23d4670cb39075613d46538ce1282a1e2442486b3209e312247ac41908aa34e4451834f06ce23d4aaf83af0cae04246774d3991421cdc39c87630972291469c839c9f1b1ec401180251fe21c9caba8909166a1f547c68b39075613d46538ce10f12212c4248475189206dc827d15517d93e360128f8d08e93f6e012890720821964a188fdb161219bc5874fdb9fb633427f8c02512122d1c01194612052499c32c88851fe2410412c8d9f28d94106012902d921250d27f8c02500465184814888510fa3f7c4848ff0a05319442f381d727753fc6442865924ce50d4468825908321de4954873905b93f7e39a939f100e2a8c3bc4387910a0b44434847121b20e1c4044de58a7e3e946f28bd4939314fc4e44023804a24240114fa98b761acc60d4fa59d6e267a011c0231689397e4568e5e8047009448480229d0f2da45bc8fdf16592a1e1e0826f06b22a1a1d5cab513b62a720a5c0190036275a011ce870046383401287b10c6623f4483814b0d4a23c41d5836329e62d0c7868b469e33205452b4f0d967e2f266fa8ded1a9220446ec802d0aae10640cf82ed081e343415a89af0fde45c43f9488d8c922f221d5c025029623c436b86dd0db61a9447e8885111e21f444689071d0e) (q (ReplayFast.packedGroup 6 0x23ec1b187350fa623dca22882321b21dd4128825926fa562c8f5807527b611f475f809101ea36ea9bec5392117136c2b591f91489302e1b191eb23da0e6412c80fb00e923ee1b1843b11f6500460588d50d1a1a3c5fd937d211647b40c18c271182326c161943b0ef5302e21d8637189e20fc420817b203a326c87e82cd181611f2a00c73510564df496ec77900921dd2713ce2716713f9e32584129c4f2d04a0a88b327c24b744868e271fce240c5cc4fe7908a1f4c4238fe71726208c47b877521b2201440384af05ea0604a00931f06d6500c75f81dd2a01389ea0a92dd121a2cdc5a389030e8e2d244238e271686515639a8cdea5bb2cf468d92dca8a7440416b542b89ee50aaa26c1171241511e5ab87bd15f551163e98a5a9d0f079c37d4d1988e63a1a50bcd1906d6060c50b4e87830222f404b86dd1d0e50ce2a083389a3321cc1688d190e8250a62a0880ca82b2c1459c8b37282a2cfaa13c53f10ba3b6c61b8094a82b50545a0542186d63afc8808e4501a5506647288e108aa21146a754158b5e189aa08c53f2b6a3e92a02cb6f17322edc778923ea807025c0c086510cae15845f08ec90d4610540d88dbb2802151401082d6a80315041698090a7ef0464a7353e1a7c24fdc5da8b2f269e36ba9fbc90927ed337e3378cdf22a54fde9f08b4494b71cd452d53e192324f8458e53f39136367c60b53e18b2a240c3528daf16914cd699a88cca7bf244c71553d9802e006c00c89eea79b1cd4411939ea78f0d2c9ddc05105654ebe07285ce926b00ac49a4d87912a361a765c84f1d952f7e3dc8bde831700740c552bd8f8a4af299fc6ef02614b1645792c4a497110c9254f038f6a3c0a977c3d325dd4aae2d892aa9c0f0d5c70352a580ce4a92997c3af0232045c997503f9e7e40fa2d1cf3f0b45470e79f91c29ea321347a8527fa67e177a543c7bb150d36ee0c18dba9c8746ec721418ba4fe062a628c0a518a14eae1b193d885b30da416c5327915a4c9a111c73f04454b1674d92c4a4ab09bc92a524b80de492a9d4c7b31b3545863de9160a1fb0d8c87e48f58e6a23d26f2c6db1bc94e4ea438f28a70b01cca08479780e61e5a9bdc5dd2a854bde01092f6a6171c9c9854e078b6a381a50ec623143909de03782769a3321cc68c4ddd8e5637729b7c17b29e94da61a994bea11b4234664536383be4d8a952c303254933664558cd8a61f22749875105915644126d2c3c71b493c063a18f00a0db1ce4836454b8a9654829b2c36f27894d1e2c993aea56b0d9495a518f8136463a8b7c54b22dd47c62ee91f09a4b1ccc6925343839a543a883c363220d472e0e691caa34f12cc8d340678606019a7f0c82b1fc14cee4258273272123de41188f6a66702d4a7e51c78e6a20ac3b991c70ee9165648685949cf339e45af4595922e1652988c7270f7a35d2980cb1d16924b2e22d93e4a44b183c39a882311461dd4067821d259d165648c8594867f47a412b82b3055e0cfc1424595963a2d0417085952596489496e948916854b764818b48a5972464958cb37168e2cf4950c66f286949ee70b82b09a7b16ec69e51e984a247a292dd19f1591493612b83d523d2490e15982af06820a1291bc8390ee548ce116839ea44b1cd441187730eea4fec12c825123dd478e3b9877527f6095412591eea3c34fec3b951df84a230ea8e3d3fb2373536c551880a813f027c5a151b19fb623e28cac7370ee5080e0da81d1040545c6451821d0ee9165648b8594a2c70eec56745959206165278bc45b1e2d165648c8b3d0b2a231469d515185fe01d28a6c66f166d44e606481a30209165648c8b41167a34ec4548595225d42c67ae8b008b2b34ec7648919249e196446190b116422cc45948b1f24b638b4596880f286e4b2c45486e7139e0d9c1cc88a329c61bcc2ca50b192322d2448c8b3f12322d1c48c90b11f89305e1a78899182e0e62858ca111532296459a87b5227236ba7e2c919166d34ee48c8d3a9ae72cd47e28ace9a772c745a4845b19722ce2696c2eb165532de22181b11b9131b63de8af69343007c827865685c3008c48682e0925b14342cc48c5915219443278ab3279922fe19682848b2b1d0c85889a109721654a6a46f39566268230dc091012a024c69d44a3a9b22e8a228c4cf16b90f4617d82fd0739052e00b814a85c3008c48183d117560b8437988bf29590b861e8802312060b8459580230fb2245c17542e18046245c1e88ba905c2008c3ec87d3094622a48a8845089472d9c0118b5517221f4c5cd84cf22a62dda1e8c02312061f643e987b109462d741e888bf16fe13d46ce43d180461f4c170890309462e8c38f8b3316ba1ec44628d630c363f2c1e88f3d16350f467e58b6f17461c7c1e88b48918b008c3e9890309462e8c5db8b330fb22c044628b1b06a6107c1dc8d72918b008c48184a31692008c170890309462dbc5db8b990cde2d743e98ba3099e1f648a88d2c8947008c2518b31118a1bcc45f8b7d19ce2e5a462c023122e128c01187d317421c7c59889030fb20bac4968b4688a344bc4628450925b008c3e982e10fb24544ab944a38046240c25186f3117e24b43ec87d3163a014c175831116722bac22d8acf06b20efc603431181fe0f5c3128310925b246401148bf9152185c89744a38046245c25143d187a24a9c4968397045a) (ReplayFast.packedGroup 6 0x2fa605488a70f9a24344de8be9291a3a846418e8186d24d5a641c91919052fa648689bd01521f344538a33294e026c43191350f4a140c04a83691a9e09e41108e81082e05ec48c84190f9a4f8471c8cbf17d128ce39e873f0e662a6c5198a47147649144eb54a7923202a43e688a7190600841b48cfb00320604a42c417044214243d54c83921a26f405487cd114e320c02294851c2e12dc19c865710ca05ec3d386a3064215bc2b38892808b011402387aaa90b193c328818128ee12dc0234c83937a521442c8eb719ea05ec6414e17921a3b2405487cd114e1eac3d288651c2e0b5c0c0949d17c2104a5e5c503179552761b18c2ca9372da45c9923916f1524e00d801919d1523639e873f19d13f1e7e38b56a90f0d445885485937a468c8c3801b0032011c96cd2d929d1520e3d3827d0442529c9364fe78d1a4a1c5fd868f10620b2c7f34c21914654f4610883311b551de3d58e170f4951d62c8858d0f4951b632b8183081233ac451452f8a5e01cc34092a2a8cf0be4613545d8e4e1fbaa1dc11d184e0da404954338e6e1ce40494ceb8e6e1ce404a4cc186d63302054c917015131b66758c6d16a550365ba8b531736528c57b4c6d98da2e6a9f9c89f113a0b4472453e1869a0bcc17e840ea7b7476432853ad98120b3416192ad01254df639a82cb105a202a9aed2370ee649e62b180749a1f0d4468751a3a1ce06044de88bd0121439e04b80992865395e1ee8e568153240c0544f17a2720e72739c32f1019398e8738b669c5f28c453c8ab917d935ce5148a7115622fb2674c0470086184a054c91901512f7658c835116322b8c315c3bb1af1165657583bf1e2d02a605493cf0b2914663ec8e6280d71ce4035411d8a321052054cb49023a02a2300cb9115ea1ef4a33411d823a180445483631ce641cc76d862b0daa1b6459b8b41166a2cfc5228a931c5a49e4168880f184e468c404460196921804054c0a916822cd45758b43108e4c42379cacf15d62cfc582803186a200c2300c90d023a39cc0548601167a2cdc3378b411422296454c8b3515d62cfc5828ce917b918065b68ba116b6133c9ae410590222c52054c7d9121a1bcc08e88a91ae60d8c63d83d51cc618040548e2f04a609249f98071020a0e6420c8be9968e230646888cf1fa620449a2460180a20d8c3738edb248618ac36a86d90c020d8c5228a930306034c16888c08c570d8c76d86e7114618aca13809301222fa2992c341056135ce3798d72a49b491459f4d73966e04743ec8e63121a2cf45a3866f167e35cc582507386d241ca73fc26124851bce5a48b41023a1f647318051249a04743798e7391521cd4a22882327f6436499286570caa55ac67c48c5966e19bc5a346f3a04a1a94486811d115223147648be126fa11544de8e7f1ce6228c30986f306d2011c32b84b102f64e6665f8772a6fb45d45a14e6387ba398a85dcf5d163939ce54f90bb024a228c04b81db1ce54db616b84129dd7195c7758650a6bf2d045758df716854c7612a8774a1170bfc131506f8c162acc327501d8606114a274c56d09d13f9e7f394689c4f136c3b94df18a7e195208ec919023923ee32b817b0d45047659c8b3711f6243408e8dab968e2cf459f955b247d287eaad8b46933f0d7449448c1872a105208ec8b327c2389c4608903023923061b1874305a64eb498e885d0032060420a8a1f23d5047671388b327c20d8c4cf889d273218ac77188b327c2389c1b188fb133e227408e93991b5649e4315818308fa005c9b691010822162c32c8067069a224c59b88c11f4a29ba6d5c62b03be41bc6f880d526bd18ae0c18dab2346195a08ec99f113a389c45993e106c636f49cc8183023a3b8c16886570a72407208ec8b327c2389c1b1890d133e22749cc818307aa047423e936d137a104432c86a5166e18ac97d8fa581aa354a315c39501a604247de411d91664f847138363133e22749cc818307aa1f64463811d0c55267e713890d11f622cc9f0836321163e949be88a311720d8c9d6899f0132060c08e93db01aa47b429c935fa87647e2845c8b327c2389c9d68363121a0f546de8fa50306267c04c811d21164f6c9af91ed01aa209c29c940d287719646a98b36933f060c23e801726da1044033899ea117060c1b18099023a4f6c1ca8c271d7e422a9edc18301a63bdc6dd411d81e204740694fa591664f8471393ad148a52ac7d253ad90be0b4498e4fa58a82389c45993e106c63e9404c841b06721a9475f91eb0ad6299c27585f49f4b006c23e8fa500e2562a9cccedb284e024c0488a92a6fb375412e82ff184d468e29c91eaa117060c1b192a3137a195c1fe8539234523ee48188fa9adb1cd41b1825109a123ee45993e11c4e23ec1b1937d0fa635b49ed908b0e724dd40c19399220220e412c8ec9086e4eb4a36936ca82b1cdc522539986c64c140c18ef727560e44069508b86c65004845802104a230f4038943f087205ec80e8d93059a11f404c85452731422ea00908b27e55006037825918794fce8f5807502f64eaa9edcd6d1c4e4df43e988b327c247a49ed908b113a18ac46353db86c647ac8f6839904b244e49d5508b906e422a6b6cb3711664f8471383d726fa23ec2d78d6d17562e645db8bb10cde1c9c9f94d6d967a2d043588d6d1669422e3b9855f21154df645993e11c4e)))) (q (q (ReplayFast.packedGroup 6 0xd842a08509157e0c9c442880686c31cec76e432190c20d8419083ff12122f0c45588f9236211d439e8c2888eb22ac47c847523620cb4284869c978722ac04c94f4942727b45e1809093db1cf439f80908ed73cac1be43618f8e0d82240c76b00910d8619083ff115623f4509888500921204814432186421f1c5e5432191fa120436e86db10c20d84936890912061b2c47e8cf511562b1c1ff85e10a121a74190951109c646b42b288928bc3014c00f873d28263b5ca548655096217840c293191ace0f8431781a102b10d8647e8361090319649ca43618f9e23f445586db0dba2b1c36583ff1206120470994d9002e38ac7718d6706c1120624089ed235a01224f6c8ab0db61b7456384810126240c36583ff13da49fa240c8fd0dba0ffc00f84811dc7012498491090309120648186cb07fe359c3e7890311fa24245a383fb092e232c240956299eb22ac43b827b0f4e30e6a6f869c979722ac36d86dd158e1ccc61c84dd284129fea608b2693db48442f343ff91560ffc39d886b142e17f44e492ff08e62a3a2fec8ab0db61b7454743ff915617f443087c713da2f8450988fd08e611ac72383fe916b1cf45e5801a87ff193c3288c09274605ec1ff840b116a1cfc52248b5a7462a3c67a858d0a624b5403a88b5255127b62fe87c711561b6c36e8ac713da196493386890c8e29fc7718017029638ac6fa89f29dc711c4a7d809294ff218439e936329b20b0c19e8885066601243cc84bc93db22ac36e86db158e1b2c2fe87cf0f8e218448188fd14fe14247718e13002e278c547814b2b2e38ac4f99423295620448998d6713d93b8e47e890301262424442836b030647e4024811d0a8a359c4a34a7f91fa1b2c2fe87cf0f8e2184455890326c65364484888f110a01246b3873d11460d3c771864d096e1ebc193934d0826543c20c8f2914fd3b8e39e84bd0caa1e642068332946748442ef45fd915617f46f0908f14661b6c36e8cfb18aa2184a3b926d1dae4174049818323f9378639984dd00d63b8c4514a3397c251fc8478a33067117f645585fd17c2218447c847324da28cca33864f18123782a33d26d24ce559ca335515975a2e7c6fa8bb2a8cf02540c186570b0e163434e827f068e224c1819466946722ac39e8a329bc322ac6f04ee386d601126f0d4750e7e2702478c1f11bc117f645589030db61b743658ee318722184936890911fa23c42fe9510aa2716b444955119ace179c2ef862f01e6024c39e8bd7269a287e50f8b3eaa1f2eb45cf881117654d365a28b3f16862c149a68aeaaa1b1efc3e08aecaa0739dc1bf45fda4ce1a1c32482c3067a16b42fe841298731b2c36e86db1156240c39992370eee5084a3b8d3904b6536461c950184f64b9aa10c6db0dba5082a7dc36b111953e61b1940f086e0bd420a54f591f2075c775865729df12dc76b54e78a121e928d8c8752361537e39e8508a4c7498c70154d98db61b7400d4e578c4a395a681c6db10e214fc4e486570e82340aa6ac01700360102931c2010352498a5e0c0f30bc921fe31291f701fe0f5c43f862507ae2f0402488c6a9a7423c404908f155e2032a68cb4116722cd4a518aeaa9572abc024548386ce30b28e2c86f238950862849476a82751d425b9476a80721bc4064fcf8cae193c0d38fcea6db060423986dd012e514c1b1865129563b249b6439192060e42563c0210032142443b8ac69dc71cfc1b48019274221dca414be188e24412519c8750a061e921c8c0a91466500c39e873f0e760e440c081df280917f603388928723246448b890d01521f34a01873b0e7e1cf44508a33114e52fc0c1948501362194771811d17c20e4434e8a4328410e4630385fd01a60e444634be1928e2f84a0954bf8e7e52ce39e8a4497f72fec5f0548588fa514aa10c3271981501604b809106d6514aa01c9191c2d33ee67d80189c2f28cc05488a70f9a532c70b802106d233ec00c86d90302077ca425239901e3eb270bc0a9114e28cc3e694cb1c2e21646ab84eb28061b3436c8b49166e2cf491c8b38a80730a4a59926c9c2f02a445387cd293a243451994bf012e1b340c09421008a385c25b841b1d922f8416b91309c2f02a451994bf0302077c48688a70f9a1b34a6586a50f4a385c42286551f46500c4709404a97f229c3e694cb185252fc022801700263302a5fc8a70f9a532c00f8917297d532e2c985970f4952fe37592db28ed50860ee81df2841514ea298416a96721bc168880d198215040234325864a0c843d353e196fe2c6c49d8ae49f8f133c6ddc23b15d928ce48b8a3299070b2c414880697d337647e34a33815224345f4873f0e7628cc0c18c0917f2195c764809b0a624f825fcc18317f230225f4c0a90f9a2fa44538c8319f636ec04c891908f936ee05488a70f9a320c1b4890d17d230a42348dbaa95b238c5a454ab97c219424a3c071128d529e3588b38990702a43e688a71906218ca3a87a50cae140c6814c83921a2fa405488a70f9a30a42348181190611546dd94170cae0dac04884b70f4a2114a0188e32809500e3e6887b0ee5320e48680a90f9a504405488a7185211a464153e18d460b5c0d98c269b5b0b1c20a4bf997f236b26ddc0a9293a500a641c181190530a6a3b8a4318521e9a641c0a9293a229c328865717c215842a086a3008a06c41b5811d1b75) (ReplayFast.packedGroup 6 0x216cad38a03190622749f188f894f709647d84a338e6a48da501c8710a7e30dc68149efa1061942475cb731e062e3a24bc909092d1b2ea7f83f6892f240c24b8b448bfb423c27188090aca23aa24bc497097e0c8436b86a516822cd43dc83ab1422113459c4497844a1b6c365885b0642240c01189ef11fa1b5c36e8d670bfa125a4f7c68b24ce1a1c3238eb70b5a202430dc2f31125125e2878a67168e125c4078a031526186c04948eb863e224a30dca330bcd17f650b8a92889b1ee427a8e4120fe341428d90a7017e046444a85791f710896483890912062d1448483210bfa113411282e111d61a2430d8b46889b242422648eb921223aa4e4c3451d8d23ae11286890cb250dc226c903044a1134456868724ce19642fe8321004627bc1fd8dd700d623ac674873709ba48da226c90913920c842fe844d05c2089430d89ee948b0d1c12982b28c371a1c933868b0cb20fec468940104b21ce439b84191b1a186a4f7c2250d122d1a4edc59b1ac127261128689089a513a4d0cb41128b1ee459a444d9212089422689030d121a1c93386590bfa0c84011947d1bae13744e08a4511d7060c5fc89a10cae161c44982f305fa309a226c903044a1a24933868b0cb217f41908023089a1154475947d1bae34e43bd48eb8642240c01185fd28fa375c91b877b0e6e364412a82f5184e1ce460f444d8642240c01185fd0c6626f4226889d113e48dc7068b4716822f2c1d58f0d16851d164f48856889b23e4422844d246e01aca0a444d889a2d047cc8b7916ae3c0c5ce444d97522df45ad8baf17962512112c5fd0642193c3288ab313de242411283211206008c47585fd0ca2193c4e4937b211e5264704855f0132161c2f1862f089a276c44e889f28021d1403a834d02f2224c3b891a4889b240c11289c90bfa193c8478e0911fa0c84011865102ca11344edcfdb2989113644e8efd168e2d044ed8b0716062c2c58a87b9293e11343f1894493b72eec58e844d1b42312a4e4c90311fa359c1908023044a272472c42258642240c01185fd0ca2193c0bd89db121208924edd08f2812558465f89c18e72093c3ba42258bfa193c4758651030205ec60483211206008c112935d19d62a4a112c90311fa359c2fe864f11d619440c0817b18120fa419080230a4a2f244ed845508122a4c29889c100ea081c16f8a7b068e091c476822497971ecc3dc8b52844b179c2ef88a3051608940a982ac94f72eec7068c6d281a2d1ca3e83ab1e122d0463b939d1a92204461587f3033e29ea5e4c8671821276e48188fd0bfa193c3288181274605ec6048321004618cc47c889d113e179c2ef828b02aa054c4ed85310b0e270403a82c718f2103c845935493b7383454b93d90032052c71587b913b62f244f94aaf989e01d446d82ff0ee923ae48483210bfa193c559865111d627be456906f0c26186454f48eb8642240c01188fd0bfa193c04d8e09012e19446b382a510d2026c238817b275a23e444f840f203a114c4a3833d2a2517f648483211206008c36586db0bfa1a1c2d692670d16196447e8dfb10d20cf44498cbf28f91e4607f839e8bfb240ca9789090642240c01185fd11fa1b5c365879113924dec98484dd09be1b7436d8a930d961b6c2d688eb101e32fc3b88179012627bc0d28365073927be24b8b4691d721a444988eb067a01d40bc943322e2024a4e4c5e70bbe52a431780fd01e64dd49ae47918bfa23f448186d70d961a9419089c9097e1e4459f8b43102249ac5a0479195821e424e4cd671ef62d1a2fec9032a5e23ac4848bcb1f464c248fc85fd09ba01ac52245fd8642240c01188fd0dae1a9431989c906c6228c2fe905d155e21a4238856511260d0463683ab1c1a50343c88bc9178527260bd84bf0642240c01188fd0dae1b2c36e86db0d4a3044a798791139216b403a84e329b20cf4449880f168249ac59f49c9897e13644a389c913ae27cc4f787bf1bd92f2e190890300461b2c36b8bcb00d6179c2ef862f01fa03cc65f94150ee530464348f9502961ecc54b47919c1a2ea451c8b7d16b62ebc5d084f50f723904653907f0f2232ea5e5c6cb0dae240c6b38321004623f436e86db0bce177c31780fd02aa054c5a38c110b5a01d45e59277068e49ec63c4bcb982216b47068f95179631e61a382b30602224a608ce0d00e6251c4e48e7f179750345e1881126992f0e5d28b7916ae528c57d49c986d2006416693a1081d1d161e992568bfb1b7436d94d900321d12190c8ab06421b5c2fe92ff139242345e58bc30f8e33842eb922497970c842fe89090e761b5c47e92ff1392423443588ab28fe2f2c32c868b24ce3adc7e08ce91b8e50da5e5d02925fd2f0e97f873b11562f54328902903ae120461449c990d61cec36b8be11392304496245fd86421b5c45585fd0e6621843e38e5f1d422f0c61445fd8bfa19644848e908bfb17f419088611cbe1b5c327908f205117f61908861121223f436b88ab17c2304496285070c26182c30c8a9f0bc3391c328447597422c648998afe87ff05fc775432186420ffc33f86cb18f22f5466492ff03ae14245218abe87ff0c84435873b07fe22ac23a92ff211a37942848abf0f4a290c19687cf110a075c4039407059209fa23ac32110d61cec1ff88ab12061b6c36e85fd14ee24245eb83610bc250821b0c86b0e76)) (q (ReplayFast.packedGroup 6 0x2cdc2d78b3f142e2c72262c2a309ca027c25a88ab25fe423426285091aad23b677e8bbb0759131639d886b0f9e22142848807157e0c86110827e8547139404f84b5044a1314476832110e214fc61b8bd30cae3b240bd818300ea0a8c51148ed91da33047a190e708e630846eb42a38e820a8a262c4e5096a131461a889d11e62f5429f9397101930d627284b517aa14fc6f286571142060ca134bd5a7c613162728fcf113a227c2628871186a2f5403382a31fad13167e788fd096a1394112809f10b6468c715889f113a392416592a3098a0a8c3514fcf896a13947e0c85b11f133064388fc09843060445e8c2101221ffc6604c219fce3082476c89f2a7a23b494e4fc18a7e2f4ca9e88d505962022272c90909c93b1e1de8b0a9a6f1c8476c4cf7927a34344948d37022e438a67ac8ab19ed326639f8a6e89cb08942728c9916862cdc5a08727163a0d647f84c99967223f42728cf507d22d0459e8b4716861c9c3378a9914223fc41a888d1119a455476344e5844a23f464c8b39166e2d1c27287c70e663ee666f8b3c9933326459c4fb1967e3e663df8b349aa71efc5ad4c9991fa2d0c67a8c99115612d443088f908aa0fa459e8b47153219bc92288d11aa6233459f819b102e23ec93a826526ca4cf27cac2f505ad3c3612b83d3072d3b661a892729baf060423988f927b61a343284d379c162f9408b9192979b035480848778e7e09e489a4869899e174236ecb59099e2e7a1b0cb63179a2e3a04fc90312122d1425a836111fa1b744398909013e2ce472f8cf510d20b84191809b17924cd440793e9207a224a434c73b1bae22149cf46dd86c212d469b82e110d2089404f88fd10ee397c484809b08aa2cdc5a08b1d1a9a2d1c99a880f06b2510c59e8aeb0cde50d487d86dd286535361128f629a6f089404f88fd10ee21a472f832d121222b47b188fb8e66353243bc90916711b764568225097244bc318811f18d50d8604f847110d2242472f8b38813f0d8411288fd096a23ec17088770dba16bc4848b41168e2cf469b9455013d34de4848b1c90ef0d8447d88fd10ee24245a08b470b5e34dc3378b3f163a0d648a24d37964e2e3c50bc71f1a6d23ee1b0822511fa026c25a8a1708e221dc434802311f2227476c8f0d1f2a1dcc704856b11f53e5665f883702f64f6a786c09b0ca2193c0bd8ee39c124d7276cca1712122d0c4848b3d249a2d1a763c81724e921de11286dd92122cda36dcc3d04aa01d2359c6b322d10d8611288fd0bd6025c04d84b5115644145f0887708da0cb436e86db09ca026c1b08dd69d77087c13046dd803e1cf43d784b71da51b6e3999290896b1b7436d84b51cb324245494ac792262a4a36bc66f0b5e37f46a990231f7a42ac37c86fb0aea396227cc5af11361cac81193f71f7912d648486d7060e1a9425a88fd19ea2d045a38b3d0cde296459c8ac71bfa13e475d8d52896b12d476384eb0dae1a945638cf49d8f22ac36d86d706c2355a75dcfbd1cb21bea25ac909120612d272cc1bb025e34d225ac6d71672089435284b5166e16bc72c4e9197221ee45a84e59966a34145a04e1397962d546fdc7bf173533d61128b36896b1b5c25a87c711561ccc11286db0dba51dc27586a5166e2b1e8118b388de71f0457544b591fa089436b84b509cb3aec30d9572896b2cfc36b8b39044a1a9436b84e50db633d423888ab11fa1bcc36e8ac710d2384c6fd8c55096a51da709c2250d4a1b5c27286db19ea11c445588fd0de61b745638869110a01246fdc5af06c61a947de9023021213ac6fd818301a6035471085d09bf7125c04987af097a0c9c32684168de72dac50c8aa114c22d8c5af8b6916ca2d2c5778b6d0e42543440888cf0eb237f420c82ed046634fc83f8d93212e36cc0b28d3d2042045c1ae80c489cb089436b86dd0db633d42728225166e1b5c77e8b43167e1c847f844e588e22cdc1f086f300a618a47018201034206a40d592b309ca104267ac7cf19e913960678ed8896b12d42724dd7812e026c45592ff0e7630a26d0c13d1511307e60f86569ac32a448578a8c9a870ab4157834507c534e6a7b94069a07019c92e4ceb974232f45d44ce196fa2b8c58c83c91e0933261de83c3159531de12a82aa983f163425b8eea830b01c429a80910309300612891d49407155c2a886f88c372ebc3908ba0892f1cf439f8092864334647a14225920e089217ecc832b4d0a9658f8b291e062c8a112c497044a0c84481885b0046280c30d82fd054a1cd441188f714b650047578775100e4fc4a038c0115450bf604c8cc90d16499c3438eb71f8216b444982f305fa0bec5f18d8d01210a9630d8a03044a216c24b82a50d16499c75b8c1f1f82026c29f8fcf012a202477d80f918db2a8ca05461b844a216c19089030046280c63b849718da026467088f9113a332434592670d0e3adc2d6861b100d3326664864f0ca214e40ba8eb729493386112885b0642240c0118a0318ee31b424b88fd08de075c3288659286d31de39a882311ee15a43ba880711262a8c1a08a5e98db30441128a03183e2f5432c902c983f280c19089030046089424b885b054a1a2c9338eb71f82307c4848d42983f089442d8497183e23e444e94c8854b3324a3f82a4983f4234191947f20521a2c3438eb72a25304647e8bc992122d1a501c225092e) (q (ReplayFast.packedGroup 6 0x8439e8ed70f4e12c428189d91a761b946168363287934ee04b827e93db391453990a50c2e1f344538d3b29de125ca3a94e6892f1cfc4f68497012a49b269dd0a51206245c48c88451692185ca574c7b96e62df432f8b709813245c3e688a71232363463d8c090c2e4cdc3984c859aae14148d84c09921a24645a3891712322cf46c688a70f9a31ec604862512324532604c919122e243459e8c851a7619645a3865f1676302479b49eb8cb22b8c32f8ad7255a30244f54d3b9232245c59e89031a7532163e68919122e363448183d5121a2cf43528ef7168e2d243378b3700a23dac77986e306c630b439e8c851dbd363648b8919121a36345a38b3d013e47526c6c90d12322d1c32c88c51b1a450c32f87cd114e246448b8b3b0bc6177c76280f9244a46c4ab8940926f5489639e92249d8b0d949ab4d8d9232245c462924d1d8a2cf45a48d8d0c2e2ce43588ef31e6f0d8c616935729653b1646286170f9a229c48b8659121a391476280210e7a44b425885e7071a228a762c65924ca1cec39f825d00e6138c2f380f914763b7c79b8ec4a4cb3d6c914821905f60c0471c912ca49b231430b8e450f9a229c461924d072a0e2417f8a6f193248a40108f5aa49b231472288c314e62464a5f87cd114e196446288c31c8a29cc926838b11454976a538b48a49b0e6c97d83650bce44b42588044a44b12c48965211968e475632f8b3a918b243446251a58b62301459a48c58f9a246472291a514a62314a3e91b18f9a229c6ab873b0dce520c02348c5923223148a151a5922e246459e8e45121a24645a38b3f166e2ce459a84cf22a5468e5b985af16c5464e5a48fcb96722cf48b88cb89eaf3f2c04f8e4f9c9e3d5c5af5171a6e62c728b7cf2328820eca778cef1176d45a65c18b8b10222e1a8aaced116e144be77085d11e3f2d6c2678ba09e231ae459c4e459c8a09443e691e90e6630f41b28021118650fc78881010bc53c463998c3a9c8b3c4472284b10e661f343b9880f121a44bc48c91431e3e2d1a8a1c91720293c7e91f8b369c8b1ccc3e688a717aa391478f4e4f9eae393a897c91712063c4439987cd2802246469284dd00ea1dcc766810113b212a430b88c30bce3c940338d311de544ae5a38665166d44169b98f229e3f1ccc8958bd49e231f3439988a729060112722c87b21f5080688c8b1c83cb4404722841083571b1c78841258356073410041039de61a9465481092175031e30b88a9018e178c2f2856b09c6007c2588f1f024a077430540c78c2e0794352929f1952031c970810309624f2a0f2c90d0c2e22a446383b707b603541458b49160a2d1c5678b3d06a20dfc1be82ed220a185c45488c707b62cd44868b471422296437d81e511ca11848e151058cb2197c8e88b3b211e1952853c6110c1607748534cc7998e4882869c65923a136b61b48daca15f530c03a50ab8c2e22a48698ca8998f02640ee8cc7253d429e91081250bc6007c34b84e2a11b22a42f292e1018e007c845cca92a3a18425e0c625178141be1328920a07b2eac816c26f124140a627784f318313a1e3308e86a03b127427d4e999d322e2c5cb865b16d931061a88c409fe3449c396881e9fcf43c41aa881f1fb71cbc44d4fcfa8ea1512739cab71ce53f060ee86e49f732dbc7e585d08dcb1b9404f86ea9eaf16c42d78b709ddf4a9c97680749da7007c0954e5f83b611fa6f2c3c906ae035c1bf4dd79bb208d441787211bea35247848371084e226c49e8f87206136ae11691b90e3a1d6a6a6c10107ae189493281629a67183c0908a229a630d8c1cc91ed02020c0403a4d19844e228469888070ac6203267acb2f22322c5a660c7331d513206132869c98ff3f2c3598b7e837b06f40dd83ae98d745bc15e87f2986b118c08c868288a32dbc2288ba28dbb1b745b54c27913a320c6ed4c2184b21dd25fdc16f29f92fe63e590fa97a7095461e4abf885e34cc7ca840e93e7205c40c893c91ef006c00b801913e5027e483809e8a771ccc97e44e5913a4b7204fc903013d12d625b8508830b005c7758ed3002e06142a242e1980e2ce204fc09f2a5d0a8e0c08eea844b20e4449409f896a0a8c170809f1212139204fc2e1044a23dc17082a317a60a8c11288fd05c22afc45684b528da01ac29d809e97ab1ccc7ab422585c20a8c456822510e214fc63f9143186e05ec0c1840b012a3adc5f1422585c20a8c1128bd388d62afe4338e5e844b23f46a6409f813e12d4112809518123b2416b930517f6309a272ceef1fb6397a170c2a3115a12d404f8a2305c223f47e081db1a324234272850b18d5139617084b5013e0a8c4568a2311fa346411292ff0e761154846846f03b607440eb860f0cae194431885390d4606c49f784e491db09e466c44e591da4dac1328cd885c30a8c25a809f115a288c11282e11902182c090863085c3089425a82a3013e22b45118abf11fa397c5e9890909ca2cdc43d82e11b5612e4663877297a70a8c25a809f115a288c67a8abf83b6075c60f8c6a9447005ca4944e5854622b404f84b5044a2fe447e8909292606049b680211dd5131629f873b186623bc76e8ab70f4d0a8e26284e5054624247ed9143113a379250bc16f04160fda262c90909ca285c47e82a31672131411284b505c22cdc39a8fb9168d285e11282a3098a2424479cb391682) (ReplayFast.packedGroup 6 0x21147568ca10d4a4b1c5e392c512c625fc54b81c122ea09c41fc8c3f05c60afa154d03306a2005c00c801b00823a6c4f191b5068a0f6420c837b06fa08b406a82a9091a05621a2c0190036005c51b91b5123a12bc48492d12066006400d8017008e270c01b8e9b068a11544718cb911ca328442292c70d4a1adc30692c506a20eb479d8619152e1dfc8908a46868b2424968891d095e40cc00d8019002e270c01b835113ea0d144e78cef1cfe2f3c22d8ce706fa02d451f434586da46d41ec801b0032005c02089e3081e35f416b834505ea0aa273fc01b0032005c4e78cef187d35f63ee80190036005c1b691b507b240cc8c489cd12124b4448e8aa70082103c7eb82cb0a9214e46be87351536009473f4d7d859612bc00d8019002e46c4ad388a30d4a1b946be9326a3630d444fa8eb31386267401b8a47277a48fc468880f084a201480b88451bf10db600b8019003640cc8c489cd123a12bc48492d11386267401b88a1069e227c1b693df1d6647244fa84612362288c96386b11a361b5c4228ecb148e0bf447b51cb9062236a8e4c89f0036006400b8cb911ca4b1c3528ce8a36346d425780190036005c02380371d361a9437288e111ca334c18d93bd232d462648e84af12124b4400d8019002e00dc31986ab191e1ba4470831b06a227d48c48a370d56197c75991979f9234d437d518986a227d464786ab11c20c6c42280190036005c4e1899d006e36d474392c7258a2a5c9ec90db1ed2382c68689131c561a8632f86a0a29b038c2e851298f9e465a7f4c01b0032005c02089e305620ab41db83cd07b208b481993b92369381e34985e28f5b006400d8017008e3a6c96385e30f5a4cb496785df1df22a5c35284df113e22b49688daf1cde273c47b8a9325162384472884508aa320c3d4841093a7006c00b801911ba22cc4588845008e278c34e87c70295031696380c50d822382062d2c7186a23dc1a890c3077a005c00c801b1386267401b80c507620eb408b8461178e2494397889b0bde2382062d2c7186a23dc1a890c311ba22cc45883bd113e005c00c801b1386267401b8fe9112a1cbc4e98bc7124a045c3418f5d08aa273ca298165018a381c06a80d7148e46d447086b90d6227342578623216d274e00c94d50036278c00b826b08c2274c49d91b515260f640dc4fe9a186226c2db8fe9178e118487185ef11d1430e2dc872d11353fa64d8889b1a4616ec10889249b9b22bc54b842f081e227400d8017108a211c47b8dcd26423f5a6e6cbd1085e061c8e580710346242c2a1940f1b9a375227ed2c71a3621143588e6911ba005c00c801b1386267401b804713c622cc458877d0d3a3fa4523937f236a359408983c31c7a22642dc85bb0762160c5e38931124a26b413384fd13a61bac3e5814a8dd71efc00c801b002e274c4f586eb2252270c4ce80371cd2430c3398675178e02245f589e7103a233c1768c451bb22152375d3a90dd544a642886eb8dd62a5a861ce690032006c00b89d313d6270c4ce80371bea23344688fc911ee0bc440d86eb152e4ea45e391c315262fac35286ab1d66428c4e69033139e1fd4ad349eb8f7e1bbc00b80190036291c9de84cf11a217342ea841901aa172411683792066430c1cf46eb802e006400d89c3133a00dc02389e322521bac4578ce927b21a947b388e511c237f4422869d23321f3c38e8a9b2b2e20446ec8d49109a44cc11c91d722c91bae46e86ef002e006c00c804713c64b1c3758d1b108a1a743e793d92b2e346c65c831b0d62232400b80190036270c4ce80371b5e39a44e78a9322860b7c879881d047240cc46788cd2aca0ba468389eaa2873d9c6fe9097202e414470551298f7e4f62882c6ef002e006400d89c3133a00dc52393bd11ca39a42308dfd247e23447e49328a14b0f5424b4ff18bca15ac70a4fe7aa062e8279bc62320153b7e5b7866f176d010e090811f19f6010a43fc8af0f4a4ba4a464607915e181c0ee947682c7185c1eb8d4d01fe21fc0af8163121e44a2762c89907920df2722c89f113a0f3492b4e21913e04048e44d8d80ce06cc3a0856b0966462403a4d3b89ba179c0338778990b1f046ec47f5879a1fd2604caa9013e2b1226ac5b11e8e23342e682f103361564686892f00ca255c4d289dd190a1354073837318123fc444d44d5801602dc26a4c858b6217342ac84cf0982207c60480e7016e02d444d87e5255530262e685591f9a3f9c5f24a739c2a179426f869e90ff22a43128d4d10fe4bac8fb856b0d3d28ee48c8ace93db302472287cd114e246446683fb101e355c39d8859236212dc4024881a20a2c7224bc919121a2d1c24b88811232302472283fa91031f344538c84892f240c48b849712322cf444089d992322ce224bc49712322cdc48c8903169224647228c09092e27647108b3e93b317342d88ef307222cea24bc91712322cf485286171206246492e849691031ac45a44497920624645a487cd1232429491d86171672014424b8a451de6276459d9267293a3cdc39d81831101125e48c8917214a240c91d8617092e2cec59c8f2513b316dc6b28ace892f42943e6890d1206302448b8e45123227b424b884513b21cf4616836322e252b24ecca7313b21cfc54d8a3b1bea275a4ecca73114e34ea24bca73114e276424b8d3b9d8a01124ecc617114e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x27340c287dd07820d647569280845f0dfc1bd819b05e2281a0d5ca030b99009654980170036006451b8e5925a20104acb8aa71e86006c00c8017004a52e44e74025891a006400d8017004a291c5538f430082565c3dd8e5925a2270c4ce80370356238c4728ca110a60f0413794430766100444b835d06b6378c80381c9093a36c449885cd13a2199437541ab9cb24b442f688e110a6006400d8017004a291c4e1899d03563ef41d384f883572a9c7a18e5925a20104acb87bb0bda331447088530036006400b89c3006e118c5e3826f078239bc47b8845091a26ac4ae8025148e2674963877f0f1244840d588991fc616cc1d884fb0236012c95e8293045e31420d5caa71e860104acb87bb0032006c00b8a4704de1e244ce8037113606ac6f1477f948e267401b871d112a225c395872919060ec449480b31dc2173c4e68659277a1b1c95145ed891a006400d8017004a291c5538f430082565c3dd8e5925a2270c4ce803711be072c84985ed078209bc2008d75009e160444b872912620ec449489d101663b842e786eb8cde1b122f6ce5908c24b42246ce5925a2006400d8017138600dc2f688e31942123442989cf1292392c48e84ae8bdb396496880412b2e2a9c7a187bb0036006400b89c3006e09bc23084630b022522246ce5925a2006c00c8017138600dc47188e522ea328442288530d4a23dc4a486c30d6e1afc96384af139a309c5114025954e3d0c02095970f763964968801b0032005c4e1899d006e0f041378581004a225c1a8835906ba0d6c6ba9033139e214cab291b5091a24a44a48463021e0eca246c025154e3d0c020959704de1eec44b8789035713bc9ec4025954e3d0c02095970f763964968826f0b020f04012801b0032005c4e1899d006e226ca2189f507621c7c395872908c2116c0a589cf091a2524494810b035646d4ab290328b03331442885810f1506ae96380412b2e2a9c7a18e5925a2006c00b80192886116c4e7845504de0f041d880471d36042c05991b506fa334c30c8419113e1eb49678411034e22340d586e8891b27d4a378ffb129100965538f430082565c3dd8895091a00942538d46891b22640209597154e3d0c05f946a804b009444f889d154e3d0c72c92d10082565c24688f711321df400d8019002e270c4ce80370bda238466288e5108a214c22a88b1078227d46d78949139e24a47248dcd056a377481945ed954e3d0c02095971cb24b44200c899112a1eec6ba88df2885009644a8aa71e860104acb87bb1cb24b4400d8019002e270c4ce8025258e3fec2dd85b908021b0c2f692928803396455380170032006c01292c70b7216ec7a192d10082565c7fd88951386267447293d90f7613d47208789038e3562012caa71e86396496880412b2e123447b877d0032006c00b80471386267401b8e9b1df2334c674861527b246d435284af0dd2012c1e588e111ca0094422885308aa40e48a182df1846052c7578735104601d440388a30eea4dbc16a84011b26096a246ce5925a20104acb8aa71e860db63dd8df6809f09bc1e087bb0f0e225c1d883ad038e1ca43c5909317be044c08b8db117ca013c83b43458f961ccc3d5433f8036006400b9033220e514c0c3806f087239f2020c04115250aa617982ac8083006c00c8017123a12bc48492d10552244c7158041139e10bc73089d7067e1a9435886ab068a4b1c4e688e3144652c4457877f11ed0cfe00d8019002e0aa402089cf1cc2275c1b79107085e0cfc48e84af12124b444898e2b079a239488284551e2a07fc48543458036006400b82a90082273c73089d7050e2474257890925a22a9c7a189131c561bac9ec4041954e2474257890925a2005c00d801905520f3402089e3179e116c6d78ce7108a323c35292c7139a4b140128c66867f24742578aa71e86242496880170036006415489131c560f34143804127b20db44e78bcf08b636bc6738345108a1bac64791c90d4a4b1c47b814b139a4b145de9461067d0db615493d9002e006c00c89131c5624742578aa71e863984ab289eb13ad0d165e78daf19ce211442386a5258e4b1454b42a9954e3d0c81983bd20662474257890925a2006c00c80171386267401b9189139a0d4415490dd068a273c1b68431086a4a2c20c8e2b0a920dec68788cf1d66291c40782ef1a1a123447b8ecb11c6238423086b51c15123693385392b4e1954352840511c22114404436d8036005c00c891d095e2424968903323120aa41a289cf139a011c4f1836d091a23dc894890925a2238c3bfc90925a2238422a8909154e0094968891d095e006c00c80170d4a1ac49638a23113e103c165834b2b4e3fa4523448da0660aa41b6801b002e006448e84af12124b448c48aa7068a273c4e6812d0082278c3ee88e311c2115435286b1258e288c44f88af081e009416b82f51a850db648492d10032006c00b804713c621141b688f7108e4aec54b436d923a12bc553890925a20d44756801b002e00648c48345139e273486e8047138601044ce803713c60db446f834b2252244c54b80251c5621441568e0b045a0dec212909727b10db64228c07258e0ebc08583ad21ba006c00c80171386267401b88e519421a949628a23152e22744c7927105fa291a1a2c35121ba006c00c8017138600dc5e78f5d08b636bc68b8ce71e46) (ReplayFast.packedGroup 6 0x1ccc6dc434d869a224a72cc36506ce024207ac0f5012121064208c209c93165c3724e3f86c60d9c8f784b3012138ae39a88231ebd3846a1d811d044e0dae1b580909c0f0f7491d4de380421cfc7ad4ddd8e6a41cc6448f6506d613740484ddb9bc23d926e6c13d027e02cc0754d7d90ba217c00b44c7924a131c5f54d6f86c61052671c86d19c5358e2c6880c9a8717d42fc86a71da133be2b585e499d303f40d985e282bf18941eb80ff02bd334e454850729964a7a646c415081e075c23e4c718dc2005a633c6ab167903de07b80908c574a2c208456d86a218aa0ffc73319e21dd42b691e68117022c0ff471185a61c4222ec85308ba238a154c7291ee5091e12382a9299921be00b827d059e21bc1994c358e7a1414613d3790d9e181e996860726f12f7e90092c2977b1dd43b9825909be01d2563c1010d2a178a55fc30104b92a6ea65947693d71f2c4f54a97a5b6141c00b842f08d205f46c94a9396a21aac5ae4a8fa37628a2523c89f072d28fe234840e85371e9414d87ae946f11a400b4a238c62183a503c1df1c2127ae399925693a709e4383c24901271f3c6384045812601141e689eb01fe0e5402887cf223d024e02283cd07320e5c07c82490e0e024604880928e0f0f34022839704920e6407c910b012a15b42b785630e7a12f42ef92db079a125c48e862e812b0f3478a92a7215d01161e688a1113e0d941b387cf008a1c1c489809509ba15b48848eef01fe0e3451140958f9e0f341a580950ade179c07f838d2775025648987cf0e0e370c88483cd1dde01d407f80511489024e04a8093002d1c1e4e9838d06ca227c08080ff01f21cec1e680451446281c3834a238ada1c1e03a80510e0d281e44f873b238a158c8df84bd0f42014415749d38e761f3c4f5889f238a49644e949eb879a0e6415380670ada179a4e9c2a710b246fa38cc8cd176d131679689cf0f9e2edc48f834b0aba274c40788231d6e20a4262889f115e1c6247bc26522511c665bf818d17462e645da8b5d0f7e39ec5c689d724ce23dc25f871891ef2b145428a3d0eae1d7c44a88970e4a1c8c11688cf119a1acca8b82ed0ce64e9467b44c5976e273c48f89d3104620a475b880f0f9e2e6442c873b17ae26743d282791cf62e344f588f7282213124f5cb991cf62e3400b89eb25b6352c8e949eb8a1212dc4e8926713af11449a949d3939e0d2c42c87cf11261cec7c988048abb216439d88271126157440249d182ea19524e7c91d169127364328863002d270e573826f1c61267639d90d691ef026ca4591bd29951f9639d8efe8f5b23845da477f820201d22f7cdaf0bde3d72385c35b06ba24a42948f308dd732347ae45ed803e4b82297c21904fd13f607f86231c0d12be06a8ee1166d127611a8009231a0dec0cd9026867f2d2404f8b3a82d71f9431e414ba4ce35ba062c03b007a2482023c8e106362392020c16b29f900de2b685de804b16dc31f401b8bbe178c2b687a880330d8c21d928f1ccd005e00b8e5925a1005e5538f43158e38ac0209597067e00dc47b849d27aa052c0628025152e1ccc00c801b002e011c3e392d8818b009454b8aa71e8622bc062449d806e23dc19f8ac71c56009454b80412b2e006400d8017008e278c422869d0f621f1c9d389d6891b19dc0c2c817119900de0128a970e7600dc42c8a8e806f00dc47086a511c611540c28a93004a2a5c00d8019002e227c45792c71a3646a4257852f139900de0128a970e760104acb8aa71e860cfc1e38ac71c56006400d8017008e270c4ce803713c6211434e94e923321ec49638c3506a23ab4246849d0e9643cc11d8e5306fe2fac686893d20422f1c4aa91270b0602ac71e80e8893b21140128a970e76006400d8017008e53a45538f4313c646644e9448d954e3d0c0209597078e0d4475692c7186a006c00c80171386267401b88df0b0a1a0c5e381170bde226c7f589d2867f06140128a970032006c00b833f11c6239442286a5258a4b1c358915d095e273424688f7184e2a6c547448d958e38ac19f88e5004a2a5c47188450d4a4b1496386c30032006c00b804713c61a743d8818507d20104acb89c3006e0c744c687c713ae35246fa8dd9033e08e4214433f95260614819842f0036441c5538f43158e38ac0128a970032005c22a8461091a211447086a5067e227445784fd0f26103c96384af235227342f688f705ae500424e45ed8596376a19fcac71c56123442288e10d4a11540c28025152e216442280170032006c1f48025152e0104acb80471386267447b833f225a1ec43e389d727b235246fa8dd90e4234fc0cf823922c90cfe47b8025152e006c00c80170e660cfc24ed4b113ad123600b90330032006c22a8a93030a10bc88383e9158e38ac0128a97008e270c4ce89e30d3a1ec42468a8f25f21c7454d873b13ae103c16b8d491bea0b7c0cf8f0922c912360128a970032006c00b804713c61a74819845508c22a4c0c2842f220e2a9c7a18ac71c5622bc27e8bd1081e4b1c257848d067e0b5c71f817b00e6012455f85450cfe177c385864e891b009454b80190036005c02389e30d3a441c81982cb091a2aac0c3916d00e2044c8bc91b4891b358cac541858036006400b89cf08b6006c00b8019139e2a9c7a18025152e0104acb89c3006e238c47288450d4a4b1496386b90d86)) (q (ReplayFast.packedGroup 6 0x4d548a142cd9192242477882cd26c739a49a6c91d25a10b369a692c7115e23243e787b1060e4b0c7a1933d123a4b4462692d924f637f433a90a3020a1aac468916908320b349abcb2d26ab204459442cd86c6364c20788a3059a1cf4083514394f24a02626c07b01021ad462688e12286213440e8b9ca69b4b0c48e91b0a67b206c40b8b9ca66f1b3c3698016a66b011c96c532983e60582993c9192ab94c864e68a430d394c6e408881b14f22ae451891d7165937ee5e58dfaa60b2474968865f0d5637f402386fb227e4b6297cc6d90daa005a97acb9b10222e92974c2eb24493f6e1ad8fda823f22bc996860b0242047c54d40438a0a141c4578042a5c3242477842b7856e348a96dc34b112546c696092d11bfa3d9c8d88fc925b54b469688b8ea3634b042ad94f311c219d496d884d196613c45188b9d0bf620743df892f208a25b409991b0a5b7011c472846325b34b5c5ce881d1c5d4b5e40c88111ae54b062f586b125ad287e9608a1f1e854b5e9a492d190222e4a967c811103a2ae48de8ba49ffb1b0c7fe52c796f220445ba52c596d220445b252c396ae20445a952c195fe287e50f83c125772464a874105820a2c42959cadf10222b6a956c359203533163558dae803b33140ea801c998b03340ea8186994b1c0c6524a2b8c2a141c3054553998a2144515414980c6156c2a984c71f4e0522955c4cf0f7e22543ad8d09047608f411a8f8f126634342ad85550baa148c071804c984b109461288cea55344fc0f552a38f96008a949cb03244a2cbc77e94cea52308d43ad528f877a0d444fa527f90a2318293dc351077a3a9e2138ea711a149b63e7834b112624747c952658c4617a289ec74f227949763738090a4ab086412d524d8e6e024291dd0ab0bc9040e30b88a90a32324448c90330205489648c8b1ca3f318944634781912e1e041d840ab846a02ac87851e79cb20e728efcc3d08863cb28edc7bf1dc9475633c91d381c2173a8e4c0d501a546fe33b8d5f0ab223328dec09d27522fb28dac7bf1bb146c689f81e8a2c71adc89f86fa89ab135477040ab912a226405544c79fd61d643ab8235098d457e39e873f29c545460e281cb27e9447e5ef89c101e5402e31185e3201603ca88ac89728dd385e2f58e168ed70dbc3b545fd90be17f2853c021244941f601090a69c1f05f4a0248c586ca383a3f2c8590fc9060e85288c481f321ac6b5409181f202420bbc177012105c60b8809082fb05f404840ef81de0242079c0f3012103c60788090820f060c04840d181a20242065c0cb0121033e06780908193032404840b18162024200fc01f020d061e00f8186824f007c093401d803a061a804caff257a2d6a7f2cae315fe4afc5ad4c29879a30a27bdc0d50ba13de61b58c889ec703547704f1b9e36182a782c8951ae90cce16883329b6f36dc0934e17a2be17dc682811315a1383e128822a9b8f371c76d80909be73b7c5cc417982f202426f1d1e901ea0e626cac5af19390dae1b4836a803306c471a868901f20bd400c4d7b912a23342e287569a9b4b5c97c46d7808e1b5a5e0c3c1009e49548cf8119112a225ca378ddf1d5a25221b3c197033e1bea0b1c04517f1057e07e868b0bc504ae07f83d70c4a014c6a68d9502be073c5e0816302560c441b384df221645441cd4bc182be0f5c3128d95039e2f04975812a8e2f19cc46643b986a21c7c1dc87b71ef1187e041808510a9047e08f92c082c70f5c30f91f702c61c5c6ca4cd39c2e334ca0f8c398a0a181a614c4430931284e0ef8c28937b2e447f28b988bdb01b4423891916810f6e4548617192101b6852806c82ff22846f9911e80db24647b18e0700da014430b83db118605fa23dc73d0c9e106c9a383fb939a1a720bfc7d1114e05fa1edc06d1ec6381c1328b050c2e40cc130cacf1e0a2ce20bfc2b1055e378c1a3826080db11ec036886510c605fa036c47b1ec61f44453806d07b6458c703890d168e218c4e689bd07f61eac2f68f5a87f7284c0ec83fb0cb230e2509c27914260ffe1ff865720fa4b82509c181142530e698485de82ff05fc00b447b8fa23d8c4de847b013609ec61c9114937b458c70387d1013e031c363867f201111ee7b187d1114e01b41ed890d22c6381c04f8b4708f6228439e911f02fe11f44de908f09c61a1c8fc9546937b179414581e51ef505fe88f873f1142027c03683db02fe0ffc35281df28a63bcc254447b8f4e1e9413c847b013214242f6cc550bd911ee04f80172636532ca3a8503012226f46bd847a942702641ff911f1c1e284a7b1c919121a245c7b143ff803e02641ff518991423fee1b28ffaa21f183c887815aa2c7229c8ed511f8e7a1cfc04851078a0a3b5a882c1af05fe0e5422550d7882a047416b50af865a0a0a438c87110e6005a853c73925e940ce8b18b04a04f1aac7374ffb86ce4b6c8964ff5a1ea53727bfc2691efd3fa63058611214e077491085e4995732ac5b748798132025c43c4fd78e7a504a7b9cafb15da4e0c57840d381a602427afcff5162132062758c80936b069c8d78411044e0b5a2a5c57d057a26144da80890d7e152a247c48f11253d0e57d881115ed3cce26e87789c7f0d9471f4f2d87a651e277cc16707e53b465858f330d62027c58d4e9b8a0a14ea73fc0210e72477a73ec4db00e9399e0ef86e49b73) (ReplayFast.packedGroup 6 0xb347068ef124fe123c5e588c9123a4b449618dfd1de20e941668e0d2aea33949b192ce87df123c5e588c9123a4b4496183ef10221b7c4848ef113ca37f423749e5891e2f2c464891d25a24b0c1f789091de2204436f82cd1c1a55d44598ce5101e1aac35b9169259e008c33a81e711a21c040cd859b13ca2114449834b1e86287c67649e58f0a145465646dfa5a2123c1668e0d119249fc279859f1de21e1404f85851dea1be21f7c8c9123a4b44961848f17964b841d2cb9d10322ac424782cd1c1a339499e927f26ee249c65a8e6f22ea39b418b84ef21de2ee485189e486cf0e9444d40bd8d4e197c46882f1017906ee36f8c70817b16dc2fb83670df63f4444d863f037602f468683ef25c91fa640c8e6f22ea43bc65a45318cd63ac2247c2cd25e911ee32c88d0816f4b0c46482cd1c1a33948b48f470cca16c4770889b0b9a066c05b8373099e039c5ce8ab112aa27ca16cc5b711350b364648081264e543a040c0812ab909ae4578a2a8103247496888c901022184778884504d606dc99e88c9059a45a45e788e111c64d5c35a845508c2313496c8eb3020902069a688c925c21bbc135880f1192237416691690102196416c853124da106a16cc09708d206046268651020a4be416c92c681032324166916911ba1bbc135808108f62344247841908d206046268411020a227c1b582d9220e4b1a23dc26b01320204464880f143e0d2c4498f930b5a159c20d42cd8d56197c6fe8fc908dd09ae16680170ae623244848ef104d645a499e9304859b27344078081123a4b4446489091de209ac8b483431126166c057426b9192203c040891d139a027c778826b26ae0b349638531069649b444988c9013e3bc429888af26ae116c4e688e50d4a123c1e192b310fe141c02180170b5a183c5eb827b0ace11ea247d35706b2116c968877d091d14c6464935706b2116c968877d143e123e8a79354859b23247788ce725a109ae04f880f010224741668467002e09ac4e6811525f2141c75086570d3a1cfc2c392db04fd0b3604f880f010224744e682cd020a0b6496388af220e04541b584112516123c7c985670ca90b6646483bd1de24b4499e92c11a3631f47348dfd008e031479f92d91d96160c5ce8e3d103a405a166c09f010224745e8811504d74b1c96188c923623bc208ac9cd115e441c083873f1d4233ea040c8c90efa4cf440787b10f9e3d0c50f82cd022a020404f80491de209ac16c87e915722e7467f8017116a15cc9b1891d25b2450c96892c124f64c6c9638105115e141c2984cff8fd22e7440e8a3115720b6446487b10f9e3d0c50f92c30102027c778826b022a22cc3be933d036e450c22d9357189a0414ab18351084e08ec96c90ef06fe1ad43608c5b21be035496892c723824b123f4c2d911921ec43e78f43143e020404f8ef104d6045499e88110fd206dc67f92d90d6a4d3267fc8c9013e3bc493d8105189a4d5c22d8359084642f2626c18117a11fa616c88c90f621f3c7a18a1f059a020404f8ef104d6203c0248115267a005c45a857326c6247496c92d1269249ec85188af0a0e04149ab8531885e0d8c2088dc525aa041a16cc8c90f621f3c7a18a1f059a020404f8ef104d6203c0248115267a23844728daf08c64d5c3f48819102221346b9818d24f60414217836317a2103c0c08dd5002e22d4083873f05b201d42d385312af237f496847e99192020404f8ef10f621f3c7a18a1f059a239423188e104d61df453c8ab90fd2005c2b98cfe8fd30204464809f1de21ec43e78f43143e4b0c1668daf26ae239423188e1108a09ac08a88b3267a02640c08bd1020a558c213841925b210446e28c4d1142227c1b587af25a212dcab48338810323249708ef9059a1fa400b81b7119245a43e78f43143e4b0c459877d267a011c4708daf26ae3dec96c807b0102316c2c19051109a4acc5188b9d103a437c49e92c52aca0414ab18351093a232c7c38f0e9ef7015433588d10322190431f84ab0afe1f842968a791fd93be6464916912123bc4355934c84d7453c230835911c64d5c427826a8fd323248b4891d25a21fa435592e08fd3247496888c90ae637f4970846fa67a39a499a446d8b62133c8bd41158f9e232450f82cd022a24247788469002e15cc236845511ca4d8c99e88e3109e4b5c93d810510221a9448e92d1269219d4457850711a2184c0cb819b021204e41d792b318625594962446d8f621f3c7a188c9143e04544848ef108aa4d8c471877d1572450c135cb9d2586453c135830d061e22641a88293045a1d54082804b085e4acc1e79565073e3dec962411588aa1f3c7a188c9143e0b343be935706b211b453c8ab9022a3c8c135846f25023bc2237cb9d103a115499e88c9013e11bc8b480170ae638bc2118ef8822b2e7440e8a3126ae1154464933d036e11fc04f916902d202141ac83f307f23c8c1d788cb0846084408a81c90c8218fc255903a88db23249ab835908aa4cf42368ef1013e11bc8b480170ae64db40b483af07e60fe40e488cb0fd219029b6c811156228a4538881906b23dd4791826b04ce4b5c7a4842307e511b61ac845511ba11fc0db90bd1942453c21192d6859b23243e78a1f0efa4cf418382cd08aa119c2368ef119424d5c1ac89f525b2015421190bd22854d5665088e5267a1adc96c80552146))) (q (q (ReplayFast.packedGroup 6 0x240c0244e1b85de4b348064049809212a2509d4cb1425260e2db8b388093245c80a8041083e23241a98eb322322344407855b0cb201243a38983045a00ac1778e1b1c5625044ba8131050e246412092110416421c9844983883e234432c898306a637fc1c080d506de178c31289192065012620f88d12232156c759804106a602dc3ee8049145246dc2fec45b2091012620f8c6900920b5648c8b3a8093446405b841f11a21964407898306a60fa445d8f37070203542f38e150092138c84785fd28fe01c403990d323fa106c2cb91ff05aa534a79bd119083e234432c90f30fba156c759804106a600ac11a8941130a53f40b2865118271a946d74a1d810605ba4c1c91911920dbc1f4891725611d4e48d8b628e9b1cec4a240419532010448c8abc8083107c1a9804101aa533a020c05900aa01e403d805700ee01046b9874d1542107c88c88d10cb2179c25f83bd18961d4c865404191661d34550807b00f201dc02c805500ae107c1a983e900822aa4604911911a2203c32c898302624a8c50e85e7097e0ef46258a9d045a4b7486587330f72349a50ec0d5070208b496e877b0e6a4dea4c1c41f0082234432c9119101e1d345508aa91166260c1e383c9151a2a2495186231e6e287488f90b693071d345508041153a107c60488d10cb24464407807b00f201dc02c805500ae0d4c1be898301aa1c7439987351b7e349c7178aa50f725492020c41f18d22ab402085b7154a1d34550841f06a6533c06a8dbf0cb2360a020c0412231260e3a68aa1153a028403d807900ee016402a8057083e0d4c625837d182608b406a84bf09be13743ba8fad1b7e518c6938aa5151a13d496a4041901e0d4c44d8747148201ec03c807700b227e402a8057083e0ef4625822d041e3eb469382a918ae207c4ea897d00822f923a6cd830cde2ab43a68abd12362a623a6c41f06a61d342e394ce8e9b260c5468353083e199488c880f11662aa444d900f01ba0e04116874d15624a8c7cd877aa01f0d4c44d911900f201dc02a900f12ca26040b7821526d1403e1a9889b00ae107c4b9900d077a37fa806c74d217d260e3328c09223201e403b8055083e0d4c1e3845b06fa51cc66880dd0b8e05bc44d8967130608521e2c3c5083e438468b828706de4034807896b25b601f401d83c503d604f296dc6ef05d631a496cc09f14d14b563e2851e9fab12847ea52d18cd62342967d267111a440454f8ca8a58f3b6c04852c58f8a2d72961c10708294b0625f808ca5770dac20a4bd3a4ce1a2c5e952b3a74a496a93fc255197e1dea93dc4a916020f1c5da525b89522ed2926c3c116014886a048fa30ca9479e3e3802298630dcc61851c18f9e008a8d8ce59114545ee4578a22a293042c1d851439e42034a816c735205a4b7286fcebf03c1434e20d86e50c9d42f6392835f86be226a60ac8a1069e30524e8c1b3035e27442a080d2a13f19fc0c086cd0ca141b60cb819b027d414607985e4a07700843a185908fd3205c3f4502d8496095403a8179280d2d360838655169a1d8a7f6c36b11453dee12780749eab13747bc4f438bc6177c07e883124f93be607f8c9693cb185c454929f0c2207744f24ef581e6178a2c8c807101616442a14c55813631525f0c09b012e1b945f04ec18e6643ea758c09107310c6630b8e1506321792627c73d0e7e0242606c7c91ea92eee10e88a2928b216440348c781ea034a3b1c763023a194432a858f002d1d8e0c08c0c8ec3109484f90f684032c143b08b450e721cdc399871d0bbe179476694e301921d8c100877b0fae4c3ca6842019142203c033856f189e01d45a382f9082a08023b1c89d0ec22d1439b87390bca03cc81980c90bbe3b345828735114208b43b188c707be095471a8b4708a6312c86b92248ec31ccc5a089451d821ce439b8eb10ec21794a71930e8ec322cc7608bbb160a1ccc5a087390e6e1da43b0930f02123c841f18051248640b45754ec1914231c467285e50bc61da467f839c9d632ce439a8b430e662d0438e8b0506a22cd427a8cb51692027c16c8b3a992f32b412c8c970bca0e646e2c4dd1cb132b61cd8cad073d0cfe35386b1067d34ee0748009266533fe5a3847b883211ea656c8a11a763962638cc71177338d42238bb898e331c462781010892179c3b884dd23cd31c66568c7119ca1de41ca88da99cb1ce49264cad8bce31c626f959497731a6471a8c4f04b22ee41ce88a11e6639625dcce3504b21a6462785dd0ef241b4926459d8d5219742ce86f8870b01cc41f838494571cfc4514a1f8eee1dec39c8737197e20e4219817721ad091e13c824693cb48848a484e30bc91b7e0d784128d770be420945198cd624f2279c4f51a52496a247c3591d8111be7348eca87df1d5c46684bf21a504462db86bb022217da1edc66509a90e9633a88d0863315ac82e41058f120c643c240c78fb20f6c28c80c6816f557446492bb121211bc05b858507de4acc24788c9123a4b4496182cd267a3bc487a93a90d6e4b6433a8eb3214623440829357033655947e192c4816f11bc35283ef25660b34706848f1796232448e92d125864cf465387870f0a4b1c27584f3016e3bc41d293a90d6e238c408881d25b24c6c55c8eb3177204144b890432aca356c96240b7a566027c45680b7258a1864305446f9212123c5e588c92586) (ReplayFast.packedGroup 6 0x4fa0ffc05700b201dc03c807b00aa07fc6b9822b0a462b044a28e2f1a9210641cb80d5138e2a620ffc94501aa028405187330f8e07fc1db8c3d027e03ec54449c78142028c1db83cf027e2a22291c9c7128a035405080a3027e2a242918397079e2a624e3c3b70a460e5a4a2c9451582456c54c494584560e7420c88cf101e3eb405b4523888a2a62147c0b7119908ae05280a10a464184560822b051e27b455e83c110b20a4c132869d09d60284053852115390a3e420828f157921063e28a9c8603044c09e428fa0c22b044f6822b860208ac7d58ab0845708ac54882870e8e0a3c4538abd0f820f1c6b0428f8a461cec143899d00260c82115ca910a4601ec03c807700b2015402b89511ae608ec420822b08320a3c132899d114e468455e484180ae016403b807900f6015429189511ae6227c420899c8457015c02c807700f201ec02a89511ae62a44115884184ca0a3e11d80a501420a3c3e18a9c8457148c42c830120c22b04548873b0d3a08ac4038c33101e209c75b919b096e23340bc80050cb21d8c54a43018e760a1c52f884104c60c044a2495190461d32420c28714be148c52d87710e9920ae7f0884110561dcc8dc855f27f638d4aca45238a461f341e08abc8a47148c3d880a501420a4c13287b10e76028405388590f5e417c54e46cb81fe2a82291c7c70f621cec44f88a70f2622bc55e8aa5153a0f0402b805900ee01e403d80551ae60a1c05080a71ac23f74291822d097e133c55086cb073a179c033943f100a201c2b082f700e91b2e05180d501fe462c544467b8142029c290463b976e4f4c67545c78bce12fc6d545778e6a308228cce5901290f1684982691976160c27d43818aee1bea0b7c53f02de436400b432985961052172c3cd00b505be3a08743020e228440185392516105203ec54106d5012627a81130776248469484ed2aae344c7d44041997e20e4a854005883e0d4c1b78049210e08541168005176a01f4580927b05d60ca41be8ba301aa05bc020818d1a2e3ed465f8ae516de07f431180531f5a056c084903c808301241b79087000a2ed403e82eb0dde107c1a9927b06fa085458082311f2e0ca4542802b00824464468855b125e46dc4e38c190cf603741c0416fa10e00145a4407da10e00144e7816f050e421c00282150056010420f8353173231a488c88d105de156c4978e1b12ce226c2e3807d0012082c365416fa10e00140248bb5083e0dbc46893a520c9001628c816f083e0014468836f267e3cac09882e50789146620f8049000a2344143851926ca419228cc0052232107c468855b042a0bbc015804106a624bc70d89671136171c22f8a590a3201f40048a168b8f107c468821528e63344105863b00f905be0248b45000b01242e3841f11a200141de9064800b446420f88d10ab60854177802b00820d4c497893d1282259c4b98985123a04c41438e1b1136001428c807d0012082c1f883f708be05ba03ec21522320bbc20f88d10ab601040158941130a24f44b9892f12ce0d4c1208d4929fa030c0b7808303863e6a002c00500fa001c536824118d235245fd45c7923a446420f88d10ab60854015908700820d4c78e8b950c663acc2e38e1b113608540159119083e23442ad82ef008224bc4b3804906de0fa461f80c302de45446d745c786de0a1c17543c5a0ca0d4c02082150056107c46891190ab6386c44d82ef12822614377837d0b8e40c428c863b000e29841e294fc85cb085488c82ef083e23442ad802b00820d4c194845b078e33441be9065236e42142e382e48a33085488c82ef083e23442ad802b0082329428c47e7819a184a1c0c0290cee171c625893c85cb18ec818421586a6107c1c080291bfe010488c88d10ab6067410a874705ca254449791b712ce255c80683c911361f9c1f883f7038602d469d816ea01b010420f88d12232156c1a98381005208543a3819d12a246dc1729087009240345da5085a2320d4c806c89b08b61f9ca394951883e37fc1de804906a64124843845b17690b961a9841f070223440ce91191bfe01042e380b912a20b9482483f7038618ec0b7896512aa40324a8c0b90b8e06742ad8029125e255c806421586a6107c1c088d1033a00a46ff82150b8e02e44a8900d877603a24a8c41f11a244642ad908700820d4c4a8895712c224bc87982e520922e8c1fb845f0c7605ba10ac353083e0e04468819d2232156c0148dff0092010444d82150792035c53e8b9f224e56ca10ac353223202dc3ee841f070237fc024836f042a51c45cf4d3b9e8e03a210ac41f11a2067488c855b005201041a990f321e224bc4a0896712ae261469d94fd0cca085250ec73525b90856702841f11a244641a985c701ba226c0b781c328e6334450e8214994b107c468866b2232156c0208353201a32927cdd0c128e5329670d889a9833010420f911911a219ac60c89f29897421444d43c5a232170c40c841f1a92234432c855b0dde01041a98c5918960df4832903101aa27cc7ba85e312e6188c60c8007007229241e282409833156c020841f06a63064806889a98331cbc40c8f9a8e131c246524a3594fa28d460c5087920e3cda5f8c73517e13e6e7ba87e71f35403631d8f8704164da279bc09f083e232479b8b8111a224249084f9b9e920fda79bc41f18d238ae4848b3c8093)) (q (ReplayFast.packedGroup 6 0x2840528a8d04ca125c02b805900ee01e403d8055014e38bc60c8927156a09e413d8a99022a05bc22a83ad076623941a881090d4a2a440d18aa50a4604fa0d1c8af152e184a0b7c0a5151a0284132849700ae016403b807900f601540538e2f1832249c55a827904f62a6408a816f075a0d3c1a89453152210bc485891d04be39720b7c0a7022a0eac54c830101420294546826500ae016403b807900f601540518d73014e38bc60c8927156a09e413d8a99022a37d40b7884510c627344708c2b1c1e1a94292863506722aa20b7c05700b201dc03c807b00aa028c6b98df50cb2029454687cf014209e413d816f155224745568523154a441c97c81070ca105be02b805900ee01e403d8055014635cc915813e822b015c02c807700f201ec02a80a31ae638bc39080a104ca125c54a8359011e0ec444d8a99158a302408485b10b6e2a845528bef12262ab49158ac0814f125c05082651532045454c805700b201dc03c807b00aa028c6b98497014209940538d27262e211468a80a5151a05bc22a88bf075a3c041a88433152235bc0d1838682df2a644898ac100ae016403b807900f601540518d73092e028413280a71a4e4c5c4228d4f050a025c04d8a991a2a08ac20c928b085e23444138a910cb220240b78351234e2aa47458f47154108ae02b805900ee01e403d8055014635cc0508265014e349c98b88450e3e3454209840f199a22841a7836b101e209c75b8829101a226c25987a9235e35ec2f38aa0814f17cc54c80a104ca125c0538115952a023c4848ac4814f029454687cf069615746ab88590e76028413c827b19064a2c03a891d155a148c552910725920dac0bb846903da048c86f40a384562a645568909158a2a742918aa5014a2a343ea80a104ca125c03d807900ee01640518055014e015c79f86a50d562aa43808659011e2a547308651068a2a440c0864f197e0d4408a816f075a349c71788df0f724e421a2c17b0ca107fe39f9050827f247455640a1814208ac55640a18a462a9454e867b014a2a3405080a71e7e1a9409f8ab103fe13ac29087b10f722ad4283873325ce14144ce8cd9108a2b145e786ab152a308455441ff953a3cfc352813f1562029c05187010cb22a9433d88b3014a2a3403d807900ee016402a8057068a349c3dc90cb097e07fc550865b0cde2aa456080230ca2184c83e80cd106a46520ffcaa5092e0284051860b0c32179c85a8a88827f2a9454e867b092e028405180a70f7e07fc2908aa109d6182c30c813f0c25148e2918f3e8d9733942f3467b938e2a542f98a9d00ee01e402b807b00aa016469386cb154a22b4562845b0f72125c5e78f230f0619ea365c07700f2015c03d805500b21b2c69345f3938e2a5454e88ab158a22bc5528ce7155a116c8ae8497153223940528a8d0142029c2f78f5d022e17cc29087b10f7e2ac472289151522403c56049c793f211544e34a1782121a0a4fcc3ab138f2a641158aad0602227403d807900ee016402a80571e7e1a942918aa5115e22b47e88d27158a197c337917511c62aa45508ab9108a0bf2272c17700e90eae03d807900ee016402a805709ca2b1445688ab1a4e2a743dc83aa89cb227c45980a3014e2a641158aad0dfe3f4435285230d56237c32c8aa5155222bc011865102f6193c272942f24f11396327865102f6060444e80a5151a271c55884e526ba0954ab049c78a4a01ec03c807700b2015402b891302de2b046158e2e9083188c95b80fd17bd1b2e3dc84f50cf5148e35386b11811125e54c8497077a2a4224bc909092e0f0c5444497958a08ac556825f152a02945468a9d08b61b2c95389131582125c3df85231562095c79646cb958a08ac556825f152a116c54e80710a46125c1804523814a2a343d887bf0f722ac455a8cbf1d81125e05180a7219632e438084bf154a19bc9758aa084bf02945468a9d00f601e403b805900aa015c73095651ae607fc550422b923a2a620ffc7bf099e432a075c0ff1aaa094c95b40a58a462af403b807900ae01ec02a805901d6349c3dd80a501420f041378292827f04246d040eb953203ac54881ff00ae01ec02c807900aa01dc1158e2f050e246455e813f1ae64f5456089c7043a097a09fc919157a21043e380eb15222fec0ff889f050e04fc41a8ac1000a3f7454a822d06d6429c678413f97f6285c7d640eb81d6125c54c80eb079e04fc180c913158104fe42080eb045607fc5fd834f00ae01ec02c807900aa01dc7178fdd045a04fc7d68d7325ae0a3c39087571a92226c20c85c50d960e7a09fc07b00f201dc02c805500ae203c4678419073e03fc07d8aa1197e35cc3908d7b113503ae83189ed15122af442081ff1cb2126c115836f17f60d3c02b807b00b201e402a80771c5e0a1c52080a5014227e47ee829304120c043e38d73153a1c8444d813f01724b5c6848f4d01d50c0644f88a10142028c7fd830115492fee1e0894483ff25141e08a9d0f8a07fc50bc22d1fb907fe02b807b00b201e402a8077045638bc0ff8a910a462af450b8ac127aa2fec5584c218546307c67d810697f7148c55e87c719e221045fd4c19958a242454c4bfb897e432a50bc1ff1522148c55e89c7878e015c03d805900f2015403b8d711ae608ec3e08fdc928b2af4291c9191531125e55e83d7092d04fe05080a30796) (q (ReplayFast.packedGroup 6 0x29c0a588a70152499c18882fd2612137c3d489448623029c45380a924ce0c4498488b700350c4645380a924ce22dc2ef42fd913a489c3b940a7829622a445380a9113e22744118a1d05fa499c45d914721a614e403a83110202094405381791f82501a188c8a9114e02a40a58823113a0bf4933914721a614e445d8a1d0c9a01d4452825b25d2569c0bd8e6711790bf60a58823143a229444f825504b20bd412782ff17c64b0c974414b9152229c05488a5113e22744f8814b10ba143c17e88291002434ca34880b296a48948dc8d1505ee0bcc4cf805305d60c441ce91f114ce02424cfc7d911720aaa400c9f1029635f442288a50952227c400899f03024caa4cfc14b108a22942548bcf24490bf64f8814b1afa229c05488a50952227c933841b0a72200419d80751a7243b43528daf2449052e4f888a9114e02a444e82fd13f2499c52090d30c9e20144cf814a948322744f889f9263e229c054908f116e3b324fcc89f113a20a453188071f260bcc741889285fb229c054889f113a0bf46418a77263e05ec32a8763035e0cea4f8c8a7114a27644f88b9116a22e3c4de8f0293b322a44ec49f1914a12a435888a70915271e405887b1019267e68e80212359251645b85e28c9b227c816825504963f04326807501ee034a48ac7d3197e2ef247fc42f147d22cea868f7715ed1dfe16688cc8eab37645d08b6d0c363c7c3ad467b9586158481d463fa4021dfc8d545f780aa001c27a8bc08be748046df451d8b6e1ae46b2449786b22cba249d4d717550ce6591902316410c0639e873f0245097e12f8bcf164d097e7368bcf1649031672c80c4843f07c4090815c842b119c209401d803a18420f6cf2102b902ee02a800706b22f3c6d7845b1eba453c4fa85851e76022405f80bb130a226c61f83f905c63ffa0d1c21f01e21cdc12e40c581e20e6203fc8990d6232e41d385f6807f001c0238dfd232d00f605b88ce807700848f7403987e20fe40c881c0800f068c53e825f14ea00fc52c8339018a29440228a4d078201540d18a7d14ba097c53a803f14b20ce40628a51008a29343e2880f20962a0403f803d0072001c01d89f105220a4c1738337131225c412183b1112e34fc5f588cd033e233a062c0c503460ef453e417183ee126201fca5914ba05c401f891d14d900fe5388a59007e2424542403f834629f419c904b1502125c53287bf007200fc290859b0a3e12fc01e821503da18fc52683010cb223343aa92bd0be629249758a5086030ce40d18a7d0076177c2f3861901aa4afc5244215a0962a0412f8a75108a21644708a790de237d20f6ca59034629f401e803911260cd41a58a4d07820a4a0b8ca5d04be29d401c803f0e661f1c7d68773097e05c44e6867b03da166c28e41ed8672097c53a87330f8e1dcc26e8fad1a4a296410a889311fe0d2c249807504b639646f1417194ba0c0419c825f14ea1ccc3e3877309ba3eb46928a59042a19ec0f68a5102e22ef20f6c22d14b20ce433d85f3149a095403a817183da05c210ac25f14ea0ce47d6822d1a4a412c5408a59254e4a2c528821514a919ee116824b04a229342f98a5082e303dc0b881b48be7068c4598a7c86030ce412f8a750e661f1c3b985dd0bae17cc7d6822d060229722f9ca590672068c53e83b7192e29441e383c9149a19ec524430184be29d42f98a4d1d820c0247fc1a314fa08b412f8a750f8e1ccca00825514a22934459c3c70be518d6080883a8be7068c53e803d00721f14148433994b2298452e85f3067229c22f9c1a314fa00e401f8522867300ec2f98a85007a3e1452a8339149a18d473083008cf7097c53a87330f9e068c53e83bd14a2095c8ef4635867229342f98a85034629f401e803b1f0a0ef452a8e6114a10ce619c81a314fa1f1452e4339834629f41e08039007a0a442f98a8500763e1449083b114a20d3c1168a5514b210bc01c803b073a43ac19c45f394c2068c53e825f14ea00f401c803b013e29a42d885f3149a19ec5288635078229743e28291045a17342e783b1097e133c06a834f06b229c452a87330ef240441ce880f1b962a0233dc5f3149a068c53e83c7018917ce0d18a7d0be629441de80c48c7f097c3e78a748be7298431a809f14d216c452e85f30b9918d604f8a690cb6199453688ff150117ce12f8a75097e133c6e18a708a471efc7f94497807600fc2fd91590d624b64542425f84be00f401f8497197629c224bc523092e2972291c0550e8e068c52c891315022424542891d14da097c01e89f123ce297453486ab0cbe249c6fe88cd11a23da4872449794b22424542825f007a00e401f851f0f1a12fc52d8a788757095c1e6834b0faa47a415982ab068a4c4c45f8051029e242a1a2c3cd0faa095c1a582b323d2110c61e873725f603c4028425f8346097a19cc0d502762922180c0c514a1097e53e87b914b908ae02a865f1cf6234431e863f05e2153c0c891b68347246452c416f8e721cdc828413f86b6267a08ac0551f7a045c6ca88e5008e0e9c85c40a782f2034a052ced1161d028e16982cb02fa05cc29b80748143025c646407b8eee12c461d40798c7a149473d880f01f101de33b8f3480b3044c1d883b31132072c6b2402780aa009c01c8bec80af1f6464a4055928a01ec03c807700b2015402b80a31ae602843df8a9c8143) (ReplayFast.packedGroup 6 0x204010809728a60d3c0f0849902120edc0a283ff118601441f291c11cea0ab20a2c14d028a1792011c2a308d2313404080210302074c011841b244214d42f385df0f264a2c7b8806f05e649040aa84988047027c36c808100420a8c0e986a508d2060404b9453113e0d3c4508c4d03a2427c04c83e90cb21a24933868b0d0e10c47b882f905e612641108023195e0a7c2d68893108a0a3c4708bb68443196446183b70c5e0f64a8a828f07da2ebc58c861b174211d473b8813045d008e0e98499076e027c35280231232088421691c10bca03541478fe7163108863d587a7096221142f2924107b2545445988e10441008e04c809f10f224640119512854711a404081810a82106c8fe926705963dc2114cbb517464c5c5d54081830208a43288689280e027c1b5910108d202041658cff014108a6040836b03be077444688f5083502061b5818101320a8c0ef84171c1e08a404080a7114508865d88ba316362c049d38bb681030dac04c82a303be223420d854500e2060420b8e0f043608a41108ebf0db2027c4518081108a0abc28488b10d761a72157c09f083207440c08c4d193622c45a382cd119d020604f81810db210640ef86a503a21eb41578c4d193622c40408b46855f027c0c093090bbe179c06a86d908321a940e88c0f02aa054c45884810d760aba240cc0911c2120458d46bb8f9e0604984841903a230243eb84352ac6274435d8ba10103020446746bb9a921aec58c49d1976635245cf47d798122c1435dc3511d1512065d18b0104760e0a0e8c181013212040e886bb06d61f5c8808417113a499ca03841b03ba23d42a28e0f0ac6086c96e48f5830210448808539117a274403a46bb8d76208c5f188bb0596499a35dc4dd0e6e008424081d10302025ca2983630d761e4ca0346bba46e4a8c35d47938042025c93382d70836179c8988535250e06bc94584528903060404b80a700d6120493394070836077c3c985e70fae14d42a0807505ae06bc89847d780d63de4707479389ba3de49844481814e060424084dd06d63de4a0b91008903029c0358181090244044508363246e1f5c35dd16b0ef20c0c35d448183be1f4c51941d18302077ca038793090228cc01181df0302501c3c9848114664a8c2f284690ca2312c0ed81d1213e23d49b5862e890306040ef940703b61204a0b84dd10460dac4e080d291eb4864660850506d51e4e0c0846903be1944a038c4b0bb2177451980230f264a8c02983e1071d1e4e0c094070ca2177451985d90d16303c92083ff1ef21e4c47a4a33813248dc51987370545312e34394f904b247b46c585dd19ca4a8c3bb4c21820e195260ec819102e193260dcb9516f64d3c353809f17111916322864114ee19844004c099e52433457e4a679e42183a51dc25121d5276644b83c1009e299c75689309153401c2fc48a5921a24645a38919122e2cf40538919167628ec09689d9122e22944548f25181212a251dc917123227640538a3b02262cec8ac8b3c98330b2403a4c098cbe16dc359803e97f724a4498492b9256259a5f7ce9316cd0a46148829305ce2a925f6c93f0c990ece2678c470eae0bbc561413f925e193208ac113077e0eca003c007027d01560038114809301540244a3580aa28d25f5c055236d2f9602a8f3897b7001c02a92aa8293001c02a814887b7001c02a83da8fd301543f44035800e015401a446f800e015423744c780aa001c2634bd980aa001c8de44d5800e015426a454b800e01542a5470b80aa001c385449d80aa12725e3c00700aa40a2027c00700aa013a5e0c00700aa445a562c055000e375a117c055045d13e602a84f895870154a764ac1800e015467b49f380aa27ca226c05508992af602a932e9573001c69e4ab580aa3e0a50ac00714292ac602a800723ad19f602a867c955b01548b2493580aa24d2554c055000e361a552c00718a1168e00385a2929f0154003894e95430154003945e953b01540038d44953301540039280952b01540038bda952301540039314951b001c02a8f489513001c893431d800e015418e498f800e01544c74a8580aa49d2540c05524e129f600380551e1d29e600380551e6129de0038f8694eb0154003911a94e3001c8e14a6d800e01546d94a69800e01545ec4a67800e4452532c055212d298602a8db094bb01548774a59800e3f8a52ac0071f1d294602a80071ea129360038fea9493001c02a90469483001c02a8d96943b015481849f9800e015480b49f1800e34d24cfc00700aa3fba4a4c007207d251600380551e7525060038055206d003e003800e9257001c4954925800e2492494c007125124fe0038be4927b001c02a8bc69263001c02a8948925f01540038e0a9173001c02a8930916f001c02a893e8113001c02a8088914f0154497483980aa2502032c05500c9200602a893c8f5301545f5464d80aa3432287c0551ab10cfe02a80071d950c4602a8c1c85fb015460d40a7922e029a127d02f02972cf419f8b38814f052c18888390296227486882fd0622052c44e92dd04aa014c1278259014e22a445380a9113e13742eb85dd0a1e034c45c864d1dee0ffc094464d91523df448c92628a1f229c054814b09ba0c4444e92dd04aa093c12c88a5020e4ba217ec3110296227496e824f014e229c05482fd2612137406489448623))))) (q (q (q (ReplayFast.packedGroup 6 0x1724714c7bf169d17264ff8b6111923a6476583b711a2106471485cd0baa035491985c893ff0b545c08ecb17122d3c1e18b3b15ae1e4cab280ff17062c943df89ff101e02dc78e88d108324f2447a88a11c7e4bac7874f1daaca2c945c0865925e23c3e5b88f0399ce3b9e4848b8c93ff03fc46688cf0cb210643c8822d13fe179a768c71f0aa62f62765cecb16190dde3ac8377119d3b2e16a83bd17113b063e28b4e9d7f043c4974a27944e24c2160c2c106b60eb2749c20b057937a60cd8aac9baf1cac494499f970a0d4461282d517122e341a8914f251e38142e18a211bd209c4749893d1bae3f344cf4e9396762e346b4891d170137a651082d517122e341a8914f251e38144908de90b021ee45a74de98b8624bc49e88b70c9a375c4af91bf119a3f342ac8de902353a0e5d5809f170939d65c1809f1745399e08c83af03963ef2517c5d129d6039a144cc9d237e04fa09dc351229e226c3b08e0507620ebc09d8ad5237e17e452e8fbc82770d44071856d0b9e04ec1448a2e9333119445b89989ca30f64077815889a30da42684e4591ca4f82717d4750a8d38764e688fa90e70f344394ca590b2224a5a6c0f3194901f6344807d06d62d3270dd163007d382e39082d882d74c3469e40bd8cbe39ec0b580bc982b01a445688f9100e101c40388051fbe089c55984dd019e184a46bce591b8d21e643c8c14917722ac47d407d8d1201f446b88ba9bc7130c3ab49499bfa1be446688d1129215545424ddd8e76552a6edcaf3013e2c026ebcdd70cd2199450c87a89baf28845b086770f5128be33c86770ba20dfc1be913d041e1094517880097a70f2c7dd487384ae4f1a157c2af25f506ee43981ba953f0d44871488b8112262a331c0fb055e30f2293c5270cc618f23ecc08f04ce02ea3e9c88b0931060e110826f03051e0eabb8af887bb506481741858ce606121dcc7831c79080648b8b3516820cbc59b82010c2e2ce46b086252aae2b3a100c90304022d0459a8aeb0f7a245c5a084a902624894575832f166e0dbc1ee87d307722cfa3e9c8a50fa637721eed35f095108061978b370fb2240c48b8dd705aa2d041b783dd153e08045e985de87bb2cf459a832f166e1f641ee8acf1422031c6ed4a9f865e2cdc48b8b3d166a1f641ee8acf1682284454f8ddb80922ce254fc4dd0fb20f7402884a9114a040c64390ab06d63de45e99267153e4b3c3b4834705460cb41564dd7865e2cdc48b88a50fb2240c25483dd159e2cf41b786ab1b6a3bcc59c902f018e3d548464dcf865e2cda6e0d53115b536c658a80e315bd12d6a3a84b499331cfc39e80f11931122e1689248865f245c245428185020a0c857832f1a9d174e01680290ba5122e48180a883072a9414940a98b86405424582d5072202a43378183123250d2245d01509521aac2d88db10cde37042e684bf288a122a6e0d0151b6216c43378e7b101e3704606418f816a063c0b64db1923236c26d9c963127936c680a8db305aa19bc6d84db38cde469459f4db18b862344054839103063a5a102c1a9040936b60be84109b5740845444da196da3a6470e4c5b863a1932607cc5b181d0c8619383209b2f1cdc25987729b170d946e747c99d02229439987c91bb5361e3e98f649ac324640a54d5992fe24f26a2c0dd01ca2fb22bbc8290aed34f64978c1c976b4cec5304791879e1e42475cb5111d62e423b1cbb516ba2eac5728b0104de4af203ec689239605ec881807d0ec534ee2808e509a731a6441d418b8d2e38d43449287031636b269ac6971c6a1a24164903a9a530f1c8924d1d82b606840694d13850a345442f880683ab20e44c541cd839a07540b04d0d8cb2357a67fc675027d321e8e88c871c2933de55c864c87bb22941ee91f88ecb297c77340678e6e1ce465f876501ee05dc2f38067082133662358b3a8e8b22e43a24cd186c6455a663c1cd031132be44c88a8994b07cc7be815a99370efc6014c978d4a194c7924c87998e42aa628c9ab1261313603289a49897077c7ac43d78c4a0f5c77c483d907a14b260fc9af0c99219e41d88da869b026c433834c981f24bc7d04a2b86ca28aa55dd2010bcd23d61e992ec8f1f22bc3c788f4946702442f148f5a5e6228a182c8db060a38d2446c09b114632bc89a487989ba0daa41ec9b112791f5e2828aba8f2703fc1e98257195908de26f82368d771cd440245ed80de089417d8c3c8bc325544004481820233948348074885b44143bc43858faa0e120eec1dd19f9106e72c8c4287ff2df430a8b96859b2c1c88c8b1e855f1cdc39c80f0846f20dc3bd4221846e10948d041d184920b920a2d1eb0239029e0cf8a1c81033fd45cd4023812e06040e880810042008c0a280a706c6514c0ef86510cb21a24a3e40a7828a02040108181014e1a2420d8651244214d43c992871079029e0a28023010200840e88181012e088415786a503be514c450809f0952029c5a1902f11c217b416642f98cb20a3a166c27f0f9a321a157c181028a008c0e885e085474be460f929e8443027c011909f123d051604090e70a821d0420d9267059651a4181913080470204010909f0302025c2348c4d0546514c44f8023183e05140f881cf07fe184c48c862e829b2eb41de8b14828b11a462681d10302008c32886871ee227dca0382f30546026432b8e090862) (ReplayFast.packedGroup 6 0x17240c28a212186167c59286e115ae350c8aa8d65180e13c48718f2713311b862178363119227fc1e7956507322d8474c8fa48b3f1acc851825f158113964ff8b81030a081c5b88a211132393c2dc85bb157224942729565164a428c12f864c89cb27fc2e48b7117022b5c8aa8c070096438c822903912790cd6103835b04ce1cbc10b83b111360aec2cf420f95e617241038b7106de08b42a884e504ce083c1d8889b066a167e8aa8e4f2aca2c92272c1ef0e8e28842728243157225ba0f7c81903dd154616a8b89069e0d64592842f21d60e7456b91551e39139611689ff170217240c28a212186315c5c2923906cb1acc46688cf0cea0bb4560433593fe081c5b88f031701097e40c909c840f244c5c58309040e0dbc4848b8d066a0d9445787330f8e27fc5ea884510c621943d5825f085e28dc905436586de0c244898b8b066a2e141d58df715e50cd64ff8b811cd206143ee8a2117060a3c6a48dd90cea0bb43268aad064f0c745e7430986121ec416a8b89169e01443e287bf15e62e0c1e6834b1afd0c263d882d517122d3c3e287bf15e62e0c1a2931304ae198a103c913171624245c689ff1702081c0c287dd061213ac5108335196a2e14457850510ca23ec72c8b4f170645a414783271a92376474c8675079a0bb4579864d04660d9219ac67b115e219447d830f89ca2e0a103c207170a19ec2758cb51dcd081e5a783090a0e2aac187820715e60f3438342078e7e081c2828e5913fe2e0416a8b89061213ac3ee8a2107821f1419a83cf15ae012c8388521097e15444898b8b074a167c5c19169051e321474c823906ca19322cfc25113f90cd63ee833512260c9a19ac251118a0e5c02d9298861f14145a787dd05aa2e24091830f15e6014c1e08335079e03c480c433585aa2e2427585050f8a27fc4898b8b024639644578ad7009641c429084bf066a034c0ec917b0bce14ec17c433595ae0b545c589ff1702048c457836f144203540488ced14463a6437a86e112922e32187ce59079a27ac5c183270e420c3a193c2d517122e2c5c187bf245d0c2627582d5171220b428385050f421e743cc8e59169e0c9c4f1830915e60f3413c925717061efc390830f245e2e2a187ce5905aa2e242228cdd072e02441168d5b16c10c265a78265050e09fc02982d517121f141e081b713fe2e044808ad717a6012c2cf83350a420c3c74783090b36225c90287ee920327fc5c083cf03e204848f48161170618645b09245065b244c5c5432793fe2e0416a8b89169e3964132830704f60c9c13e832d15e6014c1e08cd1164a0d6479183b108b204242cf8ad7079e03c40ac80d303ee331a2cfc7c5257a2f4c02582e70a42167c552482d8cf62e1413284eb269519ee16a8b89170a1ecc3dd83af9e1e2e0a1b2cec105aa2e2451087211dca44cc25f84c3161a24fc975835d15ae226c08580b9257d089e5c3831d11c1062e34c818a844720b41138b8b105a19ec4808b830446336459242238b920b545c4882d0cf611541118b850e86421c1ac8b0d28860ebc1b2825115e601a46aa91549203172416a8b89105a19ec22a8223170a1d0c38f8901164a421c586836500d22dc41ac8a87075e2bcc8aa82491aa924064168cd90cf520b633d845504462e143a189ff17020b545c48a21171a20b416989371716238ca0c8ca1108a1adc7808807031a203c41188cf17061ecc5ec82ed1889239e4ff8b8119722dc2416c223170a19ec22a8b8d164a239c5c1905705aa2e244ff8b811442239435b86b5214621aa33dc223170a27fc5c082d51712288433d8b83126e2e2c4168b8d1ad224045868bf5164a486c72590a317b12fd61698cd11675240616a8b8913fe2e046b48a2121e600147598b2517b21adca0c467b8cf620b64848b3a8cf71d0c01082d51712239c59282d31cd622f420c81a5105a164433d80731e9a3c1c6cc8b0c91cf2e3482b82d51712088c5c28743000a2c344118cb129722bca435d21b17b1089e4808b3a8447239c435874317fa088c1138d631a31239e3be87430fba00844ff8b8d1eee11544738b8b11ca3c944578fed1eb22c92473cb8d0e8600847c188e716e222bc7f68f8691cf27fc5c08743171a3ddc22a8ce70d622c9447382d3108a2fd27c1c2d51f1e2e227bbcb8d05aa2e247c18b8b1eee3e3e1e183c1077a2cec56b8af3161a111412487909eef2e347bb8f87964a21644ff8b810e86339c0478b7104ca22bc6718d1911453e0e3be87dd1eb22c947bbc8591a9d3d661ac845b0b9227fc5c08daf0d6e3d468a78a989e9b47ac26f8779072a179a7a4c4f51e8724bc8b38aa09e7f0e741cc82572a093cee7a180f28e1b1c344494591ab061642714c33103be165c00b4c1f9eba437408582fc8fe30d448a7453391c60c4c2a644e585aa38a45c440a385a20b2c05180170a66463c272457d85aa4a3c5c4454d8fde1fc4396854d0afa307c2954a3788ce28da752cb7115ae45547528d649d830b547608b889e7305dc2084f3585da3cc61748d069e57206c3d44f1d81aa4afa0f5c1bd03d53c3e1d58af29d9723245108b811d3225221d2d06d074931be6378a328b9317244ffc91d1675172616a8b890b920f0457945c985aa3b2c1db8b89119227fc5b08e990b922e0c12b83c316762b5c15788d1119a1064407931325821de22e4c2d51712)) (q (ReplayFast.packedGroup 6 0x18643d887cf15ae3e04579479d8d6e187c470457d84461ff40c18b85040e01fc5868913171627fc0028b25044e209c510859117023acc5c684f3119e10943d487991d3219643ee893d13f22a642b9812d08aa469c8418f70844728842c889ff1702244c5c585c903062e14103807f161a001459282271d662e3427988cf084a1ea420c87991d32088c42c873b0fba461c4028807014615f41a8914f127a2a642b98cb308aa2aac35981e30822078425b889f021241bc3d744f393fe244c3cc8e99044601fc5868b8b03062e140028b2510b21cec641880f100a1e748798b830f8e3e4c279479d80fe2c344898b8b13fe17240c18b85040e00145928227171a1cec42c880f100a1e6474c8223100e15f4051918711962e042c88eb30fba288440087a917d625e43ce893d153215cc65984551556078c6c781e1047608d4084827512411e7603f8b0d12262e2c16a8b890b92060c5c28207000a2c9439d822710b220145c68b4f24da1efc579823b06191e662c88183170a081c03f8b0d12262e2c4ff85c9000a2c941138b811d662e345109163119a23447e482f10f521fc449e459183062e14103807f161a244c5c589ff000a2c9411388590e762e042a486731f6e23345c1880f0aaa1f1c40286f923363c9414fc8af0f49089e23592fe840f3b9c4898b8b00fe2c3410389ff12260a7c0db86a5171601fc5868b811442089c5c3830f867e2382113c22703062e143e38733053e077c0ec807f104622f42c88859100a4fec936916b0ef5089e14f81df01321a9416a89ff12262e2c2e48183170a01fc5868b81171228845c1830f000a2c9411393a704762e1c39d8909171a1b8c7db830d21e63acc47088af107221144c58337051a4684132841925a61aca113caf31dce01fc5868913171627fc0028b2517060a7c0ef81b701321a940c18b851702288446e8fb70dc643cc75988e10c9a22bc422822706961f3c2ae910725161aca14fc6a513fe24245c686e90ae60a7c5c189ff12262e2c03f8b0d1702288447288e1063643cc7db8eb30e0f1ea437ace6912790a7e4ff89090dd2165c14f8183170a141c4578bd4853f27fc48486e2853b141445787af220e0a7c14e46e188aa32e2359ce6b06d61044207817d05a22aaa214c8af0e7610a233dc8af0e76115451b842999c609941d6432d8f0e1e2c39484fa841f1f548e34183865a01fc5868183040f0014592418385aa27fc5c4807f161a2e045108909171a3acc6b48183170643cc7348bd8830727fc5c08909171a083c35b82d5040e2d845a78d6900fe2c3475985c9171228841dc893d0852238c22a818315e61f542c88b87030a400c3d4459184461cd44118a5b09ba137c1b5859102ee18aa0c1c93d0f7209bc11081830f161ea428a804b0ce6167e4f8870089e71dd4449834b04b510a603f8b0d06a20b545c489ff108a237c4239443170e2bcc39a882306961f541d7c80506133e4c449420f93fe24245a78b8d170235a403f8b0d1d66172451080471ece15f41a8893d184a1ea2103c9090b921df403f899f161901fe4848309085e0fa4103867b170a244c5c585c900fe2e1c1b789ff170228845c68e691ad20ee4497893d126210a4111956515ae083c422885d1afa39c451b8bd11cba05f4485849b15e62494003826f2291083e03f8b8704460c24107889d075e320c2798eb7104604042a844f3885e227440288070a7a028c0488bd1090a3722214cb8b13fe2e045b08e99247e0cd446843b988c2369a19ac2f1131a26e44ea842900c2066c0cb8245103d0c261038b8513fe2e045928909171a39a46b48334841f081c5c2807f170e27fc5c08909171a39a46b48335164a0d8c217820f1afa28fc3ff954a841f24245c68913171627fc5c08e69040e2e146b48335164a0ebc217820f0cf601fc5c383b90e6a1d043a184e509e60b2c2a8809116c23a6418488d08aa310bc1b1839d07320f3412e44f39ade20240bb8eb689cb1d0c3a088030b1e16343f38d6e8773552c59243af885e01fc5c38a371cd633445e882d101462aac0be81730e823bfa19ac207170a244c5c582d5171227fc5c08a21214652e443583ae86130b545c489ff170248fc17883631442552c644871d170654ac9d48bd9125e066c0cb89b9048b17542678380841f2e341038b8512262e2c2e4836f13fe2e045b88f251a36339c7658b252aca2b5c1dc8ea4840f242403f8b8710b21cec3be891317160dbc4ff8b8114422e347ac8b2506c610bc1038f2511ce3b2c4a4941908aa559432c8cd117a2371c0518e5d1dfe201448580711c42040455f940e840f01fc5c3891317162e343be8f59164a0d8c39d89ff115e081c40788cd1d32088c6e34207915e216439d9187100e2014169926d04fe2a5c3d740b38166249203fc30913fe081c5b887dd06de2e04510807f1706244c5c585c9051e35246ec81ef030a3a6433a8419045a1e44556915506b2430c1d88209041d01fe196874713fe081c5b8836f170228842e4818500fe0a1c1e68e6104ae2c941ac90a304be430c41c8975048a083c3978fdb0576393c10b8cad04e233940b18b84841f428c12f864d06b22ae42cf407f969e2bcc4ff87dd0b92081c5b88b81041e0cd427286b3112e01fc1ac8551171a2c94128825908d6334437082d709e62f845c246b393fe081c5c08b710d66) (q (ReplayFast.packedGroup 6 0x2294130802300da37843998bd7185a22d41b54261921a3fe400e807f04c20c6605b893684c306ec70387d1003a22943998d251c5e0c64132903304c22c1218cc73311f63d6c43d87948377239c7e2401d923200720d6c80f119900764868ff9065e007459b415f966e196c59e407d8642387c209401d835a007448b8d6110b62114205401d835a01f44529073063200740af817708e1057e30b8ecd00de01c4452874109ba12cc25889e529b61844305815f01fa4adc78d81210b2e1ba200ec319114a41cc0d6807d003a01d42c983fd037611c61b58d811fd906ee4528319003a01d42c981ad108a3b6c3a084d90a6e0d8c69d94db2482005c0908ca90d4a06ec205c8e109510ff60648edb0e8214dcab7401d86322294839861700fa0b2c00e85df1c2a102c450836b096651a200ec8a500fa185c18c801d087a0b2c03983fd220222841b5946917c612dc34f84098e0a182a1fec8a500fa185c18c801d087a0b2c0399073080610241fe401d8596103c20988a106d651a45f184b700390c6630b81ad00fa1fe495284131d6e01bc8d7801a835b01f44528d4f06320b2c168847100fe11e4450836b035a185c206880f006e01d476684dd0962182c4f280fd20f2246471a9337126e3fe201bc56f006d10364028bc50a6e3b3403a41ad863211e4206836b1142229403e8d4f08e20b44165855f100a2f1429b853d00ea2a9c76686210c4a36dc48186e303c206b40d485e68abf0c6448c88a500fa353c2388731122e01fc407893688f3229403e8d4f063211c41688edb1146322439d880308f210442af89790dbe28cc2ef85e320ba1594a718c870a1a24344a38905092223bc2cc81e1154d1b7e48688a500fa353c76d84790dbe034c92e891903c91b7e31086171ac2229403e8d4f063211c403f810912323cbc59c455f80fa11e4208841906320b2c32c8e3511a23fe223cc319114a01f46a788a30e76200c76d847105a20b2c0bb80c902fa01d400b85930abe48042b384788abf229403e8d4f11461cec76d80c906320b2c0bb80750b260b440be8017100611c42f185e70c42159423cc50d0b32240c371447185a20b2c01195a724ce005c2c791111842103476d431980fa353c452831908122284a14836a88133b6c0838416863301f46a788a506321024205cedb0192105a204c409063201f4450836306d6203425985df0c4a490414586de88130c6403e91af08163adc6a78ccd100e47ac943928b11421d0406481e48633102418c840b8ade1584404431980fa10248d78318881322942f38f5529a50c6603a8c8300fa01d44508735253a0c641fec9170d3d0c66a6985e680fb246403e840b114a102476d83fd020e03240bb81d710e23adc40483190a86469c2b085e687fb2294839431992064e1a03ec8a520e601f4452831907fa3b6c3a084070abe11e4438880d096612dc29e91d1253e11c438286e88abf243445283fd1db6101c3a089c7114a0ff476d84070e820c6403e807f0a6e12cc29e84710abe245c767455f89523fe43108937101e201c42291a9167111c62398471154d0ff64868319114a3fb439d83fd128a3fe218cc55f09060c622afca37114a3b6c3a0853d080e2174406431988d601f44878469146e22941b58f791fda105439d82cb0ff6200c3ff855f01a624b448d83190251246e312891b09c63b3a496c5930252189467789788b27185c7f8455f914a03dca7180750abe162c2c9892d24021764a5e86e2925b22942b885db297a23be48d86e28abf32a42d3892c87fb22941b18edb07fa10bc92e93dc87fb22941b18edb20e6552c6e8925d01a6076c2af887111de0b2c1fe919c91df35bc404925923d521c64388a1a8abf200c6b791eb0ac2157c2f3407d80fa28dc6f8853f0d0e499c32b928b059638a420a88a111dd01f645290730046027c9c3847d143601f432886550a823fb44bc873b122e008c64386e480fb2294839807d1ff2196493395b11b3e38424bcc6251de913463a184d087df1edc1f749758b32005a4a5d1eb1a6125161008b04926f39ec59e49019c9a01d2476c90d1ff20cbc6bb48e7865e1cc246ad225165d23166478b48905b3cec2f147e7a3ba32323d0c7a9241d1e6690388008f031d0c697444f94c20d5c2274385870a3aba38bd2350e2d1bc66508359017600244a246cb99ca1da47cf46b39772137c36545c9912a45022c8c2bf0071039e2e685d5112a16d40738957114e0bb4178875c8afb03fc9e444f38e7e23b2007c00f12950f9650184d285ab236c20c8e8a853b1cdc799422391aa088a113c8db044733341658e34840f1e042fc412786ae24a203fcb3b1dce244c5c5807f161a17243f889ff1702244c5c5807f161a049c7598a21170e061480187a91cd2060e18786b51279049e03f8b0d12262e2c16a89ff03062e141038005164a2e0451087dd0e76089c5c68eb310b2164427988cf0832109441c87a913ce088c75b879d0afa30cc16886f1127a27e454c8573196604b422a86b3002e078c0b981e10fa6049c14e83e48de3060c5c2820700fe2c344898b8b0b92001459282270fe22e322bec9ff1702060c4898b8b170a081c3ee807f161a00145928227171a16445108eb309e6233c212883913ce1e741118827100226ac3cc8e9910b21cec8cd857d010e011c79286b10de222bc9bc87a5169e) (ReplayFast.packedGroup 6 0x744e847ff803a53823b1c01d0ec5125e00e84968ff700748bd47f9803a28d23edc01d20e9131600e84c48f5b00743d647d1803a33d236ec01d0db91f3600e950e8f9300749b54795803a359a3a9c01d28a11cc600e92828c53007431443e7803a0f9a382c01d15f91b9600e8b948dbf00745d643e3803a0f8a1f0c01d07c11aa600e891e8cbb00745d94645803a2d62317c01d0c5d190e00e8b7a8c5b00743164631803a18c2312c01d16d5188600e8b168c2f00745704611803a22c22cbc01d174d165600e8b9e8b2700743ed452d855a0f6402840c18c7a190c0e280c089ef2c6432f8b0e896b14b4321410589ee0414a154429812228cca0e85e4865709c47388e310b06215a0c8c4b50f49027e04f807f1d2e31a45938f37161d03e606588a2810705b43204079803a23f4a978191013e1f742c98909167e2d1c908832b00f22d0400e87b30e3e284404f807f11ba4d941a888d1119a109c212881b0c9a200444d89df14ee09c47388cbb0b063ab442b4079803a0cac4838909010601e4352814b25fe4d9422a93e306a210a203cc01d0656027c2c9890924222d1c508808307d201fc03c88990b7e2cd44688427084a39ec532880f0df64d944b080f9037a05b4292864080f3027c2c9890924222d1c03c807e8657164c484890703222cfc041885b160a0cac5a088ab1bb91396292863c8657027c5a392110656233202bc05725e10cae04f807f07d22d1c908832b115a1ecc58283631422203c40d881d0f02234420c8aad0336065c6fe86a50d521ab4770870111f22cdc2cd93e31db6371c058925d09ca2cd41ce8599045a13ac8b982fd19750cae508814b11a239ec6fe832a8b27241c71540839212020a195c81b1509020e0c8890701062d0404f8b3d24222c745a3807f286a31a45a384210e7622ac04f8907167a48440c88b3f1422216c03f8e7b101e206c07c88070a4a0d642c9889517fa28ac16c8e59220e141496987cf065609fa2c9d0bd0c86226c3918a8c820b041442b4083967e1c7c58e809f00fe23741ac889b167e1c7c58e835905b217ac59e9211168e28443ee85bd0b7e0d643d988d10846108473d881b0c9a1ea44ac89df127e09c47388cbb0b06215c54880831d5a0ed41e1811a85b30b6459c44d58e461c9456044b389ea22a223cc01d25362d120c8c9070321101e62984d48323242442d8735104620140c884b30a4a23f40a5809f00fe101c4c1863c880f027c03f8c7b0b6e528432f8b911a0a2d420c8c85b0e6a22b423c819111f2164c20380688b2722b442d819111f24f344118735100a11e455187791f5630549fd41919046216c39a88fd1212201404f807f0fba1a942928b470e8e157c46888cd0c822cf417881910df2284459a85a117d5157e32f8b3c896722ac5ea87c7096912a6790861288f3208c5f84471803a54ba237ce0d0fde2bec5ce913316290ff600e8b4487ab0dac6d640a3900e028c402432f81de034a161cb7d26b617d20ddc5cd0b9e03845e04103886e0b0c6b74057a5d615ac2be8d5525de47ac928401d9232240c00e922500ae245c175890d1ff20cbc59b84a9003a040c237412b813e01fa02bc1bb07fa0f542388057025511c648184a908df245c6b0801d1de50f561fe83d50255102e1c692c687df1aac77943df8c8a197432041dda6f2077499643d79142326202bc8a500ad04ae4868ff9065e2cdc0958b40872305a41fa412b922e240c00e922509520e4409582ea87232b3c00e8595244901b61338bfa804711bc68d401d922e24640368d61004600745a08391013e40942544391967a008c5a0806d167201fc8c18b348547086c7ca408b82a2022a100cd59057902a6003880080db01b448c8b3f1232080400e806d121a3fe405b80a90046383415183ef15d50a8e48c80231681080600e806d121a3fe405b832f07222d8473d8753166d02a605488ed0c2e229448c8c91160902a64868ff900462464100406d80da0a8c05488e7127102a60368023003a245c48689031ff212a40548b6916ce2bbc5a58c490f7a249a151c06d037724346e78ff8819b3c84987406d914a01b4010873709ba03341eb8e571b0d033630b806d09ba17947668737122a4902036c8a500d601b41b58617003a0334a7185e3037601bc0d990d683770334a71859300ea06ec30b890d122e29ca0ddc0cd1e42538c02886170bc617942c9806d06d6008c00e88a528c2340496782a3114653e445f848506461da415683de819b185c01188a5211501b630b802300da0324066923a80db229403540238046203c03687330376229460684dd1fd901b6011801d016e1cc2011c02307fa01b43e481ba8047240c3e6891700da06ec00e88a5081601fc0118e81123211c423c8c950dca12cc0838eea896706ec481840b00fe008c48b88a5003a01b43e68e81123211c423c8c950dca24347fc91f907fa429c6a589ee88f306ec0368919121a1f3400e88a5118611e48538e470bbd11e6036891907fa0f7c0dd88c30046229400e87cd12063a042388017121a0dac0838e1120a230b44a3905c88e3026c44688a10e7a041ca42440b921a3fe44668917121a3fe432f901487fb24344f68ff884c32ce46da8ace818f368c5b9406da14a2464486806d1206245c0dd87d10c2e229406387331a4a334c6f08ece80db245c3e881bb003a)))) (q (q (ReplayFast.packedGroup 6 0xd0434e889311861dca29dc53b07f919263ea8b4e8a8b15143528e6e8b0f192408388db0e6e389c94345458faa2d3c2a2817b020e1cdc6cb87730db615ac32745458faa194432b868f0d1a365c2a2904f00ea161c112c347044914ee48987cd0b2a086c29d86df0c4a165c5a28e610c421b9432e88171032317c70287a922ea35a4734846112792d161fe87cd0b2a086c29d86250dca244c32e866f07561d4a29dc7050dbe165c13789270b2e14ec3824519a2ea1b7a10dc7cd0b2a1b7c40783fd0b12086c46a85190b2e19745b883ab16892dc63828b619bee14ee3de86448a33235432e8d250f8e2cec29d8519168b0014310453b9f5a235446e853b04a20baa29dc8d511ba14ec4388dae8a771f1c39988af167644b429d82ea8437162432e83fd0f9a165446e86e5101e2d143998d250f8e3eb49458b3b16c222bc7508a370ad22dac0be81739f5a1f1c4e0821b19f601d40b9841282fb22bc8968b71012e05f4151841296e3273445a92c896d70dac3e387330db62d3c79c4b618dbe317c32184871cc2008c31044879a4a1f1c59d928b1f5a2d8423484670a5e0fec2438e3896c31f1c59d836b1f5a3a8c59d836b0e661d94208817717792d161fe87cd0b2a1b7c00e8b450b2e2d8438293110c892d862cb880f0faa2cec1b58b4f020e2d6647091750d4a115432884110d0e4a2a5a7c7391c4908061898200968b165c81386e496771cdc26e877295e71ccc3e5931c8ff31f5412b8cb10d961dea062c0c507f91a6e07f80690d96327a163c107082d031624b83510c421f342ca82c721d609641e7842f069e0e6473081a3101e28ec0628c0b09b61dcc38286df12121fe492d42c7901e1f342ca849706a2188434d8af3058e185c3728b3b1b6a190a163c6870d1601d412c9385058e503c58bc29d01212bce34d87cd0b2a125c1a886211cc21c14217835d06b60d3c37286df18be203c31b865d15e604ac92d8b45162e19d460e893f09362d3c208807f0ca2163c51b4b4f82f6041c39c82511e0e0b1c9c24b458256496c35286510c9e1fe40bd8d97177a1ce40834b1786a21b9462f894895e7242424b83510c42203c31b865d0dca197c62f8b2f24b51fe63d887c715e51a6e31283510c42125c34d87cd0b2a10bc30b87f9162e2cee1a786e51212330492d801d1cd91fe631286e506a2188436f87cd06ba0d6c30b834f0b2a04ac92d8b171982165c73786a50d6e1ad48ba865108c21fe2597c6ab12911a6e24b83510c4210bc34d8b259226197234dc6250f9a0d44310835d06b6185c1a785950dca1b7c464869b0256496c58b8cc10b2e39bc35b86b522ea11542308d930ff31fe489c849b1b16041a58bc64310e2444a586c5250c9d2bf66b7811d05452bce6fb859695c3025c15180a0820722bc31b83631456228c347868d0e7a01d4083898d020603c48af87fb15af1b6436a80169587193ca4a807e95633e8c704953f0ca12aae39f873d01e52a9e39f941e90eb29dc40043918fc60e4418e47cd8e8e1f342c4c91307f90d3643a8bd50b12242448d87c728020d32501ca0315c52a5e4848b04951b1c9c4248c6094e71d0425e4a65822e2492525cf7d002d02f62db80bd102e39ea26aca431c390f5e39983d68293225426a405f80be0522385c3590e1510363a0840c878b1edc1e2449d8fba1272001c3550005030644c80c0947f225c65746d78d621b5a51ac8972279288e2d8912e836701bc0d940a38f02028a0ffc73d03fd25e644f9188928f54046a646cf915e25e2135c6cf04d51ba645789468d3f01bc9be46338c661a7a371c6330dd1061e31981868d3718cc34d45478c66151a2a1c6330a85062631981888cab18cc371407f8caa01fa328c65100fd1d56a63807e820f041c03f417982f201fa323c64700fd1a1e343807e8d171a2c03f468f8d1e01fa325c64b00fd05d60ba807e8c93192403f417b82f601fa0c0c18100fd1a26344807e8a6b14d403f468d8d1a01fa36cc6d900fd1b36366807e8d931b2403f46c78d8e01fa342c68500fd1a06340807e8cff19fc03f453f8a7e01fa36ac6d500fd15062a0807e8a7314e403f44d5912e13520a4c55702911c2e44c870a878b00341e2449d8e8e1d52001c00309391fc61de87f0943f296c50f44c7a376131a460c8c9118128867db8ab0916339644584a1b8c663682033c8a100cd1c262c587089407402432e49b59fca19720d9c1b31369270e4e1862093ff338432e447588ea19724fec8ef1b3927be4578e9a8db71f5436d45278b62149a4f6c7c517a527961e58cec93c71ecc62249d1805235124e3c7c51f5d028651f80a0933f00b45e0499980562b0a4c6c07329f1058e399816290571cd441549798e7a4b4a47fc36311fd25664508e3e928f1cec6714945879a3bba496c73b238922ee39d940286d3218445d418b86d2062a48fc8af220d131603c84c492371ccc5fc49199d221b9248bcec70c8524569cd8644921f51c42ca490d9cca1892482d45b11a9240e8e7865c91df3c2c92d48ed98fa317a473ca4b18bd230e2589330917f3ca4382464f8c9e01fa329c65300fd195e32b807e916b224c1a186a881f303e4069432f9e420cba14fc73b053d22c603a80f527f20a9c12e401d803a407a454c01d1e7d053600e814c914b00749e2488d803a3022114c01d045121c600e8c1a90b7) (ReplayFast.packedGroup 6 0x28a1ddcd951c7624f2125c3bd04962e2458c424b921a0ef41c789c5161d07fe47089db0df100de4528037077a302401b888d077a2a5c58d88a5059e244c58c8a090496243c48a87bf101e04b41438b9f119a233c7db923f0cb219d44868143097e130c0ff8eb7029a37641768999155a20040048fdb19ce250a0ffc0fd0bcd050e3ab875f0e4a0bb44cc4037914a244c407865d071e1b940a1838f0dca2294489865d101e00dc91f890c806f229444682cf071e4acc0ff86e5076e092c1a58037104e3adc0fb80fd17fa239435286ab0d16193c84785e8806f229444682cf12260e3c95981ff006e19741db824b06961914310890f101e05343ed83bb06050fce230846313f10eee772875d0f621ed411685970556047c13c827b0a0a4b24079821e86071b9462f80230c8507fe1c786e5114a223416789130cba0d2c3108c5f101e2424959923f0c4a186432183f3076e209c75b81f717fa2fe201bc8a5123a2294489865d101e1b9401b81439cf604aa01bc3b7114a2234167824b0c420d2c36e86e50c8a243c489865d101e4acc44283bb006e050c75b87db06ee186425f87b50a2e165c05788af03fe2f5c56b88ba828701c40fb8bfd11c900de12583b7111a0b3c36e83bb0c322214444887b25661b9425f8645121e1a9435588bb0b2e1ed401b8ab306063adc345864e806f18643068ecd006e327c03a814318f122ee457811f0086183a278c4f10bf50eee32192b3114a0b3c31086e51226197462f83bb03ee3adc1f9c02302990eee45283b7256621c41dd93230fa50eee452891323f61972181c2cf0606197412587db0c42243c4078376860734e47b642cf99920fcc3104299802e0b3c45d40ef82f61c440da80ef0a8201fa125c823184a22341dd83bd152e2c6c6648c07101e22941db84e706961f5441a8cbf163207dc60a890d04960a6424c891d18a206bc581815d08b623940528043023d0a660fb87d5152e2c6c22a8a370532135499088af185e1424585915d1da605740d88ac28533076c0eb81df02ba06c4906865084970edc452888d180e0eec66483bd152e309458d84e7106a2c6460a8cbf031a20dc0a6884f109a0f0c6308017036e27c4125890d111a0ef4452834b1992247458786290cde0c0c35286fa84974bdc3998cbf0faa21140ed81df123a18a4457887f123e4b9c03d8299049531861dd8cc9111a301c45283bd152e309458d84e7076e30544229501115e24743144c15997e07dc41b834b152e2c6c0208b0f18c2186460a4c61997e03f40fb815d19d23b343e9877103b6290c0494c2587760ef461283bb077a2a5c58d83b7114a332422a845b1606314665f81f708661f4a612ca9711c62c6a1ddcc07111a22941db8621077620d465f865d0c2e309451b8c2d800a2352612c1f70696203c72a8498983705d4328430383e223c409083031f1a0782603c80f114a20d465f8837104624246038c1b184324743724c1b914a0ef4604c91d161d301e959814d031a22343ea88a50696301c66483bd07862c6460d8bf11812245260dc8a503ee4acc1db8c159616303665c8ce708aa2c0c94584989813282458984e70f720614467945d267639a417189f8980f0edc31083bb0c2e07dc5fe8bf917e245d42cb4bfd88aa116c24c928b11a92fe63778b80916b005c3ea89cd168a22d469285ac97eb14fc4024bf18e663a825f1c07502f619425e9c19114c61a043274bc18d022ece29f86c90c9d2eb65ef80fd0be52e9e30e8c34973f1aac5cac65f1c352e3656b8b8b8a72193a5c4c91311490e3e48e88a4839b04840f8838f039a1b640f04b8782f601fa45fc5b72352011c7fe91e51bbe31421e3c36f078e22fa50aca3708210cc6083865086470c8c198870c9187230c6dc435f86be28525c2c73d0a0a12f2340c6810d0a01d25c1c05105612dee02583bf05251cb69fd935c82d31cb40b44b718f8e0fea474c17b0fbf39f408342f385e60cf464647cd88c224ba319c1750ca512de48e83fc87e70eec30b42b9896e40020b4c72f13a1059e1f983f102d2059c3f182b90c9a23a435e892e803f0ff448e801e8a7714bc34e401f803e11c492d434da5d6137472c861925d647dc2b58633287e069c128832e84370e641ce825707cd031648d873311561f1c7d6836910c2094413f834d064a2dc200fc21b0f9a14ec0628621101e165400f889f1cb20a5e39987c7214e1dca10dc7cd0436189429d80c5052e18823d5c8af22590a5e2ca8733101e1f1c3b984bf052e3304222cd5f0c850a5e372880f0cb219bc32e88db088a0ff2062c53b0f9a1b7c062821b003e0a5c3d588d4858f195c32885611f9d004e1b5801719f6004c16347cb8d4a1b6456b86f9139a166c45a47ab8b2a1f1c39987ab115e294c7f647ab8c4a190c43885af0f5516262c4865c8f57226c3ef88e0852f007c098424b83ee39420acc36b1e71007e3e685950a760ff4407821b0c4a2dec00f86430b5e165440787cb0e661b943b984bf12264d4432e401f88aa2d143e587331d42005c22d88d504961dd43e58279168a1ccc75080170696246c14b82991c1e1414303863111e207c40908433003e0562125c8af0f961ccc3d585050a5a092c707452d869614b40494b7b96f62e0643888e496f70d2c2ca880f0f961ccc75088e3108a2dc62b48892968b1f2c399886504f6)) (q (ReplayFast.packedGroup 6 0x36f439880190ffd301e56c8c8f15c92e566be9268964b2b840c346c1888e23d227ec4fd11fa2d2227ec4790d824bbc27e83b7164a237646e8fca964b10ec8e646c1aabe0ff2278c6c109e129ce0e58f4493ef01d471a85e3035e236a4aec53f0c9d243e0108f01186e01c42a147f78e6e4d746cb80710fee151a45ac0b7247e1b92446cf61172d21765b28bef0eb11fbe3f987ef109a14aa404ce59252a024239fc8a10e861d04758438f8a72202a181c39918ba3962155c39711421de49fd8ac282af01fc32781d91bd505360518bd0807f05ec35d8f01020d00de39f812b256600fc01b884502ae0e3c43888e0806f00fc0ab838f0e7e04ac95988a5006e053431089130606197201bc03f006e223445282ab0b2e0b3e9368d6a85570e3c39f812b007e2294489865d02ae21c437292b30c86188462f8037059e04b444683b70efa0aac3ea890f1f6e37f487983f319711eb693688048e7f00fc4528b25007e2294167815712124acc096891d0c861ae45ca86e482af229448488a5123a055a1dec2fd12623e144ae811a82af00fc1db88a5111a0b3c01b815706ee165c489865d2566188462f86e5077a0aac3ea890f1ad23edc75983b91cd224f487987a88d7715043a088048b1732f473884eb09de24fc0588541178a29ca244c65d18be14c43558fb71ad21a847348047027d0aae1a582ab1125039e3ea80e6877b244c372865d108a35f442e800503e2048446a8a37077a07840c086ab0f590ef635287ac85570d2c7c988831012345415586bb13ed0dde1a587cf115e24746ab855d1ea632920abc03f006e0b3c44688a5076e007c1bb891d0dca301c489865d02ae12244e688651cf604842348ad7077912261db88a5111a0b3c01b8377180e055c48e88af0f9e0d2c449891f093228dc2448e0f0a3f1cfc6e944998a0e147a244c9130f9e0d2c45a8a3719f6005c24c926104f6024a0abc91d122622bc3e7834b03e22734449891f092212241b581570b1633ec37181070821055e3e789cd112621fc45d85071ea6055c45a80732445301e452803f11aa188448980050cb90dde01f862106ee235400288a5007e2c921bbc03f114a2c94959803f0b2e229400f814d0c8a188401b888d06ee16543ea8c2106ee165473d8e6f0d4a233432c866f0a2e18921bbc7270f6a0dda5fec8a10e82041c20a4299886a14e48f7807f0c9e076414c4bf9859651a451b864b1ee12fd629f8a36978f19c4336842b114e26425e0ce7117121ca44944b899ce21e1c3c28273178d299e7388bc70f15222630e918711112456399851723c2193a486c61d266e2e9c4578a6690db14fc34f8bc0877b06040f0424ba30e1cec3c088050a7e150429c8a37002e07b694583d483c70dac31540e796762d3c07981ec807f0e3c1de80e716062e2401f824b0832223454b8037059e22941db834b03c628dc47889cd002e22d413d913713ee024a0f1c88d007e1f3c452834b077a0e3c0f180a5161e092c20c8037076e218c449859b10da396c24c486d877a0e3c0f18b0b161e2a5c3708b1a83c70ef40738b03007e00dc167888d114a078c2348a370a0e0d2c3e789cd1126147e2c5887e886b1cec4368bf483c70ef41c78b0f111a2a5c58d8b89163200fc1258419006e0b3c09688a5076e10d424c88f103c627343e7889324da166c5cf87010dfe1964352864e886b22341a588a4874310d440240e78742243412583bd17122c642118a09059e04b4452891d161e19bc48a851f121e133c3df8c05112a54ac073451f807e22941de888d152e2c6c5c48b19074224341258419076e0d2c48e80370f9e2c3c337851f0e6615a4ae18892922f1b5c585451f923a2c3c1f48863285a224c24c859b1d710e861de8a971636116c16788a5111a247401f87cf077a2a5c58d88e50d4a029430c88ba807f0ef4589803f0f72245201fc3bd152e2c6c589803f029a44341d09390807f22341de8a971636092c16788a5123a2c3c01b812d050e1f7401f890f0faa1cd44898b19173e35a473483b9125e24cc02689e3121a2cec52d8b4f122a03cc25f84df0a3e1b6c27a868b20f2245a4f1c8b913ba24bc337923f05e20cd440f90a313e248d201fc7dd077a2a5c58d824b114a24745878a09007e24344898b19013a19bc91f93a91ad239a440e892f0c9a108c19a403f877a2a5c58d824b059e229448e8b0f141200dc096891316322e7c04e93a91ad239a449789e3007e211491883a18742238a4f1c8cd13c619d417689f8807f2c3c504812d1196207401f864d0d4a02940c684230c322c0c7808851113a1d045334851900a320c21ac53900e9092e1de8a09152e2c6c45284350496243c1c78b0f17f22c4c429885112262c6404e88cf11a239a440e8cfe97f3092c48783bd111a229401b8435108a244c9368b191a9235ac0a649db919e2344734881d0cea2f62444d3371a65092e44687d5059e092c01b8b3b111a2d3c0798435108a0ef454b8b1b114a0edc1a58893123a244c2cd8b0f1632234432c85e720f2137c58580a51cb6303228bcb3b169e0cc221ac38f04960ef454b8b1b006e22945878bcf1606145c58c843511b639b43444517877a2a5c58d8b0f179e2c0c5048037059e04b446488cf11a2238c4708e690ab6196427b867508c21a9435a892f13f2307440e8651029a243c0c08d7d0e6a) (q (ReplayFast.packedGroup 6 0x2247a041258d12209446d82d9250d00ce5a48125006624446338ef2824b006401981250d1252ec0a9403396920ff40d78911104a00cc0928019114a055430c826104450b865c787bf16a1088e47088450f022394416845511b2088a130c6190d4a1aac54986bd0d7e08045128b8f161e37ec5c883510e3e0ee46c4889b126208d453b4155803224440d788250fba00cc464815511ca2384a0c8455108a089c20c928711b215242ee80b104c22cf2145cdfb1bc5098645293ed160a2cfc59a8acf0f7e3a1c1a891a11d1608f425f864d156a2a243ab41af87fa00cc0aa88e1108a011c4888019024a22940d78b3d025a170c5a1902f160a2cfc59a884d0e421efc476882f1ed2000c1309079193e196425f91630eae24c453b921284c322bc30c80d5155603f4a0f88a310761b3c48f834f111e1f3c1be9439064210641824201915e4de43078505154e3c820d7c155003224440198b3d114a4fb447088e5008e2d0c5828b3f166a21343df8f69105e2b3c7438463027d05564888c6700672d2409280190d12054c36c8ad702aa00cc1fe41558d120b445ca88250a724a22019c019024a1a240a986d50db21a9401985e30bce17fc84784e3170e219c41d843d080649f445181071d7651ec8174033824a006434481530d4a2c1401986191eda03f4433928709b203cc553902e8067035400c868902a61a94452828b09c601fc2928b3f231a2d0c59a8019114a2384426872111ca1a241f487bf105e0d4423182d5040200ca0a9c38b0ca2193c30c828b067504965a4812502a63c44779415382a609845a441538d1204944888019104a236c20c8e33035e112c70c82f705fe111c2f385df01aa2b0c317854102a60554079874317ee21f415982eb13f62c0c452838284c32444092868905c218bc13085e7211e1016a5d864e84c3006448888a50d120b842ed80fd10763bcc34480a52a0e0d4c16a4125824a09845a486891c6a10f448884fd107e211422a822284c32d2409286891c6a0b7c32c891100320984096883f09fa237c18d8b0516862cd459e840511da21348b18f690df624f40ca87a8880b229441f84fd11be2c1459a858f11da2cf48b18f690df6065c5f2412592220064092882511b64a1c21f82d90caa10145cc8b5d16fe1e7c8c185b7175621643f287810bba3d2c84780f30bcd101616c883f09fa11544228d4f0bba0dac2ec85e30bce18bc847856529a61f9416884050a1a034c2cc8a4a8bb3353c07985d88bbb1d0429b88048bb318bc102828b2482431c2ef81e1211e1594a6987e505a214344ba42d98a7201fc01fc03f030235f2092c3fd169204942ec85e7097e00644528b0516862cfc3908b350f7e1d6c772880f11b610642c7837505b1176600c88a501aa176407e88670832163a2ecc91104c2049600c891108e620ec43385d90bc6179c317908f09c649f432781250302041c9a386a51c924c643e4902f0baf1f3c2eb45d9922211cc433841900320354452858e8baf09e434e458f960a0d441be447382f6138c2f385df01fa18ba0d7c1af034a11262f3908f00fd111e847905d101510b6363838ba122193a1a0c1af034a138c2f342478ca2138c96f401991fa00640088697048e4bc421d8b4912222372184c20d1331091e47e824684c3098459e42479222006421d8309048d0bce6478b3c848f091c00c8011087645c434b853926e2193a123c911003210ec8b88473003210ec0088697085a244417984770892111c98088af0a7a0b6c12385e7211e138c26c81570c9e1d543ff8ad7139a0d045f342478716091a29ec8af14550bce31782f305c30b842f144fda35223843558b7289c701fc7d1865085c32b0c55885de803323f431a8e35003220cc5dc86970d321a2434984fd01fe1b04029853d0b1e4bac30c905d211e138c8dc82e11a56048444f910e8b1f45c441f8b488a7b0d8c94e82cb131a02849c381870a862e5227ec63500321a4c5dc868918120c22239c8c516790b863a08d7d1dfe48f429e82c5002d006647e8018804b11cc0c340198c6a2ee434b86991c6a1a243498659003203fc01292eb09c60b84184cb3d22e22312170c363281e2c944c64025804a45c441f824d97622e8c5bf8b330b6e4ab2012c98d0f2e059422a883f17322dfc3cf8024848f313c45140198c6a2ee434b8e3505c200642eb85dd09c60934258889f1fd10066170863517721a5c71a86890032091c8b8824d1cb20c249f3424d873a09343d14309970a151c04c858f1bcd091e5dc86971c6a062c5f940198c6a2ee41708e350bb200648b893e700a222bc6278fe90a0a3964048824d0e621f3c12340198c6a1a4c344805100322cf49b386ab16910b8631a869317721a5c71a868909fa0c242ee84e300422fcc8b887a3069e0b8460347a38f460e725f9c363281e1e8e12987fe861318d4349868917720c2431780510bca0064179430986121e7c59c85b71c2d1e7e35386ab16fd0c264de88ea80330d8c00c42f3a2e220fc60382ad973236d45bf4019989e228c69c8e350d26062c179801901221cc43e782ad0f461e7c18484bc8c6b2fcc31a483f991e45745b946b38c5e178a31ac3fd18e22cfc59a8b4311b61c843df880f0eae12fc31a85e6885b004421d883f09be1acc21685e6982b31bc03a4c0d9db649741ce4c09904a34d446c8e3506c6) (ReplayFast.packedGroup 6 0x16bc58542f38b623af2162c11722d9088e6d78cd70d4a083e859864e835724940d541bd8d5a06f437d41ab92b624f408d8a9e831f0aa46eb889a82bf27442e4837e82071c9c2c640078b62173426485cf18a60b5444d8359000e25944d9818f0969004647e80108067196c00cc6ab0b62458c53e81ab0b9a18f402390db093e20f2008cb49041e004401987dd122200645088b37167a057c58285b10d563f341a88daf22c6226c0818a7d0e561ca4495420f969200444888019041e2cdc59e815f163a16c421d8363141d083e008891126e60bca008c01900660044162822312222c7410782ea898325445a28aa28807216420142238e6a20944158edd0a724fecaca8a7b0445004600883fc858b00cc41284c10066209401f92870e220b142a18ca305a22ff49cf4543a50e104c165822311b50b16412803f250e0b1432b82cb0a824aea291c5850e89130634682d8858b150c32882238d1e01d210ec419023900465a4891100320044452850d043a088c8b88efd166e2cf459f8b05163a2d0438f83ad1e7a392c6b48a808447087400c8911002222942868033166e2cf459f8b0516820d44111846108c60a5e38f87b31ad202ac44d8a591279098635286b70ca241ec32c85ce8447209447188e5108a1a9435d878106621a3c346807510a24a1c1658bfc843b00644888011114a00cc3ee877d043a45c48338ef304461a942f58b3d163a1adc2ec421d8066209442c873b100a14e435d803f230e1e04428836b250e1044651868f0661004601989110032004410e8b3722e2284459e8b3f163a2d0438f83590772239444d86b50d621adc2d985b515020ef41e1808e800f22647d98006843b209401f843b0c6e35bc347868d2b05004601988251222216439d843517fe1aec40385391cb20044aca868f0c8e192c130885105920bd41628477073a005c07894e3040a0782019c03307f906ae33681aa820716c42914033969200cc4888019166e040c59e86ab205d040e2d88103106a244400c8db9097e057c2e6403380662d0a068d44315f500ce5a480330a8a087439381031de61a945a088350f8e36e466088af17e238240684033820620d4260821d112a00cc4528727052e2d022a2cb49043a1c9c2608103106a2d046dc84bf0a8a45c444b8895106a24442e690671de619643f5950711b610641f84545912a20d401988a5052f2c1444a88351ae236e411684bf21ee173420c8d50806718dc32c868f0d1a173c0198074843b2d2410e8b41108e419c08188350a8a0db4575421d8982040c41a8d710f8e1ccc6dc86350caa33044578bf1043a382406886a50db22b5c5098ef3139a54042c3916a81a335c410e8733106a193c32b868f0d1a034436d82968cab2ce476c8b048c6b20d46dc84bf0f8e246c2cc891102963bcc59c8d0d0c6d16664bc8cc0880722bc47d410387fa040c5a44375880620bc39080ab14aa226c1ab899f0ba20dd49a0458d913628fc8908fdb1769149e39088150b19148e2e7818f2191040e0818523122200640238b37167a2d0c59f815f0a4e3e2437c9163181d040e2918103205d163e5c98e6f1721040e59f852316861c844888b3d00322cdc50888e1008e3bcc734884d00aa24f459c8103114a2c141a8889b14b23e64055458d84721d62291c91118ce00642c686b50d6e148c7068a11166e2d0c59f8b41108e1ecc9c893e506cf2a041b345238b1e163435b86b50d621a94488801914222cdc5a18b3f0a462294582859911c61c842308351116e22e449e889b12be26dc2d98a591a4608d48c682110ada41ec1d84599966e2c1459f8b430e421adc35a86b10d4a237c42788b712be1a0c89081090b32046a291cb43122200640818b1d22e22f3c59f8b37108a0c7449985d907860f04aaf8479009a1f3c43f85231669100e6a084028a4713ac29145d99eba1bc40848599825a1fea2c7c911029516364888b3c820714f4081843b107605ec87e45438d1a2e2a015c02d005200ac8fa8a088a1b23b450444c180322cda252c4cb09820d7c326444b9a8220bc7da8a550c9910fe1ab899f23661d6a21ec23b0b621c8480d835506ae20bc3ad83ef133d100e417864c87df16c433393ae8743169480942239dfa00dc8338ca1166e088c59c438596d21c845b2433b83021b343284317966e2d0c59f8b391a6e2c12182c6b91b5d0bfe44d91b3188d02ce2d7907f1f7a21a485e80b280ab16bc02a42f78d9a005a16ac5b11f39046636181191f79098641883a0844f0b4c1ea42239cce3ab40a941258cce474a050c1cb129d00ce12c8bcc80330ff447e89111692028459e83ef01422c744888b4900322c14452813106a600cc34488350faa088c46d841906f608b47f092ca81432cd4488803301422d0441a8b3d169200640928e6d191e409c42284551686353c1138735250e137c1c24125922200cc0508b41167a1ee441a8b4900322c1450888a50d12049446d8b4327ca4a1c6b489271cde32d418b81cb09be24c4277826081af035c085813884c30b54093c355024d062e90a8b72814300cc3e38835167635c46928019250e0dac46d8e3503162bcc17d82f519821d940508e39270e4c82111c7c7106a2cec6b88d250e661a2446d8aaf05fe0d040d289f70e9a21643289347156e1a720d7c58d0a8500ce47e803282ab002c2528a7882a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c245b28bef07922dbc03c801116da02dc09d8b64878f229449c83c6879300443778a1916122db45b38b4b009a2d7c3d9800516422b145b4855321e613fc01fc18d0a62109c75b86c711a200fc33e404d8f664ea42a990f309ea48742dc85bb197622642ba8bd9125e2a842878ea712660f2402645758d8623940e38e4089ff4a3c5ec449f8b7216ec032864d134a24fc2699290847308e49b0430982f63adc01f42398dde00c49c78e13061208e438f8e1300ba080401b80aa847328b45aa84cf04722254392872310d2265c87989d08613004470986ef14722d6c78f8ba90e3e08e66ad823b046a08f417f889917b62954030893313722a7488e819f1c020132100d0f31c0a54ac3268a55087e226a08fc75b24d60bbc184405f8f86017c11d91771f161c94391807713a1017e40e8fa6806312dc483857b047200dc08f8031025a017c30e843d116610ec00282011652150c27f4201847200dc018805f023e10f4459843b040211445ae8b0104763e9c6238fd9119643da100c61d115e04b42a186c708960804084891d217510ee0088ba116b63c7c055843a887b22bc42c87cf125a147c486443b80222bfc73b91771f4e311c7ec917321ee156c17889d080bf08e401b805f08762e8c5ba91bf1db204646ca952d0ec21fc46b9443b80be08e401b850d21e6381421d8b7f1eae01dc1a88ed91cce052221dce0521e6247407243179ffa0a22072cb390b5e03768df8d951ffa1ea43f8893c80bf004411c8037006204b45be8ba128960d445ad8f1f0f7e357c878889b0ba21c8c07280dd00be274411e90f705e21d7a11cc01116322c6c5888a09006204b41ed8239115e1874363844b0402042401b8f5d160508e60088a09025a2c6458d8b0b087654b47fe807704720a1c01b8b070f7e133c18b881d0286233a11ccae7006e00443e08b1900ee2c6c5858ffd2a5a28240968b07099e0c5c40e82390ebd0c5e400814912aa4484517411f907a00dc018812d062e187421e80b7023e28a488c8b2907b613fa08fc031107a00dc18b843d0c3a22bc096849f0f9e047c021844b0a8714341ed443d802218744578baf0c3610f43e7811f00863104225c6c70c1d10f60088ba1147218744818aff089610f459884ff8d8e080218bc91d062d127e05b88b317d23f1ca324031920e12dc008803709fe00c450c8b6515a62db41a88b4b0f7e00148798eab16422cdc49c8aef250a1d2c6f292bd22e61a6220fc01116da02dc5b28385027744cc57791191aee2c82018c01109fe00dc09d849f0e7621640188ba115b6521c0718e01167e107c594867b19063b846a786810d8e193c2a08330806304ec24f88590e7613fc45780310a86280400283db159a2b3c2b6c24b1fda13a42a6c5411709150e39d88af01c600dc28690f31c0a4634451834f1af2172444d85b514aa29a432686770ba900c60088859115e2b8c78f80e300622bfc3e7892d0a3e355c48f93371446175496487550cf9127e00884ff093e28a45d08b9d17462b6c05b9119119e48342128427051e12342b6928f0fe220e4326831d130a2384749854c893f13fc01b849f016e14344678425084e0a3c33b864d1066195456887bf06e9127e00886ef14722ebc30d8ae306a2038c44d85b116b61efc6a0882f1f86127c68744ff802200dc09d88af0dde2c645888b1b161220f439d8859160e1efc4cb84ff0f9e247c4ce82651fda023c58144ff960e133c3df8acb141217ac3be8ae70a86271c8c284eb0aea26e44dd9199134e099427f92bd0b6608e4a7587a8907b2c1c0088b11163202dc7af8d08827712dc09d857b923a2cda09dc011271e00dc2bd8a29174204ec5d1457ba71e1df42bd883d15ca13140188b00907b4e3c01b883d0a1a3814879886701c624741a8856d16721724939486795aa46fc08c81491db120f60088f1f191515ee008857b107a2d945b4838516da20448998aef22322c8449c8316907b20f44338ba317623d5c390921c90cf02dc01b88cf0a1a1094213828f0cee1934433813b95b62dd42d781130275219e4198adf1a6e2b52419c0e3231a29542e88a35106520f6008861b289648722bdc011163228245888f5f162a2c245658b0b087602dc08991bf23aa233c93985f906b20d741ad8aad1a120b8c2bd87f2907700445a3483580222edc5d18b0127aa2ec2419c89b23aa0d541ab899e90632dbc1b68b66905b2ccc415cacd0a3a2c8a225c7210156112c79e45e184761c84293875b1bfe0dfc266841d0bc236a2412c7c30c89202e7e6899e8f932bd45c98b9906da2e423a6c74d17451e8e35a884d11c1020670680808a531aac470884d008e196c2d88f61219218f48b18fdb016a14a45fd4797a6ee2f3a3a6cb8f198a2ca2008c91300211d160bd8f708d832e4462b8b928d5b13740bc469f8db22a6a34cc26717d91a5e39a8bf90a7e1a7a349c48518ed1a3e4988a77129d0ef61ac871f08ba226c89085b307791a369a48dae8cdb2b5c336406d950616e42dd806c8d13313c754467d8cb21942063c0c715b119b64ae86510302005a32acb9d16ae36c4856464b96522c846848b1e8c6f541c9f546359b5e4faa2ecc5eb1b5e2f3c22d86a50bb116363278651156651620eec50503b9161e77b80d28a8b29343ab454395962b9c8bf8b06896b3d7408580ba893f067c33e443b9612) (ReplayFast.packedGroup 6 0x499205ac011176e2c049d38bb10e76216440788050a4a1d2c8798a3d0a6220e44c5823b0b860a545ae874b21e614c445389671002001411d91730096049c0018d2906f629dc46584ac805f03b40fa82391166233432f802f15ea2474575402f919a19ac8dd866921e619343d4823b22660c3444a8a89251e330c49e80b50d7a00bc4704239802207d4076890315fe39dc23a875f112a225c39087250e4612fc69490f904d60354131823884d700442668b5a84c700443be803105be098c5cb86ab251e248c53e426380221df437792010bd22d6c03b83fe847300440cd8a39107219344c28993127e10ac05a845b07f2238c18a82be83eb03b40fa82390de61df40158aeb0fe2098a11cc011168e07d640780ed0efa00c4459802b047202dc408881d1036001429887f10e761ea41318ae910b24a3c8c3878101462a6449e827f08aa15cc00b81f515ea197c7e441f58efa2bb403b8af10d9e4cdc0fa812303c1098e40e8531103620e44c5833710021ea4408823b051a46849478267119624f453b86bd14f908e6008802b0efa39dc1a8928f04720bac5cb822f0d56204c2ac855b14fa22543ad42398022330c8d0819b05e24a3c3f88aff101e1df411c8b5b102615642aa8077175e2a644e38b7d291e2b8c457826b111108e600885c3156a20e4400872113160a545ad91730096049c11785e1113503b60768b1b04c62c143e7828716220d2c14b80111622282458c877d047223344678659033e247458786731cd20c6c16f82ed243637643ac8b03162a225c42c855d229e092c03a8a9902f62e1c22a83558ffa3dc2131cb0504c6004458c88cd123a13da18dc7a9155a25dc1ac845b011e453c160827484c70044076834b0f9e2c6c5888a091632203c05b881b194a166c48e8b0f09ee1aac13142978f7e2c1a131c8d11b5e1bf40cb8a8481db2c1400880ed16222b9c3e08b1b14122c643be8239119a233c32c8419033e24741758b0f160619cc7348aad05da149c1868b151532216422a824b1d6e05ec5c387fd082508e60088b1116321df440780b7102221641258b031dfa057e22d89f51ea103b60088b1115ce1f0458d8a0916321df401885c301da23344678e7b0cb213dc334866b160e057c585861504720b7c176921b0a4e293c17482630ebe2c0c58a82651a0e134425f88590d9e2b2c07985e8847308e455640ed80222c445738b1b14122c6401880b71022207440d80ed11a20a5c1758b0f150a0bfe3558dfc852f00444078a0916321df42e186ef160e01dc58588af04d60a5c211819703362c0c4f2888915950a5e542823982621f62076c011101e2b9c5048b190efa170c46584f70cbe19ac4008b0712aa01dc58588af04d604c456580ed0fb222249494131809604c2100c2d10cd906ae03b831d2351063e0cf87591e120bb450e415f80ee4574293845b155904c63d4880112d625549548dcc80ef16dc8ae91a91ffa282c18d815280bf16c40c74031806e01dc1fe8909002200c403b86e50c4a191432e866f0c42165402f85970f6a38b460285b30a1e06aa02fc011006201dc37286250dba1974337862100be04c40af81ad06ed057e008828f0cb904c6008865d0dca02ae8a9864280bf0044312865d24b6191436e85950e0a04c402f88d502be02ac2d8873b10b222bc2b641ab80221974372866f11a210947028595231a0f220afc011116a1972055c01106a21974372866f0c8616bc8a24077802201dc5848b6d000a2c841e3807716122d940188b631696107c3ee807916de2cdc0088b6d161243cc7598a191f6e1ea44f089891002001459087bf12722bbc9428295061a45cc02589f9024e1e748b1837b1196361203bc037002200c403b8a2917424d145c78b1116a6381414788d1119a1f7403c842517d62e8c265923522c63f242ea80e30fe227c203bc03106aa01dc484815e80ef0044018835502be02ac11c8e13099e00ac03b8bb717522e5c38f8d9b05fe22645ed82970ce2458a0afc83b1f3201da055c03106aa02ac002807705c21efc337924516ba2c7c14788cd0032057a03bd0f300ee00ac1004077912e01da055c01100620d5451c8bb716b63c7c5cb87bf1f1210ec05587cf1cd201542f585d916620fbc0968375180a3f347e485b303550dd600888af147219643388375175e24b433643ef80220d4451c8ae317ba038c700823d178e175202ac011172e2edc7348a3926b601545be435580222a5c58c8a09161e2c6c583866f247e133c6029163103a206c46888990baa3f240cd87a9229e24f211cc239025601e41aa80b724190d5600885b117522e5c5d787b30cb643c441783ef1016173211cc011087e43cc702823907da01dc10087b317224f5c5d5923f1f6e458c7e4913b0f42038c5f28700840302ac100423980223814879889711320d541ab8239133e1ecc9eb85cc887f004451c8bb717522e5c3d9871f0156366c1a88297113649bc35b913f22c6295482c86710c9901de44a872500ed057e407813b90b2092a03bc72300ee057a018c13b0b2a00c431286210c8a1b7401b80110b2e1ed438f865d18be10fc2da85b30af6311c11a89290ba208f41e486771001174633c85d48af7004432e843f0b661ed4716850f903a206c05589d0887f1ed438f82fe879316d44cf85d4847302ac44d90f31c0a10fa09dc0310472)) (q (ReplayFast.packedGroup 6 0xfcc2c186ae826f00ac01780ed045e24743e7834b026e09ac1aa8031115e17ac3e785c321e623347db8eb30cb20d4473487f107da19343d4892f03061ad44708845123e147c0588a891136253425087570f7e0b342338b5686ab00c42e18a2505c2233432c8ac514fe119c5c94137923a143400290f3058223344678659084e04dc7db864d0f5239a43f889f9125e060c35a8ca111c211542c186af16462de409d88271d6e2e1c0bd8354826f247416088cf119a43cc28680310b862dcc05387f10aae0b845a88ac5031e43545c9889509d623dc09b42c186961f3c40780b70aba10d42d68ca4845f0044076802f005624741438031172e0f241178b5b0f7e00443f88e690efa0b0459883e50276119c3458eb687cb004430d8baf0eb21d5c41787a3046a130c266893d12fe26c415e87ee8583116c0478ca10582289a117c011005e00ac076891d07922e5c5ad87bf00221fc4734880f115e17ac1a887cf14720a1c3be83e5166204ec5d788130f4608bc044822d046a25ec296827504f609e449083ad15ae042422a86130a0a383c96443e58fe22f3c22d8ca115321bc4497882f1026345c32643c9802203b41a8834b0f9e2e5c0188b7d26b636bc5988e690fe2238442283c907be2d6c83f80ef0f7e0f92077c13b104e3adc945868b03ee03ba1f2c0111472186c5d7875911361e8c11a85bb17f50f7e0088b7d15c627fc6408e3c879300444708845166228e440783df0276224c0ff823d175e166c2ad831d0dfe06643264137a3763ff464e893d289a1512015c031005e03b40158af7123a0bac59488b300222e8406f8b8f0b86233432c86730cea233c212813708ce2e74947833780222e844678425119a19d43398a290f460c3c19f85331ae504de51488a712ae20e44c5864d171e2dd49a48047066e0f2455c85bb046236940748295026e32cc68385a287933ff464e8d7281bf203c09d80b680572474175802f01da0f941e488b300620fbc4668659119e109c21285c3005610ec41c880100ca28744c289a3136e107c21f875f0eb212fc44b80de887f08ec11a8ee9087e119e09d866d104e3adc23382d10e8910fea328afb0e9e130c3d187ef0a560af44278c2a883f36ec72143ef915e203c05b881d10361cec09d8b2713f62834451834f1ca60dec3f887a911964a3c7e4893c879300441758031005e03b44818aff1cee2cc41e484751f4e225c30d84bf1a5204ec06a8eb70d16179a1e4c011166228e4407813b07910f9648e82eb005e03b43be80310b860fbc879841f119a233c0cf83e50f7e00ac21d80a70c9a20e41b289df13162bc411d93a7052a0c343ce804b13f110ee7db874b15e90d963df88cf119a067c87980a70c9a2004358907f024e0d943ac8dab06fd0d9611a8ab906c90f9646788cd033e43cc21d87c1140a2bc457a83e51f6e19344d3843f0eba225439191e4887f08d43a4837186e22ae444d443b919e23340cf90f3005610ec578823b0e963134721443b919e23340cf90f307ca1d7c7d38757046a0dc457a88950e463edc7fe8ac087cb067c2ab80a710021ac44d1905b07c9107e879877d101e02dc408881b10b2092c5938b2313f6541c5748c651bfa346c02387c11072262c4f382950f3a21544fc8cb3026e330a1f7c011123a0bac01780ed0efa39dc5be935b11c2011c1ef8475112a1c847fe8c9d02a50f7e0088845166228e4407824b07932ebc1bbc81304c70d4411740b5809641b2017c0b5167e004401780b50f9e2e8c5d0834b123a2e3c0fac6ab03e902d6008802f016a2edc26280b704c600445db83159cf62e62131c01101da13145d88a3d176e00c42e186ef06ee2d7205ac011016a00bc07682630d521bbc01885c3062a18541ba8a11078f2cd45a183778f7e2b121bac7cf186a22bc42c8d57125a147c96493370246183a18ad0f30a620c544668a11167219a414b85b7235245745398c5a862b204414bc77d04ff05b459c4263816a03b4017891d0f9e0d2c13187bf04fe0b841358e7a84ff0d2c3e784fd107e237c0fa8b5084c70d2c3e7891d21e614c43be80310b8600ac13188af04d623344678e7b14fe19a420c8ac50f520d443f8928f172624f433d8859125a353c2b9891f047109ae40780b7194a21642ae8f53053d098e27e883f11be07d4562816d16e507d673d865f101e07fa0b6c5b70d7246a464e8ffd008e054a05ac83b0022354c008802f01da1fc49478351016a1f3c51c877d123a2e5c3558c8f1cda36bc22a948f108a07d45be88af123e147c0588b5b1ed2098c0b686610df6065c0ca837c84c700443e788450a3e1df411e882f21f22ebc0a98419125a15cc11cc3d5002d05b626388a70c9a24f44b38a890afe05b43ac823507bd07d664786ab0b6e46040fa8c9d02aa22fa0face0b00ed02d601780ed10760044407891d172e1aac1a8834b0f9e28e4736884511264a3c6d7859b16b63da437c822f0cc208f462d8ab4805f03b40178ba3016a2cfc0088ba1119a197c48e8b8e838716dc0d58a7322b902d659f8011174202dc39d880f10b2201429285310fba28a43be891d171e197c3558e6d0d42323c320804717d6070c2ce8152805f004407680310b8600bc5db8a3d160223bc11d853121e61d2c41c88011316268c05a9133119a1d7c73d8e43052a225c32c84bf1732012c6948ae501aa) (q (ReplayFast.packedGroup 6 0x3ff47684027807e008c5d582f71132453c01885c3004600bc589826d0bd643cc5168b911f6e3acc45382f7004e1ec493b834b03ea401400287c10c9a26bc4be87a913c225dc13a82bd025e1e74041412f912a20443f984ab0fdd020e5958a2d0f52256c453889903062a646938ba508aa0c241d880bf0236170424d8cb306d604bc20884191d89009e2f587f121e628b47db8eb3114e00143d489e10c9a25840419005135e25f444a82bd004e1e744088ded1bb21fbc1458934804f43cc5168fb71d66229c00287a913c219344b08083200a25dc4c4802704ea256c44c88951a4e0ec405f811b0b823f547e48cb30eae04bc6f740838d5639b491585bf0cbe011c42a857f0c3e020a013c89504764f5414a913323420c343ce802711963f2217bc0310b86008c0178b1304da2e4451680051f6e3acc8798b2b0f5219344f082f706a2226c38e8e0d0e422a24184879d06ae1ad43f88d2686af2384a0c884501621504406865705a22b5a17bc6ab2456197c3ce8a7c84db28b45c8935916ee37f47db90f3008e200432689a300c2225444c85b9157208d4001837b04da1efc2d184d31f92232c3ae426d913237f48798fb70c9a2ae411a837b0b6e225441c89e7008e127c1b28dd90f3a232c53840619ffa29aa01fc011005e008c01885c316322ea45cb8bb70f661c7c2a98d9b04da17ac17b889924de0d5c1f4803f13ea22dc45c8089200a26dc4c282bd06ea1f74184806124d612842e080b9017e0df4341841908aa1c4420980b105a215041bfcad70cad018600887b30e3e154c6cd889913ea22e44ee88b7200a26444ab926f147220840308f090aaa10ac1be80b91b52003c25392350df232f41bbc12f11be1a0a1bac011176e2ebc9e9863b094e348a01fc0110f66366c38f8553172e409c734803e86af00445d487b305ee22649378d9b0e3e154c5cb8b311c9622dc0448967130a523c0478f5d22ea323c1a9c2710b2100fe2de803e85ef00443138ba884db00445db87b31b361c7c2a98a3916fa09b42dc85bb1c760bf4161ca831c6109b638f889b21e20d5c0088bb714722df41618ffd14c100be483802f004600c448e826d0f6601745a487b30dde170c17b867f160a00145628b1d16860cec184865100fe1a94364854111ca005c1b5848a85ef1ecc38f855305422c1429884fe84db24740118b4084c70bb43ac423d81b603b621192d081b7486c3d9871f0aa62f64060c45b22f9013662b8eab10e900fe008871f0f6628e445c893113ba049c44d926f14ee08d406d8c44805f00440118b19005e00c400886ef17521ecc38f8bb71b3600fc02680110c2a2d6c07780110fba2ea438f87b30aa6366c0608c450eb645cc2ac928f002228e445c893113ba049c07640c180221f745d4871f0f6628e411a928f116e24c411e896714ee01842668f0911363cf4060854f0ead08f6008823d046a2ea438f8a39117224c44ee8a771042226c1458126809b00445db801116fa2ea438f87b30aa6366c14386ef284a2d6c6758575009a3d0a076d26f1041013671e88df127500fe0088ba9176e154c51c93d30c76238447181cb126200fc4a783511ce200a201fce71089d00be4e7802f271e03b4011927700ba00c448e8b41009a43cc0028b1d007e08be9478ed0809b027487986ef0b862bac11d8e5316721c7c026849f243903be33f842c81db00bc01186ef0062170c07780ec826f2eac8c8903d06a209bc6018d75038e0dec1468a4f10922a92077c0b71c1a49dc8998a05158a2bea076c0b700462c6c5898b1515ce139c98b88e108de09b4134926b14ae233c61588e307d6152a017c01100462c6473b802f00222ea40768aff1472361481a855904c503b600887dd15fe004451c8d85206a3e5c6ff8559083a2ad2017c0111cee008c58c8011005e2ebc57f8ba914720ddc6c2402f80222ebc5d48aff14720d4c38f8f3d1b0a40d478c8dff06fe1284409841d017220047bf8928804700bc07780ed004503be483802281db04ac03c8909063100be0088bc9004500ae22d86eb11c900a653b889a804700440768031005e008c5db8ba3147a00a45cc8b5d0f7e00148798eb3166600ac3e784c517623bb439081851bb2130c5a483511136193411682350a5a24fc13280bf124100ae0088bb7174643cc3df8a3d160220d411d874b1072262c5a4829501de41aa014c011004628f45d18bb7005e03b401885c30dde19fc5ae87bf000a2b148798b33176200ac262880f1602233c09b88cc8047008c59f80110052008c017822f05ee1aa21aac00516390bde3e7803101da19fc17b833b139a0d5439d802b059a3adc5c3853f032242cc00b932127e50d5637780310b8614341e342f7806203b474b91711dfa4ec433f864f211e3a2a166c61506e900a60118b3f0022008c01780290d510b06345866c845f00440118b468283050438740298dde03b401885c3107600a437988cd237643cc4678aeb026f1d2c0534029806219fc37785c3101e02dc40e881b00563a5c77e88d10ed63a9c0148a1c8057216421a86bb230e1e0417b83308047004401780ed005604dc5148ba10f9e0d2c48e8b8f004609ac4679119084a109c59488cd1cd21fc432c867308ce1ea40c18b9c8047004448e8b8f174228a43be8b752692346c16088cf1cd2008c6fe8425119a32e43f881530ce6) (ReplayFast.packedGroup 6 0x11362f380d519850cfe4238b5882df18640b78ecd27310cbe1a587d50e6a208c52d8b4f1676137c689836b25161b6c0bb832f0822014424282b0847707d44de84fc80631f540028a0d16562ccc58f823b14b600c425f8b232a0e113211dc351141a2cac5938b33165a1bb44708d691d4e061435b84a103db400c32640318faa1cd44118a5b0eea2d3c59d84df045a1b6c00280f706962c9c59991a103ea10643458179036a344c83c84951705000e0018030810b220c38d402399062402001c91d000611c4011803180060ff2011c00300620214310802324b621c447080310b121b9432181ed11aa188424e802f0dbe317c71d833e8047190c92d86e50b2a165c074823b11aa21c492d86e50b12317c01788e508aa3acc011449d8b12203c00f80df0e76216432f85b704f3139440241ed9b5e496a074ccf30dbd00be4668e7b0cb2009a011c023005d021600180310b2a021407485970dca496c13c88d503da1b7c24e862089430c746fc892e893f22bc47288e108aa211418e891f0a3e19341b581070a9218aa24ec58918be43cc7db8eb307ab1934734833f11c2238c35a87cc83db22bc3d8873b10b2355c0528ea1104a247c51b890f0e0a0d2c496855d03da4b2213cc0030c4208ee002858881d31ed432240238d5635a40238022810b000c3728595006203a42cb8085003e1b7c1ea80030b2a18842c48df51cf619646ec88af045a08ec38287cf0a5a09ec13c8ad70ca2193c19881811fad0f5600187d10b11021600180310b2a03a42cb86e50b1202140528e7b0dca162432f88590e76203c2458781230e028c6cf807d8e7622bc03e87af0dd21b3c9648a3707a902160018084893730b42c4448b86961f3c13540118022288a0bec01102f91226008888c869b00441a6447580221f2a237c0111405119e0088a1a88a7004442d43ff80220ffa227c011284910fe008849c887700446f9442d802226d2215c0110e31109e008912a83cb00440f2441f80223c7a20ec0112895104e0088ede8803004477843f38022186a1f7c011249d0fb60088fd287d7004428843e5802236421e4c0111d910f1e008935a86ef00449e8437580224f4a1b8c01127fd0d96008941a86af0044a1843378022523a186c0112a3d0bde008890285df004436842bd80224422145c011175d09d600886a884e70044571424180222ea211ac01116b508be0088b7c8457004435142298022114a0c1c0111085049e0088ba0820b004459840e98022496c372865d0efa03a400f86df003a39ec38f8df50cb239bc352864f0a4a1fb2074c621010a03a4052402380461bd2074c0110dca122492d40a5805e0c2451b86d5030502160088621185a1972011c81d1e55000e0018023167d020e0088ba11cf62e3a011c9090006008c59f40498cfe193a01fc2fd1782237c1d64023923a008a013c309005e2fd403f402380062cfc0088003171e2e845d1802317362c445148031004e4d245ba8d1b26ee211c0028b2911ca115401785b7045500be097830925163dc420882cb06d601d42a0868b00fd009e001802317362e3c5e5801100062e845d1802317362c445148eb3004e39ec350902717d6155405740278022000c5d18ba100462e6c6b48b11000a2ca401885eb145200bc097830925161c44a438027077227d438e87290e5624f449280b105160d5a017c01117422e8c87a8b9d016e238435b8336804f00440018ba100462e6c58880310b86521c0138425119e0bbc8d0402780222e8444d8d69077227d445b9005127a25c44a98eb31ae619cc4668555004e090466180b901d2170425386f9246a0ddc3c2402788021be2001c011004600bc001812b004e2ea45c8865f00f20a3a013c011000601e43d98a97025600bc01180310b8601740138b471212000a013c0b71cf62b145c940038046000c5a08003005e008c3d9805d16922c140088b47004e3acc59e40278f661c7c150822e800700440178023006200fc01387b30e3e01741508083014a2e647598fb70c9a02145bf80031de21d64467823506e1000e41c89e70c9a20043d9871f0b861f74082849f1572012400141059136318c0828126810b1ecc02e8351010a078e756827304510216008871f0f66226c1508eb31f6e01944db883913ce266c4c288011346193400285c3010a3bc45d88eed0eb239ec25084d3046a2a3463540858e3e1ecc44d85eb16661f740428455146e0eb4341857304e202fc42b8e95125102163d9808508ca0eb43418271017e29dc4948309025e126c0f140858fba26ac38f81b7010a35f442b8d4f0f0a39c425384fb14ee24fc2c580b11d6e15043458b86814b1ecc011805d014904be343882705b102963d9871f05420d44753822e810700fc01387b30e3e00bc150802300ba00c42e18b1b161e154c9d48083113202942f5812f214619d4581828f11a2106417f83090e2227d449e88b704ea25c48028287047e1d6c25085c101622524145c5410d4a195a13ac89915ce270c13783b1094e02fc2e040a58f661c7c2a9809d161e0a840528b0b1bfa3b44032913f0aea480a041c02f161e2c6c01387b30046017438f803f11360d3c041812f214619d4581828f11a21064507826d8612104408e8a3715ae060e29f8656825f2c6c3d9871f05422c3c3d98e691da1020e58787b30e3e0a840528b0b1bfa)))) (q (q (ReplayFast.packedGroup 6 0x1c9c73791750d6e0d448a78367113622e4493878d0b6626b43dc84fa84031f7439a882300660c2410086a504761944146c6570ac24a2a100c8e103fe211432c8201100d0a0e2f583e9069607d491f866f026a203c8b188d11f9207fc20c82f10d4a08ec12d8b1516261c9c8ba818507720d9c55688b9124e1e340cd89ad0f7240742ea425ba47e19bc46882f11f92458c09a8e05051a003c09a866f17d6156491a83b90baa038c4f8423b8612195c2a0853f06d62852030c06103db2c3c8268005164d018603081ed16262c0ca448b1483db07b4002824105160cdc8ba41ed820a046e50680e9801e2cb2030c00b0006208c39a87d523c5002e00583fd0016000c31081ed05d623542cb86e524b601843218871047603a2030c8d50b2e1b9408d86df0dca16243108c5f00c108ee411873511c208ec47241ed87fa165c372925b093607b432180e904ab184407941ed8936165c3728c5f0b120cbc36f80619ad239a42508eb3030a07b2007ceb30505002e13a800b001e01845d58b7f160228f4057c5f716b90186007800b05d6000c0578061209a0954073406180160bac0078061172208c65128b5116e617dc57a4061800602bc12a938900c22c2c2738d1a80c301846b4825b06da23b47348bc313b22de2030ceb3145a4d645aa8b77174a2be40238f6720060c3c3e2864d0f52018489f81c71572262437f85fb0462145414a425b95f633cc578425590460954013812f0d2e04de3458074815f28345958b23014b2ba42fb8b1e801f002c175800f16362c3c5898ae71606046c3dd8b1509ce1c9caa2400f8bd6002c2e18003015e2eac8408b99147a2c049da87bb16ba3acc0528bb10e4e2a34985903d026e0d448cf82310956315c27780bf001d05ae32f816b1cf502968408bab0f763acc51e87470fba029473d86a117d640f42aa85591ece04244e3851b0d4a2b9427586190c1902be00582eb015e0ddc826824120aa1eec08d821d9bee0a2a08dc25b014902be10e811b015e03465c88b9306da2bd2057c21d023602bc476880f1d660a3446788cd1ad210943398e69077204fa057c003043a046c3a38eb311da0a346b48e69077224bc4ea82bf01a239ec35080af204e155440f42bf925e0dac43c8b3b053a10943d8822d154a19340c2912315f503461468d69077239a44988351000617ac2e180d10e3a1cdc39c889b020e02c44a184a7067e511c6a38afa851b3acc5d28283a00606141ea40d180063acc6b483511cd20ee449780d100420a743b28455288645d457d40d186a2000c451828d0ef2137c0d694571e0e0a0c56b82df15160cc4326810723b2061422a80d0851b08b452f91a10832109432684150a92041c0bd8f7a8237000c2f58823014a0a0412d8b9112322d4457a938d06a20884a21846108c616041d88aa5116e0a345bd895f045a046c268829d0161096e00182558d56208c39a8c8f11c208eea0c8455108a320c051825b053a3c1c1b58433082108765068b2b164e2ba43dd8eb31ad22c7c1378e690772088449e87a9154a16843398b7b0b3d07960f280d281e71f544118c8916760daa073c241078e39bc145400b84ea000c3ea834b00162c6c58780f31616346c42280e709cd03ce0058b13161e425458d834b00061f5458387b903ea35a41dc8e69011222e445b8985136e259c07983e9014a2c542738727124e32d40c284ef0a56348c3f6881921fd03ce589909516063bf4a24845b011e3d743ee904906a502e613882be8063097c0c287a880170d2c00187d500624204120800b078e39bc470828b108a208c52d8893097e166c11a844f0f72146a005c031048241348408cdb0696000c3ea835101e6116c19b846308c208d419787b905160dd439387a31cda1e1c44d8b89011222e400580b9130a26dc691837d05c643fa079d17511c60a2c42280e78e6a019e41183ae80630d2c00187d50062039c30888ed00ce137c26e836b1912087424a823b035a32fa033c0e711da000c018834b0faa296c10e823b271203cc22a862f08e2019c2ef87370d0e125210ec8ed17562e645d88b5d16fe1c9c3dc84f509660d4499d8a8d0f1216ec2dc8271157a0c4449289411c8103ce1ec87d514b623b43088031069608ec9c4845500d6314459d849501e61a1c2f340e7800600c43ea832f043a137c26e80e700a223b412a8bab17322ec45ae8eb30f720d4499d8a8d095606b465f8b4f093912ae73d865f037a34f224ec4dd06d6137c94581ad020e104403a84851391095647684dd09be00c41a587d5092a203c65f88cd119e10940d681f504aa19a45c88ad9172600241ae804c835b05ec0d6449586d64a2c1a587d5169e02c412a8107082a04742088d150d260b5a12ac1f5172226f42c7891917262d4435f8727171106b634584e281cf0f6430c80e7019b1f5465f86db169e0332073c0fd03ee41e40738659035908760018031065e1f54476849517562e645d88b5d1d661ee41a8933b151a061422688a10e6e1ce450f822d04aa1d9c8d0821d084a197c0de813e889b1dcc3bb880f197e08b473d868b0899125600187d511da00c4197834b08e21c7445087370e72287c058822d04aa1d9c10e81f5172226f42c7891916a21afc5c4421d820e08741c1c68b0d0e01d210ec5e70a2e035456b821d070511c600187730eee203c11688cd0cb2) (ReplayFast.packedGroup 6 0x2c9a00cc0031a4a28948268b0f0f8e1ccc1a586db006a06343458b93000a400c593928f02f611cc32886a5093d003e0078cdb2102039c0b490530cb614a400c4169801e420407386ab0006002c3e387331a4a08d464788e108aa21140b482eb20aa04143e2928b02e208bc8c084eb0f4a1a7444f8321081d05c60299055046a34943e38733115e3a8447d8bd50ad213ac2f6807524aa33c425f907104e618640fb80fd0086056a0b4c4551a4a1f1c399834b0db60cdc945815907be0f640b841599a4a1ccc36d87c7115e247c28f815881cf003c84a908119b6000c00587c70e66039c829816905d604140438177051608bc1e3841d05de36540238ffd12620d447ed8117218624a20b4d0532102336c3e3873301c60a2c0b481050fe20d44033822f083a0bbc86183bb02e73f6c5324067915e2f5c56b806682d3392c2ec8ce7045d039e00790810016000c07382eb010e03a408240e7800634943e3873306961b6c01a868b00be08bc67384730209017e4578ea117ae2b5c60d8016801f002c3be8173001e046c5b78a3d05122c6a007c0030016017c073808702e61f1c3998177001e2dbc2098b1b17623d5c2e788d1119a205c1b982f102d2226a007c00f122e2c22007c17d0a1a003a0becb690dae2de20bbc8af1d42294c51b8013012e1b64033417380be000c00587c70e66349404380e7251603a473d880f090e2cec7d688af1d4228dc2b4817302f9046e32f86ab173e238402391631f9200040a9830f129103a60748487197e1a2c23940e98f8e294c1b58cc081cf000c005805f010e0bac9da811b1edd021e4a88a5f1f55017e001800b0f8e1ccc043805f16de104c58d84c51b0623444668e05084a30c45d88b33101e205c5a280e901ce3e442a140e9947a3d5c5bf8c7f1fb6430c56040e788ea019a02fc00306961f1c39981f501c6017c49c850d0cde48fc36b880f168a07fc352806716f2003c58540679d4228dc00b81810cae19440d985610455017e02f8b032146019a02fcc6500bd038e42c8823049613047d540878696000c00587c70e66349436d8087163613140028b332516038c73d880f16762d3c1b580f716d605dc22a8a1701a5038e3e38733035a1132043c18d000634943e3873303ea1a2c01a8067035a05ec5c385df08e6194415c85ff0d3d019e286805f16062c547258bcf04be061462d405f800a03a201ac7c70e662164033400b8006002c02f82eb006a496c1fe86250dca162410088d510461cd437285890cde021c030864317020adc68d40878b621aac470884504f10186184806108664a2c428853910be0dfa030c08704760d0c56b4035806a2d2401a8b3d0016017c01a8b3705d620ec0f68b1c806b017c00580030e8e00d45d58b6f21022e6451e841316362c049da87bb1c0a233446882f1083230c40738bb1030a315c9858c1d0f5229545208989218900d602f82eb0016000c03080e317222c3c8268a25164e2bd43dd8e0501a21cd441181c7271a0ee494782210b0200d4497864d237e2dca0e3c6650b62342c1ed40e38016017c030800301c60ddc84a824120aa1eec10e87bb1ad2336c3ee8735104600cc184835104de510c947914f12421154497893d117222dc11c8987135a257c422909b009e424c470878b065a2964289914d04c1038e005805f00c2000c3a3866f247e04d4468841901c6071c5898ae712920db435286ab04762c520e3c66f11a2106417881350e8e3acc073874704b504ce1b68ac881c719bc468923f05e23f248b1813505d62ba46968b030f760db47598beb0ab248d42e685d5112a038c1bc919113e10186584905314322d8c5b38aef0f763acc6b48c4907724a3c1108921125e193455289690ce60a4c4669235026607a202fc00b00be496c1fe86250dca1624310800300c2071c100c01f247d071e1a586e50b121f5439a882306a208040e388711702238415bc455108a08e2144cf9107b50806355866f03fd071e4118735010e1064945837b05b208b42b5877a810f0c2411d87110daa2b5c6898a3710be0cca030c6e50b1219bc3a9405f8016000c3a3806117562dbc8408b99147a104c58d8ff71f9a2ccc5a48e050856234417884191862039c5d88727183a27cc62b8995135e295402f85b304e20eb449081c708ca021c42582b681cf1f745f585550ab21be42e686a50b6208ea030c061167a002c03080e7166e20ec0f6c0030e8e48fc582866f11a2106417881351c0a1b5c59c81ed001e2d0a0f6c7dd00662fac18485550ab21c4437c85d50d4a03540718657159e15041b5914281cf07b458280e7254220ea073d053000a2c82030c00b00c224e41008cd501ce2e44587904d16e6468c7fe8e0507723b643b0828881cf002c100806112720d2c00187d50e8e0afc07386d704b62c2a15fccd50fba208c01982bf048208bc1e382ef1972011c1d384f8857f19bc46881ff08320a0e352823a84030184005893904020a0c5c989bd144a41345878b910b1e238c702848d200619341a883b918ae2974146ca5504e21e32141c939040228948268b0f1722000c39a882306a20ee494780350cca16c42a190db1f9a263a01ac5eb061200d422a823910be2b5c336828d047508e618488bd100e201442886bb05a214fc2198238840317ac1a580030faa1d1c1418cdb212a09046b482010516)) (q (ReplayFast.packedGroup 6 0x3ca002d17127c22c1472286b9045e001459140f38c46380c0fc8cbf00ea27042f687152015038e00c91710006003c69280850e66004c00586db0d2a038c9f08e450d7208bc59180051615035e3e38b3b1f5a142429d40cba3522f3c59140418c461f1c029804110822cec4e08b4c810b000c005800f0026006406580d7010a2c149f680f31075021636980970f8e22bc399861d03e60484486860d25ee01ec029821902b623ec68f81b10109035e00187c717e222bc39989cd002e51dc67d891f17ae0c9400187c70e66035c41b84e11ec9035e00180cf8f8e230c44940cb8f8e22bc3998615186a032c369860f039e048c5dd87c70e663eb40d690e8819733043e388af17e233ec4e68615186a1ccc06580cf0be636fc30787030bd9003e0b480130032003c5a4803f96822ce490a8b34801f00645a48019160a003c00c801310762844079400f80322c1400c8b410016035c30a80190026003c41d83e121b605dc02981b7166a2bac110826f07722a944908b7b02124ca4567400f8016006400780130dde000c0d9803f1075035e00c8b4900322c1400c8b4101ae006400780130016000c41d81ed038e07ac30a88231afa07943c085f317be103407b41ed825a07b40facb3714220f6a0f6c61d175a07940f5cb3515d62d0c3dc8df683cb1cd46be8c8281af00645a08019001e004c005883b03da035c0e3d3ed01e7071c59b40d783da1bbc01fc0030faa28445678b350f720d4475382a921b60ee49478931116e25b40f580d717820bf401f884512420eb481283dd0212115439a882301e6028c59d889f03c907b6001812d036607a62a18b36836718743ea80e302de1a4434a84dd0199003e005800f123a20ea007c00f0cb256f400541ad8d2a30f20d4cb2b0f722c7a043c8cd11a2108c22e87e8801f004c043800f16362c4c58392151615003e00781a9048208bc90a8234835300145958b23242a2c7a043c019160a006441d80190026021c74b800b1b7e035477e837c801f003c8404087800a28340e38b20806b1f1c107869c8027000c01a87c70e66002c07380130d9a060419d86570cfe0802009c1a90f8e2734009867f0d0a1a0465f81e903ea005a009c051139a247400987c70e6606cc00b81ad07c607fc043821d03da05ec5c383410322227c08e421d8ca2193c0bd8ee283ff09ec99241b38f8e1ccc2d486c903661944692817b0bda01d20d4c7c70e6606a40ff86cd03020cec32b82018d0a1cb20ffc1a90f8e27340f48017035a1a143408cbf03eb0cf438a8892835b273439987c7002e06b448e8013036607b40bd8b87032242cc44f869d26420c8420b41ed8f8e1ccc65f870d06460c9419e831f113e08a420741e98f8e1ccc2d486c9036617b434041b38e661944327817b0e5906b64e680130f8e06b400b827b168a0fec65f90b30d0a2e1a0d6c7c70b521b240d682250d0106b63e389150ca205ec65f40138f8e1ccc45786c71d4206b4529801303020cec163868510b2208c42840138f8e1ccc26a8012835b1f1c0d687331d421b1c4578bd7002e060419d86570d0a1a049fd927e835b22bc33f86151bc2177a0d4cd250cfe188c02085e31f5a402c07e8f7a82e322bc30e8c270086112a01ac03502d300641fe40e58e4e037646687ed0cb22c3201ac00b139e002c9c780191682006441d80350032037459b902f1c0a28445a193e506a21fc4246900318ae2974146864c81bb002c00180e70032037401a883b166e381466a882310da1cd486c80170d9a0c24328868105be039206ec82306121cd436386510cae1a14340854110a20b2c1b58845265500d600c83fd00322d2400c800b0006039c06e8169006a2d040b881778f761ee457641719ee60db45a1414196ee249c5bc40dd806a19fc19d8735104635f430886bb1fd900d633f86151b7e1b1c07480350c9e03745d68ab31382050430641698cfe05a40b88cbf02f64f0432841718faa19fc3248b3b020e091a0b4c67f01c60954074c67f0c2a1b1c2c640e780322c141aa883a81c70104324900a81bb32fc0d490e8806b19fc30a86c72016163200cc91d0015003e0028b328017003c00c800300160ff43728589006a021c06e40358dca16241a5803501bb007c73d4019801e0ff400785890dca0064312800300160374043820081bb162437286250006038c1004019801e0ff4001800f24b6002c00c82eb010e03a446a401980063494399834b0db600d4345801910e236bc23988d480bf1b5c59c400f801e09d200cc0031a4a1ccc36d868b0f8e017a007c00b0006003c5878b99003203740438b9301ce2d8c8268a25241a14c40b48c1c81cf003c001800b1732006406e82eb010e2e4c512904d161e1f1c399877d16a214c4801815903862dcc0738ea10fae247c26e87f682d31fc4947831d125e1af44704159983a193433488cc81cf1ccc4578fed164d0376512904d161e03740e38b6281bb28948268b0f00061df45a88351000a2c9c3f8928f01ba2dcc03b85b7193a0b148618fdb17f50376692928b0e661f1c4578ea101e6151c51b87d702b221ec5b54019801e2e64512904d161e000c00587c70e6600645b180051c0a2c9c073808702ee03745c940e7a09a00145938b631c0a28943e3873301c62e4c03380dda0062dcc8d180dc8033003c5cc800b00060064175808701d2) (q (ReplayFast.packedGroup 6 0x1c7c3778359113616c4061c45b06b2030c6d740d981b20f6a061d14f194206ea05dc0bb04e2023a032c91d00c902c60ad8f471bd23b82032c15b003601945cd8ba3171e2ca451484a316ca4d1422e8e691ad20d640478f5d108e23444f18a810161019600d80c317562dbc5cc8a3d16661c7c3d9924521463edc1ac82a100ca19340f1889b13d20cac52a40c38036030c5958b9116ce486c33790a31cd23edc7e4835903c9030e00d85eb0e3e1ecc47393a90542154c06d80c3001e567c1ac81bb93ea253a06cc5b10cca3b8485e80d90375029e3d9871f05422334467926b0846029c264864d1af60d7a06dc15b16562c84593835716524ea491f8d6911a237d419a9163125d006e00d80db04824204093871f0f66041466d86ef0bd611742a983591b5e023c4fa889b04e21a3a077c00304a609249008c1481b7384c00d89cf00ba006c07780db0bd642640b5c0c1047a436c251835908b6023c37882a9183d03be48e8b1c81b7006c30a80ee803717ac0b4801b24ee017409f80db16562ccc5748b271652436c6118e6905fe2f6209fd27700ba05ac09f8bab173239d458089fd0e3e0d647db90a3184635d460187a9038f160c548413fa4ee017409f8b9b29722bda09fd21b03362e442498fb72146392c1ac914f0d6a04fa0cdd21b001e52e457a416b800649dc02e8b2b16662ba45938b2923e60ee41378c231f6e39a46b4931717b224bc422818d0cea26e475b88d10d7610640cb819b1cb22c749bf8acd13ca0e020b4ccdb048204148408127209a0cdc3d9871f06b20ee464788e3194245d4725808f1eba022445b86f1183e26144b38fd5007243043ad401b835a05a400d8e1301b7036c5d18cc5171d036e02e80db0842108c0618bab17321c7c1ac8fb72456078c44d8801107229dc4f3832a818708f45c886ab0925006e7098003079a0a1c2f580090186227444f809500e61a1c29c8173171601fca6d85ff0035002602e80b71c1a0a3c0048797174500260ad88cf0842108c2e1816b0eae1d64784834f1faa2664326889b00122532061c00302b601741e682870b861f740db8bab173239d438f83591f6e428c150889b114e200441c864d200a25cc4c2823f188a1d6c4078fd50316253420c80c329f906de3ee805d036e2e6c5c7845d1ad2392c1ac808f1eba116c49e82712092258c4bf8590836f000c3ee85c3243606dc20c84230e7e228c1a781c71722124c7db8e4b0d6a07968a78d26838f486c4fa8ed0836f486c46888cf0ab606dc851800f1072124c4f386b506b2453c42a8bce836f28740d9c193187d06c600180ff25e21a2c3438944835b2c745958a0d16662c9c594871f0f660a842a98e6917b2063433a88d1051e106475b82ff0317000c1e6873f0316227c52380950a7246e20c5c003079a1cfc1a588a30dce3964689854123721e4497141738d0e2e320b7c15b17462e3c0b6c65f165d05ae001922f174a2ec45c982a1001d036e468865f0cd62e445128b9901b62e3a0b4cb4114222cfc58e8b49167a1ecc90d800e82b70dbc001413588623ad207ec6c70d022e2c5f1407d80fa0b4410a40f7aa5a0c5a079d13f0615039e85488e081c739ec466866516c5033609a8a188163042c4c7409f85961a02042c33b1766005a026c6c308be239201bd33b151a12aa001c037000500660c58b50801f428c7258ed08007003c00183fc800b2d0459c8b350bee2baa001c005120e003c0028a970006006443088ab06d22f5413284eb009a04ac1a883ad08aa23e43528e9d1671013600c800f1076000c3e3800510c2247c399809f06d601a200cc00f000a2a5c03c8003009a0064095822f051609042db8727243900660958747003224dc29888190a1a05641a880850b7e1b0462b800b16ed02161a88f75127e260c7ed404d801e20ec0078005152e04ac026808480d7197c5b1404d801e001454b80790256170c0358b430a1a2d041a889370a62307440b881902ee038c99d804d04e239c41d888491d7d01ae066800f0006001403c83e3115a2a5c09587d500a22d0c286809f126e14c440789f306a201ac59d9243016208b459a8acf16821c9c154892904e2085c1d683b10fc60c4c08787b914cd0336007883b001e001454b812b010a0334096800f000a2a5c03c812b0b862d0c5a080e3926e14c41a88c5913e6315c4aa8a771b52369457540cd801e20ec0078005152e04ac0668085966e16c404240cd80061f5400288ad001e01e430c816f09be1374066806f01fa33a483c8659034e50d41b5806b21ad02f65d28a3116f22d5c2fb8afa810b1994685854280332e4c5188b790cbe1a9c2db8e7b1bfa1a8431e854f17d5004e025816a801f2424002400b8d4e02f2002c0191692006407383e9000a0214007877d002620ec005812d03d1002e179800b0a1a1ae464e816d1ffa4574023916d1d3e05540b9893c80170bcc1178b0b15aa2d7c3328d0a800b0214001800f0f8e1ccc3be80130016349400c800501e6038c0c68cbf187a01d41f280f716760bd404b836b191903de4e68d250f8e1ccc65f8c3d00ea2cec4e082fb0bda0dac71c85a926421d92079c0190006003c69280850e661df400986db031a038e5a4850d160a20ec59a827f200601060ac81c31671001600c8003001e0214009800b01c6014c1f08005008234943e38733139a) (ReplayFast.packedGroup 6 0x42608489070001058698180028213042407a800100f204ac5a08161167a2ce432f8e7b0b6e1a9c8ac8b4318ae18f41d487e1272105860018001025604b41a681f482a70f6c59b411787b62b4a009ca8d2616004a01bc359006d042e62983da8213000403c80f5120e000418c812a81eb242400040af82b62ca4007c2a1155900060008b4900022d04001800122e2003c58e835928862bac63993e4815b03d4001404d9cda4132000c003000242040828241001e0eaca5c90548063414c840904d204e00ca000c00300022ccc51e8bab001e1d1c1d58b01009a00c405680af16fd02b6580826f06b21eec51e8b5d00a6300c056845708b2042408b8ae502164af208bc00303fa0f3c30e8160821727b4085804b05ce2a9453385830af21482018cb6f04de0d643dd8a3d173210eca2188d1119a115c22c8423084200c45f585550ab21be42e685231e0900c6018934b038e4e42026c003075624745d58b0104de0d6451e8b992886115c22c80ad009a2dfc08b8aa9150d01365d58b010f762e64137806515ca2d743b189ed00960b9c90f8aa4800300040268153123a064a0ccccd51431064e22d883e82a724740a9418b9146150472c40f7800619fc0c58177197e03dc2f38ce5032503de00184df09ba1dbc07b4193800619fc3bc85e7090202442d585350ed9062e001867f03f6110c08081b50bce362c3564177800632fc5de8b3b11421ce46728a330bce1da4621415380060004308800f075601345e78845036e211c05e80f58e6a208c043c6bb236100060018001001e0eac01d4063884219341938bea807705dc5aa87c515f10006001803b00c617ac026800f0e8e0eac00086ef01ea42843328f47241a16c421085d30b9a0f6c2ac8beb0f52021c90989a913762d5457c86bd074103d65b38cab1e9d02ee06085eb025a062a000c003075617ac07a8001017503d6060818a8077247401d40b9a272194201dc063009a00ec5168b9116ce124c8518e4b247e1ad41ac8bcf229e24bc60e81528077000c031800f009a0eac0c993ed01721cd40cc882302da01bc01d8c0123de150472c80f502f25204069403ba7f600ec2704199800618c465f816d254e01d41158259033102e622e87c9214602e20ccd50915ae16320c9c00300c6003c02683ab0bd604b41e781930e6a208c0b6816b00de03ec8bc92b51cb215048f741938f92392c0c5c45b0de22f3a0b6c00300e61cd429c94db23de2b5c0108c0119f2193a0b5c003254e01d4115825900060aac1cf40b99c9635a449e896312fe00c4a5c80b881d3000c65f92a700ea08ac12c857728021dec4508f1709c5018e031891d0006003c032804d07564fb405dc0a5271a023a052c15b02d9018e026800f00ca03a40318b911c96428c24986b506b2116c5e7914f2092054c0c28d2680c7003c026800300ca4fb42e185eb0e8e0eac05d80a50186056c22e90a31c9635a449e892f12c6254c4b8897f1d1200c44c380b90096426c6e68269021a018c21084d70dee2342086c15b04860a5205cd0b103820d6422d808f07f2412405c40a5a9722bb2026c00f021a01340018b23141a2cac1d580a4821b000c59587bb07562ba2026c00f009a2474086413f84de03cc09cd09b0b02222a086cb21164e0d5c91f88d122c6056c0018b2b1ad20eac574836d066a0ee4497404d8006003c0268b270c2a2b1c5ef800300e6110412c83ab197e0d248f9829d2b4603de72c809127f101360018b2b1ad201945668b1f009a238c47288530d6e0eac4978ae9130e029e025826f21350136032804d1599019600183cf0c323be2026c003165635a41d58ae9009603cc83b804984de0a42007c065001e20ea00dc0030cfe01242a085390c7e46ac414925d1f7e0242007c0651692019459f80651682019400d871f0f660174150800f163a2ce40268ed121422cda007c00300ca1ecc38f855327520a8402e809d003603dc11e800f014e204459c804d127a3b444bf842311a219640ce819303322cf4a918acf0272043409f88990be253f41fb8211197504fe38f889b217a084c53083f50f0a237c2fa40f7963a019600d8065048204148408127045e1c7c06dc3590bde226a032c01b00ca2e8c594891d0d1901960ad801b00ca2eac51e8b7f16661c7c3d9835924e62a1c5b7889b16020a842dd85b70b720b0c1388ab9125225bc4c09043188a376440780b71036062c326841911a2064ca7e4065803601940b58065027e006c38f87b300ba0a849d4823d01b5019609f801b00ca2cac5bb8b6702320d6422d92730e423d42032c13f00361c7c3d9805d05424ea42a980650dde06b406dcb23271603dc59040658f664ea438f82a100ba006c06d800f00c905ae595830516ed04fe00d813f123a056c27e883f11be535cacf88e70cbe252209fc003003604fc33f952302d654cc595416b827e19fc377871f0f660174150855302d606b6061804d17b2108c0d988d082d7000ca91801b159a51045918b1f054a555c27a84ed11be28fc55e413f8006006c09f83cd035a05ac0dbd359092505ae00d8bcf243618443d988e7108e06dc0078b9282d3000c34385391586171c1cd406596e62d8c8d180f68037006c0328b3f003601945a4801b00ca2d0400d8065163a17ac3d9805d243605ac00780c28037006c2f58241020a4204093816920a6))))) (q (q (q (ReplayFast.packedGroup 6 0x79432f8151022d0796000801b017202fc45980af0bd607743bf811b0dde030a0eec4511dd902ee001877f11660f3c1eb81dd0cca02ec5b741dd8cb2046c0b886c7276d046e05b88cf0842108c547843b268a22441f687211a12079205fc0b9003602fc147891d02134d143df8890817f000414380b9003602dc3be80af119e108c210891d02b602dc4678a8f119a0fb421d934511223b94266831a817302e445980bf003602dc000877d119a19ac3348a8f015e233c210864d02360934060810902bd046e00186590b86000429e92f1023618546df81a188520774344411b83421d3205cc001017e006c3be81fd0172093408d891d05c102e600080bf017205d600188af0f9e0f3497592f10c32247407f856b1176087c82e94cb0dc502fe05f81751166006c05b8a8f0b86233c46680af0832067c2108659040207a45d18bb116fe376c7768dd9255a155c1198cf683d3006c05b88cd00021df40af81fb03d23702100c00301fe492c9bf85e7211e055a0bac003079a02fc00d80b700020a3c4678659083202e40bf80ff123a4dfc3c88dc90bce396484784e30962055c327829b02ea39220fec00300020f3400d80b7119a196405788cf083202e40bf80ff26fe37242f38e59097e12c466b8eec817f000c2f585c3003602dc14788cf0cb2067c97880b9116602bc0fd8ba316ba376c5d88ae51dda37643908359097e155c261889b0bce29b406a80bf257d07ee210801b016e2a3c0cf80010efa057c0f484a3018639a4426884f0ce635ca0f4c421033e1c840f2c18f1e12052672580d9864e1932057c0b7151e0a3c467819f165a2ca43908f09015d02e60018051003600041e687cf069606e41598265045a02e45d18b5d236a2ec205cc01b0172023c58f87bf165102e60478b2d1bb22ca200dc0b900f22d2405c801b01b21f7414b800081b3006c05c814903c62cfc90d8a1101b22cda0f1cb1f164211b459441498006000405c88590036078c0f28615158e3adc0a441e58002078c42c8937101e05220f1c079059a09d20dec91d01c501de5a58b6f00ee2d7a05cc0b9121224740de41e180021df40af882a837b006c3ee80010efa07843a6811b1cf6197c3cf8dfd1f6e28f45998b7f103a368c37d8359037a2f920f0cb7316a201dc5cc40b98036000448480b90fba07842d8866503c607945d18c0516b907963be815e83c72c7c6028b2883c300043be8b6f02be2c820a8c15b0cca19ac3348b4b16de2c845b2815115dd06fe5b7811b16c501ae332806a8173000c484801b0fba02e44078eb7105204042f981bf062902e60008859017205220dfc0010efa046c000877d02be2c9a0d0c15b27da197c335866915ea2b645cc8b5102a3486c0984149800622bc39d853d100e235c19086ce81731cec3e7834b059a3a84652855d0b59021e35290e88037000c0a4812b02a2006c00081a1010e06fc4078eb7119e11dc8b884190d0a20a40f08b4907ce18d476a86a5017107860018eb70d0a2ecc274873b03f203ec0da816503c200842a08abf186612f4327839d056a13ac352834f07f20ce20f0ceb702ea005c42c850902f209f443788870d3906fe0018087000205240a881a110b21cec21a8805100e1aec8598dd51cb20c843d781bf03c21944a1f868107d60b24523839d01e20f9a0f0c12b02924f3a0dfc0030d7639644028539100e06fc03a83eb059203241ce40878006000400d88590e7622bc04384e90a9a46c2043c003010e00020dfc6bb02ea52dc0bc41a1825609d200dc1490002216409581c723264f3c00d415180060524000885902561cec3e784c508ee06fc0a891931de61a945e981c1101e3adc46786850832194469081a10c5a43a20e0c8590f9e1cec21a8805100e1aec85985d7225209ec55b8017068e1d5465287150ca1054600187cf10b21cec457829f123e2f5c28f92c91cb22b5c09187550c1e0784069865102a21c4c10241bf800621640df8eb71052040434585e7235a534c2588ab7225106fe00181c710b21cec40288070d7642cc72c85d72252024413d8c6d156d052609587dd000207a40e081fb03c6203c75b81e5031a22cc0cc88cf03fa2ccc5d18b6f16ba2c045728b7f0842265c684804b222606fc0a441fd923a00043be815f0c6d078e00181e9000207040fd885902561cec3ee8805100e1aec29c8dd51cb24a9c0f1839d01aa44e40fe80010efa18d435286510cb2057c82041fd88a23ee20fdc00303d200040e0873b079a1f3c1a584c50aba4a9c0f9880f1d6e20a446681fb00a206e47b58ab71866150445841fb80061964000891d1a42088c1ab41f390b20b3a0e0c00310b207b40e08eb702021a2c925891d0d650706001873b0382201c35d8dd51cb24fe40808c19012107b600188590e7601143d641e9838e00020f2d24b0005021e39d808682bf0d640af41e380064a9c1e7839f01e203ec60c40f9800622bc42c873b0f9e2f5c28f8d57123e4b2472c81230eaa03e20e3c003115e216439d86e711ae1b3c48f85410f9e0c8461941c18e7601cc34382988377109c46641b380061ccca0041ad82f2138a0cec5cd166d064e34086cd0c65042618e80ca81eb2b9456c8ce715a900de103889a8003000407a883a8003000407a89a080030004483810901ea000403c93ed000204ac5a08b1d167a428c5a180371669) (ReplayFast.packedGroup 6 0x2be0018001076e02bc30c91f701fe4bac4508659043e423c14788cd1afa298c4078958813b332c04e80db87862b6204ec3c31c96428c56e8a0115b635a443540098006056c00483ab050e00d42f5812d1c26017406d8b9116c62e3c1b08b9916a2567c38f8553013a42841de811f0766116c0e482710769036e00183ab001200d401c8003006a002409683ab1c26428c0868daf0d4a00041db80db113a057c1248a470832110c75b81a082bf000c44f889d02be193c65b83c91d6e47ba0afc0030a72150407882a6821b056c02e8bab174610ec2288b6f0e3e0a8489085d52a561e6206dc0030756384c02e8009006a36bc35286b501b6043442284a31442238a086c0030e86008405c80d70a1614e43058613254e051c1c340db8006036432b864f0cb20f240d388d11d6e10648f788a10e8203c49e440d98a822acc25440d78cae193c0d38efe81971d0425c84a88173026c36a853f0cae25741e481a71d6e4aba004c00307560a1c01a85eb00020edc0d88ccb1c26014400480b9113e1b9cae180c2818b1ad451040c3800639642a088a106963bec4028a631ce6221415840b9800602543438c13171502ce6478b62815f000c30c809523ee15ac9754039816e428c14788cf082619bca4b86730842392c50c80d8806b000c0ad8001165628345998b27120a0eac1e18b29159a06a438f8d6907722e7c4ed81b1015e39a459083570c961f7449783348037000c1e689ea8003006c608801b21020414000803500720cdc41d80030f8e03d40628e7f22ba04a411740398036000401a80b905164204082833710760d6466d80f5018241548298ca1179e453c4fa808f1eba22dc49e826712ce296401c87eb113500d600d883b0036049c840810500021df401a9053016616c41ac901b02bd02ce09390810efa02cc37780c302be1c8406d40b3a0a608d4840904d1c96176482681272102336c11783c7197202cc6ca8a48806b006c8408105000208d419b80c5006a247484081271942238c4728cdb209a0f1c7258cb9038e0a2c1f991db109e133426188b9127a26dc3f782bb096a2492062cc8f22ba08bc1ff88af005500d648e801b21020414000877d209a392c19b8359179e057c7ae8ca1229e1f8c6d980388037000400d803500f6241c01a812b01ae24da03dc003101e241c06240358196035c01a81bb0006000400d80cb0f8e02e401a80d7101e246c6dc84bf02c606742cc82f2806b006c06580010f8e06cc06b8733035606b434088cf00f604340b88b4920ce3bcc42286a5006a0994440410d919e23340cf8001003602e406b8b43035a1bbc3a393ed163a097c59a8aeb159e2cdc3e2804b0cee1ea44008989137625cc8c2810d0b8a1cbc252407b800610643e381b30e66246c6e1825722e232fc9fd8c3b00f6064c4e683fb123e0994796916e835b035c99c41ab8036032c00087c70366035c4078db927f609d434084051691032e00181ab01ae006c00087c70366349403a81010196000c49b88cf240210642f38dc51151032e0018001003634943e381b300ea04040c681ab01ae203c59d8e59198245c413a92b711522d240f093ed105a10640658819072205620d5c0030002006c3e381b30172349403a81010d16179c26e81ad04a2362c8fd8fac834323441ab8bcf08b60d64422929707e105e600185e70bc61dbc26e841a82372d2c3e28aee822f4b1458040d79212035c08b81bd0002006c08b87c701ae1ccc3be880f0ee612fc48e811a82cf000c07a87c702531ccc09441638ab619944658b6916de28645908cab10320d640b3411b80d6388c0df411781ae045c466891d0235054622a88e529c9046e32c801b000210ec1ab808f1eba2f3c6d78265108a1a940e485d90069045e06b8001003602e43e38733101e1dcc25f891d022e046c468842302a206641869353179e307422d8f5d06b21f8c4b0803882a3000c3e387331cfe03d4094c9ef0f55046e48e843b292e232c22d8bcf06b21f8c1f84117941a2c845968357091a206407bc15b11a237a42ea40f580061f1c48d887304ae0d147968cbe81af242400180010036349495387c7036601d40808d8b02c61ccc06b880f119a19642f38e2109ba4bf489640d78006030469292a70f8e06cc03a81011b16058c59d8e59198245e4416891d00061f1c59d8e59198206cc6928075020218bc07a85e3034e034c0948099012e035c42280cb055903060018d25254e1f1c0d980750202362c0b1873301ee1a2c2f383030bc613741e78e5902f218bc06986030f5502e63e381b310b225447d58a5b156e2a8c2018c550d39010659f848f166d006e02080b90256006c483831881732424020c01b0172010405dc0b716862cd459f8b370e423422020c0b91f62030405d80b9003602dc000877d119a19ac54788cf16862c742108b3500822d22060c0bb0172000c000853d003602dc18c88cd0c2a19642f191f7034102ee05c801b016e02ec4678b43051e3ec45478b3f017f000c32c85c30e423b940c784bf0dde1e5205dc0b91f6217ac2e180b9163a02e400d80b7119e23340fd8b48817302e400d80b700021df405f88b30efe2a3c05788cf084610840ee80bb022e199433480c116962d7c0d5864c822f02e400d80bf116602bc000877f123a046a05dc01b017e22cc05780b7151e000405c877f0176)) (q (ReplayFast.packedGroup 6 0x15bc2b184e900e203b40018011001203d404e8001076e00e431480d301ae02dc065809b0ade158c04c8e5901e2036498c80e300fd0366001815d09224f22065c0cb1745026e008834b00121f3c44985650ace03149368001076e026401c809d0c52034c03982db00e203d404d81f101b203b639e80d7016e038c00180d700020edc0ab84bd09d6526c1478109245e4d1206cc00301e23df40ae409b8f9e005c13d913707f6115495c8d11192e2392008c003001203d401c8001076e027431480d301321f3c953809b057a060c4a2822b04a6291406a80f10a5a291c0a7873d04f61f4c23f819108aa077c0eb865300222d7c8ae824c8137000c953834b112616b404d942d05ba242c0fb95ad00e9034e001834b0f9e07cc2ae8eb7254e03ec0fb8d21185205744968e5e813b000c01c800901ea035c1a587cf008a07b404e8893108a034c4e640d7a1020cdc1e388e481a7034c00180b701ae136417c879481af000c72c8e5526fd034e00181f101fe4a9c4a288f108aa075c0da868b11c6093204ec00301fe024c4a285ad03ee50b461440938006159c2b2879480c7231c0014039923a000c000809300120edc01c87c723d204a201cc0030002024c01a809d1e2600241db83d7249a241445780d31b5e018c352803910b2062c06b40d38006000404e83b71e260f5c07f861925e24bac925821f0cb2423c4e68eff051d02761e090548127247400180010126027400480f5076e02641a587cf00a209ac0dc81ff05660334318801901b2005c076932d25e6034a076c123060230e206cc50726f2483456b40d38c621fec9968ad70a0a4b2400881d92391033600180d3019a0e2467e81db039e242a069c0030f9e22bc06688a11cb20e247508505002e184c50381d312150336001804506961f3c4578095019a1e6c45140cd8006031448f88930122159c9e185e6818b218c2d388928127002407a891d018a024c2628ba30802032e5d88b5d08a2476a049c0030f9e00041db8099008622bc04980cd1cb1010e457812100863c844e68ed6812704b400083b7013203d414388af012604148268337024e414c11a841f0f7e323c47280f90d4a1adc1458613179e0c742758933219d02664e980028127000c07a834b0f9e09ac04c88af00020edc06589cd002e247c496827b01e2024c1cc825309060b6c89b40cb915e032c066c505123e452c30940cb800603c406980e30ea9026600187cf115e026443185071d42126443b891f053e21fc45088931e4203c406986d5057a0622062c0f502ea06c205cc4db1b7102ce004877d03c6066407683db16be2d2c5b280770386486c0ac408787b600860528b62801b41541e582728013000c00083b70012557c23c9171169200348c9802111e61f546398257055e2efca008c3d1686198c1cf81a507de239427186b922ea2dda010c00310762d2423c955f01d61e4c07f86231cb2548c95b8e130bca23d425f8d8d11c62d0c6f690f4801b000c00084792abe0edc010861d001a1f5412b82af21f65004331839f187a0fbc0fc808711c9003600080212abe11e441d8057050e28445a08b3f0f66003202bc0030c3a03ac97892eb113e39642588408804317ac41d802100ae000c00084792abe0edc3ea8c7304ae0abc5df94010cc630f41cf8b3d034a0fbc64784e280af2cdc00083c3163a28445a08b3f167a19bc47291630d6a0ef2010c003000211e4aaf80210c324bac44f8e59096252ec305400d966a056c58e8b3f166e1c7c62389972436428476883b308b6003410588e5038a2a52010c057000500260008009004202761e182728043000c0049081020a09040008337078241541d58127123a04b48408cdb209a35a464788e5078e1ac435b81b1077a414a004c91d001100661e18ad280130004004809d249a0064004809d01661d1c0008f13006a493409689051c96428c0db845d1ad227c438b8bcf108a18441db80b9015a008205cc00301fe32b412c8383000605e4181844302ed02ce000924d1e260f04059409d8006002414383ab013a384c0598b5d00ba2eac5998b9916fe2e8c27a90a306b21c7c3c4889b054234fc1388cf68167384c09680b317222e3cacf8b7316a223ac6cd8e3b0b0a3d2204ec001013a0f0c56640b3836e35a40968e1300ba02cc851845d1c9627c438b89f906b217f2059c0012a0e2c8c58f88e50746390200cc06300322e42031cb9f014a0f2c50240218332428c72580210d6253c403140219c3623843378e62801300040048f13025a493401a8b9f004100d61e08af4804300240008f13076e02bc0668035214600843a38e4b1b5e1a9405980b9119a018c40b94908173525c337883115dd018e466806311a101be001917900de05aa059c00300023c4c1db88230e6a05b40b592a7272603ec12891b91b920362010c009007600d402e802117222e3c0cd8b988043000c00480011e2600ec02e8593076e02bc0968035214604346d786a5007202cc4228021113a035c925853900ea3adc1a483ae8167128c06288e28043000c05c80b300421d0c28580d70c16184c29c8121028e4a9ca5b839f101e08b491f885c8167036406580d6815f000c02980650c3247dc975924b039a1964343908f20ba01d41478d7d14c50026001803500020eac04e812d0012384c02e80ed07b602bc0868cab0165) (q (ReplayFast.packedGroup 6 0x3461e68002819f0f3c00140a980060014095800100a60d8c34d80d280a7001448380171076001403c812b016e038c001800500f202dc000812b06c6014c46784191a5608b473d808315ea32145c94053800600041b18e550af9010e00b883a807b18440824005802e20ec068800300020d8c01e80eb00a6005c09680050f6200ec0d980d701b239fc021819902a603b43408db900fe23a42714005800200f400b812d000a02a406b80d903e9010e00187c70e660d8c0758ea10c3a22bc529890d0086181c0788865064a347465f80ce81b3000c39987c728020d8c07f8d2523d622a2054c003000a00041b1803d01d6005c06b80a901b2184407c80bd205e1ae49df40f980060d8c39a82811ada371a06cc0030c3a03fc9758bad09be497a002c003000200f400b80050e661f1ca0080ed1f5a36e413a825101b21a049fd807f09c62e1c3ef40ed8006208c65f843902f603ec6c590fc800b000c0008363007a03ac00b80ed01f203640cc8004820b374400140f9800603b401e8017000218446e8824e81db000c0008363007a03ac00b80d701da238c42293e50e6a320c07e40ed800211545a081eb00060d8c184910101f903ae00183d304ae0abc0b040db8d0201fa04fc19902a500f600b883b01b600f406b809f015302a400b8426813f000c00080eb013e2342075c017167e22cc00b80010cb201fc05b800f119d036e001801701ae000407f862301b6000c1b1865924020a3c21b8d0307a20b2cad18c8d0fce10a425d827681b7548c00140d9800619fca91400f801e2d0a04fc28f08320c2404f807f80060d8c184807e813f027c6b740d7802e09d2068c0171691003e0ad8721119a067c00083e923763c24007405f80be2cf201ec017107600f4068812d0216000c000836301d6005c59b40d1807a0344069c06b0153005c09680a881a3000c1e9801700020d8c88584190abe2342054c407166d00f600b883b007a005c7d880030002021405b836301d61bbc1438017119e2a3c14780cb167e056c33b88cf033e050c6bd8be90992172c2e482ed0152226a065ca8f16ca0e140c7408580060d8c6de83090d0201fe03f80850a72051201ec017007a2d24059c0b31f62023600083e9011902ce0008057010f000c184808680af000c000830906c6015c6b7811d1b261154651847d11c6195c0ed8845016500f600183d300020d8c885841923d604bc01e40b3900615043fe806310a1021e16987110e8647ac413838e80af000c000841923d6234446088270cb20b6200bc9090006005c000956520a60f3c1b1842f0732035402b891d0911015e0018001085e0d8c02b8f0d079e302c1cc8a3b01e2136c41b8db90076005c8408073072e068c451861100120dc200bc003079e00041b1842f07320354ab2812d002e24740438ee11431005e0018057000210bc1b18f0d079e302c1cc8a3b01e2136c41b8db900e60e5c0d19565025a14d445184bd09d6184400486050a022b843278a37002e19646688307056a247400180010c22002401d8363085e0e6406a8397045a1d1c05988d10baa305c2e7802d112a02ec0658e83233e2c02065c15b112a03448b18fc9127a278c52c8cb5042e099c57c40bb96ba2bb45aa836d16ad02ce0008aef16de2d9c1b68b690012184204dc0030b6200042178363141e131202bc003000255941e780571212026c82a812705ee414c20f891d000608d48298001085e4134233809d051610fc6a0822d073e035443485d50b6616d43388a6c813b000400480548137000c00080571212559409688b3123a00041f4808d006a31d4043c3db010e2dba046c15b016e0a3c4608a8f268a22440cf94970e420a8469f8aac80af000c0009565079e10bc096891d1272242402b8cdb2102049c11a904d083e1efc02a84671cd2002414587a31dca350421f8815094208b4326839f0ce2023202bc00112720a1c02b81090136384a02bc057021600d202bc15b118202dc147923f268a19e433b8361028500d60018001085e0c240048bd113ae115414188e48013000c217836304d900060008035001211e2020cb170005002600080352abe000c020879300020edc12b82af006a002409587d5196220ec61e880f1e5a106402b866511a5015e01a8b368083000401a955f006a002409580791686015c0208b1c80af000c01a883b016e015c07f8623256e178c47a86591b95015e01a883b001224dc0954039816e038a01ac90900110066001922d119d004657783cb15a500260018001076e0024008955f003227ac48d8dc3113e3964258887b128d00660018001002200248b88b49003200d4aaf847910761f3c01c83c3076e02cc47286a50176070439d880f1d6e233c07d841910b237245e94039800603ac31180ff113e39642f284b10c123b5a01ac0030002557c23c87cf10760edc5d3843d00ae39644f580ba803309d4008c91d002200044828039006a49341e08e8c80232474001800901ea00041db809906961f3c01c80d70022036c028862f148a0acc03880190cde026e14788cd101e07ca038c00301ea07b405b8e7b00e21a1c63740718006025403a838d0d16178a008c039001203d406b834b00020edc04e862901a602dc0658011108a2734471845511e2106446040118022002407a809d00020edc01c862901a6035c05b80cb0136) (ReplayFast.packedGroup 6 0x51c352845511ca2c045d58ae516fe09bc08a4057806e015c0428001061203c407e811182160b2c0d440f180ae02ce5a480370165015e0008009006e2474010c02d143200845b740378002006402b803702ca031a075c8270345031e086812f0612058406381a8806f015c0008019021a044430a81b51d6e0a0407586591b7e177c01b874309a20b4c86c80f119190446000808700ae157c075c019000a0f9c000810d119a234440784190402477464680c79baa05c2043c10d025e0c240b0811d035219b4165813680af0064000810d00ae184476d80c71afa021c466880f0f0202440ab81db090a04d2043c611010e197c48e80b4818f04140e08469044d02d600280c716e61ae45cc40878002043476d8105000a0c24043823b03ba161a02bc01900020174004805711a224740028f13015200041f488cd02de206c0b18197016a029438089fd15ca2d7428a906c816b2b6405a8b5081532c040528af480af000400480051e26170c32c865f0cd219ac02b861516a22e3c57a8b9915b22e44611813080af00042ef85e302023adc01b8f0105a607046be403783be01d416584468033006401b8057025600e6483803880af01e401bc057006e00640548b3680af00dc00c8057010b00b459b4057800200dc00c8085010e015c5a440378032000449c80a90002006401b8939016200b6332802d119902c60008005020a0c2411d81470d4a054201bc001003224e401b80a99c1a02dc00083e9119a19e433b805d119e064c15082e317362e8c5ce937728b900de0008019127202a490680368153000400c8939006e00b62d8866500020fa446885cd05e200b42ac80b0806f00240004019800a02a400c80eb02562d0459c8a11159e01e42db83c31686044c01b8fdb06ba28fc99d811114c1050633586690eb20a840d0820d0416226c2db86390fe62de2075c019015203ac14381431c1a170c466805d119e067c59f8f0905421d640d08209041a226c0ad86ef031e16dc0a08b7e82b7383459f80050c5e06720a1c0190152059405e40198002043408280d103a2070c0ae80ed03f6050c00c812b037611ac0c381d3012e0a8a00cc0a9000a03440008105021a03ac0e8809501da07ec0a1815b1c1a006456d8ba30a3a2dd20adce0d0002043434385350c9e1a9400c8b9b174639bc5ce41438002043408280d103a203b40fd80a91db601e430840a981d6056c0548e0d02862cfc466819d0cbe06220cec8cd0cb2491c2ef41439c1a056c2f580eb0b860a1c466805d167e233c0cf875905423c240d088a7200a083444d40a982b603ac14380010152233c59f88cd0cd619a432f8659028612fc2ef81898c2a2cf20adc0eb0002043408280d103a202540e180ed045a07ec07f8e0d02b6233432c81df0c2a1d64041415b80020694086809503a20414002891d0d0e14d40bc8e5d0c9e053c36a8a3681ff00040868095104e03fa075c0b700f203aa076c1a503b503ae07580ed02b605960028b49159e147459c415b816e00040c481d10386076c30881e4828b39740a740ed80ba02dc075880f01fe2d0400080b70312000405b880f021a2d2459f90db103a1c7c0968bd9031a19ac03a88d10832029459e86150be603bc0a28001021a03b4102889d0fce0b4c04884d90a6e17746ae84bc825b1afc23188e481ff00040c48005021a0414068834b03a202540ed820103f6436429b828500a23b7415840eb816e02f60008005021a02140c4812f0612058404a8075082204043458202815304340c4812f0612058403a811d0581027e343868b02ea036403a4053833a0e0c2244043821a228a00bc74317f900160218005120e001400b812b025a02a404f80a90002043402980eb000a03fc05e836917c234942978174817b014c000800500f2043407580a9025602f40ad8b77145a002c5c8415b80a6000408680eb015208c4002812b000201e40548017021a197c468841903e2083c0b28ccf167101ee03d80e2823f056c08f413182b604c2001c6890005050e0ad8142841f2bf400142078ff2000a102cc0d000505360a6800284031cfc00141fd8a7a000a0fdc809000507e610d800283ef0f5c00141f59b8e000a0f8cd2b000507a66ee800283cb102c001408b8116000a0f1cc7300050786365800283bf31bc00141dda4ba000a0edc551000507460e8800283b328ac00141d399a2000a0e7c7ff000507363c780028393362c00141c58756000a0e1c2e50005070647f8002837b339400141bb9926000a048c091000506de72c800282ff05fc00141b5958e000a0d6cbbd000506ae73f8002835335bc0014045808a000a0d3c91b0005025604a8002834b1fd400141a39296000a0d0c15b133106764c680028337291400141999ada000a0c9c15b155906466e48002831748bc00141899b7a000a0c1c795000505e69d5800282ef55940014175a81e000a0b8c731000505b6983800282d74a9c001416382b62a120b0d1eb0005057e8f6800282bb3c5400141598dce000a0abca6f0005054e730800280b7016c001414f9216000a080c101000503fe07f800281f703ec001414797a2000a0a2c397000504a61ce800282470e7c00141218732000a086c3630005042e21b8002821310e40014105885e000a078c395000503b61c9800281b3096400140d784a2000a069c2570005)))) (q (q (ReplayFast.packedGroup 6 0x4a455280d5021e4afa016c023005a2be45d2804b091a03cc019884d01cd00ce25089b90b4a404c4d689ab1172272c3628046805b0ee4016804b027d00b657d878322ea2a3405040198052001c00081530f92004c0148023003100a60098001000e008c013c0090079008e00293ed00020fa433285b11e8e0f6c4668e2323aa15640b140158c22010c0f081bd013e179a009c0070002054c00a8011000a4fb448e8027015202ec011804b000a4fb405283a51756004c5d84027800e00040a980bb0032008e3008b988033001c00081530176004400293ed00322eac5808bb10ec6012c137930b030a07bc1d281d52135006600293ed000e00040a9801915f22e9402581850f4639a41d284a1183a193446781ef1e610066000800702a60fa46b483b91cd224bc04488b9130e26144db80a715f61e0c90b8727124e32d435280dd09de20644df4015800a001c9f68023002a2d9c5b78019007a000200cc0070002054c577800921b62d2c0258c49077204b41484015800e005448e8018802b00040a980148033001c411800527da00040a98105001202a41408199004e00645a8925317220ee4096804b0271009e3b1822d053a01040b64023800a2b9400c891d15b1006639a88230002054c0528061002b184407c4011800a2b9456e813315bd003e2d88124800f003c608800f000e20ea006c0db02160052003c91d001e00441459081001a414c66d904d0a52003c093800d20a600441458d41209a001c840800504e6336c00080551cd21e8c25089b900324154293864d0ce2079c07082448033041408687cf01a2019c04c873d00b6041c1074011923a0042003c00f0482001c145908106ea0034093800524620dc413280d106964b8c116843e800f003c8408011001e00340009053020a00542d881270e3e226c1ad800504e60b5489087dd19b6436c1dc812d127a001c49286670992047c8b08234802b0434184832901b500463ee800f210200348298127209a00cc04e400d801e20ec0068019001e00541f9828b1212015c82a891d001e4204093800504e6336c82680230d56323c3d18e870a4e213c231893114a21c2c1198028801b003c41d800f000a09cc00c8015002208bc02b800d20aa044c0959081051638ec01386ef046a10b402584f1027a12840ca89692551009e007822f210200141398e3b19b641341e387a31aca011c0368e3c8033003c41d89090032003c120801521020dd401183710dde000408680d1038605740778235242a0ffa011c00f00990066007883b001e0054095908106ea0904093801920aa09bc98b4019800204140078015025642041ba810d01a2074404a81210d0e024429a902b0c9d0056002800f04e6000408680792102005400c80370a3a08ba00cc00f1076003c07f9055048200041378005001a005403c9081024e09cc66d83e9077238c42c0812d0a3a24c449789ab130e247484d904d00961aac64783c509f629dc0aa401580f200040438015017a009c082801704761a2c32387e4801f0064007812b00f200e200cc00f025600640028001021a01e44308907121202dc466865f119e020c5c9841903161c846ec83e7045a0a1c27987cf0252050448f80908043043408280d103a20254076817f0d0e077c0fd85db0a6a15c425e864f0e12024a008c0030001003e01080b7119e004401080b7001e2cfa010c0110042021400c80010e762164641801101b609d2010c00100321cec42c8c830022001401083e701d600141f38001021a20143c081cf04ba024429b815e8043004400a8001021a006401b87dd0efa09fc2624015800202f4063401180020fa40118011016e0a3c4678a8f033e0054010802d0cd22d945b4805315dd008600280230022005405b88cf051e067c547800107d2008437780cb0cee064c17482ed17d22b6c57b8d0716a500860118011011900560028019016e233c147819f151e000408283e90f9e034449c8099005a19dc0c982df02f244e40c081070322273439e8ed7002a1e9c2818a4303a5004600c80230efa00043ee873b10b2320c008802101b600b403b40218046008401a401180ba006442c8005004600040048021005a2d2c377801116de28645698aef00fa203c75b88cf119a06343348f35026101f639d810501461e0403e405d8046000449c802d001202c2011c91d0032008c02b80b700020fa44678a8f051e067c02e8023000a01fc1478659010211543178183071612fc35293b28103000400c8057000a0a3c05b8a8f119e041408681d31baa04a406a8081017e5462040c00527f901fe00c802300ae02dc00083e9119e2a3c147819f0006017673d8669015205bc5c980538a4e064a001c8af021a010c00181fd0e7a041c029405780020414002810d0f9e02541a58045018a28dc48e81450821008e000810500321cec42c8c830046209c75b81a30202076c2428e6a8047320c0a68781146e076c0808022806f1cec45781d903e9006601b8079016e00640028001006e3c4c467805d02562334335866907d2015c0c98af7173609bc5274037806e0064040805780ba383405b800107d2233446782a11e12067c0c94017821a04143088043040a375400b4037806e015c03f8005005a2b4c5b7851d16bd01fe0008309016601fc0888680816702cc0008309000a015c00c81050476) (ReplayFast.packedGroup 6 0x392009c0010016071438283bf0b2e09bc92d808f11a9002e00083fd123a0004005925b00021b940028007014900460008f890b29002e48e8001000a496c372800b00221894337800100260c2400481470dc2190a009c28f00090046000800b0b2a496c2cb80110e0a1edc0098df70dbd004e0438016802300040058105021a496c06881d1038602540908687025e077c0fd8ae10116004c9c0814e80170004372859724b623540058001000a001c31285950c8a38b46b48fb7138a0ee440e84230e0d002e000849711aa1b9492d859700161c140088617002b003400280cf015d004622d8c9a8017000446a86e524b6002c006cce70c85002e000925b11aa116c2cb85190002165c2ca86450f6a06c402880d10016227c0db81590a82030c6be885f0db205cc32b816b2686075c0a7400b800203442ca8095104e05a2003c00118bd00162c48001800a20ec0058007000a00040a990550f8a08d2005c005000e049c3df8234800b005400c800b000a04ac483807a800b001c0088117000a3c4c011800b0032006c012800d0dde0054000810d198200da012c2750037247400d4023802a004408d80068037000400c800b007224240828015000e1ec40d581b3000a006c0bc817b020e32fc05c80e8803700140088f13002a002c00c877d01c601ac40781bf211236e200ac0190022002c00387b1000a00040868d25001e0584090801507cd006600888b3000d0046008800b0e66001c3d880d3187a00040d3883702ea006400291390212078c0d992f702f100460088fb1000d004600880011272006c332828f0cca002c003891d01360b8200dc0d1003600140688001001601440dc8099020a043439d8009061207cc11d814703523adc27487fd1dee312c25e8062803700040828005021a016c0909139041d00460038fb100ae002e005803b000d002e005800102a62684003400f820206f465f81ac801b00149f6800700021f74006866507b6388c7a3920d001e15643a882f117d5002e7098007802220ec00880050002002c00d812b000e043401184af03f1008e005801b0832241c005812b00d6234200dc01b002200040058007003200944838023005100960008007001600141f3802d025604340fc81710202035c018820f004a0322018c12b021a103c20882d70192025c0c34029800e000420c816111a2137c32c818280470014000800b000e043403481e1037a179c23d81f8803701e400540119212002e0058011000e006c41d9053000a09cc000810d1982247411783c72225006e005883b001600441209081000e00040a98371004e24740184011800e004401f8007002200560008153020a001408687c71a4a06cc03a80330202121c09487710bca179c34a862e80230044005883a8023002c0039081002200541ba891d00990056120800102a641541378105000a04344118281033211bc11680410251004600580070002054c8408015010e0dc2005c00b000e004400284788023001400081531e25002e00d800b000e00fc008400b8016006e0088001021a001c01a802316de330401e400b8022001c01a8029000a4fb40218bb1000200cc00d800b16fd010e0038011006a00149f680a500370004086801b020a1f1c69281b300ea04040948033090e02d43b88aba806b00d45a480350022001c014803f000e00040868cc100861bbc01bc00527da00040868b3716862b3c59c8d952a5a04642508c1d12d2233c9548419006e462a01fc005000204343e380191a4a06cc1f3816100ea040409040358022001c01f803516de00040868cc116fe1ccc3e38cdf123a2e6201fc91d0022001c3e381b3006a00040868cc100360414014800527da00fc5b98b9315b22bd45b191a31c76044c6ca91bf2a5a17e42508c1d0c9a13ac4b488cf2552293c8c5826501aa1a745b881c91c6e070201fc0070f8e1ccc002817d007e1b5c3588d1b19722b4c73c8d651c7a4824742403f830a001400393ed00020fa45af8365247e203c40c8db9097e03da01ac0110182001a014c007002200fc014803502c900a601480008087017c59b403f800e004401c8000807b00145af851d15a500e6086801b0e6625443e3882310b20c8452d813b100a1a747578bc5035d00d60008033821a3302009c6870a6a193a008c0130022001c0198035169100de06a81f8806b2d045088b4327ca1c9c493855308c60d9a019c005000204340148f4708323d8c0fc4029801a09d2009c013002200a459b402d80e603640af40298022001c0008019169207ac5a0401981a61f541038237197e04040ba40138026004400293ed000e078c002800116922d045758acf16722cd401f84f5001a052c53a4013800e078c008800500022d245a08aeb159e2cdc0438b3521b6012c09683b90091004600380050002054c00985c3005200449f68019005a2eac5808bb116fe3d5c1378059020500b6003800102a6004c014800500224fb400c802d0dde00cc57c8ba516ee54b46ca8119022612844b492a9027a012c05d4033806639bc393892722ea154c0e5836680672bec5bc826f2226013c46f8114805b1f242e1802d17562ec45bf8c7f1eae040a016c5c302fa1b5c9468ec280330004009800702a600a40088105000a04342f580190dde02ec0168bab16022ec43b1826f26162a3411681ef16f6)) (q (ReplayFast.packedGroup 4 0x1f6c00a87050c8a1f0c7db8001000a001c2ca88cd08a619d41318192802b01140104003800a000400986e5001622bc0f4801f1cf6000a009c001096e000400987050dca235492d800d0c2e0efc66280152a62190a00ac001000a23542ca800b038e1b7c7db80052436428c00381488027000400683fd0002001400587cf0dca03441a5809900a207fc0dc819b056603343178070801b00041fe8909000205dc46a891d0dca496c6628001001a05dc46a925b123a0054372400d8002001448e800b0dca07b400f8e7b00022474372925b02ee23540d8800c801700041fe890900020ff448e8007000a000492d800b014a1b92005c00107fa0004009800b0b2e07143828019002e1b7c00087270c8619143de8ca6802f005c013800a8033000400b800b24b6009c00e40178002496c00b801d179e235200bc001002e211446a8bcf24b5005e00580130c2202b2009c00107fa0014000801324b6165c00b80090dbe007c00e80190dca1b1c07240198002001491f8624802f000400581c50e0a496c2cb801716c21b7a00bc00111aa496c5e780010016208c39a8013038a1c1492d8845015a201444f8539123a000446a845b092e165c00b8c9b0c2d005e067806e8027000400580650c2e0004005925b0b2e004c01386df003e00740028e6f0d4a) (q (ReplayFast.packedGroup 3 0x40028003001a18c430b86e50c4a04ac92d8595001622bc0038705077e491436f800900562352006c001000a1b9400186250dba02ac0028001019e000c37285950c4a002c457800703ee491436f8859001a46640e687a6801b002c42c80cf03ee0c8440688070a723adc414816b01f648a40914007800a000437280030c4a002c245923e800700041fe80010016000c484925b0182001c30b800d0a3a190a006c00b00061f1c0078d2502d607240b34007800205dc03288d5060a190a001c00107fa242400083fd123a00041fe80010dca003430b80030c8636d4000800500061b9400983e90b2a002c06f802f0dbe) (ReplayFast.packedGroup 2 0x107fa2474000800500061894372800b000e1f1c399800919be190a004c001000a000c31286e5247e0004005800701ea1f1c0d9880f003e254442c840300fa2ada003c00107fa247400080030c4a001c37280110c89001e00083fd123a000400280030c4a1b9433786dd088a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h58 h59 h61 h91 h100 h105 h120 h122 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u64 := (R u128 Z3264 128)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z789,Z3903,Z789,Z789⟩,Z1459,Z2203⟩,⟨⟨(R u7 Z294 7),(R u120 Z2892 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z948 u91 91),Z3975,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1614,Z2357⟩,⟨⟨Z466,(R u128 Z3294 128),Z466,Z466⟩,⟨(R u70 Z1102 70),Z4047,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z622,Z3521,Z622,Z622⟩,⟨(R (R Z1294 u58 58) u154 154),Z4132,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u7 Z1976 7),Z2610⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2777 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,Z2261⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z990,Z3993,Z990,Z990⟩,(R u1 Z1649 1),Z2380⟩,⟨⟨Z507,Z3317,Z507,Z507⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1824 u44 44) u164 164),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3633,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1327 27),Z4151,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z2022,Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2797,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z868,Z3939,Z868,Z868⟩,Z1518,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z385 1),(R u128 Z3096 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1028 u5 5),Z4011,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1695,Z2399⟩,⟨⟨Z554,Z3378,Z554,Z554⟩,⟨(R u120 Z1196 120),(R Z4096 u32 32),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1895,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z697 7),Z3701,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1384 27),Z2086,Z2662⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2837 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z896,Z3957,Z896,Z896⟩,(R u27 Z1552 27),Z2333⟩,⟨⟨Z434,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z434,Z434⟩,⟨(R u6 Z1063 6),Z4029,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1741 u100 100),Z2427⟩,⟨⟨Z578,Z3441,Z578,Z578⟩,⟨(R u57 Z1235 57),Z4114,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1940 70),Z2570⟩,⟨⟨Z735,Z3820,Z735,Z735⟩,(R Z1423 u91 91),(R Z2165 u105 105),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2750 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z795 1),Z3907,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,Z2215⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R u120 Z2899 120) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z954,Z3979,Z954,Z954⟩,(R u128 Z1623 128),Z2361⟩,⟨⟨Z474,(R u128 (R u120 Z3299 120) 128),Z474,Z474⟩,⟨(R u7 Z1113 7),Z4052,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1794 u100 100),Z2466⟩,⟨⟨(R Z630 u69 69),Z3546,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1300,Z4137,Z1300,Z1300⟩,(R u71 Z1991 71),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2783 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z837 65),Z3925,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1502 u32 32),(R Z2270 u100 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3028 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z998,Z3997,Z998,Z998⟩,(R u1 Z1656 1),Z2384⟩,⟨⟨(R Z525 u91 91),Z3321,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z670 70),Z3644,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1336 27),Z4156,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u120 Z2045 120),Z2643⟩⟩,⟨⟨⟨Z141,Z2818,Z141,Z141⟩,⟨Z873,Z3943,Z873,Z873⟩,Z1526,Z2306⟩,⟨⟨(R u65 Z399 65),Z3158,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1037,Z4015,Z1037,Z1037⟩,Z1701,Z2410⟩,⟨⟨Z560,Z3385,Z560,Z560⟩,⟨(R u120 Z1204 120),(R Z4101 u32 32),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1905,Z2545⟩,⟨⟨(R u7 Z704 7),Z3749,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,Z2126,Z2675⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2841 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z902,Z3961,Z902,Z902⟩,Z1563,Z2337⟩,⟨⟨Z443,(R (R (R Z3237 u59 59) u61 61) u191 191),Z443,Z443⟩,⟨(R u6 Z1071 6),Z4034,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1745 u100 100),Z2432⟩,⟨⟨Z596,Z3469,Z596,Z596⟩,⟨(R u121 Z1260 121),Z4118,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1947 70),Z2577⟩,⟨⟨(R Z760 u32 32),Z3825,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1428,(R Z2169 u122 122),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),(R Z3913 u32 32),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1477 u125 125),(R Z2220 u105 105)⟩,⟨⟨(R u71 Z308 71),(R u120 Z2904 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z975 u148 148),Z3983,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u128 Z1629 128),Z2366⟩,⟨⟨Z481,(R u128 (R u120 Z3304 120) 128),Z481,Z481⟩,⟨(R u7 Z1122 7),Z4056,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,(R u128 Z2473 128)⟩,⟨⟨(R u6 Z641 6),Z3602,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1307,Z4141,Z1307,Z1307⟩,(R u71 Z2000 71),Z2624⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2787,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z847,Z3929,Z847,Z847⟩,Z1509,(R Z2275 u100 100)⟩,⟨⟨Z368,(R Z3050 u91 91),Z368,Z368⟩,⟨Z1002,Z4001,Z1002,Z1002⟩,(R u65 Z1670 65),Z2388⟩,⟨⟨Z529,Z3328,Z529,Z529⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,Z2511⟩,⟨⟨(R u70 Z677 70),Z3663,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R (R u27 Z1346 27) u59 59) u155 155),Z4161,(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R (R u27 Z1346 27) u59 59) u155 155)⟩,(R u57 Z2070 57),Z2647⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2823,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z880,Z3947,Z880,Z880⟩,Z1531,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z411 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,(R Z4020 u100 100),Z1045,Z1045⟩,Z1710,Z2414⟩,⟨⟨Z566,Z3412,Z566,Z566⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4105 u100 100),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1918 6),Z2553⟩,⟨⟨(R u71 Z720 71),Z3757,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2682⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2846,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u27 Z913 27),Z3965,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1575,Z2342⟩,⟨⟨Z450,(R u128 Z3247 128),Z450,Z450⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2437⟩,⟨⟨Z607,Z3489,Z607,Z607⟩,⟨Z1274,Z4123,Z1274,Z1274⟩,Z1952,Z2586⟩,⟨⟨Z771,Z3895,Z771,Z771⟩,(R (R Z1450 u61 61) u157 157),Z2185,(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z821 65),Z3917,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,Z2253⟩,⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z980,(R Z3989 u32 32),Z980,Z980⟩,Z1634,Z2374⟩,⟨⟨(R u27 Z493 27),(R u128 (R u120 Z3308 120) 128),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1812,(R u128 Z2480 128)⟩,⟨⟨(R u6 Z648 6),Z3610,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1318 u122 122),Z4146,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2005,Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2792 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z858,Z3935,Z858,Z858⟩,Z1513,Z2281⟩,⟨⟨(R u1 Z377 1),(R u128 Z3085 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1019,Z4005,Z1019,Z1019⟩,(R u65 Z1682 65),Z2394⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3372,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1190,(R Z4092 u32 32),Z1190,Z1190⟩,Z1886,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z688 7),Z3689,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1377 27),(R u57 Z2078 57),Z2655⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2833 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z889,(R Z3953 u32 32),Z889,Z889⟩,(R u27 Z1546 27),Z2329⟩,⟨⟨Z425,(R u128 Z3200 128),Z425,Z425⟩,⟨(R Z1054 u69 69),Z4024,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1724,Z2421⟩,⟨⟨Z574,Z3422,Z574,Z574⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4110 u100 100),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1924 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z727 71),Z3813,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,Z2156,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2858,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z928,Z3969,Z928,Z928⟩,(R Z1583 u91 91),Z2348⟩,⟨⟨Z457,(R Z3263 u125 125),Z457,Z457⟩,⟨(R u70 Z1093 70),Z4042,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,⟨Z1286,Z4127,Z1286,Z1286⟩,(R u7 Z1968 7),(R Z2592 u122 122)⟩,⟨⟨Z778,Z3899,Z778,Z778⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2745,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,Z3904,Z790,Z790⟩,Z1460,Z2205⟩,⟨⟨(R u7 Z295 7),(R u128 (R u120 Z2893 120) 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z949 u91 91),Z3976,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u128 Z1617 128),Z2358⟩,⟨⟨Z468,(R u128 (R u120 Z3295 120) 128),Z468,Z468⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,Z2463⟩,⟨⟨Z625,Z3522,Z625,Z625⟩,⟨(R (R Z1295 u58 58) u154 154),Z4133,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u7 Z1977 7),Z2613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2780 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z832 65),Z3922,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,Z2262⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,Z3994,Z992,Z992⟩,(R u1 Z1650 1),Z2381⟩,⟨⟨Z513,Z3318,Z513,Z513⟩,⟨(R u71 Z1144 71),Z4080,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1825 u44 44) u164 164),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3635,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1328 27),Z4152,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R Z2034 u56 56),Z2640⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2804,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z870,Z3940,Z870,Z870⟩,Z1519,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z386 1),(R u128 Z3097 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1032,Z4012,Z1032,Z1032⟩,Z1696,Z2401⟩,⟨⟨Z555,Z3380,Z555,Z555⟩,⟨(R u120 Z1198 120),(R Z4097 u32 32),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1900 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z700 7),Z3703,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1385 27),Z2117,Z2663⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2838 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z897,Z3958,Z897,Z897⟩,(R u27 Z1553 27),Z2334⟩,⟨⟨Z437,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z437,Z437⟩,⟨(R u6 Z1065 6),Z4030,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1742 u100 100),Z2429⟩,⟨⟨Z579,Z3443,Z579,Z579⟩,⟨(R u121 Z1249 121),Z4115,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1941 70),Z2571⟩,⟨⟨Z739,Z3821,Z739,Z739⟩,(R Z1424 u91 91),(R (R Z2166 u105 105) u122 122),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2751 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z798 1),Z3908,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,(R Z2217 u105 105)⟩,⟨⟨(R u71 Z301 71),(R u128 (R u120 Z2900 120) 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z972 u148 148),Z3980,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u128 Z1626 128),Z2362⟩,⟨⟨(R u27 Z477 27),(R u128 Z3300 128),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1795 u100 100),(R u128 Z2467 128)⟩,⟨⟨(R Z631 u69 69),Z3550,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1301,Z4138,Z1301,Z1301⟩,(R u71 Z1993 71),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2784,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z840,Z3926,Z840,Z840⟩,(R Z1505 u32 32),(R Z2271 u100 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3036 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z999,Z3998,Z999,Z999⟩,(R u1 Z1658 1),Z2385⟩,⟨⟨(R Z526 u91 91),Z3323,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z673 70),Z3645,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1339 27),Z4157,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u120 Z2051 120),Z2644⟩⟩,⟨⟨⟨Z161,Z2819,Z161,Z161⟩,⟨Z875,Z3944,Z875,Z875⟩,Z1528,Z2311⟩,⟨⟨(R u65 Z402 65),Z3178,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1039,Z4016,Z1039,Z1039⟩,Z1704,Z2411⟩,⟨⟨Z562,Z3386,Z562,Z562⟩,⟨(R u120 Z1207 120),(R Z4102 u100 100),(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u6 Z1912 6),Z2547⟩,⟨⟨(R u7 Z706 7),Z3753,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,Z2135,Z2677⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2843,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u27 Z903 27),Z3962,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1564,Z2339⟩,⟨⟨Z446,(R u128 Z3243 128),Z446,Z446⟩,⟨(R u6 Z1073 6),(R Z4035 u32 32),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2433⟩,⟨⟨Z599,Z3470,Z599,Z599⟩,⟨(R u121 Z1261 121),Z4120,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1949 70),Z2579⟩,⟨⟨(R Z763 u32 32),Z3854,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1430,Z2170,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z809 1),(R Z3914 u32 32),(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1478 u125 125),(R Z2222 u105 105)⟩,⟨⟨(R u71 Z309 71),(R u120 Z2908 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z976 u148 148),Z3984,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u128 Z1631 128),Z2367⟩,⟨⟨(R u27 Z484 27),(R u128 (R u120 Z3305 120) 128),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1124 7),Z4057,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1803,Z2474⟩,⟨⟨(R u6 Z642 6),Z3603,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1309,Z4142,Z1309,Z1309⟩,(R u71 Z2002 71),Z2625⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2788,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z849,Z3930,Z849,Z849⟩,Z1510,Z2276⟩,⟨⟨(R u1 Z370 1),Z3052,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z4002,Z1003,Z1003⟩,(R u65 Z1673 65),Z2389⟩,⟨⟨Z532,Z3351,Z532,Z532⟩,⟨Z1158,Z4089,Z1158,Z1158⟩,Z1881,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z679 70),Z3665,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R (R u27 Z1347 27) u59 59) u155 155),Z4165,(R (R (R u27 Z1347 27) u59 59) u155 155),(R (R (R u27 Z1347 27) u59 59) u155 155)⟩,(R u57 Z2072 57),Z2649⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2824,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z882,Z3948,Z882,Z882⟩,Z1533,(R Z2326 u125 125)⟩,⟨⟨(R Z417 u105 105),(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1048,Z4021,Z1048,Z1048⟩,Z1715,Z2415⟩,⟨⟨Z568,Z3413,Z568,Z568⟩,⟨(R u57 Z1223 57),(R Z4106 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1920 6),Z2554⟩,⟨⟨(R u71 Z721 71),Z3773,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R (R Z2142 u58 58) u170 170),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2847,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u27 Z916 27),Z3966,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1576,Z2343⟩,⟨⟨Z451,Z3255,Z451,Z451⟩,⟨(R u70 Z1086 70),Z4039,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2439⟩,⟨⟨Z609,Z3491,Z609,Z609⟩,⟨Z1275,Z4124,Z1275,Z1275⟩,Z1958,(R Z2588 u122 122)⟩,⟨⟨Z772,Z3896,Z772,Z772⟩,(R (R Z1451 u61 61) u157 157),Z2188,(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2770,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z824 65),Z3918,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,Z2255⟩,⟨⟨(R u71 Z313 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z981,(R Z3990 u32 32),Z981,Z981⟩,Z1640,Z2376⟩,⟨⟨Z496,(R u128 Z3309 128),Z496,Z496⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1820 u44 44) u164 164),Z2483⟩,⟨⟨(R u6 Z650 6),Z3611,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1319 u122 122),Z4147,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2011,Z2633⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2793 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z860,Z3936,Z860,Z860⟩,Z1514,Z2283⟩,⟨⟨(R u1 Z379 1),Z3086,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1022,Z4006,Z1022,Z1022⟩,(R u65 Z1685 65),Z2395⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3373,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1191,(R Z4093 u32 32),Z1191,Z1191⟩,Z1889,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z691 7),Z3690,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1378 27),(R u57 Z2080 57),Z2656⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2834 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z892,(R Z3954 u32 32),Z892,Z892⟩,(R u27 Z1547 27),Z2330⟩,⟨⟨Z428,(R (R Z3209 u122 122) u125 125),Z428,Z428⟩,⟨(R Z1055 u69 69),Z4025,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1725,Z2422⟩,⟨⟨Z575,Z3424,Z575,Z575⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4111 u100 100),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1925 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,Z2158,(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 (R u120 Z2887 120) 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z931,Z3970,Z931,Z931⟩,Z1584,Z2351⟩,⟨⟨Z459,(R u128 Z3291 128),Z459,Z459⟩,⟨(R u70 Z1095 70),Z4043,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1768,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z616,Z3505,Z616,Z616⟩,⟨(R (R Z1291 u58 58) u154 154),Z4129,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u7 Z1971 7),(R Z2593 u122 122)⟩,⟨⟨Z781,Z3900,Z781,Z781⟩,Z1455,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2747 u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z791,Z3905,Z791,Z791⟩,Z1462,Z2213⟩,⟨⟨(R u7 Z296 7),(R u128 (R u120 Z2896 120) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z950 u91 91),Z3977,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u128 Z1620 128),Z2359⟩,⟨⟨Z469,(R u128 Z3297 128),Z469,Z469⟩,⟨Z1105,(R Z4050 u32 32),Z1105,Z1105⟩,Z1786,(R u128 Z2464 128)⟩,⟨⟨(R Z627 u69 69),Z3524,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1297,Z4134,Z1297,Z1297⟩,(R u7 Z1978 7),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨Z35,(R u120 Z2781 120),Z35,Z35⟩,⟨(R u65 Z834 65),Z3923,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,Z2265⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3026 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z993,Z3995,Z993,Z993⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨(R Z521 u91 91),Z3319,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3641,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1333 27),Z4153,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R Z2035 u56 56),Z2641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z871,Z3941,Z871,Z871⟩,Z1520,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z391 u137 137),Z3098,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1034,Z4013,Z1034,Z1034⟩,Z1698,Z2404⟩,⟨⟨Z556,Z3382,Z556,Z556⟩,⟨Z1200,(R Z4099 u32 32),Z1200,Z1200⟩,(R Z1901 u69 69),Z2537⟩,⟨⟨(R u7 Z701 7),Z3706,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,Z2122,Z2667⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2839 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z898,Z3959,Z898,Z898⟩,(R Z1558 u32 32),Z2335⟩,⟨⟨Z440,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z440,Z440⟩,⟨(R u6 Z1067 6),Z4031,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1743 u100 100),Z2430⟩,⟨⟨Z580,Z3445,Z580,Z580⟩,⟨(R u121 Z1251 121),Z4116,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1944 70),Z2573⟩,⟨⟨Z746,Z3823,Z746,Z746⟩,(R Z1425 u91 91),(R (R Z2167 u105 105) u122 122),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2752 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z800 1),Z3911,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1471,(R Z2218 u105 105)⟩,⟨⟨(R u71 Z302 71),(R u128 (R u120 Z2902 120) 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z973 u148 148),Z3981,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1627,Z2363⟩,⟨⟨Z478,(R u128 (R u120 Z3301 120) 128),Z478,Z478⟩,⟨(R u7 Z1118 7),Z4054,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1796 u100 100),(R u128 Z2469 128)⟩,⟨⟨Z633,Z3598,Z633,Z633⟩,⟨Z1303,Z4139,Z1303,Z1303⟩,(R u71 Z1997 71),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2785,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z845,Z3927,Z845,Z845⟩,Z1506,(R Z2273 u100 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3037 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1000,Z3999,Z1000,Z1000⟩,(R u1 Z1659 1),Z2386⟩,⟨⟨Z527,Z3326,Z527,Z527⟩,⟨(R u71 Z1153 71),Z4085,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z674 70),Z3651,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R (R u27 Z1344 27) u59 59) u155 155),Z4159,(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R (R u27 Z1344 27) u59 59) u155 155)⟩,(R Z2059 u100 100),Z2645⟩⟩,⟨⟨⟨Z162,Z2820,Z162,Z162⟩,⟨Z876,Z3945,Z876,Z876⟩,Z1529,Z2317⟩,⟨⟨(R u65 Z405 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z4018,Z1041,Z1041⟩,Z1705,Z2412⟩,⟨⟨Z563,Z3388,Z563,Z563⟩,⟨Z1210,(R Z4103 u100 100),Z1210,Z1210⟩,(R u6 Z1914 6),Z2548⟩,⟨⟨(R u71 Z714 71),Z3755,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2844,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z905,Z3963,Z905,Z905⟩,Z1569,Z2340⟩,⟨⟨Z447,(R u128 Z3244 128),Z447,Z447⟩,⟨(R u6 Z1074 6),(R Z4036 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2434⟩,⟨⟨(R Z601 u5 5),Z3472,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1263 u91 91),Z4121,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1950 70),Z2580⟩,⟨⟨Z768,Z3866,Z768,Z768⟩,Z1431,Z2181,(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z811 1),(R Z3915 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1479 u125 125),Z2250⟩,⟨⟨(R u71 Z310 71),(R u57 Z2926 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z977 u148 148),Z3987,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u128 Z1632 128),Z2368⟩,⟨⟨(R u27 Z486 27),(R u128 Z3306 128),(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1126 7),Z4058,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1806,(R u128 Z2475 128)⟩,⟨⟨(R u6 Z644 6),Z3606,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,Z4144,Z1312,Z1312⟩,(R u71 Z2003 71),Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2790 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z854,Z3933,Z854,Z854⟩,Z1511,Z2278⟩,⟨⟨(R u1 Z373 1),(R u128 Z3083 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z4003,Z1004,Z1004⟩,(R u65 Z1676 65),Z2390⟩,⟨⟨Z533,Z3352,Z533,Z533⟩,⟨Z1163,(R (R Z4090 u32 32) u100 100),Z1163,Z1163⟩,Z1883,(R u121 Z2519 121)⟩,⟨⟨Z682,Z3668,Z682,Z682⟩,⟨(R (R (R u27 Z1348 27) u59 59) u155 155),Z4166,(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R (R u27 Z1348 27) u59 59) u155 155)⟩,(R u57 Z2074 57),Z2650⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2829 u56 56),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z884,Z3951,Z884,Z884⟩,Z1534,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z421,(R u128 Z3198 128),Z421,Z421⟩,⟨(R Z1051 u69 69),Z4022,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,Z2419⟩,⟨⟨Z569,Z3415,Z569,Z569⟩,⟨(R u57 Z1225 57),(R Z4107 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1921 6),Z2560⟩,⟨⟨(R u71 Z723 71),Z3810,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2849,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z921,Z3967,Z921,Z921⟩,(R Z1581 u91 91),Z2345⟩,⟨⟨Z453,Z3256,Z453,Z453⟩,⟨(R u70 Z1089 70),Z4040,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,Z2444⟩,⟨⟨Z610,Z3495,Z610,Z610⟩,⟨Z1277,Z4125,Z1277,Z1277⟩,(R u7 Z1965 7),(R Z2589 u122 122)⟩,⟨⟨Z775,Z3897,Z775,Z775⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z826 65),Z3919,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2256⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2936 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z984,(R Z3991 u100 100),Z984,Z984⟩,(R u1 Z1644 1),Z2378⟩,⟨⟨Z501,(R u128 (R u120 Z3310 120) 128),Z501,Z501⟩,⟨(R Z1132 u151 151),(R Z4077 u32 32),(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R (R Z1821 u44 44) u164 164),Z2488⟩,⟨⟨(R u6 Z651 6),Z3613,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1320 u122 122),Z4148,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2013,Z2636⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2794 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z863,Z3937,Z863,Z863⟩,Z1516,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z382 1),Z3087,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z4009,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1687 u105 105),Z2396⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3375,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u120 Z1193 120),(R Z4094 u32 32),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1890,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z694 7),Z3696,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1379 27),(R u57 Z2081 57),Z2657⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2835 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z894,(R Z3955 u100 100),Z894,Z894⟩,Z1549,Z2331⟩,⟨⟨Z431,Z3211,Z431,Z431⟩,⟨(R Z1056 u69 69),Z4026,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,Z2424⟩,⟨⟨Z576,Z3425,Z576,Z576⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4112 u100 100),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1935 70),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,Z2161,Z2700⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u128 (R u120 Z2890 120) 128),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z937,Z3973,Z937,Z937⟩,(R Z1585 u91 91),Z2353⟩,⟨⟨Z460,(R u128 (R u120 Z3292 120) 128),Z460,Z460⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1769,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z618,Z3517,Z618,Z618⟩,⟨(R (R Z1292 u58 58) u154 154),Z4130,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u7 Z1973 7),Z2594⟩,⟨⟨Z784,Z3901,Z784,Z784⟩,Z1456,Z2201,Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2748 u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z792,Z3906,Z792,Z792⟩,Z1465,Z2214⟩,⟨⟨(R u7 Z297 7),(R u120 Z2898 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z951,Z3978,Z951,Z951⟩,(R u128 Z1622 128),Z2360⟩,⟨⟨Z472,(R u128 (R u120 Z3298 120) 128),Z472,Z472⟩,⟨Z1110,(R Z4051 u100 100),Z1110,Z1110⟩,Z1789,Z2465⟩,⟨⟨(R Z628 u69 69),Z3545,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1298,Z4135,Z1298,Z1298⟩,(R u71 Z1988 71),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2782 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z835 65),Z3924,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,Z2268⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3027 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z995,Z3996,Z995,Z995⟩,(R u1 Z1655 1),Z2383⟩,⟨⟨(R Z524 u91 91),Z3320,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1148 71),Z4082,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z668 70),Z3642,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1334 27),Z4155,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u120 Z2040 120),Z2642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2817,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z872,Z3942,Z872,Z872⟩,Z1525,Z2304⟩,⟨⟨(R u65 Z396 65),(R Z3102 u122 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1035,Z4014,Z1035,Z1035⟩,Z1699,Z2409⟩,⟨⟨Z557,Z3384,Z557,Z557⟩,⟨(R u120 Z1202 120),(R Z4100 u32 32),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1902 u69 69),Z2541⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,Z2124,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2840 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u27 Z900 27),Z3960,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1562,Z2336⟩,⟨⟨Z442,(R (R (R Z3236 u59 59) u64 64) u191 191),Z442,Z442⟩,⟨(R u6 Z1069 6),Z4032,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1744,Z2431⟩,⟨⟨Z590,Z3446,Z590,Z590⟩,⟨(R u121 Z1252 121),Z4117,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1946 70),Z2574⟩,⟨⟨Z752,Z3824,Z752,Z752⟩,(R Z1426 u91 91),(R (R Z2168 u105 105) u122 122),Z2707⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2753,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3912,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1476 u125 125),(R Z2219 u105 105)⟩,⟨⟨(R u71 Z303 71),(R u128 (R u120 Z2903 120) 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z974 u148 148),Z3982,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u128 Z1628 128),Z2365⟩,⟨⟨(R u27 Z480 27),(R u128 Z3303 128),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1120 7),Z4055,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1797 u100 100),(R u128 Z2471 128)⟩,⟨⟨(R u6 Z638 6),Z3599,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1306,Z4140,Z1306,Z1306⟩,(R u71 Z1999 71),Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2786,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z846,Z3928,Z846,Z846⟩,Z1508,(R Z2274 u100 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3039 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1001,Z4000,Z1001,Z1001⟩,(R Z1661 u161 161),Z2387⟩,⟨⟨Z528,Z3327,Z528,Z528⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3661,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R (R u27 Z1345 27) u59 59) u155 155),Z4160,(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R (R u27 Z1345 27) u59 59) u155 155)⟩,(R u57 Z2067 57),Z2646⟩⟩,⟨⟨⟨Z163,Z2821,Z163,Z163⟩,⟨Z878,Z3946,Z878,Z878⟩,Z1530,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z408 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1043,(R Z4019 u32 32),Z1043,Z1043⟩,Z1707,Z2413⟩,⟨⟨Z564,Z3390,Z564,Z564⟩,⟨Z1216,(R Z4104 u100 100),Z1216,Z1216⟩,(R u6 Z1915 6),Z2551⟩,⟨⟨(R u71 Z717 71),Z3756,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2845,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u27 Z907 27),Z3964,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1570,Z2341⟩,⟨⟨Z448,(R u128 Z3245 128),Z448,Z448⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2435⟩,⟨⟨(R Z602 u5 5),Z3488,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4122,Z1269,Z1269⟩,(R u70 Z1951 70),Z2583⟩,⟨⟨Z769,Z3868,Z769,Z769⟩,Z1434,Z2183,(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z814 u145 145),(R Z3916 u100 100),(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1480 u125 125),Z2252⟩,⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z979,Z3988,Z979,Z979⟩,(R u128 Z1633 128),Z2372⟩,⟨⟨(R u27 Z490 27),(R u128 (R u120 Z3307 120) 128),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1811,(R u128 Z2477 128)⟩,⟨⟨(R u6 Z647 6),Z3608,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1317 u122 122),Z4145,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2004 71),Z2629⟩⟩,⟨⟨⟨Z88,(R u120 Z2791 120),Z88,Z88⟩,⟨Z856,Z3934,Z856,Z856⟩,Z1512,Z2280⟩,⟨⟨(R u1 Z376 1),(R u128 Z3084 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1017,Z4004,Z1017,Z1017⟩,(R u65 Z1679 65),Z2392⟩,⟨⟨Z538,Z3353,Z538,Z538⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4091 u32 32),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1884,(R u121 Z2522 121)⟩,⟨⟨Z686,Z3670,Z686,Z686⟩,⟨Z1375,Z4167,Z1375,Z1375⟩,(R u57 Z2076 57),Z2651⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2830 u56 56),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z886,Z3952,Z886,Z886⟩,(R u27 Z1545 27),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z424,(R u128 Z3199 128),Z424,Z424⟩,⟨(R Z1053 u69 69),Z4023,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1718,Z2420⟩,⟨⟨Z571,Z3417,Z571,Z571⟩,⟨(R u57 Z1226 57),(R Z4108 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1923 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),Z3811,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2154,Z2688⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2850,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z925,Z3968,Z925,Z925⟩,(R Z1582 u91 91),Z2346⟩,⟨⟨Z454,Z3257,Z454,Z454⟩,⟨(R u70 Z1091 70),Z4041,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,Z2450⟩,⟨⟨Z612,Z3500,Z612,Z612⟩,⟨Z1280,Z4126,Z1280,Z1280⟩,(R u7 Z1967 7),(R Z2591 u122 122)⟩,⟨⟨Z777,Z3898,Z777,Z777⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2776 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z828 65),Z3920,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,Z2259⟩,⟨⟨Z315,(R u121 Z2938 121),Z315,Z315⟩,⟨Z986,(R Z3992 u100 100),Z986,Z986⟩,(R u1 Z1647 1),Z2379⟩,⟨⟨Z504,(R u128 Z3313 128),Z504,Z504⟩,⟨(R u71 Z1139 71),(R Z4078 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1823 u44 44) u164 164),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3632,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),Z4150,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2016,Z2638⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2796,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z866,Z3938,Z866,Z866⟩,Z1517,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z383 1),(R u128 Z3095 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1027 u5 5),Z4010,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,Z2398⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3376,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1194,(R Z4095 u32 32),Z1194,Z1194⟩,Z1892,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z695 7),Z3697,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1383 27),(R u57 Z2083 57),Z2661⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2836 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z895,(R Z3956 u100 100),Z895,Z895⟩,Z1550,Z2332⟩,⟨⟨Z433,Z3231,Z433,Z433⟩,⟨Z1057,Z4027,Z1057,Z1057⟩,Z1736,Z2425⟩,⟨⟨Z577,Z3427,Z577,Z577⟩,⟨(R u57 Z1234 57),Z4113,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1938 70),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z732 71),Z3818,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1422 u91 91),(R (R Z2164 u105 105) u122 122),Z2701⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u120 Z2891 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z945 u91 91),Z3974,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1586 u91 91),Z2356⟩,⟨⟨Z463,(R u128 Z3293 128),Z463,Z463⟩,⟨(R u70 Z1100 70),Z4046,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1772,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z619,Z3519,Z619,Z619⟩,⟨(R (R Z1293 u58 58) u154 154),Z4131,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u7 Z1974 7),Z2607⟩,⟨⟨Z787,Z3902,Z787,Z787⟩,Z1457,Z2202,Z2739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
