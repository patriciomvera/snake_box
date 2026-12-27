import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471313 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1720444884026638398) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 10201653272) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 8265136760400524181660)) (node (node (lf 1433745) (lf 3391763) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 16644243480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15503777987) (lf 13060754226330580041762)) (node (node (lf 87421443301523) (lf 3547567) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318524526761) (lf 138553498501216) (lf 97318524526761) (lf 97318524526761)) (lf 6375989319) (lf 15638241449)) (node (node (lf 14832378013) (lf 3482023) (lf 14832378013) (lf 14832378013)) (lf 864792845361676440) (lf 1540282755110715414) (lf 9372026984762097385646))) (node (node (node (lf 1597603) (lf 141304358904033) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 15435874311) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744801) (lf 8523604059)) (node (node (lf 1712273) (lf 3277089) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 12886376500) (lf 1417261) (lf 1417261)) (lf 15638077577) (lf 130307766132901)) (node (node (lf 101715631349909) (lf 3211601) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 139654889193596) (lf 3557187619) (lf 3557187619)) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 104466222637226) (lf 12765570287955625000986) (lf 141303419347177))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 12482723857) (lf 127005338427555) (lf 127005338427555)) (lf 5570601027) (lf 1144037465621381278)) (node (node (lf 46730922074131) (lf 3162411) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 14698537163) (lf 61029808136231)) (node (node (lf 50031738707987) (lf 3440987) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608667668) (lf 745555) (lf 16980484301)) (node (node (lf 106113677910173) (lf 10201636888) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 53332555816989) (lf 17047683302))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 89464347826474012186542088) (lf 2031633) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13758931139) (lf 141302345474257)) (node (node (lf 117110136316053) (lf 3522869) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (lf 15906480331) (lf 62129454227497)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (lf 1396149972701069334) (lf 121510599237781) (lf 69826438291535)) (node (node (lf 6644080675) (lf 15301910628) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697964) (lf 123709890977997) (lf 208915598639164)))) (node (node (node (node (lf 286739) (lf 17249067231) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 12080701492) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 9298167940976408625308)) (node (node (lf 1695879) (lf 3227925) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 102265856147496) (lf 32438613270563) (lf 32438613270563)) (lf 14027382981) (lf 59930162520133)) (node (node (lf 18143619768341) (lf 3293509) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 16644866148) (lf 132503030849705) (lf 132503030849705)) (lf 14027448519) (lf 16712016041)) (node (node (lf 8117414157133615939732) (lf 3473779) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120665752) (lf 16711885013) (lf 13577312605488510992464))) (node (node (node (lf 172037) (lf 141304224751841) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 2031623) (lf 2751782947) (lf 2751782947)) (lf 141300197728433) (lf 8523604047)) (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 125356405981236) (lf 7315267629) (lf 7315267629)) (lf 1044953874094915720) (lf 129757943210148)) (node (node (lf 101715631349897) (lf 3424597) (lf 101715631349897) (lf 101715631349897)) (lf 417811) (lf 15101206735) (lf 68727060930605)) (node (node (lf 10671579287) (lf 3408255) (lf 10671579287) (lf 10671579287)) (lf 104466155389082) (lf 122610379350171) (lf 9445818464107210014896))) (node (node (node (lf 9739988966106397196292) (lf 3227907) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035923583015338118) (lf 14227767313) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644392003) (lf 1585320401457348688)) (node (node (lf 46732801155093) (lf 3309867) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 14228652116) (lf 1433647) (lf 1433647)) (lf 5436448843) (lf 13208364209916567142438)) (node (node (lf 87421711769747) (lf 3318163) (lf 87421711769747) (lf 87421711769747)) (lf 103366442524836) (lf 6107586579) (lf 132507057823917)) (node (node (lf 106113677893785) (lf 12080685108) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 68725718605901) (lf 16712016089))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 17046683665) (lf 101716168335525) (lf 101716168335525)) (lf 125907840311491) (lf 141302345375905)) (node (node (lf 7822230218758660702340) (lf 3473719) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (lf 14832738501) (lf 128108608659625)) (node (node (lf 6241361947) (lf 3506535) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 120960776315028) (lf 17114734831)) (node (node (lf 6644129827) (lf 16107217008) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 139103053766869) (lf 141304224522429)))) (node (node (node (node (lf 1204357) (lf 17114587327) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 14227767303) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287591070) (lf 69825498701915)) (node (node (lf 927837191354318982) (lf 3490073) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 123156577386536) (lf 102815948431523) (lf 102815948431523)) (lf 15638143175) (lf 57731139018789)) (node (node (lf 10330320810210796666888) (lf 3227975) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607917) (lf 16644882534) (lf 132504104607917) (lf 132504104607917)) (lf 14966972619) (lf 15906463915)) (node (node (lf 4228128799) (lf 3449251) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 15101272217) (lf 13577312605488242360368))) (node (node (node (lf 1220741) (lf 141304224555201) (lf 1220741) (lf 1220741)) (node (lf 6912548903) (lf 17046683655) (lf 6912548903) (lf 6912548903)) (lf 7121298999747529801888) (lf 123710025195679)) (node (node (lf 5570256915) (lf 3211559) (lf 5570256915) (lf 5570256915)) (node (lf 90673421238059478307651620) (lf 138550545711156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 7969822186296669536392) (lf 3359063) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834773) (lf 16174948557) (lf 13429788191944442740780)) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 122060556427418) (lf 9445818463007429755056))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 57727112241189) (lf 15033171985) (lf 57727112241189) (lf 57727112241189)) (lf 111063963566275) (lf 1585320401457250336)) (node (node (lf 86321931657363) (lf 3211569) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 15436611686) (lf 3154468903) (lf 3154468903)) (lf 6241787981) (lf 16040911015)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 46734814781461) (lf 139104127590573)) (node (node (lf 7084274890716363292816) (lf 1572997) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 53332555767837) (lf 141303956185273))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 102264782405656) (lf 128105521160359) (lf 128105521160359)) (lf 15369674949) (lf 9445746397716005126304)) (node (node (lf 1677910035) (lf 3391803) (lf 1677910035) (lf 1677910035)) (node (lf 16040583343) (lf 131956025983066) (lf 16040583343) (lf 16040583343)) (lf 1695823) (lf 16712016103)) (node (node (lf 6241361941) (lf 3211631) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 6376022087) (lf 132507192058031)) (node (node (lf 11476983971) (lf 16912523388) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 123709890928845) (lf 140754468700348)))) (node (node (node (node (lf 1335431) (lf 141304359002353) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 15033171975) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 6510338079)) (node (node (lf 663569) (lf 3244315) (lf 663569) (lf 663569)) (node (lf 11745452195) (lf 16644374568) (lf 11745452195) (lf 11745452195)) (lf 15638143173) (lf 13134550210374361710628)) (node (node (lf 119307280507029) (lf 3244363) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827497320592) (lf 138554572243056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16040845519) (lf 130857723052202)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 1794139) (lf 132507192107217))) (node (node (node (lf 188423) (lf 141303419248833) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 11274616849) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933327044768) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3408169) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 13758980291) (lf 57731273252903)) (node (node (lf 32437539397651) (lf 3490135) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172608782372) (lf 696403) (lf 16175177901)) (node (node (lf 53328528793625) (lf 1187845) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 1810525) (lf 203416228479026))) (node (node (node (lf 630813) (lf 3482023) (lf 630813) (lf 630813)) (node (lf 57728186064937) (lf 15435874321) (lf 57728186064937) (lf 57728186064937)) (lf 55531042021443) (lf 141302345490641)) (node (node (lf 117108525670547) (lf 3391797) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 17047224446) (lf 7449468967) (lf 7449468967)) (lf 7315628109) (lf 1908841)) (node (node (lf 120409073901723) (lf 3391845) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973103820838) (lf 1531270608053633044) (lf 62129856897103)) (node (node (lf 1335331) (lf 14630821978) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 68725718556701) (lf 2072701))) (node (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 101716705222793) (lf 123155503644696) (lf 101716705222793) (lf 101716705222793)) (lf 6912794691) (lf 6778806339)) (node (node (lf 204823) (lf 3277117) (lf 204823) (lf 204823)) (node (lf 62125695672361) (lf 125359358771296) (lf 62125695672361) (lf 62125695672361)) (lf 7449747535) (lf 16175145189)) (node (node (lf 12684861595) (lf 3375473) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 188022797254726) (lf 16040911055)) (node (node (lf 55528088969251) (lf 1187847) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 139103322218653) (lf 69826438225983))))) (node (node (node (node (node (lf 155655) (lf 1720444884026638398) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 11274616839) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 9298167940976811344028)) (node (node (lf 1695889) (lf 3490067) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 138548666662936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15503843527) (lf 1876069)) (node (node (lf 86871620378758) (lf 3178821) (lf 86871620378758) (lf 86871620378758)) (node (lf 106114751783085) (lf 139653010145376) (lf 106114751783085) (lf 106114751783085)) (lf 7449731143) (lf 16712081641)) (node (node (lf 12684861589) (lf 3359091) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764072) (lf 15101272277) (lf 1974385))) (node (node (node (lf 873787397950718084) (lf 141304358904001) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 15436144742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557171377) (lf 6376087583)) (node (node (lf 1204243) (lf 3326241) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (lf 1044953874766020804) (lf 128108474179749)) (node (node (lf 119307817394325) (lf 3342673) (lf 119307817394325) (lf 119307817394325)) (lf 3557187603) (lf 12396644407632502292496) (lf 62129722662989)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 104466222637210) (lf 12765561280206010400794) (lf 141303419347153))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 12483436602) (lf 783718705347707014) (lf 783718705347707014)) (lf 6644342851) (lf 1144036915530023070)) (node (node (lf 46731190509587) (lf 3195179) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 16644522042) (lf 15906218149) (lf 15906218149)) (lf 14698504387) (lf 13208364209916567371846)) (node (node (lf 10404224882845128286226) (lf 3490139) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 680003) (lf 16980484269)) (node (node (lf 106113677910169) (lf 11274616837) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 51133398294605) (lf 17249018089))) (node (node (node (lf 1679493) (lf 3211529) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582280) (lf 2031761) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14295802051) (lf 123709890896033)) (node (node (lf 117110136348821) (lf 3359031) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 131955623329876) (lf 12819243183) (lf 12819243183)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 2214830107) (lf 3408231) (lf 2214830107) (lf 2214830107)) (lf 1515577) (lf 119311307415701) (lf 69826438291503)) (node (node (lf 2886000675) (lf 15435874309) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697948) (lf 139103322218715) (lf 1711436585126035516)))) (node (node (node (node (lf 548883) (lf 17249067199) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 12482723847) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299262110) (lf 1826911)) (node (node (lf 1433759) (lf 3277077) (lf 1433759) (lf 1433759)) (node (lf 1342097980676988962) (lf 12886278184) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15637995717) (lf 59930162520101)) (node (node (lf 13745439023113) (lf 3342661) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 138553766936676) (lf 132504104607919) (lf 132504104607919)) (lf 14966989007) (lf 9150666052579048063144)) (node (node (lf 1302559) (lf 3506547) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 14564368537) (lf 13577312605488510992432))) (node (node (node (lf 303109) (lf 141304224751809) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 2031751) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728417) (lf 8523603999)) (node (node (lf 5570207763) (lf 3227941) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 126455917625396) (lf 4094009381) (lf 4094009381)) (lf 1044953874766020744) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 3473749) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 16174948559) (lf 68726792429645)) (node (node (lf 12819095707) (lf 3441023) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 121510733373595) (lf 8892402629997261095088))) (node (node (node (lf 9740061023700435124228) (lf 3260675) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 14228267092) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 12986944728738600452128)) (node (node (lf 46732801187861) (lf 3522861) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 14631305306) (lf 3288719399) (lf 3288719399)) (lf 5167996997) (lf 13208364209366475784230)) (node (node (lf 102815008792731) (lf 3375457) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524820) (lf 1744981) (lf 139104396091597)) (node (node (lf 123705863938201) (lf 12482723845) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 68725718605853) (lf 16712016057))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 92919941079177) (lf 17046839422) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 9445746397716005191888)) (node (node (lf 7822230220957683957892) (lf 3506487) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (lf 15906480325) (lf 136905372803303)) (node (node (lf 2214830101) (lf 3539303) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 118761551593620) (lf 16175194319)) (node (node (lf 87650737709102135901454371) (lf 2031621) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 121510733455517) (lf 139104127525053)))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 14228185172) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196232862) (lf 53332690034719)) (node (node (lf 139273) (lf 3522841) (lf 139273) (lf 139273)) (node (lf 11611234467) (lf 125355600674856) (lf 11611234467) (lf 11611234467)) (lf 15637995657) (lf 59930162274341)) (node (node (lf 10330428900450345598996) (lf 3342663) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607913) (lf 138553901154406) (lf 132504104607913) (lf 132504104607913)) (lf 16040714443) (lf 16040681643)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 136904298930329) (lf 13577312604388730732592))) (node (node (node (lf 1351813) (lf 141303956250849) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 17046757502) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933595545776) (lf 140202833862863)) (node (node (lf 82814444134824463330082835) (lf 3227943) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 113813212455107) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 3408215) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 29140480991253) (lf 132506252353741) (lf 16175177957)) (node (node (lf 14966841503) (lf 57349) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 999920078253801626) (lf 811091))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 31339370061863) (lf 15033573472) (lf 31339370061863) (lf 31339370061863)) (lf 1613893) (lf 1585320401323032608)) (node (node (lf 99516071190675) (lf 3244337) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 16107700336) (lf 4228243499) (lf 4228243499)) (lf 7315529805) (lf 131407143297191)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (lf 3825623063) (lf 51132995510293) (lf 9298240007367613317292)) (node (node (lf 8264866511433774596240) (lf 14227767301) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 68725987057741) (lf 141303956054201))) (node (node (node (lf 253959) (lf 3162383) (lf 253959) (lf 253959)) (node (lf 101716705222821) (lf 12886147096) (lf 101716705222821) (lf 101716705222821)) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 1677910035) (lf 3440955) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715651750) (lf 16644784218) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465227) (lf 136904835915945)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 6376022039) (lf 140203907735759)) (node (node (lf 93469629776035) (lf 17046683653) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 139103322218709) (lf 139104060407996)))) (node (node (node (node (lf 1597575) (lf 141304359002337) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 15033491552) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 69825498701903)) (node (node (lf 1187977) (lf 3277083) (lf 1187977) (lf 1187977)) (node (lf 12550791339) (lf 138549740404776) (lf 12550791339) (lf 12550791339)) (lf 15637979273) (lf 13134568224772871192612)) (node (node (lf 119307817394327) (lf 3260747) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827497287824) (lf 139654083887216) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8781650092566125297862) (lf 15839346858)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 52233044189211) (lf 132507192107185))) (node (node (node (lf 319495) (lf 9482770506747171700960) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 11275477032) (lf 96218610196643) (lf 96218610196643)) (lf 9445602263833815416992) (lf 1144037465621479630)) (node (node (lf 84672462880915) (lf 3424553) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 14698520779) (lf 61029808365639)) (node (node (lf 50031738724379) (lf 3539287) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 6107603027) (lf 16980484325)) (node (node (lf 53328528777241) (lf 1089553) (lf 53328528777241) (lf 53328528777241)) (lf 11658617006051033448476) (lf 53332555817045) (lf 2089209))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 15436226662) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042086981) (lf 123710025113761)) (node (node (lf 117110136283283) (lf 3424565) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (lf 14027432139) (lf 62129454243941)) (node (node (lf 120409073868947) (lf 3424613) (lf 120409073868947) (lf 120409073868947)) (lf 1396149973103820822) (lf 12544200348022960848916) (lf 62129856897071)) (node (node (lf 2617548835) (lf 15033171973) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 105180088500219139439820828) (lf 68726792364093))) (node (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 125354526933016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6912860231) (lf 6778806307)) (node (node (lf 2080563219) (lf 3309885) (lf 2080563219) (lf 2080563219)) (node (lf 11215841098488869093392) (lf 126458870415456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5302214727) (lf 132506789388457)) (node (node (lf 14832345243) (lf 3408241) (lf 14832345243) (lf 14832345243)) (lf 136902151184553) (lf 188022797254678) (lf 16040911023)) (node (node (lf 55528894275619) (lf 1105937) (lf 55528894275619) (lf 55528894275619)) (lf 11732696719070832476190) (lf 139103053717709) (lf 210015244632158))))) (node (node (node (node (node (lf 286727) (lf 1720444884026638398) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 11275395112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117023) (lf 9298167940976811278492)) (node (node (lf 1302663) (lf 3522835) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 57731139264581)) (node (node (lf 86871553228934) (lf 3195205) (lf 86871553228934) (lf 86871553228934)) (node (lf 132503030849709) (lf 126459138850916) (lf 132503030849709) (lf 132503030849709)) (lf 7449862223) (lf 136905372803241)) (node (node (lf 14832345237) (lf 3391859) (lf 14832345237) (lf 14832345237)) (lf 1116998273120764056) (lf 136904298930389) (lf 62129856946257))) (node (node (node (lf 1089541) (lf 141304358772929) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 16107044871) (lf 1368103) (lf 1368103)) (lf 141300197728441) (lf 69825364451407)) (node (node (lf 1543675923) (lf 3391779) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 119858847760436) (lf 7315234859) (lf 7315234859)) (lf 972891882010476680) (lf 130307497435301)) (node (node (lf 101715094446217) (lf 3375445) (lf 101715094446217) (lf 101715094446217)) (lf 483379) (lf 12396716465226540220432) (lf 62129722662957)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 141303419117745))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 1035920284480454790) (lf 1572881) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5033746499) (lf 1843297)) (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 981897982156300482) (lf 13208364209916567371814)) (node (node (lf 10404368998033204142098) (lf 3277149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973625493) (lf 679955) (lf 139104396091621)) (node (node (lf 123705863954585) (lf 11275378728) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 68725718605909) (lf 17249018073))) (node (node (node (lf 1417373) (lf 3227913) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 16912449553) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15369543875) (lf 141302345441489)) (node (node (lf 6641530511650192507012) (lf 3408183) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 16644735060) (lf 16040468655) (lf 16040468655)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 121510330671253) (lf 13503521126143398363182)) (node (node (lf 3422871587) (lf 15436128358) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401632412) (lf 123709890977949) (lf 1711436585126035516)))) (node (node (node (node (lf 548899) (lf 17114718431) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 1572871) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689390) (lf 6510338139)) (node (node (lf 1695903) (lf 3375385) (lf 1695903) (lf 1695903)) (node (lf 1342104577880981547) (lf 116559507521576) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14564335815) (lf 55531981545509)) (node (node (lf 31337759301653) (lf 3162439) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751766697) (lf 139653278580836) (lf 106114751766697) (lf 106114751766697)) (lf 16040730831) (lf 16040960203)) (node (node (lf 2214846491) (lf 3539315) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 136903762026649) (lf 111225344864161882050265136))) (node (node (node (lf 565253) (lf 141304224686305) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 16912449543) (lf 3154452519) (lf 3154452519)) (lf 106115288670369) (lf 123710025195727)) (node (node (lf 1812127763) (lf 3309861) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 131953475846196) (lf 7315234853) (lf 7315234853)) (lf 1044953874766004360) (lf 127558718357668)) (node (node (lf 7969714099905612644488) (lf 3490133) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 14966579355) (lf 3473791) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 122610245001371) (lf 9445818464107209818288))) (node (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663461) (lf 14630469649) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 1585320401457348640)) (node (node (lf 83417800140907063963435012) (lf 3522863) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 15033958496) (lf 4228259887) (lf 4228259887)) (lf 7315497035) (lf 16040927463)) (node (node (lf 120407194837147) (lf 3408225) (lf 120407194837147) (lf 120407194837147)) (lf 101167217803412) (lf 51132995625029) (lf 139104396091565)) (node (node (lf 123708011454621) (lf 12483338298) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 53332555767885) (lf 16711884985))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 92369177608216) (lf 128104984289447) (lf 128104984289447)) (lf 14295867589) (lf 8302034753247350751392)) (node (node (lf 7822230220957885309060) (lf 3522871) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (lf 15906611405) (lf 16175145191)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 120960574849172) (lf 16175194287)) (node (node (lf 11208532131) (lf 2031749) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 139103053766861) (lf 140754468831452)))) (node (node (node (node (lf 1597573) (lf 1153061708313116862) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421881) (lf 6510338127)) (node (node (lf 270353) (lf 3162395) (lf 270353) (lf 270353)) (node (lf 12550774955) (lf 126455112319016) (lf 12550774955) (lf 12550774955)) (lf 14564335813) (lf 13134568226422340206660)) (node (node (lf 10330428896601853558792) (lf 3162443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7084346957107568115856) (lf 139653412798566) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14966972615) (lf 15973843146)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 16711884953) (lf 132507192107241))) (node (node (node (lf 1613957) (lf 141303956250817) (lf 1613957) (lf 1613957)) (node (lf 6912532515) (lf 10200743953) (lf 6912532515) (lf 6912532515)) (lf 9445602264933595545760) (lf 140202833862815)) (node (node (lf 10134659219) (lf 3309863) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 12886425658) (lf 11611234469) (lf 11611234469)) (lf 13893214411) (lf 61029942616135)) (node (node (lf 7969822190145161560200) (lf 3424599) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538930286629) (lf 16175079633) (lf 16980517101)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 120960977551514) (lf 811059))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 31339370061861) (lf 15301640209) (lf 31339370061861) (lf 31339370061861)) (lf 46734412128323) (lf 123710025212121)) (node (node (lf 117108257235091) (lf 3309873) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 2031808) (lf 7449468971) (lf 7449468971)) (lf 6241755205) (lf 15503777959)) (node (node (lf 102815008776339) (lf 3309923) (lf 102815008776339) (lf 102815008776339)) (lf 4228325399) (lf 1531274456545771588) (lf 1957999)) (node (node (lf 8265006124671624773776) (lf 14228168788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 68725987057693) (lf 136904835801273))) (node (node (node (lf 647175) (lf 3211535) (lf 647175) (lf 647175)) (node (lf 97318121808009) (lf 116558433779736) (lf 97318121808009) (lf 97318121808009)) (lf 8412670172895966150788) (lf 9445746396616225063072)) (node (node (lf 2080579607) (lf 3522875) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 138553095848026) (lf 1450033) (lf 1450033)) (lf 5436465223) (lf 15638257833)) (node (node (lf 10805813403) (lf 3309935) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 5570617367) (lf 140203907735727)) (node (node (lf 1351717) (lf 17046741118) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 123709890928797) (lf 1153060608667254972)))) (node (node (node (node (lf 1335443) (lf 141304359002305) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 15301640199) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744825) (lf 69825498701855)) (node (node (lf 1319057) (lf 3178785) (lf 1319057) (lf 1319057)) (node (lf 12550758563) (lf 139649252048936) (lf 12550758563) (lf 12550758563)) (lf 15638143185) (lf 13134568226422339960868)) (node (node (lf 101715094462601) (lf 3342667) (lf 101715094462601) (lf 101715094462601)) (node (lf 434227) (lf 16913465468) (lf 434227) (lf 434227)) (lf 1712209) (lf 15973564586)) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 51133398278171) (lf 141303419363561))) (node (node (node (lf 581639) (lf 9482770506746634698944) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 12080021521) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 1008928926708908190)) (node (node (lf 1220629) (lf 3457321) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 120410416439491) (lf 61029808365607)) (node (node (lf 32437673615379) (lf 3359067) (lf 32437673615379) (lf 32437673615379)) (lf 11363446580124630417428) (lf 5704933443) (lf 15906676941)) (node (node (lf 10625473221738958618640) (lf 1187973) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658900734477227884572) (lf 53332555817037) (lf 2040039))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 16107044881) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11953868503918561476612) (lf 141302345490593)) (node (node (lf 99516339658901) (lf 3473717) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 123159530176596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 13758980293) (lf 57731273498665)) (node (node (lf 837756402579759250) (lf 3457381) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396146674166186006) (lf 1531274456545656852) (lf 69826572574799)) (node (node (lf 2885984291) (lf 15033475168) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 105181121531399715726917660) (lf 208915598770268))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 126454038577176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12027736546106338197510) (lf 6913024067)) (node (node (lf 188435) (lf 3277119) (lf 188435) (lf 188435)) (node (lf 11216124826914795126800) (lf 131956428636256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6375989323) (lf 16712016101)) (node (node (lf 10805813397) (lf 3441009) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 188021991850006) (lf 17114718415)) (node (node (lf 29140078370853) (lf 1187975) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 139103053717661) (lf 210015244632126))))) (node (node (node (node (node (lf 548871) (lf 17249067247) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 12080021511) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866543) (lf 9298154428528259072156)) (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 98967321215016) (lf 32438747504683) (lf 32438747504683)) (lf 1035941177349128326) (lf 57731139264549)) (node (node (lf 1253401) (lf 3227973) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 131956697071716) (lf 106114751783081) (lf 106114751783081)) (lf 14027448523) (lf 16175145129)) (node (node (lf 14832607389) (lf 3424627) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 123709622493337) (lf 62129856913457))) (node (node (node (lf 73733) (lf 141304224751857) (lf 73733) (lf 73733)) (node (lf 25841275035683) (lf 16107233392) (lf 25841275035683) (lf 25841275035683)) (lf 106115557105825) (lf 69825364451359)) (node (node (lf 1812111379) (lf 3457315) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 123157382692916) (lf 4094042157) (lf 4094042157)) (lf 1044949476048404616) (lf 129757943210180)) (node (node (lf 119309428007061) (lf 3391829) (lf 119309428007061) (lf 119309428007061)) (lf 417827) (lf 14027448525) (lf 68727060930637)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 103366643761306) (lf 122610379350219) (lf 9445818464107210014928))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 1573009) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6644359235) (lf 53332690051153)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1679437) (lf 13208337187768711561254)) (node (node (lf 10404369013426501156891) (lf 3342685) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103915996881045) (lf 6107586627) (lf 132507057823949)) (node (node (lf 123708011454623) (lf 12080021509) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 51133398294557) (lf 17249018041))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 16912621692) (lf 97318121824421) (lf 97318121824421)) (lf 117111747289283) (lf 123709622460577)) (node (node (lf 7822122132367603810436) (lf 3424567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 138552693194836) (lf 11745452199) (lf 11745452199)) (lf 15906513101) (lf 15638257893)) (node (node (lf 4093878299) (lf 3457383) (lf 4093878299) (lf 4093878299)) (lf 3825639449) (lf 120960776315076) (lf 16175194343)) (node (node (lf 6644097059) (lf 16107044869) (lf 6644097059) (lf 6644097059)) (lf 9298010295745849426076) (lf 121510733455565) (lf 141304224653533)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114718399) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 1572999) (lf 99517413499043) (lf 99517413499043)) (lf 1144019871287689374) (lf 53332690034767)) (node (node (lf 1695919) (lf 3408153) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 119858042454056) (lf 11745468587) (lf 11745468587)) (lf 15638077639) (lf 59930430971941)) (node (node (lf 18143619751945) (lf 3211591) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 131956831289446) (lf 132503030833321) (lf 132503030833321)) (lf 13893198023) (lf 16040960171)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 16711950553) (lf 13577312605488510795824))) (node (node (node (lf 1122437) (lf 141304224686273) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 16912539772) (lf 56628003282983) (lf 56628003282983)) (lf 141300197630113) (lf 140202833862875)) (node (node (lf 3422773267) (lf 3162407) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 16644472884) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 129757741613220)) (node (node (lf 7969822190145161576596) (lf 3539285) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 15101206733) (lf 13429734148748914294828)) (node (node (lf 12819095703) (lf 3506559) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 122060556427466) (lf 9445818464106941382832))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 14630920282) (lf 31338833174565) (lf 31338833174565)) (lf 13624729795) (lf 12986944728738600452128)) (node (node (lf 83418980732527781374738436) (lf 3178801) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 15302393956) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 16040911047)) (node (node (lf 102814874558611) (lf 3440993) (lf 102814874558611) (lf 102814874558611)) (lf 103366241058964) (lf 51132995624981) (lf 139104127590605)) (node (node (lf 123708011454617) (lf 1572869) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 68725987057749) (lf 141303956185305))) (node (node (node (lf 385041) (lf 3293453) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 98966247473176) (lf 101716168335497) (lf 101716168335497)) (lf 15369609413) (lf 9445746397716005191840)) (node (node (lf 1237015) (lf 3359035) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 126458467762266) (lf 16040452263) (lf 16040452263)) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 4093878293) (lf 3342701) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 990910679573102740) (lf 132507192058063)) (node (node (lf 11476967587) (lf 16912449541) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 139103053766813) (lf 140754468831420)))) (node (node (node (node (lf 1204359) (lf 141304359002361) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 14630838362) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421873) (lf 8523620447)) (node (node (lf 401425) (lf 3195163) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 15638077637) (lf 13134568226422340206628)) (node (node (lf 10330428900450345598984) (lf 3195211) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855234388183685070992) (lf 16644964464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16040714439) (lf 15973843114)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 1117015867454554264) (lf 141303419363565))) (node (node (node (lf 73735) (lf 141303956119745) (lf 73735) (lf 73735)) (node (lf 6912598055) (lf 10201735192) (lf 6912598055) (lf 6912598055)) (lf 9445602264933595480224) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3375401) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 61029942616103)) (node (node (lf 1269787) (lf 3473751) (lf 1269787) (lf 1269787)) (lf 33538930286613) (lf 8855446076609906966672) (lf 16175177933)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 122060489179290) (lf 679987))) (node (node (node (lf 368669) (lf 3449251) (lf 368669) (lf 368669)) (node (lf 57728185999397) (lf 15302008932) (lf 57728185999397) (lf 57728185999397)) (lf 55530505150531) (lf 141302345490653)) (node (node (lf 99516339626131) (lf 3375413) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 16913006716) (lf 4228243495) (lf 4228243495)) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 3375461) (lf 120407194820755) (lf 120407194820755)) (lf 4228276263) (lf 1531274456545771540) (lf 69826572574823)) (node (node (lf 8265006124671624741008) (lf 14630469637) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472877) (lf 68725718556749) (lf 1153058409375531192))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 119856968712216) (lf 128104984289445) (lf 128104984289445)) (lf 1630279) (lf 6913040483)) (node (node (lf 2080579607) (lf 3178813) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 139652607492186) (lf 62125695688745) (lf 62125695688745)) (lf 6376005711) (lf 136905372803301)) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 6375923735) (lf 17114718439)) (node (node (lf 29139809902627) (lf 139271) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 139103322218701) (lf 2089087)))) (node (node (node (node (lf 1597587) (lf 141304358969537) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 15301927012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744817) (lf 6376087631)) (node (node (lf 1450129) (lf 3211553) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 102266661453876) (lf 837765199746654370) (lf 837765199746654370)) (lf 14564335753) (lf 130307766132933)) (node (node (lf 119309428007063) (lf 3178833) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959857203) (lf 17047683198) (lf 3959857203) (lf 3959857203)) (lf 62128917192783) (lf 1941613)) (node (node (lf 6375858207) (lf 3473789) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 12765570287955625001034) (lf 141303419363537))) (node (node (node (lf 1122439) (lf 9482770504547611443392) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 12080783412) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 1144037465621479582)) (node (node (lf 29138736029715) (lf 3522857) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 13893198019) (lf 56631493189671)) (node (node (lf 50031738740763) (lf 3391835) (lf 50031738740763) (lf 50031738740763)) (lf 11363464594523139899412) (lf 5704933395) (lf 15906676909)) (node (node (lf 10625756950164884652048) (lf 10200743941) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557187765) (lf 68725987057755) (lf 2089191))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 89464347790445215167578120) (lf 16107315312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11953940561512599404548) (lf 141302345474265)) (node (node (lf 117108525703317) (lf 3506485) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 125358553464916) (lf 11879702699) (lf 11879702699)) (lf 14832738507) (lf 62129454243881)) (node (node (lf 981871590655615122) (lf 3539301) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149973103722518) (lf 121510599237829) (lf 69826572574767)) (node (node (lf 3422855203) (lf 15301640197) (lf 3422855203) (lf 3422855203)) (lf 7084401006900703232156) (lf 123709890978005) (lf 208915598770236))) (node (node (node (lf 1302673) (lf 3358995) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 131951596797976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13893165251) (lf 6913024035)) (node (node (lf 253975) (lf 3350935) (lf 253975) (lf 253975)) (node (lf 11216124826914660876304) (lf 16644833376) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7449731147) (lf 136904835899561)) (node (node (lf 12684894365) (lf 3457393) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 188022797156374) (lf 17114718383)) (node (node (lf 55528357437477) (lf 10200743943) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 9298167940976811344076) (lf 210015244501054))))))
set_option maxRecDepth 524288 in
private def p2471313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf145214c958a862102649c71f0fe5324611886c6991f14f429f8b40822f045c646c8e3134e2232422c99510892d2e5a5807c991703e42be4c8981f20d72643c0c706752fae0648bea990b15841a74c8390ce016a640c60b0ce131fe2ca8a3718fb14e45e3c0c90aad210e5e386949083210c4204c7b875610ec5234c7981920cea4bac07d0eca21ec4a4897498ef264c48a43e3889a137423a43e187c601941f04be1905e31dc5e5874b17c131de3f887ef0bfa306263ac6770ece2c42639c7e118e3265c42f89a51661306e2998c1a97970f645e54c6f89ce138c3534c6d98da17dc3a787ec98db2f9c3f687ef0bf22f2a635cb8109893196274847498c331843a7875118c931a635689e098cf31843a6874b18cb2d540358c6387b21fc2630c7ed0fde0f5c5aa4c5f8c222bca5aac5ef16a9317628985070f5d316e3b9852b0f5d31661bc81cf0265315e2c8867298ab0f541a54c01830213b46004c538f620b943d3485590aa25343264c518e3e1a9a626c4710add30de1f88c0897c70b040354b8f8bde2ce24aec7f10fde0d2c0c28b3890b327ac5f18c3706c6313442c89c706ca1c244e1485981f226fc2ca802d00522e3c4e985390ab224ac42c895d185531361b180f9188e26fa61bcbe306c627ac07c89bf01de26d40158029186e1ef43dd87c30f8a27cc18e835506ca270c4e788371056276c4f78c09134a217c46b833f07560ec44e5804d0266108421783a105060a040f782e7049131063ee8c3f9772265a61bc9eb01f226fc4e387bb0f8a27cc4e78837106a276c4f38617187d30ae36c86fd0de230da5f1c9eb17c631044e380f9137e00ac0148c4d0f7a278c18e833d11ba237c42c885b12ba24b461587d70db22ecc37e89de985716346064be393d630ac62089c7139e207c41a89f313ce185c01580290f7a278c18e875717c5313e4d38956989b0df44e74c4b974615e2624c9911269310607c89bf06ee00ac0138c41188e1b6462487bd171e278c4e98bef124e24ac42a8859117225745d989df0dfe270c1188260989303e42ca89be988f16543eb4c4596c615e2621c9a7126131064e780f9137e20dc40f883513b627cc4f386170b2a30fe1bb87bd171e278c4e9875717de30f65ac87fa971f26e401280e1171e0d2c61dc2c1069930e65c88956986f278c5d989de91fb21e44b988fc986b1cd43f64c338e661aa227cc4f709f130c62b2834e97e70db45f94bd586da2f525f2c02d00522f9243ec3bf0691214e03e885310f930be1d88392985b150430685a09857276c41b89ce98530f2c3f94c2782b60ea245fc74700d5217642e88be984b1d843fd48bb932222ea611cc170fc1308646b833c983f255c34c4bb3805a00ac5d94c1d88e21a9a60dc7470f6130663a58c00982f215c46d4c1590ae24a2609c757182319dc3614c0f8cee1b1a606cbef13a5302e33b87570db61b12604c6170ffd301e3fd8bb91295301627984b098070bb40484b5996b2269227cc4f90ff523de47b83bc91b3266c46c495993362562600c74d00d522464a9889097ff17c45fec46d0acd22564c9889497f71ffc28287fc90eb01f40a28875112f265444b4bf98e421b6c5c54bf78af2140c3fd4bf58eba1fea5f9c31308712fc61e583a297df00b40148bea97db11cc0354beb8a72156245ec85911792fa63dc88d7134e260a233c4670acd2f9e3a8806a97cb173c2ae4be3867a235c42f89a50ff52f862fd87ec97bf266c4cc4b9d805a00a45ce4bdd8c161ffa5edcb3b11ad2f662008b3297af21544b14bd5862610ea5e9c4c30b6d2f462ef85b091c321744704bcf86f60c4c1404bcd90be26943fe4bcb87ae01aa5e4c85b12592f1e2ac8bc592ba26044954bc3867a2f064968bbf92a6237a5dec99b124d2eee5b888dc9773269c4d24bb784320d22426c84d02892ed62df87e0976719dc34c4bb19086230414548b3931e22ca5d7c39111df217c4774bad903a1fb25d5c02b00520cf25d4c47109592e9e39d87ee974b11ec2bc85050d852e8e49a8ba1932226aa488c98f1221211e03e884710e92e7e2a0861f08f615e2423c84711860a2a5cec53b0ab1231e1ea843a909b226c42688c705152e6e1ea87ee97330c7c1d88338972f19f42a187b8972b0c741b28231067a1b1c5c9c8d71723269c4b04b8f8ad215ac1a58187171b13a40354b8b8cee1a5a5c4c3d100d52e0626f8b80970f1ab435484eb0e9201aa5c2c29d0e392e0e27085b4970313843f64b7f81fe03f45964b7d86b21b145bdc8e912cf26044b34b79817a155a5bbc3a3036616c25bac15b0b612dce1ff83a296e321644ae4b6f81f20d6a5b6c23106b12dae53c8b6981f22d9e0648b658af6155c5b1cb5912612d86276871496bf215446c833a96bb211c0628845001d2d6e062855696b3217c4924b578d5e1a9c37f821c967f003c1018b3e96ab17b40354b53880e0ea25a8c3cf16712d3e38b871d058a13840354b4d85da07ca5a5c8751693016c434c84710d12d1e42180c5108321040074b4589861c6a5a1c0cb1683003c59fc05b1082264c4334b3d9326210259dc9a711c52ce63a1874100d52cde2608b358c6e16ba599c3bf07452cc61f887fc965f12f42284b2d846a08dc595c00f00fa21144ca8874965321d403e485790ae2672593c44d0e292c96070856a96472c2458886db162d) (ReplayFast.packedGroup 6 0x25fc34a8c130f12133c21e845c9ab706840ba81d29aab355436149798a3a12924b0c97912c1356638086a69aaf150456d4d558f6615f26a9c8390a6a1eba5dbc3bf176d35460a783a29a9f1e2c3ef8d4d97be25ea6a5c46f0d4d22fe1d483a102f22d3a3a4c749117d24364c9890c9a931a5c34e867908b9351e33b87570d89351619283f10725350e2f487f1081f16c42d782c502f22e04035440d881e022c206416d933a253c2ea816d0fc135061fc862b0ffd34fe2fe85fb00d534f62fb85f900d534de30a865109ea15e269ac34d0692060c0734d2f806a1ab24c2c9850f7134b610686a896fb08c45be4c038086300a68ec3090eea1eba673c031006a15aa66ac6f70d61334650780909873080461c8c4e996328ac0484873932621ca61ccbbb06712ea63618c390d29249e3dc89270af12d5e01880350ad9217e18f83388fab15545e2869880c31f5452f87bd14b62ea452b86db0cee217c5ab80610bd2292c29c85e314a6020404187bb14d61e0430b87571a3e11dc66a4c7f9a3615e25d4c85f0f7a028404d89fd010634b25bdc133026a02d4082485f8f76217a494cb7b06b1217e0308cd10f7a296c3ea8a5f14d61d5c5ab80610bc6294c30b85b90bd2292c52388c70ff628fc4d58991125231fa3eac061104e3472030cba914be2d5c03085df14a6299c2dc8d2f19621f543e787bb14d6185c42f4cb194ce1eec5358ce70c2e32c2697cba914be1ef40308d138e06345a5d4c7bd14b634bc2dc87bd14b6299c0308d131a6e34ac52b86770e422ea469a84531a771a544ad89911a7326743ee4ba98f7a296c33b80611a2634dc3618963133626645d44d378db2345a69ac0a1013611dc2524d338db61a525d4c5b914ce018468987dd0e422ea452b4d318c2e3442689c58900c31954050809d00ba01843048d130b1e19ca42dc0c910b62682697c7571a2134b637e84ad095611942434931934e24c42be4d2b8b122ea2694cc150aa9349e4c889289a4b26444ad4cd98cee1b7466c4ced8e42304c67687dc82db05b432648ed920223b2691c7550e2d342e1bc843096cf02e41d14b578caa028404e805d00c22d9c5ab86011a16181a5abcb5714c53486100833c9a3f15e43618d1b92ce24da68bc0a1013627f404184ab095a118c2434b5796ae34463dd8a6a96af344468b8b570be6294c68d8a5f1a2e344468ec0a1013e1cd438187b09a37293c3088a571a36291a64bc09f013a325a68dc8c7147e1ef452d831d1a3315045d0c6770eae1ee43fd8ba1130d345e6688d109a2b1b6c6098cc10ffd34465b386550142027402e80611a21344e41b8a4697531bf45d44b578caa02845b3809d00ba01845ab8d118c0a19cc682ca47106e298a5abcb5714c52ea6050809b17512d5e6828b569a1f26b43c88d0d930225fa5abc08100be26f404180610e761c5c38a84c50042113414f86a716ae0f2c3e187ee9a0b02040418d0514c61eec3de87809a1719cc4188a469a0b298c3a280a1013e209c37b87b0977f086437486ac925b24b45df833a96d32d941ad4b6794c6018402e8d050b0a181c2c98a371496293c2a0865f0b722d9c535862116d228fc52388c7813e02741b888c69a132cec4924d0786b62dfc1ac487790ee01f248ac7691029219e02d8867132624542584d0580ba0184300858914c5340e4a78d01932224d46574cff8e8a327a67ec07d10f225cc45081bc92a3254c4a84cfb853a0ea267cc541195d19565b3865499ef1c7c3544cf587621f82679c80d0e2933c6621894a967b003c59e889c8cab1954041807f0c82177c3214cef8eae1fea658c0a1013e32c2648c677192133b65c88996934b26944bcc9a712f133ae3c0871499d330fc3f04cb18f621ebc38f875518f71f7461f87fa90bf027c04e8c7b132e217c4d287ff07d632c263dc09f013a31ec3f04ce7906a291a672c64d0fc2338e5ef894c99c304dc2d04cdb817a336a66fc0db069d33761c180e10711336e229856a989f08045c548e3989e238a66cc2010d31335e126878a99ab028404d8061137a129425584530db2333437e896114ae11d442f8b2712ae334e38f869499a320ac5234ccf81920cf2666c6d90dfa1c2452b8a3b199719dc664c2310d892f5e11887b90d8a2f5c4c24c3d987a155a663c359198b26ac661c99111cd33064d58cbf93222592659c7350fdd1956041807f16ce19543204cab82d619325b2c93912a623aa493c9331336261242ac855124d195632a8a631496026c5b2809d195604cc51b85390c1616e4041807f0f7619043218caf0bc624c4533885f124a265c6518cb3197b0eac3f04cb5877e104a655ca4b0c1616e46558cb5146d32ee19e88df10b7216c4968ca2988b31146514cab995632dc51f4cb99262217c4a5864c996f14e45b44b678f76298a5b2ca63149616e43058b65147e03bc29c8cb716ce28da65bc09d013601fc4fe8105016a04d465ac37d148d2d9604e809b00fe27f45b28a6302060ddc09a4b6581de02f429c8b64996702f4064834b147d32c621c8a46995f03e42bd4cad924a03e442f89310af53296652833a99570dc45234ca98eaa1eaa653c5390aa92f6e5ed835a994b310c46b4ca38a72155a650c5e30fe1327e40c87ee993b20643f64c9b8c2e1fea64cc09f013a020403f84390f76104a42bc85712b5325e1f583f1086e)) (q (ReplayFast.packedGroup 6 0x163c56e48fd981226a44cd89990fba16e42df8dae91cf0f1465046b98d722b7441b87bd15c209d42008ae915c61d5c1bd8a1314960ff41ff809109e20fac52489d314221ff44d5899112b6239c4c388fd15460c745cb8d0706ce364453a48fd8f7a2b841bd8bb710fa2b7c0fa86db0cee365c34b46b995c623f435c8ae691fb2b8c5bd827508022ba41f587bd15c21d5c30b880313562644473837b149627544ae8aa3063a364447e46b996f609d42008ae907d61ef457087570c2e200c4d6898112fe26a44cd8999135626444b288e712b60dec1258a4913a61ae456f86ff176e1f5c4848aa296f709d42008ae907d61ef457087570c2e200c4d6898112fe26a44cd8999135626444c3896511ce256c1bd8a1314960ff41ff809109e2092c52489d314221f14210882b15ce1ae456f8bb715460c745cb8d0706ce29d40268b7a92bb0f144ae49a5934a1ff2600c3c5180210ea6b8c4c10e2935a628c850b0f5d35463d4850d0f61351e26087790e292d9e6578a74926b130428d4909863a165447eca75103f0d9c5b746b98eae1b6c6a386770e422e2c60982370d2a1f7c155890884eb2b943de82748d57013409a42758d56292c4ea8ae104ea1ae41df83c307822a8c0358ae50db20dec40f8ae3062614c439b87b0903f1b6452489d314221b6c6b98ade8d73354413acae515c22d9c6b886ab0db20dec40f8835106e2ba45718add0db62b7c47e8bb7060e10a4551861719361e044d5850d0a2e264447389350d7212ac13a83a10e1e1aa235cc31d0b2a29d41b380f90afe1ae41ae4b679ad22d9c1898d7696cf35a41e08a4b13aa0f0c0358b670d561b646d08d779aee2b8c1e08a4b13aa0f0c03583bf15462d9c35586d91492274c5088ae10db62b9456f837b1ae71eec2378d910fae2ba43568a750b1e07d46c58adc9ad32d9c6a8c6ab0db2292c572837b1b221f5c2c78d6896cf2b943de8b6708520c4c5718d7315d20c346b886ab0db22b8436d8ae515be20ac41b8ae715ba326c4d4899b1332284c52589d51b9601ac6a8871f1b9935ee38885b49aa31a9c3548465041a35440114b6796ce2b9246dc99111b535e63108ada96cf20d457186ab11fa2b7c36d8d9a91fb207c574882b15ce20dc56e8d710d561b6452589d5193626ac4d489911336236c4cc88fd07560f0c1e087df00d61c7c6a548fd86f61aac36c8a1316ce1f1447e4d719ae20c4c6bd4d718d5635c43aa86d91af20f0c52589d5078201ac6d08d7b95c62b943dd8d9d15d135e66b88d7b086535c66bc8d709b9f36f44ba4dcd8fba16fc56d81530745372e39e871509ba1a9a6bccd7315d21d5c6bc4dc9835a0e8a600c7ef18021fc26e3c7370e7201aa6e2cb390fdd370e14a83a090e721cc03e4dc1896a1c526dfc5d507721f826dec2db05b20d626ddc3f91b7318743ff4db7818e0ee419d4db5842e36ce14a82c69b6305c419d4daf8b5e2b6a6d6c5170a1e1c52437c05b129221ba6d5c6211b5315042bc4da78f661a526d2c5bf15b5368e2d784e10f6136863d484e70f5d367e0d384389b3b1d5c6cdc7bd15c1366618e80f906ce0d745b2857e9b272f7c4994d898cee2b7a484c43d12112116422800e92131e2c3c482fb099e235422e894912111aae3558d7b86f62b926afc14b074521a617d805b10d22342483c98f120d357616682cb06b11aae6ae8d5f0e022edc5518d931af60bd4189830d15c62b9453a8a4913a6284452589d50fae1ef43dd858f15c22ba456e87571ad20f0c0358d8b1b1211bc0fa86aa9af7357c3808d5d149627546bd84329abf357c5724905932a24126afcd9315be35745098a4b13aa1ef43dd87090fae2b84574858f15ba357c17a831315c6365c3ab8d889ad335a421a4d5f886610e41df83c30782356c0e983a90116358c6af827c9b2f1c7c3908ae71b2b0f143f74d939aba2b946c8c709188d363e4c889350af535766ae8ae49acb02dc0bb80ea9ac707bc1114d61809a04aa6aecd61049629244e98a110f7a1eec3e18835106e1f145708ae915c62b743ab8c9b135626a44c8899b11b626646ae8adf176e2a8c47e82f5085e36246c2871f14ea1aa40fa8d8a91fb2edc551831d106e292c6b18a751aca0d9c47e4d63976e284c4ea804d02623614141817d08560834075801f1ac5357641a8d5d15c5363623b84aa9b170d9c07c8617063a1d5c64d89ab1322236c4738935130e0cf41ae835b0afe2e5c05f83f908f62cb26b1cd630045362664d8d87934a1e2a6c2c04d0b2a04ca6c1c5bf0fb9360607c8a749aff0d740fa8d7d844a09f26b7cba3195d35865098d6f1ac21c045098a4b13aa2d9c6bdc3c3078201ac237873d0d4d35be6b98ae91ade35e65708d778f7a2b925b3c43116ce068c0824d75856a0e826b9c81f15c935be6b78d7195c620d45724d6f95be092c5728d5d8eae29244e9882b106e2b9c56e8721193626ac4d489ad1aba26444cd8981120e256c4b2899912fe263c5c58d470fbe1e2c469823705560bea6b0c42916ce35840824d6d846a19fc36248fd949627541d583c507860f0419c8ae700d607d423788fc9ad714bc33648fd8fbe1aae38f86aa87f71d643ad807d11fa0fea6b4cd5b0745359e14e83a09acb0e8c6ad84309ac702dc1d14d6183520e8a6afc1f1049125e623b89789abb1d5c33b89ab135a26444c0895b12ca) (q (ReplayFast.packedGroup 6 0x19243268859031e0d9404c84f5007a080429d8e0f0cf219ec7088925125e23d447085a10b3e217c09d8141099237da708c67b0cf219dc01e8ca3018a3812707c099040214ec18f8885114a1ee44a08bc911c216842cf8ca310be04ec26480c9075a38360de8e0b90a22282704c5bb0a760c7c5de890112722e742aa8ca30b42167c33b86790cf6116c06580c9018a04fc70385791886252c324864d09e6246e0de84b112362282703c03d09f6381623e800f1225380e6f68af715d62a3c1b285390402293450a89d71bfe38064d48c909bff0c7c5de88d912720cf442f86790cf6032c06283ad1082320c6fec5cd1bf7116c2aa4df59bea20543aa8ae515322c245798ac3155e14ec18f87bf162219dc36e8bd6923312c442489189bf319dc49c4df59bda2b944f58aff14522c245798ac3155e16ec29d831f1b9a26ac4d489af1a4e221448089511bea328a65dc0c9197537de1d68b409beb19e433d85a10c9a029c0b280c9108204fc6f9c89d037937c629d85bb0c92193427c886d114206f40b1816b0b42155c69389409bdf225c5944ded9bda185c3108aea9bdb2c0c3068af69bd70c941ac4de9851e1c626f3caff0b7e2bca6f2c50b0a2a12aa6f1c29d117d37864f58aff1452298458b8a810c9a19240dd81b91bbf148428f8b4a9bbb125424c87aa9bb7038c1e9834a9bb303e42bf4dd78aca11342da4dd5960616fc57b4dd3834e074a6e8c2eb05de07ca6e6cac319222c7a6d7c29d1b8e1c5a6cecdc70e29366e04785110e3a269c14f4d978a2a14442284d958362040a6c8cc9114e1362e28a84869b0b324455a4d77835a05726b9c08300fe1902697c0331a5d32461f887fe98db2c3454e8c911629319628c87810c7f022c320463b8c7e023431d4c39811202143204c138f3a1e8438a4a3396ca0d72517c6e1161128ae4f68a6300d5289e54c8ac3155e283c5844a1f81f229da4cac995143e1f72511c56b030a159a4fec6550bce27f250fc7df07622a9c2df8aa494370c5c15f8a1785661c5a509ccf50fba1c845544a0f87621c845008c170fbd28262ba835c940b1c544d38752933707bc4cd4a0184022e624fec5a70bd6269c03549fb869a0d2c160821e932b26543ee49f188d626d62618450934f1c5415c871c93370ad410e4995957616fc55c499383fe2e2a4c8c6dd1871263e4188c6c931b1b6c609402393d2008a4c5c9d5131926264e8898a930f27c44c4498593ba261a4c1c9ed130926064fa898292e727244c04955938225ca4a9c9e512a925264f08952928727144a4493f93b2250a49ec9bd127d23fe4dd893c807f00bc01f4025804a23fa4b2c03318c9024616f8964809f00bc027404981260122025c0930095012601b8048809700dc025401b8036024200cc0190121005e00b80908047289c011498d9426008a4c5ca0f004526265178022930f286c01149859456008a4c1ca3300452606504802292e7280401149559446008a4a9ca1f0045252650280229287285c011493f93fa008a49ec9fb0045021e0438022810b02140114045808a008a021c043004500fe01f802291ff26d401140898112008a020c0410045016e47f805a801f23fc00748a391fe228a03ec94900f9213e4a4884e90db25cc436485192e62142425c9731095246e4b9891a9093263c42448ab931e22aa444c98f111121964c78864922f265448b48c3932a230a460c993118122be4c988ae910b264444249399336261243fc99b10fd02ce4cd80b29203266c49f48f1933623c2441c9a7110521c64d3887091eb269c49e42dd92020b72158c901056121ee480887a919b240447a48939202224a43cc95310f1232e4a98942914f254c49c41eb930207aa3dcc98d0f7122964c587b8910b261c3dc488393061ee2440c9890f711a064aa868085bb233416e42b191960ac20f5c8a703d521fe45281ea81672204059487b910a02ca43cc883016521c643f80b280fb21ec03e486d90f201f202dc87100b521ae435805a90a321b402d400f90a2003a427c84f001d212e425800e909321240074d6588e21ab2676c6db19d90fee3ab83fa975319dc5d44b7f80722dfa596c03b1659319e4178c669a2716246894d6386fe36426adc37f1b09313e36e8c4e85fb025c17e42ff812e0bfa0dec095037906fe04a81be819f00a406742fb812e0bea103c02b040d08160158204847300ec11c447d807a11f222fc02d08bd1176016845c8a4702642914049804e0122292c0990a49012e013804a819b00a40664c65856a358a600c82b1b292ede1b8887c92cb027c4b24b9786da2eda463c82b118d2dee01a8c64890f01142434537814214da072c03101c903a601880e881cf00c407340eb806203aa18bc09f062d0c5604f83148637027c18d41d1813a07420ebc09d03ad013e01f804e83a702740e941038082040a123c043048d090e0218242820b010408240ed806203b218cc09f0631075604e81d4848b010c12242498086092223ac03508e9088e0198222843f00cc10f42218066088210ec0330439266604e8d5a92ff00c46b243e3806a0f8a4b2c2b30631257639e86a892b7061c304806907d109d613a8ae49213013409948fd898216ba35cc4c10e3509d613a840115d2284c52583fd07fe02441f589d506f61ae418988350e0a31746a887d70e3e35a46008ae711fa) (ReplayFast.packedGroup 6 0xe2c6b98a6b1a862ba26b9cd731cdd103e3f8840f0fd939be4ea8a4b15920e3e70185ed0bde0e3a6b9c31f0716350c2f487f10fda0b141d5838b00ba35cc1ef85b1192e04dc736cc091cd339a41c94d438bd21fc43f682c516ae350c736818300d62e042da80b71aed39b62f48e6b8b1215a22e1c5c31bf539a646689b09ccf1b9437b8e6595f61d5c57e4e638e761aba730c2011bfd397e2dd853b063e2f0c5e381f703fa24945de88f5110625342d0859f0c9204ec0a0844909922d0272ec37d15b1396e2e885cd1691389e18f8e268aa30cf43d985510d3139663ab8b309caf07dc0fe8c8e9cab2f042ae4bc381922f0c5e34c05889219ec422800f113e24740de864f09923012729c53d0a7e2102728ce371c9d2cf659e81bc9c9f2b3c3728ad08a9315244244e4d8d322ca426b8b489c9729645108b4a99b708044ac88d90d32336c19e4e498a8e24e2723c22f04562caa722c6ad0d4e0b0c10e4e27875a07f419c4df5921a240a635c73b18d634fc3f64c6b8ea21fbc16082b70d5e1c5c38d846b0a2631aa433c8850b3e168433e84c909e604ec43341639bda058c3418e271bea2b9c57a8b01156228b44f78b210b760c7c6488df78a7226ac4d78d27189237dc4424df59c8a2c7c7228ded155e2bcc57f831f0d06391c2a089ab135e349c624888512a215e42bd803d10b22b942dd8df49c8f1fec3aa873b0e2a1fb43f78b811c7d391637e8e409c87114c0fa86ac9c831cec3f687ef0d4e13a471fc1870c0138f65d187fa9c770324716c5bb0aad389e0b18ded1c4e38b45588a9b164238e670f8e3799220fc41b282311c6b33146f54e3386fa1f5a718c3f106b538be4d487fa9c5b11c437e8e2b8e761a9a714c6f70d510e36235845082c718ec1c58163071a2c2c4f08a570bfa2b3a1c6c63b0716058c1c68e279c462c72712c3f507e62d2a711cad51c3b27b453185fc871b37b41c64a4f821219321c6c38d13b2293c57a85fd159537c61928e12871b37c41c68ab1147e27242fe8aa09c3305045a0438d871a2a6c4e28a3b0bfa2a2a1c6c31f0a820e3470e8e19164230244d58e231109386618f85411c4a24e44d48e189c4b388c70cc7ff1c31388e33d86790cee15044d589a9189224042bc857b0b42167c42c81411c0d387618f85410a96387444188a51296235c4538e171c4615ea70ec5b90cee387c70c8201181226ac46d87f1075638921c6c31f0a82152c70e8883114a252c46b88a71196385c2bd8e23040215042d0838d1c4b0d9442f4e2390b2080418f85410b8216f41b28caf01fa217c19e80cf075a3886444886a9c3b19dc70e8e1f8f7a2c4a70ec3f11c3327d453585fd15b1385e04c80950ca137c658089dd14a62b342fece030bfa17ec1c7cb3917961fba0b1c38f07d6058c6f887bb158537c66f887bb15e6183457f4e09949e006c00b8019127d37c63dd8df1161137de4a885791beb13d43244df195ca2bfc5578af31bee2a626f7c45f173b003c48544f5888e13d42ab8555018a133c70b41639bda058c6f78b1f0ffe26ac4d48d2718922bfc5798b090a8215e42bd8ae512022e742dd85570b3e15540528445099600f470e4913863e24e20b1cded15762adc56389cb14162af454f8ab90b761ffc0b1853b13562ef44808c49194e328c2d0859f08b2032c06289129bdf37b46f78a4b15d2275456f89d315b62a8c57387ff0a820c7c4d589a91592312444289010cee19e433d8e030b7216842cf81411c0e15e26f7cded0a7237bc57b8aeb15da275c50a8a4d151e2a943ff820113520d946ff4def8a7237bc4ef8a1d15f22aa458685bb063e1ffc4d589a91a4e312444289010aaa328c2bc84470b3e132c0628e189bdf14e46f78ab3154e271c50387ff0b7626ac4d48d27189224042aa8ca30af215ec2cf845b08b2029470e4def9bde1ffc5818df7153937be18f8539135626a46938c49110a24045ce85791c1216ec2cf84fb1c210e3e6fa87bb1bda0e3c55d8ab7158e272c5058a41157a2a7c55c85bb0a76058c5de89010aaa328c2d0859f08b2032c0628913114e310c4d7894b0ffe1fec326819109fe0b6c6f78142922715e42bd8e1b032a24e40a18321109222620b1cab715762ae429d85bb1482282c499894d135215e42bd86490c9a1ffc3fd84f5031e0b6c429886d1226248c44d81630b42250469385551be2116c3ab852482c7063c0568163028537c655b8ab90a762aec2dd855508b211f21c7cded1be22acc5518aa71552271c5038a3d154a16ec29d8e01177a24042aa85a10b3e116c22c813f028238742bc88a7135e1ffc3fd83f3071e13fc59489390cf6211270ec4fb1c3624e419589189c3719dc33d8e069be30c7c6f68df115d22b7c5738ac915b615045088a4913a627545258e01120224e433b86790cf6380c2dc85a10b3e04fc0a088451c0e15e445389af0ffe1fec1f984ff1651380e3f687f107b22ce26f8c31f1bda380c4ef8a1d14aa2be45868aed0b7615047008bbd120224e42aa8ca30b42167c22180c9018a04fc2658df10af2386627d8e1788be240c48688410cfe11f26f8c8a7188626bc4a587ff07e637c2707cbb91921380e18f8ded1c0614ec7078a9d1c0224e433b8e158f7a2a52709c9391351383e29d8ded1bee2c0c7008e09863e24e433b87bd15f537de29d85bb1c1224cc4a685790af6)))) (q (q (ReplayFast.packedGroup 6 0x26ac4d489af11b623c44a88bab10be0e4c1c881f71c2e21bc76b4bdb90b22f6c5d54e7f863e0ec473f4ecf8b320c7c1d8884d0b320c7c1d88cf50fbe174c5d78a611d9e3b5276bcebd11923b4a767c9eb1d9d21364ce899711b623bc5dc885f1c4e0cec1c983910ffa1ffc0fb80a705aa18744264ed58ffe26ac4d488db11e22eac42f83930722320c0fb8ebd11823b4e03b828a9d9f28a47674e7f9b7e26744cb88db11de39fa768cdbf182e36da767c61b0c3a0c7c1d88cf50fbe174c5d78b4910de2ca44b68ecf0ffa26ac4d488db11e23af41c94ecf863e0ec416a875f07221cbc47988db14012ebe18f8bae9c4338840674ecd934225443264ecb83ba0a8c1454e0d969238345944ec986221ec2706c61b031a13e42e98e0d0ca13b1e46f889102293b1623885669d8707dc5a04ec18a8a02b42bd4ebf88d6159a75ec31f1c4e0cec42880a7113605125d8c07317622c0c54e83651d7534de0de8d369d77173c67a899d11b6349c1d8885f14022c7c0fa8b0d194e3ad62298ead8dfa1ab25d8c31f00e60ec41f88eb513b6294475680770a7218ac5d887fe9d5b2bfc54885991d760d9452889db063e0ec43758ead0ff91bae18f83b10ebe1d8c16a8afd15f60e4437588f3119a236c4d1885f14021f7c0fa8cf715f13aee54885991d752ec64d589a9110a2f7c4788cf50fbe0e442eb85d903d20a945d84ebb9432276c52883651d71015e18f899d132e236c44288ef07260e440f4828b00ae07f40a280c5067d3ae618f83b11d6e2fec756c9ab1352236c5ef88f11c46389c67a83930bae3ab444a8c829d6f0c7c1d8886d10e6226c75b8cf50fbe175c2ec8c83175f389c1528baf11ad3ade18f899d132e236c4778ead0725348e1428d229d6b173c759ccf51d63265c5dc8c089d5f032c19f4ead863e388c19d8eab818a0512751c0cb067e155c0fb8e9e96b714fc5ad4bf78c522fda625c5030af111563148c4b1849063630d818c82c721cc22a8b2880e7058c0398ea29d532ab43ab8aaa84a316e41284ea78fe21fbc3a88b549d472ac47518aa088ab320c22a88449d4b19ec33c88449d4728fc4e4838e9d2b185c744407382c601cc5808e9515993a8637c87a89d2b294c4ee838e80e701cc74a8b209d3f14f429f88449d3b1d5c71ac2311c6a1ff274dc1f1053d3a5654d8b1d0c2e38e2749cc091cc226a2707c0fd108135ce45c825c80e735cc0b180731c1d3a3639d86a89d0b24b46514e519106255c34b4e0f95b229ac4fa838e80e701cc56a8a6313da0e3a6ffc093012e099266ac2850e2d318e16782d904b92e3e4398b291906396c22d855c88ab14f422a8554936f155422986ae84a30eac3f8418d89f21922039ce8506ca3a140398b8f18c6185c66a8251031a018464b87f10ffe0eac4d588db10bd06367428cd519221c7c0c6831f135626a44d78d2511b625445d58e950d2e1ecc70b8dff136e2ce266ac7ef0756217c70788d698c73a140398b8f063e0e2c7498c630c161fe47288cd511e63a343f883ab07263a6609b85b09ca30e2c3f787ed0bde0f7c15b8d2298c70e2c7498e85171e39446314e918e762b3a728ccd51356394266ac8db10be0eac74687f098c70e2c3f783ab10be235c5dc8d84971f07d41008b8f04a21fbc3f683d700c22d5401a89e10d62335437289e90eae27925c7cc6304020e2c728860b1d262e3c7484e9380ba017c03083df0fe12e3e6348b8f081d3a4610081f5159e393c3544e738eae2b42728c38b1b09393e5678e4f0dee1d5c5694c63840200ac18f8c6304a2185c728425198d239cc1284e51935631243f685b90a7215e401e8df698c7185c1008acf0e76080456781f51ca21aa2039c61700e5094659c818d8bde318a039ce85063e1fec4d589a91a4a236c5d58e2704a201b4039818d10be0eac3f887ef0b72018438f8e8d1bee3a5434b87b31bfd06361fa87fb00ee01cc03689ab11b6389c711831f175626bc4a889a911e207dc74887f107560e4c1c8818d0c9a17345d8cbb119053a46100831f0ff626ac46d8bab0b7237da128c3f104a131a639d89e084a3166474287fb135626a447888db1c460c7c5d58c690756217c19d83930402031406481451136225444e81bd1d260f5c1ec825100c2295c4ddc73b0fd9094610089ab11b6388c18f8bab135a34341288e991d21094610081f51356236c711831f175600d44dd89e110a2173412886ae9d233a445aa87ec9d2726bc4a88a4510a217343264c699d0a1fec4d588db1c460c7c5d587f10fde16e403085ef1d1a094419e80c91d261b6474a8e99006600d46344e998db2318453d837d188d3a5637086dd1d2a319c74bc7bd13c93a563de8b0e9d27032438f89af12a226ac6928e930d3a116c70b8e0d0c9909464d588db1c460c7c5d58cc304023a4c1288dea9d2726b46868e91136e37da748c71f1832318450e8a55160e3a3e3c5878905ee377a746c5ef13a22ce2745c2930e2d3a2629c857a9d0f14e44424e85938a28ec1c78a8a9c470c7c1d780cb067535ce0b18d731c462c72741c1a7086d3a0600d8017008539fe19d8165072539f644b88c305160e5473dc0a7028939e63998e6e9cef1cfc3574e6f8dc61aa2711ce231cdd39d639185210f1139361008677189e1d8c7264e738e76295a738c2010d3935ce0b18d731642185c71c8a9a9ae7) (q (ReplayFast.packedGroup 6 0x236c69380c9067a07d41008b090b7a114c73145bd8aba15642e68e56844f185c77a89ad1a1a26ac46d831f00e6348454c8b1d13da298c579822715021f6c5888ad5105e2c5c2de86df0eae0a841d681fd05f234fc19f878b017a1c94584858b189916f65308a2913d62c744d68d0d135224044788b170dbe1d5c2a089391a6e219c33b867f0cfa16e42de8b09190621bc643884112da1cc41d581411d1e0fd41c94867935e25444d48901135624e469b85a110ce19fc33e8141027e2cf432747db80e61f6c1138a99162e32ac5794d378b823bda655c9a9063e150449c86b314c227ac4d58c490af2111c1b289ab189215042bc857b135e254446d8e271956246c2de8b49121f227c487847d135e25444d58c4900f234da48dc64d0c92063c0de85211c15089e5798a9900e62b54417822716220c7c4d588db06d622847138b170eae2c5c36f8a61145227ac4d68d0d135631244d485410af624e407980f70cfe19f448d884105ee320c2908790844f2c5c54c8af30d6638ac58b89ab11b60dac71388a1145227ac62488bb13520c7c2a0857b127215e407980f7088e246c03d82f71c0a07dc113825c92372c5c1b5810714c228a44f589af12a226ac46d8de11bbe16f43288c830212246c4204e2b8db228bc2388e2a9a432c7477a89ab11b60c7c2f48a991df62a041b2858b0ad23b1405e8d21161132ae4d789511356236c18f83af132a32ac19d4efb9dea2a641b589ab19860c7c77cc3f116dd3bd677a8afe9def04ec2d04ef58716185c6e64ef3863e2364480833f019e002c0a084b10b493bc60d685b49dcf12bc38a4ebb82ee02dc0724995863e26526d8c5b9190f1cec3f94995875e36c248dc1f70679228618f83af190d2136002828a8fb720bc56a407380e621345598a87154e1f6c55285bf155e246c4d589a9135e330c4a88ee68fb721340398ab311422a8c51e89c7154e2a1c2cc8ebb132a26ac4d489ad135e330c65f8bdf11e234344a88ee70ba6175430b832507e23bb4641889511821f6c1b4835b1bd63364114822d1ddf0a2c1cb47db864a0fc47768a6f0b1a1f6a776c3b30fbe0a941c847db94de0fc41928eed0f7a2aac118836101fe1f6a776c37d15411f6e2e989c7147a175464188c1112a2d24490889f07e20c9450387d70f7a1b64555823106c233640de8393072e19443ed8eef00f63bb42924eef96520a2c3b08d6c9ddb1d7c7474eeb87ea0fcc5944ee797be1f843ee83b3076a185c77383f1064a3ba61b48b6e9dcf28f44e387bd064a0fc4555823106c203fc3268649037a134c7054995909a26545594ee18e5a264a718c3251c613aee4268aae9d631ffc1f983f50fc21f74324818d0766134c5a54cf98b163b1248dcaa5154e184464848a1950e246c1b48aa70b9e28f44e38995135626a44d78d2718922f7c4a887e10fba0ecc1da86170a7222824cacc37154d246e55383f11d622a9c54383f10b9e28f450389c70fc21f741d983b5123626543ff89ab135e349c66189510c9a19242698c83064a0d6c6f581090452394c2ab4a3f947e005c00d801912e5265630b8aa69237173c3f083b507661f741f88a3d138e185c29c8c09135626bc6938c4912a22286653857b0c9a135c42888a1031e06f2426c073109a265454e8365153a246c5748dd519ea267462488db15ee0c7c1d8833b140202f45868b1f1bda3b8467c8a849237375467a89a112a2265c47a899d1a4e2bdc581831f1d7614ec1b588851bda13ce2cf85a1027604fc224864909e6246a4cac84d00e63b9c1b28994923715543268649099e246a6d2c5cf1b4926564268073132a3b9e5488a8f1dcb0fc45d84995909a0c7c03983b11dca2bac1f8899511ae23844778bb913460e4c3ff859b19e926561f88aff0762217c7138a0103ea07dc57c8ee715d629444ed8a19063e0ec41c5899519ea1c7c26c85cb10d637b43ff8541135626a444288f107261aa40a086e5109219f457d4ee7932e2ee46f687fe9dcb01cc1f88eb117623b526f9ce17031a1934439816b1be53b4676880bf0c2206343248b291692211426485470b3d3b8e0c08134976316fc3088cf5187e1ffa4fbc4b1123a016c4fb800e909b213454e8365176133660ca80ad02892ec65d8884d153a0c7c03983b1163e33644ce88db0676280458680bd15d216247694ee18b1a3b4e238856a99b32ba454e8b1f076233d476988dd16e22ba42c48cd89dbf067c30a8b2899b316e42b384531d8a1ef45868cd916293b7633b86dd0d313b4e2dc831f0676375e05e8e6a90eb0b4c145484d97621664039884d15220fc41b286eb94a2276c50c831f07622bfc4a2899d132e236c4778bb906760e4c3fe87ff17f6059405386eb033221d24a2c31f076233d43ef84d9175e176c0b4817107260cec46d88f28bb7176c4288944909b2ec42cc831f00e60ec41f8884d151a3b4c30b87ff135626a446d8bdf11e233d41c983910b7204dc1428a991bae3b661b38a6c9baf16342b485670f7a375c05e80d50b6216d44a18ed9067d3b6e00c89429da7270c51c831f076239fc30b87ff135626a446d8bdf11e2217c19d8cf507260e4415181dd014e174c43788511192226c7698144909b0d944264ed98a2207d432081f30116091a76bc019130521362cc831f076239fc4268ed59cfe0c7c1d88cf50fbe174c5d786170ffe) (ReplayFast.packedGroup 6 0x1ffc4d589ad1a4a22ec6618cbf1a1a3c0c7808de1064a1ef4555822b0462335c36486c51bd60d84223836901fe03f423d884f108a22b44318b29040e012417b825e9e0b31246938e890212328a66bcc0b0e42335c5c54f018dbe3c02781c7571e031ef45554eff935626bc527cd27189225446518a4f1d113bf61d987de92ef25dc3b24efb82c601cc5588ed110562a8277bcd0f0ff93b460b18aae9d6b08c46f5422b8cfe08ac3624d658e761b9c3988716995716c475d856c82c701cc0b18a9d1da20d946554ce399c6193a655ca9d163e32ac5868a0f1ac932ae58f8cab11c2268c67a85b91606173c4db8ae89acb2c6c41a8ad899572c7c5818d6515d2173c67a89a112a2267418f83b1153a31e47118b9903ea29a451889f31dee3ad456c8cab106a2c6a75acd271d6a155277bca9d0b9e33d44ce8e231c4e0ec418f89a112a2312463c8a6913e62b6441a8b1b12363a226b2cb1f173207d46b24ef58b7215a26b2c6fd1ac93b460b1807316423b44779c82b15b13bc6432886a9da3058c58f4e678c92064c3294e578a42135c3c44cab83ee395c7298521113a1bae32981930379089e2f4856882c701cc11381630dd620d456646eb82c601cc1138cab16020ec45488a5114320c7c57e83f10dd62b7477887ff17f61ff4733899711de0e4c0cc8ed100ad399e3aa83b10fbe1c7c3908af90e2e399c3984ef195ba0ec452889db063e26ac4d488db17be23c467a87df07260e4477685c50bae176438f872110a221bc57c8ed59136232471581f5067e03142a78145110a01dc767c1e905151bae1b28ecf0a961bac768c5991bd93b3e2a583b114a2276c50c831f0ffe26ac4d488db17be23c467a87df1dda0e4c1c8871f0e4e1c840b485db10d621bc02d8af9190605042ce88891192247444281e90516210403d867d15f61b9435481f517320dac7794e9387ea0fcc439891f0bae1764712872905f2148c3c74e8f8e4e1e2273fc3f307ea3812655c82b15992ec65fd87fd03ee066416a884682c732ac0b1822700e60fc45d88a97106a2a2a72fc4dd0b692ec65d88e5f181139865ef88e49cbf2a3c4e18a3907620c7c4d589a911b62f7c4788cf51b7e1f7c1c983911dda16e42e9871f0e4204dc142886b10a222ac44d87170b6216d42898e5f028a00240538205067d397e0c5864080af0c7c4cb88ef07220b541c9899d11b6377c03e886d1652232444d80570a7e3a7c0a281f71d5d38ae37e86a89c3f305c67a4c7986d631e2705cc170675381673e8eea9957058c30b83f117621ffc4d48bdf195537ce2a1857884ab09543c84de185f21ca43c54ddf805200ac19f4db198921602690ccf519c61922655c3651da9324e04c8dde8b7b21bc100824d92da1cba0b1c22700e6058c54d882b1515058e1138073049a16f457389ef14ca28b461b89ab1c720d940b147db8a7215e22dec82b104e16f461b8ac90c2e0fc41b289ab11b6388c7138a0d148a273c18f8e370a723a4c3ed4867888e11f22dec31f06d62b4c61b89ab135e236c4a888a11592185c064836b11b62eac5068a451a4e0cf42de8201159e0cec1d58866849b089c1268c9315ea184471c4c93844e01cc4158acb0c22317e71b8b5c967b142429b424d844e0c7c1f8824d181226ac661836506b208c470f424d87e2089c18f80731056209c2f48c5f0ffa26ac4d688db198634345698b3d195629cc2c68569017a0d941ac833d067609341d58c930f1532ae18f858906d617a42b480bd067a0cec10083ab190e2b3a62fc073044e209c4158c0595a61d5c5aec7bd15a12cf63708acf136f162476244f39de216ba144c7330d4d08a615b8716844f089c54c836514c228a44f58aff15320ec418f822915e6379c3088bb119ea0fd41f9899d132e268446d88f5177225445cc833b1c4e07dc7688df284530fc473f83f11d9d089e57f8ef500e6089c54c8b1d04520dac56a882f0c2e2c5c572828915aa26bc4a889a9120226ac693831f136e2bcc29d85bb09e624e24dbcb111452298c4f689eb135214e449c8677161237dc39d85b9190e2f2c23784bb121f1abc4cd871a85132b9451489eb135e25444d48901063e0a24579853b0b7624e469b859f0b4212bc0a0813f180a2c2439d871b0dce1cc64cd86a885131acc2cc8ae51356349c14485d10196328a144cae514c228a44f58a99135e25444d488f11356312446d831f0a7215e47448939088e243c44b8cd90e620eb40fe8395067e0a245ae47319cb6246a114c2271dea2b945308a2913d62c7454c89af12a226a448089ab11b6349c18f8e230452317c579853b0b76397c49c859f0b4212bc0a0813f180a2c2439d871b133626da114c0731dea089c58e86170e61058e30d861d11b6388c7138cc31a4e0c7c1f88359045208b45948e5b16b6058a398ca9915ca166456a882f162e1cc4588831f1356236c7118b3d1c4e298451489eb135e25444d488f1189214e42bc8e891cc211ec48d8b090b72173472d8c8719063bac1d5889519b20e4a59eca61145227ac4d789511356236c69380c906760cf41d582010b7a2c24433c8671b622f1a433ce570a9a1484324473195322b944d588db1c460c7c3988ae515321acc4d588db1c46389c5308a2913d626a418f85391cc21f6e4d58c49135214e42bc8df71272396c223890e8e63298451489eb1356))) (q (ReplayFast.packedGroup 6 0x189c4d2825911ae1e3a12cccf50bb2213c2eb886f11920ec42e2831f11de2ee412c83911e2221323c7c62719ea17644d285d70762171418f833b0a9e18ac75e878f072600f401c88f3189215f203dc07900ea01ec3128eb88c4f26944a28626934b0c7c5ed4945928a1ef452c49458dbe1d5c4d28f128c4f0ec418f8645128a189c4b6c99d132e236c66188ef17722e64713839107263c440fb81990516232403e803906b525163128bfb187e2512423c0c902291fe610383f114ba279c51287f906ca0ec418f884707620c7c67a87df0bae17645d7886f169225b43978a0111ae23bc5dc839107261ff45fd819905aa2ca23fcc36514ba28941d8831f0c8a1fe4423c99d132e236c4778bb91732389c5d847f994ba279c313c6211289095e014802710b22eac76389be840f0ec418f820707e21ffc4d589a911b62f7c4788ddf19ea1f7c427839107261c9c0b4862706ca095a313c06d00de01c471b87bd1c95095e46d831f07622e640fb81691bbe330c43788c905160b446f542558cfa2212103c3b1063e279c52e83f10ffe26ac4d48bdf11e233d43ef8eed07260d940b484d910de25b446d8a010e5d015e0b180731dee2c5c02b862104ae09545308a2913d6189c4cb8259040d189e3fc82558c42095412bc36b0b222a0212aca6114520ec418f8255133a265c46d88ef17320cec71381f70b062b9471186291cfd09565308a2913d6081c3148f22840f160c572405784aa189c3108b1714c228a430583b1063e2bcc3158629040e265c4778bb907261ff409b805717a22b92103caf315aa0dac54081cf14c228a44f583b1063e33d43ef884f0b721c9c390866d1612147410385d910a22d2444d8b291c723c4412b89ab1352236c478833f1d560e4a313c255162e298451489eb07620c7c51386250c4e28ac4ce899711b623bc5dc8b991c4e0e4478881f7108d28ae313862507620c7c67a884f0b3617242e583931692233459489b11e21289e58b8a61145227ac1d8831f15e6289c4ce899711b6096419d8ae5017a37fa513cb170ff3298451489eb0762191467a87df128a1c9c2ec825911ae18ac3c7c3b1063e3ae475e8e691e2109661d8831f11de2ee41c98f1117f6066475b4255962e289c702899d11b6188458b836b150238144cb88ef133e34344ce8ad5039e1fe45308a2913d6182c1d8831f15e618a47498f210a72220c3c782590e4e1ca47128eaf04ae09523c7c539145229847758af31a4e0fcc1fa89eb0a3a19b42f285e114560a843c78eeb063e3a8c712478f912e0c7c02c84cf0ab6031473e814503d20e5212cc78904b21e3a790cae50bbe3c82749ca61145227ac32285b91d263c86336851d040e2c245178f1f8e421e22702ca61145227ac1d88cf50fbe213c3908f1f1e422c22513cb1714c228a44f5838b144e381447089a319ea213c7908f1f95e6189478f4f2194c228a44f582070c523c82103c20715c938161d88b9903ee3c944cb862111de0c7c19d80bd1c4e0fcc1fa8a6114522bcc6ff8ae51c4618a47024f259c4e298451489eb076233d43ef89950e4e18a47124d238722348c3fe4ef782c60ec418f80730c8a2c5c1f887ff135626a446d8bdf11e233d43ef884f07220e4c38f872706ca3bda126c86f04993bde0b4831f0762377c1c58b9903ea07dc5308a271692320c49088c10d520a2c36c807b0a463bda791ccf5109e3c862ec85d71c493c7e2e485cb1c493c762e28ae49e37265c47a859e9deb23344d14c5f828204ec06749d9867602f477a8cf482c701cc0b189d918be2a6a78bcbc9114934be0e7866e98bf2a2c4148f1a93b3058c0398c5f13b22b5c2c788290716182c6978e9d8c422b2a697c5e30cde1fb43f8817f058a0f7a4ecc9d91a5e2c6271ccb291dd63bda6ffc5df0ad134be3de8b1307e20d9474e49d99a5e163c1b28837131e195418f862107e22f6c6ff89ab11b638e44ec82010756217a6ffc3f10c4218a4315831f1e2238e410086e113b20eac42f88dd11ae22f459d8dff1e2e0d6c594857301fa3a9444149d987ae1fc42f189d89c7327841eb4d2f906e3c7262fc16318be058c0398e39106e163c3de865507ae38dc4f2498f906e163c32a86fd1a5e263a78eca5f13d20f5a0b1c1631516058c54d807310623c6e4e28a3b07af380c2fc83d69e332dc44404f17806e00ec50e8f1584020982789c099012e1e42788c3f31e1b1d7c3fe4be78e9e2f9a634c683131e00cc01a8c690d5d195632a8f0c9e1f00c401a89d50be615ba32ac09d0142195433a4b478be615a20b1cad502c62d1c58e8a6313da18841c78af287af380c6e283d71a793c3604e80a10ce5387601e80390af93736439886100910996132826105960bf25a3c163162e2c741c58dcd135201cc18f8e1d15ca14e453189ed12b2236449c898f168d3c2e02d8922968f298451489eb161228bc10086790cf63c241b28b469d5f0c7c1d78eae968f0c7c7138e23067a2d1c6414f0988b61c8c738498f974e0f644c74f07838e10da0b1c16300e52ec61c98bb107213b462c182078bbe3b120b1cb1d10622b52039c07302c63b4410388351541081e0b18ab3154e185c1034ef78ebe0bdc77b4f03909e3c0464185d30e4e1f72780c5d51df70ed43f042079df6058c5568ed11566081c543484f8766097e39487de840f28f450389c707e2) (q (ReplayFast.packedGroup 6 0x2d5e01a80311e5926f630887ff11f316841f5813707450ef61de885111f11bce3798015002600444c146f38022004c00a86f3130e3d244fa882b1e8a25cc5ab89dd1e1e0d9c4de4f0f9382165401749cd8cee249a4dec9cd07e20c9430b89bc805f00c4017801106fa04d409881c3020938162ca89c096af004c00880151e8a25cc41589cd07e20c947a989c916ae3c3c2c98e0512aa24fc07c80c919420d6c1d58b5e9e1f004c00880151e8a25cc4e48f5310561e3c4aa80c91e1e22944418bc911ae0cec1d58f3d0fe13c3e4c789e10cee3a5a702c9cd07e20c9400a80130022164c4aa862113791e3e1be878e96af14e44e4c015002600444c585851e1d1bce4e68f4916ae1bcc7a189c89287175c3ee46f3802a004c00889831ea60ec44fa83f1064a005400980110de616142c989d512aa03e40648e048de720dc19789f507e2005400980110de60dec4a18057002a004c008837b06fa25543818015002600444a18f53065e0c9401a80f91c8a0d6c4f088e511b22802379c7d70e060cbc4fa80150026004437980228f1f00c4017878e9ea700c4017836306ce27044f68eb38b261e3a5abcf4913ea27341f88015002600444ee8f4312e62d5c7594f43802a004c0088f4313052ec629d8bb09ea3106c3374f4f81fe15ea1ddc85111f20eea7a6c6390b5d3d2e0ac85b0976303245d84f43806200cc7a14f49802a004c00887bb13053d1e1e283a09e8b00c401983d5069d3d0e1b8834c9e830efc1d04f3f85ca0c5a6dcc3f51b713cf600a8013002216e42f1893f0a76155a268c4cf09a2329a79dc17302de328a79cc75510053cde5c4857c9e6b0c1c1794f33839e3cc62c8866e9e5f0a6c38b4b57802a004c00885b90b9e2d5c4c54f2d8bd215b2344cbdf0d121f72795c55306791a265de89390d121552793c02f00663c9a794c1b3035a0e92793c31305053c9633c867b10813296496855c8f9f19c43e7866c8de71bcc08649e58de22792379c6ff0de627841ab8952967b14e40648ca5195d068e09a813103460752031c035005e018c2548b3d09593c8e4a68bdf0fb93c8622d845916813c6644189969a8714442da49bd937a0054009801101f20d6c47588a7195e3a242a0898b1a8624fa77bc73f0e7a01aa76ac2310cfa0d7407e88489d8f0ddc75ec0e10695346e2be8d1b0d8d3ae638184ac9d6f11e423d8b2a9d570f6c1ee806a971b1fbc3f683db07ba2e325f1c7ef0fda1aa40c38be29d4723b43dc4dbd9a8617a43f887ed079a0f3c275806a9a1314ec71d4ced9b7a2c346768453063a1ef458a836308e22ba429c8ad906fa0dec5428a9d01f20324118835d1a121562749c7330f4d388e29c80c9125a15626decced08a61ef41b18e231b7939fe29a84aa9cfb112c2434e698a6a19d272ec541110938e630a8dd89b7b2c5433b8683063a29a45188a9d0462080436e8edd12ae257c5c88b3b10ba31b4362835d04c211ec6de80ff01f23732676ce5d19d938de0bd83a69c0b0d6c5afcb5f11c933b63e68a8519da03e418e87bd162a0d8c70288d716760d741188a9d1c470dec56c4e1587460ea415b83e89c0b0c743e58363067a07d43568ad9161a0dec1008a9c9bbf0e8c15b83a899db02f4064856b15d10fee18e86db0cee313c118895717222cec362835d06b2066c1fd4cd7834219b262fc2190d51308669288db0d2e1ed419c4bed834e07425edc4cb08b92ece78c86949753086439f873d06920d340c1806a967f294c00c80171309258633d8321110923ee0fd8b3e91ab0edc39687de8c8f19ec190893886af1c8433b86db0eae2ecc3fe896106ae1b0c5d48ced12c632fc01684d512b22f7c4be8b8b0fbe3c4c3c58173055621bc46a88fb05f6313c1f883ba86af1d5c5d987fd0ff619dc323897d197e302c2b8835711092e2601e8b888c8f1d5c5d987fb0a0200f43fe8961033e1b6c33b87211e261e24439891f17b61a545b8899f0fba1344323852297b7140426786170a452ece3ab86db0cee1c844d589a9135a349465f8bdf1a1a2e2c34a8bb31816335c3ee87df1e261e2c15584d5059605cc4344b8996922e224b0c7570db61c8416b82cd181625843c54bb18762171419d8bc10aad2ebe1b7887c97131404515c19f1651289e1ad82d706b9270e05f8323067526962b4856b030e2fb24b6cddb17112516380804d0951213635086a309dd1fe600c801b00811e3e0e781348e631894612462791063082223c5330ce9096629d85a083d30c443d64163839e10d2086c07302c6015c54b83f1140628e41d8831f021a2a640f487ff1e221ff45fd87550eae2a5412c899d132e236c477839107260664436807d11362324765833f1d5e0314310814484b30ec43ef871f0e422a4c38b86e50e6107a64e18a3907620c7c4d589a911b62f7c4788cf50fbe213c1c883930b8a175c2ec871f0e4221444378ed51525043650189c31472191454c810d04b226a43fe87571c29043650189c314720ec418f87ff135626a446d8c4917be23c467a87df109e0e441c981690e4e1c842ed885110de21ac2ce8141111622b444281e9040a21245cc833f088e317c086857e840f0cfc755839480f70784102405782c601cc02b82070ff20fc41b2807a84b30ec418f8bdf11e233d43ef884f14560e4c39381690bb501ee4a28627134a0ec418f807b12da) (ReplayFast.packedGroup 6 0x20ac64b8ff1013e02744948c9988760f1464c492986c60dec51d8fb5063a1b744948fe89feb3fc4523865514a6020403f808306ae173c52f88351fea0d8c1b8837b06fa28fc51d8a37063a08047da86dd1727333c5c98fe89feb027c04e843908760fac1d58ff399d21ff27f8ca470142027c3aa875714be20d438187ae9fdf173c3ee4fed8c2e14e42e785791b261f727f5ceb91cfa12aa7f4c6770d893f9e0fa83489fcb19540394fe38e4a320a7f0c09f01360a0c0f682809fbf0a0c14081ed04453f76124827a85b30b645944fdb8ffe3f660cd857a9faf17643f04fd58b3e1f747e9c4af0e3e1c52682c68908bd19565318d050ca93f463de8a5a9f9f03dc315857a989714146254bf798862ee45fb4fcd93561fea7e5c9ab1352349c5ef8fab0aa931462298c509f9330544964fc7898616ba32ac58f0ca93f165dc87fe9f8706e43264fc182b60e9a785cf0b0a493efe49085249a771c8469d4fbd997e1b0a7ddc15b0b693ee61b289909f6f24e44728b6e9f6b027c04d8225046228ec1bd870505013ece2a08e1319593ec604e809b00fe04d27d7c3f70ebe200a16ec3f70ebe0bdc11682dc9f5b114c3534135826a04cc05a81049f57114c62887dc9f5303842b44fa7895639f42564fa58e7a11a438a851708a13e8e18987a89f430f6459c4f9f87960e82504c7b714113e7600f80e69f370a7438d4f93869a0d240c18f929f330d247cbc3c7079201aa7cac34d06921aa4356818309d63e4e162806a9f232ea43544b4d8e1a0b0c5a688be9f1f0a6c1d082f10e2d0b361668f0c9f1b1f743f08727076a320a7c5c3a30752061c15b806a9f130dd41bb804e9f0f013c2534f85919626ba2a4c4ed030e01aa2a3c5470a913e0e480859f04b21ffc27f8197014e059416d886d10ee2ca444d88491d4a050c19589389f033df42fc8d3d18323dfe1e687ee9efb1fc43f683cf18313dee59c83dd0fe13de62b686a5069d3dde29a85830cd5070641a8f77086a07040354f77906a0c442194f75905e0c4c3d84f738a6a20e433a4f71805a00ac34e4f6f93c20c9c4244f6d81b6038c0af4d439a8616c26f9ca370032006c00b8954939b0c744e64b8d8a42173463140e58306039221ec43d1be500460088b8c9b7b00446de496d802225b2755c0111d551fe600887f897cf00445f34ef780223bda6e2c0111b8917f600885fc975300445d44be380222f8a4d2c0111349103e008840e9d4f0044753438f80220e3a740c0111d01380e0088e0298d700446354daf802236ba6f1c0111bc5021e00880869873004461c4d9d802236724fec01113f90216008808480830044020408980220222021c0110085011600880449a7f004469f474980221d2269ec0111a7922fe00888be9b8f00446e34d35802234d260cc01118312f860088be098c300446304bcb80222f2a633c01118cd2d560088b54970f00445c3406b802201aa5a7c011169d2ce60088b3896a300445a84f6b830e05ec1d243fb86ca0fea7b4c6210ff53d9e2c580e4825b162c0964f6589ba13127b1c17902b93d6e7ad882b13053d8615a829e9ebf0ad41a74f5d82fa10da7adc3d5127a1fba515c17b02bd13de27b8a2a9eb306147abc34b069e0dd410f493d802224f459c898907ba260c1b8882b0fe23d560c2834a87af00441eb4e4783c608e2631c6170c9123ee22d845911f507e633b8f5503f2064c63149938afa14042bd41f99716264c0fc4c639c8e2ca412e82a91691064e1178c630d89044e07b857b0326044a4e8c57b13a2044a1ebc83107ad3d560ff81f983f22d027a9c1fb06420cf27a4c58f1d2d3d1638287d69c3f387c5cc4f438ef63cba3ccc7990ce13cf62a0860d0af1188e07b86231d113c9e3148c249d870d5c0114ead933a312474a4e058a8218842bd4cad8c421ffa640c5410c1a15ea5abc51710292d4e29c857c93eb16bc4f6c5190e2906460c881930ffd2786194853f1271194e32984f70a4927762f18c3493ab03e474449d1836e32024e4c9ab01f2330c1af49c587960d3a4b9c5c50fc124b629d85c50aad004600889d091f3031443d478f8a021b0a379c8b30471018e1788410806b0a6c5a9403383fa3b0a017c459109100563068cae802703244968c7c80230054009801100663d244fa86f313da2edc4b98063130e0f1441587f10b7200bc4e48ca10f1e24fc4aa80318a7631f43108cac805f1bcc0088013002a018c4c383c513da20ac3f88033176e25cc7a489f5006a00c447c802f12aa15ac4ee85b9138a275247cc9dd078a20ac3f885b90026004400a8033176e25cc7028617063a0054009801106ce03e44e2898b16ae24fc2a0857b126624ec476835b120223e2031c013002200544f6806313c2262a673c93318922f7c48089ab13cb1f841d589bc93c31624673406393da018c4f289e0991b0454646835c93cb00d40198eac938b185c65b49c18b9e329a031c9ed1e9227d44e2806313811e3e2c9878e80c70df400a8013002216543c78e970046018c1ab89e49d2f20d438187d6938b004c008801500661bcc4f68bb712e63d244fa89c51d2d27a670587de938b0d5c4f48f3d138a0dec3828f269e7b19dc0648367063a080419e88d70a72220a0cec3f906b606743ff4f2d8e5639c426a87dc9e1f029c0a1425f876e097a07ac3f901ea0d6a659c82f1965))))) (q (q (q (ReplayFast.packedGroup 6 0x1e663cb87989a9b017400d8eda91ef35343c44503836637220cdc36504621b7433b82010d32255c4af8b91167621744708fe90d8e0d641ae819304ba0ce419e850303360a9c0b7887311ed418600f801d08ea01a4111505f8b0615a282ec05d0be217d4035505b900633066608fe894771d5c51d8c0aa0b3179c2da50578e361c54175829ea0ab203c38a505385d20a7a828c05d0bda17bc7558dc4a09f01747bd87eca09b0174415838e89a326ac4a786171936173c6dd8f270ec619240b687e10fba2ca426882af1691412e02e87451a962f8a7a2c37b10f61eec5568ab30f7a2aac3ab87090fae20dc4158f45154e2ac41ab8aa920922e4c551504980ba11c476286a70d5a288c27682c300d53d1641b8c9b154d21ee1bd88351e8904e602e84bb00d617940a685b081872d2442280c3027221ea823c20d1ba141160778e9517462cc2821c2f105d21c5a820c5c50fb940fe0a983a699a31c1c6684975836625d281ec1cf0ce540ee026859697b72f6c49c4f0f8b46167c0cc8f0ea0731c1c3d85037880a100c51f5035835e02ea785c5cf0c2e14e44d589a9135e349c6248bdf12a2329c65185790fba1f84631845b02de11ec3968f0a9e471ebc3d4851d0e3e3c8c3244feb9fd640ce02e8279009d40c61bf86aaa05f26a45984b6987e20c945b4502d87e20c941b0502b86ae2ab2814c2b30629196e02e865b039a371c3d644c989921492813cf050c9940960b289f6a04708f413f50219272407e4d48804a03b0b041d04b4d80ba130c25d815302b601ac5a6808692eb18b451f44ff977223d43ff87fb0b3e0b6c27f8974a037017438185350b1e3a5c335837d06f6013c75c84ab2033112c5bd50178e06163c2515015864a2a7a809c60d0c9140362e787211fcb14e47f0cf190fb93ec65608abd15122afc5208a0b07f53e9655e820115113dbe0d7840a9ec316dc2d7817b02b93c2603286088ff3017400b87f89dc319dc6994ecf9b4a2b742e28aea9d6f3a6c2db85af02f613943044e9b8a0e136c29b4e8187c616dc2d7817b09d2182272ac1d503ae05f402681309c97060c1f44e1b8a72249c3dc847b08f223b468349d1863a14e407c80c906ce2dbc47288eb177a224445385570b7227425afcb5f16dd381e02e80190036005c4c34d9b890e34ae25484ab09c611d267ec453095133b6026828299a301341404c9985de01fe02e807e980736943ee44f58f6613d202bc24b00ad04363fb810c94c70c74531460380ba05dc03545ff8bfe019c301491b9c2e246a5edc7b51edd015e3fb805691f700ac47d4bb1807a3ada086c32f02192cf62598fa494cf0c7c5d84a6386ce2cf252bc09519f9294e4f18e4a94971b847844a47888a381a521c4491c3528de28c8d9a93731b7477044f7813213da4a9c43f17b524a63dd8cec8cab0a9476740a185ce3a6a04fc1ef1ec1027622984a28137017400c80170036254a041c05d19a1020602e8c0280ff0064740406195ce3a54590405d8106020403f80a1147e01740308367146d018602e836314c616547d8405d8106020403f80a1147e24a452b8a631a56292c37e8a470caa294c02e837d146e0c74064806114ce26e42e7871f0d521a9c0fa84531caa333a030ca63148e026c030882b00be290c3dd80a11fc9017e1e287f080bb026c5318a47013e027402e8a671056326202ec083010201fc0508a3f063a24a452b8d2b14961bf402f89b9201a1c7c49786a911c207d410e8ccf003a017451b409b94c6291c1bd809a9a63173c5e1409b8f7a026a358c1f508a61ac204dc92914ae1c0404f809b01023f82463c4710ad90286531892914ae195452986fd148e231c533900d124a310c698892914ae34ac52585390dfa028404d857908ee12ac2ca8caf146d4046192835ca01f0fc46f5500d93721c7c4948a570d4e40342388a4aa01b24a452b865514a626e42e7871f1f5b3eb46534ffb803a084c69a4b938b9e14e47e54a6b8c2216fc3244a5f977a329a52dc6cd0e2d26e65318a4713720dc452d8a5f106a1eec5c94a5b9ff6292c32a8a530a72173c4948a570f7a1eec52d8a6b0eae34e637e8a4f9f96326a4fcc99d149e26824dccffb1496195452985cf1a72298c041808100fe28fc7fd8a4b0caa294c2e7892913f226e429c87bd0f76296c535831d0c2e3fb44428df720171aec64d5009876227a2803c0c906ce0cea02ec05d01d6027404d807f020a04aa7f0c2811fc2092230dc61b1849401607083730699400e1d887dea0030db41a44ffb9ff6298a7ffc2ab054e09727feca09195d3fee4948d2b14ad3fe641a8e3297770d941008e711776217a7fbc1ef043d3fd62c585689fe30a7438b4da7977a25646d34fd186e6162c07086aa87f71c841fd4d1188f638e2494ca63125234426d3cda70aa93ed618e835c9a2f24042cf4d13863a2674661835c999b235c59d8dea83b719ec0ed8696996b02f41d5834a925324a45314c9786de3af25c9c09f013a020403f8439196a10ea40fc31d103d24a64948a4b148e1ef452d8d1314be0d5c3ab8a671056325c52d85890caa294c68b8617199a28ee660880292533f44523808100fe020c7f88ff514ce231c51f892914be1b6c7da836306f60df451d8a3704620c741008b929f6b291c7fa8a671056027c04e8c989253020c040807f148e3fd453388c7147e) (q (ReplayFast.packedGroup 6 0x203c20284031ede1bc48b3877d003245927b7cf6f0efa453600c914c9edf24d4745914c901f41b44078f6ea2b30ec45504f6f9d16415482185ab08163dbc8ac5167926a3a2c8b2ce07002e026c011894922c719dc69d516187c62dec00f914aa2bb0e6c24b84e90ed22c9c23a856520da3a2c8ae915f904607a28aed04308163dbc8adc1ab22b302ec0424eb599862b0c54c8eb51621455e8218412a2a742541a5514f811e104a8a5d1210b6d448e6538ae4a24305ec0d5815ca1db1b343c04ed7852a203c38b439b8736410c8a591231dae06cc8a186fd08ca260a76bc39b20861a8c8a591231f8e2dd489080891c563b5a72fc96d069d0e6e8a590ed0fe60f341e7839b1cbe01aa876d157229e44a48a591532086450c8918463129202244c0898721da1c0c378802306ae026a8abd1292296454c82184010c6e020a8aad0ff1635454e894914b22463f1c5ba9093052a454c38b80870112454476b5153a246452c5ba8fc7080226228a7d14b22460f8c88c8fbb0b5e453c38a88130a32006c044898322a31c0c3788780a29f0bc45938086a29744a4821914b0825453600b8982a29744a48918811208616c447e815d00ca414c38b880f082523f647e8016a2933f1c3518e2b1305451e2d89113228b12642b4512d96122c7c58e912d1621450e00b85111f7542fe18f90bea23b2b0c58f911d15313d4620e8f50a2832b145908a9b00ae2ac289fd095069d44f678b8ca6a2772b0c557831f072544e606b80baa26f44246578a70a26b3e9454f5133998a2012898c3730695444e05b9112a25f23343dc512d86ae2c5a895cd250d2944a60d99120a24f0bb414bc29703e5449620384090031448e4fa9043003206cc8218019224306ac2d8511f8ffe1ff487e87572201447602b8aaea2370bc438a5119836606ac2d95115a22a445e0398ac4a22b01cc5638abd157e0d5c560511382ee05724f6c51113d930be18f8c2e97770ec45dd5111848e07ca4fac4c113e9443e098813302fa03aa886c53915c53e5e7cb8a90a2172f2c3f951098a722ada879d0f315bd441e1ba908aa20b0dd41a4419b961628b45328b1315362ac418e819aa2072c8430b8b00a203185c57d50ff94d228c454e8b0d162a0fec55950fd9636185c57e50fb9606270457450f98c2e2bfa87bc7f30fda0f1441f50f58c2e2be2879c5cf15f143c61a4834f06e6039a877c4dd1f3543b60448ed6a1d7054c0c183a6a1d308c464450e78802020a872c0171dad3b0e7618948a1c701ac25d8d9ca1c31c5c39b8dc721bf25b481f40b9835202e408250dd9626171457750db80ce01a41f350d987da0fbc59450d784320db41a850b5803242d2223c839088d435627184e90ce9434e18986ef05010f6e1ed874d0fdd3ff649988e51ff9434623084a709b61142867c06b212a425a866c20b2045432e274909498af14d462b50c18b064302864c21506a1431e46782fa9fab05ac52b4fd397be24047ea4e199fa6167a09dc13b1c3143161768242a1870f8c25350c18dce412285fc3b120063bd41c950bd975a42ee3f883d917cd42e6183827aa16f130c38a50b5802e006c4c050b38f5e1e9c15f8314915722ac43550b18986415a857c017008942b60c280e6a157013c2554319850209fc15d8318a15301ac23985669a6b34d40738065043d429e5ef8d82a14b0aec18b50a38b0e41742b450a184363e4c35741398c6204e2603cc070c9d0ef665b8ccf14c6173c2e885cd04060ef284fc539124d427617083169ed713b44158f6b086e0604035909b85720e827b5c4ed057e01ac7b582df0e6a0c5a84cc37b086610d4186818100d5425e06e834a8b4717142d1509587a60f4403550938b6216bc0a984bb00d5341e66188850cfa341a848c3cd1b852fb633a8bed0cd5423e10686aca11b17d46e3508b84160d223a5c7f10fda1d2c7555089905617f2843c04f0949421614c8018a10720742fe5081874e06ac0af507f8b7e26f283ec3c3078201aa83dc3cf079a01aa7c0c8191ef920b64168f80a0f32ce43f9507781aa3fd27d0caff0b762bca02ec05d1f41070602e81c08a9301742a44f8980ba3e227c5c05d1f153e4e02e8f929f3301747cc4f8780ba3e1a7bdc05d1ef53e0602e8f809efb01747be4f9580ba3e521ebc05d07ad004602e80109b7b01746de4eab80ba3aaa5f3c05d17cd3bde02e8ef69b8b01746e245fd80ba17f2634c05d18d12ea602e8ba897c701745f149a580ba2692207c05d081d3a9e02e8ea6871f01741c74e0380ba380a635c05d18d536be02e8dae9bc701746f14d9d80ba367200cc05d0031005e02e80168037017400d4d3f80ba34fa3a4c05d0e9134f602e8d3c917f017445f4dc780ba371a60cc05d18312f8602e8be098c301746304bcb80ba2f2a633c05d18cd2d5602e8b54970f01745c3404f80ba013a035c05d00d52d3e02e8b4e9673017459c4b5180ba2d4283ac2af077528ae1d383a1035628aa839c53d0a7e2cb2838c2af067141be376876f09061b5a836c05d0bd6179c03543e581c20f92835c2c1044541a6161834e9daf017400d8ed69963017431b863919613e4602e82191f213e5e1188afa92db01747cb43e580ba3af41a6896d0582061c1f25067858a0b0c1a8506581ba418e1b7834a9db7017459c87169b9301741e783cd073601ac5aa84bb0b65) (ReplayFast.packedGroup 6 0x2b1455d85cf156d46f60d891bca37f43e458f51bd835216ca8ddc53915d146e68d887faa29342148a451b795b246d63fd8e739ce62b4a389c26d0dce1c4a8cbc2bd07cd1c4e38987c0a30731942d75157898218b42d751498e2e32648ab8780a0532b248a48ad68e271c4c3f68809205145be1c88197028940a638987f30fda16c42d7817909ba01ac15b88071db53d366578a7c9daf2b745538beb14f121d61ca8875072520360a6806a8e27203431c826d0f7e022c3518f4d0b6213740ab9181010a1c4c3809110901b09b4238880c99e7005c0a891a300d5335e5d589c6901b20343178ed704d92036136831b08a62cdc2378cf31dae202440685ad231a1c5c66b801723460b7c0358ad51eba02ec58e80ef0c162bfc57289c116c63a227aec1831eb93b5e59b846f0b6240a4403918d0e2e45bc03591a31dad45be0328151010e0a7a8afce1714a145264e08acca0532cdc18d88150efe005c00c914899e733cc2d74cd78c6e45ba41fc433086e0de44cc426d84da40dc814915f09e612ec3f98bcb0932125c3f69183107e18c466b85b0a30709b481b915f09e60f8c24c82270fda12ec31c88072305461e07e8bb0a2bf09b48af83d715a9457e13690372052457c23687ed228e442c404883e816b02d4020515fa06e457a7afc5cf15f5351e1b6834c84db09b41c18d470c6216c424c849719ad351e814826d1ebe351c896514d95be465c57342eb8e2a0bac38d4d4784da46d431683831a8e1264236914d0ef6463438b828f230e15a28dac26d070616bc8a383e2a3672cc455e4f5f870618bc2d785b10932125c1f1866d0342451a136d0291ebe1bd4136912ca3633b0c3ab8c9115813b0e6488abe9aef005c703809b00323b0c85a426d9ebe1bd48148499091609b424b881308a61b646bb863915862c246588b1d16222c5c8b1877f0cee1c842dc918d0d2a15a44c18b7101b6267c8d7d003155d46b68c680869aef2dec23a83e300ce01a46bb51ab95ce2ac45f58a8284db40a47af86f504da44b28d4c20903e504b6096813106f207528d3c5af098215a48a39183234b022c3c0426da0523d7c37a84530db209b42dc9162a3471dfc1478716a343055c042516396122c745889163162d09c6390900284db16c42d78f5f09323a04236831b0ad2451c8c18603016e068438980850412201c0f9827104da10e456a4f5fa0521c2c6a391a10aca41b43df870b223a1b3438b82b71ebd4686814870b0932351c23691a10f7e44742b480db01c61b3461c8e8b00d54686814870b0932351c23685690d9a460a6a3cd4716f611d41f180690e3613cc8429056a33f215c801519d842a0d228cdcad1159e2b5c8ccc35715a5465e571835715c14576318862d003140a6814915ca32b0ad438b5193838e3dca8c8c3b10729463e00c8982a31b421438b518b836202ea8c4c2930e3546060a68157230201aa8c3c06b053e036404351858b5e45f42da515f88ea0f8c03380690b5e35de2da8d77003a415a814c76920522dec836849722be2b52814c76906362cdc24b9029104620540f487ad0c720c2c38b8019053d40a6383849709321da438a871709760f8c2b4918310121eb416f9028a30716c48a38603016e46067458084a2ff444c1a75015863a40528bec1ad222545e61f88ac4a2ef126424b866aa0ab080455850378bd22dea7b7c30b0f593b5e00b815c8707177c5bd431b8706296c18d439b86e20d2a18dc31b073624d63518e2a87370e6c274831b0e060e0c245847520da125c378880f080e1004204893486370e0c52d831a9b9316dc0bd860894b7113438d9043164e0e7c2db81b31edd274614a871a86370e6c18d89d114b61c1c1c186f5101e41b252dc31b08e20e6c1c1831b20da3724385829514b5372637689d10f8136ce558881f150527461c184010812101c2458497126b020c409c6370efa24d218dc39b16f61b9c18d87c0901f410c14a87170e3613043c0440b81121e0218dc39b16f61be438086a3070613a418d85e51dae01aa18dc40708020c6c205880f16aa37246d9480f8812101c304815322ed0e0e40786fd0705126e2d387150a321e021c1c383101e1b9c3e043838736102c3dd83828817169c40987148707203c351839b09d216e4229914b22f217942ef85e30932126c24b870100d6410c8be840b035e069420283830266329458e46b9958633d4557440ba0860fac20586b9104a40f482a84c1206e005c6f989d1131545f68be840b212a45841a4517d834a202c3395179901e11c48bc517b856e0d3a8bcc80f0736410c2748ad5080a446c304817b22ef16dc26090e4a297007c261914a98c320ac6305175953a2acc63c8a84a2e701cc56351718bca01aa8b7c08721c945b655b8ae9021a2a8a652cac3155e0ec45728ac315322a0455780c906d60c7c652516b932e2ee43fe8b1ea2d306140c3834ea29f02348a7516781f229c28b2d09521ad43b68768b1ca2c3106c20e8672a2af07cc043511b903a318281ec825207943b63f08eb513393dbe28c801a901f0e6c40785a7223606cc7b78413102627f27b7cb7b004228dc00d480f873645842b28463101e45948369157011a022c7b790ed1d151ae614986b900314596381915d8dda1f028adc07315693dbe0d7915a901f0e6c8b0846320da17a42b28497091616e422986d922ba))) (q (ReplayFast.packedGroup 6 0xc6a90ac3b118e5426e1e0909aa42741b42d8521184620d7a8a1d14316e90bce3ba830b05e51eb63b987aca3170b04407918b190d483e614821b16a9483626184510e2a145c8f8520b9f360a740f984c10e2e0bbc3c0520998821ff2903d06d0ad948160ad8b751bbe0e8c2db906d22e2061c26f8608a40745c48fec671093a19ba8f4c15307920e8a8edc36f219d3cbe3b68f2ea2e317848b8501da03a0872784c4c10ed61c52609c5df0acd24d61db87e085fb21cc46782fc8dcb01a478446cd85820fa224cc37113f50e7600d81590b6d09b618d91e904da1b34593431b86361eec24c431b926a476c1ce84e908ea0c6c5aa8499168a0adc3f7881d15a9126649a91db07c60e7427484750dca0c6c2db85ef003e12640ae808d23e224d48ed83e3073a13a423a831b16aa2d1415b91fc893324d48ed83e3073a0c6c4e88b5486370c6c3dd8c12863724d48ed839d09d211d400f8499092e0f8c37285b908a61b6474085b70bca304c18d815d034219cc410916298270e74274893523b611d43728e810bca0f8c2db801f0932125c18d815d011a06843398c1323e1476e8f4846523b547ce1f88ad8863724d41ce84e90636480c8f98608a40717948c5806aa4030acc21951ff92da1c4a8f4c39d09d20c6c8f4806b23e7054c7c551e9873a0c6c8c551d984622a328d4c23b2351462e8c589d0926b118c1ce831b04da24d4836871b231716ac6ef5123862241f41634935852a41b23e4d07d07491b9637286390c6e0e742d384e923b224d43e48474926b24d489146e5a316448c1ce86e50c7e1bc424d46e58dca0e742d3838305d64522372d18b22460e742d386e523d2448c372918b073a169c8f9518b8e06448e8c5839d0b4e114c59389ed05d61d5400d91d9224547f660987eea24718e430585b9163e1fec4d58d2722454766231918b873a13a418d85a91f1609b28bfc58d1f5145263168631003541561df837107420b7c2194f639ec645fa1cec39d089a27d27afcc8914e938564a7864c93eb13cc4fa87c985d6006a351caad15c61f2465b8a7e89bb0c1c8f7439da0aa09b48c584dd16ea16bc2d8909302b20e7416087bb0e06130413686a31ebe4522351c4c1010e454438b44dda0aa47648c5826d177647f418d826d0d4613742d683e320fa12642b481831c2947f637e9054a31709b418d87f32316370c849518ba0aa1eec8c5831b04da359c82a91fd23fe3eec3de8c38a3fb462c18d826d20aa1b948ff8ceaa3171c0c82ac26d063647f48c5831b04da47f49009055063609b48ff91fca4033e6c2d68cfaa3172eec26e8bbb0b5a33ec1d48295053601ac0c189832316450a8ffc5ad07452eee5dd85b4a3fb09b484982950b6205642d784c106360e845ba82c11306378c6e88018a3df08ec1794f6f8eea208c7b751eb879a1fca82acfbb13053d7e14b8241003135d682a8a9a8f933d7c57146a384da0c6c35187c909d21594836896d1aea397a3e4d1eb0f921a8c2b4826d063647ba8f5c49923d547ee1df8c96a3d71a8c2b480db130609b4351831b0ad2038c87791eaa3df038c23691eb92da370c03546a384da0c6c8f586a316f5049e1a78127069147ae136831b23d647bc8fe87030de23eec61487bb23f547f6136831b23d63eec7cd8982a3f73e6c61c51f982b218c42d94297852e00628fbc76921c547d67cd808923e147ce31691f18e2a0bac3c051ef84da0c6c3514bbb873a1c6a351c6a308de25b45dd51eb89ba0f8c4b686a317770e841d18e5f052a180a136c26d23b62eec81b91d98f861fb25ddc26d0f7a09b43818bba8c7f023c31f4c39810e02240428d76977709b438491d91776476c88a826d23d630e42b2906d234f1f2c8f082c106953ec61ab8abc987347ac23684990ad2038c03580db177647648d38c3918ca3a2a5ddc26d0de209b4381826d23d616148ed838323b2114c36c84970e1247bc7d888370cea073c8f68b0d158e2c8458d8a9d17762aca7d8d1d923b609b438491ef15b247948e58fb0a3df47ac236826d0b0a37fc18d80e300d647bc1b89095106e10cc15d8348a3df09b48f585851bfe038c8ed83831f52125c3e18beca3db40548f291e31f6147ae13691db0de21c0c5bd91d907c633aa8f4cc650e29479e1188a8aa3cb40545628b1316322a6c558917904621d5c5988365198d2e261fb8b88a3c704345568aab150e29bc118875706d20fc46638b30a3c31f2c1a651df99922a1a8eed095069133ae17589f519d5476e37e826ca3b31eec1364fb19f622a7a5ddc7211775475e2e78ad6a3ab204c5704f5f9632173c57e48139ebe2c4a389c34f06920ddc073426d84da1c4c40986e70df2475458b8b1f16221d5c2f48ae5158616e42298b311356349c65351d584da204c75ad11b15a9204e13686e704da1be44094ca5a27e2b52409c8130e2613a41368b11163e2c5c3ab8ac30d461c0488e8ad5212a0fc459889ab1d6a0d8c1a448138e2609b440984711949474e3f091d1a2b22ad2652c4e90b721a8c2298609163a2b946538d27133a45a435c48138e261264274826d0d46114c24584970e02177c58e85e500d618bc2dc8ad5104a40f433981c7194a42541a791a31026005c07351cf977247365988ab4a397043455051c98b0e3ea28e3d0031555108e1a68423069d471684a9000a3872b040868aaca383) (q (ReplayFast.packedGroup 6 0x106a8a2d09506da451c9298405034242da7f2c5cf1fc9234e5848407162e2c743908ac3162219dc3859003133a3494743831b228a2b92220cb09080e2c5c58e872115861c2c58886d90b721f748b1899d1a4a2fe40fa844115aa0db45b091dc88832c745848b11080e2c5c39085b90fba26742298677155e0c7c2208c131d0e2b92220cb1d16122c442038b170e4216e43ee899d1a4a2fe455781fb04060c7c4cf8d0d0cee1c2c1258a2913d61b6457f82cb110a110429c85451092003c469890b05f611742908792a5e7086c35744bd811a007c25e815d0b6d4bc664385b1058205e403552ef959e19dc568438f903a0e3a91ec4d524794bb6554867715554bae15b8eda883716c48fe91130832106c1a552e19dee1c342f292e0a5d31abc04f821b0e3612ec90152e78efa130496e91710b5d4b963938b409ae31df46b852e3a2e204e42d752e1829a16ca96fc67d08bd165e2cb9086a4473f1c37284c31f8e488c8584edf8cfa19fc4228bb11dbe15e24f8cfd713e24b2a8cad18d19e6021a4f8cfd71d8a16c424e849113e13f5e2f5906d1dee465473b49f1829a3bdc4f88fd723014b7626089a6a5ab085c73b52cd89822812903c1a5035e04ca8a9c36d22a547de5878b0523aa1c843ee4b6189762d828a2c5af097616c47e391470ada159c8c086030b160b0c8e28ebaa16f0c342184f81958a2b9c29c832511053dfe5738c7d1561101e37c84069ebf208c56a47758eea100c40a4c9d8812481404247a1956e47646f5479d95c247647af44078f82327420388191f021d365aa874d1efd101e64e87c1080e32c47978dc702a600d2203c7c1193a101c90289150f421e7485b4fbd9f7a2672203c7c1193a101c20490e509824b6c9038b368d33130434c4c9da28a1f0439a8c9ca28b2b0c5888b090cee1f0458e8ad510464514572853923ee24543058cb105920c943178ae50a7224e44998885129e28a457f85cf124e05b423d864d1d1232bc0c78a56a3ef208c561840508064394192877323ee14b496a92daa3ef2c745728aff0b9e3f8438f8d70a28b1f0456a8823259a245465887c110461dd418589fd228a371c8d191f69f730c941d88fb8a59b2b543e084050806439465892cd25b7371c78452d98032006c4a452d78a8a2cb296ac62f0bca4b4e0e68670a28b3d748a2856ca5a30de421c52cd8bd64b32967c4071bc6021a966c5b1029a451e8a392cb8b62444c2b64c9da59632724fac4c313e932765aa8c9ca59701943b48edb056e327a691c0651a45494e929806a85e7100c179513181ba44c2964c4050c7220527fac0df1fe90b2e4b38d0d0eb63fa4165878aa58f246c7444e678eb61e147338b28a58b031447d52c3a30a15b295fc677257d4b0659c85ef16a21fc295fcb8b11f61a5295ec5391c5d4aee2e6855ca5733a6c29b850d0e294ade14a8fc0a56b17b483d87eea5670b9c0f88248a56326ac4014e2f922638ba957c15b01114ab62c58566a55717b43f652a981be37fa4bcc6770eae2e2c4ab8959172225ec36189790f110c063a1809106023b6c38d85130f0135ee0a98d7b21bd4a9e3f9913101ba2ce2952c53709494146828904e8d33269c92a433386661a628ced19d00d542e61ab8afc928f08ec85c45dd80b6251c2ee427b92ca09ea951c17d02fe0d2a950c71f101d4a7e2f0852f0cd54a76571835715cd4a6e05580cea53320bc3fa843b0392306294bc58b1f514a5639b926ea527087c0f79268a52349e485a898105363f02741c1b31d054a3e17483a2a51b0c7c441465b86161db432d528b817a328a944c5e918692cfe00d8b3e8aa3256446c855112714a1e1b6821504f54a1655d831f154d4a0e0fd8874a0030efc80052819fd20b5c3fe4c8f8aba15540658c8ea4cf1ce4933527f878e467277ec72d1df949f646a8c82a4f33c2493c8018a1630084858527b841643c293cc76d231949de55d8cf5154d49d61048293058d49ce1bc81cf087549c626189a6a4df12ec7cd5035a40a40d400b526d9eaa01aa935c1530b6d49a686f84bb0e35437e86f806aa4cf0f1c1878295042a0b1a932ceab0fe1498e18e8884a16f378c85b8982a4c30644327525f9f36359c25d907ca4bb1d8423d86c2a4af26e43969256a4b70ff41ff90e4a4b31cac919925790ae3fba92ad06d2125494e8368d2301c64512928d07d247d493e39b84bb0a6211b42f384ee865b0cb45d8524d87d648fa925c0731579353600b8d4c8a4b1934324819110e6247c292845b09a61a52924ceab0fe5491e6128e250ffd491648f8524a4871db418583fd0cb610da920c96d247f0e8c1d08153247508be11787631fd148f626c8694a40701ac0e69202a4770a540355239807a00ec3635237a2e2424a91acb5521253f5e25d84ee99a70ee47eb45d38ba61cac3ee4c138b06304a18dc6d908a6334c18d4ff7856a3fda79dc5d91e761f82919c45b0e561a52918c839245f073c62b4e4d8ec23932850c069214148b625d910aa457036c2b65229a452086c5aa8c86a4530b0439d82131d5612ec82b522796aa1fca912c5d90bae320a911c5b702f63bda592c58b16492ea610c8ba90d5d4886350873d1f25487e33e86c2a43b400c550520782f616da4aac989219e2552691c0e3240d23ce47989ab1a45486e1d8831f07213b5633f8ed4a433131c03552178d3e) (ReplayFast.packedGroup 6 0x2aac80189971772451e8808ec2a22b4bdc97a90ed823e1eec11090ed1556088458a8221157e418c08f8709021943b608f86fd0442047c83190ed023e1bf41108abf162a0fc48318b1323ee265c5dc911ea1db494c5684221823e1bf41104eafa02a2a7c8f18ab28443047c83190ed04421c243e787bb22291f3e2ef8c13092e1f3c5e881a1228d088608f87bb023e1c241104979a3863ec2110d1e525f2047c83190ed234a20dc2c7929f240601941108b7b07c609b400f85b7057e25e26bacac513de28b45328b1916162b9c54d8b211aea452c18f86770a72244c3dc888312c626a44708957045e49747578a4b1c4a320c402862b10e547968769063023e1b648d29115106e47f40e791e5158a2c2c5738a9b1562452c33b85390462244c4b18fe8a3cb3ec48c491c3a3da2c3454e8ab3141f0d9450751a5a31245047d8915115b146268e18b1aa2a30d5c0868aa88443047c3848220a29f0bb4124514b96321d5c5904fdd960e1d5c586409192ca0a3c0488fdca24302348d24979858a25e27bfcf7f1505421e2768752972b08040648b949e0f1c847dc4979a2423c1c0ae466395d2004c5424221823e1f2c110430396162c846ba89788443418c876811f222a45c43318837060608844b282c305760b0438b91890866144c17891508cc72b648e191e506ae2b3a181c5e522e2047c831883725f60c0c8a5920d057e0b142194303823e20dc2f0917120c6163c61c914f0982121c3318303057e0b1421d4303906e480418190430871198e0e78663210d480641b9151143635dc38b81c7056e10ea8a7c5b7140a055c8a782bf058a10cc1788412a29f47c438d914f056e480297dc29303e6091c17082ef05da2d3c21952f9a1da418c88a4e77843639da876d21721d9419e10d90670d5d43b687692f78e12047a876c11f0f7643b2952c04501124a92876d0ed25eb418c08f92f504da11b43a982c30f963e4a97ad063023e16249748b250ace15ac02785e720da036c3e592f506923e4c15b92b9241a1c6c25284c1090d4bd6161820f241a30e2974c5df25cf16142b352d98f76047a96ad095258b4a8c21a50eda1da485e37e811ea1db047c87692170f76418c08f925315ad485e876811f242e1eec831811f24a62b3a955c4bb0bc216ba90bc11f0f76485a47bc8f70fb9485e08f90ed20c6494c90b4fb19f622b1a929c58f106e0dc494f9203212a0d2410782b505860aec5a287170e3610cc21d8c3905e213040e38016a42f2b4c8eec35715b143b608f870921da2c2c831811f0db22a6c3dd867716322c8488187570ff626ac65f8cc8a32b005c96c50f5a1ea2c32876d0ed023e46548d0c7bb158d4656876811f232a1eec5865195a0c643b408f87bb21eb19dc58d8ae916061c841928fe4a1db418c5a18fb19f622b025a1cb4313be2c1c56f8af921e643d43ab8539192231ec63989ab135e1ca41da8c4912a232bc9634b438fee4a741ab89e714ba2bf487e8b42a0c71c0c08f4edf914e229275ac1ed0085372629c8ac896873c2c64849f1933a1f7a469c3f1156d201e15d82c1086d1d3e2f4840e8b2f1d3c95544dd86ca2aba20dca81065b03e4108c36906b9047e19687c11d6a0cb490b87c1023e3f1c59b85b10b5e12ec20d877f21ca055c0a682108837106c3e0811f0b5e12ec2d88b371f8e2b5458e832d242e234c3508ef713e205340a88ae521ca0b242018815104a2bfc7b185cf1dbd106e3e0811f0b5e12ec2d88b371f8e2b54196921708361dfc872814d25aa01aa20dc4bb11a63bdc388814d02a243944c1840309b9047e56a8b1d065a485c56184070f821b642dc811f0efa1dfc872841b1532165c41292e125d21abc55781f506ca387a2cbcac3163a1df43bf90e5080a2a646e48ae50eaa16e458b8aff1d6e1b949118f3f090e165c0e18b4306de201c21c4b4395862c445308a2913d62abc35c831f133a267c6938cbf1d0e34346538b5b194608ac33e8de11cae2d0a6e4c5b920da39dc0fa82c10576086c5578e1f06c60dac21881c31501047e56a832d242e101c3e08b611fae106c6e4906321ca286c20292c9104a3adc3049223030e06040bd8487086206d42cb811d023e1292831cfd715ca2d842dc82c9080620544128aff1d6e18249118187030a121c2cb90631dbf2b0c192853915322c745888a61145227ac55786b907620d944ce8e8521da312444280c507de3b7a6e4c4c125ce372220dc701065908464c1806b042239da196cad50f820e3c56a87c108361df43bf90e503161d545888b090cee101c3858ac3162e29844f586d9163a1c841968fc70b6216bc0ab814d09761c344c1806b03b20c34192927507561f7c4ce899f197e4654442432d9612101c58b8b1d0e422b0c20d87c10efa1dfc872818b15aa1d5458886770e1629844f586d90b721f744ce899f197e468455791dd15ca3a1c16586c306560cb28eecb11080e2c5c39085b90fba26746928bf903ea179c8e251a18db2101c58b87210fba2c444ce8d2517f2062c18f81fb0e421f744ce8cbf133e2c4433b8a6113d63f848cac2cb0d8615145d851639f8e46842d8514581964b1220dc7c108360e3c56a48d3a3024654872444188061014872441b9612101c58b8b1d0e422b0c58886770e161f0422085b10b5e12ec1928ad511a62abc8a28ae51fca2bfc41288152592)))) (q (q (ReplayFast.packedGroup 6 0x4bfc3dd8d75023e166487d89bb0a723a644ed8a5115fa2a9c639c75707e21ff44d488f117be26ac1d88c730bb2175c94e4e998a72173c30b8fcb2362326a4ddcadd15462b8c1d88c370eae26ec4d485b911e23a646a250fb80e62c0c5748ab30b9e33d44ce8d2721f631f46518453150a02f43538ef7039240c62ca9030a3db47b457452ff9aea06fc08f87bb23bb405439986a70d5207d48ee92fb00e629c455b91c122122a7c1b38bc2a5f720d443d8313092a1ec28f6cadd1546234c53a8c37198a207a711cae91566388c54251dd8b2a3fe26bacd7515ad45662c991dc9aeb2ad408f81bf1aea45643dd91ed0c8a2b445698ac9139e29145068ad91ce614e41928b31135626b46618cbf110a343433e867f25f22a2c36f8231205a1b2407f80fd08f62ec44228fcb05ee24842eb85230f214be61ba8f90a5eb164c1bb87d69c87032469388db17d6390c1a05159a5ea1eec55a859922b22b445698ac9139e29145508ad91ce614e41f88b3118e626ac4d485d90bae2f7c478929d84be400c641889511824a7297acd75037e47b608f9150a3bb0dfc3eb51519066163c29a87d70ce619ac7f581cb22e22e1c3a482bb0f6135d66ba8ad6a173034c1a54f818a72349c6248cbf110a328c2be867d0cfe02945bf88450d921d6c5944e2785d64bea6bac1bf023e1eec5648d7515764704563861722123f2c6c24d75823e06fc3dd8ac9159a34a62e78ad90a723f2c61b4c5795922b342e792f90e661ecc35384530cc334a48e941bf8cc22c4c0df811f18ae1eec41b8b0b0cee2b1480d858f16321f5c36d836306e20dec7c08ab11aea2a6c46b8e2698af198456b49799066163c3eb8c571fd5198685c81bf023e47743308b05157a2c1c41b858f0f761f5c586837106f64542330d0b90cc225e40df90b923da4772719c8370b2638ca711c32507620d9c71151ed906e047c2c787bb0fae2c541b8837b06fa47b24bcc677037e477441b90b9023e163c3eb836306e20dec1be90150f7649dc75787b912f223845008a96a3bb4774567529d99860c946a288850722336432a82372059198655f87bb1f610e0e330838309594a162d785b107c602e42c7804d1ab619a425651dda3ba2b4293bd10d06ae46ea8eed0b915a61eec8ee520387c6128c227850f090d451e23b851d094542e60df8833203606fc85c9147023e480c62bc8330a6a315c33581291d720e0e255844b0705480e08f8feb906614d4339866b030245c40e8808d1fd647de39c87b0a28f163c0df50ed8cee3eda85cc1bf1066047c858c58f0fad3d5633b88e511d2330c49c89671356150c2a2925d181e35045964ed786ce29ca0dfc7bb037d31765808af915f642e458141bf98ba06fc58991f7132e2ee476b4e11962a278c88085391fca15e40c68e109daf451c58a4e6d9642440c95e4c5d837e31745628ae716162c84881914b0cee14e4666cdf10ff531760df8fb116872d0c87a489fa53a2b7a0dfc1bf113e2b324ccc9131351227e0df8ad1037e2b5c0df878315922b6497a8ab4837f3d5497b81bf06c60dec1be91e5113e2c0457c8abb16062a9c5488f9714020fc4666489fa16243b42e79202837f3d5497b8835023e1f5c4cc8b0113b628645288af915ba2aec57d8b03154e4a141d886770a72244c4428883111e24cc4ce892511ae49dc2ec85d70b2a29e476b80c91f9e31e419f8a9103ea080c47d831305062d240798047113e06fc08849999eaa047c41a92f713322afc5898ae1162a2c148ea8aab23ca440418f853906261a2479189a90eaa326a4ccc11f106a1f5c7aa92f70b6216bc80a813718ba16544cc8e6d13de28b45328ae716162c848818ab1150645e433b91fd86ce386a736c5cf1cda2a8a62ec8350fae47f42ca83131332317421d843902f206ac1f38081058209f2736d1c1063e173c1d88ae921620c4c21c83eb1cd94bde41a811f06e21f5c2d885af26024bfc97b530181ce0d2c97fc4bb2129039e05b817701cd4bde1a58123222606ac21a4f559eaa20d456892f715994bf63db8b7906954bde3c18f55106a4bda97dc09f0e354be6550831f15ae474c743899c972b19dc36e8b949eab3d543c18ad1159a4bde55a8ac915ae2b6497ac3f118122b3c4e78a451e15485e27692169eab047c7aa831306f64b669298187030210ea929cdc70c12485e27287b09eab047c7aa85b923fa0d8c1be9203a02a42c40399109153e44d45e18a70a1db43b459051fd8fae165480a90b100e644245448a9f226a088453850eda2f240544f78a2d14ca2c2c54d9103156219dc1b28e1aa16301cc55b4f55823e1b941b887d71d0216540278ca11b8e182496d90b10a62121c2534ca187a63d524ddcae7156e31cc574422186ca2f0a08fd2d9023e088465090ed1052178c4dd50ed8442047c65087c398c21bfc8ad87c320c73a9c2cb8eaa9943047c11090ed20c620a42f18ca10fda0b1490083df02fe47f2900cca10bc62f2c5c085aea0c7047c38490ed0442047c38191e5209a418a8f2c073157d470e0868b0ca34b20a4207c5e3081d43b608f8709023e08848769115a09a2b42876c11f04420f6c828904d1052418e55a8acd0db22b645678a8b1ce60fc430b874b8462416a1edc82707b62d543a547cf87d6207a110d2d9242e418c1108b13162a43b45878abf023e2c1439087cf222a) (q (ReplayFast.packedGroup 6 0x1d5c7174e5b9bfa1c945a48e5b1717032c2ab46c38a7228a453089330d862e948328b288e4b1c941018b8aa0cb1d6c11b86c4a0972bfc29c82d9163a319c58b4e9f8a763a7a726c6dd1c993e364278f8c825b013409650358fee447a32fc1570cbd2d7e18e8b5e8fd71fac6004f838df2412a758c3d320c9168e29d85a291f30c8c47c41f98dba07e270bce171d613a7e0148f82877b0d9c1de40c39d3e030a268cbe509a135ee6bd806a9ed7056c81a412d8b1604b227ac03d09e935267b88d4899e700fc952465f9ae233ca22ac47b08a90e0e32f838285971b6c16542fd812e0bf26bbc01b1aed1fae3f58f6a969b1c445a6501b906a406a02bc32f00ad196e32e865aa24718c4970505587fa4152117c6dd045d404e0349122a01316ec8094e41863e402247cc53f11f131ae6358e40a2b7161c9544ff58bd63fd2822c77f259d405e18692869ecb0c7c8c84f4d8a6a405a3bac8230ee9395e2f4856698d320c46344d75889a3d922a4c2c50a9108ce5a48c83165208cc42046c39266186407f8e8885b30c7c2e78f1919e903de5d28a61145227ac0fa81fb0402080c54c8b4919060c4c420875908f22a0436386c30afa03dc16c475986f233b2375c539178e1bac32446639cae117a205c09115a908ce3ad82330d890c063ac8b28837f1ccc784411d814e21d2048c1bf234a04743dd81bf023e02448288b4106020ddc4aa8b550fd21f9c1a5834901a60ad41078b450e2e021c2054301837e0c043dd904d023a2b4c55a91f30cc6447c5709101135614e46248f4c8cc72b243ab8b31135631243318a7281230c043dd81bf209a047408f8d75012240de8268ab51ce61cec3538453209a2b2459889ab1a4e312424f8beb14e50246048915a9aeb0c040df904d023a2b445698acf156a1d5c33b8ac915422e26566861725792d0639d92290d510c063dd81bf209a2b62048c0910e761a9c354846f042e2d54978409186fe16540268d63209a25542f685ef16aa1fa43f3830124ea4ae404884ad07c61c6a4aac5950b5e3a6c901466381f23a54566449f954e29bc07c8e94823b1eec0df811f104e0eb4076c735104e1fbc61a8b55056e2d1415e8d51090e1ea43b682c1206e03b46b18595048e1f5c254811d024a1c6c0f985ab017600fa076c827186a1cd43f78b55056e2d1481b83db202a178c15e8d51090e0b041d585ef0b72319c0768ab523e61c6c2d580730f521d543d88b45093e0d8c3e684a904de07cc01f80bb01de2b243318aa7208a2aca331c66311e6330c1ad449f8fae127c14143ad8b2e1d145f142119f2a0864141827f060e09220dfc11f1aea0eb41b881bf106e42c20dfc11f037e0eb46ba83710f762e241088b1316022c84881914b0ff626ac6938c49197e01845738539160215e423c8477163228b44f7832f195e03f454185951f223adc54d84a30dbe08ac2298841194e156444385d101990846108811f037e35d41d68b891c1e255474c8aba92ab084408f81bf1aea0eb45c48e0f12aa3a6457d4955823e06fc6ba83ad06e22e2470782111c46433c08385391f2a1d5c59889ab135226bc6938c4917be2544427911713b628645288325110a19f433f922312aa26142ec85d701462d02707c3710f76383c5744c958a8a32527cac2131f29445e42785cf0c2e2f9478092c6a19f14e48678abf15762b0453886170eae35bc3fd50cf8a72433c57d91011e9a2e8c61b50cf9c461d5c5988325135631246618539110a3a6453c83f101f215f4850c6bf06c1388e74c8afc9c1f2adc57089d31492284456e8ae3186e1d5c4d589a9198632fc5ef8f031f222a348ec86df199208ac816867d1c1d084608f81bf1aea0eb41b887bb17122c545638b0323762ba458d85cf04222a149118955133a349c4e0845321421a9c39e90ce92ab1f843ee83ab0e3e0d2c1a486a701a6086c109846f12a9027623b809c84230c945348a3113e603e46aa88e51f222a7411882109aab173c5de8bdf1272328c781867d0cfe03044204b89823e06fc6ba83ad06e24bdc65087490c1213a435349bf863e14e467a8fcb133a447c64d8f271a4e22144ed8a1914a23bac5ad867d0cfe21124ddc41f050117768ea8a7d075f216c67a43ad9aea06fc08f8599202a26ec3228e33137e2b144f78a6515ce2ac4541836701f21eec59091791c622d7c47283ad075e2ef463e91ab09aa17724dfd1b1023e38cc41b87bb253a14e44df89cb14822afc5638a9f158229c43ab836701f2163c3eb837b15121b7c1188fb511ca23a44758cc3177a2f7c4b388a7135631f412f8cd31aaa32bc3fe85d7171126fe08f8e33137e3abc2c78f44937f047c719929d202a16641d88e23222e0ec429c83f116be29f451a89bf18e5388e1d88e33106e388c542845301920d9c3538e851dee16e40e6858f0cdd4a765708ae915462b8c4698a750eae207c66287fca22f445c53f51b1823e42ae71987331e121a9c2c785351cfa4bec855511787e22d7e064836716bd26ee80a8d75037e1a0c4dd8ac5162627bc5168a6515ce2c04558853925fe1eec59091032296445c7368c3722f20dec33f89ab1bee330c62485b9103e01842bc8a8301de03fc07e8bb10b2a01346ad82c9221e070c47e49bb837e047c97f87bb13762adc55d8e99158d26ee0df92ff0f76047c4dd8ae115f63a6458a49bb837e) (ReplayFast.packedGroup 6 0x1fb456886771d210f8656886770c1618bc564832f07c21ed431686310b1e2fa456c91b5021a26ac4d4870911b62f7c712865d0cae19644f48ad7065e0ec490e871f0d4e1aa42378e7d08ca07d410b820d09560cfc035803f017a38be0a881889c4b1c242c787d71ac60d8c5678ad70762390c5394be9865e27a4489c7330b1e20cc38187d70a6a04443d886a900320aec139821c875f011c076862f0c160ebc5688913209a2c4a489cae10a722afc1d889131e6e298c53e4913957e0ec458a831f1106265c48989a914b2278c5108b0f200638bc3f08cd304be1ffc26c875d1c490ebe02380ed0c5e18b430583af158e2ad48848c5315821d5c3fd89dda4c626aa1d7c04701da18bc30583af209a27745648539063e24e44d48ad923e62fa4569438187021f5a5f4c7571009277641489dc8cc3163c73443af863e011c076862f0c5a18c4305832f075e19845f48b210a7224e44d48c53229645e44024be9865e18c4316862f0c160ebc33088371e4e40dc8328be91ac61bf48e14be98e122fa2832c8371c662fa41bd90b097d30ec418f832f021a46ec5f49174a06f0c7c93b88831272265c4d48cf519a6400c46a85d70e4228944f38a5d248e2c6a793c3af18a73cdc3818b9d8b1e14d443d89bf809e3e9a330c40b15d2198444f916d0dfe38cc94e48cd8dee42aa330c30b0e061db46a943af875e2b222eec9290fad0ebe29c831f065e2b5c4418997243a020c38f8111119a2b62088c8330e0614d462940ed808e0444076911501da2b8455f832f16261eec8f288f30bb903b63da860b065e19dc3dd80ed209a0ebc50589cb156e2aec5638abd238237dc3fd8757206e2b021d7c7bb01da19dc832832f00e63c9c33f867d0f6a182c479832f00e6198437f83af1606433c58043af865e01cc33086ff075e27bc5168b2122962a0c3fd89ab1bee349c62485cd23563a5422f80f317390ebe19790fb0b9e0ebc4df875714fd4196197904b8e06315c03950378dee47726cfcb65103d315e41a837b062635a432081b31b3d198658590f3075e29ea076cab50f760cbc07680730cee1984479832f00e62b6456786ff206d198656486770c16198456b40ed8f7619dc1978c57075a03b49254c57865e01cc382832f159e315c56b4661959a1ecc19785cf23a61984690899d005a2d7e6938c4909ea15e24f4c677159d0446023860b0222288457d8ae113c62afc29c831f15a21eec58a8913110a22944a689a9133a2f248c8904d1026385c5894111808e04443dd8b5f209627a48268d3995822aec56387570a722b148e08d391f6139b637e8fca93d3412c3dd8b5f0c16413429c8e6d13d22bf48328b029cdb452c736504b8f762d7c197916d1e4f23cc197929c96bf319c3058b5f156e470465b8f3714e12d7e1978f2716bd3cde1be85951d2d3c9e1be88350f7601cc18987051ad219040d9904a96bf0cbc633860b0f762d7c8f64d7198fa2a125c4cc3f19212d7e5af8a7916020ec45314b5f863e27a44f78a65145a2c84541917923f927a629c82d8933332bc542440b802e006c205411182222ad2361c237046a461a088c11115921eec36148f38b2a01343848de50c8206c40d38d5a919b26648da46c395b22b4c3ab8b8884a3298c1288cb6881700644c54111956a04443dd832f15ae0eb40768072875b209c37b83ac81db1c14076420789ce14da088cab5159214e416c8acc81ef150c23c8926808f024408f8b110d86102c02380f7162e2b0c2cc8677161231a458e8ae50a7229844f5811118e62c7a088cb171586209408881cf1e6220942f291711dee35c422088070d5104461d8831f15ca14e453089eb1502032480383af01f20d9c5318b5f11ae175c2ec89e907da310c3948f3681ef19dc58491a5163e1ccc5618c69163a0ec418f80f711b60fc447940f78cee2c248d28b1f0e6620e45618c69163a0ec418f8ae501ee04449178a8081ef249469388ef133a03da023c40b0d8602440238b0918d2024420586c315860c7c572853916222c741d888830f7222144cb88d7119a081c58f87df0e3e03da103cac3063e14e444188d7132e0ec41979007040e2a02358c30d042e1d62103c1cf104a1ae42dc8f30822303245f586b1067d03de4d58ac307620c7c5148a6113d60cbc2cc87df0d72334c79388f30bae389477583f5055a0a9444b8206808f102c36180911586047c02388312401011e341831f15ca14e45888a2914c227ac58e83b111061ee4440893912ae265c47688cd12ce24cc0238b1716461c8491987250fc617645a492bf174a436407e8361046e30bc09e8b28808f2b9429c8939126622044b38883111a235c4928839245e14d454080c918f22fac63e833b067e2a6422d85b90bb20d8c0fa869101ee0c4c33880f3050606dc0238110a50f16440e2866ea40711bc03551b18bca3bda8d2c73310421da4885c5350f4d4066255901909591b0e0488ae515862c4408f832f0d8619dc584840b0dd6446c39d8e8d00e61a9c237821716aa442a375caff145227ac58e85cf076219fc33e86770a721f844ce89a11a4e25444e0919116b6210444e89030dd6133c22f46c381222b9456186c30815464606585d10aad412e0e184388d872bfc29c8b1114c227ac16c8b1d251a255c492904b0f06244c4b1911f22362c8c5848e5b0d85447e58f91bf20cb))) (q (ReplayFast.packedGroup 6 0x239449983610afa2d041b78f94968327ac5308ac307da2ec405192231305246e2e78bbd17be3eac4e048138c3218542e7857701fa3e04420899d1e051f0e118853906d203e46aa88e506b9198e1b68f9081871ed43418a2914c227ac3e18a8101860dbc3258a9881871ed43e1867f0cfa173c36f82310cc624cc49d8c4917be23b44a7816d109e1f74324891b0e4e147c1b080c321b1198e33f867d0a7215ec2bc80fd0d7621044818f03133a267c6938d0d0cc627023e1c5391c85192e3808f908aeb208c3b481bf25922fa4872441b95ca2bfc561838f22362c742e78539162228a453089eb064a24e4441913d126625344b18925132e114c2ab80bd08362c5c7f287e1109e3c0438f872707561a9c5a490d70db22a645d28e671991106e5618ae50a720c9449c88e51622106c305811f0d5a1a9c10c821b0e8e2a6484a91db04620d2c54083631911106e29c83af15020dbc37c90670d4e1d1c8ed438f96220e3c1928b090cee2b9429c8aff163a173c49c888311ca258c4928557017a192c411857515321b7411886c50eaa106c1b78eb1069a0d2c7fb8b4e8aeb2b9457f8b1d0b9e14e41928883124a155c05e836d0e0e0c4c8a9857525b214c43058da28c972c7457f900d162d15d629c8325110624942ab80bd227a114c49c894d1266249c1d78e8908ee2a04077804d1ac2129c0db851d0c95142e0848ad485c30a0c13f82e10491042602380910c161f0c826857506e20424570881316261eec58a81c1177a2f7c6518cb50fc107064d48ec282131f0c023857506e2142c82687b30122182c33b87bb0c7e04245908b0b038231948a587fb0dfa26ac7ca8dcb189228dc84a86410366069c2188a1b195e23cc54141c186e20702084c0470f86142c2ba81090f7619dc5a18b4115792d0e3dd904d16862d060488c650c7e0dc437e8f951f22286c51b8dcb0c8242540d981a70861042602387c30a1615d43dd8677209a1ecc048860b02122aec8e08ac716ce2af2084c0470f86142c2ba8b410f7619dc3da87b30122182c5ed86f718ae0244305810894672a74542899904620da407c8a3282130dc437b8f37021228644ed8a51160629e4548845507e232441b48d208213173c0848fcb07560ed41a580bd0aae24945de8d27188625344ce8e1d13323a2442c8e1697b72c3457c83f1181226ac6248f37195e29ea5a0c7bb0cee0dc40488adf03831ccc0df86f70d4e190423781b3212a07022bac50b209a1ecc0488a9f15462a9c9768b411562173c37e8fcb0f762acc7548c9a8a170244305850b15c214e43dd8b15157e37c4761450b9a5241343dd850b0aea34e455b4575a09a1eec28580910c1615d45738b0113de29945908b19229614e43fd84551356312465f8061195e15e407f80fd150611e459688f30d8a1b7c54d45758f760244285904d0c1615d45ed86fd0a72314471187571999314629c8b030b9e0c947f08c5122792f6e37e8e0e8aeb317487a889f0a720c947098c368a171eec82680910c16142c8848abb158a4704563857516cf2adc41a83710dee1f5c7e58c9b0ffe1d541f5873316ce12543534575958e2adc55d8ac52212115452089cb14161e0c3058abd1e161c0c79b8c9b1a82315c538876310ee2a2407c8caf04621b7468d893308f22f6a285d04d012215d430585390a1639a25b3c6f7106a0dc43d3874725aa1d22285c7030aea364404887bb0c7e104c32085190a16145441a83710c16315c6b487a706222d9c75892da96cf3e1c5b384eb07564b140354d918aea20d43dd904d06e202440d981a7086a0eac048860b0a723644734c3af1e6e2a0a6c8c0910c163cdc5b3c53902120ebc53c41098a72173c3f0899d132e26846938c49177225446518e89133219340848d908aeb1eec0488ae91cd2190457480910c16234c3ff89ab189215d479b8b668aeb02442ba81bf15bd15d63058ae911a61ffc4d58cbf19860c943818c57151a476436e83610aea1b1a734c83506e2182c0d981a70872234c18987ff064a47644d58cc306c23cdc6c04d298122182c54f8aa716822ab43dd8ab30eae1fec4d589a9135e2f7c4a8904d1892349c5518ab1222e173c8134b418f76412a3e1cad1156a2d0433b80471a521eec5508e690f862b3a734c67715922b3c5668ad915ae1bf474c4e43995e35544994d298f762a841ed8ac90cee2b3c37b8acd1a522b5a690cd0713552d066908ab48f871f0c5a04d219a422b226c7c933197b2ef45ef8939197a4bf2690c0910f76314e305853915b20f866f88c90875f0c9476f8cae808f011c07683e1075d2d7e4d580ef1b1d1bae41c830b0e661db43d443e18c5e1f021d7c0ed15862c44572804707c219dc58483af16be18fc375873b18ce27b48f8849b24592d7e5848aff0a722b0c4f5860b065e446c58e85cf0d7234845af899c97d31dfc411830b0e663a821f0c0ed15fe2b0c572853916220ebc5f483e118ce447c58b43e187c22bfa5f4c38f0a720f8616c8b1c875f2b54076c0470c1603b431783af0f6a0f8455f8ac70cee2af455a8837119a2b043ab87fb1356330c2c786fd1c4a38cc3eb8a8914e20d8c87443e18c5e18b41f08be918a62c525f4cbe918a720dc2c78c53021a38961bd87090fad2fa633b88370cae2c3232eca63150919660e785930269195e2c786fd0bb90f861f085e31052) (q (ReplayFast.packedGroup 6 0x328c693899d1aa9365e0ad8411002e450c1d185491e112d560ad808d18a636441a38fc10a062d526c8c15b017636547b54c5381a6040405d498981860eb41238d7b131237246294d7b8eda0a6c8704c5389860eb412383db0186314c04684f3073a16e43058503075625b427489b508ee15e44998bdf1aab1f8456b4c53803610448f492da848f1eec1234b41806a00648928c528687056c4b68343097602ec6ca85b689373fdc10f82c11f81091e4e480c3075a126c14e8b41241607cc6aa824705da0bbc45f4d55818644141e383c90a9235545a748cd919a2b825a0c0c3075a272424d8b41053a082c107929321be421c2708b851aab31948494b41853a00741e58f9f220e0e9c0a98b390e26203c949449b81860eb45a08d551af60d241a7837701ce0e9c1d182950536104424d808d010a44a43c080d716c32d840354d7b92da0f1c25d849b1872056c5c185b713da47c26aac0c31aaa087c7fb82c30582203c1d04d5581860dd410a849b1872056c5c1926916aa27b432091f10a0612ec4b64b838ea6421c5c14b5582b6424c90285b7073212ec936449b8986126c3a9908709d63f1c2798d970c81126e2618ceb241a0bac24d8e8096830f2c8288b410f8e0d225a0cb41043e0b0c4079090968308545aa8c290e8235ea3a3c7471a9527263dd89c8949f019410d8b869393030c1d6895b13921bdc0df8c890e663cbc35482130436293c920896d00d6296c2088503010a035c7b54a4f897611a42748fbb131127261d680c3196a256c694924107d634e45a083630f9627245278ac893932c0c7cb8a79139240d2527d1d715a214e45698ad915ae1d5c5274b4192da49047cc834b0436039c86f806b0536061406b8411168216d269cc37718dd34a639e84bb05d647c4675849b167a16dc0ad91f4996b1bfc97c4c6f92da3e641a5821b01ba01aa623c6fd188d292e39e90de92b71cec907874d8d5e09b435443ad875a2b4235dc3211bdd0eb656680c30e9a256c1d68ac915ae2a843dd8a45139e1d5429c868315b2185c3b18e731c9e1ccc0df8c891e5e1c5438b891b0106114c499818b168227042bc80a3124a1aec5d8832111050eb61d68a4a92b7256c4d58acd193631ba525c73b14961bf474686a708de462c83d922692b72b243a680c31a4e330c6248cbf1a52256c54586df15a60eb465a902892b71b644ad4c6f8f762b624adcacd154214e469c859506fe1eec56c88f30c2e3a542bc80ef08ee31bc6ad81bf075a256c72a4d39959a14e45398c7d0b9e2b5c5258ad90c2e32ba694cacd148a273c55085390f762b6430b8e950af211dc6948a8b04560c741b280ff046203f41ac83f7176134a637e80ef01f229cc6378595075a2514229902898df0dfc02685951ab625142558e5508de023429b4509809a2514256850918de14da690c479243d33360a983a8996b114c644c6f705112f6e22982889497205c75385978b2e41ea3a6c74d159d03ee7e686db0c2e19dc29c8d1f08f211ec6928d27189232fc3928a4b1cb6464474a822f045621ac59480fb10911d36568874d15a61b6c5648acd17b62b6473986170cee14e468f847908f632247e64c9d8ba206ee0dd864c991329144e78c49197e3a545bf8c0a92ab1c24026859520322552636c959177a396a5edcbdb0186205c5f4d2c1256a1fb25edc74d17b62aac5548ab1155a0d5c3dd8ab297b71d343dd8bdb15ad10262048c52806b2fa40ad803498a7056467d808b0c723274628c4c307392fa63bf829b208a130c38e4bdb98ba2b648a68acf15a20d5c5ed474d81862fa4413874d1ef92fa65508ad70f762b645648acf0f062b345688bdb8b9e273c5068a450a4b3c2c2928c9a8d6b1ffc3fd83eb0eaa378a292cc090c2e14e422a8677063a273444288830d6a0fdc4a789570a492e968a283389687130493592da92b7022c0ac85b10b6e137c4ad8609074e06147b58b4189860a7404247c38b1e1bf43eb42c9812218c4316904d06e220dc317860b0f8635dc1648ae1162a2c145898b0f0a721c8476189ab135231245ef8caf0fbe29f41d581cf08760b8c21a42c9859241341b88b43119a14e441b858f1c4a1f5c36c8b4096cf19dc8104b4187c2324433b867f135629544ef8a931fba330c6248cbf04622d0436480ff230d2d0e8268371106e46ec5908b0d163619dc19287210db6163c712893911062ecc3eb8a9d1266258c4ab8453195e31b46648bf9150a11dc3aa81f5136a3ac48f08349169e034c14c8980919b227c57447c3812218b420d450b821220dc048862f0a161f0c2c786fd1c4a38cc75747c3919a0422285c0910c5e2acc55581090c162aa42858aad06ae4134558450ba5da2a8c29c8f37075e29ba084c1091569106e381857482132a8420d850b02122b42285c82920c5042608487c30122142c564862f15ae47cc30591b5135223c45ef89ab1892330c3da8eed0cfe19f44e78a0d148a2b4c5a080fd108221247c685d70bb221aa5a0c7b30b021afc81648138dfe317a3e1c0910c5a1bdc2bac8330b1e14d43eb8f891f4d142e048862f15b1106e56889e902110e3e8cc8ace82132b24048862f18a5030e08487c10a1604240238aaf15860e3c88d8b11083615d458b867f0cfa1ed458e8ae50a722bfc5148a6113d6030c3058619023e198c54c86df04621f0c54088131236) (ReplayFast.packedGroup 6 0xb9418a449f895612a4271853688d333a48da43e9858a0fa21a1cceb093616d2123ccc70ff9088670587e081f73c5c5e340618f76088412380c301f601841b883bf06962edc79b80e7074e11a47fb42218f76018412380fb18ce1e0c110834288d3319c41a83130e0a0dec62b92d91686424c2d880650e720f040ac8f2f087601fc66881d28687288452c8ae115f62aac5828b151626475429c831d0d122394499894d13523a540c68c9b1b7630241aa8dce844303ec030824718ce030c11089d31492284413a8add15462b7c5738a8d15d219dc36e83650c2e0c7479b879d11ca23a4661895912ce26ac0b689b9199236ec726422181f601841238c670f06030c29c8221154e286457c8b03160219dc18e8939110622e4472896312ae0d0c5488f9704021b741b2822f137209741ac925d07f20bf21a1cc67106a0c4c382837b18ae4b645ba8fc7130a424c14e82090e72404a110c53901f601841238c6701860e2c1a185cf08d21494110861715662a741008365063a2f0c79b8a84844311a441a8f370e06088451e8a071566127c4998c49177a2f7c26842218cee173c29c8783108618543aa8f230622438c033925107d608846048029019228d47854843863a28ca30ac9dd193514962e78aa9161a185c65b8f3714f511a663388350f060c4c382837b18ae4b645ba8fc71686424c2d880690e720f040ac923f24f21ea47979291232a0fac47f80250eaa185c785880286872ac458589ef22063cdc23440fb8f7603ec123837101860efc1a580bd00c241341a18509919a31745828b0f162647543908ca3182a3fba1a1c061048e03ec82688cd18ba0dc406183bf069602f45db81f5065e0e2c1a185cf194624944958bbd1a4e2ee46218b71129a26742848bf90fba1cac87e899d0b9e1f843ee8e8922be21640b690748a132c347ee8c9a8687091c07d904d00c223341b880c3077e0d2c5db8b0b1642440c58c914b0db614241a18ff715360e8411883eb20b5142629c80e715062ccc65783eb18924ac2234ca65077a2a0a07dc7bb00c2091c8268c5d119a03ec2e7853901860e2c2348ab3162a2c348aa89f3146229a458d831d0cee1b6c3908343150a03241b38cb718fa210c74286150c3224ac22d83b9076e0b2c5a544698b9e14e42348aab160a2c3c18e87210d123fbc499894d135226746938e1088d3173c2348b07155a297451289e70a4911a630b85cf0eae0d5c64d89df143a2aa4205c31d1bed03ee03088cd18ba030c1c58b1315622c2c4f78b21220629945168b1922960ef454180fb06862a6a1dec31d0a7232bc49988d907790d0e4798eb712a9018612380c318c201845db83bf06e211a441a87bb20aa1bdc3eb821b042606fc644873308a60d0c24a87a70eaa14244c08987193626ac69389c113162d542054987930a2d5459f498193022d549484509930e2d5470344698f76091c030837101860efc1a58bb70436318405e83bf1a5248fc035860307d60ffc1fe81851a86381c85a8b3f081608862e786170ffe2d6465140618f76091c03080c30dee31840df8c890e66114c79786a908d2266c79b874708ca41f47e08989137608842058509131526ee59f85091309088629c87330d52266c38b875503ea173c4e089251772326c5598a9d150a0c7411049899c0e261c284c3ff24bd11a637b92fa80c31eec061824700c22b844e98a4904ea2b745518ae3151a2ba48ec875706ca1b7c18e8c9b131226ac1fc83f7198632fc7da822b230e1b22030c247018634a483e8c610d0601844f18a2115f62aac58a91d522020c746fb924d2069018612380c31a5241f491f846900c214e412380c307d60ffc1fe850915662c0c4f98a3114d22c6c54e90b50b9e0c741b2823109e20d6468388e5133a2ef449c87dd19a6097c5ad867d0cfe4b92284c0c3048e0ff41ff83eb08d214e42849035154e276c50c8a5115222cfc4d5831d06ca13c46834989998e40d2284c24700c214241f580c30d4734a492845098b9e14e473690348937054c77b446980c2030c1238c61131234a483e923f07fe0ff4124850915662c0c23490b50c16126a284c0c3048e26240308c610d4614224c4c29d041a26ec4c4920a8a13091c63080c30a12182c694907d247e0ffc1fe8b3f0937130424d450995fa1d5c123837b0dfe14e463087fb135631246578a790b2a0134479850905c23adc35284ab1b5a39f2351c6ff0a72173c48d86171f9624cc4a6857b193619340778757036e356c35149bb8e7a49ba4c4cef720fa40fa24dc5af0b6e054c304446986f61bfc2e78cb7150a311c02689ba80c314e41238c6101861a0c5588b0113de2c848818a65145a452c18e87fb135637dc6618c49110a16e42e685d100c232bc2bc867d0cfe1afc07e80ff15062ec442483f710d60d64150909306ca23cc54d43ad87863bda017cd27110a15541948327005d0d0e2348a5b2481091e06183ad048e0f6c3dd834287b70a746bd90e10ed600640ac83a7252a25b21a1c3ad048e0f6c4e480c31af62eec4c4815b1b2e126c0468c531b22035c6aa87c706861f2c95b83a3062a494c8944d559af6365c046815b18a6364405e8f99069212ec1d58d551f75311629c8c449777030c1d682471af60f6c1ba92671312056c6cb808d18a62d546c891051f3202f41d5873709762eec6aac5b91592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ee3dd8d71806a32c269ac7bb21062b52699c6e7137124261bc890899574ab46554d2f84261aba679c01b19e534a658c8aad07622b0268fc44f1b15135626a84cf0c91342e24084508e171c2c7c34ce9884a10ac09a4ccd8ace3d9c2b64cc788061dfc40a4ca9904a2b52628cef7234530e620490e4897b3a2c04784c1097a022438c80db013e45ea618cfc70b5e16c425d814d1b8e4602613c2c924a92f0e2f4874323d503de33e80f697771eec56a4b9d8b0e34ba187c30f042a0a0a5a1c51d19511d3e40e874e94c703841a84a0f861e0a0c16187aa93f70dcc7c842c7886a465c21c4269861a10c413482c68d3f1a7c136481b90361d3a4eecb09163a2a645618a0f155d274e0e18d0a878f397c1e382b5074d27262b080ba83ab075409a49bf9cfa127a4ddcbb101f238e45968fb492f334945fc46998c6e1df434c4975802e006c01f41d583aa05f40c0856892271b8469d48e781aa15aa42dc99d17be31247fe8dd8905b15241618c30901f0dd493f46cd9b7a395a351cd3513f519a62618f608b531b3456445978ef61c7225ec5b70b5e05ec25e450b89ca14da24dcce90ff5106e559881f15090e3e094804e870738cc41b858f0956389402743439ae22ba2164c2950e721c5a14bc6d30f5509e62928f6a837f20ac02f419b8f7a04263dd809081db20cc3829158812301840cd80ed01220424285862d106e0dc4826841b0f860b245dd419b80c2163c0df819b1d2e3cdc381853506e22e74316901b22c209e20cdc061037e20dc2c78e2503362edc1df837120aa42943e1843b06963fdc0e780e7074d066e03081bf106e239c2c78e2507160a5c1ff83fd068635dc31685290cd619cc8b085b922e2073c3eb86d92542066c4c3434387fa0ffc1f588370b1e38943e18363068618b44ba9149216a006400b8d4d01360c746cb8022868727747a842ed906e163c7128e33137d0a5e0df8061106e163c7128615052e261c4668d9105da182c3168d770536309c08283a107520eac4bf8a5b0cba298c181c5b315050bb603081bf0b1e20dc94f925083372334027819b22aa16cc42d87dc83372c4c58c819b08a60c0a14bc6a3037d09e62c788371c4a4a7c83e8c510742054c4cd806b213638aa0dfc0610b1e0a5c41987030fae06fc2ba92f50c5a3faa0dfc061052e1c0c419853504f206fc4bc863100c62f0c20841bf8e06454431881be84f301842c782970e0620cc3eb882d0a6a36440df89790c5a3e9c13c8381025219842f085a91f1509e6381827901061db43d741bf837e244a14bc29705da01845a1834307060e3c4b6875300ca4adc663438f8bc212ec8fc806308220ba438e43439a520e0c39f917121be0a6c38891f908210bb61768297068635ec1e583e886870a5c694924085db0a5c030858f0e120dd43eb8cb510520d0c1c1838f05e20b8c17682e904fa1c7410a84bb0ea50e3e208863102b23d2c4dd92e28707410c407841122e218c48494343852e01842c78cb50e120dd43eb8829119a0d0c9208d9100d2178429784bb2126455c8f8860b1aee13ac66784a30eaa11dc1c78b1523762c6c58686770db6347a1a1c7090b1e0dd43eb88290a722c849208d9100d2178484991570c1619a48da8d6f15050a5e030829706860e0c2cb838b1686126a1a1c3430b2f0a5c030859715ae2b641f589d320861c7c77b8153139214924e9c4110c62274c61c49c9875627243ef4c398c62203c8b88f4a8707163c026837f240e10440478668852f0a5c1c1834380c20d0c1f4d19b15b10e0e1c1808b011e0a5c1c5806107d2126c334c58f0e1201348ac837f1f4e19a409a43e9968601821c1c06107060d0c14b8d911aee18b42609205199a30e46b38cfb07d23e6a666c4c100c218b41a1829708fe3f1c4da85b922e2114c4e8871f199a0e3c56c4ccd96262c2c58c8f7f0bc719dc5e28d3287070a5c1c5806116860e0c24dcad7071e45521c1c0610e1201348ac837f07060c64942915d04910d0e2c788290bc61fc41e7907b0a5e2fb214bc0610dfa165c1a1849b01160a5a1a1c0610686126a366c9d514e50d0e14d86cd0686309c04343438986119490691b106851b368238de2893701842cb849a852f023c14d8ccf05de0a5c61386cc852f0a5c6b346cd9c8a119404342978d9a0a5a2cbc5e30b2d126e6c880830c5a130424d85e516aa45c2366c99b199a1b326cbc2310eae091a6c8c631131135ee1d183a102a6056c7fb87129aab0eac683c7ff187e1f7a667c29b117d0fa60a983e8998f0b0c8ff4c61862a0acc15e83a098af0b0c1114c519f1616c2494c92915652f0e17187ae8cbb2ba432e8ab297772af455f8ac715820d5c562450b8a162a7a32cc37d0cb12d5614a8ef70e352d0e4148be88b2f20a42cb87f094b70df40e78593025d28ce18e90068b6729f453f835714f5126e7e38b7523ea126c2d949dd9a5217948b88ef7052a203c4e885ab0f91274e39f92369393265c5dc8e730ff90e3e1c78ad09377203c14a8549074d26e635682c30d4d26264c48159240a33ec042498981160234628474b96262c8454d8b0b229645e43a5498795562acc558902b1551261603380650ea52606177871c92ab277c50e8a55169523ce0268759050225940f6906b0741210e1b38cce8fd70924140461590561fac02f4525a51e0e9a172c7b10f4e) (q (ReplayFast.packedGroup 6 0x7414f4669817a358232fc84f244a3e322b0c75b0ac10e16411891483e307c412142638462098a182c305070a047c32f8c390efa130459a85b70dca054c5b0465f97d248d440590908c731d6431bc1ed049116b60a283948ac308dc7f4455f807a00e45a94537962e12f65178a9889470f8c74d84092076128a24ac6191e9d102674d90c2870b047c1c283051961101e3b48e92870b1efc0844305806a047c147c7bf018509be39d8e8d0d3e1aba0ebc325124d055e6518adc823f047c3b487bb02ae075c2f5906d1b8e2eec411826e83af0a3c0eb87bb023e1da459b8c3121c90a3e0eb811f0eea2eea0ebc7bb023e055c5dd81d7196109be18887a883af047c411924f0ed20c2c20181d70f5e17ac7ae856d092a15a20ebcdc700d60c143d44121886e0484219415d91ca3ed20abc6ed080d047e08f862f17a2160c0ab80b71bfd055e08f862f0bbe16bc25d87bb1da2206c5e88b370b06057482f8157034232a4337415782ae347c889415d823e18bc5e88ed11036177c59b8fc702ae1eec0ae8453231e1efc08f862f1036177c59b84090f763b44147415d9826047a0abc08b0efe33340ae411f8f7609bc238846d070a15843df85ad03ae228408f86370a6e12f404681570b62314c2af89bf0cd2013a25ec01711fa1df425e906c8a6f09bc238846d070a16b42b081d70a6e18de385875283af00742f4916303ad16b63dd826f0ac21efc1c2846d08c616b431b80851b5a203231bc26f070a15842d687bb0d3243922d6c46308da16b434c8471011600d43bf8087231a1d4c16282c31ec60d3c2b285b08b5b1eec2f4874f24923aac94b8b39127a038c1a7834b04160e222b0c38504de11b431b86390cbe036c00b877f0ac241dc6ca80bb0b5a05440358de90e170b141618cde8ac341b42d385611bd1075e06d85e921064924755907703ae38bc59c465f8f7632c4137846308da0e1432f86390c6e11c43dd877f010e46343858753057e0b141618ccd101220447c992971b220d3c0e9843719b9197e40490508a6f197c8d19212870b09bc2388d350f761efc1c28537114300d4450453788a60a3a1c2c5370d320e12434cb0b1dba2a6a34cc69913b90e163dd826f08e21efc2298869070a1024147cb1716122c74390828e901b2034909438590d21eec13784710f7e118c229897513060064842877f070a1c5a4bac03521c921a629b874f17751c2e31c863718a2006229bc7bb04de114c23884630f7e34d46b886390c6e32c43bf8087231a0e1638f828f962e2abc5618b09163a2c448cf8ee084df1eec4ba8cab20da179c2f487bf051e2c94137801f01b60e1408f89b90ac219a429b877d097914de29b84870e1519a606d915315a915862a49068870b00d434c8f6a84df0a3c592897519561efc2f485e720da16e43dd8385023e27744dc85370cd2439443487551392128c2b0826e93932c8c23b8b1716122c7458889bb8e4219dc7de87dc84df26e44da84a70e16021410a8293069a09bc0f948e7961630445894869a0da17ac9388085090e083c14984a3169e3212334c08b0cd2121c6c8870a870b17a43dd803513910a3e4ba8cab051e1efc2f4906d070a228408f89b911ce1eec4ba8cab0f7e0e1443485e9051e228405185b90eaa1df46bd8017031627ac5308aaf163a2c4454086b908f211ec4ce836701f22cb467948e78f7625d465587bf16460e1443485e9051e2284051906d0b724054473818b13d6298458b8aff155e2b0c5848b1d16222a0435c83b10cee1c844ce899f132e0d9c44182cb19863124610854303f626ea473d2dd002d228634c8409002d21a62c588e6870b25d465587bf20da2d0408f89b91956179c4ba83851682277429b87bb0f7e17a483682a10b722c8c68987551af611dc385824b13d6298458b8aaf15862c2458e8b1115021ae41d886770e4226744cf83671a7623dc6a782cb11b6228426788689af72c8c5848b1d16221ae433b8fbc9a271eec65585b90bd225d41478b4113ba43943df85e70a6e41b49388487010a1c2c149820903e608945578b1d15021ae41b380f91a2533ce6618fb496831eec4ba8cab051e17a44e4c69918710e164ba8cab051e1efc2f485e70f76162c1c2811f209227244eec08d09823d824e4c11f0a6e3e9c02689dd162d0e1634c8b41081233ca147c7bf0bce41b4047808b006a1dfc29b811f1fae35ec147801f134e040c24385ab1392128a147c08f011600d46bd811f051e1dfc3dd8669010e463424382c3057e1c2c8f7823b08060e1413e4d7b823e162c2b584a301aa19a42434cab92ea1eec59b8fc70b5e16c425d8cab1a4648ac035815d1af64b2c04287bf1b5b083c1499111238a2b526bdc1591a3f439c920415d811600d40ae4cab995625d63dd8975196231463bf89fc92eb35ec3df8c51252e348c915856d230a130c25d8e9b1a3e01ac73b86390c6e1eec3858d9100fe00644ba901701053646043828f235133360338065140a1d4c26191ac98a31eec6588d7b0ada461425d84c30f7620244088d91199a0364628806a999b15b42b3858b199a0394043817d1b460e1c21a8ad49b471c048474d91902220243bf87bf1af615b48c28d1f1d3612ec26185670b1634d431c86370f761c2c6c88ad501b20c1c6e9806b086e0b148d14d918ace162c2b68ebb199a021c0328b832319) (ReplayFast.packedGroup 6 0x14c466884a708c2010a082c08106f201340988c59020a242405e80e1036e048421783e3023e1904227411f87c610bc0408909038601341bc813101c21bd408f8b37003634aa227c5271f4e12a424f84e3061e01aa1f1c081009a0de409880d31212070c21783e3024206dc07080bd18b201142408641089e149e384848e889f0204484804d06f204c40698105085e070c1f180450902113c00d83071f4e0b84140821519320b9c03584e70e3110be293842f0a4e02040268c5906f204c4070864180c20462293c105009a1bd424184ab0a4e01ac31ec215061a1d62217c08f010224240e18379009a18f43848d6319d210bc88387ea8c7b04840408909036e01341bc813101c202f462c848f95fe2b945798fa10832183442a448b95da105e1ab8af087c7082c4a38018873b18f401a864082430e74040810512120f5409084211b8904860408909009a0de409880d301c204141088f5b038611fc00d830709020f54090881d10561f021cec04d06f2020409880d301c204141088f5b07aa31641ce806b042a43c21cec461095212943838527040e13943f942ef89da1802082c37901ba04060e486aa8103020408080e10ad64a5c274915282030bbc0828709023202040778379009a040409a81b7039e2b9457f8af31f42183465c8c80823300d43e04101820a1c2438080b90e0e0bbc0408379009a02340458101035e070c0d886ab017a03745a08069023211dc245848f090e113c01083e309da0e7469e903d22590e760109057073a2fc42ff43e3835e2d0403481b1011602e436c866d237a13bc38f8b3915fe2ccc14f871d0eaa0f8c20c8ae487c724946938b91133a300c4734119835e2d04384870701de046405a8461094a147429783e2823306bc5a081b10e121c0438380ef0042105c08c84a50a3a0f8e74d84e5237a0f8c57f44198a7210642ab43e395ca2bcc6408cf120110466108802101de0f8c5bd91bd24f60eac08c44178a5e12945bd866c8423082c1ea90f0820b0bbc0408379009a041404681c304223f4420b80211b35105e0408379020a070c35580dd05de01340468fa7035206bc05a841705c212a410a8347089e01ac27383a31c4d04160828040882f02d4230909500d60c3420b42ef81020de402686f5166e2d143fc848305de04160698104968b1bd41bc804d219a020408081af03860214355848101ba12ac25484e31683425485b806a966f08fc1838280965b120c42bc527094d128e8b2846f177d04662518b1c8103020437a81190081128e5a0899d18922bcc6408afe810304641bc80810695046e248806b096a146a040c4a3006a01341bc8b350236162c2c8859507560f541df8b2d03ea2cdc42b83131046316c6688bf3080a020242bcb11162e2b945798b1d16122fe442b8972966f1c1c5888b1715ca2c745618b0915fe1c8459b4b419d9e1f8259bc3250cee3f92596c11906f20d32251c04d06f2046459a8595165a128c1a883d522592cd63808210965b0c4c38384a30eb127ee1bc8c548947086408c859506f2315489687070081106676785bb15e9105e3f58305811e022c1838281010210c2177c379009a1aac25584a90392138c096d095219201aa020c379009a0d2c09682810852358c17787c1009a0de41a5812d0502109c09583071f2231548a9834d04160c4c20b84291ac63f4435582ef00821fe4082801f0946362c5ab40418b2204040d887c1008200d440a90d10eaa11dc58e8ecf06090bbe1bc834b009a04b4140842702560c1c1a6820b22a60bbc3fc810113f60102177c4830ef21b5a096c379069a082c1a583bf22a631540268267025a40c4355859105de1efc11f86d10daa43445968a17082601fc21c85271076129c2758ddc85df0de41a6820b166d04b61bc834d04ce082c1a583d307a20efc8a98f91009a073c0e184190856358c5a0812d168a2cd404782ef0f822d3e01a863d10292cd6050807f0a4e2cd42538517169d2cd61f18b34968b0de41a583d307a20efc05086d1169d2d06026811b168208fc36a807f0a4e12aa5a0c249011e0bbc6d0849f090e007c0824b3786f20d2c1e883bf01420f4c12482ef169d128e1bc8a1706960f441df8f91009a0c4c1838429084e005c6b18fd10d56149c2c884a709462cd62759056965b0de402680411d6a35842138280942f04040e18d6093f7120486849dd906e2b624e4c6e70d4d143628685190ce526ee69180e300ce36f475587d3069526e61b88dda92eb1bf44a1c5892091249e29d8af6922b0f5441587ee91fb20a43f787ed114317dc75548098f6e0ca4193857d092a2ec2317c8fb0ab100562a0801488472b0c7208aae881f3bdc357821b0426415c26f806a851f089436b411f8dd227ea01ac7bb051e18bc4048ad5051e18bc45087bf023e103c01a8047155e4aac2208cc708464392450cca9051d213e6938ca2806b00d461c4809811e1df4404869890371ce450b87a888470a3c31792e3038e331c3df811f212a10dc21a830d05760acc15f842306de44445a280b501ce06d2406c21b0d51202e1948840901313043be828f0c5e2e1491b85b724e24aba3bac6e918bd1d3e3938942881f0a3c317840e8e27070c968428f8f760a3a385d1690e250c1658b8b1116122c8c4dd428f823e0c1414746e5977a23645d285548d33130496e871d13ba))) (q (ReplayFast.packedGroup 6 0x1bf44a48d770636395a012cd210c2e006400b801b11fe00943fd8455135631242bd8a5f16fe1b1252fc64500fe006400d8017008a00fc33b91950dfa127c2ca8a17995e37ca351c7030f7a075203fc0830f761c0c03f801b0032005c01f8a5f142e28fc1b888350fae42d47ad8e070f7a01144f88f370b122cfc6f9898b0d4602442598617195e246c4994a5f8e0a2f3a50bd0b5142e066c70480190036005c4c58045007e27c479b8b3f1be616ec0184a179a9a0d9400c801b002e011401f87bd013608c43818f370b1212a44ba8df308a6252410086dd02163b72507cb651f6927ee37b8c3293e3163c3818e7e930718843ab8d0f0ff52606768893e8f4b38646c1463780ca0a5476d41d58b1a01346b1837f03aa02340458fa70f4a334431b828292df061c303495f8be235aa4a3cae90b9e2c8242ece9f0ff5215e865856a90ab038c7bc45a389d20d3c8b485650c0107467d3808d1bca19ac339818103a115d63de858f0dfa14d441985750f86023c1b88f892166145c2554331906e163c712426986da49fa066ca4d006a29a2005cbdf177a14ec4b987dd0aaa0abc0b784d71906214402d888b121625bc00580cd066209a449c400b801602a468244fd8016029c2d1825909fa12c2401c4eb17951fe661089f08fd716146ff47a39642184457a479f94be24ca397c941133a26ac2cf85a11c2e118238cc5bf15ad1b4e6ea8b208da326ac6618e308c9716fc56546418c2e302431ecba30fb518ee31087da8c7346ec01a84b280c70e9c1d081ab00c517061f583a10a4f47cc55a451b8b8a4822271c9ab189216a2259c5391aad128e56b85c5159105260a49138893b2c848a587fa8923377c72583a2891f18b4294866a891b26744a08c91139e29142df85410b42167c230c7dd0fc213340b39074889f36144d58cbf089e2b0455e898d157d113e8f98ad1159e3454569442f9cba2bda213c7ef0fe21d0c69f44218e463f8a20fc3d715b1104e3f887431a79102610086e10e423082085c31d12ae257c59d885d11c23ed4130810b067906ee2e081ba87c72bf457d8cef16050c3e56f8aed0b762be2182cecf15ea2c042dd8ae6852f1fbc3f683cd1a7909a6792872e844711dc67e40a181422602108c1b10739047e358920281d701341bc8b37023e162c2c880ea823f12ac9038481215d03ae075804d06f22cdc021811f025a01fc0e18211061a1d64160843a8423010c08f804d06f22cdc096807f07fe0a7c04086d50da2102438e412d850209fc1868222823f1efc35880eb1ac6496c026812706f22cdc20981c3035e04ac04280d100d611bc77b89c881d702040268379166e010c20f842105021d6403f9207035e0ffc20285950b22162c095809f107603ac1118123023e3ad4093c48108ca129a091c06b17ce352a075c065042e03ac83084a70da63b6a090cae51f42328a040c04d06f22cdc021831321a61d6403f81c30102019416182b50582085c134843b240e06bc2c5812b01d6418409086d3091a283a090c4a70f3e1c5a040c04d00860c4c1bc90d30eb208f404081c300d6088c08f8eb50902119425381210e2610ec0d78183025504863d189c8823f0de40688a168103019c0348531044611bc3a48297094d010e1bc804d01020c3c08f86f5166e4334090806b02460c4c8698759024e01fc0e1812b01a6010c2408eb4824f14c4596876f09d61eaa091c1050b160c3c090806b0102047c02683790dea2cdc2c8812301a6285c00b84a31ac2120c596840909d6049c140812d077e028438c804d023e1bd41bc8b370246034c50b8779002d04b61bc90b90245049e213834a82470c3c090806b023e0de402686f5219a04142ca8127024612044c1412788c2260a091c11f06f2013437a90cd020a16544c18105009a047c37a858b0b222efc2048d0a8243047c37a863c823f0c3c082858b0b2216541bc804d0082047c090849d0922049c096806b01a6048c80b8211229e2d02093c37918aa0f541bc8123024e0c1c21882f105d23b6a093c0d304223d6c091811907aa0de409383e3011a1e0459c827789721c52093c0d304223d6c09183d506f2006c259812704ee10c41f580d31eb6006c05e83d506f209dc21d881d0c7637b4209851b04ea1d5429c92a70b72155c4928bb910062c7a090c04107aa0c3c082858b0b2a0de40268305061a0c1c03589fb01a6048c1088f5b02421f041f1c81d080a10d2182c04106f231543ac820b06f20134140804107aa041409183050491047e1ea830f020a162c2c8837906261c1c6338c1925323dd42728600808301341bc811f017a2cd408285950b2202042c58d61036e0104383811915fe2c5c5728af3163a2c243908fa10c1a3b346c1412188c2006c23f8856823f0de43258081009a0de408f81b70256034c082859507c611dc090912d061e0de4189870719a2010c3ac80211d69048608f81b7020a162c2c88595006a10bc1898707024110be58e8aff162e2b945798b090e42106460a8d8287c704142c585950b220f8c01a8aff163a36945728af30c1a3112090c12102610f8e2c585910b2a2b9458e8aff237e173c622430f81020de406e81c91ac104c61bc804d0c720a02090c081009a0de40958307060a0d1c3ac404386f20134187804300d5047e082858b0b22165424785950231010e1bc804d0626) (q (ReplayFast.packedGroup 6 0x66c2a5870912322acc4508b0315ee37b42dd8ad91056358c60249198e120dd43858ac71de61ef46b187d7162a2a142c4858f0c72042465a8ded161a19dc1d7449f8b2a0134384910f1ab6007c72a808d090e127a450c8290b1e17720f2c67708b2116c0168cbf0a76302c3ab898d110a48e43fd81e51352240412c859f015e13ec48c4801a09e228451f4251833617fc128881710021c2c2dc8cfd159237b46794cfd833617fc400870b19fa2a82687c3a7074206ac208450b8a163e9a682c7571ed133f64008ac903362004565819b0b72200412885ff102e12cc5668ded19fa24cc4a6857b0c9a03bc0db8d5a99fb24045de831d0716066c2dc880104a217fc40b84b3159a37b43f38bef194e2d6c8c88a0d15b2167c25784cb0e2a1d544a480ff1a0933ce5508cb714e509466b18cfd19e620040cd85ff0e1609445394d05920224e412c84430286226448388490c8e117a128c25115412dae5b58aa699fb20045644cf38f76200456c819b10022b2c3088acc9003066c2ff870b0b7209d41e28c01105613b484c840110022a946f68d63196e29da400c19b0bfe1c2c13a882b0f7a300427683c521320fac200837b0c02060421d831319e614ec4008b0315fa2a9c3ab831d1bda20144d588850cee2e9c57c4801833617fc4158c0109da0f1484c84011bda09d44008107033616e42ff870b1056300427683c521320fac2008cfd13561ffc680cc05156533f629d8d00900309d429d819b0bfe1c2c41587bd180213b41e2909907d610041bd8601030210ec1898cf319fa29fc5378a850eae0c743088801135622145d3867714f533f60cd85ff1056358a679cafb15de2aac58a86110ffe26ac6938d091ac629f2678c61118f533a62f581088c2b3e2c84d817b00d506fe1e281bf180220ac30a8741213131fe2c28c7f0ad23afc66fc0d9010933762b3856908da3aec666d07d0745331e0848ae115de00c42dc81bf21b9210e18e884296eb3f1c5ba8084893b12745894cb99f924102658c29d074d32ae41c92d2995319f47244c99880a100c00b4c8588e2368a63fd05d2151317e77b86a90d4e086c239806a98b7038c62cc5f50ad1314e69e904e98a30b0c10f4c3d8c222e22619cb0d15f218445764c31836204d25b1c3ff074124f63bc877b002d0ba682982e90c7f0ffc00b4121824230c459c412186da18fc1ea836d0696048404390ad1ef518fe62a80d7167104863f38831103a1ef41ea808706da0d2c1a480bd01ce0b0c10581210b6a16c4270863f0a22365403584c3002e052449e412195fe2a040908af316c60052043c087077e022427684e1186603843de87bf230a30f2043c36d06960d2406d820b18a20216042808698a3022427584e11a1502261b68ddb212a4672043c089010e005a61ecb1f15022bcc56186210a8235bc6484c398fba18845c44c3386da0d2c8a9854909d615b2618c0671d5644c2614c7670e6e1eac26d87148a671cdc29987a69833038c2b6429f81160a7c83e83ff086d304e0e785911211304638f872118022c82602c63906862d8c4cc4c0395ca1714579476f8ee21dbc00b4bf3963a126c58f4bf18dc22a6a5f5c2b3062d2fa63d9803d007216025f1c5831d89187e30f90d8979f07b41214bbb8a763f825d1ccad174638125d2d06d252d2dfe0fd80091ea60ce40b78e2096f72b6401a8aca96c341b496142db8ff60b6c3ff4b57918621140a0887496a71c0460e4b4586e220dc3eb4b41a5ea472407091a720b92cfe39d87ed0d4e13a45f14b3594fe358c54b4a5f946a28e46b18a60947f1fc42fcc5f91b8928ae4f48884942f13ac2b347d1811e1042385c7d10e1526ee53c8d6f07c5262e56d8ae31b021d5c4a449818d4a15ba487c2951a7d1c2e1e587f1121e1c2c49fc5e90335243e1e587f110f200746e288ff80ca3d62385c3cb0fde1fc4276887914560ae469f806b0e1606140f78f5691bf0f2c47f47d1904e205c415882907962b3456c87d106ee3af41a5819b159202f456585bb0c2214ec3de8e7318791f4641587d111be2b2a47fd0811f3d1f461e5882b10522b3440b8ad90fa217a461488ff13762ce247fc5e91852089c0718b3891bf20ac4148acd102e2b64539861111be20ac40b8ad9104e30143fd48df9356312400a47d183362b2456585bb0c2214ec46f86490a3a1f4449287d3977223d44de47d18aaa155c22980bd06963e243e887d30959237e29d85bb129a252c4808bb9137921e61e58ba68a031c846c1441389aa1552079cc250ec21404364409b8e76243a012c025052d020e0c6807f94ae1932022c2191a8d00fe18987071aa5005e00b90e4804b2d442094017802e020a011c31f0a82050407980bf138621e446f401b98fe1b2200bc7bb11fe009459f88370032005c00d807f0046011401f90b5127e38cc3eb8df306c60dec1b88d4d147e03e43de809b04623ed425488e511d223ac2298bbd12ce229c5f58c0b1c0a262c4c09194929338143108e3c927f009459f807f0f7a1bf41eb8d7691ff00942c78b3e804b1eec00c8017003601fc01190b50f7a026c3ab8645216a005c00c801b00fe1ef404d8617008a00fc01287fb0db226ac24f8d251892165447f8a16804b42d430b86450d661fec4d58d2511fe32fc01248ff80fe006400d8017008a00fc3d985390a82262c49f8589093e) (ReplayFast.packedGroup 6 0x1ef458781050f762c6c18e8599144a279c415883716322bf430885bf1a9a2c1c37e897515c62d44886891b01fe37dc4a684550c9a01fc6e984189a9b2b4c4158b19106e2bf42df8105020e1ef458787bb16360c7452e8a2513ce19dc6f88a9706ca1b741008c23076e0ee417e895917be236449c85511e5a2dfc6a642fd8dba08c445c88e512c626a412e819d045e03cc17e4df18f7a2c3c33b868315a620ac58c883715fa16fc1be81050f762c6c308831d065e1c242a08fb3127222141f083eb135225047d888f3085226f26f5c23106ca1b7478a487d877e21f482a90a50875041656987bb163618842a08aad0b321ef45878107144a041437e83dd12ea38cc58c8ae31d9e2d4457e891b00fe03fc4a689a908aa10643268dd385b63f52082cad306fa16543dd8b1b0c421ef45878aad020a2c1c33b8c4f163237c47d883bf1d6216646e98ff7217237aa6f8c32507e23eca6f5c3bf074e2d8c0af4dd3975e0d3456080e107c214ec5714b5195fa2b8c74a8dd31265109e4d487fe879b109c1e68b511a7e1fb26f4c58d0bd2089c06f907880ff185c4928bbd1a4e2ee45fb894d02da350416d807e9bbb0c741008e509bab100421a4dd395c62bc458c8afd0b7e297451289e7177a002c20c4c2398460ce20d1c0e10345373e2c4887a841308241414dc986ce29e26dec18305820d1c1ef4d039a061942181c303150936b60868a709b4b1df43bf80169b47052c1d4491992322ba26d0ced71541366e53e8aef15f638ec5554d9180e62a226bdc5f7179535de5c087149ae32bbc29d8ae09adf2bb429d8ade81231c0c0484d6b8a822bda469c8d315d135462a08aca9a9f24cc00a4d4d8a8e21aa048c7350121331e05d8084851f11dc1474927880a10da48acac7063e2aca413c92715d11b966638a7c8cbb1ef418e8aaa856f0dd41a54091904e1fb43f781870f761ef432e84e900d60adc15e87b11aa202449448d750e35024627480910a6a180232ec7bb104e1fb43f78d4f00d2485c2fb85ed0bf613943d3865d122a0b9445087bb0e16209c3f685ed0bee37b448a85270eaa20144d58d2706ea1c2c48a87ed0bf62e042dc86e5017a328c56446e59c4e0d3232ec8270f4e1d5425987bb1bda0eac2dc8d4d1ad6300418986e51e6e1972372d0150f7a35bc5558ae1160a29645108a95157e0d9474283f10dca407a6b7cd6f15522a4c55e836504620fc48998dea9adf405433b88a51272229c4d4880511a61f6c23b8f371f0d35ae0c382e504a20f7a6a7c8270fda1fbc0c383ab00d63aac5e5907b057a1ec429a8d4e9ab718845774d578c422bb2515d01514562b426a7c8270f521d5480a87bb0a4e353c3008ded0b121f5c2b58363125202f440289ab11b60cec5504d4f8f7a209c94480609a9b1bdc4138b3e87970f2c4e283a7016e05dc46f47478df21d1a6a5c30b080610e230ac4ed0c29103e0e785910ce909be39d8e6304de103a6a3c3691a2708c41234c538a2635d2177c7f105de1fba627c82b07aa380c6898dc497ab20a447e8c53058a28fa5b4c0f906d22da4657496b97aa313a3a8c0dd1dc50f7637e875112d60f7468f487983660e722d1c7ed1c7e1fba207c5a30fe5004643c873b209e2e9c0088187081d34d606b80848ea31d444064bcd8c662f32695c0e70695347e1bb90969a2b10d421d82e3062d344e1b88ca0989f1cec5d387ed030e01ac1608e2a97ab1d043f68b8109d2026a5e6c635002d2df62c288330bb926460bc8cfa8ed71dac3b6801692d71bf409148e397021f4627487999c4e1aba3cbcf1b0fb91e5633b867b0471192e53f845781f22e8a20ac08d0fa110365868b15153a0f261b284148357211422b8b4882171ccc6e387350e3e1db4387876b0ece1e5c3cd870d0ed2005c0d581a50792042c2068ad715622c4c58581a507d610ec1b1841515360dec58e4415863a313c4718b6c881b0e9c206843b06e22c72085c7690ece1cd46e387330e1a1db43b58017079206940d5879b0f2e1c3c3aa871f07d6042c5868b150cee10541b1864b081a2b1c192879517aa2a7436e8b7c8f2b2b1c2068b15161a0fac5598fb9153a0dec8b590028c971db43b4876b002e0ffc56c441588761052085c7690ece1cd46e387330e1a1db43b58017079206ac387864b021610561d3840c821706943cd87970eaa1c7c1f583ff08761e5480a810b082a1c7c3cc900315511e661b1871f0f320dec8d747998eaa1c7c4b586dd0f3125ae38f9003150d1e6633b879923be0ec44c8479992d623b45b6410b86c62af454f8ac306f60df47d28a8914e21b74627823102151e563aa871f07d648240d281b3035616e40c491190f32038c182464b834a1e6c3cb875507d62b441ff843b082a192c1b88b108c972afc38f91c6882b2f344cb43c9834a06cc3cb87950eaa1c7c2a491190f320eac1f58d151a3e0f2432584150fae16241828d1287930f241e9840c9a3f2c8457a8b0116162c4c30888050cee26a42a08939064a0c7456283c9156134561d583eb163a45ac3ef4d139fe62c345598b1515ee2ba433b831d1775192e1f58acd15ae192c7f987e5161a2acc58a899d0cee0c742174cfd8e2e144c38d44e18e2e1c7427084c499e715e42be860d143d301675d83a2931b13a42b549198b762bda450c9191566228457487090b123bcc2ee48a18a96)))) (q (q (ReplayFast.packedGroup 6 0x3ed2208c7330e761eec4ba8ad300321c7c20840c38e662b4c399873b00c21eec77b871f003225d406186fd1c8a1ab40f7847f07d626442e0447f8e3e1cec00c84108187462456c8ad723a2149c8b687df018643744cb8757239d0696565853b159105262888d7481af29cc1b48a8a80c31eec06b80610e7a34e400c8ef70e6605240d28ad91596188427191b488232b6456887570ffa26a45ef8ad71596410456441a581c617d42c289811cbd052606b873d00c234e439d896d08fe2b5c00c8ded0e661cfc77b871f02920e8c1d0817b0c06053c38888551cbe021418284b30d4a1f74228899d137611dc6248cf28293018406b873d0e7625b423f8ad70e66006477b871f07d618f414d8711073e10440d781a5029202142ff8e5f01c6165a2ffc73b15ae00646f687331dee1c7c35286a108a211dc4a185ff060a09e40c48ae9017a311231ec0d707d61cf4030873b12da2b5c39980191dee1c7c1d3817b10aa165e13c8ad888ff0a741098d67224e343a174c4b31bda46d44cc40d780c21cf469c896d0e7e3bdc4dc8371176e3fec1a586a501ae180c04283a707461c44174847f08a111ae5908ac516262a6c5419179064a452c6a34241a1ba2b82061ce732411018639d80191dee1ccc38f80610b7215240c2916906961a941b887cd0a4e2b6451180e515ae030c90487571ab5018600c873f1dee1cf439d87330e3e01849108f930d4a30649518cb50966090484a91db04ce20dc6f6830508d61f7414c899d18922662235cb21158a2a6c5b48a8285330c146f684b304f246e47e588d284cf10ec133843484f340d41828c408483149c56c8ad70186182c6ad8ded048214740728757239a26b468687890dbe2a2a072c0f301c9090633887c50cd9030e8dc8d0713560eac6248d1f0b51018665a873b00323bdc399871f06c60ddc1b88f890f9a1f2c3e3852715b2018462d80e515ae030c28e81d08187030c56840e58c962bc2061c757239a26ac4d489ad19862f7c68687a10f12410436f8a8e80c31cec3998ad90a4e1c7c56b9035135626a46618bdf159a2b447f789430f41006677b801901860394120806119d2348c07186a50ad21f341a642418f7a03920f9c3eb086904e64a38b0281cb21e401a80c30032039477b873d0e3e2c7c5618aff21f232444d48bdf1fde2b9469180e30d4a3292061c0c30e76039401a80190e3e2c7c87c870e81d3173c5e340c38f7a00d439d87330032039438f80c316322c6c5608aad2006265c5dc90fd2371030e074801901ca030a074c0350e76039439f871f20da26dc58e8b1f15862c44557875718e2400a06cc0ef1211006607480190231028678882f71b0d006639980e901ca028406c84c10e2204e400c41519b5a29ba00cc019048200d40f98213041a447209cc0d90e7e04e206cc0a10e7e45c407280d902a209e4316869884f313cc00c415181421de4891801881b30a642cb40bb84f20062050c73f01ca3bdc050915b08d602140a880d917a2365405d446b898611ac5b040a181d21cfc8b880e511e602147e384c32292182c050877b0c7a26d434f86d68c7b039401a8477163e2b0c572863d192123ce39f8ef701d21cec072873d0e3e05448b885b10c6200d4305870f01ae02ec08181cb23b6062429383ab163a341c58f470f963a2abc58f870f158516de55b8aa315d2234c2db470f87e216de1d88d0681d31cfc8b880e9003a31fc0cd40e99dee03a43de810901c61faa13cd0850b2d03a677b87bd0212456c3f5873f22e226dc07440e58e7e3bdc0a985b704f2066c836870f22b61fac63f80d901ca32c213cc035163e09e452586310c5a3bdc0a9873f22e2005c2da873d0a4a41f439d860b11e62b5a525c2790c161cf438f88790e1e2bfc5728fef132e2ee401a8b1f0ffe0fac9288ad493db350c292801691e71c7c38883a9074e0fac6aa470f84f23bdc0a9873f0e1d21e639d8b1c8e1f41b42da8d430e2221e41d442799dee054c13c8cb1030e16c213ccef702a62f4c39f873b16ea23cc0428549030a09e22dbcef702a61cfc52587110b6e1cfc525870f1dee054c39e896d0a4a00d4281801713da350c28a8b97194245a45e783710d421b5c3e04a4b949649a24f6c03513da1cf420a924091e72dd426085b702f6056c0358b3d0109237e0c28d3f0bd2036c15a88de88671ecc3ee854d0d290b8e27684350866060415f806a85c31194042426785c642920ecc0df0bd615a2096cdb1135504162df8cf081e72b4c0828af10f7a04247fa837d12ea2c1c1e88aad161e19dc2a58595020e297451289e7063a03cc5ef88d912722d4454b8b3506621c244158afd163236fc2a1854511aa336c09685d310d504b60268aad020e28944f388891092033c0ec833f025a0b848a78d2904ce23ca66dc1f503f61d64424830d243221aa5a8c31d0cee0d9436e8cda81e72b4c0828af10f7a04241e88aad063a03ca1e8c37d174a03841e8834a81e726a4569837d0f7a0414578810912ea2c1c01a8b1b161e041c52e8a25065e03cc54b8331009a1c2457e90fd206a326c8dc83eb0eaa1ad46678249025903ce4d4896311ca22e411883650dba37ac11780f3033a3732082cad306fa16543de8b0f020e2894082831d0f762c6c5a88b35188e1f5c1b28b070db219dc10085410f7224e46ee88e120e20bf25a8cad3020e) (q (ReplayFast.packedGroup 6 0xd941b48a6e8f9b20cc2c287d68f9740cc0e8400b8b8a002a0d1c37303451f1e13692e88f8b162474b47ad863a08045a882fc8f1f20e4189878e8f4341747bb478f8a6a40e23bbd05d17391d8629a8f6e8e6314b441187ac8c1302248a981850c111cbe23f8725998a30da387c76f0f551afe2c88f728d4b18ac7ed469f979a2052301c1c7124d1086641842104061a722bacc250ec21e3a27ec02f158507ae14681ea87071a3479541ed83da0872017c7bd005d05463148bf4805f00bc1c18ab702122ae437e81510b8a16ec5628abb10522cfa0a8c1511569134636f8b6d0f6a33220a8c4fd09a21e0c01786fd0706042455b85750b1e263c3dd8b4506622b140a88ac68aeb0e0c55b84fd14e22aec268810915722afc3dd8ac71bda3bfc68244fd805e1bf455a8e3309fa2aea268c38302122ae455b89cb1482282c56080910c062b142e284d1020e1eec79b8ac71b0a002c4d444d187062adc53885751576042455c8091158a180c55f8a41141644dc4998c49177a2f7c26891a08aeb0e0c0848ab9156e024456285c5005e1bf42c788330f761f5c5638031153e0dd42ba462f83ea27ea2cdc58d1ff10e0e4ba802f8f76166c017869f15761614317859b0d3e2aec0178585157e2b1c55e8a89156a20cc38187d706c614d411886dd1396290479b8383168a459c23b8a9f202a3d547da469f957a166c017869f15121a940178ac70b361a7c54485890c2e02445628783157e2af4505899d1356361474b836306e22a7c80a913516a2235417e46a5957e2b1c6618c49197e08bc3528f3715691a9611889cb148229c48b383690d4720241ae469f8b1218be43d8ab48c3b20a42f985850ace1fc440187ec8b372afc7d88ac5005e422455a45058c2216ec29d86db1a0a26ac69381e50aa900be55f810915721eec563869f157a2adc538802f0b3614143518ab48a0b3ec42828ac48b372afc29d86771482282c54f90150c3a032444288830f7217142e389ab124a235c5628843012218bc8dc80f10b3623e2351c3711e9118763528a9e805f2aec2dd8611157e14ec33b89cb1482282c3518dbb0e620b6c8dc8877012200bc562894f133a05b430e872f0d4b405407d46a38c2216ec29d89ab135226bc017890113c2254444c8259193a17fc0a1469f82121eec55b8abf0d3e2ad2350c60d0b8a27e4280469f957214ec5638abd0cee3cdc5608fb10db61d5c562882b189e358c80a8bd7151113f679b8abf158225d455b810923422ae41be87570c221fec4d589a9188e349c5ef8901105613f456246998b1a07641bf8de91cae089c59c8dbd07be09b415e8cec8c971ed435f835c8b6f07ec2db86468c7b060c59c450587ae2ad2167c505059e21ca27ec9cb0a7616ec2ab87e102de15543ee84d714820abc6418c77112a167c21f80798a7616842cf84fd028601e4258461d8b8a14ec19789cb14821f843ee872b20ea05bc0b38557124a23d412c86038f76188456341bd851a21fa0c8c191037917fe30e8fc280172ef4005892c8beb0c8c062833c8b6f1ecc3db855083573a9434b869503f606aa0ccc199033e44ea2cbd0031dea486a119d2390465113e3fb844e8383185c0e0448d8c2e12322b0c6db18d9075679b81d48833152c20c451b8f6a3b5227bc0ed0d45128e01a920c893b00d4675447f864a3be2235c6db0e49057e36d856081b71ddc38a408581b602120a7c14f010905560aa808481a3034404240d581aa0212069c0d30109056e0ad8084816f02dc04240a38146021200fc01f02bd007600e815e88172a3c2e28a8c85d3128c56541a581be17d4626418f80323bdc0b0873b0e661c7c03080a5034a063c3dd82e906622b5a174c6ff05d203cc7198ad915a21d5c56584a30c4231ea174c33115422b2456c8a731596128c01842e195d2262c570418f831e1eec1828683107a102c3ee899d132e31245dc8d6305d1063e18286830f7637b420587dd031e09d42db418f9bda265c5dc83e3134225444ce8c491a4e0c142598ca70af611ac170843d09aa063c22f81bd1146242a205cded060a27bc5168ab115ce2c04205849c88d737b4182810708fe1f744cb8bb908d62b8c5748cef15c111fe7bf8b59093911ae6f6899d1e0a0b8213cc7a309390696052817f8dfe250a0bac17f02ea32c2061c0f314fd029639d80190f760184399871f034a030c4ba847f0e3e1ccc00c80610e761eec05281a5018609e437e88371c661f0c1b1897501ca11ac18e84f7151e365c57744f7995a26ac4d48cc317be41043ce447f962a2acc57b8a9d15d2171418e83650fba39845b6446b954a3aa428d8aa281872c845588b131536452c06142e1932e26845dc89510c9a0f8a14ccd9b15c106964ba83eb014a1eec03080190e761ccc38f86fd05c206947199173053245020d2c061014a0fac37e82e112ea1eec00c873b0e661c7c235858f034911ae37e897507d602943dd806100321cec399871f05c2234c0d288370fae24a48bc8151a02a478c0a88a9f157210462e28030834b06948b942e19dee1cf483e8d67074639140a782e0834b0a6423540c3863a0d9468940a58e661eec39d806100321c7c4ba80c308a62b4c2088ad715422b64568875715962b2450689cf1516069425190410dbe0fdc18e823106ca31ec7f088f7133a19fc33e84f71a4e330c422855b014a) (ReplayFast.packedGroup 6 0x30ec75e43d192f226721a9cb15153a08c40308b03161a2c5433b842f1e6e313c5908b1b08962e4454e86dd0d8e3fa43ad8b030cee2c8479b8b1b0e420f446218a6913e611d41a9880887a33f944418ae907a235aa23acb0314d227cc59d8a09188619dc23a849501fa2ec4193888288971c8458a8957132e3b846c1845315ee2c94084442f86e22c3458a8677153a1b740308b0314d227cc542836901f208c421785891d2e2c6c6278b2108961c8423a895717f23b840fa84530692159c2f3909488eb2e4459d8c4302be1a8a225cb0315ee37b442d8500885f03e45818371162a2ba431c81091232346c6f68ffd177a24e41d792fd077e00ba20fd08915b109f6070827c871f08c41b2820116a235ca1c0cd3507350b9667a8ab283a303542b4401190520042030c9dd0f7a2c5454e82e5161a1b7433b80610e062c6c0e88ab304622004590872115b20dc414b802f064a0e040848ae9104e2bdc21785c5110626743f1895707563f9c5fc438196822a1419688e512b224e434a8d6b08a64ba214bc58f06e22edc82a83bf10fa3fdc1cd83a716c6073c0738f6d002e177c24741d195b2018438183d716360b9458687bd162a2a745908f07052d01863de8b150b1e01845a28e3303a22aca172c58f0dfa277432b893500c10746542804f153a1acc0e8838b004a0a5c381883316fa27c432b8ae908ee2e54586429796420cbc8aa89dd0cad07460e8841f1641074656c802f153a0cbc0e88296856738cc1be81cf087210d486d82bd00d6061c0c1867509423aca14bc36504620cbc48a802f065a239446c865714022c320e8c83700e504a638b871b0a261312030c1110b1e1eec3eb806102520a5c47e844a82531ef408887bb025204244ba83e883973a2c0e2cdd10f0104a63dd8ad902222b4c08887bd1ce62b2c56b858f0f7a018409485290a5e1f5c1b181c515420ddc7c481cb06ee18842718f68839704442c7897518b616cc03586211ed2150407c89ab11a631241928581005e11dc2548d7513a107163dd81110b1e1ef403087d706c607144ba919a838b0cbc3108f691356330c65f919b05d22a2c56886a908d213444cd83ab0b81018608880610b1e1f5c97a87bb0f7a24a4052919b004a0b920d9c6cd02110186094852f0b1e04443dd80610f7a0e0493280a507d1018602781290a52163c08887bd070201842548487014a00842a487bb11fe31441a78f9d0be60fa2030c7bd0a9214bc0d98061147e11d4416908683671524010846508c623fc6288f9d069d04a62c781d10f7a044407992f502521eec0d98ad7031e228c1c5919b21fd06ce2c787d7038a19ac33a838f0365071609485490bf104a62c787d7038a04a43358673030201ac1c784ab024a143c28b89a68253163c3eb81cb009e3e2409486750f7a04442c787d70f760acc14b844b92520b968e5802e856704443dd858f05661444286871485672b5c2dc860b0fae24a48da89a917be474c3f083ab1f1e140c00b41cb8b1e06ca0e2c58f0fae04443dd81c5095a013c7c481290cea17dc26f87bd114624a40348f9b233608744ae41c580ce163c3eb84e921aa19ac5f6812903673794092c58f0f7a3e9a088c703106614d40d9811100d213ac1724111836604944a3858f0e0620cc3eb8535056619843358129038a072c6f289f1002e112c088874908e90ace0d981250b1e1c0c419894725ea14d404887bb0f7a04244b7860700ca072c17286730e6611d41598021146e023c6b4841518c10ace30584b30c86022c28190b315b21d5415941b39e9a20cc29a858f0e061f5c4a38eb9025219cc28a860b0cea049497a87bb0f7a04246c589290966190c010808b036606b472290b30eaa0acc3d887371f150ace2938a2b256104964a3858f0e0620cc3eb8535056615ac0928eb8856720cc38187bd128e163c3eb85350f76118c236896b13e2049409487eb214619cc159879b811e022c32142b3a166143426291f70f360acc38d496b9cfa023c28b90b2928f14d441987030b1e074602787bd03a11ec629a8833022231843d84943863a220a49acb4515651e7e3cf87da924f24946218e048f0b185c631864d0f0a3c144ce8fee91f3030c5788afd1b3e005224cc0bd09311c6638c8aca91ef452c589480f876228ca1a6c7670e2d0ade69a8cc6852327b40ac8b7684fb0d3410d89a5069509b6306861716f504760678009023908961368225135509b601a8ad90212249c8db4225806a2b640848ad11986312411292e9159a185c47c8b2520da29cc07c8dd9195e09b41ba8709042a203c1a48ab5057a35f4816426d9516035c1188a08844b3494568803515b2042422982250b7215942ef85e9159a2b5c30b8471159e466c49389a917be1f841d582b7069e2a2c0fa8edc844b2b44084917f126a330c01a8ad914e603e4236858908c601ac2b480850522083c55a88f708fe40b41a48f9301ae089415e826d04f924d607185eb1cd50a4601a893512da0a440a98cb0926b13ac877429192da01ac7639107052229cc54580d70b8203e490848f98b12159a1edd24107b623e2493cd850ffe1ad41f5924111f312ec39b85e70b6a27d40ad48f786c60ddc23f8a7291e716fc49a402590520092469d1b51356330c1ae91e715a1228e01791cb15b10c063ad830090f30eac1d883a1005d0046008896a9007))) (q (ReplayFast.packedGroup 6 0x279c5da85d510de2144464889b1a8a0fc41b3921b1732270c32bcecb0c3301dc0a2450b85c2142c304c97515f1142e3de82e112ea2f7c1d887f70fc217545da811711e22c144ef8b071fba097c781889511820ec41c591b31a8a0fc44d58cd92436330c8168235046e0a2a170c19b0f7a045c46c8bdf0c120b8456d8aed15de2b2c2858619101e29da30cc9d715b638cc37b84b318e62bc2285c7d9060a33d2170c60911b22f7c1d8832f071618645648adf05c21bdc7728add1c6629d41b3850a85c31fdc3ec87e122da0c1437f8e3305c118665ef83b112e518265ef83b10c122b844b98aee8c130c7c33b84b31271045e08b8a448a1718bc5cc41178a1629245308093012a236430c86091732373c51c820114aa1bdc2cd8a350cea03e408b847e8c33186405e8a5d0a16292453088d917be0ec480187e10e3e1c842dc8a550cae2e640fa86a90dfe043433ac7bb14d1195e1b38a350b1a15a230cca6100e201bc036805500a2014c46c8bdf07620c7c19d833f03ea182452e836514721ef43dd8a5314d20d5c52a90030dfe33da304cf3706ce28d22ffc6ef1f45142e5ef8cf50a961714526819b14c113ce7198a4480f71a2c03d447d88e2160c2b54443906217f2167c06900ca181a165c4430b3e1f6c2658a4309f6117c6fa847c8583218443188951692133426b8f0f0ab5085e01a85ff00c2066c10b87bd0b1a177c8368ad9061a2b6403082a18e120134098808f0a15085e01a85ff1636085c586819b0bd22c8439085df160641b415085e700c2092c2dc89f3146216640668a850f7a2c5436d8ad906f60c3407c87090c122acc18e83670cae253c4be899d0fca0b0427983ab052a494416783a707d614842d5841b1692281447488d10eaa0b2c17d878a859f19243c487930c321d6c16790c68caf34946618d7f17f117fe0cd80350bf301842c485f790f62b622e0c1171f69085e00c80350b821d3410b906d03362c7a2e0c061163d144e0ac8b728947130c68584a289e70ee42ea87e4843b3e6c10e44e387fa0bac25d9250893313cc1ce85ae82331b9c08c44199486167a195c67b0656220a20bc85110d6226c424843f1e1d0d4e36987e116410b962ef81590c6216c2160c2e5158d08be160818300d502a63de80a883ff26ac624812f9d3a16a2054c0a9014a466c03040a9814a018405488370f7a14340848c4f09660a5c466802f025e055e6ab8d5b0c42105c57a412f864a01841f8812f02ae2c2c58988f716cd055e19286d919220f844d589a91a4a312465f8bdf120230ac5f4815714aa2bb4582865f0b8a16843ab8d6d19520504420415786ae1c8486e87dc825f03cc1a940a986e20294030812f0db21bc40848c4f119a31741828157015207fc51289e714ba2a5c58380c315e22c3c92b853b0cee496465e894d12c626a42ff81bb045e186c5a541ff82120cbc0ff8a5515da2c145498a1d13be35bc3ab849b0ff60eac4d589a9135a0e6c6938cbf17be240468680bd04561d3c2d0859f1bc2156c230843f027507fe08483570e4235c454a8aef13c6296451081e58fba1e5c4cb88f50b421c843ee89971772267469387fb0ffe0b6c3ae81971652245c0f284cb08b212c20f2c9130ab6029c75240a993de2a6c5858b1915ea2c4c47b82790a7619dc4d589a9135a34946938cbf110a07944808d0d10d2239c115855b0b42167c73a81ff088a13ec054902482af317461984e30c221e8c1ab8aee825f0dc40528061189e1ef408488cd096637b420c8303018616543eb8157017a0e6c1df842b23722d7c09741579bda14240ab8cee883337b462e8061195e24cc6248bbd135610648dc86b50931055e18284b313522f7c4d58d270aae055c5738adb0a022b7a286c58f1689138e578861115f90e060618ae308222bc2052c19b01ae138c37e83711f2a1ef405286a90d4e086c2378465212a0e0403544e38f7a1bf4254c0a50951134661f904081af035c26844158f7a063a06bc7bd014a1bf435486a70436084c289846f00d6119420a80d712da053c1d140d789c6035c030850d005d144e0848d7523e114362938a8b15a239cc71a44e38dfa13443de80a502121aa4353846f08ca34e40948e27013e023c6ba44d18f7a1bf4052810909531aa4353899b08de11940944487994e114c32491470fb511d64d78951135631246938ca717de2e3421e8b5b0d7637da206cb6b15b90d4e54b8b6914fd044e746873b1c4e1a9c6ba846f08ca023c04f812880c3044c37e80611de62cfa030c1130dfa0d4c35486a708ca11bc4ba80611336066c0944061822625d40cd8061022625d457486fd06a61a9c232846f0d52086c03582131a6a2c8409c8453104e1554693899d0fc20eac1cd8ad886a7044c3de80a482272b64089835321122c821a9c3531566044c2c4840d16361ef458a8a9d161a08043908bf916e2267c80190fe881b1c0c41a85dc82271ef40308b0d153a0d4c5598113164245cc56c809116361ef41a98ab3161a06fc60883eb0819044e581810915ee2c5410083d102262c6a1e8c3d10a01044e51889f314d22c5436e8ae91606042448c8ad9104e2bdc33b82011e6e2a141b58d31019234243ea8ded06463114492892b125e349c22d845902da11ec5c88c4316e222f4449811303f1112e3508af686a71ef41a98ad8885f0ddc0848ba501c2) (q (ReplayFast.packedGroup 6 0x78458f802b85462b541028033015600ac08b88f117be0ec480187e1055a136405883f1243607742de8bdf20060ec43f084d901560ab4015811710d60a8c514831f00f60af403b893881630a8c1028b1711e223641d887d9063e0cbc1c581610baa05a44ca8aff07260d8c41c81cf07d60b1a03bc0ab17be400c15683b10fc2136408b802b10de2324428889b11e20c7c43a80b1028a01dc0cb82d4806708141518b1717be0a8c019900307621f8426c80ab0056078408b831f1502379c57f85991b7e033c03d8939015600ac5ef900307621f8426c82ad022e214444d82a311e20cbc1c58d450162051466c81990d41033e197824b00e500ce05582050546045c1d8831f019e05c45408bdf03ea080458488d918f20dac4e18db7006633dc3f185c915e61ccc3a6403384022c240fe8a290c8a00ac0fa8bdf00660a942ed824d0fc50a966548e79162105c61518a8106ce2f7c1d8831f05462364540833b01922b940b887e30b7202f482f41719532047638f878e819f0a8c06787071531033e15180ab04021be458440ab91b20c7c1d8833f0052081408b8bdf20061f8426c817101561a0c126831f11e22f7c77681e105460fc458f40ab91b20c7c1d8833f17be1f840b8802910be04742a780ab054a0d9c06742a597be0ec43f0900309b2078408b88f1063e221c445889510a223541528eed161a0e541fa859d0289047646c831f07620cfc5ef87e102e2400c26c80290546045c49c811d017e28a45848f2524f9047618f88d907620cfc1518b0917be0ec43f0817120061364014811711e20c7c46a864710a221bc44d888b1192047443a85c506a508161c5832f17be0a8c0f0878320061c7c390820516122d4c88e420597be045c15189eb03c21e0c572865f118222546698b1f05c20ec43f0900311e2236418f8057040a0cfc2a780c506a624e41f98392840b00ac5ef90030e420ec43f084d904be045c478831f10a221bc03d889b115a232449c820505a602c40ee916e86a72f7c66983b10fc2400c478831f0a9e031449c8145032e0d4a1f9c3f307ea19542d64353a43630bc30c865485c32f7c1d882a31e3a1f8215ecbdf07621f842e5900309b2045c478831f05c20af216acecb24350b4e1d8831f07263d941698eca857b01ec49c41e185462b541518353104a23c45ef83b10fb20e2c0f0836715020af42018441179a1df416a871f0fc616e479942bd86c6209419781cf087210d415e83e7030e11f45e68f3088fb0c1c1b28a9883c30a8c3df8b1111b22e6401a82a315e6150418f893903c2177458b89eb1452045c48088f117be0ec4654847d0fc60ab43938b5702760e4c30f85a088fb0a8c01a8af30a820c7c49c8677161223641d8833b017a0d4c23e8c028bbb2f7c801871f0bba0a8c56a45f9945227ac59545dd86a62084478876905aa1d8434f450b9aea1c521a9c03505462f7c1d88de70fc10b862ce854703ba3d9216ac3eb19aa486a151c7bb054501ee15688ab00f50a8e15181d185aa07445ef83b10f762bdc4b98ae885ab1ef401a810905470a8c0e88b0d17be17e41388b1a8547074446c82a305aa1ef401a81090b1a2a141d8818f0e9a07d41b3885e85ab0ec40e882a30f762f7c5de87d915ee0d4c2c2859315d217141a1408b886e0c5c79f808f01162d3a151c1d111b22f7c1d887d9063e1eec03086ff0bba400c3f0871f0b721aa40fa833f017a2b642b488370271074646c8bdf07620c7c170850b0b0a276428581d1106e0b84151858511e22f7c19783630fae25d41f883672436030c1428a13200616e438f871b0e2e4b9c3e38c5283a30a8c170850b0b0a23645ef83b1065e2b4c80187e10e421c7c2dc8acf1d7e0b5408686ff0d52368410681d085ab0cbc5cc81f50d521bfc8e542a385c2142c2c288d907620c7c41982a305aa2b3c37b87d706c62e6419d81f5017a1a8a16ac50b05c21ef41518ad111b20ec418f867712720b54545836514010b562c2832f01da368419d8541017a37fc56542a38a160b843de8585022e23c446c83b1063e21ec79b862f17320cec0fa80bd1bfe0a8c50086a315da195c50e8d4507e20b5490d46a38b0a1bdc62c8b868caf32a44fd8b0485ab23642c2887b1e6e18bc19d80a702ca07dc05e81f517562f7c01988490b9223143f1871f1d960b4416a8359198626ac4028e290b0a37fc6ab42a391b20ec418f862f06762e645d5811711e22f7c5368a03152a2a3c6a283f1017e32a490d82a303ba04ec42085c911521f8c39582048c5f0cbc4018ed88a170b8446c83b10a1618bc566865715f21a2c42f836515221c142cd8dc88d1708046e78a908caf25d4170462f8a16195c317850b0cae0ec446c831f067e00a43418bdf0fc2400c26c8dbf0f06045c478868a8caf2f7c1d887e1200613646df850b0f06045c478831f0cae277c345c24d07e23bb232bcbdf20060ec43f084d91b7e2ed428582e1022e235432b89d7159621bc42888c911161a2c1008dcf151d1a2e2a588f111b20ec418f885f067e0d9c08e465797be0ec43f085b905c2236418f86571bae0cfa32bcbdf20060ec43f085b911aa13646df8bb5022e23c418f802b03f61a2c43788511192226c43a81370b62182c1f883e1243602c432b46a186ce1b44648450b822e23c446c8bdf0762400c3f084d90a1609c446a8afd0186) (ReplayFast.packedGroup 6 0x1d5c512812d143220cc885412d80a216fc6c187e10b3e168415784cd02ce0932066ca29019a02445128037142a150401c803d1052205c5188ded025a3412066c037142a150404a803b007200f459f8a1d0cee346a01bca29006a28c404a86b3021203342c285df006e28940cc8a2d06ae05120ccc1090b0a20a40d941459d8a287201bc0371c66283201bc1090f9a0d8c3f580bd007600dc01c803d13fe323408a87b71262223209cc8330212177c3f585850a6a1984247817d05da2fb2066c6b3021200d451880951432185c066893b189223b44d58cef144a04e44ff8c0907d600d4518803b007200f46cc902d140e0f6c01741398b1a3fe450640cd806a28c450c8617007200f42bf40958d6600ec01c803d0db228a404a8a1d0cee303c4b1896912b2229c2af8a11019a285401a831b14624ba450c86170afd0336514803d00761b6404a8a1d181e25a445380390a82160404cc6210f76018204ac6fd1451024e36c86a7164501be14e829502aa052c25c806a808f1cd4048882f17362abc3f78bcb105e1cd404885311f062c240378b11008e2a643838f7480df1d9c04940478122026458f83c515861e0c633806f105e17f4572853b063e025410086dd008e220c60f4099979620bc39a87691aed011e04a882f0bfa0f1404886b315ca27ac3c1804700de014411886210a761b7418e836504023774452893911062f2445388cb1172239446b89d51bd609748078339067a0124154816f0aa60b0204bc7071f45024e4178092812b20bc0488c750cee2c44049c6ed0e6a3e8c0a2407196b603f4493406f95e20244579406d923a12c202ac42905020a0c11e906a80a7259462b87168097175c6fd402780a2009c778804a80a3014c028805500da01bc0388a610272294c0cc8a65012a293406681090126161476882230549024e5308139012a293408480cd00da01bc029807100a201545298093147229440f0915f12962ee464d875714ba373c5224095812e025404c854103360ae2111ca6101260af451c419b855a291204bc13914c2024c51c8a350336042452682c714d2088c52880ed14ba025c36c84f28447298409c8a350336042452682c714d21884524819914ca024c51c80992012253c6938c490e12165402689c104461f6a163c7bb14c1066e530819b0ce90af643d8a44833729842c6809314720664532806d00de014c038805100aa04e45298a4510f6066c52e419994c206645308675057a29840488a5d00da01bc029807100a2015409c8a53012e1b6436d85892092295204bc06d00de014c038805100aa04e452980970132260a15eca61012629144158a5f14c2291409c81090966025404c82ad057329440f08d02855b2984049833114710a964aa835714b9098e2f88446842f1c1c29a8d1d179a00fc3c783130ee6005c0e386030a9219c2104c313041108560268379039e304c09a81b1035e1ddc186871284130de4668405f878a017c30a87ee840b1c0482441fd829e01aa0b1c37902c5078630686170199077e37d8c1a83bb038480282152145024e0498a60833329348268a44812719d40498a650122092c3fb819914aa07664ba80a4833301b4037805300e2014402a813914a6024c532809114ba1d5c36f8f1312fa32fc665409380da01bc029807100a2015409c8a5304961f640cc8a5d012628f43dd8a690152066e1ab897514a9024e0cc8a5d00da01bc029807100a2015409c8a530dbe025c04c809312fa1e443ab86748127066452e806d00de014c038805100aa04e452986df1176024a0ccca450332066c51e409380da01bc029807100a2015409c8a53012e024c1b28262833701b4037805300e2014402a813914a6024c04a8f37146a0d9407c82310b81066609c8a4506e2025404c87030a1a3cdc74b87bb14a228d42c48a690c2e04242598d0282ff118c2b341718e660d32089ce8d0226256c91441458ece1cd438b87150f521e9c40d82df09b60c545e58cb282731ef453041199ed2285208bc2cd05f503a6329864c803300641d382b91705033e0308b1e8163006408c8c1c8157160c5ff407782a60a42030c06100ee0cc456c407b91621e5203bc7bd00f6018403b817f161901de03d841f01562c6c58a86db0cee01ec2a58b0313e628c4590872100ee2bdc3698d6b1bda0f443cb8fe11a7610fc4a981df1016240a03bc0ab16362c843908b150db619dc03d807700c2085c2b3856908a61a544ab8b711676267c231846d019e07646b180b100d60c3441e40cf80c201ec03b856708da2b640448ab30836400c1f58cdd158d02c6384837f03b2013406a820900d501ee3de8b1500c201ec1bf8b0300ee066c48c8af715d202ac58d8a3114d202c43eb804d11422c8441e80431566033c58686770db614041e88d3b133a451442740cf831e246c353893308de3cf495c8d8c80f71ef45428061033637b4581891901562c6c4508b2100f62c340c788131a0102c63848060815701842fb80778b122b6403088a116421654542863915d22c0c03b8b0d01562acc07489250f7a18e458a8677128502ae030837b114204e4542863915d22c0c3de8b15021219dc57b8ded002a0ebc4998ac7177a24e41df92fc80f72ba4084844a80ef01844508b2100ee32d455940778fb216242ca81390c720d0c492819b188637b44cc40338546))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2458583fb0b66073c01b865887f703e41b4864a87e702ac3de87bb00c2006430e8157106e16145878b13160a2bbc3908541029228143aa912118f6088c2dc91770acd052625787970b72159c0a4917687d318743dd80610f7a0fa454b8a9b152a0d5c4ba8a9287d3161441b8e2482bb2d440ae405180a217e2001c00300a2105a1edc00308e9002e001805100150f4602884208793000c3d643018006014418041ab80a2000c0d542fd80060bf203fc00300fd0ef60288b7e8777000c028885c872b000c0288f2087270144230439180a215821b5c0510cbd0d4e02883bc869b000c64a423380a208ca1a1c0031bdd0c6e0288c72862b0144001914485e3014400192be85cb01441dd42e180a2000c647413b8006014409d42df80063c9216ac0510006386a169c05120e90b360289072858f000c02884fe8583000c2a342bd8006014447d41f980a2000c0fc42b98006146a157c05117610ab6001805107f50aa60018e52854b000c75242a380a2000c5c742a180060144775429180a2176a136c00300a2383212ec00314ad09360018c92847b000c70b400f8006003a117c0031095089e0018844844b000c42441e5800621020eac00300a22ca20e5c00300a221da0e2c051000621ca0ccc00300a2214a09cc00300a221b203ec00300a201f2086c05110a1042e028886e80b7014402d410980a221aa076c051169101ce0288c8280c7000c6fb40198f7a018c0cc87bb00c201cc07680190662466a00cc0ed00c601cc3de81e522ae04242c292e90fd606643dd801918b6042c4fa849d010a12ec035820f0395042e3dd87bd09d601ac16282c306920dc41f4401981da018c03987bd03ca455c08492e90fd606643dd8061130e043401782e5002e0a6c875810b09d601ac1628019247e2d341788a0482171ef40f2915702120b9400b829b00e61fac0cc87bb13ea12748218f8f09c61c5c25d8491045e071405b40ed8f7a25d408440738f7a01cc0768705027101ce0f987bd02124ba40f291571cfa013c4f840638f7a0974031826d0449018e028825d0f7a04242c482ad12ea1eec030806300e602442f48227047a405429391850d3240d42608da11d7626ac2d888db1986182c1ce835b06b22b44227818b19ae1b0a039c25d0f7a04244ba87bb00c2466c02887bd0f7604244ba825d00c62a8418e870900c207546d08acf159a273c5688a7304da19dc07c86a101ee00bc15287550ed6326c0c589ab19863124442835d1a224b5a031c25d0f7a04244ba87bb00c209342f4919b0f7a0424126906d0f7617a4039802f052a16e412e80610592042c3aa876b00c6169c1d5898907d63fcc56b424d84ba1ef40848589055a25d43dd80610522466c11e8527206a2a843dd87bd13522b445678b511b2108f63de8109049a08f2148c7bd021216242b4825d0f760244039802f054a1dac0ac9129092109763de81090b120ab44ba87bb209a0aa41508073005e41f4151856904ba0a4475d87030b350a8e3de81090b120ab4154904d12ea1eec1508073005e41f4289923f07fa005c26083eb00c216e4674906d25b64b744e889870eaa1c7c9048b1316160f2454d42a1855241343de81090b120ab44ba87bb00c2373c7a28c5d0c2e0a8c836830d05420c0c07c86a1005e41f4289923f07d60ff440f801719864b744d58f3885471eec030904d0f7a04244ba8dcf18ba185c2c482a91e8a1c242b3856904ba461401791b909820fc44d589a9137e330c151804d1b650aa63de81090b120ab404482a8855b179c5fe42a98f76018482687bd021225d42c483711d2e317430b842f06060ab401782a90e962c2c5f88b1885531eec03087bd055226ac661847f06d22a545498357152d0ab63de81090b120dc474b904d12ea0efc5db825d07363fdc8368565074e0b0c10784a302b50aa63dd80610c2e1ef481a91b919360fac5db87551fee22fa136c26d15990a963de8109184e0b244fe90e302a60a440c18e6a84bb1ef408487bb04ba01a425d90592126127424c8c650a2a13ac5c2856d165e02da12ec7bb0f7a49441fe83ff002e4b342609182849b0f3c49f8076847b2f0c035410b8e361c746e3810b1b461daa0f9c0ed1e6e04420bec8350e060dc43dd80610e8e293c7e5909500d61ffc1cd817d03e5088e28c864283cb177c08441e1877e2d8a0d9c5410c422da20cdc325158505167618b1482332c7c5618b11161219dc1f040cd9046352a04cc2df17d502561df8dd481070f54758907880eb000c16d816d010500f61c8839702ce336201dc0bd18a900e602880030b8a14ec39081e4806f12843394007839e1afa001c0031451001674186728007000c3de8a20800728a400187bb1461000e514803d006e28542a080390c42160462489ab126624045ef8075000e001400189b3007628646778a25012228b42df859f0b4202546c187e10e5a1cac0b389f6812b00dc50a8541007200f43108581189226ac01d8a1919de28940488a2d126624045ef89b3025900ee01e8037142a150401c86210b0231244d58119006e00ec04a86b30eaa1d5c51288330132287436e8a030b1e14d40768e250fae1f2c3d740999066063c64487a70a5a142a01dc037142a150404a86b3007600e44d9803d1452033451680990b0224cc49b8bdf1202259c60786c9143a1d540c787bb1462) (q (ReplayFast.packedGroup 6 0x1843de8025236a26ac624814909662214072812f00c237b48da89ab189212cc2bd80ef110a055c06b92ee82af0dfc24f40e58f7a2b44048870b02ae1eec03080110032149c0728ded0f7a46d44d7895113563124693867f0cfa19dc1ee81bf95f20c3c56f89df1d2a2e3465380fd0685055e00c87bb002237b403087bd03fe46d20a4c091004a05163dd8019002237b403087bd236a26ac6a8888515a219dc4ba8ace824b3124661867f0cfa079407e8037a1421602012c019004a42242594025829220ac048801100321eec03087bd024a1d548448e03004a09441e2870b037e18dc1fe82ef1d520c5c0c088f908761d5c1be86e4804b00443dd80191bda018401783e1003200444158149024a422401b87bb1bda01843de81570eae2b84012814482af02443ec8b0f0cee0a5a012c019002205243dd8ded1356009462489d4829320ac3dd806107d60fc402f802e824b1eec00c80111bda018481088051356312409289d5004904963de81252112362457041259056006400880378dfa31aa012c091018620ac012803721761fb201bc54b1056006400884150b463004471402590561eec00c80111bda01843de8e030b7200941b88b9b19422ce2012c54b1356349c9768025006e358c14c40378cee0f6c57c4025804a2a4454a8a930a0a2a3a012c9a9120226ac66188db06ca2eac5b6835b15f62bbc58280fd08321902008c01107ae052412580250f7600640088837006e163c092837d1c66073c79b8c4702ae12842078673059e1e6c68a8317210e25bc21c90db09be0e6438d41578022049479b81cf06fa163c0a4824b004a20dc01b86591d66481c4bf82b3087202641d4412583a207dc0a4823104960094008803700321eec03087bd009e200c09280a502ae261c18180f9141e2752092c58f106e1c0c29a8f4913e204941768515085a19ca0e8c149049607dc01287bb0032004441b8037096601843de8d7915460c741b281d11b02013c3ce88e511d624e445386770b022b7c23b89f1014907461be8f37188e227a0a4c0250022006401b87bb00c205246bc8ae715462a3413a802f03a238020a4c011003205241988a8e829300940088837006e00643dd80610f7a0cc45438a9b081600c4536837d1e6e311c0a4838083ef00943dd8019002220dc01b80610f7a2bbc57082410cba2aac0188a7d0b2607dc7128a9483ef0d94577806115c209040188a7d1ab6278c259807105d224944978c4311ea23847028dab0b3e03bc52d80bd067a07dc52342e99c660df41208b1315c201846ad8aef13c620dc259892d0aaa02f42298eb309263d343e1838100722c12012c011006e1eec01241f395de2c4c1208111928226744d585a10b3e32441c9402586e20cc47a480a8802300dc5648019159600dc00c87bb00c21ef400883eb1d3a149c0128ad705d20444550803114e607cc739919b08d231ec37e80a5075621e438f804d06fe3e3c959831880231eec0308b5d003200dc25987bd0c420ca4048882917aa39cc5508805063a26ac8108c490cee16a45678d6300210ca63dd80610c42273c5ae8019006e12cc3de8ad705d20444550831d006229cc0f98ad31ce6466c2348c7b20421bf405283b9076e1c7c393867f0cfa1a9c354807303ca119410680a2822300dc3dd80610f7a04448cd8cb5015104462c788330e0604441ba87d6852f2c1c0488b0a82bb0714039403792ea00dc0ae83290b0a0a5c3818b4486531c141ba87cc852f044401b415d806e07cc14b905d006e16143de815d06522b420aec29720ba00dc2c2815d065321ec188804f024b1c0c29a89f11aa6145c092415d93d2368414b905d0b721eec030815d154229cc3108541063a3edc44283eb0a4e25046708dde852f00dc0f987bd0b0a15a405e815d0a823aec14b8ad115422b3c6d08a73063a19dc07c837b0f710a5e2c285691d761ef43dd8061006e02f40ae854110660a5c43d804f07e62aac4e392ed155229bc54380f906d208c436e83e911da0d741af832706520fe41fb82af1a350fce2a087bb00c21ef431783f314fa03e41bd893b1c090fce317831d009e0fcc07c8a6d14f6080433b862687e70dec1f4c93b0b0211dc4f8437b863a1eec03088e111da0cec1ad8e3107560fac1d1802e82bb00dc2c280190f7a2bb45778acb154a3cdc43d862f143e2a3c118815c852f182c7bb422396262c2c57a8ab10cee150493140378f7601843de803712ea466c2c28b47105217cc3f6863d0fe100de4ba803706f618743dd80610f7a088c54a8a93152e0d5c54d4223806e18741b887bb00c21ef44c3858506c60df418180f9063a006411189e3161e2c4c5828aef0e421b8410085411bba1fe433d867907720edc14b89331c090a5e100895917be2364796833d021202fc1124223863a00643dd806104620d744728cc316a226ac5768d05160d052654a8357152500de1f48585106e1f5c30e80190f7601843de897501560fcc01b8a050292122c57a4149895e1ef43dd8061003218740ab824b106e16142a0822311ee1d5c7ee80c30cee05241b483e10e5a00bc1e48297130d088e30e87bd0f76150411880610032055c36c88370b0a1fec4d589a9198632fc4808fe90d8a1b242cf8b0b07f616e42d98567092e103a01bc23100c2055c36c88370eaa44843fd82231356330c65f8fe90d8a) (ReplayFast.packedGroup 6 0x11b4302403180221eec017802515ae00646f680610f7a00dc5658031159a16fc56880a3154100de0178a7280630cbc00887bb005e006403080f915962b346408c4913561232017c025008201b401780370b2a00c45414037802200940178b0100da010419787bb003237b43de803115063cdc13c89ab135e349c624822312a225d437e8305090e2b9a018c011004a2c043de8b130a820c7400a8933177a342457389751bf22c2a017c0310b121eec00c809700da1504030845500820c740088ded01ee0294054802f10b203fc07e803705b634140e580c3044a19fc03a8f3714f100de4d589a9110a2f7c4808ca90cfe1f743f0859f044a0ee41db84cd021100be02087bb0022025c03680a9006200943de80d506ca00bc5488dcf12ea3172017c541063a1eec0308ee5005e00dc49c88a5110a26a4465899d13c900de2a087bb003200446f68061006e24cc4d4900b0b0100de2a087bb003200446f6806117be24043f085a1075604dc4de83a313560fac6618c49006d035602087bb003200446f68097063a0184036854101520cbc06a8ee5005e03945ef88d9120224e46df8d830fc223cc66b85a10b3e13341d58073026e26f41d189ab07d60492072c8e5126626a41ae85810d82326a06ac0410f76004404b831d00da150401880250f7a0354341867718ba24e443d88e51f2e0d7206ac0110c1102a60528097006201040368541063a1eec00c802500221ef42dc85bf0ad2159c53c80df08a602a457c818f1d7e11cc09480d501af0a4c03540a98d0619dc62e888310f61a2c4ab8edd1521029604b804100da0c743dd8019002237b403080f906ce15042bd8949126624ec49c88ed0d7a0d72051c31d0a820d9c07c8107002a01d412b8949126619dc3ab8bdf120204b204bc04100da15043dd8019002237b403087bd15f616fc772802f012e339c65740978f76018400887bd15f601b42df80310a8200640128ded14fa16344ba8f37160a03cc3908c7b0f2e1d542578715134e28148438a16812301c42a08455063a03dc03a807f17ca19fc33b8063044a350416d81ca8063004400c8025060a01040368541063a0cbc3dd8ded00c21ef401887031e6e1034772802f0dca01d433b8091196e2b7c13a84a88123004400c8025060a1eec030807f14ea29ec5ed8ca680eb15047d98939110a0fe4499894d1352005403a4031802200640128305008201b42a0831d0f7637b403087bd070200c434183570e42233462e850913c61e5c7f28fed018a290a018c011004a1eec00c8305008201b42a080610f7a024457d8ae1160a00c437e807f031e3eb2048c0410f76018400c838100220094182806d0a820c746f687571a0a31ec24d89ab135226bc38f87290e4e0eac1d883b91a4e3124442890119522544017867f0b42167c0df8137014a1bf435383a3074e149413a86a908ca0ffc0f783db0146005c4ed84f113ed01b602087bb003200940088ded00c21ef45758aef15ea01b41828adb196e29dc79b8af10eae0d5c1ed87fa80db0104012801915ea00443dd80610f7a2bbc6f6858912ea2bb41ab8af11e6e21ec3178a77151e0f24118885b11a9010600c8041154a0dc403687c5002200640208adb004a0c142598aa500da0dc43dd8af50f7a2bbc6f68f3702fa29dc57689d50cee363a036c02500322bd43de8aef0f760184578835701ae2bb2020c02500221eec03087bd0a82024404b804111ee01b40548e65002a030c0ab87570b1a29f2054c0110f7600646f680610f7a24cc6248901135646e41f183bf20fd01b60488097004a1eec3de804111ee00442a080191bda0184182806d195e24cc6248bbd181a0442036c7bd0f7600440128091012e0064182804111ee15046f6806101861d5c4f18afb03e62b8403f8c490aae18ec05e806d07360efc0e04041802200943dd809706e200646f680610f7a1fec4d58c4901ca2c0400a8a83008216540a480a882af00943dd837100c21ef40a489750b6505267d491fb01c226341f240e58f76006401280610022025c6f687fb135631244d48541129232bc6d58859018603940368ec701c2163442b917e80db24045ef83050fba1f842d0859f0e521c9c0b3844509f6016c03640e58f7600640088ded195e01843de85b301af32d40ec409786e21eec00c80111bda01843c18f371d2e162406b80970ff625244d4885901f2002c6c040d78022006401283711d2e16241828f370a821eec0308b01150603e400a8ba3126631248bc890113560efc4de40978022006401283711d2e162418287bb1bda018404b83ab077e1f845c4802e812f03943aa8371106a0e6c1a480bd01ae32e438f8097025f3fdc38b40d786e23a5c2c48f370a82004456e8a7501ae353a072c3710e061d1c7ca8a4f212a01ac1cd8d3508ca0a2206bc5bf0f7600640088ded17be24043d240918f76006401280111bda01843de8ab1154e2aac04887830b7e150479b8a6f01f200544998c4912922e8c22a8901129e1d8c1fc81990b3e29ac49184c8812300443dd802515621ef45538061130e3aa464d89a912ea1bf448d8aa2804b1eec00c80111bda01843de8091004a1ed418e8325005e1c2c32e8aa71d522a943fd89ab189232fc00a8a6f0b2a035c415837d1e8a1f5c36c91de81af0094192802f0e160c74550402581221eec00c80111bda))) (q (ReplayFast.packedGroup 6 0x9160088de703363f8210bc217002206fc0c38b0915aa1efc5888677006a04ac2a080cd006e1da458e8de702ee2abc38a831d095e2294465859e842f00440df818716121efc5888677006a04ac2a08769019a066c45288cb1dce0c9a0c3c76910321cd464f81871aee2f2a0c3c819186a085c16a8769030e4bac1ef42178e6a20643b487ef1aee3aaa0bbc769059210046f181bf17b20a6414981771b8d033600880cd15a904b60088ad48237004456183af1501033641080cd080a204464c811b025a4234128412d819a20443df82752462085c20083eb037e1fdc31c812c823714b43358cab023504b6008819b15322c24540836921d903364108769070a1a7c32d830b019a10dc09687151b3a15241e98011042e001c1c342179042085a096c8210ed21a7c1c2865b019a0c2c21b8633025a0f5c3df80351aea1d846e387370e2215241e98f5d098a0bcc2b68021048a0de40088279163906fe00886f9037e3d7c20341bf8ed21ccc38a86f9006a136c28381bf09890c9e00880350256150401b8b1d1bce167a149c2930e2d04b6410812c83fb208c20083c3062607f441f83a28633004458e43118b1641220afc0f70b7619dc1818939114a44f407f89631196116c0af80a30b3d0c3e01a812a860b0f343f48d3f052a0e92181c5411dbe15ea178cdc100d50bbe0768fbe85db162c76942e98fe60b9e48783a085ab1da440c8735193e41ec1e78b811b390b4e325857c859f0c8c11242bb9c8e00f2159c81d0e762e9c5e58b8108de1e62153c81d21790a7e2908e8e85330efc1a7834b06da087a13fc09f1cdd05fe0bf827e833306644bb4297980a15b20efc31303bd0a4e037871483fb20e440a92430d3d01be14d829500de005c25a84bf03f90a061fe863e82bb1c9c0ae42738e5603b2135c52f081d029623380a4843b073c2c38263212a325a109cf11038a0daa0d1c0430b16068c94b42078d2e0cd43ef41ed81fa0aba0edc6f30395060e0ed832706b106060ed823882f70874357416f82de0b92095c01115e5049e1bc80d1025502c63738c1d08e21c7c86090490b12162c0588bbf190a1cec77b812719be231c0bd83eb0f7e07b20bdc1270dce30740588ef703061ccc39e873b08e22efc824858b0b124304356871f0f7e20ec0bd41278dce307439984711a161c34093417b82f6321466f88c7030207b41038f8b0a4d049e05886e708e21ab4240812704d61b5a103c43504e610da0bdc17b02ee231a0f6c5b90bd637b458e87dd133a265c6618bb90ffe106a0c1c1830a92231a058c6e7183a1ccc3738c1d0e761b9c824858b009e049c2c490c108e234cc3568c1d03da084c3df8c5f0e7a20ec071856d0a9206040bd834b198e081c058809907120a7c0814207a18a427421b8388824f430423886e7183a049c6858507040d07b637390490b16013c2388d330d5a07b4722899b004202c637390490b1243042388c1d01620a0436b848309c10a063bc82070d9e129a106c20d0dd2408a13fc5670ad211b466f806a847b0c4c614808883d3253c4ce89ab02da19243ee87e1047a134c169411b9b8e1dac3d381e9023509e65408ac315ca2bcc557836714cd09d63dd8b1084af0c7451342518a6a160c7b78bcd0f4219cc18881c70e62005a124c58320ba3b12120c31324e508b62688cac84471f6c5ad8a43041507e61b281f8842326740b6825f258d07e618e80f70cee2734100893911021ee4441913d08f622e4499896316e22384492845b092a17d48c881f884171f6c5f784f52011029e0538165028507fe5b4835283ef24cc6248bbd1356329c2ab8459077505560aa83a283e71d7c116824683e313e40e2924483df1c9471841d98a46016c49141d184ba19420e0c2e703e106fe22686a683531014389410186de298a03bc3d52106110c2fe908917c201dc08090f71a7e0a5484883cb083a237c62a41018bfa1cec59c87411bb6038c044841d138a3fdc7cf40778bd201dc83c40df81be0402090c3d502421fca080c3790201069e12492b30eda1c5a0d1c04d06e61d440d141a1890614ac255418f834206a4099417d801e242a0abc27f05760a020a2cde504220e740d38132825b333c34f40a18ebe0282094c75d03a9049666087fc81e70fdc78640e593364072045c81d0fe216e43f7871f0bfa2e9c6e28b0902c205ec0458aaf0f7e2c8c0728401074503965888677006a2bcc572853b0082255c4928b5b05e1022e40e87f11b8a06140bd8bd9033606045d38b0907ae17f457287ef0e8613b44f587bf0696454c5888363011600dc33b83eb05a90356332866704cd030e1b48b6c8153240449940a3814612c2052c0850ad1028e48b81d4812f02241b684731751024607192f300d501d65d687ef0bf62f2a036c0df03110186105900080bf018c3ff40418336220a01bcaff237e183401a8af2806322cc0e5402f89ba2a62012c213175d006640e840100bd0046012802f15ae00bc0088acd0062041c00887bb004a00bc00c8ded00c21ef44e78acb15a21c642a08037159201fc048892d1542044405e837718920d2c1d584690fc2165438189a112a2121a01bc019005e009438c87bd15a200c43dd80610b1a00dc550831d028a1e0c4ba84f7159e2a2c10083650dba0e3c5a882fd054e308a01bc0310b1a009400880191f523b1c07081870ad6) (q (ReplayFast.packedGroup 6 0xb8e01b835705e60c7416a83630f6619e433d868505c62ef45ef90a7138223543ee87df0ba636fc12881090b720cdc2c58225028a0f3c07e8307826e02ca0dac27906320d5c12282d50e3e06d4171895917be23543ef8fef0ba636fc02d833512163522171c7b3126626a40a88dbb18123ebc0e58355041b24444338580836b0c640268245063a09e438f83631fca09442c581b512f626a43fd8c3718121d5427e83eb1bc6014c14182f5061a1e4c3a9851d040f13ac25641b592b22f7c1034179809a073c2c88c13026a481c0d881790a9242dc84341798dea19bc33680550a5e42dc3a940d182a632c40c480d1071e04aa05ac04d0d56242410680b509020df20a6c423002d052e399824506ce085c096814b03923bda0a5c73b08ce052c13a8319048a118438f812d06c605344d48bdf00661f7c27e83ab0859053639d8467029609d4179831904f2033c122831d08c2004409683631b7605e41838017036a0b8c21a814d07e20eb427e414d85e61ffc3058611029a3bda0dac71f07d60a043ff87fd17f613f4308875f027207541d89003217e165c77b889b11862674765816111b639ec19f417985e610ec21c8549058a0fac14087ff07ce182c3088179079d052e39d831908ce09e4067824506ce085c230871f002204b41b181cf0296005c183836113520e6c21883eb03690e6e1b1812d0e3e091439d846706320d9c10b81cf08c2052c00b8011060e0d844d48279019e0e6c27e83f103690e6e1d6812c86c32f7c01987df09fa0eac1fe8430836b1ff43ab81bf0dd2013459b414b848a0d9c10b812d039e1cec18c846704f2033c18e84610e3e0044125818b08da052c1d587df133a265c6618bb90e7a3bdc83e817909fa0fc42cb87ff1e2239645fd860b039606d445980ef1c8e0d820a5cef7025a09142308467019e09e439d831908da1c7c03689a907362cc47b4842309f901b61228367042e04b40e78bdf00661f7427e85b90296108c036904104a10e6e0b0818b05aa1d7c3ae81d5073626a45ef803304be1f7427e80ed0b92108a1cdc39b07e2357c27e439b8ffe32b4305839b029b05341e7446d83160c7438f83eb050213f401983b1200642fc2cb89a91a0e26745fd8f1111b604e40ea8ef71136230c0b08ecb067e188473d4467825a119c3a283d888cf1c7c1b1812d002211841228367042e326423381cf104a10e41718307002e2f3494344618e3e04b43998461048a0d9c10b83d908ce18cc2014469861a0b14939446786320bcc1228367042e0c74187868300221c0418882510b7614ec6c189a112a226746248d2700523f821eccbe707b2022a230c733002204b41b180cf08c209141b382170e020c44128873b0c8a1c7c18c82751fde265c5dc8ef70392119c3ff8c9107d613f41e1843488cf191401b41d1892a0742230c2f3025a09141b38217039e02340088363009a164409a4459885e0fa2227c20b005d11361eb812c826704cc618866e81b3162c06c444b87261c52047c7070626023c295870f0261049e0a9812a823f01342328127023d111e36f8328888b0e545f144418e020c42217c399073601aa0efc83903bd10b61408434884b05641d483ce874b14b41d28670884705641d1442186ce085a093c1c9024d017e17982d5006e017a184c6e90ee208fc18486d70f561224353432d84620cb220cc3c90831107e0ad812a883718440f44419875e01aa00ec01f003a034a20bc02f22fa04aa20ac58b17f9103623c84590f3d102e2c18204880f171429d8fd2880b1a9c35787011335100e294859120790fee29d8f1912e50fce3c584d30f210fa61d282ff872600ba014c60d005107de31081f683ff14e40ff4117822e0bfa000c32100010e0e3da838285273fc414941a383ba068a03ac81d00e901960328b5487cb166430243e38b32181a1efc5990c0100762cc801c803f166400f43dd8b321312095c5b502550f3e2d8812a82b7056c09543cd8bce04aa1e5c5eb02550f262f7812a878f16ac095414d829a04aa0a9c153025505660ac812a877b17a409543bb896e04aa1d7c5ed02550ea6318812a874b18b4095439b8bca04aa1ccc5e102550e562ef812a87271304095438f898604aa105c4bb025500a62dd820a800700a400140798b8a01e20fbc54103ed07fe30b81fe800300041de41f387ee07ca10ac58b04290156212805483573dc40d540eb8dea03aa11ec707047907b607f81ec82930dbc0a4411f8e02047a040c6f5010100b60168394871301a41e34343805a0d0a06fc58b01bd068637681a0870f209430142e38a920b8a0d2c58b03490e162c1895e87031c04358406f853a01ba1bfc73f10190df62328944805f16bc095402b992200ac4d44011802200ba1bdc0110a6d00de0088036811700440454041802201020cdc0110335014600880508233004408c40938022024a1bbc01117e50dd6008842286e7004425e4371802244b21b5c01122750d9600886b886bf004488e4353802243da198c011145d0ca60088a9885e7004457f42d5802227aa13cc011162d09d6008883a84a30044572424580222aba10bc011150107f600887c0837f0044588418780222c220bbc011164503362a08fe0806b00440df8187019a1da401a812b15aa2c7458487bf1622150433b82170e3e371c122817703fa2abc54c86dd1bb9) (ReplayFast.packedGroup 6 0x2341288395079d023644b87dd133a330c46d8d27132e0c7429c8fe10ab60a943ca868d10e240b419f8167028d01b602a807500a60624008812d06c61c0460e825100da023401b406d8d060c6413c824505aa0d8c0df8757242a13f403680371a0a0d82036c31d135626a465f8bdf04be334c3a787e100e6042419b890700da15c43d982a9046a1b2a036cd27110a4b7c2ad405580ea0c6413c87f703120044026812d06c602ec0e78591182604d40d781b101d616e4943866d0a5e048c0c383710e421bd402a90b700d6037c03682511352171464880d109f9048e0c4859100ea0c6413c824505aa014c008812d06c6023410281bf04a214e42e2831b070903ae0c480bb0b2200440268363025a073c09a8075063209e43fb824500a603ac3908187011a08140df912104a21d5c90a87fb09fa26a4203836081d702ec03a831904f2091418e80530312004409683630fba31ec4cb87550eae2ee40df8c91011a13f40c380a3066902ee03a831904f21fdc0c48011009a091418e8053025a0d8c17980bb0b1611040c383710e421bd459b814501d61f740518c7b132e1d545dc8335192213f2075c5b90b7e023c1e7818f002d02ee1798075063209e41228189020e094429c85cf00fe155c8c8833719ca1f8461f80b480eb014c096812317961fcc0af818900220134096836301d634fc1868075056a09ec37a875880eb04b4008818901d6037c0af818702460d8c0d681c300ea19dc76d893d037d01d609680110312014c05d82f301d601d406783bd0c2216e4122831d0a823ecc44283e107d6250427e8ce1060906b669f858b1796013485b8909035e04d2075c123025a06b407580ce835b2f2c04540eb84a2057c0c3812d024600440c4805301760d8c0d6812d0022048c1e4806b061a1fdc0af8bcb0312014c05d804d06c600dc29c927501d6046413d81c999fa0eb2075c04d0dea2cdc04792b9002e03ac4e941ad8b720bcc1ef81c9030a358407781f71901057e0968123179600440c4805301760bcc13c8245020e0d8c34183810e020c44045806b04a2033c0b081c9190e16e41e481850c2235840778c8107b6312405a8e14824701a4033801102be1bd4091415f835a04b40af881d019e00440c4805301760bcc161860b0c22113a161c1ad025a057c0c4801100a60b0c380881d01760f1c1a98118878f14e420a825084f74acc13d42c380d2019c091c123025a057c0d6806900220624029804d06c63f7c21487f2835b04b40af881d019e00440c4805301760bcc13c8245063a16e42fd83af09ca13a4128853b0c2206b40df8ba11ab2061a0d6c2f30c2209440c48011009a014c37a89c9094e061c23b81f70fb5057e09680110312014c05d82f3009a0d8c0d685b90bf61394274825102be1bd459b84a7165a00dc23b8017188a070c05e8d61035e10d43df83c5019e13f41f8864082bf06b42fd8251075e14ec2748067025a00440c4805301760bcc13c8245063a06fc16183c70566061c01b89cd08f6057a1e3c12d0022062402980bb05e6033c3088d5902310b0e09683c51b8906b6701812c817720c41618d7b081e14bc5e5402f811e082c82b812b005e06b405d43ad852a274414083c70f910e6e1c9828084ab0b0412a8224870b0d8427e437d8012050a1b3c30d078236d21b0c1cf06aa0a041b083c1216d0d860e7842f05d6082c83e80d100d50bae1758017075200ba1aac39300ca116219acf431fe21c541c9838f04160a0400b907d02a904a63af8128859703cc6dd81290ff50576165864f180e25344a5875f0eba2f7c5dc825f0fba36ec0ae42cb9b7e175467140b581e636ec3fd875d04b9023e3bc844a811b073c2c880b481030204046808e858720c493987f5061a34f2141c135036206bc1c2806b042a015485b426d82b21dac14942078ff62d0c324414b87ee0fe4136405386c600440c4814b00a604b418981b5809a1c1c7ef82c305050626210824482f303fc07e8050814718842a0831904f21f7463d8fe10f2e265c3aa875f0eba19e42578bb9140a350426380a280bb15042dd8e890aae03bc334405386c604b4008814b00a605e4179830f048a0c7413c81870312420c40e8b3900ba09443df81c9086a14ec0df8c9909e200dc0af418986c604b4008814b00a605e4179830f048a0c7413c8187063214044cb830f0a82220c3df8677037d05e602681cf104a164423483d7210e04ca029c011029604b41b1805307ae05e41b84053831204b4008814b030e033c0298279048a1c7c1b18b3900ba1d0c06f8251036a0f2410341b585e60c7416a871f0a7618442dd8ba1036a01c46d381f712020b2c49c42078392013413c80d109fa0bcc16a80370a7230dc08c83e1135626b437a8c491a1a3f7c74a849505ea03f43c9878b054a147c3af81d4831304b4008814b030e033c029820703110b8e0e483c901a10626008814b05e6033c122831d030e04b41b181b5177a24e43428b3900ba072406f8251194e15642dc80bd1ac202e40c442078a72094406f8b38836b24cc4d48c0906aa2ce474a80df04a1014e179804d048a0c7413c82d50e3e0d8c18c83710dea00dc0da82e31fca09442c5833513521fec61b8c090eaa13f41f58de300a60a0c186875309ce081a19acfe512b22f7c49c88d50fbe174c6df854300b60cd4485845d0d35)))) (q (q (ReplayFast.packedGroup 6 0xbfc4928b79025a0f54023808b019e184412885bb029a315409b836f04b20ba448083eb084d0066096801921060064179803d025a033c00d80470e76026c3088541011e0d7a00dc0cf0032152c122803d065204b40c3804704f20dec1af803705ce150400d808f0e3e00dc17982d500c9023e173812d078a1fcc0cf85b91a7e26a415a89d080cb19e433d80650596241415282c3126631244ac894f057501964d589af1a4a31244a882c302fa0aea00dc12d078a0c746ee88850e3e26ac0cf4019825a006c03282b3003204b2032c01b0d060944122831d05e60b5401e812d019e011c13c803700ca16ec0318d05061206fa00dc251048a0bcc01e832905aa061c00d830f0b7614ec3df81bf006e07e200dc18704a20914179803d06520b5409680cf008e09e41bd803706be14e40ff8217014e0b8c59c808f00a606fc1188a3b1816006c1fb83f912c611ec1c881d4814f14e418e85bb03ee01c408a8da880eb15041798e2d04a1019601e806506bd00f60968047025a00f403a80cf054e0f640458bcb078a137c3e84075807a04b4634803705e61cec03a8251014e3a544ea80ef042e1c04696811f0d4d01d610f803c80df04b41ea808a807b061c01e81bf0cee05dc16a8279025a01bc067830f089a420c00c854105e600dc12884fd033608142dd81d7081a046c0208939060611ec0218957124a258c07f80fd048a11ac141823280df061c01e81bf04f204b43ab806f088600dc03a80430b16037c122831d1a320ef4173818880eb04b422180370fee085c07c8949077a0b9c06084fd0d420912037c7f7007a06fc0c3827904a214e422682f3006e14140a78118807b1bd422682f3025a1efc067803d00de0de402680750b16037c59c806b2572055c36a84aa80df0bcc096821701f201bc1de82e7026a07bc27e406f92922e8c3aa83eb07e201bc27e403d889a1efc067803705e61acc0c382d5025a094429c80a71d2a27542bc80fd042e010c1228011063a04540a784fd186e0fc41f089ab135219ec33c82a5198623c411288b1201e22640f382d10079045616a8279025a16ec08a888507c225044d584fd078a26f208aca43054a167c7c282ca814f094401b82f304f224cc62489ab186e13f4053814e81f70c740648bbd11b228cc19e8f5305561a4415492bb00e503c6064831d114a1ee407d8bc9112223842e685d10ab2210c10182bd004e03c408a431b850210da188c2a501da02fc101833c84bb0634324864d03e2016412e40658e7604b40908419075e019204dc3bd025a087c6438bcb08e6082c04d43098e761b9c6b289c91d1a1de4237846513360f7438d43058832086c1374065875a0e4c032421f8e762d4a069cff701a6087c034871b07be0e3a0c4c189179641e20b3c1670259023e59c812d06a6023c1d783ad00d50b8e09683c505c5029e2dd8dbb0596225c05342ff8a7616ec3e942e9825a0f146b382e8852b04b41e2829302420f241d7806b052a42441d3841d1a550ba60968b332122039c14c42e7877a048215dc2011ce213546a441c99cb2403c718832507e20aea0acc2ff079e056400b414f824204b41e483af167201ac14a81c8824304b41e287f320f2049c1c9871105023d1a060c12d024207f2037c12d078a378c17390791e8e0e8c037815f029d02ce192853b028203c406080b2859f0b3c2ac41e780ae079c80742cf87a2031416f42c381fa3812102c72308b6178c10241bd846a06f206cc60f01b10ad62578d16813f05c4184809e853b173420940a78a762ef44808557014e0962149d04f07920ebc7558dc4850714ec2e38b8a842b14bc237821484c7189427d859e847317d415241e783ce08e20dbc2510a7206da0ecc3f303b108de26b84d9194d085610584ee84230ea400b41d983b21e42102c53b0b85055614e8154836f3f3c10b41b186420b3a0d7c50f07b906b61c7815e834f04dc67d419f8ffe0fac174418f841609b409541898bf615a41058416826b00441ea81350fe506160e7858704c505d60cf8fd881b3184c0ea407582ce2f842fd80670bfa41e4841842b078a033c1af84fd00ea03640f7416787aa325a0afc4631a1505361df834f06960db47fb83a6828f14b46d78b85053a05d41e185111c6e19c2010c0211b5e2e1403383dc828b422c042413586c6021c75e832906d2085a099c5c5177504961498b3282470efc04780559e860a040a640538eaa09e43ab8335037d0046008812d00aa0c4c029818901021c1c10481310476069a075c6210055036e1c7871481a30fdc3b182370249023611a887e80bb00cc817405580ea0d8c096801103120154067808d01720bcc187831904a2171413c824505aa041c01b80bb125a0cdc3f08ce517be06dc499805c817724945de8d271886253410840b9861e01340e78591104a1aac0998135030a0f8c31a852f2079023602a80cf03120044096858b040a02344128214811b0154067830f00ea0c641798279048a0c7402981870e4214044cb88f5061e0c6417985bf019a0c9c33b84af01b606fa036c58b01be1bd402681cf0506304a02ac06d0b7201543058189002204b401b8621182602e41e7406d80aa182c03a831904f2091416a81890022092c096836300da061c39087dd006e265c31086290c56073c2c88c1317721aac07780b901e602f40ea81cb1166) (q (ReplayFast.packedGroup 6 0x186c16d82ef018e07544a59260814723d416381970b41006600c80a28173006405c40ff80320f9207dc01907c503ce00c832681e300644c240ef80320522074c01906ed037e00c908681a700641b840cb803209d2064c0190631031e5dc80c31b760752060c0190cee091418c82d509fa0c7c01983b112c626a42ba80651b72072c03e81d51112232406080c70fbe0dd43fc899d132e3b2c44288ef1eca059494d40c787620c7c39680c31b7e17544cb8221184623bc0b292828183006418c824509fa0ec416a80c101861f7c1ba87f9133a02fc1018d250355030e396827281830ec418f85d5018e088201dc03b014e0e6c09540ad863a19dc084810b058223240fd81bc80df159c2b585b9017a01ba053c03b199a0f3439b818e813b1a7c18b83871b49026e41c8241030a41f2045c583007e464c3b540078a82150c2a28395044e3ddc1508bdc800b160c3768535000e022c82e82c5057e1ebc3b781c70009024e1f8900f17f6060c0ed406d801e0de4036408f98862ee42a086211ed22fdc35282db0331022e41c86ed000e14d4764905c809b14b401ec1cd007901260b98697247a0aac14840078dda160c0039193009e1dbc0d08d530616005a023c5350dda1e9a007c019001e061c023837102ee09e400c831904a20c3c2e281bf0cee1c841228d3b0fba26746928d2717f20c5400c8319061e24b4128404780221efc0078047019e0944122818704f201244d4804d133a236c47282d50a72054418e819d01e622140ea86870471013600c831905aa334c0268d4102a203cc0ea404980320c6416a8bdf11b2334c46a874f00e614e418e893905be1a1c2fa4047830e09440078279008e23944bd89a90032033c18c8721048a0b5418e819d01e6020c024804d133a3494693805901da06ac29f804a80b30edc1018c20809b23543a780ec8093075409484f91e3d011e00c81870632003c13c8251048a0b545ef874f0e421f746698959086623645de804707060b3a016c1290f15003e008812d001e094401a8019011e06fc18c82f30b9e09140c382d50f06033c01683290e0e0c4c0248217009a08241bc81310eb209ec11d914f03ea41ac70f83a109f9012600c8319063a020c06781870cee0bcc2e782d5019203c4110853f0a7a0edc02480fb11ca25344d480f5031a0b341ac83f700a20a8c5e08f528093006418c82f30b9e0c7411083b70762020c06781870cee0b5492c80d1011601cc0fd8f53046a23040f588dc805b19dc2e7925704021b7492c802d0106154408480ed117225344b189a910ca23444908193031a099407481d503720122016c7b706420c8c02c802d0fa9023e01a8245011e0ca403b82170103006418c82f30b9e00dc65b407780ee0202047c01906320bcc2e7818704020c740418c23076e006418e80cf06320bcc2e782d5006e14e40ff807f0d1237f44a689a902961ffa038c71f0ece0cd2037c33b182e1f8a013c035019d003e01a80110032003c0c381bf0cee0944122831900e2009c39683b704060ce446e88d711b62dc4441899d0d3615343f1402780e2003c0c38251004e01ba03bc31306f206d2013c1bf0dba094412280190632020c06781bf0cee0b54743853908aa26ac49c8883111e24cc4b189250d4a012c076802703aa04b43b182db0ffa182c16b92310d96085c2bb884680e30c74122405986421edc02c8cd30bb2032c038807680df09140378186811714fc154802d00e615745e2923281070ee42ec80cb044101c61dc85d900e2155a03cc3b704061fe203bcc1505c101c64978d2711c226741a086930fc501be00c8539019e06fc33b831905aa1154023893312c626a43528065038a0c747438883133a255c46a8cd3246601ca032c7632501011e4ac8bbd17be16dc49c88d519a60c8c01683330ab100ee0a98dc704d9003e01a8245030e00ec0238011001e0ca2023c767007e04b2007c019019e094418c82d5025a0064100831d0a6a16443768767020e20e400392310036354c29985b90c1601c417a83e302c2011c33d867905be003c1178861123a226c0248065117224cc12d828f1b55019629c8bbd120200cc02580791945011e29c909f013a44f201dc011030e09141288217025a1d9c01d803f065100f61e1831a8077006418e8319040232ec2e2801b90721d9c37685351aa614cc40d830b00d610bc0e68cab074a084200cc12d07ae006400d8167042e00dc00c801b007604b4067807709fa32444d58cc3007a0fc4194819b1dd100ee0968be100dd006e096801907aa006c6438305025a00641ea801b190e16e401d804704f2033c12882f3007a0ca416a853b0c2201940cd811309fa1b6437383f107c232440df867f0cfa26ac4d489af136208c43ab8cc3189232fc4808951018640b43648d370b4202b40ca826300a20b7414392c680cb09441798019003600ec067812d008e184429d83d5190e16e439d87d304de24944a588b703ea00f4194812d0aaa155c3268453017a27240498c55037e0d8c1b78231042e043c130403b825a0f5467f806e803700dc00c8251025a011c1ea808b003613f401e80cf0a7232444d58d2700ca020c1b785b90076155a032c32916d2085a00dc019007a04b400d829302420a543f3841907920dbc5d7820f01a6315200dc019025a011c1ea808b019e094417985bb0a76) (ReplayFast.packedGroup 6 0x34144d58cc3011901e60058279037e01e468285410c4226a448081a508e23bdc202871b19fa1abc2578281013d018e005840b01a50176067800b04f206fc3ab82450192017427e405f8e7e0d9a000c2f30192031c12885cf00021a0c00580cf04f2091416a8037063a020402f808300c60fdc1fc80b502ba33941db824c818f031c0588000818f0bcc00580cf04f2091416a80c9037e1d5c0638329088e326c4d589a9135a330c65f8bdf1a1a08ac6908dbf04be0a7c0398109069a06c415c8884818f033c0058279037e1d5c000868305e609140648037193626a401984fd018e09445a9871f1dee04141e181530796049c1e783930e223ca41ce40c78b9e0f6a061c31f07620882060cd830fba171456e40b986f2102c05c40bf83aa0bdc0ec40ada0ba160c0bf409b84be1d3c66980ec811710941f4801680f30c3c0fe40578c560fd43ff403b8b8a1f744cb88f50b41002e0088035025a033c045805700160324122821708220942005c0ad03fa002c01d809b00f102be0bc820d039502b6096803b0016024c0fe40a789a21fea04fc5a5034e039204dc83903be41f412040938dc605c439986eb04fd023618e832c801704b40fe803b00f2022c128805705e6033c12282d5019200ec0fe86e306261ccc0054057825a00ec0fe805700f1022e0fe80b1007501e60b8899b1cf1015e3b38733066a027c73c400b8f06015c4d589a91a4e342400540578c22173c3fd82070eaa101c4a6403b806a00ea026c03311ca11fa01dc03b019e04b4029800f00f2015c02640799072001201dc12d019209140678007037e043c27e831d00a6003c0c386dd065219dc3c7871f019200ec04585b90199001e003812c80ef0b24178404d809a13f202bc0c9048a00cc472847f00ee085a003c0cf00a609140c380c905aa003c2a5800704f2034c390807900ae0164046832904021fe41dc831d00321724076805b00ca242c4d58d251a910236064818704f21c8403c835705aa092c18e80190b92172c07688b100ca26ac4d68d251986343408f40659ed235040944059872a10941f4893d002e0a0466740578192061c12280cf000e09e4390835709fa0c7c138803300ae267447289a91a4a3c440ce8092800f014c0078839000e0164310811b09fa0014026c76710720c4c37785ff0f5e01346e340598036014a003c053107209140c380c9001e06fc33b8065000e13f401d86210a8201642e487dd0f2e2674265912a80b3003c0298187048a20e40df8065000e13f401d85410cee01646ee832880b3003c0298187048a20e40df8065000e13f401d80c900f20b5404d808d042e371c0b0805880770e5401d4007819219dc16a831f00660ec4801896313521fe44ce925d03f6001c4424065830e06fc33b8783048a032438f872d00ca1504046832904020c7449c82fc811b1e3c02940658192061c395872d0cee014c3228245001e152c1ca803b09fa0c7c01989631352497403280a70652080450083f11c3e235c3ff808d110615c436340a7823a014a046c0c9048a13f41d8831f05aa0a444ca816911ae23bc4418f6506d6150c2a281e307ea014202cc07301a20c7433b808d015a23944b18058811b1ee4440893911da259c02cc9a901ea15d40e24053801e061c122800100a609e402c87bf037d016606482f3061e14044ce8d2517f207ec3908ee10cee265c47a85bf05aa152c0798541185a254c21f8885015e05f2029c035000304b40678245001e00dc000805906f6030427e831d01a603240c382790e4200dc06782f3022602340d6805313522f7c3ef87dd075616e40ac8503073a24f41c98b85083d014e3ff87fb0d6a0fac029408d8192061c13c87210b7e0062029c755117e014c0d687110c2a107a02cc001006e033c17982450192003c0618187037e016427e8677006e033c17980c905aa152c08c872d0e561a3c04689ab1352236c6618bdf1b7e0434445831d12720cf42a0929b0f9e029a046c7ff07d6031c1dc85d5063a308a02cc0cf021e0322000c245030e003c04680c904f21c8401b80cf05e60b542a58115133a267c4cb89a11a4a236c6618c4900b234345dc895105b6054418e82cb1a82000410084090d2e0cf41dc87b3054a093405f81d0800305446a081cb11660714467831d06ae1c8408b81810f260d74290824d01f203f42ea8001054a08942a18fe0822b032413c83570e420b542a588d50ba636fc03980ed00b622bc4858115135626b46928cc31a1a0c7408f82011a91047e468811f0f16357417d411f8ebe04a40c083f906b10456064827911aa0b542e98dbf01da0b2a046c037019e0bcc12281870192003c04680c38d66047c27e80c301471e0c08a899717721ffc1f580a70b7e150405140c38d661e0c0c380c905aa1c7c03887670b7e150438a84af0b3e250448088cb189226a44d082db0ff636fc061897118961d9208fc0cf02370914060c02b0191023612280c90a9606fc33b80c1011a046608a899717721ffc1f580a70b7e150418e8fe0822b1f746c185b90075023633b808d132e2ee43ff83eb014e15044a1408d81921cac396838b0cee0b546df807311820c74068828d022a26ac4d48885069a07ec04641158c3635040e240c78f06031c0534113847e1dec1fe829b1e69043e01988e500ba1adc80740c7818618442df872b0e5a))) (q (ReplayFast.packedGroup 6 0x1d40328061011202a407083bb02bd021e03a806500c2022404380a90be202940708563097209dc367845080ef0b240718ff10502037403e807681cb01d405c840101ce018c6b380dc817f01d405f83ff02a903461fe829b01a102a605480dc8003048c0004045808a0002071c125000103860a28000814b029400040dd85320002001c00303d1036e10e800081af000c088406180c2000206ac0ef00010096012800081a739dc00040d19e820002063c1010001025604a8000818b31bc00040c38346000205fc1e1000102ee1bf800081732f6400040b598b60002043c087000102be3ba80008113022400040a984d20002053c8550001027e97e800081374a5c000409980060b9204bd1fb0001024684a8000811b25b400040859f320002041c3d3000101f6071800080f72ccc00040798696000203ac3bf000101be10d800080db0864000406586da000202fc36f0001017600080e10b164a5c2b583cb079a118c0358e5f041e056c1c4401d80020dbc1df830f17b210047a08ff701320d4421880dd0386007202dc7790726269a009c001010e004a021c0430001015e15b800080ab08f4000405383ba0002002c839000901368ed8000807b00043748662805f000469786a70d5e39dc82e856d0ace02140488345068e12e4017403380020dbc2c3827c805f0354426402b992e0002009c013011100a600080130e2e036c7fb913f01c6035c0424023800202ac044401380d20f34017400580020014043878e8023000407082ec801f0d2400040078006001a006c0970001002e2ec8efa8013000c4b9816f1259001e2df841a80070cbc000c12d002200043df800300020024200830f037e001c2a082450192002c031800d04a2171400780b900261dfc66740138b22073c412830f179a0c5c201866f207a00f427280fa801f094418e821718fa03e44928b3b18860b4c441400d80120004200800300c60924003400989fa06fc003800300120944122831f01920ec4000830f0b8a004c10b803311ca002c13c82d507f625cc061867d0cfe2674062822701720ca4223823116da0fb41f7830101690026000800301920914019893311ca0ec418f830f037e001c2a082d517c64174004821701f2008c5b782571f6a0fbc11a82af1915002639f8825037e073c004832916da0fac40384710d5d0026412830d035249cc6d282288007001c3418001061e002c13c824505aa032417985bf00120944007838b006e000c65b80ba800700dc128853b01920bcc2df82d5138201d48c88b5b0006429c3cb8933129a132c111843f1fca0c841a140038e4e1ca402d890b08be003421e80a90005003e000830f0012094429d80c905e616fc0038683048a13f41b2803305b22674499894d1a4e00a2004c00700020c3c17981bf0012091400783290056085c00a8b65011900ae00082f3061e003c2c5847119f2288c07f8ef700d2137c0bd400f861e03242208b53042e1c7c8538d4e8013001c000830f01920bcc2df800b037e09e412282d509fa0d9418f80331c3e26744cb897b03ea23d401b80f30a8230b469b84af110a04fc0a0867d0cfe11c412a82270f321ab4180871f0db21c043c5829f06520be40844007837e002c0078053030e05dc00582790002091400384fd0cee0c3c2a0831d01921c845d98453055a0ca42008825001222144ce8fe10fbe16e41d582968013161c0b183ab00dd001e06487210cee0c3c18f83b10a8222145d987b9133a114c47087e3067616e405e85830add000600580cf04f2091416a80c900ba1acc0038683000200ac1c5862100aa094418e80090106013202ac00701620172026c5c50a761acc05387fb0e4e1ca44d589a9021604344428901080e226c12c859f127a11240c5837d0d01002618e80830b8a14ec3ae875f0eaa101c47289a9033a04a403e8897013626744cb888511ea09642cf814308920024340402b8002033c12280c901d613f2000c00700ba0004015807920fa01341aa8054809b01e483e873f1dee10bc04f402b80ba1acc00580cf04f20914064835f09fa092c18f803311ca26a402b8f1102a201f409c88b5113600ac71881e7039215cc897400780be0b54064800b04f2001c1b98001019e0174122818700da085c02684fd063a1c84198801901f215042e585c900ca3da44d588db1986221412b8fb5062201ea032c6210a820c7435982d501921d543af875d0f0e01944d58cc3189222144b080f50cf202ba032c6210e421ffc03283eb01da22fc46a83b704060a1415889a280bf03240058279000e0dcc0078001019e0174122806d042e013402c84fc80bb002c0678279048a0b5406481bf0eae0174128853900be341431085c51352029c07489010e3e1c9c39483b90b3e01cc2578c7723e20c742788ca9096101e61cc873d04160d54175405f848a002c13c80cf00ba094403c84fd0a7206fc3ab80d30002191416a80c900be0ca4223831d046207cc0418bd7048e19fc1fc80b512fa26744d58de10136054405f40b5998632fc7da81ed0d9102061cc808080bf017c217808120fa01ac04fc1530a4a022a040c73d042901e60df82d501920c7c01983b11352015c78881510426267446d8e87067619f433f80c500a1018e1e08dc280bb033c00580d300020174031832900f2085c0df800b01a6033c13c8245088a) (q (ReplayFast.packedGroup 6 0x405f80cb01e224f400b81d31436016c1c9843701be1c741cf812a800f000c06482d5000a003c12884fd019e061c390800d06f60ca429c80a103360fc40038645002626ac4d489ad198622145ef88f11a1a19e433d874f014a002c77e88c103ca03b414580fd072e40b41ad813d04a600b2009c00301920b5400283f1001a0dec0c387210652028429c8d4102a207141098011123e267c4cb8d2519862214686832b0cf205e4816835b04a6093c3c9869d08b6148a003c251000e0bca007c0050006032416a800f09fa033c0c38721001a0dec194819b07e202843108019195a3ecc68385cb0b9226a433c867b076601cc478813b11823bba007c4fd019e066c0078217013604b2007c0030192001416a854b030e1c84006837b065203e41b48e3103de239466182f312b22f7c4d583950fba1f7c5988c911a82417c02481290c1602f43d982a5060e0f3a006c0090f7e0024006803d02590036067800d0026094409680c9001e41044ce8c490086085c31089d4802700340098009030e030c10b802105e6021c096401381920034067800f09fa004c12885c51871004e27e800d030e033c1f8801305e6014c22b8216802700140648c3d0a010036067812d001203240078043042e03e4006808b00c20bcc1288ead1fdd0036004800d0192010c10b80f9030e092c27e80130336094429c8015166226ac4d48d27189222145ef89930afa219c486804b0149005600282510a72085c07c81870ebe1d740088cc31892221481681b700621e52008c00501920b544ce89ab1a82084a007c0050192002438f8721015e061a006c6b3001304b40fe81bf001a007400280030d060ca41188447061e00241288011104a003c10b801500ea100406880630139005606482d5000a03e41b485c50a8208c427e80a7202219fc33e88e511d223ac5de80b31a1a229c65382270c462e7c1a1830100a208dc26782f70f19003e412805f039e02540078083012211bc13584df1dee1e62007c00304ce003a008c00501920b54187832904620024128844705e600dc008821706d203e400a885b126e24ec62489730e9e22f4476816d1ffe404404c4011800a000c341844706520c3c083805f002201d405c840101a20094062806900f202dc18b80670862070c00f401181920bcc12885c50a8213f40cd80f70022030409990a70076267433f8933129a3b04693829d0686329a008c2d5000a032407b82510b8a1ca439380230cfe04ec61689411202232c6938c49129a268479d92c68013001406482d50a82002400882f3006e085c2df8caf06d203e4499893b1892216c85388ed129e1ca43939011037602643f04023800a032416a87270e521c7c29d85bf17ae0fec44287550eb60ed44a0871501da12bc06c859e803b06fc0068329046207f418781870cee15040118027003a085c1b480f901ca029a00ec005000603240fe830f037e00340c386770046009c12885c50a821c84223801d00be066c0208e51132e07d43f183ab001d009e1948231061e15042c180ab016a0354035821706d203e4053840100c5008e00280c90006061c390830f05e616fc01080cd042e00740cd400d83fa008c064800d04a20c3c2e2806d00ca003c02283ab017a3f243f04023837e061c33b81fd000a03243908065061e010c10b802105e6008c12885c502661f740cd899d00ea349c04f4021800a03242808d9300290026001840b08e2160c01780d31dee417403e856e800b09e4001c12d0006002405480850125000e01a82d50192001412882f30b9e02a400486e30f06033c01b85391236000c7e58933129a349c16d86a518c60a740f84009801204b200dc7b50d29002601380c901521bb400d8621001220e400282510b8a14ec3b3803f1aa60ca41858029042e27540d9893309fa240401085a1048604dc837828100f500a641c80a90ece011c39c86ed0a660132004c0350192001401b82f30012094400d85c50a76061c3c180cf045a07dc853817507ee27544a689a904b9002605487670e3e002441c80468013032416a8035019e061c395872d000a094400d85c50a7602a4359878305e6184406b8d27000e023c1c589970011006e0968029003602a2014c0c905aa001412882f30b9e0c3c06781870052085c01b89d51892000a014c0c9000a094417985cf061e033c083805f0a7201fc65180bd000e01d403c4007819214e42e784fd033630dc34489a8800b02a40588035025a001c00280a9107200a43b3802100ed00a600380a900b20012003c12d01920b5417980cf0052085c00380c9006e0bcc00280cf01521acc03880a2800b04b40158005015100ae015832905e613f40678029042e0da4397402b80aa04b2014c12d006a032404b84fd01b60bcc05480cf00aa00a42df8611192226a45ef90a70fc21c7c1d58767025e031a014c0c900aa025c27e80cf07e2036c01480371a0e0eac015402981521c7c3b3802880ab0154054c03503f9029e27e819b1d464042003c0151892001a052c0c905aa061c0058efd00e5026e015809b079a0242046c0751dee18540534085807a05c437187330ece070414480010e2a1b5c6e58b27035d01be04683a30742054c91d406980d201bc042408b81a200040458615085e016c140408980c6359c0564077859201dc06e807d1b8d00860a3802080c3) (ReplayFast.packedGroup 4 0x487bf019e04b416a80c9000a01d400086210a82000c12885c501ae349c62489d5042e017c9458078800700040028003012e085c07c8ba312920fac3aa808d01c5000600480c9000a01d4001800101161c7c39e8ef70e7e0bcc01b806f02a601341f583ff050232c4081839300ae3f14242838d132e3fbc128400580121efc09680cf09fa0fc400280070016032400482510b8a14ec00186e71f9632b2005c003001a0ca401981b3042d001e00280cf09fa0024001800d06521b9c0588081017609440268539042e0da45b4847f0c52330c008400585e6033c27e80090192000c37380b104a22e4c61b400380061efc0044003800a0b54064800304a2002c0678187001a0ca43108038800704b400180c9000a0024067800b000e188400782f30b06061c390800d06f60ca404b8217009e0da400983eb050232b47e284830a5226ac4ab84a51986114c00d8b6e802701d4044400f800a032400381870a02265c06480cf0b7e15043e980750259002e005812d001200140648251000e033c0c3872101160bcc2e78fef133a265c4d080371a4e31245dc89510a721a9416d87fb0aae063432681c50f0a05ac44e81908017002400381ad00ba04b40048003000e003402c807501a2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h43 h44 h58 h59 h60 h61 h64 h100 h117 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u36 := (R u100 Z1799 100)
  have u107 := (R u43 Z2170 43)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471313 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3235 u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3944,Z860,Z860⟩,Z1564,Z2377⟩,⟨⟨(R u71 Z302 71),Z3403,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,(R Z4029 u60 60),Z1002,Z1002⟩,(R u100 Z1775 100),(R Z2511 u53 53)⟩,⟨⟨Z501,Z3620,Z501,Z501⟩,⟨Z1190,Z4145,Z1190,Z1190⟩,(R u7 Z1976 7),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z674 70),Z3830,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1422 u91 91),(R (R u43 Z2196 43) u59 59),Z2857⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3298,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3967,Z895,Z895⟩,Z1623,(R u43 Z2394 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3472,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,(R Z4050 u32 32),Z1057,Z1057⟩,(R u100 Z1844 100),Z2580⟩,⟨⟨Z565,Z3690,Z565,Z565⟩,⟨(R u57 Z1225 57),Z4167,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2025,Z2764⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1476 u89 89) u125 125),(R Z2299 u61 61),Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3987,Z937,Z937⟩,(R u1 Z1649 1),(R Z2433 u107 107)⟩,⟨⟨Z425,Z3517,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u117 Z1892 117),Z2613⟩,⟨⟨Z599,Z3737,Z599,Z599⟩,(R Z1295 u58 58),(R u57 (R u43 Z2076 43) 57),(R u117 Z2787 117)⟩,⟨⟨Z768,Z3904,Z768,Z768⟩,Z1509,Z2333,(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z975,(R Z4009 u60 60),Z975,Z975⟩,(R u100 Z1720 100),Z2475⟩,⟨⟨Z463,Z3570,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4117,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1941 70),Z2660⟩,⟨⟨Z633,Z3784,Z633,Z633⟩,(R (R u27 Z1348 27) u59 59),Z2156,Z2823⟩,⟨⟨(R u1 Z802 1),Z3926,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1529,Z2357,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u123 Z3243 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3948,Z872,Z872⟩,Z1576,Z2381⟩,⟨⟨(R u71 Z310 71),Z3415,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1009,Z4034,Z1009,Z1009⟩,(R u100 Z1826 100),Z2547⟩,⟨⟨Z528,Z3639,Z528,Z528⟩,⟨Z1196,(R Z4150 u60 60),Z1196,Z1196⟩,(R u71 Z1991 71),(R u100 Z2693 100)⟩,⟨⟨Z682,Z3839,Z682,Z682⟩,(R Z1426 u91 91),(R u100 Z2263 100),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3302,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z900 27),(R Z3973 u60 60),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1628,(R u43 Z2399 43)⟩,⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4056,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1849 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z570,Z3710,Z570,Z570⟩,(R u57 (R u27 Z1232 27) 57),(R u100 Z2042 100),Z2768⟩,⟨⟨(R u71 Z723 71),Z3882,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1480 u89 89) u125 125),Z2306,Z2907⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3321,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z950 u91 91),Z3993,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1659 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z437,Z3524,Z437,Z437⟩,⟨Z1110,(R Z4091 u32 32),Z1110,Z1110⟩,(R u6 Z1909 6),(R Z2619 u59 59)⟩,⟨⟨Z607,Z3756,Z607,Z607⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2083 57),Z2792⟩,⟨⟨Z777,Z3908,Z777,Z777⟩,Z1513,Z2337,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z4013,Z979,Z979⟩,Z1725,Z2481⟩,⟨⟨Z471,Z3577,Z471,Z471⟩,⟨(R u71 Z1150 71),Z4122,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1949 70),Z2677⟩,⟨⟨(R u6 Z642 6),Z3791,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1383 27),(R (R Z2166 u105 105) u122 122),(R u117 Z2834 117)⟩,⟨⟨(R u1 Z811 1),Z3932,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2361,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u123 Z3256 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3957,Z878,Z878⟩,(R Z1585 u91 91),Z2385⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3437,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4040,Z1035,Z1035⟩,(R u100 Z1833 100),Z2557⟩,⟨⟨(R Z549 u44 44),Z3645,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1204,(R Z4155 u60 60),Z1204,Z1204⟩,(R u71 Z1999 71),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z694 7),Z3861,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),(R u100 Z2267 100),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3306,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z907 27),Z3977,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1634,Z2412⟩,⟨⟨(R u1 Z386 1),Z3500,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1079,Z4061,Z1079,Z1079⟩,(R (R Z1875 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨Z577,Z3716,Z577,Z577⟩,Z1275,(R u100 Z2049 100),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z730 71),Z3886,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R (R Z2325 u105 105) u125 125),Z2911⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z955,Z3999,Z955,Z955⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z448,Z3546,Z448,Z448⟩,⟨(R u7 Z1122 7),(R Z4096 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1920 6),(R u123 Z2638 123)⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,(R Z1321 u122 122),Z2126,Z2797⟩,⟨⟨Z786,(R Z3914 u32 32),Z786,Z786⟩,Z1518,Z2342,Z3096⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z4018,Z986,Z986⟩,(R u100 Z1733 100),Z2485⟩,⟨⟨(R u27 Z477 27),Z3591,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1156 71),Z4136,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1958,(R u100 Z2681 100)⟩,⟨⟨(R u6 Z651 6),Z3820,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,(R u43 Z2181 43),Z2839⟩,⟨⟨(R u65 Z830 65),Z3936,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),Z2366,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3292,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3963,Z886,Z886⟩,Z1616,(R u43 Z2389 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3445,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1043 117),(R Z4045 u60 60),(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u100 Z1839 100),(R Z2565 u58 58)⟩,⟨⟨Z557,Z3665,Z557,Z557⟩,⟨Z1213,Z4163,Z1213,Z1213⟩,(R u71 Z2004 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1456,Z2276,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3310,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3981,Z921,Z921⟩,Z1638,Z2424⟩,⟨⟨(R u65 Z405 65),Z3509,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u117 Z1884 117),Z2604⟩,⟨⟨Z586,Z3722,Z586,Z586⟩,(R Z1291 u58 58),(R u57 (R u43 Z2067 43) 57),(R u117 Z2783 117)⟩,⟨⟨Z746,Z3900,Z746,Z746⟩,Z1500,Z2329,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3335,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z969,Z4003,Z969,Z969⟩,Z1701,Z2469⟩,⟨⟨Z454,Z3564,Z454,Z454⟩,⟨(R u7 Z1129 7),(R Z4101 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1925 6),Z2647⟩,⟨⟨Z622,Z3776,Z622,Z622⟩,(R (R u27 Z1344 27) u59 59),(R (R Z2141 u44 44) u58 58),Z2812⟩,⟨⟨Z792,Z3922,Z792,Z792⟩,Z1523,Z2348,Z3158⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z994,Z4024,Z994,Z994⟩,(R u43 Z1760 43),(R u57 Z2496 57)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3602,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨Z1176,Z4140,Z1176,Z1176⟩,(R u7 Z1968 7),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z667 70),Z3826,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u117 Z2844 117)⟩,⟨⟨Z849,Z3940,Z849,Z849⟩,(R u27 Z1553 27),Z2371,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3236 u59 59) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z863,Z3945,Z863,Z863⟩,Z1569,Z2378⟩,⟨⟨(R u71 Z303 71),Z3408,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4030,Z1003,Z1003⟩,(R u100 Z1778 100),Z2541⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3632,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨Z1191,Z4146,Z1191,Z1191⟩,(R u7 Z1977 7),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z676 70),Z3833,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u91 91),(R u100 Z2260 100),Z2859⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3299,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3968,Z896,Z896⟩,Z1624,(R u43 Z2395 43)⟩,⟨⟨Z368,Z3475,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4052,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1846 100),Z2583⟩,⟨⟨Z566,Z3696,Z566,Z566⟩,(R u57 Z1226 57),(R Z2033 u36 36),Z2765⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1477 u89 89) u125 125),(R Z2301 u61 61),Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z3988,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1650 1),(R Z2434 u107 107)⟩,⟨⟨Z428,Z3519,Z428,Z428⟩,⟨(R u70 Z1102 70),(R Z4087 u60 60),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u117 Z1895 117),(R Z2615 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3739,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,(R u57 (R u43 Z2078 43) 57),(R u117 Z2788 117)⟩,⟨⟨Z771,Z3905,Z771,Z771⟩,Z1510,Z2334,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3352,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z976,(R Z4010 u60 60),Z976,Z976⟩,(R u100 Z1721 100),Z2476⟩,⟨⟨Z466,Z3572,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4119,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨(R u6 Z635 6),Z3786,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1375,Z2158,Z2824⟩,⟨⟨(R u1 Z804 1),Z3927,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1530,Z2358,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u123 Z3244 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3951,Z873,Z873⟩,(R Z1581 u91 91),Z2382⟩,⟨⟨(R u71 Z311 71),Z3417,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4035 u32 32),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1828 100),Z2548⟩,⟨⟨Z529,Z3641,Z529,Z529⟩,⟨Z1198,Z4151,Z1198,Z1198⟩,(R u71 Z1993 71),Z2695⟩,⟨⟨Z686,Z3840,Z686,Z686⟩,Z1428,(R u100 Z2264 100),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3303,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,(R Z3974 u60 60),Z902,Z902⟩,Z1629,(R u43 Z2401 43)⟩,⟨⟨(R u1 Z377 1),Z3491,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4057,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1850 100),(R Z2590 u113 113)⟩,⟨⟨Z574,Z3712,Z574,Z574⟩,(R u57 Z1234 57),(R u100 Z2043 100),Z2770⟩,⟨⟨(R u71 Z726 71),Z3883,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2311,Z2908⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3323,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z951,Z3994,Z951,Z951⟩,(R u65 Z1670 65),(R Z2457 u44 44)⟩,⟨⟨Z440,Z3534,Z440,Z440⟩,⟨(R u7 Z1116 7),(R Z4093 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1912 6),(R Z2620 u59 59)⟩,⟨⟨Z609,Z3758,Z609,Z609⟩,(R (R Z1318 u89 89) u122 122),Z2117,Z2793⟩,⟨⟨Z778,Z3911,Z778,Z778⟩,Z1514,Z2339,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z980,Z4014,Z980,Z980⟩,Z1727,Z2482⟩,⟨⟨Z472,Z3578,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4132,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1950 70),Z2678⟩,⟨⟨(R u6 Z644 6),Z3792,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R (R Z2167 u105 105) u122 122),(R u117 Z2835 117)⟩,⟨⟨Z814,(R Z3933 u60 60),Z814,Z814⟩,Z1534,Z2362,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3958,Z880,Z880⟩,(R Z1586 u91 91),Z2386⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3439,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1037 117),Z4041,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u100 Z1835 100),Z2560⟩,⟨⟨(R Z550 u44 44),Z3651,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1207,Z4156,Z1207,Z1207⟩,(R u71 Z2000 71),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),Z2268,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3307,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z3978,Z911,Z911⟩,Z1635,Z2416⟩,⟨⟨Z391,Z3501,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1879,Z2594⟩,⟨⟨Z578,Z3718,Z578,Z578⟩,Z1277,Z2051,(R u117 Z2780 117)⟩,⟨⟨(R u71 Z732 71),Z3895,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R Z2326 u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z956,Z4000,Z956,Z956⟩,Z1693,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z450,Z3547,Z450,Z450⟩,⟨(R u7 Z1124 7),(R Z4098 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1921 6),Z2639⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,(R u27 Z1325 27),Z2135,Z2805⟩,⟨⟨Z787,Z3917,Z787,Z787⟩,Z1519,Z2343,Z3097⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3382,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z988,(R Z4019 u32 32),Z988,Z988⟩,Z1736,Z2486⟩,⟨⟨(R u43 Z478 43),Z3593,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1158,(R Z4137 u60 60),Z1158,Z1158⟩,(R u7 Z1962 7),Z2682⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R u43 Z2183 43),Z2840⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3937,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,Z2367,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3293,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3964,Z889,Z889⟩,Z1619,Z2390⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3446,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1045 117),Z4046,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u100 Z1841 100),(R Z2566 u58 58)⟩,⟨⟨Z560,Z3666,Z560,Z560⟩,⟨Z1214,Z4164,Z1214,Z1214⟩,Z2005,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3875,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,Z2280,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3311,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3982,Z925,Z925⟩,Z1639,(R Z2429 u107 107)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3510,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u117 Z1886 117),Z2606⟩,⟨⟨Z590,Z3724,Z590,Z590⟩,(R Z1292 u58 58),(R u57 Z2070 57),(R u117 Z2784 117)⟩,⟨⟨Z752,Z3901,Z752,Z752⟩,(R Z1502 u32 32),Z2330,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z4004,Z972,Z972⟩,Z1710,Z2470⟩,⟨⟨Z457,Z3566,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4114,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1935 70),Z2648⟩,⟨⟨Z625,Z3778,Z625,Z625⟩,(R (R u27 Z1345 27) u59 59),(R Z2142 u58 58),Z2813⟩,⟨⟨(R u1 Z795 1),Z3923,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,Z2351,Z3178⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4025,Z998,Z998⟩,(R u43 Z1763 43),(R u57 Z2497 57)⟩,⟨⟨(R u43 Z487 43),Z3603,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R Z1184 u32 32),Z4141,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u7 Z1971 7),Z2686⟩,⟨⟨(R u70 Z668 70),Z3827,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1419,(R (R (R u43 Z2193 43) u44 44) u59 59),(R u117 Z2845 117)⟩,⟨⟨Z854,Z3941,Z854,Z854⟩,(R Z1558 u32 32),Z2372,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3237 u59 59) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z868,Z3946,Z868,Z868⟩,Z1570,Z2379⟩,⟨⟨(R u71 Z308 71),Z3410,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,Z1784,Z2544⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3633,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨Z1193,Z4147,Z1193,Z1193⟩,(R u7 Z1978 7),Z2691⟩,⟨⟨(R u70 Z677 70),Z3835,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1424 u91 91),Z2261,Z2862⟩⟩,⟨⟨⟨Z35,Z3300,Z35,Z35⟩,⟨Z898,Z3971,Z898,Z898⟩,Z1626,Z2396⟩,⟨⟨(R u1 Z370 1),Z3479,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4054,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1847 100),Z2586⟩,⟨⟨Z567,Z3707,Z567,Z567⟩,(R u57 (R u27 Z1229 27) 57),(R Z2034 u36 36),Z2766⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R Z2302 u61 61),Z2905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u91 91),(R Z3989 u32 32),(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1653 1),Z2435⟩,⟨⟨Z431,Z3521,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1900 u69 69),(R Z2616 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3746,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1309,(R u57 (R u43 Z2080 43) 57),Z2790⟩,⟨⟨Z772,Z3906,Z772,Z772⟩,Z1511,Z2335,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3353,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,Z4011,Z977,Z977⟩,(R u100 Z1722 100),Z2478⟩,⟨⟨Z468,Z3574,Z468,Z468⟩,⟨(R u71 Z1146 71),(R Z4120 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1377 27),Z2161,(R Z2829 u53 53)⟩,⟨⟨(R u1 Z806 1),Z3928,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1531,Z2359,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u123 Z3254 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,(R Z3953 u32 32),Z875,Z875⟩,(R Z1582 u91 91),(R u43 Z2383 43)⟩,⟨⟨(R u71 Z312 71),Z3432,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4037,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1830 100),Z2551⟩,⟨⟨Z530,Z3642,Z530,Z530⟩,⟨Z1200,Z4152,Z1200,Z1200⟩,(R u71 Z1994 71),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z688 7),Z3841,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,Z2265,Z2882⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3304,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z903 27),Z3975,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1630,Z2410⟩,⟨⟨(R u1 Z379 1),Z3495,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4059,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1851 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z575,Z3713,Z575,Z575⟩,(R u57 Z1235 57),Z2045,Z2771⟩,⟨⟨(R u71 Z727 71),Z3884,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2317,Z2909⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3324,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z952,Z3997,Z952,Z952⟩,(R u65 Z1673 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z442,Z3543,Z442,Z442⟩,⟨(R u7 Z1118 7),(R Z4094 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1915 6),(R u123 Z2625 123)⟩,⟨⟨Z610,Z3759,Z610,Z610⟩,(R (R Z1319 u89 89) u122 122),Z2122,Z2794⟩,⟨⟨Z781,Z3912,Z781,Z781⟩,Z1516,Z2340,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,Z4015,Z984,Z984⟩,(R u100 Z1730 100),Z2483⟩,⟨⟨Z473,Z3579,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4133,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1951 70),(R u100 Z2679 100)⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,(R (R Z2168 u105 105) u122 122),(R u117 Z2836 117)⟩,⟨⟨(R u65 Z821 65),(R Z3934 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1545 27),Z2363,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3261 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3961,Z882,Z882⟩,Z1614,(R u43 Z2387 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3441,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1039 117),Z4042,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u100 Z1836 100),(R Z2562 u58 58)⟩,⟨⟨(R Z551 u44 44),Z3661,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1210,Z4157,Z1210,Z1210⟩,(R u71 Z2002 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R u100 Z2269 100),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3308,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z913 27),Z3979,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1636,Z2418⟩,⟨⟨(R u65 Z396 65),Z3505,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),(R Z4077 u32 32),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u117 Z1881 117),Z2600⟩,⟨⟨Z579,Z3719,Z579,Z579⟩,Z1280,(R u100 Z2054 100),(R u117 Z2781 117)⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,Z1491,(R (R Z2327 u105 105) u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3331,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z962,Z4001,Z962,Z962⟩,Z1698,Z2462⟩,⟨⟨Z451,Z3550,Z451,Z451⟩,⟨(R u7 Z1126 7),(R (R Z4099 u32 32) u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1923 6),(R u123 Z2640 123)⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,(R u27 Z1328 27),(R (R Z2138 u44 44) u58 58),Z2806⟩,⟨⟨Z789,Z3918,Z789,Z789⟩,Z1520,Z2345,Z3098⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3384,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z989,Z4021,Z989,Z989⟩,Z1744,Z2487⟩,⟨⟨(R u27 Z480 27),Z3596,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1163,Z4138,Z1163,Z1163⟩,(R u7 Z1965 7),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z661 70),Z3824,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R u43 Z2185 43),Z2841⟩,⟨⟨Z845,Z3938,Z845,Z845⟩,Z1550,Z2368,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3294,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3965,Z892,Z892⟩,Z1620,Z2392⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3469,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1048 117),Z4047,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u100 Z1842 100),(R Z2567 u58 58)⟩,⟨⟨Z561,Z3670,Z561,Z561⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4165 u60 60),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z2011,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3876,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2283,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3314,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3983,Z928,Z928⟩,(R u1 Z1644 1),(R Z2430 u107 107)⟩,⟨⟨Z421,Z3512,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1889,Z2607⟩,⟨⟨Z592,Z3733,Z592,Z592⟩,(R Z1293 u58 58),(R u57 Z2072 57),(R u117 Z2785 117)⟩,⟨⟨(R Z760 u32 32),Z3902,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1505 u32 32),Z2331,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z4007,Z973,Z973⟩,(R Z1715 u36 36),Z2471⟩,⟨⟨Z459,Z3568,Z459,Z459⟩,⟨Z1132,Z4115,Z1132,Z1132⟩,(R u70 Z1938 70),Z2651⟩,⟨⟨(R Z627 u69 69),Z3780,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2143 u44 44) u58 58),Z2814⟩,⟨⟨(R u1 Z798 1),Z3924,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,Z2353,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z4026,Z999,Z999⟩,(R Z1769 u36 36),(R u57 Z2502 57)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3610,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨(R Z1187 u32 32),Z4143,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u7 Z1973 7),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z670 70),Z3828,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,(R (R (R u43 Z2194 43) u44 44) u59 59),(R u117 Z2846 117)⟩,⟨⟨Z856,Z3942,Z856,Z856⟩,Z1562,Z2374,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u123 Z3242 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z870,Z3947,Z870,Z870⟩,Z1575,Z2380⟩,⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1006,Z4032,Z1006,Z1006⟩,(R Z1798 u107 107),Z2545⟩,⟨⟨Z527,Z3635,Z527,Z527⟩,⟨Z1194,Z4149,Z1194,Z1194⟩,(R u71 Z1988 71),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z679 70),Z3837,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1425 u91 91),Z2262,Z2866⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3301,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z899,Z3972,Z899,Z899⟩,Z1627,Z2398⟩,⟨⟨(R u1 Z373 1),Z3483,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4055,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1848 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z569,Z3708,Z569,Z569⟩,(R u57 (R u27 Z1231 27) 57),(R u100 Z2038 100),Z2767⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1479 u89 89) u125 125),Z2304,Z2906⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨(R Z949 u91 91),(R Z3990 u32 32),(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1656 1),Z2437⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,⟨Z1105,Z4089,Z1105,Z1105⟩,Z1905,(R Z2618 u59 59)⟩,⟨⟨(R Z604 u5 5),Z3749,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1312,(R u57 Z2081 57),Z2791⟩,⟨⟨Z775,Z3907,Z775,Z775⟩,Z1512,Z2336,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4012,Z978,Z978⟩,Z1724,Z2479⟩,⟨⟨Z469,Z3575,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4121,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1947 70),(R u100 Z2676 100)⟩,⟨⟨(R u6 Z641 6),Z3789,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1378 27),(R (R Z2164 u105 105) u122 122),(R u117 Z2833 117)⟩,⟨⟨(R u1 Z808 1),Z3931,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1532,Z2360,Z3198⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 Z3255 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,(R Z3954 u32 32),Z876,Z876⟩,(R Z1583 u91 91),Z2384⟩,⟨⟨(R u71 Z313 71),Z3433,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1034 117),Z4039,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u100 Z1831 100),Z2554⟩,⟨⟨Z538,Z3644,Z538,Z538⟩,⟨Z1202,Z4154,Z1202,Z1202⟩,(R u71 Z1997 71),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,(R u100 Z2266 100),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3305,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3976,Z905,Z905⟩,Z1633,Z2411⟩,⟨⟨(R u1 Z385 1),Z3498,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),(R Z4060 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z576,Z3715,Z576,Z576⟩,Z1269,(R u100 Z2048 100),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z729 71),Z3885,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R (R Z2323 u105 105) u125 125),Z2910⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z953,Z3998,Z953,Z953⟩,(R u65 Z1679 65),(R Z2459 u64 64)⟩,⟨⟨Z443,Z3545,Z443,Z443⟩,⟨(R u7 Z1120 7),(R Z4095 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1918 6),(R u123 Z2637 123)⟩,⟨⟨Z612,Z3760,Z612,Z612⟩,(R (R Z1320 u89 89) u122 122),Z2124,Z2796⟩,⟨⟨Z784,(R Z3913 u32 32),Z784,Z784⟩,Z1517,Z2341,Z3095⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3378,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z4016,Z985,Z985⟩,(R u100 Z1731 100),Z2484⟩,⟨⟨Z474,Z3589,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4134,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1952,Z2680⟩,⟨⟨(R u6 Z650 6),Z3817,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R Z2169 u122 122),Z2838⟩,⟨⟨(R u65 Z824 65),Z3935,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),Z2365,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3291,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3962,Z884,Z884⟩,Z1615,(R u43 Z2388 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3443,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,(R u100 Z1837 100),(R Z2563 u58 58)⟩,⟨⟨(R Z552 u44 44),Z3663,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1212,(R Z4162 u60 60),Z1212,Z1212⟩,(R u71 Z2003 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),(R Z2272 u107 107),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3309,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z916 27),Z3980,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1637,Z2422⟩,⟨⟨(R u65 Z399 65),Z3508,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4079,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,Z2601⟩,⟨⟨Z580,Z3721,Z580,Z580⟩,Z1281,Z2061,(R u117 Z2782 117)⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,Z1499,(R (R Z2328 u105 105) u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3333,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z966,Z4002,Z966,Z966⟩,Z1699,Z2464⟩,⟨⟨Z453,Z3563,Z453,Z453⟩,⟨(R u7 Z1127 7),(R Z4100 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1924 6),(R Z2643 u113 113)⟩,⟨⟨Z619,Z3775,Z619,Z619⟩,(R u27 Z1333 27),(R (R Z2140 u44 44) u58 58),Z2811⟩,⟨⟨Z790,Z3921,Z790,Z790⟩,Z1522,Z2346,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z4023,Z990,Z990⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨(R u43 Z481 43),Z3598,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1170,Z4139,Z1170,Z1170⟩,(R u7 Z1967 7),Z2684⟩,⟨⟨(R u70 Z664 70),Z3825,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R u43 Z2188 43),(R u117 Z2843 117)⟩,⟨⟨Z847,Z3939,Z847,Z847⟩,(R u27 Z1552 27),Z2369,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3297,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3966,Z894,Z894⟩,Z1622,(R u43 Z2393 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3470,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4049,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1843 100),Z2579⟩,⟨⟨Z563,Z3689,Z563,Z563⟩,⟨(R u57 Z1223 57),(R Z4166 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2019,Z2753⟩,⟨⟨(R u7 Z706 7),Z3877,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R Z2297 u61 61),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3315,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3984,Z931,Z931⟩,(R u1 Z1647 1),(R Z2431 u107 107)⟩,⟨⟨Z424,Z3515,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4084,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u117 Z1890 117),Z2610⟩,⟨⟨Z596,Z3735,Z596,Z596⟩,(R Z1294 u58 58),(R u57 Z2074 57),(R u117 Z2786 117)⟩,⟨⟨(R Z763 u32 32),Z3903,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1508,Z2332,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z974,Z4008,Z974,Z974⟩,(R Z1716 u36 36),Z2473⟩,⟨⟨Z460,Z3569,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4116,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1940 70),Z2654⟩,⟨⟨(R Z628 u69 69),Z3783,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1347 27) u59 59),Z2154,Z2815⟩,⟨⟨(R u1 Z800 1),Z3925,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1528,Z2356,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3401,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z4028,Z1001,Z1001⟩,(R u100 Z1773 100),(R u57 Z2503 57)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3613,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R Z1189 u32 32),(R Z4144 u60 60),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u7 Z1974 7),Z2688⟩,⟨⟨(R u70 Z673 70),Z3829,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,(R (R (R u43 Z2195 43) u44 44) u59 59),(R u117 Z2847 117)⟩,⟨⟨Z858,Z3943,Z858,Z858⟩,Z1563,Z2376,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471313 ok2471313)
