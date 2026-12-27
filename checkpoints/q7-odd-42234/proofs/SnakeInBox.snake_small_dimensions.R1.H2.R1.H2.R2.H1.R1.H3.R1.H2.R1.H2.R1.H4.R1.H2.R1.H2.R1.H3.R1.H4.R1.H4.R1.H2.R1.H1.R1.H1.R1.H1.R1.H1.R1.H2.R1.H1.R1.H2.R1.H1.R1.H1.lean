import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (lf 128105521160329) (lf 1026937276964839618) (lf 131407277777123)) (node (node (lf 954848893111279762) (lf 139648178307096) (lf 954848893111279762) (lf 954848893111279762)) (lf 1369121227842879528) (lf 14027448523) (lf 69826438291503)) (node (node (lf 2214830107) (lf 126459138850916) (lf 2214830107) (lf 2214830107)) (lf 136901614297257) (lf 122610110881991) (lf 1720444884026638398)) (node (lf 12013887651) (lf 4228341815) (lf 69825364451359) (lf 3211559))) (node (node (node (lf 1679517) (lf 3342701) (lf 1679517) (lf 1679517)) (lf 12550791339) (lf 126458200121538) (lf 7047274597)) (node (node (lf 118208171548823) (lf 117659824472116) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 1728595) (lf 679987)) (node (lf 8117414157133615939732) (lf 94905178124558541550600218) (lf 119311374647448) (lf 3219847)) (node (lf 99517413531813) (lf 140200551866543) (lf 23623090256) (lf 3424565))) (node (node (node (lf 3422740499) (lf 3506553) (lf 3422740499) (lf 3422740499)) (lf 15906218155) (lf 14698520779) (lf 136355080093864)) (node (node (lf 119307280507029) (lf 138550679928886) (lf 119307280507029) (lf 119307280507029)) (lf 101716973740181) (lf 14430134419) (lf 140754200363224)) (node (lf 14966595743) (lf 846779546229620890) (lf 122610245066907) (lf 3260685)) (node (lf 56628540203047) (lf 4765294659) (lf 15504007363) (lf 3408193))) (node (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 15906480331) (lf 130857051963562)) (node (node (lf 10404368998033204142098) (lf 136353669906516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973036613654) (lf 119311307415701) (lf 208915598884924)) (node (lf 10805821596) (lf 8389107741) (lf 1135028616763703452) (lf 3227927)) (node (lf 1384489) (lf 1613893) (lf 128108474179749) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 5839118407) (lf 131407277777063)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 16040714443) (lf 16040911055)) (node (node (lf 4093911069) (lf 139653278580836) (lf 4093911069) (lf 4093911069)) (lf 136901614280857) (lf 118211661586583) (lf 140203773386943)) (node (lf 55528894275619) (lf 4228309039) (lf 140202699612375) (lf 3424553))) (node (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (lf 3288703019) (lf 1477237857751449668) (lf 7047274537)) (node (node (lf 118209782210711) (lf 1474612) (lf 118209782210711) (lf 118209782210711)) (lf 12282388627) (lf 5704933395) (lf 1728691)) (node (lf 4228128799) (lf 105016045559979) (lf 52232909905947) (lf 3293443)) (node (lf 810742502202319010) (lf 860289795624386718) (lf 1859683) (lf 3359031))) (node (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 14698504387) (lf 16040960171)) (node (node (lf 119309428007049) (lf 119859250413626) (lf 119309428007049) (lf 119309428007049)) (lf 103916265447573) (lf 1744981) (lf 1153058409375531192)) (node (lf 12819095703) (lf 4094124077) (lf 999920078253801626) (lf 3211535)) (node (lf 127004935774371) (lf 6644359235) (lf 1876069) (lf 3490115))) (node (node (node (lf 10182981046451145187346) (lf 92369177608216) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819243183) (lf 15906480325) (lf 1639370194458083372)) (node (node (lf 120407060603027) (lf 125358687682646) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841239) (lf 972894631594852500) (lf 141304224522429)) (node (lf 2885984291) (lf 103916399665309) (lf 6376087639) (lf 3408153)) (node (lf 57727649128485) (lf 55531042021443) (lf 1044961022799544484) (lf 3424599)))) (node (node (node (node (lf 2751668233) (lf 3539301) (lf 2751668233) (lf 2751668233)) (lf 1342097980676988962) (lf 56630687883331) (lf 131407143297191)) (node (node (lf 47832447049751) (lf 126455112319016) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 8781650092566125297862) (lf 140203773452495)) (node (node (lf 12684861595) (lf 139653412798566) (lf 12684861595) (lf 12684861595)) (lf 1116994424628740248) (lf 972895731106496662) (lf 140203706269886)) (node (lf 55528894341157) (lf 8523341855) (lf 140202699579599) (lf 3260715))) (node (node (node (lf 1695919) (lf 3506547) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 1477237857751433224) (lf 8121032745)) (node (node (lf 963870386419859607) (lf 102266795671606) (lf 963870386419859607) (lf 963870386419859607)) (lf 1482805) (lf 6107586627) (lf 25233924200)) (node (lf 6375596059) (lf 103916399583387) (lf 12765696389844702937114) (lf 3482023)) (node (lf 1026919682631073957) (lf 1144019320927797406) (lf 6913024067) (lf 3506487))) (node (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 5167996997) (lf 16040878283)) (node (node (lf 7969822186296669536392) (lf 136351925076026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571348) (lf 1531270608053633044) (lf 8523833435)) (node (lf 1318945) (lf 33539064504349) (lf 139103053766869) (lf 3326223)) (node (lf 100617059360931) (lf 13624713411) (lf 13134550210374361710628) (lf 3195211))) (node (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 5436465227) (lf 15906676909)) (node (node (lf 120409073901723) (lf 138552827412566) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552530070) (lf 1540282755446358086) (lf 140754468700348)) (node (lf 87650737709102135901454371) (lf 139100905971885) (lf 6376054863) (lf 3162395)) (node (lf 10920940892388331929608) (lf 55531042086981) (lf 61029808365639) (lf 3359067)))) (node (node (node (node (lf 368669) (lf 3457383) (lf 368669) (lf 368669)) (lf 11611234467) (lf 127008023044291) (lf 1044962122311188646)) (node (node (lf 87421443301523) (lf 139649252048936) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 663629) (lf 1007699)) (node (node (lf 14832378013) (lf 138555109113976) (lf 14832378013) (lf 14832378013)) (lf 33539064487963) (lf 119311441764505) (lf 17249042680)) (node (lf 125905424130211) (lf 69823216672799) (lf 1144036915530088606) (lf 3260721))) (node (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 113813212455107) (lf 136904835899561)) (node (node (lf 1261025489527685140) (lf 125356540198966) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387137825643986964) (lf 14295916739) (lf 141303956185305)) (node (lf 86441664369572614550798358) (lf 102816351084699) (lf 122610379350219) (lf 3227913)) (node (lf 56628003282983) (lf 175926021685280) (lf 1876195) (lf 3440955))) (node (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 7315497029) (lf 130857723248842)) (node (node (lf 50031738724379) (lf 119860995244116) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 121510330785941) (lf 2072701)) (node (lf 2214830105) (lf 4094074925) (lf 139103053717709) (lf 3277077)) (node (lf 819750800968704162) (lf 14161600707) (lf 130307497681093) (lf 3375445))) (node (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 5302214727) (lf 139104127590573)) (node (node (lf 981886983952629915) (lf 1785946) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974313) (lf 12617996332616565440534) (lf 69826438225983)) (node (lf 15235063971) (lf 1135011022429913244) (lf 8523603999) (lf 3408159)) (node (lf 128105521160359) (lf 125908377247941) (lf 13208364209916567371814) (lf 3318163))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 125358554316997) (lf 128108608643271)) (node (node (lf 954862087250813074) (lf 98967321215016) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524526761) (lf 14966989007) (lf 1648378493358686254)) (node (node (lf 1946378261) (lf 1867876) (lf 1946378261) (lf 1946378261)) (lf 136901614297241) (lf 122610110881943) (lf 141304358887647)) (node (lf 8338730055520019054755) (lf 4228341807) (lf 69825364418639) (lf 3227943))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (lf 12550758563) (lf 126458200178887) (lf 57731273498665)) (node (node (lf 118209782161559) (lf 119858847760436) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 5839167571) (lf 1666398938913718322)) (node (lf 1302559) (lf 94905178115550791936065562) (lf 136354006220952) (lf 3227907)) (node (lf 125905692598437) (lf 140200551866527) (lf 23623090208) (lf 3473717))) (node (node (node (lf 5570224147) (lf 3539321) (lf 5570224147) (lf 5570224147)) (lf 11879686309) (lf 120410416439491) (lf 136355080077480)) (node (node (lf 119307280507017) (lf 139650191573046) (lf 119307280507017) (lf 119307280507017)) (lf 103915996995733) (lf 14698569923) (lf 140754200363192)) (node (lf 10671579287) (lf 855786745484361882) (lf 122610245001371) (lf 3293453)) (node (lf 10846928735012546469922) (lf 5033730115) (lf 15504007331) (lf 3440961))) (node (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 14027432133) (lf 1941613)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579116744491030) (lf 121510330671253) (lf 208915598770236)) (node (lf 10805821592) (lf 68723570810925) (lf 1135028616763637916) (lf 3277079)) (node (lf 26940786663461) (lf 5704818755) (lf 130307497435301) (lf 3539285)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 6912860231) (lf 128108608413863)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 3691421747) (lf 14966972615) (lf 16040911023)) (node (node (lf 4093878293) (lf 1884262) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 122609976533143) (lf 140754603065566)) (node (lf 29140078370853) (lf 4228309023) (lf 122610245099679) (lf 3457321))) (node (node (node (lf 148439304618014) (lf 3359091) (lf 148439304618014) (lf 148439304618014)) (lf 3020251173) (lf 1477224662940811272) (lf 8121032805)) (node (node (lf 819742003801809042) (lf 136351522422836) (lf 819742003801809042) (lf 819742003801809042)) (lf 12550824099) (lf 6107619411) (lf 15168323762)) (node (lf 6375612447) (lf 105016045559963) (lf 12765696389844703002698) (lf 3350935)) (node (lf 1026915284316102818) (lf 1144019321196298414) (lf 6913040483) (lf 3408183))) (node (node (node (lf 12013707411) (lf 3309947) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 981897982156300482) (lf 15906660555)) (node (node (lf 6789122479188201341064) (lf 125356808634426) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 46734814781461) (lf 8523849851)) (node (lf 14966579351) (lf 4094124061) (lf 990912328639266970) (lf 3244303)) (node (lf 100617059377319) (lf 6644392003) (lf 55531981545509) (lf 3408201))) (node (node (node (lf 86321931657363) (lf 98966247473176) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 15906611405) (lf 1639378441399271468)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 100617327796375) (lf 990909030104334484) (lf 139104127525053)) (node (lf 3422871587) (lf 139100906021045) (lf 6376087631) (lf 3424537)) (node (lf 57727112224777) (lf 5704884293) (lf 1062975421309026468) (lf 3473751)))) (node (node (node (node (lf 145138219417609) (lf 3359079) (lf 145138219417609) (lf 145138219417609)) (lf 102816082665643) (lf 56630687948871) (lf 1071984270166999238)) (node (node (lf 10256632915856673923090) (lf 1376296) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959873587) (lf 1712209) (lf 140203773452463)) (node (node (lf 14832345243) (lf 2031736) (lf 14832345243) (lf 14832345243)) (lf 1116994424628641944) (lf 999917878962077846) (lf 141304359002361)) (node (lf 10773132750418941878306) (lf 69823216705591) (lf 140202699579551) (lf 3309867))) (node (node (node (lf 13825851550) (lf 3539315) (lf 13825851550) (lf 13825851550)) (lf 7315267629) (lf 1663051) (lf 136904835916005)) (node (node (lf 963870386419851410) (lf 116560447045686) (lf 963870386419851410) (lf 963870386419851410)) (lf 33538661720085) (lf 6107586579) (lf 3080313)) (node (lf 4228112407) (lf 105015911276715) (lf 12765696388194831515674) (lf 3514795)) (node (lf 1368103) (lf 4228358177) (lf 6913024035) (lf 3522871))) (node (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (lf 3288719403) (lf 7315497035) (lf 16040878251)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828761849185206420) (lf 186922681532436) (lf 8523833403)) (node (lf 2214846489) (lf 68723570860085) (lf 121510733455517) (lf 3178773)) (node (lf 127005338427555) (lf 14161584323) (lf 13134568224772871192612) (lf 3244363))) (node (node (node (lf 117108525670547) (lf 117657945423896) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 5436465223) (lf 16980484301)) (node (node (lf 120409073868947) (lf 139652339056726) (lf 120409073868947) (lf 120409073868947)) (lf 828762948696850582) (lf 1540282755446358038) (lf 139104060407996)) (node (lf 11208532131) (lf 139100905971869) (lf 8523604055) (lf 3195163)) (node (lf 101716168335525) (lf 117111747289283) (lf 61029808365607) (lf 3391835)))) (node (node (node (node (lf 630829) (lf 3506535) (lf 630829) (lf 630829)) (lf 12550774955) (lf 127008023109831) (lf 1071983720075411622)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 14027440332) (lf 1007667)) (node (node (lf 12684861589) (lf 139654620758136) (lf 12684861589) (lf 12684861589)) (lf 94902964506261946789871642) (lf 136903762043033) (lf 3162371)) (node (lf 99517413499043) (lf 105015911309487) (lf 1144036915530023070) (lf 3309873))) (node (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 13893214411) (lf 136355080093924)) (node (node (lf 1261025489527685128) (lf 126456051843126) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11363464594523139899412) (lf 14295916691) (lf 141303956185273)) (node (lf 10805829787) (lf 855787295844221098) (lf 122610379350171) (lf 3178765)) (node (lf 56628540153895) (lf 175926021586976) (lf 15369789635) (lf 3522875))) (node (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 14027432139) (lf 130857723248810)) (node (node (lf 50031738740763) (lf 125358553464916) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973036711974) (lf 117112149942421) (lf 68727732019261)) (node (lf 2214830105) (lf 4094074909) (lf 139103053717661) (lf 3293461)) (node (lf 1035923583082487970) (lf 15235342531) (lf 125909316706469) (lf 3391829))) (node (node (node (lf 117110136316053) (lf 1245208) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 6375989319) (lf 1135037413527748780)) (node (node (lf 981886983818403986) (lf 136354072559706) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974297) (lf 122610110882003) (lf 1720444884832075870)) (node (lf 11476983971) (lf 1135011022429847708) (lf 69825364451415) (lf 3391779)) (node (lf 128104447402121) (lf 116561924366530) (lf 13208337187768711561254) (lf 3375457))))) (node (node (node (node (node (lf 141841429446674) (lf 3539297) (lf 141841429446674) (lf 141841429446674)) (lf 8560118009301034123428) (lf 1630279) (lf 128108608643239)) (node (node (lf 954862087519248530) (lf 100066832859176) (lf 954862087519248530) (lf 954862087519248530)) (lf 11879694508) (lf 13893198023) (lf 1648386740299874350)) (node (node (lf 4093878299) (lf 136354743648356) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 122609976631495) (lf 141304358887615)) (node (lf 1351717) (lf 4228341791) (lf 69825364418591) (lf 3309863))) (node (node (node (lf 13691617436) (lf 3309935) (lf 13691617436) (lf 13691617436)) (lf 837765199746654370) (lf 5436399685) (lf 8121032807)) (node (node (lf 100615985488019) (lf 125356405981236) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 6107603027) (lf 1859795)) (node (lf 2214846491) (lf 94905178124557991190806554) (lf 136354006204568) (lf 3260675)) (node (lf 125906229469349) (lf 140200551833775) (lf 193520355377184) (lf 3506485))) (node (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (lf 12685025453) (lf 13893198019) (lf 16040960227)) (node (node (lf 119309428007063) (lf 116560715481146) (lf 119309428007063) (lf 119309428007063)) (lf 99517816152213) (lf 14698569875) (lf 140754200232120)) (node (lf 12819095707) (lf 1548349) (lf 999920078253867210) (lf 3326221)) (node (lf 10847144907794660253730) (lf 6644342851) (lf 1859779) (lf 3522881))) (node (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 15906513101) (lf 68726792429645)) (node (node (lf 120407194837147) (lf 139652204838996) (lf 120407194837147) (lf 120407194837147)) (lf 101717107957911) (lf 990910679573217476) (lf 141304224653533)) (node (lf 10805805208) (lf 68723570810909) (lf 1135028616360984732) (lf 3326231)) (node (lf 57727649128487) (lf 6778560579) (lf 1062977070778040516) (lf 3359063)))) (node (node (node (node (lf 13020446866) (lf 3424613) (lf 13020446866) (lf 13020446866)) (lf 8560118009301034107016) (lf 6912925767) (lf 131407143526567)) (node (node (lf 47832447000599) (lf 119858042454056) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 16040714439) (lf 17114718415)) (node (node (lf 10805813403) (lf 136354877866086) (lf 10805813403) (lf 10805813403)) (lf 833265998702641304) (lf 999917878962176198) (lf 140754603065534)) (node (lf 55528357437477) (lf 8523341879) (lf 140202699612367) (lf 3162411))) (node (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 1477237857080344584) (lf 66527500738601)) (node (node (lf 963857191877664914) (lf 138550545711156) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550824083) (lf 5839151171) (lf 2039929)) (node (lf 2080595991) (lf 103916399648939) (lf 12765570287405265141786) (lf 3416479)) (node (lf 1026919682362613922) (lf 1144019321196298398) (lf 6778806339) (lf 3424567))) (node (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 1679437) (lf 15906660523)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 186922681647172) (lf 8389615707)) (node (lf 14966841503) (lf 8389107771) (lf 999919527894007962) (lf 3260687)) (node (lf 127005338443943) (lf 97322144410151951708749891) (lf 13134568226422340206660) (lf 3424585))) (node (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 8707854109071898132676) (lf 16980484325)) (node (node (lf 102815008776339) (lf 1753174) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 990910679573102740) (lf 140754468831452)) (node (lf 6644097059) (lf 139100906021037) (lf 8523604059) (lf 3490073)) (node (lf 10920940892388331929636) (lf 6778626117) (lf 1062977070777794724) (lf 3490135)))) (node (node (node (node (lf 1245321) (lf 3408231) (lf 1245321) (lf 1245321)) (lf 11745468587) (lf 118211393151171) (lf 1071984270166999206)) (node (node (lf 10256777031044749778962) (lf 136350717116456) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691405347) (lf 5436465229) (lf 1144045712428351662)) (node (node (lf 10805813397) (lf 2064508) (lf 10805813397) (lf 10805813397)) (lf 1116994424494424216) (lf 999917328870719638) (lf 17249059068)) (node (lf 10773348923201055662114) (lf 69823216705583) (lf 1144036915530088654) (lf 3178801))) (node (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 4094009381) (lf 1486230763086635074) (lf 128108608659625)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 1387141674136125476) (lf 14430150867) (lf 25233924200)) (node (lf 6375596055) (lf 105015911276699) (lf 104576584825607806998102042) (lf 3547567)) (node (lf 56627600613411) (lf 4228259873) (lf 13060754226330580041762) (lf 3359035))) (node (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 5436448837) (lf 16040681643)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846776247694688404) (lf 119311307530389) (lf 8255135803)) (node (lf 2214846489) (lf 68723570860077) (lf 139103053766861) (lf 3195157)) (node (lf 127005875298467) (lf 15235326147) (lf 13134568226422339960868) (lf 3260747))) (node (node (node (lf 117110136283283) (lf 119856968712216) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 6376005711) (lf 16980484269)) (node (node (lf 837756402579759250) (lf 125358956118106) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 1540278906820018198) (lf 2089087)) (node (lf 11476967587) (lf 851282596235411612) (lf 6376054815) (lf 3244315)) (node (lf 92919941079177) (lf 125907840311491) (lf 61029808136231) (lf 3440987)))) (node (node (node (node (lf 147339658756124) (lf 3539303) (lf 147339658756124) (lf 147339658756124)) (lf 102816082649251) (lf 117661570228418) (lf 1908841)) (node (node (lf 118207768879251) (lf 102266661453876) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 1712334) (lf 811091)) (node (node (lf 14832345237) (lf 139654889193596) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550665770) (lf 136903762026649) (lf 3187075)) (node (lf 125905692565667) (lf 105015911309471) (lf 1144036915261587614) (lf 3375413))) (node (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (lf 11611234469) (lf 120410282221763) (lf 1117020816129425576)) (node (node (lf 1261025489527668744) (lf 1490998) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136010772) (lf 14698602707) (lf 141303956054201)) (node (lf 10805829783) (lf 855787295844221082) (lf 121510733439179) (lf 3195149)) (node (lf 56628003266595) (lf 175925887369248) (lf 15369789603) (lf 3350935))) (node (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 13758980293) (lf 130857723052202)) (node (node (lf 50031738707987) (lf 126458065109076) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973036711958) (lf 121510599237829) (lf 208915598884972)) (node (lf 270365) (lf 8389107765) (lf 1135028616763703500) (lf 3162391)) (node (lf 1035927981531660455) (lf 14161633475) (lf 130307766132933) (lf 3424597))) (node (node (node (lf 117110136348821) (lf 136349643374616) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 7449731143) (lf 1957999)) (node (node (lf 981886983952621714) (lf 138553095848026) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297269) (lf 119311441748167) (lf 1720444884832075838)) (node (lf 12013854883) (lf 1135011022027194524) (lf 52232909938719) (lf 3178789)) (node (lf 128105521160357) (lf 125358017388738) (lf 13208364209916567142438) (lf 3408225))))) (node (node (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 5839052867) (lf 131407277777095)) (node (node (lf 954862087519273109) (lf 102265856147496) (lf 954862087519273109) (lf 954862087519273109)) (lf 11879694504) (lf 14966972619) (lf 17114718439)) (node (node (lf 2214830101) (lf 138553766936676) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 122609976631447) (lf 141304358756543)) (node (lf 29139809902627) (lf 8523341883) (lf 122610245099727) (lf 3375401))) (node (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (lf 1417261) (lf 7047094341) (lf 66527500754985)) (node (node (lf 118209782145171) (lf 126455917625396) (lf 118209782145171) (lf 118209782145171)) (lf 12282388643) (lf 5704933443) (lf 1859763)) (node (lf 2214846487) (lf 105016045559987) (lf 1794139) (lf 3285391)) (node (lf 125906229502117) (lf 140200551833759) (lf 23622975520) (lf 3522869))) (node (node (node (lf 10134659219) (lf 3195259) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 14698537163) (lf 16040960203)) (node (node (lf 119307280490633) (lf 117660227125306) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447589) (lf 8043744303020015894674) (lf 136904768684216)) (node (lf 14966579355) (lf 4094124085) (lf 999920078253867162) (lf 3162383)) (node (lf 100616656707747) (lf 5033746499) (lf 1859747) (lf 3547567))) (node (node (node (lf 10182836931263069331474) (lf 3539327) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11879702695) (lf 14832738501) (lf 68726792429613)) (node (node (lf 102814874558611) (lf 119861129461846) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 990910679573217428) (lf 141304224653501)) (node (lf 2617548835) (lf 103916399665325) (lf 1826911) (lf 3375385)) (node (lf 26940786647049) (lf 46734412128323) (lf 1062977070778040484) (lf 3408215)))) (node (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 47834057990211) (lf 127008828350631)) (node (node (lf 47832446984211) (lf 125355600674856) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 16040845519) (lf 17114718383)) (node (node (lf 10537361557) (lf 138553901154406) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740264) (lf 999917878962176150) (lf 140754602934462)) (node (lf 55528894308389) (lf 8523341871) (lf 140202699612319) (lf 3244331))) (node (node (node (lf 1695903) (lf 3424627) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 1477237857751449608) (lf 7047258153)) (node (node (lf 963870386017198226) (lf 139650057355316) (lf 963870386017198226) (lf 963870386017198226)) (lf 6863008549520194945170) (lf 5839151123) (lf 25233924200)) (node (lf 4228112411) (lf 103916399648923) (lf 12765696389844703002650) (lf 3449251)) (node (lf 1026919682631049378) (lf 1144019321196232862) (lf 6778806307) (lf 3473719))) (node (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 5436448843) (lf 15906463915)) (node (node (lf 7969822190145161576596) (lf 1523770) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571364) (lf 186922681647124) (lf 8389615675)) (node (lf 8191210140627843104918) (lf 33539064504365) (lf 121510733455565) (lf 3293455)) (node (lf 127005875314855) (lf 13356277955) (lf 13134568226422340206628) (lf 3457353))) (node (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 1695823) (lf 15906676941)) (node (node (lf 120407194820755) (lf 136353804124246) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530086) (lf 1761367) (lf 140754468831420)) (node (lf 6644129827) (lf 139100906021021) (lf 6376087583) (lf 3522841)) (node (lf 10920940888539839889416) (lf 6778691653) (lf 1892455) (lf 3539287)))) (node (node (node (node (lf 1376393) (lf 3424615) (lf 1376393) (lf 1376393)) (lf 102815948431523) (lf 127007486173379) (lf 8781695141208057757862)) (node (node (lf 10256777044239291965458) (lf 138549740404776) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3691405331) (lf 663631) (lf 1007715)) (node (node (lf 12684894365) (lf 2080894) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 136903762043093) (lf 17249059064)) (node (lf 99517145063587) (lf 69823216705567) (lf 1004422578034032798) (lf 3244337))) (node (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 1486237360290627659) (lf 136904835915945)) (node (node (lf 18143619768341) (lf 119858981978166) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136125460) (lf 14698586323) (lf 25233924200)) (node (lf 6375858207) (lf 105015911211163) (lf 122610379350227) (lf 3383707)) (node (lf 30239724216359) (lf 175926021685296) (lf 15504023779) (lf 3391803))) (node (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (lf 4228259887) (lf 7315529805) (lf 15235375275)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 121510330785989) (lf 13946306041455445753914)) (node (lf 270367) (lf 68723570860061) (lf 139103053766813) (lf 3227925)) (node (lf 127005875364007) (lf 13624729795) (lf 128108474425541) (lf 3342667))) (node (node (node (lf 99516339658901) (lf 125354526933016) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 7449747535) (lf 139104127590605)) (node (node (lf 981871590655615122) (lf 126458467762266) (lf 981871590655615122) (lf 981871590655615122)) (lf 855784546461073558) (lf 1540282755446259734) (lf 69827243663455)) (node (lf 12013838499) (lf 1135011022429913260) (lf 8523604047) (lf 3277083)) (node (lf 128104447402149) (lf 125908377182403) (lf 13208364209916567371846) (lf 3490139)))) (node (node (node (node (lf 1417373) (lf 3309933) (lf 1417373) (lf 1417373)) (lf 11745452195) (lf 126457663250626) (lf 66527500755045)) (node (node (lf 100615985504407) (lf 116560312827956) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 1712332) (lf 811059)) (node (lf 14832607389) (lf 94905178124558541550665754) (lf 136354006221012) (lf 3195139)) (node (lf 125906229436579) (lf 140200551866551) (lf 6376005665) (lf 3391797))) (node (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 13758980291) (lf 128108541542568)) (node (node (lf 101715094462613) (lf 136351656640566) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740197) (lf 14430134467) (lf 136904835801273)) (node (lf 12819112095) (lf 855787295844155546) (lf 121510733373595) (lf 3244301)) (node (lf 56628540137507) (lf 1597507) (lf 1892579) (lf 3375425))) (node (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 14832738507) (lf 129757540335786)) (node (node (lf 10404224882845128286226) (lf 1736788) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396146124410372118) (lf 121510599237781) (lf 1711436586065690684)) (node (lf 270361) (lf 8389107757) (lf 995415378645057692) (lf 3211543)) (node (lf 1035927981531652258) (lf 8338874188302428700867) (lf 130307766132901) (lf 3473749))) (node (node (node (lf 810733705035423890) (lf 138548666662936) (lf 810733705035423890) (lf 810733705035423890)) (lf 3288703017) (lf 7449862223) (lf 69826438291535)) (node (node (lf 1286173) (lf 139652607492186) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 119311441748119) (lf 1720444884831944766)) (node (lf 15235080355) (lf 1564735) (lf 69825364451407) (lf 3162407)) (node (lf 128104447385737) (lf 125358554259650) (lf 13208364209366475784230) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c15a89c3134125be43289cf0999216e4ec84ce8e932aac35a47378b7e1962390c73710b6297a38fc0050e3e1c843a4896e96131fb440187b0960f1f9c428882c960b128c20683ef09e2257c2664b03853a2c062db86aa95ff057c35985a30e5f1cbc41d4afd868a1b8252cca5915bd2bee0c782bc95f302340af84f30fcb1f9439b87fb0b452bde0318adf0fb71f6c39687fd15eb057c2d14af3894613cc4efc9df0fc92bc6343870c95df295c41b47338fda02341c082930e661ec416e405780ae03da576c08d09e52b9e57382b695d7128c2664ae986022a8a573ca570f392b9626280f495c70c041794ae1860e1b0a56fc4a3099d26064c085ce95bb075430d4adb870e279a56cc38715af057c1dc47358e6a1f1256ac5730df52b4e17e829d059d2b4630f86ae959f0fb42e64acd87ca101c2164acb811a2b261c082dc8f53129c25489448ecf1ea442e8766958f056403080b8958b00143c08ac390921c7a560c15f07792afe0ae894b929600aa55ec08d09e92aee14582dc9573018415b4a0780c6281a55bc34707712ad6146834705691cee39d801c926324c441d4ab389462ac603184ce929318ac1f785cc8e3b1c744a44aaf881a13c2556c6af00c62aae42089cf099d2aa603182b694030fbc2e6880f0999209625e8a008d0700ac341874f0ff220921bcc3d108ba10021bbc379003e0dda553c4b70a8d2a9602880aa9547073c105446588ca118c2f24aa1930e112a54fc46707f52a76233840095332a644814a9b91e6145c4724a998c5e224a4a9c55712a527b628c89ec83df06cc0f74a9787020ee254ac6d10dfd2a4e3688a5e95231f6c39687fd0b452a3e0e382f2951b2184545ca1f0d5d1f3e41487ce9513198c2f24a87853e256a542c1d505e52a0e2b485a29503101430d4a7f872628ca53ec9c7107129ee3f086b10e66210253cc249004929de2d481b30c2929d62ab893e94e70c243624a7186121b0a537c5bf0c2529b636e8a6b937e2132534c51b0d8d299e2f286e509c9299639b885b1465298e2b98a5e94c30d743704a5f871a1bfa52ec5731466296e4d684f08fd320f43f44a5992be13c252bc85d0fc9295620685f6944712dc35547518b721aaa23ac47514451cae015872b0ea1294e1a9831e94a312ac2b4852e949f1a9c32d47878f0e07ba526c37f1409292e3ed88510ff929261e7841e8c1f183c3554a4785fa1b1a522c36b0de5290e33f86fa8f1320f43c44a41925e1b8251fc9cd134124be49787a0947b24bc3ee4a3b8b5617da51cc5ab0bf528de0e78614946b0a941cf833c946715cc37f4a318b221a443854a2f839e2742516c5a30df628ae4df87fa945309cc019472f8e5e1ffa4abc95710b5289e17e86c4944b1e7c3e04a2388ee1bea3cfc8510f3d202e428880a8edb200c3b64a218f5221743df4a1f8e5e20ea3b8c8450ee1287641d883d0f85286e37f847f0df9286614f833c942f00ac07087490ee721243b94a1194221e7250ac4490a95284e278847d0df5284639b885b0dfd283e1b5833c941b0a941784a0b8d1a1c2a504c3f90049281e25184d0940b0a7417e82f094070d34370478b8f4607bc398c7310f1528062c389ff888e15324fec3f309c927ee33c802493f31ad44fbc6e113eb20e44f9c851109d27c628b86c693df145c36249ed896a14424f5c2db13d325043ce49e78ada1bfa4f2c5670a1d278e2c5851493c3275c15a49df8e6e277641b86b293b711242a647a78e6a1e9a4ecc9d50fb5275e3cf89d58e5a20e435949d393821aca4e8c29d05f20bca4e7c7330fc12736268880f901e20a43ef49cb8fc2272640187a4938f21443ed49c5860e1b1a4e1c9690f45270641b89bf90ba216a4dec5f7134a20da4ddc5d11303260435a49b98b1214524dbc72701c11e3638e878d04211e0e41a87828f6b1cdc3da49b58e6e20dc35a49b38c661b024d8c66d0ddd26be20984f108fe17da4d6c7e9107a21824bfc6b50f2325fc3cf47278eee1c9c3c8821093570a7417e82f293530a341a982b4934f0a2c0dd82b90bf61e744d2c85d1025268e233802493430fbc2e8499f8b56173a4cec11f0ac6117c235865e930f117c4c3499b896a145c28749998516216c43087370e5e1e743df87ad056e0ee405b82dc932f17a42f3846907f52656246898a93271a4c4c8c48d0065263e1118660931b072431b8618931709dc019498988c2152a4c3c4610dd92616354832f0a8d260e2de86aa9303202c4bfc851107125f6048808f126d25ee3d78979905220624bbc05b099d25d602886aa92e70e8c2c9871092e312ec355496f871200aa4b6c33d029a151a4b5c0f30a8d25a6398880e92cf023416e49658d32258e1f784cc92c306ec16d495f92ae1f924aec46b0cb1256e2df86aa92b3017c26749578e6e1f624aac5eb0bca18e40d44943800a06444a149538aaa00924a8c36f127d253e32d8661049a1184012494d8e261c3a4a5c7490e7b0074390873c92931c6c00249478b8a112432f4945800a250e00e871b108a1cea4a0c85d0f5124fe33a8673004924f6223858d0a8924ee1ae86de9273110c1ef4937837e070449ac00500561c7c424874892671d2401549318dba24be3978852925b0f541e886589257028c2884929839e1862493c19705a5249603d84e89247244c490c9030c3e242a48fc10f0049) (ReplayFast.packedGroup 6 0x3116005818108961982621c5c51883171c0064c3b9726158c2724b9389d204742724971854625c241ac54f10692dfe05382f0952f1b3436788c890bb0f441f988509067001c151883290a31964403867a909722fc006817b05dd200e0ba880290930c2417e887b117a057c54b4847831e26a2422c659100e19ec234846b09d920f645c830310ed20d629c8553100e0092419c07510630b4c1688249035520be25b8449088214e41fe84e4905b0a340c782b4905716e425b83f7104711241ef48078cb209043304803847a06a23fcc293070206ec16d87f794420eda3f9c92d0b720fe45bf47bd897e2e4a132c265187500763de801c8ecb1ef43b2402b8ff200aa002c7f900091d6e3fc875a8e83208c3a0472990461ca2392c8230e491f5641187d48f33208c3cc4723906a1c8a3b0c8350ec11d5e41a87568e7320d439c46d790921b5a3e8c8490fa11d5642487548eff21143bf475d908a1d723a6c83d0e991fc6428882c82e321440b847ed90a21fca3dbc8510f6d1d1642e87448f8f21743f847bb8f8e1eea3b7c7c70edd0f3640183cc8f93200c3fb477b90061fb236bc8470dad1de642586d68d4720cc351474f90621a8a3a6c82f0d451d1641586a28b6b201c2da43cd8f920f320b8c77b02e104e63bc813880571d3c01547418e9a00aa00ec74500391cfe39f801c8e531d0400e40058e520012392c72500091c8e3918004938718bc4e14a018c42280260dc5b9183529fe3698a7e97af0a9c5eb4a0f853e283a58ec623163926362e1898c987f1b2c37e4bf9847a2fe261ec6390d8d1c6e2d585b10b6600140ca871b108a1df261dc23b050930e61528bda986f047c2b28c3580460df2619c4470a8930c6223865e985f106c30d4c2d888e1962615c4470b7e1a2432c4c298b7e186a613c4470921309625e850c98470f3c30c484f909e1aca610c64f0a95307e15a87a1907a1e8260ec1a30bcd306e337865908ba1792427c84f10713066089833c982f051c19e4c15927e1bba609c21b06751d1e3a3802a982310ec32c436586ca1b82607c26304c20b6a1ccc399181b15e437f4c0b80c20d9415b4743803a1fe43a14c098af612ac2784c078d3a1732602c28b011a0b7c58484f6980727cc3f34c018d961b7a561cac30009293e527833a97ff095c12a82da97fb088419d4bfb8d422bb25fcc175035d2fde0be817b06752fd636686dc909f214442786de97e71a1c3884a6f8cfa29ba5f8c1bf0b6617e25c2c56d17092fbe111833a97db0f842e84beb8b121c425f1cbe30bed2fa631c86c297cf11141ef4be5895623625f1c69d09e92f861a1833b0222253a5efc66d0cb52f7634388dc97b7073c1774bd985260e4c18f4bd783aa0bda5eac4b70aa21bc45538b438a8a09340888829930e00921d6c149029a266a1d5c3ad005a0eaa40cc625081a1abc57784f6902f214c3ff8ad10dc11ebe40b8819107a20a443087af16861bf202bc2a50d560cec1a0839d00ad2f4e34d89e097a3156c2ac8024979f00840118374979b05341d74bcb85a60b3c08d8080940316ac5004bc985262f1e1c082da905b20b43514bc5884a16825e1c8c511922f062528962977f0a3414588b0977b12d428b84e697770e9c2c9870e9773052428a4bb78222152a3a3c8450e8d2c1e3518b0709e12ed63438bb38e321c2a5d8c9d50db92ebe01580930e9a208c3b14bad86fe1c425d5c28d0569203e266880f0ba12ea64da84f0974f1c4c3854ad58d962b525d2c6cb0db92e8e29e86aa974328f426647dd907a1f725cfc3390d551cb6365872c97331c4c5a9480d907a20323b5c83d0ed5218e5cc8862934f063c4d34b9d8cae15325cdc6a1099d1f3641e87cc95a304242d147b38f8e1eca4decad10b5626f25ccc9790bed2e5e32b8342972b015407a4b93801210640558514972312f43554b8f86ba0ada5c6c69914c12e2e14e86aa97130a943554b8787de134a5c2c6d116652e0e2068b8189e217dc4dac9790fd5204e4da8812900b2a3437f47c58f8a1f1c40285a296ff112c32c4b7d8c6e072430a4b7b90722de6428884f14c120ee41e883b0d652dde1bf82ee96eb0a7c3a84b73854a1d425b8c6330c292a2e5018a8b10a52dbe2028a5a96db12ac5574b6b853e1aaa5b4c2a30d552d9e25a850c939316dc0d286350bd11f863f089c9056d2d961c386fc96c718ac5b0c3ef14f729ec2664b5f811a2bb41c68b0905b92d761b589b096b7001c00584c696b318d42f24b5785ba25f416d474b8e9600aa5aac9bd0d5d2d4e343870a96a3057c2d34a2b9456168a397c15f0e5e168a400c803100127d64fa86e2969f1aa42248947067215325a6c22306852d2e2558aec94071b3c5014b498d9e29825a3c39f0e192d1652b87fa96871a6c16d49d593aa213a396c72d109e1b725a0c35d166d2cfe370818f167b21643d382b496771a5432c4b3980f6035259bca6b0dc12cd636e8a6b0df524c649886b096672a3437d4b318e2a1b12597c35d165b168c3708b2b93e61ff2594c30301a5263e2e3898e964f0a2c15a4b2581ae14ba591c07505a92c861d985a2963f0c3c03d8312963b063c4cf4b1b8ca60d0a58cc51b14e52c5e33185cc962b26943ec472f8e5e1aba589c7210ff52c4603182b8961f06ec2fc4b0d871a297c585c2db155721843d6c83d0f59276641e88169387)) (q (ReplayFast.packedGroup 6 0x32ac1468cb71236226447988ff09561acc41c88370f3e1fc452b84f109e60f241a38ab5056e061c01b8005081a16d265bcc89195632dc6498894996f322465583ed10c2287c66488670e6a32dc3db879f051a13241c3834715ae0adc18f831d17560edc06c80dd02d2062c13e878d80d21e343a94cc789720fdc1ef43ed995631aa1e3cc890b2a32ac18b83c707da223c4528909051a324c4828c6b10c2219c3d087ad0e6a0e1c1a38ad717560edc43b81e30a3a0b6c41e86c487db165418b83ed078d32be1cb8395129532b635382f09953275c4164a658d660e1c532883687db322465583ed11e6222c50888a087db32ac1f68cc711fd327e03487250eb1327628e87d386061b121f6c8a9095632ac14683ed11321f4c3f88cb68fa70a3426485ad0b5e0e1c1a38a3310c2217c43387a10f6e1cd418f8ad708e7036406e871d0ea601a415b43ed851a12ac655818f08e61f4c48e8a3310c20fb43a647d3851a12ac65784ab0b5232742ad8bd1105a24fc3ce86ef0f8e08fc29584330cbd0fb62d785ad0956218442f880d0fd21fb4278852f0a5603743e983ec993b245c0c78a3310c21e84378834517553266561875f012511ce14684ab195611cc6574bc38eae1cfa239ccad0b5e16b42558cab0fce1ff427884f302661684239882d07061e7449987c7158600fc29745cb8702230a1e3c5cb06fe2f0c1e388ce8fab1ddc3ea8434878f0f1c64f8ca11972327465486d5111a23ec0c78c989953328465488e709463332654c4a50ad223bc654888a993b333c64e4cb991d215a447a4c9d99420a3465c88f111ce2e9c2528c9d19a31d143ec896299730a342518569111a32e447e43c7878e333e36a88f899330d1c5e943c7878e326446d890511d2330e25186b3107220dc42089c714ae330a64dc4250b41326664c88d911ae227c47084ab051a1acc41c87f117ba1c2a64ccc9911de222c47388a1031e129464d4c998946326444188ab0c5a2d8264cc4a31932333644688fb1953063c64dc6b3195220e264cc28d0946326444a8c9b13bb1d144ee4c9b9932333438543c7878e236c48388a511d223d45d3828d0946333c4e387ed0fe2133c266852b0796017c2288cd109e2295c3fd85a108e2326a668c4cd08a2133c02f83cb08f2326a667c4a3051a1f9c3fe84f10b42333c3a287d90849333e2d08473079210943ec87c70a5e14ac06e844f1937326c2d98ca499371a1c4804425884a13321e3c3c71112236446b889f11c612ac1468ba7195e2f762d58bdc878f0f1c47888e711422e9c252828d12c61f643a285ab19350f1e25183c7111a228c47e828d19732e9c65785ab0d0e23da1e3c4a3199e22b45d38cd11976128c3f387fd09e2168423989630fb2273c3e3852f0a5603741e3844f19721d3a668c5ab0d0e229a667c4a3051a326444b8ba7199a1d3c4e78cc0999b16ac34388909983128c4b14bc399822f0a665c28d0fe1332635988fa978732245e14cc1991232ac66088e511b62224508889e998332ac6448cc111d223cc44588e711421bfc0c784a51952217a660ccab198223fc47a8cc7911a28444514cc18946330448486ff198b218443287dd0fd2330e40084cd178a13c2660c4a3198622bc66086fe9987330c37f8c991131330e2518cc190c21f744b145cb8e1e32242e58bc391aa232c4638cc1138e2f0a660c8c51192129464787e70ffa217c27884f30b42168c37f86fb08e6049c13187410eee32fc29787f50fba2f0a65fc127007e040406f4cbd86061b0a2e5ccab1912172c457889f114a228c2528cb71977271c4b14cb985323292655c6d30daa23fa2e5cc890b96239446d8a1111110fb623c84350c5e0fb422985d48b9732242e5890911d223d42558cb7138e1fb42668adf0a5e14ac031805f01b632ac658c77b10ca31aa655c4f109e611e421285a10ff626fc37f8c65072a2eba3b0c7610e95172e1468c89195612946588899196e271c3f884cd0b9632a265bc85f18d532d615381da99671fc442f4cb19912326665687fd0b42063c2528cb10b5a16bc4b187d90fc61f1c3d3852f0a562eac06c80dd089e3262658c4a5051a32be35187a7105932b63cf882c9957322447f8a11111932a614689c70f3e1fc415c8bab0b5a16bc032805f069e1c7439d8ca787e21332652c4350fa71c8c3e94ca38b561fc2650c8a30ad2228264fc8d90ad2235a64ec5ab0ad2326e34388ea99330d3c4a24a11870e28444164c978ee624ca64ac4ab09e5324e3598837137e31aa648cc8f18cd20b61a3882c991f1b4c36888c8991b1b4c6334c899912322e2b6857311cd3226479856911fd321e14982da990b085432e4c838b2232062c9803298ff088c5f04c7d811a13da63dc14701ed31e61fc85ea98ef09c413a818298eb074c30d4c738062121c638c661100e0892637c48b090e0f7a636c14b0161120e241849c98cf319c635c3870dfd31a60a380f498cf297c4584c498b7220d46244c6587261bfa631c595091e166c016814b0d2a181c2884c61891e1a5462fc02d0b3931762e3859985421aaa2cac599005e165262dc6cf0d96235262cc4b918af17143554c55829602b2629c6990d3613cc628cb0905bd313e2e08612989b0a843558179059d312e16882d7054206aa624c4b70b720fdc22484eb0cb2201c2a5866f123d311e43a808d116d) (q (ReplayFast.packedGroup 6 0x7ae3d484cb093210ac0f584289687149c4b18c6a88eb11d42d0496390c21e846618cff051a219c39a885f0f6e0e1c1a3834f076e0c7c18e8bab056e09f4674422b851a149c44a8387068e08ac35986fd0dfe20e42bc85770f3e1edc67f82b7063e0c7402f8756805300a464b8b43051a340c2b385730df2345c68a8a750f721f0c68386f1068a2eac18f87a501ae273c2a384a112c5341e33e83170aae0d1c68389529a2f0c5c37786ed068a155c5d583750f3e1f0433e8d069a1b16fc32d4d0380522d0c68a886118d52d0e681818f18d6159c2b98d0d14eb19b447484bd14ea2d0a686c3170dde1bb42ab83750dde1bb42ab83450df215cc2b3867d062e34343cf87c11a0f2b5c6834d0d8dde1bb42ab83450cfa0a3418b82b700c6341e43d8d0d11d9340e68383971a05341e2938d069a2b1e8455a4c9796ca34542bb857910c21e8467f8527192d345637d88670e6a34541cb834e9a2b149c01486fb1a0f218442f87b710ce1cd46834d138cda1bb2683c7a119fe0a341c38347076e2eac15b831f063a09f413f818700be26da014cd070ace15cc44584bd1686254c2ab828d062e00a433e86f9068e34344348d1180c62b5c687ca25056d343625e851b0a1e1434050809d01ea15341eb8d0b801a24fc684c5c70432196a014c5271a0e15e42b38573111612f45a18953044e0e1c01486fc9a0f0e1c37f822b90ce1cd442f87b710c21e841a383870a4e2eac1a7822b0051341625184f29a07219c39a834f868e055c1dc422b869e0a34115838706391e660468868805321843d08cff10ce1cd442f87b7051a0e1c1a38c97076e0c7c15b8029007203843bb8799050134060ae85a299ff0a341a88cfd80ca0ada674c05f02d226da64bc8670e6a217c3db88610f420a341c38347063e0c7415b83b7007203841298c9699a70adc081831e999b16e433885ea886300442184101851a0e1c1a3810092ff063c316897f175517560c785d495b7001456d891497ab219c39a885f0f6e21843d0828d070e0d1c6694adb95b6237a50bc1030eaf097450b4101856e0c7c1db8ad7077200e4080827d00d21d5c3a54b438de21bb45a18546976f00e46664adb862e0f262a886ed0cda154437886ed049a12dc5ea83c9023600944c3854b009231a21e4c24d096e1544275846907fa00941e88bb6800b22a4002891681bb19b42f540058792001465580dd15b5330e1468cc287db0ae434e84cb0ba1037665580dd0f1e0fb23d4c18703161ea24f4c9e9105932a60c7806305721e944e78b8681bb03743c7c56d11f1037606e88f88eb7129c254871c81bb219c39a885f0fda1edc43087a1051a0e1c1a38ad7063e2eac15b831d076e036406e8187031609f410887930f1e1d6c03484a50a561d341e5872295b72234654889513a62b6a654c88d111212942b6828d09de0e1c1a386ff10c2217c43387ad0e9a1edc3f68735063e0c742958ad701ba036c0b783cb10d22b0c28d875f0d8a025418182dd11092ffe2b3808913350f261e488a8907b12cc39143c9922e0f240028cab051a2ffc41e8ca911ea15b41c383470dfe218443387a1143e1cd415a8ce90d6133ee2ad893e8cd719ac00e8820907b32ac67d88f5120a15b428b8c6b0d8a218443387a10f5a1cd41c3834715ae0edc5d5883d03c6321a67dccab14220a342b3856d11f6145c362899b01120e1c41683470f3a1e7c4a087c105ba2b5c45b830310e92ffe1468917079213240028cab111e22342b68387068e1bfc430885f10ce1e843d68a1f0f6e1cd418f831d15ae036406e88690a322ffc44a862b0d612ffe4348347051a1b1418183b717560adc442822f17fe06243c64cf98a2e1b0267bc01119eb057c05d4cf3896a1464677c0a30a1d0f261e48cef0ada0f1c47e4cf189621fc20dcc1b9036a24d21e4c3c919df0f1c48e4ced8a3213921e4c3c9078e225c48c8cab18d6218450f86310d6133ae24c85a099d307a41db4ce787c233962f485e5049606a2662c0a305e1330e1a78c9b83160ad21e4c005079224521e3c66d078e2a865e886ec87930f2428b86c1096a13942ee86ec87932f441e3c6790b721bbc124823f0bd6196c32f83f709122a82002ccab19120f1c00283c911c623c448e8c6b1927128c66243c999120f24649891b11e6330c4724c93879232246558c9b192623ba64dc3c9191232ac64d8cde99c7292c2664c9b9936187447d86af106e26fc6714c9b8c3a338c255886110ca1f743f48a1f100213c43578c9b11c1338e37d867d0b7219b432c8ce18dda1bbc4c38cdc8793245c4768c8919560f2466fc5b90cda1bb437785e508ce337608f855e99b71c943b14cd9801605cc4cb43c9879223e2658c9ad0df50f2625583c919622aba1e4c633121500161e383c90009335e5198ad719ab1cd443343c9922e322465583c91146228425583871466218443287e9100213c466a86c10a3a2bd44354cd58c66103445343c9991223b414684c919560f241c383471466218442f88670f421edc39a8cd3856e0c7c56b83b9020200e40928ccd81c201a43ab877488e70e4c16e43c9851a13242558387068e28cc430885f10ce1e843f4874d0f6e1cd4278831d063e2b5c1e4816f08e533263a98068996f123420e4a6595da22f22dac5b70c66184a002c3c71956001445788ab14ca2282002c5c91912) (ReplayFast.packedGroup 6 0x13c2595cb4916532cac2d0481f903e19a2080c6330d8d00a606880d3022a0582002c8931abe001408080290e291e361818a688e4f128c2784351814a0bc2014c0290da60a3446f88f906a215b42528387068e217c50887f10f6e1fb448185a9063a14ac10784330cda197a014c5270f1a00a4430885f10ce1edc39a87268eaf028c28d8b288e4f1e84369828d11be0e1c1a3834f076e2eac18f831d198609f439340298a4e1b4c14688df10f60e1c1a386ff14661bf450d856711da12f4690851b117a00a43cf87b719fe1d5a56dc63315b5270e32c87bf8dca15123c6cd6111bd040608084c90f7e0d44430885f10ce1e8439a87b70da60a341c3834707720edc15b8bab063e0c74661815d04fa00e43c647bf9b0e0d461c386d30f1e1bfa080cd5f0992149c1c38d0b1afa12dc26486d3051a1bfc5198a1b0ace15e44788517133602241a8887f19e6230416e8029138625043db87bf02010d4636986ff0af2286c37e8527051a0d1c6c18d650f861f043d087b706a20adc6a3831c9a170e1c29384c90da6342c6be86fc9a17357c29384c90da619f46c88d7d096e154437f8a330ace34d42a28aa709ce139422e83d11ad201e40378d0b123d36462a8852709921b4c6be8d650dfe035c2b38aa69ae735cc2a24d8f8bd63636401865e9b17019456f4d89898a0aa4355478d830e1e326c3c8671b0b1cd46c1c3871b030d1c56b4d7f8916166a6bec6d317a935ee15389829af303642974d778fda14d2540c1b3150135d66b4854a9ae7051c2a54d71854e35be2e386aa9adb075c30d4d6b83a20bba6b4c10f009201fa6b3c10f09d53596146834715ae0c7c3db87c08eaf0a3415b831f063a017c09887569ac719b43794ab9868e0c7a1a8c28d06a22ae26b0c387192f0a3464b4c6b8da631aa6afc7170009357624b8409085d001600288a89ab7280c42c8d598e6a355a239c29308e5355e1c38d509aab1bfc1ca83970dc21b742d0847506aa115c4a54027804e217a6a8c34d15ad353e3598839004f27cc5014005922e009c18b800518b60e1c0b788f89a8312d4274416f8ada353a097ca6b0dfd009e0b78d511132149c002812f004e096e3d3885916910846096803f01c1009e6a0891b062e316c669828d06a62eac66182b7030e2d24429884d10ae1eb43da8801063e0c741088d55004d084601c88e5110201a428e87d30ea6230c3b882dd025a0382097c16f1aa22394293828d000a0d4c18b8c5b1a82246c5a48853109a215c3da880104b622046aa8c0b051a1e8444c8bab030e330c097874306461e4c1084d5589322d42694c1370ae224ca12dc51d0fa6172a097c12f1a51084612d821093af275c15b4d518a4e001418b8c5b070e35426a9c51d0d8935466a78cd3051a0d4c2bc85771692214c42687a10f6a26fc15b831f063a1bf401c8756804f1d0c0134cd3851a0d4c66940279a521e4c013821099a70d94429884d0f421ed46694d4d9a9a353e6a286fe9a9b149c14685731692352446b89f310e212f46a5c51b0051302e1b2892f181535262bb8579051a0d4c5a48853109a1e843da89bf056e0c7c18e86fd1a8f01743ab4d459a7e217a5e1cbc300d1350e5ea86fe9a831acc41c8d3f93e62d2269ecd1b10ad34ee27b84f10086024a69cc037095e13ca69bc185199934d628b851d10e534ce45988711a42235a698cbab198634be0c389449a5b12bc01f84f29a570fdc2724d29851a330c15b8729007234963bb80e082df245c002831718b60e1c6924019851a214c42687a10e9a1ed418f831d02de084400c818b01c2017c15d4d278ee21cea692cb49109a26fc37f85770af21bf41a9828d0f6a0c7412e831f10a61e843ee852712b21d04499877701c2019415d84cf02d2341a691c0650575348625e851b19dd1c9e69081870e4d34861468cff056e017c070495989522562509c5831425347e2c18a5b148511d62bb8474800b00144544d1d90ca057c68dc8010b45346637886ef0cf2254a68bc15f10d534562d785ad158534462b98d04968716e45a14005800a2452683c4a709522b0a681c3e10bd12b6e2db85b50832265a0f5c7470e961c8c0f5873a93cb05ec11249c38f3a1e7c4df8a330dfe23c42b384bd0a36143c01480a3118100a63d5885f05ba1bfc04489e4800b2b6c00280290da6226434b8347051a0c5c26489c3121226c433685b9179e1bb44a9823f0492251c674c3fb0bd500a60148916992f0d1c6884b438cda179a53ac4a311e5258e3f08ade8997146c3e9442b854e0aa400643e7883600ca115c6b31072271c3a3874b0e7607ac39184a900be216a0f5c4a707ce1332014c02904562d0c2b98567068e07ac53a897f122507ae1a3802903d610ac5d541eb8a4e00a41158b430af215dc2b9838712c61bf4265818b030a159c0f544cb851a0d1c688828d09961e744a087b505ba1ea401f831e89970a3467f82b700be1ea426587aa8f530b746078761012907ae1468387068e34443d487a710861acc43e81eb117d1ea61468387068e34442938cff056e017c64b81eb0f5222fa64bc87d0f531acc41c84cb8f6e0c7c3ab831c83d707ac215c7a710861acc48941eb830e0d1c1c3828d0a4e33fc15b805f03d61ee418f831d01c2097439341eb831e1f743e68a1f0d66241447784bd0146145420281eb0e9a13342d483e10bd5)))) (q (q (ReplayFast.packedGroup 6 0xb6a756c6a905de0bcc0a480ac9d5701340414ea9823601fa753cd4905b60b740dd808d10f135264758d49118d3a9635f820297570f045d54ea38b7e1a1c3094ea1823e044c19f4de79bce2b7a74fc46907f93a76368857b0df53a6e22e844a9c3308fc70c4e99848a0a1274bc11101e93a5611f865e9d2708f41124e91822603da735c5bf1cd53a3e16882d5060e06aa4a1c3f107d2250a4d7c9af082210dc1e6447b89ea11ec2794e8d83120a3c15c40b9811a02e253eca7d09a13a2e031862e935302a4178425b84b626a2706c5bf0d1638326c8c4330a5527360a180ac8c5f18bc1f789cd1b213a262068e87895615a42784e858b16143a741c08905ed07b64298e08831b09fc0c681ec9d030d843704e7f81520bda73ec7e91a2139ee2558e7a9b23063c6c8869f134139ee2bd84f29cf32acc3508ab09cef1b442bd86fe9ceb0dfc1784e73895615a42794da38c6e368a4fbc9f70d6539c62a28e6f891e1962736c68d0b1a1c42095c12902561bfa735c6870c35391e0ed82751c8d39a613981da9ccf057c03180b89ccb09d40ed4e6393e61f02730c2250cc1095612f8255076d03762dc80dc9cbf0a5c25487f09cbb059c16d4df387de37cc4a44e5b8e6a2b5a72cc36b05a9395e36686e09cab12942674e5390c239463ee8aea8c2f16fc30b4c9b86b2326a727c359056a08be11783b69a8314646a047398d9a2982009c7390025393623d85f69c971eac724c9f31c11391e136865a9c8b09dc1d84e4384420e841a14e4183c638f271fc6cb0af604bc7044e3d86ba0eda71dc28b0716024416e4d2f831634ba67ec35b19f9287650e83b88b07160c20484f095df2bbc5574ab787022ada71cc13d016538de31b86c69c6b08841a14b8d8ad22bb2559c35d00c60adc3d287a1139e214c5c684ce8fc3018c3f08ab2980b06ec2068c049b23063c3178d909c6724bc36f4e3183b2186a717c5511c5b12dc2754e2b8ada1b4437f852f06fe035c19e4e298b562c1a713c7b305bd36c62528db09c4b02442794e23883e14526d8c0631b610d3e1c2834e9c431b4c1cb8c0c9c3f0eec08483b6820f387c1dc810715bd387e0858ade9c3b06246834e1b8cfa1c0270cc32d0449385e0ab85a29c2b0d3436f4e1386a6213a708c05f056d383e0c8835905693836110865a96f72dec3594e0b871a0b6a5b2c6d316c938263658a609c0f18b40c789809c0b05340a3833e9c07057c700c3b910761f0a0c9c75b0efa064a6ffc0d501a202840b04dfd8412083413382849b230fbc4d082b90d3a36426fdc51b1bf30c2c3624df7954a00bc20f4df586ba1b8a6f9c69d09a137c62d685af128917564b485d49bdf184c6f6c6190d160762573c4a300c62b9c5764deb81aa03446f4c13d02c106e62fd808b0371379e4ac8191031201941f883e9128937963a2884c9bc705442d14de1890e152a6efc14507513776347870c9bb705040b04dd98ce219bc0124dd7837616c416f808f0e4526d618487ef80f60b42398c4f5076b26d42fd41f183760234206862900222af43f587ef0e621dbc3d981f101760ed417049358822104c49a4dd586e20dcc01249a38dde1bb41b883731345374e37786ed0bce047c53c4dd18f661a8a6e7c3c90aa21bc4376836d06de373623480249b9712945584dc981d6152a6e3c1130681371619e823f0685370e0d285e69b830d740c7880d0f42173c34f82b49b7f0e7c19d4dbd8ce219bc16782d3023600926ddc5af051e1d324a1c18912850d8e1b186670dbd36e62d7828f0fe136de17e82ee9b6b1cf46d34db392d2215436e4db186a636be15b8dad9396133a6d5c5910d221c426d4c1430155369e23d81371265369616e825f05bd368e0e783010411017602e8291056d36861ae87a1101a0af415a806100ba1a7c14785cf0ba2199433383e5128931c63538c709b3f14442458a489b3b12345244d9b894a14ba4ebc06313ad1e463c882b69b3302ec3b787ee903f1d0c40f47bb8f7621626cbc9cf0e9d36561e783fc9b270f5c242841c9b23272c26849fb8cee27ea013c3870da6009c37f4d7d881a35ae2fb869d09e135961ab86e09ac30a9c6b54d5f8ffe205c675873a99a7334c4544d4d82be0eea6a4c1bb190d06d62d981b50bf1351e2728d4587a2350e22e83fc9a7b151c699cd6909d5211e12d88469a471b6438a4d219a7a2d22669c005122d1ce639c873e9987057c0344c0b80b6275a203c40717552f5601b8094976f1464273416f896e154427340198f420ada002c6d3051a001436c835300322edc5a48853109a1f743da89bf070e05bc18f831d0dfe28cc50d86fd026209742b3888b12661dcc44684bd01ae22242a3854d08be159407f895901c11e4e4f987aa803300141a98d5f0da60a345db838702de1e4c5a4884d0f6a26fc18f86ff14361bf409880188f27302c369816f11b22f5466986ff146635342b38cc280330a3442687b5063a097418f88530f4200ac3a089330f261ddc00c84a91a0e03840c38d2298171b4c6a286ff0da60a34605816f1a91342e45e887b11f234844764cc39a662362497c92f056d2ede00283530da60a342648cc30ada15e41c38d0b19a62d24429884d0f421ed415b8bb7063d342e6858b489a6b12d425b8c889a17216439a8d5090c719fc20588631485330e26486d3070e05bc6a14bab895a) (ReplayFast.packedGroup 6 0xe343804fe7898a3f96261800c96bf1a6c34c857316bd3f6e7ed891d0d9a23fa7edc6cb0da223f2375c9150d96245a35acebf1fba3f9c33686eb127e19d4089811d1fca0a7c7ed8a1906820b54326864904de088c0c281ab1d1e0be418281f303fa1ad448b8feb8da223e235ac37f0cda198c1d180330d6a185449146b58d2e1c2c50585670d6a173c4828aff10ed1ad64b4883f1012250434d86b5117e23bc4b3887c9fd3197c32c827104493f9e377836b1fcb3afc7ee8cce9fc319647f0865c9fc70e045ab47558eaa1d7a7f0c5c71fbf09bc1124ccf999e233a7eec5550aae375460a4ebf9d7e1bb27edc36b182a1bc408e82d09fb306ec31485fa9faf12141eb844a9fab18dc30a4fd3814e0bda7e8c19918ed3f3e155800c9f9b00240564fcb8d261c425b0c61f094a2d827cec1431f393f2619b865e9f8f09dc137865a8eff05343bf4fc58c560fbc2144fc381d60d023bfc1450a8d1df63bf877c9f830e9c7dfc3a500653ef6107824e9f77121c32c4e519ca2214a7dcc14900b13ede1c9829305c5026604c800c966b1b2c59a4fb599a62272390c6cb0e422e927d9c14d05e1011602280de9f63092419d4faf889210727d6c89d0526226a7d5c5690b413ea66f286dc9f4f232c0c788869f4b05241d44fa38a9a151408980f49f43007c2b24f9f8dba1b3c6fa889c9f3b013c07a4f9b8e1e3e3c3854f99913621ac44e849b87023542240c48d0cb1116e240845b09353e5e1bc854d0a8a044c23385649f2b057c5488ab09f27072c17747b382360df2351c4a3160e1a8c20984110f662d5a6eec3a51bb9282e2c88a0a9f23325c43f4f8f829226527b1c27500651b8e559886c85670acc37144258d3a10925bfc1e11dbd28063108a00800b0ac400244398b8a10e2573c28b15cd15861548b7e8abb157401085609d6b1a7c75a4edf8dea334a508c6d31421001637a8004887310e476f4db1851a36c242ec3d510b931163538c44991b0c5c6464d658d9e35926bcc6d51af131ce2478c729e4f1b3c7b14c758b8631d2632c6d318c92f663698bd89db3171c76c4dbf854a36fa663c5bb198d279613689e49dd7121479345d98bb23baa70cc1811c313a4e0ba8e929b53013c6d44f8d890e19827c5c6870cb5273602789cc9f131a5c37d4f87800e067c5e54e499c92217a7c2c35d164d3e0e1e984b507f53e0615586aa957f055c55f4f7f896a1aaa7bec56d0b413dee1ee844a9ef30a941cf82ee9eef0a7405182fb05e51e2e008878b16213dd614e8bcb1dfa001c76d4f738d96298a7b8cb5b0d55384e3678e129edf1b3c1a98e329a6325640328f171a612de65bc87e69ebf18e47af4f6d8d6620e44f9893a9ed715dc5214f6980f63d9e18282d29ecb01ec2914b3d86ba2cf2390c72110993d8e1a986de9ec32ef4023899a9ebf14747aec30b0d8d3d6e15686aa9eb30e347574f5782fa07627aac17d0d55389e713881c940316ac5004f5382ea06aa7a8c05b05ad3d3e111865a980f01ec16a49b9897a26e21dec9c71016301a140c1c705dd095e1dc83bd04ae0a027a6c63f0d853d2e00381731795301e60384cc9e930a2c16f4f47853a256a7a2c5af02ce173a562cac503853d0e02d834505a130fe3408c3f04be3cca7a0c4ed09ce12e41fe4f3f8516259a79ec00900fd21564b4885517493cee35e82f0857b1e7c15e4f3987e229ea119c23304720ef279bc4570b4d08c611882809e6b06ac1674f338b5617e2798c1b103053cbe2b686fa9b6f0a746db4f2d82e606aa795c2a517211ebe1c685ab0c4606ec3d785f88e5b1acc39688389e5308341058173035d2a4e2b68a929e4f0f5c20f4f2589821aaa791c7e910c2298a790c28b056d3c7e255857b155d21761fb885c9e3b1bfc78dc13309e53c662518a7a9e2f0fac2664cb585e232d417a4a0d873e283278ac5e50bd607f43204f138cc61962788c6330d853c3e1d8817b06853c3626186aa9427295c4df8a1292d713144b54f0b833e0b52784ca3d1ca938563678e149e0f0e344b34f0588921512494c63512513c0e1e986aa9e0308dc3354eff85262b2277ec2d3008e2f2a77dc1550b453be61ed841e9def08cc1db4ef581e60d02779c28d06a60ada577caef0d5d2e0e2518b829de30f542004db381e6152a500c3ef1402173434c8db29ddf0f541fe4eed90161f9a775c3d51d3d3ba62558cb31ced3b9e5fb81d892eb014c4ba4ee5897234aa771c0d501a6011c0594a8987c22a2436e4ee180f6139a76fc66f07ea196424683de9dbb18d433d4eb386d60a7c19d4d43925a350a371c9f3138e1a64266895900ca3acc3714edb85e639a41784ed98446197a413c2d3059e046c4134ed7853e0b3c76ac36706d20092769c2a10b7a0b4c16785e70bd2046c2348827849a0092395c72b104d3b461558ecf855a0032766c637138906e64d28a571ad613c427b867f0d3a12b425781b89ad7269452b8d6a8f931f244324ec7896a3b1a765c5bd0bd53b26262858b01de151a763c51709c93b16235811f004920f6258883c9d870a7c3f74ec186da1bba75fc93f06e61bc275ec1cd0c292b3e3328ace821333ac2d085a3092e04244a54ebb829602aa75cc2a11d6f0a8c0064eb59cbe0a543914eb3846e250c22c881e9bc312dc6f08aa6949701946808a4b15bd3ac60298c549c530a2c7144eaf8516)) (q (ReplayFast.packedGroup 6 0x2c8a899c5150a1a146c6d44b7f893e124244ac8d112362dfc44a513188ba0f441fd4d49916a352444544f991da43cc27c4f919f2222b277ec29d1dfa0bca55cc28d15712a365469114a25f00c41d4512d853a0b4a7d3cfa7113944ae2c38032a253233c7b788a89aaf355c6355127879e1072892c30505a138c631b8e30a22316347f38544a217012488550ef8042008c1bd50e5a1de43948909111006530164858893117a21ec60288eca247140420e5121829a051455351118b8e3f1a6abccd51aad4396877800b222243942de85e1223e00cc078814d0a9211041fd511f855609cc88ec21d0305446e1d09119874600ca872d0e5222343bc888511798b61b4c4695115a1ea1bfa888c00b07fe0fec2de85e1004211748889113829a05142a45111800e00cc51480f504de152c3548182a1df43bc25b85c7088e19648478544a21f334c469510d99a6233a885c10f01e939be2438e6e94a70a345294f559eaa186a877c44721dd29f653e86ae810b034406981150109442646688a71b0221e2883c8cf1152325c43d510591be440625188eca1df43bc017803122020eba881c8c709462312880d0ef005e002c00390ff01ea00841fd50ff8b1a152287ec91b14f6239287dc307059d43e648e857311e143de2b988e8a1eb245c2b988eca1e7103448550f191e62bac47250ef888e3b62876c57311dd43ae2e186aaa1d31c5c37650e780160fec22e8ed8a1cb0de476c50e38f5620e435788bf10fa3cfc47750e186de009286fc29f1ad14376075811b0681436e33186dc9f873b547e150d98292050c1a150d784e60ec2782c5531779204e30f88131e6505562618f04817705542d181350175396614f8e58a1ab3ae416a4c0b981613aa869c5511a25434657584cd094a239a867c29b0e89433675c86aaa1971a9c16950c98b6e184c30d863503b1431e2db8635218b06644cb50c3a062146477050c18a32427c03d84e708ce2f446ea90bf83420b5a84fc07b1a8142762db86350c2941fe13981d89fff16447ff87070e0632042c9859120fe075c84f86a7054e427284fc1d705ee427c2858c74a0ff0aa401981d71fa53ffe3438ffe8c23184483f90be8c23423430883a5074e0f9a308d08d05521c443088fd2a0ff41fc3888fcb21422f5c8529067001941fe1d283a70e0a41fc1f3800d0b8242ac176861aa17f28c47e0870ea17b1eec18f50bb854e003285cc77101bd42de0e582f6a16b0e9c01950b389d22e4c03f50b1814633cc17f90af990642b60e582f4a15700cc20a9066a153122c38850a7813e0bd2852c4190019428e0e78e6aa14302a4834509f9cfe3f4c8349071213b42540064e7f874e39fa84dc35d0771426617f80170199425e1cd839d006524a62db8928a12b106430d5093814e41c2848c14b210d423e247814d1315423605384c10a29422e843861aa113130425f800ca10f1a2c3448032a10b164c05483a7005a2f5c30890670a2a1304006508388923fa2840c29d05f22f6a83fc1d50b8600cc3488c2ea0fb075c1f38514812f00dc04b507b8b2241d283cc7190e1d413e1a68d51209e1f0283bc20b0412090c14250758d1a1c42839c29d05f23e4a838c5c30b820032837cbcb0102007c0d5506d833e0b4a835c1d7074a0bba834c6910d2600ca833cc83097e1452832c39f0e21418e0be8177040d4186150800ca0bf128c583505d80ee0b4282dc1cf05e52c862b986cb13aa1b843598837108226fc4008b21146537365de8ec7023637320f1c1e30a8d1df625b8aa703c715140758441004906561ae8255076e0ad472781e3038a1df40ca4b418d960e342f98b40a0b3214c53050578d4a198440389e4a0ab13140064a25876e289415a50538a2e2d9a609c36d18253eae37786ed0ab23752671c3ef19c63eaa5a0cb410df90c86192832105320a6c1ab83551289414633786330b6a18547eb817b0cc1413e4f99022996f185465b8618a09b280c463504b8d1e00ca10fc21f0065412620e8e6a8f731ee418e50478d52066c1b882d4a08b107430d50438d261c32820c1d5038e190263cd04106e20dcc63c50418d520b5481e84d913f61bca81fc341028a03da81ec6a900fa0b5226bc6a50bd60fe426b86f320770dbc81cc36d004940de37886ed06de27ea5efc6a517bd31e6352802513f631e281ac38d116940ce352898f0cb6254412684610cf540c625a88eca05f088c0064b1f859e2c7c16a502d8c62222a815c22303053bde11c8ef6845f08d41174bd98f6e2f62814c0f7004a05141b682170675409e49f86f2a04b0cdc7ef50238a4e2a5c370462d8c5a223c31389008c5b187c3168890a0430d0419d8e91828a3a424eec4a313b9407e30f8191133e08e415a501d8b56187c2e6501b8aa6153c012501980f6045c08c87ef0d52139a80bc11101ed405617f8cc4a027092c16a50118b1a403e2c78032a01b1a94234846b09d5402e0d28dc30bd211a44135009871a245a803c50b18d940164e98e76a007092408f837aa003093412582d69fff1c343858a31029a3efa7fec93f0cb53fee1b7836d065600944a984410a913e3e17986191f1e18527fcc4891fef12f42a689b90a8a3fd60898f9c9fe7305c28784b50982020260bc047015510be0a68c168817102c24b842e9fe31a9c30c8c4f04ea076275ac69b1d693fbe2a7854a9fdb) (q (ReplayFast.packedGroup 6 0x3ae45114aef897a00bc8bf858b0a8d20ee32d8f6322ad1ee68e99187238a1bcc1a286ed0bae080430e893d23b2159c2c785890e06449c35591830cb6464c144820f001a0aa45778699119e244c8de883b0f712bbe485891315de23b28ecd1d3127a461c8e286f30bae080430e854717e6151406b811108ba3e740128dd5047e3ff433e86ab0856107c4dc89130d6e20e441f87b712f2233c48588ed115246f452a91d58d2e2ae2188c0150622080a8e9d1d323a9475e4758aed10f1472601991c90019475625b91870bae080473691c0a3a7461c8e284bd096e1aa425086f30bc2175c10083e10c3a163c5f983fb0c8244c45e7865f0a9245f448986b3106e295c55e8f6700b629f446f4abd91da21ec45e90f3157946163679184a38b47142c7820120f1474601980e9232e00928e7c2010e324736387870d0d1e40428e5c40d1fb1352646388b5070235228e2c201238a39b4019868f23063f9a8e4c6a903a20bda8e3c8dd155e235a8e2c719127a08048e1d04b0e19470689891bfa35e00ca8dec381117946ee1c088b2a37300cc63a800c8f231e4435851b7870e233a8dac5c72367011c0065191862620c28c3d187232146c607a821f091e15228d7c65904e2197a8c8d1910c7546b645e8c65119d46ae88b8b32a35319740188224a34f1a3c64251a5a30600328d1c8d316ca24728d0c9bf14fd45fe016869522fd467e0168694a33b1b848cdc6cf119d46664678b491151465e34782150cb54656077800ca32330ac2df91911a8a0ff461986591fde1a2c0a38032a3272fcc2df8c2b15e2163c3818e6b0cb609b401951918b7e30ac54e840106f2008c32f8d73043e3fa28c7c693039a186a8c6c1a1059d462e15090eaa3130e344585187896e0ffa8c2c3530645460e2e3821f0cb546062e382190cbd45fe07280ef1a133424012517d828603bc17b817b001945ee0dd8812a2f3144435580a7188145de2a2916b0a953426684800c9f5b442c16a4bbf977e3eb28bac6a905ee0bbc17d8eb0a2d7051c88551558b0e162c2b080331ac2003271cc8d307262302419c0d5106638e40685145870e232a619cd4507fa119c2a24327870e234a100c201228a0c9c1008c3308ce45542eb85e10c6618e467484b7203645ac8b3512ba256414a8b5c3a122d50c9e1009145064d45ce1378269049d45962a681130ac945161ea83d10986197c7e3892d066e15340a691448c7b163401943ab8436197a193c2011866459480d83ab064e45542eb863522cd0c9e6199165203612dc100863d0bc219047068287064e1d4231ec20122ca12dc31e85bf22e33b44355516f8bae1aaa8b6c6a70b8e45321d5cc3322ca15441d5820108ce0e841d1915522da18d424f871922de10846138032a2df162461289950e1545b68b291550bc2175c10083a11866406c25b916a984f16343468c26a2d70a1c19386aa984b16246125149853e45228b3cfc70436196c32f84470d29451e38b89a2a26f254c1b68d18864f0ccc193824e840330cc89b85d71f8e080400591471f9108066198201096e2a7a890c5390cb2123c34a43ab89ba2a7a100c201226e175c6198a9f09c60eac7e39121075d380e56a88c6840344dc2eb8fc70bc230cc2338e031f92080431c8ce9096e154480d86ab051243341bf8377050e093c10788a9119e438c48a4e639cc61b82701c5390e121962618c2cf05ae0a8c040420198663f2461891370bae3f1c8b284b709c613742a8916722d208048b549ff93fe00ca100c37f0c3a0ea47d28e03027e033410080cea2d744dc2eb8fc706fe187400b8e03061e3e94068516988561aaa8b3cc331f92459489b84b70bae43327e4c4c31f91459654f8c32986344dc2eb8fc7186612f43558fc9153e137480d850f02920144618800c9f9300242248fc8a2c723944578f951101458646288e5000a227a8afc11d023e0b528aec2f92259456e44a8cd322b323148818a7aa2af060c006515185f644b289bcc3322a2053429c913722aa451449651559866454e23383fca2a3350c619514f91a623c44608a7f123930c610c80330b8e30c2890cd710292051400682a900b1438e1a98b490d9e1eec18e4e03a1c6234c48c88ad10fe0d1c70150e3a1c621bc468889d06ba380a871c6cf069a1b8489089f321c622aa8a6c0590019452e50188ca9a87119c2018d4507fa12dc2a9854d0012350a8a1c715144d4486357883913e61b84701887e9f933f242a650e58d5e238457588ee9f93044c6a1c14501e930ce8728c331f92175c7e38d4307ee44848a191350019450e25b8aa7066a1d426a1cd43186644c48a14d43986644c46a151499daa0b527e4cc331f9235148a1d08f22853f2689e8c3321ca0de48898db31a863f248a19145891e00ca8a1c6590cba1a9419b854a9f9309dc496800c9a8715142a486a51f9130ce8a191211a86175c7e390e507ee45147e38c330019450e6a185d71f8e43948a19147829a45166398032a287350c2eb90e502aa44e2619c4c5186600ca89fc145227700342628546a27344c489c83fa9a87350c872913b224244fc1d751419dde3fa289fd0e5227644846a184b7127a00ca89ec4b71a8a15126a1c2771a8644da89dc379222644dc0198fe70a8a31cc2478ef100463f8289cc0231fd144de13b8c851fc144d601984871b6713146d94b238546) (ReplayFast.packedGroup 6 0x14dc6ca8eef235e44aa423c893122a240c4678847115114de41d901b0a7614dc100916f07ee05049078ecea1cb43942c7858d107614e4233915b24263bc48df5213907643942c7858d0a72175c8df515ba1ca20ec80d858f0b1a14e48d38032a1cb20ec23390e50aa2456c20150e59076119c8ad84031076406c8728567128e086c908c917122a46ae01388cea1cb20ec29d820121c9456e54e883b0a72175c3198c610cb143960a08e6fa41e3b3c6e24dc184e209b430d4aef9b82214a54eca9d07aa002c41d853908ce0f8430e892d128e39bc8d7867d241a00cc2c791ab15de3fa400f823f0aca43942015147a28e456a872c71713612bbe2c785670436254c5778f190d961bec43087dd143e439278ccf19123146ae54e883b0a720f548d78e6f0066163c496867d128e159c30e901b0aa2086c87e91ab1225483e155821706852a7641d8201028244d4767853b0a6e0d0c8b7821b20362a727d6cfad115948362c3858b006544ae2c5912a9f5b238c44b8907195221fa573c8df11da22f4573887a9d2f3a5c7d6483b90760f541e88e70a0731bcc1f99038a31f463c321520b9daa0cea904c38d117d481e52f88b8a3c3128c5574e71898635cc73891bea1cf1a543198d4498830ce432f4b9f973e197a41dd0e70282080441d913523c231045cb9200a3c308040a0883b226a480410081411076481c89aced90a862d325cbc6a70a862e5a5f7c2ab17dd31068f0845d23c2150c5a68ecf0686086c1108025023600346209134a40f150c767833ca3c347842a54b4d85562d32620c14b00b120ee8738141040225ac2a2854703c6111c10d883b1f9e0cea41dc21b01e225ac4c28249188220ea902cf5b0019480e1b686f2a40336cc00651ff85561d428fec96b00194476245848f0c35074e15585c3223a074c01951fb9222226447988c303e222028fcd009117947de1c688baa1cf131400684b721ce05028fac3f9229147ce01981d1223947be6d991eea3e33f9c3a8511da23a00ca8f7ced9001947ae32c91af0d2947a62a491e18662197a0a0d0610c0205048f091e90c6e47ac88651ed93ca196a8f5cd4507fa00842338b950c6e12dc8f284e10d7e43ac4184c5f8062317a8f4c14123c241843008d4507fa00840118467096e479428b85450a9635cc6308c690b3a001c8d451e7844a19728f2c4b722ee139a8f1c1d705dd478683083fea2af43cc47650618282175c300906122ae476631c910c967746bc7388b3aa36331740065061828218cc2eb8601153e46c2300c1410402476483086331a8a0ff41ff802108ce12dc5ca91770d56139c30091e0a3b3050438983c90dda1bbc2338a9d12a609242eb8ce8a0c308040a091d920c212dc6a283fd1866119c2c7858d22ee00cc273868f23c31ae438651df9202224441688a68f27224c45e91b70f26280a8eec29d05fa44b435581791061476e60288a8a0c305048ec84b70bae1aac31c9061119e245448588932332214c3d691b7085622f2830c97120c147661ff83e10282175c54f91310bc233a40108b950d5613148ec88cf0942476c26688dea3b71f7442989150d9e464a8ecc02121de461e16a82cf061202025cac6a90a9635cc5ca41418282461c2a88a9ea39f1c6457851c598b61b828c3d1871225470646891a3940629ac5b25187a39e05048c385e10bae187454f84e32036468c357883913e6456448a51a3a1fa445c75c82d5047e1ac450f885310c2196c57e867d2345456662d86e1069a2354704889c95172a2c8ac51b783762f228c9c6e1069a298444e4c25984a2fac246841ea2ff0d341ae889ca2ab394450150e9813e00ca78cc8e31e3223c23dcca03119d05063dc90e90281453e28791398916107a87ec91b11aa2a2c48e4edf9dbe233a701c04f0019172e2e588d493c712f44f14aef944643f2546c387119929d6876891a944729d4472431196ca380c46941418f72461c2f085d70c3a464c0a083110c6a30ac5118a8d221e225462d8cd316f62272546ceb9163d288e1f091312382196433e8d73094243f488b89130d6220dc4df89ed96ca462437e43118f7205048c991870bc2175c30e8641236212dc1fc8e7115de107c546859d14463ae4188804b00a200cc8ec89ed02c50c4625b82af006606040be918304d6093c18880250a323bce03c84e6951b107c57784b7154e442c2738a8d0a3236a428a4a8d92262a348a74aef805e2bbc8bf8aa70ace453c4894e71888e39c20a0c141230e175c1008ef3096e45a2779cc2b226244e48e0865f054e2f5c8be814b0a9105068c987b9230e17842eb82010c3a19048d891d3096e0fe477984e122aa0504737859d006614640b191d8828300bc016842b0282052c0a3869500b204846845155a36212dc5538545088e3bac8bf91550a460bfc01981cb05ea013c00682a718ee460a546d0f918b62a348e25155a11a42ee85d86aa951b2a341c38573118d3bce25b84e700b645dc2238eeb23b62a9c2b38ef30a22455417291789de7244c3578837137e3bcc4698c6b12393bce62d86af10721e7c77991b715193bce46a8ef3115d476e8bf910aa3b346bc2a18121004a0854141824ea3a70a7417c82cea36344c41fd91390cb2197c8d78021000e46c40178694a29f1adc41b89bf229e316c63391c5951623528c9c37721de461c2eb83fb22af))))) (q (q (q (ReplayFast.packedGroup 6 0x33f63508cfc933f16ac4cf525d927e155c92dc9510de1267e4cf89430b99496610d8ef4a4af155481d86eea4ab09b40bd81de99971b4c66552538aaa1bb2928c4490019091612482450405493e2b98feca49b110481d524b8b562602924c67504ca0a0c7fe865f09121a52610c0eb18423f0a618c1a11861491e3799125248b01dc49f5243897a0a746778f77198a161c2c58a289fbb3f7475f5241900e1df291fd001203548f680d84e4a477171c0c15239822a045c1685237807a01a291ac69b14c1433e867873a935f26bc38e50cf8eb6433c38e5233880a28e28e2c2211de9387615583409afb09bc19e4ae58a8a2b942a4421384260cea15ec2bd10710fb6405879f07da1fc269dc9530a7214ec657c36d04360eac35383408ba3202c3f88e1d0ba113de1a383b686ab103480d822706aa218442f88650fd227644f988011afa13dc8e285a30d02049c0844355881a1b2c2d588630df61bfc6328e210d020d543a087e70ffa1d8c67585a31a76056c6574281854e0a021aac80b13e62b3c1aa4c7d881a31f2910c1cb0065359623e84771f8934964df8c6a86ab0d5491046db8256168a190c3ef0b56215450086671a4a1b6c429884d101a1f744ec87b5064134961f785ab10c2217c40687dd13b21edc190c9a1099a1b2c0c984a702ce05a479986f908fe0c840988d2484bf3ccc12f86fc8db71b2c2bb85791aca488439d86db0df948c625b84e486ab199c1aa8c009a4b1a84254819302ce05a479986f90d020c9418e8741020a34927a8c1851ea1420e00585c5210548be2e28449100d3ee60368f66943f0ab450f8fb9006548b67e184410cbd3f0e14f8fc3004948ae25e80f3055a287c41283432453162c913c221006531fe2e382ab18fd48961568a1e90ab199442a83f08efb406c3be50e1a43a304c87052239baa1bca910cd65195d487619e833b01d6487290fc841100220e4405815f1e6e169c22a901c904717144114e818d9615dc2bc89331d021cf290ec21b0049486e41c89f31d01485e4f986651749078e4a981e2a42b1a041c786fc962f1104236413b8c3a0f8458b813a9ea708f47a943f187e219942e6521180ea38b2907d20f034e254c6b1520f849219b42dc819f1baa11047f452098a9a044c6ec51fb813600326dec5df1b7947be03b82d6a38316c42fb4925896e24928c2c28d115134ce872901b1a652a2e25b807d151545960748546a2b70d4c146831c9baf16cc6eb514b8bba04ea8a3c6eb226f47e437f50fda412246a872d01b154d418619a84430a993ec622091ee9f4344dc3764ef5855a3bd27b2ca45034e254a78cc4c317fb11241ef8659091a47aa5cfced90446060c223865b04ea1a52545d01b09d510f626185470a8a03ac21e8024943f03cc4b58dc5067a153480d811f08be15924a6cfc717f920ee7d881a88f773bac28a478b89ca3d9427546db8d021d1a300cdc5203514de0118fa088030a2c0dd878a840316ec2de800c828304ec29b820117e604ec0a0883b08ce2a74319853708023654829855121ea4842200c13b028220ec2338a9d096e18cc7778d450a6e2e7a0a0c13b0a6e08045f981408623130c01980f10a99050641d83110aa2119c201883b0622154409d840102820f3c2ab84c30a6e0f442a68f9d001203d44f183e10c3a18d48a3440190760c442a8895308ce253441d831112a615443dd43118a6e20ec233861d0c02365420081410012130c1e8854d02263e7407a89e3125a19f487e831110c2287c3578912880320ec100840120362a2c1e8853f1b8a1a9c36d4a8b880204ec41d901b0b7e0eaa200c4010c0320ec10085d70c02456c80d46db84364392300c5d70a6e20ec23383e10c3a44c41fd800909860f3c2a681130c023e7407a89e3151504ee09d86db10763bc62338402880320ec2338401098614dc7cb494d86f23bc41d546db8a6e080478c86db129a452a36dc6db20c20f44261813b0a6e20ec2339164a29720ec29b86db20c2130c1e880090bae153408992149e331b6c83083cf07a204ec29b83e10c3a3c647fb914aa2df15c44be4f198db64184004883b1e32155c1e884c30a6e153407a802f0bae47aa8aac3870b953c6636d9061079e0f4409d853722de3fdc1f0861d15173c6454588e111a24554477516f8db641841e884c30a6e153441d813b079e0f8430e892d0cfa45bc78c8a8b2382246a8b7c1131f3a14528a5c91311be441453d4a23944647ea737d0f523b51eee2eb913107551b6e09d883b08ce44c429b83fb0986153408985d70c030eac012413b8a6e20ec10083e10c3a12dc26e855309c6406c2a8920f242e1c3c38886bb0cfa45bc737860100120f441ea854d0d5618fc06b8f9d01ea0a2409d80cf128e0054107823f047608f416b8203036624543dd890b0b563ccc40a880b13e617348ce86db23251eee45288cb22961eec8c24b9f973e153290cc1a105a5485e29b883b0aa612dc737814100120f441ea854d242b03d401791ea9cdf20ec100901b1cde086c4a3520ba2920a7c11e920aa42716ac52a520fa2de18ea737d01b1cde1a9c2e38dc5237f03cc006516f9076406c10085d722b70fdc0a08e6f9cde0eaa895ceeb0a19439680d865f1cdf14fc7374a9d8c66100a29bc53721ca161c2c48a9d107614e423384030bae18cc8f5453790762a74872853908ce) (ReplayFast.packedGroup 6 0x1f2e3e592408fef003c8a5836506ab12dc1aa47cba03634dc12d47bb8fee3aba1b2c915136e097405b800f064218e445488cf11da237c8828893253a4664367828d10a61d344b187dd0f4216c469843638b724a5c8b443558b724a4c8b4425d816e26dc8ec800f936e1eec404891506aa02dc476890304ba22a445e861d11da233c8de8353051a16ac3678527001e19f49098815103a27cc3cf87b70fe21cd41b28363164e2ae48ad84af03120492007c8a9117a18744db88ed119e46f4146870b0e221aec35c912f158a1eac3e087cb1e7e2adc43d81511dc6003c5668d5d16ad097648180b7115243cc46789b70f7618fc0f0861d04ba484c40a8ac593e6466212ec2d906a60a342d586cf096e187433e870b0e221ae41bf8d4309d2016c8c990e310a609743d089d90e9a0aec2fd84ad095e06245624355922a02dc62688cf0f7618744818917117a22a487a835506a63194553885f01ae2f62626c9b70f76233c62d8917070e1c5488a8c9d10ce356443d435591da245c87a83548f771eec19092c6931723b446f88cf0d9e39423ddcc9713161eec6264c97992e4562626c9b7189a467e25e85470a8a3bac899515982aa10ac626908d82aa12f42a286ab1dd6171c846800c992f1eec4c54ba3805e467a3ddc9b7016e14dc6268f87097a4ae435f851b0f762e8c775851501124564193c8d311c6247443f88ad064e325a8acd15910a61dac9534ba38b8e12f47fa85151df212348d447bba572146c00a8f87210612f43558ba3001a3fa402887ba974706040bb8ba302fa197c244820304d61a527c3c46b0cf531367a88916951723b446f87e110f5262e88680b7936e02dc25b898b22962a2c626898b229602dc80d81a719992a2e05b898b22962a2c7c345998b7a16627c3d14b1bb2129a626c4e524821ae4387424585423134355817f0489262e31f80b7136e0c1c25b898b1a8a30cc0a0854507e619ec2719000931726dc4048307096e2a2c07a91b110ab484415180752432406a07ac82301ea108a3c9c4e90eb701d400643578e1e1c2c6ee868d216902de48a80b706ae26dc31c8793119d0d5e4db8357016d13461508f86894f16e42f58f19033e3f9c5b4800c86af16e48a582fd053a2e2c6de84c5098617ac0cf800c816f24549638321016e240a190c4bd136e4ae435c870f0e1649cc505898a85c746cc41840b7936e18fc18381e1119e316c963861d0a4e4ae428d92c90b560ac448b88df117a21ec1f78a0107260a4c42a8321094e199c37f834506ae218443284d10e761f743d688010eb6134c2d181bf016e0b8a964c9b7097a317414e86ab0b8a003484680a71dd6107c4d5854d005e07dc885915c8e6328140448730a58f245446789030d9e23b446f8e5187de394494152c58d1a00ca961c18500b644b27a8c9030dea23b446f90f5160920ce03d83090a3a20ca404c517257113461f78a3f05121d1440487d913423d442684a3f87de0b44167805b030a28fa960c173001943de87b8026a57f0d341c38a5d094e235a52ec40d14b94ae625e92b90a1d4af617e8c5d053a47743558edb0b8a46ca95dc00901551cc639884f503661f9c17782890fe14ae62868eeb1fe9494e33b92529feb15147fa854c936f26dc48952b792a614f433a9180a32b05548ca8546a56b0e0464b50bd85261b3c1a68e15070242f2959c679033a17aa958c8c5113a399c43752af92164ab645e91b711254aae4fd86f30bd609241ba52a9834a4572934c55124d14a9e46f88a91cce21ea897c02f225d110e1d2871081eb00bc004844301ea15324dbc9b70c8144ee6b1854721b709240888024936f436c31d914b0cda16e494485eb12a6420c0d281991ac60dd4088913a84a700e4092c3b70772094c09289b6a54b22cc44d8ab110d94a8e45285ab114d4a8635289530a7a201a7dec8cb119a231446385ab13b913de1468ab5068e13dc0c2831d04f63ef294fc9530dd206848e9529d868e22a294dc24d05a94a662a69181232930b63468c2c9ff312347fc529782aa14dc904529593e6464a949c4b7241219c46669291847a251a86dc63b122a452c320861d0d5e20e44f985b92336436c2f581a52325482622481552412420a694c5b10b662b0c49a8d2909e147468c191d100194a3e2a9901b1bb2333411e865aa51b111c403528b9bb244f2944c1a319994a1e22388509fc70a4c7f14fbf929e08fc1bd4ee3a50a3efc7715285827e052406952838dc20d344675281a20a49e445e495d8882257293fc02108d62b924bdd1b712f63f6293ec3a3001a48962629224a4f7069c80d878aa2b71b3c8ad5241954e38b40a2910aa27b16e47e3865b1d2617aa867c4472481350e6a1913c894f16ac36786e110a620341f8884d0f6a1f741f789a11402133426986670d42129c18f831d020605a4867527985261fc2300c53b0c01397649b85fa832739740c9526f918223c4937887ea4ef240446d91e111d149d646e921311ad49ce2c49271829205143dd854ca4df057c05c526d874249ae63f800ca4d312dc2a3910b09d539c62e284491ce12e7635280f3173a3bd25d1c5c70cb619640c08ba29517007c545526785823162932c5890e15208e2618822a09b41344785263813a0032812c707204a15324a1c05f128549862a884b70de21bb41b58dd508d2118492fd1771c59)) (q (ReplayFast.packedGroup 6 0x3ba2689c4bd1a251f2e00387caa2fb10ac8be4caf8cea32ba909c621242545b62e2916ca1830c148604dcd935e37327e9c2a91fa50f1e86983c6a4631a1c93285bf15e228c438585931452186c019826f0cc23f1c2308fd6984330840125219896e49ea50fc0f3143d338e2518ce2a0a3170c8284bd9928e2f62814d02901f5347e2098d1e8f970aa43e550e78912439a8bec14522f93d562e18f54a067088c8194c3f8c3e30fa905c5b9251d47ce011920aa27f053489f516d8d4a45b28ebc2a723e5431e00590c693cf1b444f35099a132033a860c4b521813fc60058ff09fef16247fb4f6f851a3dba8aac28b1591337e1e38cdea2470bec92151178d1e49b27e4cfc902a9294e3678a529b9b09346e64add8b862b72861c4ef21853f462de8fd09fdf12dc7f7508d83ae0f9a836c31722a93b162de92b29d6315449184e9b8916448a700c2a120d9379637a911699a3141c7584b4987a23a6a4d7c24d1d89250e14686cf1bca2d22398c38502ae38022d3c281038e0e9483b443782ae167c66843cd8aea385a1c7c77b079a13c42b8843686af017c2518ca7203e06244a1801d0e761f5c4d74193871e1a043804125824a003c8eb921923b2169c1ab92b90a360ac446788df1206064c43d45a79fba12f414e92bd253e42320c9c3ef070e242c31085ab0da6467c45e89530526169c3988227101a1eb44d091b7032548668eb92b90a36350c1ab51d786ae233c48586d323ad3d762dc866d0bca3d742f34d439a86233a8ecc5b90cda483c2f3435786ae245a8ebc8cf220a23b48d8c38714b946a626284c323360664006519b8d4a130c4cb4a65a20a23b443d90f514c946168eb88ba9a870e1c5724c31920622a443d8ca91125207640e890886af04943898fdd024a1c4c1ab8125001e1c4c3608d430d862e9c38782770752051461885550aae254c7e48c15127e08fc5ec86511ba6148418589e89c4736045108f3e9a871c2c3878a0b0d1e350a424c629112d04960928849001e12f42dc92970d56265c71181770019440688088e4a2b318a444951078e2a1b0a711c4bd00aa01444128e22a20322bc48e88d5192e220285dcd89217543de559887aa1c7107c4dc4ed3834a474a67fc19f1da532668988d8c824b049448a4ba18fba2e846818aea8fc30d1c14687e086c71f743d68aeb07c62d5a092c90b1092003c09290e306c6233a5d0c40d09461e843f4874d0576478427a85b10b66017c09a8c9886c7003c424812511be0d8c35284a1174222a2092c8cf024a237c42485b9001e23b450188530fba1eb457583e10bd206949564125919e237c424800f0b72149c0924ba18d9e2e82092c34d0d9e464c429884d10b21f743d087ad0f6a1cd487b88b511420e044ac8b2719fe08bc6438ab922b606fc09250f78d9e464c42987dd15d60f842f481850d9e464c42987a111520d3459388bca1c716e45c584c50986003486dc19f132d417e2f28f5da26233368d78ccc9dc716e45c54ba184b62e84681c1851a052e865d091929d5b44bc3884e798b7617926aec121027e058a5c3ca2113152b2e17e86c293170a4c5654849922a35744c588cf0d9e4a0c42c8735069a21224c5c903001e1b1c5c3851b13152e1e48588cf11be3574367928310a6216440687dd0e6a21ec2d5849b0c4226845c392c311793946559886e9abb357495c851b11be374442991989ba31f744548d979cf221ea6aec90b233635746c2c5ab1205357646f8d5d230a233a6aed19310a644043a64d59852637448db4d43897a49c40194d378e9a07b200cc01903d92c5658a88ae999731ac665885e9a63342c16882d321de436a689c29d098a130c75692c11795342e024810f01012b6628d8f5c8b4f057c1c387c30ffe218456c83bb08ea169c7108b6506920d2c12c8499129525de14486a112ee0b42668c93509e13336749865e992f0a3455940b7914202dc4564c4da1ee188495f4b1595662202190c321118926de51e8e788fef16ac668432191c6239446b80b78ae6009a007c9b7001e02dc25b83c90aa21ae42738aa709ca043c49f8140816f003c4db80b706421fdc3898d128fef26dc19080b7001e1c4c68c914b0fed0c8600789b7016e2e9c33e861d0642242c47688df12060fbc9098b1515d530c63898ba70dda191c2a44bd9a5321a9432f49e99126233c4858903115227a49564a8b919e22a494e828d15152b9688388de959b1c4c7ee40b7801e26dc25380b68fef254c1248ccc8f97029c76d44a78c7244348a5866d094d02de3fb80b7136e1f2c95c851b1133237c8fc9106903b22bc44c8ca911011f2e3fb80b7177e233c48b890b11be240c36985ab0f951fde05b88df120622a448585ab119e245c369828d136e0b6429387cb09de342c0318b871b0a1f8a3e5c8ed21ea43cc82f47319b2e133205bc0b7119e242c481863f0b561f2c39840b7816e242a3e5c9b7060e003c8cf92b90aaa155c4a9851b1baa30c2398c9170da6237c94088ed0fce0d9687a91e084bb2c5c91140b78c7e09744db8307016e240a12ec9b7001e4ae435c8fdc816f16ac4db800f11be233c48b86d3053a187488288ed21e628fc3988dd506e61554220911315c9003e4858915136e003c12e87f7016e452c1b284b70b721aac454881d0d721c3c3e588ce903b12dc27284e92036012c666819d055d) (q (ReplayFast.packedGroup 6 0x218442987ff11be1ab405b81b51222281c1b289150b72257c4d2c6631be9257e1ae85e712be17921b2c63906ca22f2488c23712222834704891692bf0f840c28aeb13962c9a488c4a3134a2abc4af8910934b18e42b983651185244657584270b4108de48b90f5046e1c021b1d235156506d6009863911be04d443088530d5a02dc1b185211f12281c61e8301036a1f644d28910836b281c31c891110361db46cb81b492232954488869f10da2acc4604363881a18e435680b706163e2450383630fb2269452b8d6b0bfe17f45f18fec86c70d8c48888150f3e245456f835d1a6d244620685ff14aa17f469485a90d2e1f9c488891486c7128c2068fed10361dec27a808906c53fb62068a550bfa1a5c0d98f7914c223027c4cd19122d34de59382b314c134a68f08be3a2de2f8a68cc5731f122e0a5d0c2a505dd283648e90f91fd917fe20891c086cb0a948d48750836b21fc0318e6724de0224152839f06020bc209acd37036a237c00986ad016e281c45491590fd21f742518d19061643cc57584f507c6022409a8363941a22f209ac7e9094613c42b884f5026a1f744ac89d9051624dc1b18d290bfd06d646f836511521ab405b8ba111be494c4ec87e90fba256444981b5117a0a941cf830305e243cc0448be2836b27640da87ad037638ec2fe8eaf071224d2929c6ad016e004c46f8a071a312e865d08d3786ca237a4a1c28b128634da1b2c7e906c92e8646f80130d5a02dc5038ba111513bb62c783a30e1d2e8631c89d90fd21f742518d19016a24548798aeb06ba25645f185f70bfa13c41f181350d2e16a434f8571126e2e8268cc9150fba365a583c28b0e99281e3898d1924a640ea009c8a91206004c4764437854a2b8a009c8df086e242c87a85ab0026224c0c7862323c23bb44d0423786fe47e41528c1321c224ec4a986731f61004e21b88df21ea292c48585ab0946078458387ff21e6188427883ef19d61f9c3f5880b138e1f3c2e689a1140e10b411b8012886f10dc35680b724bb1c4c92bd25d24ae1bb221bc8a9250210dc48a529780664a3e1d19270a5031ab405b927da36249ee88d9271222f00cc721d117055a03cc7215279805a163c188927ca4e300b42c780f1244a2d34006831188920c4288bc68f0442445c2e29243889219828d8c58d1cda111c346898f1fce44442a685371f0e451619b865c886f245c46f8903121610dc4764d29871234a2817c5371f0d3c36156842f1b8a1ecc02c4e7d85e20bdc18081da9c931e8464f4dbb8dfe1bec1bf867d18fd34de365828b1a6d10de2b984a30d962984429884d10ae1f743f48dbb137e20044ac81930b4210dc2d1493b8b8a3c32097c6cb025e24ea6b0c02d01e2151c2a6845f186e15941a0811d143e11248174bab91ae238c45988e51c923dca576c6391b852a2631c89c492f71b3c369891c9223271c4f98a8915d50b7e3d582de8ecf0a4c5ab44a7834a33fc190442592a6151a190c20d0412099c0ef40b982be262c3b380b8853714e44a986e5234d02de489890b119e0a6c2d5869d0d2e109457680b70642129c4748909228a2972190c1250ace0c845d58910816f02dc4bd92a295db04942b3858d0b1e2bb456681250ace23b446f8bab922a2e0634b834d0dc2214c583c7e923c12bb62d488a1113e4a8c019825115da22b43898b8095db16cc34e8697069a1b8442988570fba1fa44008adf1a0a13c41e680371269244693888f0853704942b3842515da237447588cd114e128c14d8c5f12222f343698c6b10c2217c3f48d110112281493c88ba8537237446681250ace23ac453829b159a243a576c8cf084a237c58388ed15da049462f8bcd1152245c50286d3070e28cc0448e7d10c1129e25391d8960f109409288df15da159c48b86d3226e4a0442f4aed960e1c4c7ee88a88e671ccc5764b07824a163c2c68567160e3584456803305fa2eaa6b0c8ed024a159c14d4bab874a35847f3907315fb3b8c95e4977938e27cc3f88afd12ed0a6e25186cf1406214c42b87dd0fd21d344008aeb15be2eac14d82991a02168c38e815f0ea6019a583c91511da1b3c2518b07052622f2583c40d160d02de05b88aea15b06cc6db4b4185fe42b2212c42512252cae4d691e092872d047054425a486250c212890a96132c2479f4425919e2cac62f85ab0b52159c1588c6119a6109493888e911e218e4626c66d16863a4c32d442596560ac466985ab084a240c31c8f5c884b0ac466986970d3a46c42d585670e2a49ec6268639197a41b434e8697084a297448e527b884a49ea626c907189a24228d8c8c511ae46c44724b2b8b1e163459587130b5200cc6c28b818cda1a3c7e3870c9657237c2b388cf11da2454212c69d0d2e0ac48c98b2b10a61f743f4842509e1250e48588cf2486237c2b3894311da128c665891692f7129c7ae4943a486237c4a18567251e23b4251929312f624543898cbd0c3a452c8798b810cfa1c34336913c92f724543899273117a224c879897aa5272c14481528fa486250c2c7858d11be159c93d8713251e3774019528f868e2b9a93dc8f10fc221fa939c30b17d1327e59382b70312327a4a1c8cf11be250c4765271804e23ca4a1c4a3128549b62568411160d499603284cea48704944894d298d3a34a288ac6f52229413e18b904ea053001c8144ee98da2) (ReplayFast.packedGroup 6 0x3474646481d836a04943c685670026146c1858a69187a20724e8cabb113d207636c89171216237c30e88cf120632342d583ef10c221944068801134217346758d011e01174648b88df12162efc4678903237a4a7445e88a90da632342d583ef10c6218442f88670ba21eb439a8eaf069e0954499478d80262d0428d89d10f1a06d425e8afd10392d064e880170f1a1c540da8013097a289c5a0881d903a443c2dc86ab1f6a0a248b08cd31ca12d0689180a306061f2c042478d836a004c25e8be313a24af431f878d103b350c46a88e5115e0a3440e49d1802606d4092858b0b0e0c044e8850324420bcc17a86a7054e0aa41d7826f04ee490c00649d1802606d40928587097a48340e58b411842317414e89d112763466053800c9843350c48b4b4181462d04288826f04ee3bac77c866097c704942c384bd1dc616e43368f5d172247ac8a582a70a7217ac4aa82491ac52e0e8ac890a96170c045f44af7854a0e6c7c94ad5834617b2547c89b1cce21b23ddc5e50de60fd481d42658aae254c4fd8c1c836b004c25e81b5053e31743a886ab12762124006922b01e6206c412858b212e00cc72282211dea3b541b384410f7619720dac8df0026099436c81b50b8a171c006922b01e6209484b8917151e2e7461b896a951f03cc41285670b162ff4019834523891d8e12481b0836b06d41328013097a1d8c28d8be28ec706d456a863f04ca1b6438a80130d921d8c5c18a8f0cc640bc57b8b0b0b0e162c8eb8b15849606c2585c4bd0a1a3bac2a24af7922e2bdc8cf4763836a099436c80130ec62c54331902f0606055448b8af78ace2bda56ac2650db21c5400984bd16161a9c2e285c715aa003407988251df2308428d8d190b16140c0198059044243740434d198026467c61b8b9c984303cc4128ad50db212f46fc850d0ace162c01982211dea0d145fe88af06c637444294bfd8db21b2c59b9146961709940da8013097a2c2c5f1cb151f022f8a105c26b04152f8e25e9204962b1b6425e84490ec6198c81781550a96159c90680eb0442198413b8b9f06760a241528af716292e7e126837c970712f4006922b01e6209420f850d0b1600cc1108fc71dea2c5e12687ba9617099436c87151bf6004a57bc6d9174a21344df9146951f088c25e8ed90cb6111c775869504ee44d42864a5981462a3a201c469080509960da801304ca245452c92570d4e310c079849d104a0d049148b9c94b3296425e86ab051230c252cd2570a3612f44c48b911276171c006809d01e61274287882524523bd2132c01314b224541329256893b1ba481d84411b65099600981b515ee171c2e284bd002a0ffc13286bd001a03cc412849d1df22c2c288850d1dea052c91342658b8e17143538ad5001a03cc412849d16163bd45ce833d17f209942c590d704052c2e374903b0dce2c5a57bc4bd13121aaa56ac2a51e560c0449d85c7001a158407980a7073a2094566ca2905e5296648a851b097a37e44c48b911276171c006809d01e61444412841e931312f415582ad001a11244c4893f0dca37224c4ce711a762d3a0dac8df14b206d438a8013097a1d441448ad5159a12f43a882ad055616e428d80170d8200348a5844907be3c644c48dd9023203ac08e854d0a16033256aca59036a1c5400984bd0ea20a249398acda1ee22a252cc1b5122926262dc8b3b1312152a0dec1bd0755295658586fc925f24bc3704a3f8b56188451f4a0d92ae2b7a4e5c4471fce152a4c4c0eb1bb1258e0d290fa92230e7c140481b81e61a945ce881b0a9905c637d86cb02e11ab62518a5882e32834460401382e21ab405b801312222b3493e495fa4f200ca488c171122e3d44485484986d6212492c800c9093254c52286731841206e2208ed48f7719ec7c389888ec7130c2248b3b17fa46bc8908f9685671aac49d905482e30acc35680b7002609640b8472b8b720a7c0cf902a8567004c35680b7053e0acc8f845f186120d9229fc639060e402a1b2c29f1daa3b5c16881a700ee0092159c5b9053e067c1118b9f0ce219bc7e142598b7219b47b282378bd605042f34013802623b20dac5b90cda06d47d086e912a6086c1d59167037b14fc19f41b58cda358c7388fb12075004e009890a82e316e47218135074600cc2c6868d251a111c0b8870a826b390c73692710065004e35680b7002604d40da867d11be06f437a891511520d741b28259046e15c42ba822c84b3096413182610f7508de145835d12c61bd4251872b0f421eb43f48b271c7613c42f8874d046e0acc3fe472b8dea1ffc1e6823686cb0d94342c58d0b1e445a1b2d065117908de2d08477045b1cac34241bd91be04d40de89170cfe1a0445486cb0ae6382457b8853109a215c3ee87e9137e20044ac8d1114be0f345d741bd8d5a02dc0098135122a06d633e85b90cda196432d91310436088c4aa4171931e19847f39024826b22a435680b7002608dc50381b5026a214c3ff88df02e2456414581bd06ba1b844b1869714aa20543cf82b3164d06f6503891482e3456420684a3122a0d746fa86e1079a1a5c34d8b8314aa2acc2b888151036271c3bd92651e2e2bac4ac8adf09ea0f8c04982b30ebe1d8c39e8ac30e8208b40de8170846f06d446f813510c21ab405b8237122e2b544248d1886c724741b18880836b22a40098639026a)))) (q (q (ReplayFast.packedGroup 6 0x130c2248fa293ff1a2c3304985919e321c45e47bb802608743dd858f07462fca49cc00b006610743498c748f7708743dd858d222d1eee10e8013186e27fc3dd89851271326691c81609273004c31985bf13fe004c10e8c370066087400986911fce003449c8ba71f2d27fe009821d186e131407989fe986f0e847e547bb986e00cc3dd8012986f087400985bf001a2eac7ad8fcb00652eae34884170c25087600985bf04392cde3d68aba942b261c6d949898d962cdc37d49858f7600ca484cf5911591506245848f0c2508760e980131ac2242400582ab21d62e442a0821c921326147f28909130a35840e9898901e2053400681bd14292c5e476910509e1262635581d324ae26242ce4a9d88d22a72484cd6103a6004c48486a9098612f42a08bab043b2c5c019821d068609dc20e8c7497573f9c484c013162a242258bc14d169924260098b6b1ac2074c4848633162e00cc0788f0d001a11246b9902f0cb205043038822962f383434582210cc2150c2248b171f9d24266b081d300261c5448486ab055a2eac2c58c9897571674852843c921335840e980131212167421e8f5b24564292484cb6b03a603c40a68f0d001a11246b9902f186e196419e867d054a162c2b38bab1e1e101447684a309e2242465d87e69e1b052c0a68f0c9e1f11244118ef11ae509ae13582670c2935860e98013223a3584018802f0d523f9c2a081d51e1d358600987bb0026074c245848f0c2600c45c48e309a5323cc45788c31e7e220261ac8a911be44145a7c90310f63a2c4494b15855643aa50fc00d0892214212cc0211869074e00985bf03a6004c12c87bb888e1a244c7478d8912121456e4217842e0d0212cc25903a63f9c4c286ab20c200320e9c0130b7e004c3c686330c6e287c155800b000e2d3c12c822303a612f469480f1068240cc3048183049206c47d8922c83a70aac0098b6b1ac200cc0e98b151c191e3612c8a1f05562d3c0098f5b1ac2004c7ad80f1212e0aac1bf822306821e3488989af0cbd1e3600984bd0016110476a87bb206619f420e86190366245c37586fd10c2217c3d689f30f1a0b6c795c28b11511eee00580070f7535865b58d60943f3cac7f380130c662d3c12c8a1f01e60cdc0068155205e251a50fc0130c662d3c12c854d0a8e117c224902f0aca3f1c08e8a1f00193cae5a7825900263d6c0788a07001a13147954f5b887a28a44ca86149e572dac2a3854d186e117c2248565001a04741568ee39a86287a5a7c0130b7e09640098b4f055643ac1558ffb256e088c379834101d624fa5a7c9851fca261435583350a8e155c5a7800c930b13147ad4939882e24e212cc01304b2261479590e1205e30ac009898521c20964795902f1dc5438600989851e5616fc0de4f2b897a25ac2a390710d562e2415590a52265261600989850d4e17042e1800d01e648944b58dc512a526164c2825900263cac61581bd205d3cae4c28f2b00254376452828b11713cae4b5868902aa49aa4c2c259130a3cac81790dc97572eac44f50dd80263b8e77190d79c1a00ca795c985244a004c77181551a5310748dc868b0065261600985bf130a06f62aa903b12a6155c49f821b037924264748909117215cc6944985930a1aa48708673088247a437949858d56078c4c28ee78cea1bca694ca5b249d2d3e49f8b4e887b18647b1861284b3004c2db8259097a3cac8ff86ab055a003485284491a51096600986330b6e096438a90d70062099482a80130c661b0c4d98521087a0c249398cbd186e3b9a86bc2590e2a489464cc0130c661b0c4d985b70a420c249398cbd0f76002c2618ce50d560fd464c47bb8b6e10743dd8996a0ab12242428612887b25ac2a284c32582466a132c615091a186212cc0130c6616dc1328259087932661fd91271fe11eee9608618887b19b45a18c990bc9099600986330b6e431c132896b001a10f433c87baa04b1a3488d500780663fb61808af69f9f350c77a8fce99670a2c6594fc39d3208327dac8e9120222e48e5888e9f633b5419589af08c21522535c6cb0dfe29ac6004fa1849606ba7c9c00b19c93e262dc821b1bb2197a7c0c63f0d813d96011846112a93d461ae88ae9e3317a412585e49e030a2c4974ee3940e03c49128b4d0019281e016802f062104961858c3c8027004c0da8589024a281c92e91b1002606d42c4812524ba49ea503c013036a162409284bd140e47fc721895f1beb12f43a88e6d066a20926f2c02f24f10aee03182ba9ba3008400f867a9b2f09d43304d7d915a230414588ad162221fa566c0a306062b346624d6f9556319a40dc4bd053e1aac5f1800d01e6206c2c59007006601641648d439afa0d02654c28b1951241e471887f1f5a22b448388970d423a2a69dc09d0a2134de05480329a5312f4899854c97c70aac6b749b7936e38223c6c8c10ba3298444d41b5922e17443c681b5024a159c8d6886116831eb44d0d2af119d22661848a68903b21c444f8d811189174648b881d002606d409285670f1a174400a8b4111be1c5425e914710c220343ee89031132317418386c50d861404485861d07de16ac4d0813b030a208c00682a305a6016c2694b41894e440448a8de5228e4a5442f45d18e2a146c185927314e61b2430e85d0894f18e418384a6903b06d440e81250f1a159c48b88cf10f6) (ReplayFast.packedGroup 6 0x249420e85d30012112450f854b004231a2492d18f0879174e20e83cf0ba63ac242ac5dd02810ba62c6858f127216dc17483f710a91fe638c870c8ba712dc74d83cf07ae45dc71743558b822eaa174c58f0b1a02e42db8f190bd210f490c81a92022264c0e6909c84a72e3c8cc884d10b21f043da87351f320d7456b825310dd0a0e4658fa70ba502e605c84b706aa162428b899b20a6106c20c8f9b0e261fe42df868712b62fcc1448eb900a200341d682e914523d6c8c1828301563f5435d8663002e035402d912912290d5605c84b706aa16fc34387f912be16342c789250066449c6e085b520c2196a4afc6870b7e2fcc31e8fc9083a39ac3098f5504e638c2492c7f9017212dc4ad86870b7e16342c78835127213ac8bb804b24a11fe605c8311896e256c5f18e43055a1fe40069011062121562c6858f1e1d211e0ae83b890130a7c8a48367047a0d0231ec6911d590d5605c84b706a216fc343895b1b122e24006844918e2201c6ee901b0e26217492f4351854e43aa13fc1cf20ed02e605c858920a6145c13f84b710120e7c5c483db184903d64e682f6817303d413f85b91b1212dc6b880b906a21c0c624800c86a302e425b85b904fe36246b8871312be0d5413cc3f7001903d607a80b90e2609fc17e84b70602257c42340f584f212dc13f80b90e26257c07a8925257a211a07ac0b904fe12dc389895f04f228843638d710c7a0d4495e89e90046007c24f80f50842309c00682a91b123b6c7fa80a50ca2110c0194351817209fc25b871312be09e451086c70c7a35c41a8829d10aa294e62c800c8c7b12dc61984dd02a90d4613f80b9096e1c4c4af8279144200542d389e90046007c24f80f50842309c7e0863d08560d440064a218c7e24940074279896e02e4389827f12be147418186c70c7e003c2c6858f0e0e1c0c417803323ca072c13c901a92bf0e7c7218be31cda257a4f4c4b71a6524962c6858f0e0e00cc0e582f505de0aa462a488786ba3c023fcc4b70b1a1a3422390cf0a9a17148df427f896e02e4389827f17c6379472180330b1a1a3422390cf0a9a03cc621428382c2045408c84e684ff233c4438283001e1474363830b01721c4c35f88a9122a2efc293835d121622f48de889313421fe43d587ad04fe1e7c3db87c3056a094c15b488785062024443425386ba426c8ad8a5302ba05a4129488781721c4c09ac13512291c26004800b055e316231ec711001e39b4105c0331ec6082a141c0b90e2616242c6858f0e0618f4384891484f3085414182788e131afc28e84b70e1216e4355883509ce01bc03c82af1bb2460a384c8cf0a3a20bc45e85670e11204603784e88e131b3c35f8bbf0a3a02d425b84c9121623b487989e91152240c18585ab1c5249b436384af0e12198c0198141190a48f2384c34d0d9e3c9c71990bd10a6040c72446bf8a3a12dc770807b061248fc28e8309124a0504363463d81721c4c2b385890c7a162409a463d91a6230443f88f102be262c68d87b0826b21ec45e88ed119e2e1c24d40b98c7a04d405c8ddd06021b0c808800e84f72d142d240b98c7a354425b83c921ee221c05c870f0e160dfc34783a9028a153487286bf0c8e19541bb870904f6093c0c291990f832efc42988590f421cd47d88f988e131c2456287c08e1338f47cc40b98b1a163c8e1863d1aa2163c0b183c9110e0ddc00a84b70e120ea405c826f04d216e435588350cb619847cb8dd90a86012c09040b986fe0f2444390f701721afe46988c110fe22b471188f081731c242c783a921ee31b431e912f145209bc13480151442221c7528eed096e1afc33188cf1f8e251c32e86a7001a150c02c805b10f622f405c88ec8d7f00544438bbf21ee18f425b86bf0d86080c30e8185035e092c8cb81410b5213ac02d90330b9e20443d3873505723e6235fc015110e2efc31e84b70d7e081c0d7824b0046251c1fe84eb00b644a2776c4b70a7620d426f86a70b8a4532752c3c9096e20bc32e866320c213a402d8b8f11a6230443f80b911e12e3e7cf8bbf10a621643d08735171e3e62510c4b70b8e460c355883520c2418c0bb8ea509c9221e87b863d060e2b843628be9001e16342c784231442470a31ec8871bba18f43878e6d201d18f66ee83a70c7a4b14385463d874e18f2443c887026b495c09a8e431dda409431e870a910f47348378ffb001e43dc38488869ff71b04361851d0619221e25b88870a3a1b0431f914b24161392443c3c9115224545df84b7061a1b0c31f914b241613ac89e805b0cc60d747fd8f6f1c661a5c443506fa1ee41bc8e650f78b122022837d12f096e108c83785b910564332837c4b70c7e1b04510870b1f921a3c61983a91f4a4904866814509be45b2510c4b718ba163c38483a904de288483790e19a8a418432e506f904648440064a21a03614e441a84df0cba1a9c125929a910f231c4588887144221ba830cd450bb219826a8c51d1bf1288671386a103e1259e4b38a211aa140ce43b88b9119602e44744ffb90f223ac46680b911753f668ef88cc9b9f373c7584fb186ba0ad27cbc639094e418c1574ea9896e154493086f11b9e3aa42754e27881a06ec0468e271fb13af63458ebc9e7f1a249434f0f883a10f2786c99719ca06a401183fa9ac3073c1808f8f17b52a760098a9d028132ee837883098eb)) (q (ReplayFast.packedGroup 6 0x329c7de8e5f052a3ad449a83e9071d0ede35b883f106e25e44a085ff1fc50d2634784428453104420984af12fa13ca070c693009e3f2c139802d186e0de4137870b08b6150a00dc5710aea128c3598839106e210c4e387b712821cd408387410e8e1ddc07088cf0526321c0b3898b00361cea0b3c349076e08a418d401b8e821d6435988390f3e271c00d885b03d6019c0b38ab48a8700c4277802d12720032241c3490e790de600485c106f2186a22dc4c50b7e196c1ffcffd0dca45921bcc4c307ae3e8a0e8c3d70839013e808804f06f2010c00981d115e21c4c2df868f1c86163c2c6858903ae35b430a86330d7610746c4906b089248bc42891af1f0e2e521bcc58911da0de42b38e43009e2a0446786cf0086004c34788bd237a280c149899310a50de6027804300260744578871312290a6e2df86371d79074602180130b7e1a3c2c6858904e609bc7358faf0cc1013e0218589178a013c2b38e4303a202da12ec9d52099074638c8ddd00aa237c47688cf117a46f448a8b8105261b3c351405994062302027c58911da010c2c48bc5150207442dc89230b8e17140068e43016e1abc41f8979106e295c420876d0d4a1a9c02c83a51bba0a6c02785670b1e341404482f1119e275c17d816309060ffc12e893f0dce03a40388120809f16e435386a50b5216242b380430e4e23ac2fd81b305ee022404d804f10e6152c733837908b6192c12e88a080b3010c2c48e43016e1abc41b8a5710861cd44a088390f6e1e7c4ee88ed0a4e1bd402185670b12094472180b70db21b5c34784a31a0a02244638fdd05361d9c2b388bb230a0e04149806d00b2035c2a180e9127e1bcc32e8345041e0c6a463c90b082610447f18b1683a3390c2c48043178a02dc347858f0b1a074430e89230cda47645a19183232e22a40c28fe712a61aac6b18289068a27820e8ca81178a302c5d581d10086159c7218589016e231c47689d7880a0b6435788430e6a20dc52b82511a0a0224510890b082629f4454929d051a0d3c4eb8bae94fb128c357883714ae00d469c800d14fa0f8441148558cda2d0c42a85ea9817390c4674bab93ba149c37a80430ace16241288e43016e1b64357883714ae1b5c4a088ed12161d9e45e91bd082610443b34b179a0a2efc44d834713ae0adc1a78d39175d277602185670b12390c05b88c78d5e20dc52b8b168daf440c46688c7116213c42798413011e024449a89330b660a5436b89dc83a30e942c4829d1756362449d81d100192f1648986b30b7e010c2c4868f1c86159c41b894114ae233c58b84051cd635b40d991bd13092eae8ba8b8a9503010c46f49df93be13c24c9c4a30f5a1fa43a682db0e4e16a4540479185fa0a7483544af895e1a844c98b5686af0d5c3c84b8f978a2c5a5c3c94912051896312890a87ff0f541ff4b45805a00c45f985bf1eb52b1631686b094430e940e882a705ed287e3478bb290a3008400f88510cf611248d2482f874a42da3dcc04b00191a160cf8eca88ab0e841094429a2fe2452174d2231baa404a141c4550b4102e65e786f28087010c05c891280871ee4342882f00861894141404380860ba400784b718ba10a448a482f80860ba400784b718ba0154214c4b70aa2465421440ef801a1944077854c905705542a3841f028626e240cc4b71a791ee617486850f72015431286af107227cc8cc8685122a1ee61748043001e12dc2a885470a8a10a422080e5232a009449f85c70de606741a28d450d560a2460588a88d0b1a14021877d0f72206434692969033010c3be87b901722eca3dcc5510cea480a342c0b905d2010c721800f0d1e00b45d98429896e1544934815518660fe489d8b4286231a8418f40438172244c17480430d0a0154312891505071abc41c89f30f71015618888cc808712dc2a8804321a61bb4378893f0222046c2a58d451c5d010e2a880b90b120ba42b384b70e0e1a1402a878b07c20a0c6a2890b23ca148c47688190086022445e829d064b0bec178428390aa476202ac6850e061c1c2a8858d0b12159c17480b900aa110414185231d6205bc41785b91ac6215408d8834850702e417485670b1216342c787070e061a1402a8441089212dc485828307c235142dc866d0d56460c00682a9143d0a0e717806f00f224fc68440558aa247942918551096e45dc71783e11216108c50f88ed096e35c416c86250d5e20dc52b883f12f21f3c41c87b7101602d42a891771c5e0f842a580d7081a206455784291ad6022434c869d0d4212bc23b85fb0366098417b82f5175e1a9c02a800d05fe04cc32c86611056198c10783250505287e45e88ed00871894357883714ae20fc4bc87cf081a20642038aaf085235ac02180910d3a11dc72e49e98342081a4c9c38b126d06762de819d0bcd249630f8902906b27ec01286f30492179a2e9c30520150c466a7890e85d30ba418885890ba624945f985bf096e24f42a39241028a21547ad45d385d216245f983111f9212dc4c943118d0e16fc2c48c37219e25cc01942e98ba60ba4492831105d22fcc7e486870b7e12dc49e9241083a215430942e9896e256c34385bf0b1a163c41a82e9189210748dc8855009638b22e9c311096e174c5f98fc9132730cc5f99241124b1a1c38580b90aa21c622e9c58d0b1e24e42df8687106a404418880b9096e) (q (ReplayFast.packedGroup 6 0xcc02a816701de3f24083c14921c503be027801b000601540b3800f00863d74027801b000601540b38beb0cfa248c25e803301de02a44dc84050a1e010c357820510721edc38781e31df23bac292854d0cbe0c9406b820f0d560a2448581070d2e4a8c1a3832281df059c02789230086000c5f5801b00aa00cc0de8ff713c6112404480a101de1ac45df88371082210c4a0876d0e6a4ac41288ac9151d09468dd838e81df12f48668c5d01dd081646589bd119906f60b38923037a1aba0f1c6470f7d06f60218003009e20dc4a0870f0036015400784bd00664ae477c8eeb083e20ac29280090016254c37281df17b22e44749823b055e2684182820482cf013c00d800300aa12f4019804317e61a1c2df923106fe3f243bf89530aaa1ba437283fb219a44f435988391086271c3cf87b70e6a237c46788a91206259427b4107924a2d5202cc2a11721015625e81e30cea086c1b68ef5128e44645f7800c8007244c027800308f6013c00d81070086000c0de825d04a20d5c02a88cf0a4e0162083c003216a41e202cc4a30d6620e441b8843138e27cc3db894114ae1cd402c821101c20a4c1c08bc7020e0b740e081bf1266023c3b9816703d50d5e001804f176904360bd81d88007000c08685b90cda30b2086c1bd0006010c086892311be23b446786af1072271c41b8a57107e25e43cf880b1082013c00d83b70a4e242c48188a9253a16ac1468d8b06ae2ad2086c10d11d90ede34684470e2244bc3858fc9085600bc1db86a5082224f42a6865d0dd2442c74982d4876f111c346802f251a19846c489531d263a5c87f410d8086000c346804f037a111c388912f0e163f24215837f005e006c2df8c2b251a19844e1893f0dca3f7c74989e50942131487f8add1d2e1854885810d080a187428f86af106e295c27a808921322b9218dc28d068e0c6a1c7c89f1b0221c2001c8ed009e06f4021801b00060a5c0078f5d0006006c85a804f0036000c14b89230d5e20e44e383b7107e25e43cf81bd071e104c481867d2425104e027870f00360a5c46680331202104c24e86a50b8e194420891952532254a24ec49d0882191c2578543171614f49114543919a3f6445382810fc20bfc43c44af9b12003224ec49d0a9a152495b8fe6893b03948be893f0cbd104e26185c515d62e2c4538de715690ede021804f0036000c14b89230d5e20fc4bc838f0cfa49d446d438f809e006c85a8710852f42d45f94003809e06f4021849d0d0e003c7ae849d0d0e248c02181bd076e1abc41f89790cfa1bd429380031176484c45c40038db21abc14b84a3106e295c0708002852f128c357883714ae03844a0883f12f2210441c88cd119608442ff8f33071e24dc14b8b56876f010c357883f12f21a1c33e88c51166237446d8bdd0bee104c1db449d837a006c027849d150212bc00785430b7231322a1c8bd0a4e1bd402181bd1246006c1d481230db2233c001c003121512be027849d003606f41d48ddf0a8611047e4837f117a1acc41b89410b7e15d414984ae8aeb1acc41b89410b7e107473581b31d5e0b6c170889d051202346ea886f219a131495092c10de6491416a4543a2264a842a644af978e06cc822449d809e1c42001c6af106e295c1088839128221041c78c87076e07042fa80030e4d0e3e1c0838912661d2c01587d1071d06f60278043037a49ec3468447131e3f9c888854d0a6e03ac0798025001a17144ae447b8d1a2eca1f4c68d0e16111c4c78fe72222078c372821b0cb906f600d804f07d21a3488d8033140e03c45a69257001a25ac24e8b9d03790fa6027801b07d21c443858033088e263c7f391110a9a1b948a242698e7e1cec3918269011e369222dc06d2551110e2e18830884b1aac2a680f304010ffe0d28305059d0846209821087d30e8c3884325853a0c921bcc1cf21390c9604f832484d31d1c38e808f08f508462b887268193244c05bc62b1205006e02780430036004c3dd8fcb0d2609bc5d3870b016e12f42df8b451f8e198431986b9205e118433d850f0a8e007c7ce40b7809e00b4021801b00261a4c3dd8fcb04e60de401890488037244c027868f1766302c02780311c861a3c2218211001e02dc491801b17d60dfc7e4845b097a03241f483ff00863be495c8525013a26e2064c04f0d1e2fac7e4826f04d209cc1bf84bd001e02dc221802d0062171c8c18ffd0cc603fc3558c5d05121ac441c883710861e7c4a0873501921ac441c879f106e25044058425113622e41a38e11133d10960188424819305dc14488bb23be442416e9063040a0224064850e88b7010c46288b305261ac441b8941084b0b7404490e28037006c47644118c961efa1ffc68f0e221c2c13783ff1f8d0fa60168c7500190846027868f1c86010c7e585bf168a1c2c1bf827304de3f2430d8ffd0cb6187422d800d0aae198c3368211097a31742a386af01ae20e440587b711be233c45491d5170d0846018841c82cf08440b3425191c6353c462401b8036013c50f40e18aea389200dc0e1009e390c007801b016f00b4018868f0b7219b460d9183232e420c8e88fe70849006e54080e109de010c72180b709460944027852712461abc41b894114ae1a3c221890b119e22f41498bc7000608a427840038ae20e047f1800300350e3e4e384a309de232c45887790b56) (ReplayFast.packedGroup 6 0x2e625a824517a23b1c5de807900de009423483f3001a2f8c05c42458e26145c25a82810a22143404e80a104890bae8fc88a9157622f2122c01f127e09140a08eb0848b007c49f8c7b0b36121c65782448503008c7758d950ece3b1c372828123020eac1ed800c842f0aac10b42818046365476386e51dd6091638491810019029e31b87d10d761c4c28b84b5014e3b1c3bc8eb117a21ba4372918d0d4e09144cd851118c63bac32c4245814e3b1c5e886370a2e1de43e886bb0dd2463435381a123a612d400a824517261c4c552802d03be492410140a78c6e1f4435d86390f861f04175829d014e2f44374918c814f145c25a87d10e2618e435d86370f86029c05483af0a1a0a745de807d050237548c68024850311a41f98141148a00342cd828100622f321d7cd95079e2924006855908d200c41408a45075d0bae31b87c30c721f0405382eb20a63654010855900fe2ef2175c4b50a2e18e46a287e10c6e1f0c3e080a90fa21aec3898c630b3600c417584e70ab21b9449683fc85d7029c00a807f0042007c1fe8eef050a002c0d7820305d61aaa3f0c16f0aa235d23e1c517096a1f0a3e8c517096a33e43628d510c7218dc18383010ef21f043e1cd9f13351f0628b84b50efe1efe017814b1492414a3bfcc170156139c004855907f91de625a84e92166011c004899b227214423b3c51d097620423a0c6ef19f61bc239fc51d01aa034427681191bd11b5e38a8cf884fb028c042418d81c2023c391874b071206dc13e818d1c3e1cfa351c6a9097e4b0416745ff8e0e42ba2fac8a511ea165e2528f9480330d7400c44c7935e3eaa256c6370d8511e62b48b05121503061818569053a03041f888df160a242c2df863709590fc614e830300f614747b486c703ee07fc177859701a9030606089150d9a172414e8303095615a41f880070016171c23c89b5193a01ec28e834505a61b84960884d05de1f1c38a852b0e0a10cc42244798b8e0a7427785271ee10fc62e48a9901822454366829d06060b6405a84ab0ad220c402d807b00da237c0068adf077e1f643e3852b0a5e2b7c3ef89690fb2295c3568d051a5a11e409680930ebe1f4468a83f10869030614e83030ad217242ff80c114e61c4c48b86d1098e21843f485f4898f1bfc63586fb06fe233c33e8c7f18260dac79a40c18bfe0a74181856909de149c2e4851d0b1e237c3ec89bf160a242c2df86ab16b620c403680770182131c49f8a0507ba0dfc32c8687152a245a2ffc29d0ad217fc28e88df160a242c328c5bf0c7b18dc6b045ff860612ac3638a731c6e1874389890b21e6245c2ff85ab0da21fac52e897906fe42b42fd462f9c6e073c82d8637018641da2ffc29d06063a244858e730112416a2fac2fd053a005c7398089140a034c2cbd2851931163e293851d11be0fbc868458d93ca365a2c4c14b0ae115d635386a907bd15c62cb80030b39150e235855e8a7b133c29bc4a50946239a27bc8f91ce623b2256cbdb039e3e3a24ec27d0706353223dc4b9097600321f4c4ab07d1109603e83090a3a406406a4413831e203c317805f00ca37c2208c30b1c6d103e47288f315363b1c363810122950ede46188d5115e13bc1a38381076d0fee14f82d11dae01f4125802487d313bc6448af8805707143c08785158600ac2568571081e13c21dbcd2911021eb43e18ad6875316e43368f5d0752123430386951dd646ba1d4c5b90cb2196c1eb8eeb226218d42f581751006429426090cc871f1464495435783021a9c622865b08c219821aac6a91a550c8e1ae838d1c1207b442c87a10f5a1cd415a8e411c1505f60be86a90d4e099430a868b0c8e35cc019431b89562e3214bc7030e0a053a12ec50d0a2216442c98051001a00cc3478c4484a71a34343841e84a316e46ec85eb034e067c7f4845f004908169489082825304a409382dc83c7069c2f3410797e60e9414b404f8c6a370a021c39f0e1d006e3f88a7705b5000e021804f0036000c00987bb020e2fcc34385bf06fe3f2412886331836081414b8fa503c612f456d90cd0a1e0fec0c2851b0bca198c5df825304ba0c6c3e08e148637394444e425d918a096c44f425391c63e4446941e38006094402180130d0e16d43dd804f17e63f240f1841c84a3000c027804300261a1c38585bf17e6041c3dd801b04a6377c7d28251097a151c287825d0d721852128c04300061eec00d804f0026041c129825084bb14dc81791ec84a716fc5f98297074e111c615927f1e7d094608380430006013c00986870e161eec5f98fc906fe16fc00d852703c63e941d4841d027e39ac30986370d721aec7188f57002e257c069800702f605cc82b865b179611043318bbf1f5a19ec1138252832b065475742058086004c2db863306aa09940f189971b124b020f1c0430f7618f400941bd8c6e2b820b3d15f230d041e02180030026013c5cc40038006244a02ac7b71571000e0018055009e11ea001c055000612f4027810702ce06f47fc870b088e16e44e141bd897a419415284890849059e08380550006013c6fa8ff9225e2faa083c0550006013c25e801b0d1a111c5058825127a39b41f48ff701ae1b941bf83b708361974491820f0d5e20e43db88cf063622a2077c9d11165015602a8003009e006c0199079251e3f24083804f176a0156027801b0006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfa4dec08104820a7c1b589bd1ac619b42dc87510012013416886bb153e1792564c8490102001c14f836b1d1e008c00f855f05d1288e17e82d0937b0204120829f06d612ec03a8b2305a2069c35e8bd109cd21260408009000e0904389821d096e212233bc081000e0a7c1b58a0f009247cc7474179889619720b3c15f10f50206120871312c60a7c1b58167148a19dc3dd8ac902f20b3c168805b0102342c01083411432193432482230c9e3d4c00689bd073a401c5c484bf07b228362ca8b7e937b0dfc3dd86ab097e23b46448537137a230c57c8880937b237c4de88b7141a39da4deca9510f505e61208ac90cee1eec0b38a450e26258c14f836b060e0bf435d817905aa461c6858021003e0d046a189bd0c92088c0ec86ab0c2a003425f8a2319122b7c7f5913695bf21843f48a6482f30a7c1b5824b1ea606ac75983410c1e2b540058179028a00841d886610062112a564c1670cda291233bc167148a09041b58ac913f619dc03e83fb1cb21af42f184ec9593059c5228ac9148a24fc339807d1e812b26120836b0d7a2b2248fc4e509ce11a448f416784821c4c4b1829f06d61b9459b902102ce2b6e10d8bd082cf059c0ba823d001a2b7c08e8adb05a216ec35d8b819e06179256fc00d010200941688e8f08ce1aec73c424186d61bc456f824100062cde2a8821c95bf0dac3788b5d053e001c60a8adb803e0474747424186d61bbc378846b16ba0a7c810824117a200940b3811d02ea3a3a4b1c29f06d60c2476182cf05a21eec03b806d15aa08f401289630dde11ac3784963853e0dac18482d100da0b3c76187bb00ee2b540ba800d047a0094389896315be2cdc644893f087e171432c867d15b61bec38086d10f652b6e14f836b06120b4403b8ec30f7601b456a82cf02ea2b6c59bc29f06120b440368b17801a0a7c25f8c5695ab0a7c1b58ad4962700348448c5695bf1c4c48b49638e26245c14f836b06120b4403b82cf1d861eec0368b17047a00940ba800d0e262b7c6448b1312c63d4c2e2893f248e10fc32c867d166e28641bf8700966f3a4419280f6962f0a7c1b58eb306820e7407b4963853e0dac18482d100da01dc76187bb059e0d944b1819f13f6003452285bb07ea117c2f286331db6027c07b8a1906fe386c32c4b1386120dac76187bb053e0b3c56f8adb8a6e2b6a56fc89913aa07fc00b4adb90c21f7414f836b06120b4402d84cf11bd2b5681f8eb2959319cc1fd4ab782de01f449f457d9ea60b3a1c2c7fd0ff61fb44df8e2a850732dc1ec861882b315b463541538506133209cc66d0b72363a06dc2470509022e0ac825680ab1b5406d8153070a15f40458055027117f65d485fc953739ec2bd8cb0952b02345af8f231a212a3e2b48af892df12944b78a929503148436040198516006253ec01f04363ff253bd0872485298e27484671779211642288f094930a748054a218d9a287e51e8a6093c7142c0a5843c93c3075402343bd87de0ef24eec4b512b5275e28b8309084a01ec6ff49d586120a743ab8cc5027e32624e8c637053a28bc8498d60938716dc6f685b4937b1a9c76a9149123e19341a049b9925210640e786350b6e09941bc8fd3001a0a9c5eb8fd11a6d26d623382d522be138c2af499f93ea1aba4c9d03109cd25ae1808c3c904326bc08f85c51041259e4d7811f0b8a17ac410c46707a23a54012466989720fdc27589af0bd500764f989c70d9a129472b86dd099a08e40858459003a20844e384a5099a11641f7866892bf15cc2b488c3000622da4aec4b5177a13a41fc856286ab12d44b885990d562dac00683f704a20d524a9c46709cd232e46188d50526232a49ec01f0ac524e60bd829f07622fdc1a1836901ed120e42689bf18cd0d2e1a58482926b356c4384925923a15b447e4845908a21fa46dc8f3116a23c41c786cb16250ece37083b30dfd0fa644083e911fd211642288c09197172c461891d11e622044b388d4808f20c40238cba908b247487c8b5f1089231e2b98845908a298a44bc87f112e230447e88f102be0c6c008808d1b3121464df8a92908b21843d687e917f63c1a415c573146626b439347e1947a280a3e8c6631801183e1a0833b028a391229bc60f0a6e235a2e5c5cb20da46223e0cc4711cd1ece1c688b68c1f14dc5f2438f95ea21ca140c28b050102e66e287b3067901fe52f838d166e2182025c5170fa21c4c0538ad9138a02e41c7807f0ab215442df8517096a1aac30785410b36052c288841907fa13a402590b28c1f145c25a90531336106402883fd216501fe1c780a715b21f4438985170d8e0c0405c8015138a12d47638bbd1a8a1f843e0877f079e106c1fe8021004601fc7b0804b0b3600b4142860f040d1dfe25a85110a1a052c3bf47c183e61f041fe8eef18451f06010802300fe001c0d7438f814e1f4405c838f0b6e0fe41fb87c1177a2d0c0d18199004a2046039800c8f832f443728c1c875f06645a140b98a2e029c363830115b202e41c787c3075e2ef41edc7bf182d0ebe5e881a316850e3e05387d11d8e2f443728ad485030d1c6878ab6848b350c1d840b9814e2b6428b89c50d8e0c0405c41fb913621b46c188b08173145c3bc87c10f85029e3e887130a2e12d431c86bb0c6e029c86080b9014633cc1c787c309162e4c7588ddb0b361d5c1d681fb05e9) (ReplayFast.packedGroup 6 0x33763768cdd0ddd2d7603b82fb05a126d64da86f28abf000c2af49a396ba19b475f89b11346047c1284d3d80e200320f1c67903c534de2db8ce513863c3420b91269a672d6c8ff4d2b891e15c2692d08916d5346e68d807101ce357450c4d1b86124172399c5690e6533a62dc866d13621bb408f80250492259c6744d0f8b72197c666880320760e146b14d098b7e18cc7ae8b430cda020481d85e50de644c41c28d8c9a0b18dc56c4cfb8ce61bb44c38467027133ce7e78d4303023b3a678c2ff214d32de00585c3196d336e2dc85e50bce33344018cbb9692122432d42ad8b722f8c3a88ce5055a09e2659c2650c3232dc8938f9298f7422458041c58b5616bc0e24849805e2122623c29f068130be3528bfb8cb6122432f4bb98d1230ba40dc29f10362ee42df86ab096a422461282231a160b4417e8c7a90370a7c01882211a860cec1cd82771b52311c16a82d119622f8c355881b03562fec2e28517004632143dd844a99631a9425f84bd1903196c33084610895206e018829f17c61aac28881ab17f6171440d802308963212623c29f1a86012468584b518b22f8c0064bb9853e2ee416782d11ea60cec1a08145188e00ca5dcc29f05fa31ec7a9822305aa422435585c5001a46cc024833d190200cc77c8bb8990300bc1d8859114161af42874c7b86760d0422881451b5200cc2c8868d14161af428785130d4a31d62428660988f01240878d0b01ee12d428b8587257a3fca27accb314bd13c627884f50ad2311a636c46709d131a61cd8e3498af01e408f84e6986f1474184807b01a1150620d854120a52cee59d845d106a35125edcbc10fb22c4e69288ce947f1ffc3fe87dd13e639547a18e5691ff0fbc26687dd10a623e41838e57068a0b3c51f890b1c6e256c34385bf09fa2f6a3edc2ad1e49165e3dd878f0dea1eec4548081060e1c546fd8be911f221ec3ed83c4870b1eec2ae80811152237c3dd855d11fe1c4c0408385122e1e3c2cb84a50fa9165e43a8c6d02be1a642d187ff0ff61dac4df8e670b2e1bfc04482a5060239d22cbca5f0b2d0e1646f83850f76157447f87130616146c61e8a950f1e245a54ac7bb122e23e436888f3164644dc1bf8dbb054a2c4a479c8610c5f1f741e2cbc112050e163dd855d11fe1ba43898081191214dc1e291630c5e23cc46c88d710e22be40af8385116523ce64487d59f2a21ea317c537113e21ac45188a1152a057c44d83858b460a941c243c58f76157404083c5115111461a0833b028a0ec21e2c3c5054a3fb446f84510f76157447f86e511f223b423c89030c7216e42f2875107a62a7a228c30b0c5d0f1646f88bd0f7623e43dd88ff0aba1c4c05a83c510be2a4c48b43c585161eec2ae88ff0e2614dc64487ed078a23cc368807f0fe2366c2958b0d007e04b404a83cb02da336a1e2c3170f7623fc2ae87130a6e32241e286d1122d0f164e3926512b22bac3f6828b0fe2366c29583c508a211c43ff87ad0fd238ec27880df08121f52238c3cd0b42037c23887d49523324c54948ff986e1eec2ae808111be23fc62b8dfb15220c042cbc8b71136165c4364a918f76157462b8dfb11be30dc0408be90beb2a442fa8876952322a41f7887b00c6057c54884d298af315c31b84ad0d820c2c2904c57921623fc46f8c3711da2c144818b0b117923fe46f8c370f76157447f8c571bf614dc6fd8c6912060fbc86887d914ae23b4557890a98af237c61b87bb0aba020443d8c57115131a631c8b8698af31a47ca48ff8c6e12b4360830b0a421eec2ae84ad0616237c61b808118ae23fc1c68c6918da1b4437f88610fba22a4558887a98db228c7ca887498d3129447c48ff91fe12948b14c579462446c62aca310e1e410c6404c4d9416446a61bc567186e1c2c624d0250e1d30de48b8c2d8f761e3a588c28b162130ae0aa91fc962715845894c278fd21f7429b853d238d13fe17e8cff034a276c14e8edb148e02b427f8b8a93b70a7417e8edb005a05240ed8db68987130c4ed4c2584463872611c5b119e1082e83b802d0415307609e81208f270ff43c949e38a22278c2864a098bce17940d38a08981700cc0ec911c97f7092c0d54bcd8c6a2f325fbc5bf0d0e26e47354beb8b7e00c43448e6097cb092c33d4bdd952e1b7a5edc61303ee186a5ecd0a50c3628a45dcc14d17712f362db900a94b712ac52d40b7816e1aba5e5c4ed09d612d42914bc781ca152a5e2c825088e161c25e854502261a242df8c2b100e24fc7c348cd919a22ec4c5887890e721cc44588d71d1623a2597c8f911da22a443d89150ad2057c3668b2e9787242c45e917b11252ed67f08710976745dc86f854a97570bec6624109971a042216fc08905bd26b673b89ad1cf5296e2bd8a5b1ced2ea6233811f0ac517ce03b837a837f0a4c4a08fb70be606fc41e8744800306240008e8d056a042c5e149b993ca19821bcc3791372073c494899502920bcc5cec41908552e6680d925e971b1bec13186fe970f16e433686ed0bca119c6e949bda25e1c34247870e89b32f4426c90468cef03f40b18120848311a4272408186d60a7c1208081000e00244de8677097601d41688e8f0d7a008c564c3fd09d1212601883b08cef258c1208713109226f433b837f1592016c48b878f1646218443287dd1002168c46f815f09a60fbc43b4b239fd6)) (q (ReplayFast.packedGroup 6 0x181e25a88df122e0fbc25a88df097a25bc47c45099a0a422426086a90d4a142c28d81010d8a240c54c860701421424843861b02e605ec3a786a305a6046c4a7474f896a237c1f78893097a23e425088a912ae063c5e08713101e1f7448a869720b1181e25a88df0a36040448183ef1a0a005c36384bd11f2130428588bd010a034406980771bb6144c20d8607120e4a14388896f122d142e18180a30a161aa454290888a170c0c28d8cef1256106c285814d0e9e1a9c566450b8ac2142a3a7c51b1256106c677814d159a265415382a917b1142e852850b17ad17d60a68f5a848717d446f824311f2129448b86d10a36049448182b1078a1f644e78d05121616ac3a2874f05120a2c46788bd202a09f44958cef073a35fa121c51b024a004c1218bc5053600ca2fac8df10f60ac448b8c21136e1eec48a88f9075e17d2551c91721ea23b40468b5f00fd1b5e02586d6825f0e34097495f92be22d2208c51d0821090e25e851b01423a120d7c63706020d4400a8da31546090c0d74cd185423622650c917117a01fc4544c4f8a1e376c0664927860e249a59bc419189d285608d8249059a0dd2378c003166e1eec6e786f10a3a40ec50a8ea898c70c2c2564679a06e2f4433c8ec0989b09cc0ee49578e2a255c3198d0e92af237c48b88f9117a0f144ab8a928bbf1aa435281830bbe30ba13ec36321121aa4181827d14b2005a572c6c119d218fa13ec51b096a1304181827c86470a2c191498d8e2648c2492c849196113f6844898d09fa38da1d4c6391a110d8e45483a9096a12f448b836311be17d447c4363894212f425a83a904a224941b188e4924b237c3ea856d15ca24922fac56d0be92df67848a6086c722041b18a3d15612b964db887482af055c06f4aa9956213346508876934b0d0c80b833a8c7b1aa4352863c8a0b0014437440180c636b455443a9896a100425e86a5094242242608eab0752141462684b507520dfc572481d90a61c0c48a45058e261c142828853115224543818223134a196a381ca972325141648587130aba1c141bf87dd16fa0e7c1d3837701fa058c09088a90a0a1c0c8c988590e6a207462ac4cf099a018c1f08ca1251621da5bec7dd254a22a455dc7ad0f421f741458abb12c214141ae8b27056e1c0c53080370e9a216438d8735045d1c0e366887515622362282c87f1562238a1d4d07b0a0a100425a84bd098212fc84486a909421a9420f87030e1e1c4438983a90a2602246d48b4d08ca2a5c8c988530fba1dac3d692a511524554958446590fe230445688e3256a234a1d4c713002a1af435c868f0752082c960817b041a036c142865f0046112a1d4c1dd1706245445483a9030a060c4cb822308c90ea61d486cd06ba298442987dd0f422c9c95247038a0a422435486a509f6164c01987030e1a1b043628c7703fa0c32381c5930e06241e844821f1961141626084bf0a0a164c2c88cd12391141635487110a0a39fc47ac68d2095141638784010e221a3425f86a9083e3d8c0548f3b0a2510062008c551b562fcc26084bf0a0a164c38191b88803422435292310e0a23245be840091933f0420d8adc880348c43828401097a12d4389870709820c34080890708ca446c1d1841b0156144a232c8f5152e464c42987dd0f4222a446488df1b6235d2200c6a50d7213f430943a990ea23dc46c88a3116e10044464251875e16e433682bf0c66094400983a919d21c4c35c8c6308ca422425f84c119b644c406e8803185e196c22586950042117c016827701ee2d349554cdb897e422433681391db23e0c54f8bcf1ac5318e33685b91dd604e46ce865888cb1434288814b18c63eec2cd43a984a20afc2dc808113461c4c35d86b90752134484487511716143428882a31d75094615f86330cda145c25a83c70ea21c4c2328ec70ef22e4c040825088cb18cc2dc83f70f86014400682a7030202ac32f865b005a439a15fc66d075e2d0c2328d0f0a2e12d43638751057e05dc3dc8ed102de336a687c5b90cda17945a18f5d226202046c644658b7219b42f28b4307ee0fd41e88f5d0102343a1d7c04b0c722b6423283af0b7600546c5866d168617941fa83d11a1d362e31c84a7060e2922684c5bd21890ebe31c83af1b15229e31c8ad9002a129a1d7c5b90c721f6c1d7800c88db21e455888a688cb012c2db8d8f0fb61194863800c88cb363c040804b0c720e1400585b71a1219b41fa84651eca11b26c7c6391b17012c7ae48c9919223144378dcb1139362614e82a3214a37ba6c0c5bf15e21a1c5a9814d0ae226f4639848b15b91d3e146874e9aeb21dc434882d10d50ed620683b5155d35b643884a510e91dfe28685110efe052c60b84e89ad71a8434e84ab111a21d445b8e2711ed32a645a84ab116d23d647a88b6831b33ac0c648f591ea22344518875195223626b0c8a3094a227a439c873114107ee0fd88c299f71c340a6870a814b0294006416b8b661fc40b585fa99430fbc43849b5922e233c47c88ed0af631aa42ac66d0b72037442a89b497772e2c1a4908922e9150e37885430ddd282e5058ddd177600ca2b9c8a1194215cc00188ae99d333ec6744d5d8b7229226adc5b7060e0694027820d048e06946fe4d51801616f486d4b81813608045c0800c9a9b16dc0d2804f13f61b9c8f74ae18c722b8268ecd1d18d5) (q (ReplayFast.packedGroup 6 0x5c0f28089013613dc83884b71711087602c80cd21ea03844e387fd0fb21f1c52b89bf122e23b405a88df220a34446358583119e087447c86d11526366c5c683cd1a5a2eba070c41301c203343a786b90f46240c38a86bf1152258c7ae47a380b2104c35f88df198223b23a7c05908261afc46f88a9061223b40808cc112051bc61b98c4a8d7f22a4060c30900b223b428e84110d7e040400b88f9120603044194413819a016420989030b1e1bc448b88ed11f215ec46f89030b6e18cc1588aeb07c21d3c54888bd171218f46998ce48e9f23e448b88ed0af6324c4da46f18c660384066821d1eba1c522c7c2b1019a245c02c851d0822040418188bd0516163c31986f10366382c3d68861152623e425b82ac8de316dc3198cb28b1f033488644138562033448b805911da104c46f851d08223b7c0c688bd06060a9400b81e50112026c8388b890972163c2eac4b711f1163e3688e730fd221840068a3303aa2dda0f2c2f101a60344942807902c1063602c80cd11be063448a90f50822224c0c7851d122e23b405a828b201207941a2835b0a1223e43688a931dd201fc43085ad0b5e023c3d0871d19920ae2284c51d0aa205bc03c902683cb0a2c0c78b27144a1e8c3ce8969137e25045498a5f1d5e23e434b81e517da3ac2209c3ef00b22bac476418d81c2033469140e1819a016447680e10606327478888df12060fbc0c689150dd6104c4548a1f15d5104e066818d0dd6245407083031e22240c64e88df07de0164476891721ea2bac06087d9138e1f7447c89bf0ffa214c40b821d1aaa233a0c6c0e106063c44481805911da063406081959fba23e20c6c0e106063c444818c63112622a40c78a990d8a327446f83ef00b223b488280cd122e3b7c37888f919c6163c40784990fc61a7c20987a7193503860668059032a240c070830b06122a6448b88bd201222a41458893031e265448a88ed21ea3b7c37888f90da212ac7748e77194216b42d7886110ca219c3c487e910021cd42c1818c81c3016445e81951206033448b8d5311be0fbc070891518c625bc47c86f11fba3b7a070c059117a06544818d5311be0fbc066891711da394c7b940cd80b2033463185d50cc6142406680e1122a1bbc02c844f1206000c47c88ed0606327465e8cdd01822f3c7bc839f0c121c322eac0cd18c601642278a991206224c00188f911da1d3c64e87d311be163c06083ef0fbe1754454474f80b2033463185098b7e1a1c5788b531b0233ec1d08c0b0ae2121c4c7444f8c6632f40ca41d7960e22f2070c0cd00b2075c0708195936649cc31985b70a3a29c469b8cd9196503860eb88bd000623e4366890301c20c2c1848893032a22a2070c1d7019a000c6a988df11f21b6426483c50fc203820ebc00311f21b34066805911da0c0c64e88df1e22240c1e280c10fba41644544125947a0f12066c00311f201644768713122a1b34092874f019a0c0c7bc82a5073e075c08086050c12073c178861d12061c4444980c10b1222a42438a611e262bba066c31711f2245436680e1089e214c42b87e9100222f402c88ed0ad21b3473980890199113e53086e111520d141848ec2819b10442d18151002e03320cac35d05162cfa066c0cd186e016c44388a881c322f402c88f9122a23b42b484ab11be11a43f387fd1ce6038468085a1011e065436687d90fba1f1c429852b0a5e395c22785088e9f049418b800311f21c4c48a805911da15a436684ab0d7a1ae428e88df03ae22f423487e70ffa39cc5c780e11a0233ac0478aeb0fb21f743e388530a5e395c284c0df06be349a234c8df11f224544e3801d0a79075e7bc82a5073e075c178809b013e41a401990712152184a092c00311f21c4c48a805911da15a446781250a3a237c501885310ae1f743f48801032b2e3c57541258e262454467834d000623e436685ef08d20a34530885310b21e843d687350a12240c08081250606224c12d88bd237a061c0ca4509800623e438989150d9a233c1a6846914c2214c3d087dd105a224c2088bc111bd11a648a805911da15a44548ecd0612005c0808903233a0304429885710661f743f48801171e2bac46f40598a36142402c800311f211a43198637136e240c44980170fb62454366874f119e4a0c42987dd0f420f1441688df13ae22a23a7c00311f21b343558b6b051222a40c7874e8fb7263402c446980b2146c23486078e261b02234cad9113222a428588bd051624542848059000623e4366835d12ae0614780805b0b7e146c4498017031e240c30385e70bd2265c2348541177a257408c80cd12b61a1c622926280b3245c284850b117a146c3ed88991d9a18cc4db80171206275c46f83ef12de23e402c8b91153a2da475c90a51045255e52082b48fb7255c28d89170a12142c68286c71dbe2c544db87db22e2429428685110296302c0188dc114ee166a4dbd0710c0634ea4abc5bf0616142c2848957122e22a428588bd05160c2c449851b1366240c0c78995122a142448b8edf22e21bc420c88f90a1a14443688567011232824cac1ed06ba307a4abc6bb122e3b7c355917108323fc2303c00b0832270a284c50b117a146c35284bd096a12fc68288f90a120c24454828b0c0e26cc4ab89b30c6622a43898997122a0614366874f967a2982303c8bd1206181c54c874f2461) (ReplayFast.packedGroup 6 0x63404e913717fa009c42f8345119e1fb414f8d9b05a2035c0368c25162d027602c800f11be004c47c8915054602cc0c688bd1216245c09d88ed014e22a42b3857f0b0205d42878089013a310c5b588cf2346063c340874a831f280c8d181bf109905d635286a9097e42240ba841f0a260284019890718ee065c0cf863e82eb4224184818f0d520ae410c817504460b4c2f982ce85731aa435285df0306065c31f418f806200bc2609089097e1aa400992c102f624e435190ef104e30ba0c6c0a7228622a209dc57b165639da059c0a71152450c8fc40a7922e0164007801311f2237c48a84a51216382442987ad0fd2250c45e8303014e0dfc1c388cf054a0bc4662808911da15ec27c40a7922a245c00788df00b2004c47c84a51216382442987ad128622f442689bf05620a8c71f86ff11da159c13e8cee801f0164485851d014e22a4059818d11f2000c25b813d122e003c0a0914b120616ac09d893f101a07b448a400f8a3a003c45e80591216029c454818d11f2000c8fc8917031e245438a821d0d9206ec1858892831f14740c688f9096e04f400180b300b205bc2a8893f00de310c59d418d831a029c454800f117a02cc145851d00b2242c1f88e8911da2b6467c8893057206ec48a82a3031e41621f8c7e70fd227cc4308a93122e1b04389891506470a8c530418d814e22a428e80591216063448b83f10c7237e4389891505460d74370885309ea0c8a1f8c18d122e187429380b3014e22a400788bd0a3a016448588930c7e0fe41fb85dd0bae0fc43d8877b1d1223b425a8413001a3dfc12e818104a6196a1f8c90b0376149c1458eaf1e920e2c1c480890f8623b420684ab0ad20ed42fe8dd70cfa1d2c23787f2831f242c3d687e91e923a2404487c311d9063605980a7001e016436888bd071a1bd4454828b1216063c47684ab0af639dc0c6885f112618e46518902831f1b4437a87c3011215b4650413d80f2154c27340b38a3a04f448a8eb111f2029c454800f117a02cc449828b00b2063c36282b98e26245c368856d0319063e09e89150166029c454800f0a3a016415c87ab0f3e063a15cc8bd1126242c0dd89a11d5e402438986791f01063e09e8915014e22a400788bd0166224c145851d07e22e4c274805b056e0ae494e8185031e233c481867913f61aec2f643f18a3a04f448a8eb1014e22a400788bd0ece0a2c25c800d07e213b402d8079056e0d1481343f1897215645e8867523020864617844a827b1b6415180a71152003c45e8059121604f400188f9110e298402d88531a820c8e3f481d79d1223b209ec0b31126029c454800f117a0c8c48b40b38a3a37e405388a90a3a02cc7af890300b2242c2d584e900b6003c45e828b03ae24540258eb111da04f447c41d78db2075c151c9150d9a1bac0ffc00311f1075e05388a9001e221c45e40b38616003c45e80a711520a2c02c890b0a3a128425a84b70d8a30f447688f9120616ac09e80b3122904f6389891723f23ba2059c0a71152240c02c890b0b56003c36681d720b1029e007851d00f6029c059813d09d21aa425c8927001904f600780a7016601ec184851d027a1aa41508ee1138a003423381ff10420b5a0ffc1a103fe1094012413d80f60c2428e8f690fde249c0d0800d07a60fcc62b8024816714740038009054612ec3b38fb91dc206942338792814f01ec184851d002e109459c8c37027a029c4eb80b310660a8c1fc87ef14f20b4a053cc370612147459c813d0ece427c059400f8a3a016418186c7001e1d9c05388a900f60a7427b84e9097200340cf89270c7d029e0078c9d060614741f888ed096a028c6778b93014e17fc6ed80170ead029e007851d07e223b425a8b93193a33bc18186c71bb61c543ab80a7002d0fc61f88059001e1d9c28e8c9d122e242c277871521ea3ac447c84ab0da23a2452e87e9070e310c43088cf171236ec25c800c87e3327402c890b00061c4c47c89150d9a1422007c51d06061b1c02c890b0b0623b400785e1229623e41f889150d9a13dc26d450994c2300c74444f780f645421f8c0590a3a0c0c363800f229623e42eb85e10bba242c2c188ed193a1c4c74487e910c226d415284d70d55003e02c858311da147418186c70c3a327448589030c7e003c2d5871307e243d448b88a909ee23e428486e7028113de48584ab0da229741da8ccb06fe06cc5d088ce801f016428e83030d8e18fc2c188ed12162454007800311f20fc436684db9d122de4454400f80b2147418186c70c7e136c48b89150b0623b427b8b89001d160e05187c2801f46ac2b3857b001d13de6218eef00de254a26dc91700b2242c48185ab09421aa425a84bb096e12e426d88ed11f20ff400689270af6008412c81c711522b8c665809f119e03dc61244f5896a245428e805909ea427c27488a900b60d7478088bd0606327467786c70e2a1c1c858863e89eb01642098c4312061f0c05180a1117a0f3433e88f50a3a016448589170e2a1ebc6fc8892879b35141e64413813a1f0c3b343cd90ba3a7c32c43c388d21f9a10ece4b1d5d0796297852b02060f0c4a2400f801e23e20c6c917121622f48fc913701c32aac4b040cd8e820db44a88aa081371b4427a4059843a1afc208851d0992016406690f501c21f6452b89bf122e163c6358903119e063445e8303054a)))) (q (q (ReplayFast.packedGroup 6 0x6d206ac11d0195033e338807500e6034c0ba8633019e000c3368715089e2a02069c0f3000619b403a81170cc62ec448940cf897a16e40678449241210649068dc113fd033e2dc8b910b323ada039c0030cda01d433885b9031a035425b80d3217601cc0678919037e443a039c5b9031a035425b867100ea034c85d901b0006376431986ab04ca05f415780e900e643942738f0504861672067c66d0b72035425b867100ea034c85d8003022e376433180e5027a14640c781d3123643b406741d38d66384c41b88af1142468444d418f91a23db444e40e5800601d4886867101aa406c25b818d0cde19b476e80e502fa2c02072c67100ea0354069901b096e06346ec85b903ae0034074807321ca139c2918e9b1d9210f206ac66d00ea063c0e980d51232234445588e1192e21f206ac0030cda01d4072910f0b72198c336800300ea074c0c6863301ca035408b82bb118a227443786dd00c6214c3ee8ab109a6128415c42bb8006039466942b986a2339a06ad10f0572035466988b0857323544728881057222ba06accd322c2035444e8ba500c6214c3ee87a109a6340c58840e58cc619b403a8003031a074c2dc86710c66099408b8dd9053600cc07282df0a42431c25e8b910b160a24904854d0a8e265c006842b0c8e04640c280511faa053c0d9837f0576238c46089eb1af90aee36e88530f420aec36e88530f5a0b6a15dc8b1113621b4459835305750b7e38a89b28573018c7b741d383a6063c0018075001e2252132c4470d1226e413241d3831e074c0c642439bb203945e385470c8e3a6c2da41d7888e2faa0e9c9130cda000c38a8c62831f000c3368663031e22bc39688ac831f000c336818d00ea045c338866f0b72063c48e88e3221e3b740df8929146e3af42468033064e24a420281cf05fe0de4478882b06fe33c20dfc8d3123a045c71c88c10d6620dc4df89410dfa321c33e81b32139063e001866d00ea045c5bd418d8cda01d4331818d122a233c70988a8831b000c33680750ce2198c2dc8915122e244c46788a9036a3c9c00284b701a6213431c86d7137e43d48d68d7b095d05d606984b70b7225c42cc800c827703a4006411792f6316c46940d58a0a21aa069c4b708920fdc5cc40cf923222ac48d88d1117e0e4c1a98a6a813b128c4ef407580ea034c3dd4075800601d42b38dd90cde198c079809d12362e94365884d137e0354152856701d61bfc6dd837f019e487408f89ca81ab000c48d90fd0dfd0276079809d0cc6035400186630d6620e44f98ba51ea1034e6ec80eb0ce2034a079c66d1229034e25b901b0a961124068ced10ea1033e07582a518d200cc217839d023e0d0c3278bc71b663f9203ac09d1bb203ac00186710cda198c2dc90e50986074c7688075169a3094111837f068a047c08d81170a8e152425e8447212e034c47188f1123243e4579808901a2034c422851f019d034e069891b01ab27d435940d38d9629ac4278a7481a30c3c0cc8183036607e42f483e101a21acc48c88ab1236087445f40d1907220dc4a080d11182242448e40d193e6271c60090f080eb376407584c31da219c43368c2b00ea00344d7811d098a3b8a04ecdd901d619bc76a8c25053e47c203acc2b1fce111c2a6811301e6009421c800c80b304745e8855100ea08f456a402789de15a40ff90f4803b16fc4038bf6801f003c46f801d0a3623b402c801311f2242c2068e870fce271c57583eb07c615a458289030fd221843ff87ed0d5a009c48b809d24e6456446f88ed11f2103474387e7138e2bac1f583e30ad22c1448187e90ffe1fac4bc86ad08d2168424b80d10d6a33a2068c7ed094a366c295816b0072329204ec71308d1009e2b484a50da2366c2958d0118d600e4238401d80b2003c00988f911be009c48b801d117a0c0c2b6809d12d6240c23c8bdb152a23b204ec01d117a0c0c013891700b2003c00988f90ada237c4858017010a23b42068f1f0d5a1fa402d87ff1bc6035200ec027122e007402c800f002623e446f890b05b247e409d8a9312de23b443083ef013a1eb448188a9114e258c4d04027803a003c02c87131bf229cc572401d80b2003c00988f9121603443f381d7004e22644548a6915b20c0c45e828b003903464e38059001e004c47c88df122a029e25280a6804f003c01388ed00b2242c00988f907863a22059c28b0fed009e00788df004e02cc45e80591216004c47c891505461294068863912061fdc144828b11fe22a2068c027016622f400788df00b2242c30e801311f2245415184a51126005c31f81bb01c222a4184801d05121a7c1498977119e1eac40a85f1161e008433e8deb12e601b464c820101a62dac0448507175a0b8200ec0591216003c46f801311f2245415188bd1126038445483090376005c252801d1caa1f643ee89410e8a214c4d089610b52395c1bf8b6b068a2fbc844401d80b2003c00988f911be016c00e82df01a10386252835d051629845be895710a6019402f87dd0e9a3c5c2d88d2e8167187402c800f002623e446f891505461294485808512d6240c1e285ab07de1f744078853030a395c530834515a622a2042c0a30606005c3e589d50109029e00e84ce813b0a2c48b88f9048615b444980e11645009e48b8059001e004c47c88df122a0a8c48580a711520c24059813b11da) (ReplayFast.packedGroup 6 0x33fc23cc5bb0eb511c62b487e51d1111b63a084c71d7d11a61808b3088b72d7c463444f8a3a1b1a1f4c18907d236e221ec6991e7110e6319905f046d109663c819f08f5104e90b8c3f12950fc62bc86da87db15e477d40a7938e029a1f4c6990d3a1a841f643c38e261c321d4c60503aa0e4e23d86aa810b142c042425d800609720b8c6f502e10d8e37a9136836b13bc0da4353885645e2171ceb905c507c625f81f0803b1a1c00e432780160ea2187c6a917650c2e1538a5882eb0a840ba413d896e04f2172c2a1124d0b7e14e8b5c857712dc68942b9854a31a207dc29d1755039e3438736801b039c00640ed81da0032035c06b001901be037800c80db01b4006404d809a0032024c0490019014e029800c806b00d40064009801203ea07bc00901ed03f600480fc815f00240574007800e03ea154c00701ed02ae00380aa815b001c056420184f20aa42c9859114520802154c27905520ae4100c56104022e2a15cc3a714510aa615482ed20e90aa61548015006200bc268829d04f2143c83e8edb034a0b3c2928be90d723f0a157c23f0cb90aa614e82791756028c7bb83a7074a42ac641907d0b32076c22d800c84f34224354827905e605ec1788fc10552376461742a98d5209e426082f3211212fc96084b50d4a0aa4167827d2082265a154c6a904f20bcc84482f11f820e7c26084bf258205ec08d82d306ee1b6414bc0f3185d09e613c9089096a028c26880a3011212d435988410eda4a9a13cd089096a028c268827d015212fc26086a910fa2384455829704f2234214bc00305b20e7c42589a484f3018c00188fb068e0a3415b87a5139e372a132c56f1c2d090e018802d0ae20d22028c66d00e601c4028821e844b23f42b488f081071d943eb405181c2014431c807100e63764338866d0b7224541128ad9122a09f45c48a97002a0c042ae8377115245fc35582890552020c33b802d050a08340c28956844b014431c8ad90b72198c336807300e2038448583630d560a2446f88a9044a2acc43a42258dc612945fa86cd1f52214c3ea85b30b621f7455d856f0ad6256438f41bf87121d2a070c0510c7201c4039866f0b7203840df8ad90a2e1de44b583f70f861b5c7bf8df704b906fe0288f5f037d08762558a8e81c3014403880730cda12d47af8b2e81a731ac46740518cda376402880e1043a01cc0388715193a034c597421d8cda245403888a911be19b403980510cc63f6c36e88530fba075c0318e5511f1075e007887a837711b446e40e18cda014403891f9122a245c48588a9112622f40dd821c80a3075c336807300a201c448a890b11be0a8c4548893117a038447c421f801e2cba0f8cc830a19075e0eb866d00e601442ae80711bb216e410f8a0b0a3609f435e8b890f960ddc0f8421f83ae0144007852083af003c0df807104fa282c336807300a215740388dd90b722e243558d7106ee0aa400681d719ca1aec04281f1810619dc01683a7015232d20ebc5dd079e1b1c172851080a337642dc805103ae3dfc25a851703e1075e03880730cda075c28e8b2e83e335c45c982a904f1075e336805100e201cc0eb85dd0d8e0c0c59741d780a2005c6ec81bf00f20c0c39f41bf80e201cc3368b2e80a301cc6ec866f0b7206fc7bf84b50a2e2e4c3e183f700a2003412e81811fae094c33041bf80e201cc00781bf11d9074e4ba80ae837f476c4af8d6b0ad2223447b81f110e906d65579184831f1a3c3468297006501c6007866d00e601c414f829d02f906361c0904e82fb2454467887b237a01d682788f880e305f4038866f1daa063400780750b721aac250853f00e619b4331818f17de1c448448567112e06d445d887915f223aa0dac8ed155e1f9c4f982a30db9063e0c7866f00e205f424f8ed5031a01d42dc86ab0a7e01cc6ec866d189a0e8c1d087070e5600cc067855d1a3600341ec83dd0921063e038817d0cda19bc76a818d001e01d42dc86ab0a7e01cc6ec870d0e1631341d183a10ace1cac0b180332112033c243855d0cc20cdc090805b184e1ffc46f890b071e1034356418d8d1e1a34324803307460cea0bec00f00ea16e429f8071031a36f435d866f00e616e435589bd1ef619b4331817d031e1c343858661029a087a0c6c00f00ea16e435584a10a7e01cc6ec866d0cc6063c0cf8d51207a12d41a28915031a214c5ee418f8d5612848448897152e1b74429818d8f5a1fa46a488cd081a13c20bec5b90d5619b4347864903ba05d4844813482eb067c0c140e991c62364462904f10e1033e4b88a5280eb16e403886ab0a7e19c433782fd1b7a209c67f89db1db6014c27f800d0be20f7403a83a50b1a2eea03ac22500661a3433040719bb219bc2dc80cf053e3b542f8807505fa2b4c6de82d100e213fa072c57b206901d62dc80cf0cde3b540728d250be201cc6ec866d0cc603a40ba837f108a32247ed807511b60fa44614175908a32242ca829f1fb6198c50c833b01ce038c110864f0c92003401983d909221b742498b2881d32dd406740e5853e16e4111819f17de447c22840d38a2e12d467c85dd1725033e33680731fb6198c072829d01a618e406740d38e2a2b8406986c281cb19b403986630b7214fc0698dbd0a7e441c069cfdb05fa033e48a86dd1682214a03aca6d222901ce338800300ea01cc06980cf02ea)) (q (ReplayFast.packedGroup 6 0x12942eb4651854a1942141c6a505051eae35684eb07f20fdc6ea90d48f4f11e42f447a5801a00923d1cf69032e11ea2c1c4b50a3a160a0f1cb4303c619b42f28ccd08ba44c45e892228f2716fc20c861b0a1a424428847898b7e422a3bdc6ab21120f6420e8485100e2faa2eec5dd1fe11d9e47c8c0911d9128e31c84a28ecb112476847458b5a1fc2207c5ab11d10f2614e8f771cd233121dbcc590eb50a660018916846f16bc14c87448417139c274882107f907ee33689b101ba1bb44b38a9e83e7496c37641a99fce047c08d8bc7089245320d1d1e321d20bc20b7c4191851050603784e88277002c2e386d6800b16e411b8205096e45a400284b700061aac0bb87b902de13a438a81410d81001628b81a9079216e411b8ccd088e081420e851d119e110425b800303e6068c46580051152069c0cf813a834706640d1813b804a04ec87241f38b7208dc6668447040a000c62f8e930cb61a543198f110c3243340f9830c835316e428e8015119e08dc6668441088e081425b84c900061c5435e86b90aa2483c89d86ab106a1bcc2b38c5f051210ac0bb8e19003e196c0d4867d041606cc0fd83b7081d07ee2e587010da6219c52a873503f51d5e7f391bf0a9649340f6448389064a0a072c6fb01ca1bf208bcfdb0f76045a3a7c87b117a262c47640e581ca1eca39fc5b9168619b440185e51976197a02bc55b17a20db4152821b18b217d402b8341185e171c02484e88e6f12e427384e500f224fc81c45838a16160c3ab8cef1726376a396c0bf0f851c7e215895a8c0b12d428b90530a22052c302470b80de139a375c3f701a11b8e0a282a88db70a7c0678223129e309236bc65b0cbe1224225464b854a2e2462c847b1db2088c617844b04b217d684b833a8b1f2e9c2fa83c2889f0c0c227457f8b6e370a280c48b174d13fe309841b0a1e1c440a48f5a885312d428b8bbd0b1e13a2213c6070e262e9c1e18cfb146214042bf43b59b0e05621a8c5c10b861d6a18dc1d711f223b445488bd16120c6a187c90b11f223b425583b480c3018417e88a883d30d448ee4155896e35c40aa82a503de24ec2a8901b237e245410d834103d20d9c45441558006245c0eb88cf02aa43d468e4155896e05542a8901b061e13d46b885171a320d4c89c899a861f24540018917096e3164224922f053a19f421489890ace43d47fa899a82ab12dc6b8800f084e31642e2815508922e546398d73061e3c142b84427896e10ac35584270c9645dc716900d07f9109e213842b096e35c40018917001e3b1c27591770eb646cc2238edf103215c41808fb2884f12dc27a8d71000635141fe8c330976008c6308c5f23cd07be152893b096e2e246b88c2b237e0ae42a58de1006644fc5cb410991f2146c43d85170a3613fc36c8fdb122e224c46f856d002204243ee87891caa180c02d82fd0d9244b41a281851cae213442b89bf10021bfc2d0837f084e07bc6db41098ffe214c43086e10dba08e408443d580b60f5227fc8df0db23f6c25284cd0fb2271c3ee89bf0ffa214c43d86e10dba08e448b810987da15b408444ad8e2a06f2216c5bf17223ae4668844908322a742ba43d5868a1b221bcc37909fd0e0e180871509590bae69e914c83db07b46a185470a96121c01941ed81e225b20f4c1e90f5a1eec0018917096e0d7415886d90546075c0f68b89117a0bac8fc8aa313322ffc52f41ed8db20a8c0eb800f0d4e0f540f6838287ab075c0af87bb096e000c15886d90546003c6b48a6110ae200421684e907aa171c8df442d8a2e43d42d143838d4e1eec1c18aa71bc22ef42c4916c87070d7480d8a611b8a21641bf8e5a83db0d7415886d91ad202e41bf8e6315ad07a600181ed122d079e6b480b880c3075c467828d1566237c0af835d05621b64151800f11f22cbc0be9023209e0c04429885710b2096c4978383112612d428b87cd10021cd40c5805b00c22b0427481e703d20f845a8842d1a4212646da466985a619a416b46c9853a288a334c6a70cd23ae2356cbd106e21ab223cc5bd08f11ab62ad8bd113f6069c35682d50d4e3ae435fc3f70bd51ab65e881a70ab627ec27185eb1d8a11e224ac56b092a1682351c70b0e1a0e84641467786fe2fca338c1b31cd5185e66987bb119d180e47c81d71b9622a22fec6030bf9181660b92bb159117f620c90cc8bf72dac8448223124a31fa2f9c10f0a1117c608d833e8bdb268c67445df910622344448db110d117761e78ce48baf21d403188d88b3b18dc51b45998b7e0a945c48e0d08f63b64111878d212e00cc86c8bd68b27498c6274591872230321b0c36113f1163e2338eee8b1b17ec13085f686330bec3f741278a2e0c0c17e8778808315a441c8837108227cc52b88010dc208e43f684ab09e62b442d187f10a5e049c020873b063242e22c2cadd1a320bb42e0861a8b031acc4e08e9c8aff28a430b4561955629fa28fc5851e39144e65c92768a1314240a182a88a13380c0a180f688af16842d18457157d00f601e8cc28a0f290c33f8e4c8a0b16041c886fe89ff27440d7437986020de227cd2311b0113d62df90ba89b70bf414e81d509b50d4614e83510d5617043ad44db85de26ac056c1490159131e62e875a898b147479e44c38c663d72042c51b010913062128750897734643e144af82be11c2251ca492552) (q (ReplayFast.packedGroup 6 0x3202447d2a91db511864998089158e1cf2086c26d02190f6e001829d257a118456982d307b6046c1cf8f79140a076c2848b4c88c34af43528f530f7e36dc38286610cb611845f247bf82e6076a1edc6a5053a000c56982d3023643bc7df837b104e1a3411f8f7b0cbd0b8e1cf8c7e815702ac95d82e2844b12d428b80030cc60894346868f0066320c3df90531d8e1de47758ef9105631745b58fe8844b198c00183db044a12d428b846708be1de4274865918ba17143ad4225844a3bbc1e64807900e10a42e285c700dd201e40383cd0f7e23d2403c003044a3b1c011845f1f0e19648d7868d190600cc050899a8b6b002c20b90c8897f16ec25f8b6a85430a8478541d98b7218cc3438bf3168a16d45b88c1b1fae1964403866120a23f7c83281d8911b044428445e7830a16e402885e68be717cc3644765868a0d3436488cf0be70e7c51a85f314091d862b488ec80cb017c032894483db004c25b8afc800b01cc0024097802212743b0809681d712dc2a8902701d637243b281ec890332ac64788d4883f3f5c240841e909f10545f342bd857a1ac210bc55917a2154481d9029042d1e6e2ac8bd10aa2086409d435f8e861e6a119c35f0466213a3c1c2a5010216fc2cc83930cea07541118f3087ab0f5437041098212450a1edcec7177a1f0c1e6885d23690c9e76383db177906be31e81ae844b12d428b8ec71726158a104c3d70f05031e1938307034a2a241048015018e0894865807115d920ee2dc8639027e03842f385e503320fdc76883928b07146c4b580170b060212133c803107508260d28639060e082410682671ab63a6456983208f0710548f5427b84f62aba2ebc3c70bad1d2e2ba8ed0817b1d2c3c181c2812f057c67a809701790c3e013830e9107243c6ab88788a93159c2a48c8887b70f6c3e142a798ca2ffc23940ad854e02b2440c42b1a323b6a43fc75b13b63f323dfc7bf0f8521d6233886f9b2a1812436c29f04460e4a25dc04b22ad0abe1578fe0824f12ec1fb8126897712d40938d7b0975212e23d84ea89b3136423d4845896a2eda419c4b5171520ae011893c90471a1c6384821832e457218cc29d0631206618290be81eb0e7c07a8a34902f1d6c27347e58b7e1f9240ac07b16060bec700847a8fe707a426d847a8fcb1a2433047d580961f523f0c6e51de624fa3edc02711d91f5e2df8b888fab0c344f8427f8f9645a2135c5b715d209ac13f4213a2e6084a22dc89b08b622823e9c8cf1b0621ea3d1c6a90f45188e449862312151f2e23d84b503aa0a0a3e0c07b060a0694334421d90f623b447c821d11791ece5498aab1c151ec623d87508f5f057c50e86b68c5b171c32f460d971632b438882f705f218340ed46018b7616f4036414d829a12dc50384490b8a35cc80d821b0756093470241a98c5a24c20a6c0f1029a2a9c76890e51b8a000c1ce8149096e2f8c8a684df00de143c48b857f1179053676884b7029a052c3008d7301e20cf46e28441169a06a40124733844648ea0f6c4b703d915f62be865a8e37258438d472f86b6211a315c8a10956228a2f4cd851215175e66f86390bd9103e20788ea8ba723ac47b8879011a2a6a2bfc57f11d916762a88ab72445116e22d886a8b1f21844ec87e918fa484c43b457f88b621ea2aec62b0c62223a289ced908be04ea056c2f3015a0bba280c1d70e6623b20fcceb9053a186c59b8f5703f207dc16b44658cc2121c640444d9786240a21aceb9059d0c2e2848510836f06dc0e088908453129442d4225861204043198a710b6e174c6ad89c90afe06946a6829f018e44c4800822517ee1c52108c2ff061506fe2dd8b8a828718e456c88a7060e069425182011df9024e3668bf50dc214ac297823908a6041440f408387460cec10d833d01c600942268bef01da17141df84f1028610bc5f98003024624fc32c86ef0cfa1c4c280855d17a2119c48584ff17de1aac84486af106e295c4a0883f12f220e43f684a1067a035c04188d911ae15a4743872f0a5e21c434b84650bf208a4459408389fe2fbc35590890d5e20dc52b8839138e128419d821b067a035c26684cf00b6020c72c82d1012606fc17b82f91c8d06fe18981a507de144a049c05b05a2449478a81aa81071abc41c89c7099e20dc52b8941107e25e43f6858f016a11940df88ed042216742b48e730a5a34e40498083086906fe45b88a311ce2fc44ac828b04221c8c0df8b568b3b15a41088d9b1a7224dc34b85f88b1f22a4556887a8abb038c813450187460cf4071893f0dde1c4c48944ff8c3a179449144f18446086c07680e3087e0092232c2f705e20bfc72343e797f23e8432d413f801e04fa112c5e9079e265a09fc6370b7e1a1c213829b0b3a18540e4813f0006075c11288f111fa08744604225800623e40eb86370d0e16fc2ce8613080a18540d9829b039204fc2138003044a0f9c654895f02be168c3fe89f30fda14ac2198bf50cc6039a1f3c1d70c6e1a1c2df859d0c2a0a6c0e4813f043a23b2112c22510ea1b3443f422587ce23c411288c1011a314a213c6130a02163a1f3c69b0d321b3447387c1116e314427843778046279209fc5bf0d0e184c0018427166e422464183e717e613fc4b9837f1bbe04fc1d6851b119e1dec866855d08ca1b3c14487b9069a22a440e8377024224bc07487dd18aa) (ReplayFast.packedGroup 6 0x11c00188f90d9a129448183c50c421fdc2d583ef0fba0a24149880f10a6233c0c28e57068a43ec40d41bf8b723494111872b0cb609d40ee414388663b62094cbef04461b8c1a041258126011c080c003001e0872059c8a9001e04040598093008e000c47c86cd094a1324092828b0e72214c3ee87a10e9a04a46e584cd24ca25647c285b10c720fac69788688253045c3d085e71f0904962e88a3d2549040608b809311760a2c559800f10f102ce08b890b008e000c47c8093022e050c27788a901661b3425289011172437408088871566214c426885900be1eb43a687c70e6a16c42d98ac30e461d7c3ba81250a5e06fc094838b213506fe04a9155007104963af856b0ade24cc04a8da481671b3425280b31179045e00781170126011c001821c822f011c09f8201008e16fc00188f90d0e06fc35d8633024a045a0dfc0470d0e024c2df84c903ca2cdc3098e9b037e2fca100d231008d07960f284190836011c049800f0b7e000c363830d19a21a1c640895b0c2a05ec84441e59d46011a0dfc0030b7e2d14309861520fe3d5c8758b5b02f6106c65841178d9a395c36e928302020d14331829f0af9024e0498047022e3ffc02380930c22045a0dcc6910d2642847e0803317ae42148448e7f173a14520c5c791190606e47e08691031506e617e829d00e628146db820113c1062e7e081879192106c84485850a29056e343895b17e6232484441178126011c00188f90d9a045c72b86dd068a198c0a1879115a617cc74986871a19050e02380030db2087a08bc7db022d024e0a180470126000c36c821f00061d920a1c04701261f6c00188f91cae045e42b880102072bd40eb41018d9a29844544093808e040c0808093000623e425284c9022e050c4548a211551050e18086c7008e000c47c84a50eca395c42987dd099e016c8ae882103ee26ac6db8d191f820e9420a81f0822f040c08080930c7e291c0ad41038202024c023800311f2129436c81030d7a050c08b815b257a0f6c27d834882b722a4023800311f212945a7414389920a7415288a9103a1f745544117808e040c35e8101002a1ae42d390890126000c47c86cd094a132436c8117073e0e941d3928320ee214c17687dd21562aa426788a900b634c48a6411782061af402382f105de02a428181cb20ea00ca081ca0b008d0406023851b01460c0c26484cb010a084484485ff19dd024e2c18093008e13240a182fd09a209e40df88808127024c152827d0ea1024e27782d9119e024c31c88a90bce096a049c0470006233c47c84c90bbe45fc252870310a6215c42c87dd0ed6200439a8093099a3c5c132856b07c6025c435825b12b2499469740938d9a024c68b8b2c81270a3436684a50e720d747ca8b7d10a621344ab886900be1f743e3818b030e3c5c0f284cc80e718f42858378808f011c03984c90db2045c454809314c1031e43087dd0c0501ce48b80c7099201cc36c804702023b7c3dd821e82031b641c140478db2040c2568103018e01cc48b86d90992045c023886110be1f744f98ba50dc2198c1a286c915a6016c267853d09421eec10284f4808f031c26486d9020601cc17e829d0fb6245c08b80470dfe1bec1bf867d140a36dc0d185bf03aa0acc8fd88f90b2a111420b8491092628fc7be404785fa0a7437f84db0a420dfc08080471409040e03982fd018e1f6c48b86d90992045c0818b8302b644541bf890b001e075c44988ed21e636dc7ba8011037206cc0c2878682b7132400987db00e61b6408b886110be309c4f983d4820701cc17e81030c723572081c0c70fb623b4949890a818f01cc48b86d90992045c08182b1053a0bf418f801311f215b41d98597119e031c479890b1ed62c8c51f8395072e168c675874703ae240c0ad873b0cce28021d9c0130db2042218fc07302061b644e8810900e613244e8842c82071324081831f10a61f7430b86028127214c3ee84c901250c7e18f807304fa16fc5c49198863f245c36c84c9022e1b845d28239063d040e03989170db2132408b827d02062e943708239001e0de418fc9170992004c47c856d0db2045c48581d70c061f644e387dd137e1ff46af8f6b171a0fb43a34103801e214c3ee827d09920de4049c0130c0501ce264831f012623e400985b700e5024e48b810310be27cc2b684a50fda0c7c2e480928207245c2b686d9228e245a01cc0390206037a18fc9170db2132408b881f076623e43dd889d119e172c42c89f314661cd418f88b911d20a4c24d84bd1a9621da18fc917076623e444e8857100221343da88530fba13243dd85cb119e207c36c811707de11d44f68e21099a134c35084a9069a0c7c50b831c8767207c48b86d90992045c2b692071782271c3ee87fd10a60ecc2d1481f90be27cc44e881f11f1227636c84c9022e1eec941481f8db2132408b891710be27cc3708ba504721fb443087dd094a15b4295852f08a604145e0881e8a0305ec640443984da076a039c7bb00e610e2200c381209e245414986d5094a14041d7890307de25bc48b87130fee242c0de88a9253a100244bc6d5062e2efc44b889f1ac21fdc45248978daa0c5c5df8897113721c443b8d6d0fed225e1a38317177e237c2528400912b04540b245058a0a2e344994733838e1cca055c4b516ce14440a580aa8ac3158423948919092))))) (q (q (q (ReplayFast.packedGroup 6 0x245c36881b100960c0464482ef1b76425c42f87ed1ae2088c2508b25027106c60bf8029054a027c48a821701020bb43b18ee703610bb62e3835c82ff027c48a88f9122e1b4401482a503aa05fc0bd86ab094234d46dd834b10be25443f68b25184909d631189028347117c61d40d5896a0a9462c8be31a31027e36c88f9122e1b44014878f0e2a327443d815f013e23b42d187ff0ffa1fec3f489f3137e39ec530911501122934454409f8052027c06a86d90e2a145c67c84690c7d038676a83fa81ab027c36c802901c216e406a864a82eb218443281298fd22004739838e813f00a4152809f0c661f2c3a8410990a6215c3f488011cf60e3a04fc09f0db200a417e8715193a27bc0de87f281e723e43688a9b11d9035601482a501c221b41c9834b02e9030e0d18694813f1b6401482a50b32256c6e8847b173e04a2043c109122900a626987bb010e03cc04f80d500520bb40618a99010223b4181827517410c0e06187bb054a06cc0ed822117c216a41874275860630d2014c7bb010e035404f802901860a940d181db05da0bdc5d082750606194c29086ab0c0e014c5d18fcc85db1eec47c837f073e245c4768271a1e6296a0d1c39b04e103565ad8d70813f00a404380d5013e245a06ac5bf0d0e109a04fc7bb11f21bd464488ed02061b443ff87fb0fd226fc60486fb080a29ba014c0f30f76021c29b8081018623e415284e112b616fc5ad8017005207cc0d18303093e0e741cd839f0066245c2ca8689013e0bb42a1811901a9127e0f985bf054a0bbc1ec860905d9068e04380f309c20a944ad802903e616fc3dd85370102030c47c852110e61b140d18af1122e1b441ec82ed0cfa18247418a9a87b330642a142eda07625444c3865883471eec29b88f906fe0e741cd839f05ce00cc48b8c890d1239dc5b78c288053030c00b87bb16b616fc29b808111f20a9438986bb0d72245c64485950da2027c17982f10c12182c1bf839d145229f401488731cee217c3f681a3127e304401241a38042127c6c88490813f16fc152805307b20f74278809f0f12421c1768659034619cc5bf44f181121b4443989cd1f9a2a6c0a4867d067a254432c44e181e6030c31f436f8c06237a09ccc2f12a20d02079c0870102030c3dd82a51a66175c39f87510b7219b435d86331c8e0bcc02983dd07a604e206dc5c50c9a00341a0408781e6020413e8b89018602143dd82a512b60d4c5f185c501b61af468c86ef19ba0dbc4c38087229a0cac19882f71cca1972079c08104fa2e243dd82a501e6138437289af0a8619346e344e1810209f415281f312b61af41a940f39712030c3eb80db97c6171444040c386023fb42698081070a07cc27086b901860ebc56c8015018e409c379801f01b63ca2063c36d1d323ca2061c4d3070a12b43dd81f309c21ae446f891701023fb418082a50a42031c36c82a5018641dc0e382ed18260a1479480f31701138626983850ca212b446f87bb122e020418082a5187a1b1c30e8353018e022447c84e106fe0bbc0d985e9061e23b2270c9ad11d9031e47c86d106020bc41bf80c722290d4e040827d17122f8c2e28d19229e0d4a269c915008e237a267c4e5098a13aa265c6510f0512b638981f2872f0e5c4c94489929a197c32d8451091217d21adc35b056d116614e82f31e963b6a1e0c4eb0f560fe42f1922285c3171c7a742918c3e16ac14781891e8a407c68089bb08b219aa0c8c61f0b56407c0ee819105221be44dd8ac3078228ea085c5a31d023cdc5d240b385c21d4c01d80670216211a01dc03b01650b863ae874717aa098417044a990b62e6c25487a888f311e42ed91f4893716f42db860123f60bec44742df853e0bec1cf82df146a1424178449380f64492221c5bb0d7d105606686e50829107e379841595b6293a209c45f0cb10fc68448223185d085e2ad821687db24fc373903c87d719b43cd819f24460fe406e43e597de2d340a3811105510f8e2478ba30b350d5e34385c712b63d540c08c7506ad0f6e1b5829d0b7e2a1c84481d504462ee42fa43d59daa0fe42f5819f059a212a1d9c2fb141e342c72c43978e6e01ba1cac221043613c4019843b088a1e921c5c47b13fa0d221c1c5ab0a0e104a16ec38b12650a567a2829505b509d619d834306de1422138c2a504e209d415c833b111a0bda048c09105ba04dc579435d855640aa1a8c853109a1eb44df86ff1a510d2e32f865b174612247b1434988f6205a18fc14d1ce23b448df83431bc2489a075c0cd0aa203ac7688756859710943d584e108f217aa05ec5ab1472163405e42b393e212d428b877909d20b2c3d3427986a21aaa075c55101d61b9c738425d9dca139c272806f00f20fe42de883484b71dcc01c41c183820e2416d422f8c02432a10ec4990b3e0d2c1dc42058d1e320a100c7130bad07964208801106e26fc1f841dd8c3e3bdc117924a83a300cc2cd850f182e36a427384e91752350a0dfc3f907ee12d400180e10b721aac20f825c8117088c5f78259027501761ae88530f4201744068b1d0b56216439a86210b9a368456783e50322062438e879501161cea092d05503a1045e2e185c100da110a059c03705b9024e1f3865901b60832023c093001e011c00186d902fa024c08b8125016607744538051037d07760078093117a045c48581250166) (ReplayFast.packedGroup 6 0x26406180890162052c3888917122a1b3401488bd02ea297a04cc05703620cf41a28c7f08f6316403781ad11f2088410d811f17a2009448a86cd02fe00cc0ec914d0272022404c85890fb61c4448b81090dc10766037805718fe086c5e881b108f6316405c417f80ae31fc037821b17a206c419e811f004a11ec62c8029005e05fc05cc4c7017105fe23d817f229906c6037805718fe11ec3a88c59035a086c0068049066200947478139036207465e8821e8363015c63f839308f63164024806f0436003401281390ea20cc4747864d035a06be379821e835b088410d814d0efa406c01984871bc2480419c893a80df015c63f806f013e1a9c9218ed0813f31648df834280df015c63f806f013e05e662c80490685027e04f806f00ae31fc23d86a7053e3b4433083d109ca147479e8d690be1027e03780571d4205e404f893f0ac5027e63f8a4f0cb63b5481d86a70b8a012405c406f813e01bc0bcc46b08be1972037c057013e3a84037409f80ae31fc23d84eb0dd64382037c05718fe11ec03791711ffa21742b184ea80df015c0128c7f08f61a9c2dc8c130ac606b202bc02900ae0cd419b814518b201bc23d91bf009200343a880eb035a027c063893f0ab221240bc409f80ae0cdc037847b066a316402483930ea200a40a280eb035a00348df809f0ac610ec806865c835b4384275409f8052015c19b833518b201bc23d91bf009200340a280eb122a0e4c19588bd2236245c04f865d0cc64034012824b05aa22a43c7812e813f112c5a4845f09d501be02b833717c612dc19a8c590b8e1b8c01086d7028a00a40758c8108ca212406381ac80af0dfc0148057013e01bc5f184b5063506b66e8805110760762079c223135e144a037c057005201bc62c85c5066603cc1d680eb0cc20f5c22290532236166a079c09f00ae03461bf8029063501be23d809f00ae0dfc0148ed101a245c40d68657068203cc0d782590896121c03741af868a11ec47c8029117a0334063903b0dd2245c22e80c30da24454275886100b6116c3d08f2081e73b4423d9171035a195c1a080f3019a40ec374845d1d8d03ce28b8ed108f645c40d686570682027c02b80f304b20e846418fd70a1906b623d917101a2027c02b8029035e031c0d6870700df23e448a86cd117a06c402d91b300de221c4cd88a10ae618ac57c886a836310a410f41ad80ae06bc06381ad013e1a8c10f41af835a11ec8b88ed1005221240798caf17a206bc019814922da204449f9027065219720d7c26f1a86254432e40f38052212423d8ed1013e015c1bf891501e606bc28b83ad03a106be47c89170da21f6c1a88a6108b503ce768847b005201bc061914d105605240798244835b11ec8b885bf005203ac1d18ba282ff11ec09c80b10a3a31b406141398a2e298a04fc05711f2020448a86cd06fe00a404f86a5094211ec25a8c25068a0da436d867d01d60e8c48b86fd10be27cc3f681291db210cc3ed852a82531f4448a409f853e31640148be316d62dd4263914d0292027c075812904360ca47474129988e19748068ed481d723d4722409f8cae311c76a845f08ba13aa02bc4b717c60534001837f005221241d88e4500ae2a9c2a5844922e2030c2df814d00520c9c2b840578006245c25b8be301d62454365901b245e45c467985bf068a26bc3708c85109a14e44df86ff0fb6145c8954029854a00a402b8003096e053448b8c5903de35c42a8901b237e245410d87151b8a0ae43658341193a0dfc019834510f6209466b88ec80af23e409c891500ae0e7c152809f06020bc404480291222316406a8e0323f61f6c51a83450d9a1b84429812910ad04e602b80c70051027e02b8029013e031e38980cc813f00a4063847b013e015c1cf82a5105605fc08f80f31b6e28142848139068505fe1cf82a51b7e28d4089850905ee04e6136895b03b5031e04f8057073e00a41528217018d03ce08f837c818f2fbc2e382231339027e02b839f054a12b404f82e317de2d3411188f502224364502808b973e022a04fc02900ae0a9462c84ad073e11ec1c980c312b61d4495e81e7177a13ac1218eef03b6096407a40578052027c48a81390996015a061c47b0a3a1c2a052c411035d015e04f891511f2245c3688029054a015c28b851d1912033405286e917a2086c609834106fe035c88a885f10ca1fb4400852f09560e3a052c029013e245415280c318b20e4c23d80a5204e1bcc40885d909d5029601480570a2e027c48a80c302720a9462c8421019a1ae435e851d002a165423d89172076031c76d8089139a02948d980f3057200cc275867d0876118c24840c781023fb40634057805205fc18086c5013e24540618139054a0e4c23d88f9122e1b4462c805709ce01bc0d640578ab21b947778056835b00a41528c5906021b1c30e8fed00960e4c2d4847b09ce139440891b3204e39f421b834506fe0ca40d9911521c2218433e89d90bf223ac66b887882ff027c48a80c3027200a423d808111f2245c36882a5035a18fc2278c5902fe0d4c5e884e700b635a440891b30572409c73e834506fe445443087a11152240c57d888b19ae21a20bfc36d0cea086c1278213050d04e615280290f62030e04f891500520a9400581390b7a260c0bf8223052e030c5ef417f8c6609fa09cc17f00520a9404f891511f2)) (q (ReplayFast.packedGroup 6 0xb941698f2d0c3206d41c7408b80ae003423d8b4d01ae12dc47c86cd094200643ed8ed9086614d43fa87e917de0444154802f16921a94079806f005213b4164807b059a1b1c1ae8609157901265a68bef0222022a006c01900de19f402b8be30092024c7689171001a46fc076865311ea0cec04c8345122e322404f85591312245204fd03b0ac502660378be30092024c07688f5122e006401488bd018615fa049c04900ae31642e283390126197c1e880991d42359a04cc04918b20ce42e280930cbe0f4421f843317c6028414f80d7099e23e400c806f0cfa158c063891719121b4429887c90df5024e02b804918b20ce40498ea1127e11ac331801900de19f448a87db0ac62cd414c409398b20a7c024809309d6139408784c48127198c0248c59053e2f8c1f983f7079e3e84049893f004a091c04c84e700b6027c14f804901ae006401488bd122a1f6c38a800311f21b345fa884d0f8e14bc443862a813f316414f8f3d003201bc33e805700521b046fc863f0d121a2c019814d0fb6027a04ccc59053e01245f1801900de19f402b80290a3a1f6c04c809f029a34ac615409f922a23e407b814717ea1c3c4268917137e05c204cc0150d7a1ae410688a91fe23012049c06f0c8e012414f8019005222f46e480e311ea245c1c6831a809301bc02b80b918b20a7c0248649067e09344d7895101260fcc1fb867a812713ac272811b0989012602b806f017231645f18049017e026427484eb013e1474049409f813e033204cc3f301320092049c0a111f2245436680190fb600a42e281d318b20a7c037867d00ae13742b1882b12aa10fc8d7874b091a108c34389170126054451640bf80ae01bc05c804918b20a7c0078f3c814306b44a3409f8dd22f4410d833e8093015c03780b918b20a7c5f180190092046c08e831f035d024e48a87db11f21b3433e88bd122e16540a780330d121bec2e9858f11d9012602b806f017201241e886551d4213aa024c05700de02e462c829f0b8a2f8c00c865f035a012428e8093018e2cba049c0190052015c03780b90b8a012428e81d317c6197c0d68c59065a46bc33e89170b2a322404986f30242054451581708127137408c874b029e2642024cbe300ae01bc05c85c50cbe06b400f8c59053e00640e884e6803301bc02b8029096a2f8c00c80490126003405c4093896a145c5c980210b8a0fdc1e883cf0c0a46bc288850d027a07c4050848f0b35012600c84b517c601bc02b8093004a04e4024809f01733b4458d9170813f12d45f180190126009409c804900de31642e283f3087e0a7c3a5884f235e3fbc79e8419006602844cd820507c501260248c590b8a10fc6204093803212d45f1851700ae086c04984e5177a05e404cc6a71da20f441d5409380ae12d428b801900f20db410d80230126371476889470ac5024e02b84b50a2e006403c836d0436008c5f1832f013e158a03cc21b06760cfc3538ed10756251c1eb830a803312d45f1851700de015c01488bd0c8a042432486471b9a0e4c5b59171067e01e4012893f1bb2245404980990e9613a420c805b1ad2201c48b80191151026628b84b5079e143429d882a8127145c25a84e5177a0f3c6b485110a1a02fc1028b3080f3007c750891e80df015c0148c7f08f601bc10d80990d4e3b440498517017204240128b9307ee0f3c3028079108a2f441e6410988d6090205cc659125a10fc5c98024812701bc04c832d053e015c63f81ad0126107c10f409380de026419c832d1da21a9c02b8c7f035a088423d8029017200cc04983cf025e0f0c20a893f0b2a13ac084811503a6053a097c0991da2024c1e7806f044202e40198339053e1a9c02b8c7f035a086c23d8029029613ac272851d0846074c79e8895029e00842ca870d027e04bc33d414b81323b4404983cf00de088405c803306720a7c353805718fe06b410d847b005211ac05880250a3a046421181d3029e1654386813f1f0e04be35c85dc812701bc32780991da21a9c6638575079a0264768806f0c9e331c10d857507e6009411080b900660ce4196829f0d4e015c63f81ad08f600a41e180cd082a165408481d3002a053c08a84e70d7a1ae40498ff11cdd042628e8736817302e433180991da201bc10d805718fe11ec01488bd02120f3c24584eb0e222f4448b89150fb61c82084c06f0c9e026476886a700ae31fc0d68cc70aea0fcc08486d90799042648a83c3141902e6037864f01320ce41968ed1053e1a9c02b8c7f035a23e4110821b08f600a402d81090786033420a866d127e19cc14285490b2a245c1f3807916fe1b4445e8405079e105c00a84e524aa0d8c35e886104061fa413a8c0901710426037866301323b4414f86a700ae31fc0d6847b005222f448a885d18de1c4448b8c8b025e22a205cc8a111d623a4445840f134d02c62728c3b08d6104a04cc05718fe11ec62c83930ea206c419e809901620d242728eef04b2015c63f83930b7e00a404c8c59018601bc0588327084211ec27391b310221d442728eef08c606c432b81ad04420f0c2ca81650922053c01940b180ae31fc62c8099018606c419e806f00520e4c2df925508f61d441108517002a02c404083c3019a3a645fc86bd040639ba058c05718fe31640d8847b016202e48a640b18a2e1f6c02b8c7f00de06b447c802918b2) (q (ReplayFast.packedGroup 6 0x3403a8087011a19f42df80970c6e00443198309163203042858713085a172c48b88f9090215b4648885f0f6e02ac7fe801f00ee1bc2055c00d119e22f4149820f021a3d4c18e9095068a10d2008c075010e023404b863704a202ac00840978cfa16fc0068a6f166e185420d8eb9172214043bd408d80ea0034071808700ea025c04640ab896a145c02580aa812f145c25a809711f2031c2df846d1e8e06cc3558713117a0a243d98916812f15442ce918b0715023603a800f010e005400688cf00220c1c0de863709fa0de438988bd0b96245c14986d301722952008c903010e237c1f7808d1532224c21688f9078a075c008800d119e1f7c3f189c70f9e1dbc39a87fd086202ec24e8103092e24cc04b8381043902ae06385bf1e8e1aac3bf860b19a1021e04688ec80eb023447680750c6e18cc00b80ab13aa021c061818a810f01d431b80ab05fa021c38a89ef085902ae03a8637001a233c48a86cf0156245c0689283117a00344678853109a1eb44df82a70859034648b800d119e1b3c47c856d090502ae007807501561aec91840ab800601d431b80e5096a145c31985fd015501d648a8047001a233c44c80eb01a20c1c0de89f10e2a21c48dd800300e903ae44c82fd159627c40c5871481a32264068800301ca12d42df8cd112b503a6006817c81cb2454023800d119e46ec07440d1922a011c00688cf122e1c5467c8934811b0344269800d011a038e31985b703c50236068808d11f2009c46f81030c5e1ffa06dc6a7022d023600780d10006023448b802709de003446780db15be323206dc2bb1e8d023648b800d119e0bf445e8561011a075a068c0d1117a003406084ef119e036c2368713122e29fc06fc8610f5a1d3a06dc0d1001a0304277813481a316fc06084ef053a136c06740c7896a145c2df87932199030e25a81e8817f0a74418887f1db502e60d9829b20ed028602585171661027e006910c8137080448a4095921623b40eb8003095e23e2049c5170ef21f0c04484ef00de22f400688cf1126075c4548cf70ed234fc48a871313de33e4093863e810b011c277800d119e22243148a0310a6215c42c876b0f5a1f344008735236e22f404288710022102c05d80968117003446788bd05263a9c23987991a9102061c3827080df0b6447680518006003425a851700a2012c03783271056020401c8f87023a138c2b1877908be317426385c51fd1020628b8639037e0aca037c04b1ebe201a02bc51713de33e46fd830700ae18e443a877880af145c25a84e71d8e1cb41934051801a12d428b80570b7201440df8f7f172613a42f5817706aa1c243dc40578a2e12d431f860713e2201c01c830d24ce131a01fc28b193d00e628b84b5027221bc2744029913e03bc397803b15ae01a400cc7550129003600c800d09a5006601f800d0f7623e401c8057122e1b4401480810031015e38980498d464094102870e807f159c01f808b122d00fe0068c2c80570954015401986c61eec00c4039809200343dd805700721c4c4858ce101cd00e60378093001a1eec29b88f9005222f418b89170da20a2c52f807f01362c34430885f02da1e843f6852f0a5600fc09683cb0e461dd401c835b01bd01be04088a880af024c00687bb0092020401488a9117a0a2c03787130dde0d1402b4093801a1eec2b38c8901172e9c3898c4880df17bc47c891701161b44611885f06c5015e3ed800f15cd0126006809303e602040248951127e02643dd805707b21aac84487bb01a1015e49f809303e6044c336895100521aa40378649067e09dc812809f014200bc247848d00ad02863238ed1001a028434a409f801a1eec47c806f127e024c0f9811312a2192419f9025122e0dfc3238ed10cda027c476840514b501be76883bf051224fc049800d0092254404c80810f7600a405c806f01161c345d383331f1a446a037c0b91da200a40248951001a024c0f98385127e044c05f809901021eec30d83d70cc2088419983c300dd02e6768802900922544006809303e60e1449f8113017e026484a80b8817f043483f833e8173003404981f3070a19b404080291e9a18fc360851b0619028620c809f880615d204cc6a701b5024e006871301021eec01488f9122e15b447c86d100320d8a037c3bf122e23e445e806f1e56022a037c8bd00de1014476838d14b5022e644853711f2245c36888bd001e0d8c43087dd0f5a1fa40dd88ed1c1613cc68f897c80df38c430940578a1a145428d8aa4809300343dd80290016171c111804912a224fc5f78c250226038c0f9871301d62242024c00d0f76088c47c85130dda1c4c48b856d001a1eec47c82230a261bb438989170da202046dd801990c21f741b7400d8052015c037867d0032003425084b711f211ec5f78b4d0222035c02480c7127e245c69a8ed90da203942198d7710bd012602b800d08f612dc0248019122a1f6c00684b711f21b3402b847b169a2fbc06b834507ca1284037867d0052022c387891702e2217c4f987ed0252050c29a408b80ae003423d8bef003224543ed84b711f21b345a680d7068a128404586630dbe21343e3852e8117015c006847b17de0d9c00c89150fb612dc47c86cd169a0444154802f01ae03cc25c86a909421a940148ed907aa10cc29a87f50fda1fa43fe808b0a3a135435e86b9083a) (ReplayFast.packedGroup 6 0xc8a023c69f008d0106366804082131a9c0fc40458d360112081c6d10a09040634f871a81eb171410440f3889a021a077c2a501e9004e844801281db1ab41e0400380060b7a075cfff02b503a601885b481cb11ec0a040e385f60f2206fc0231011034675c849a81930aac39940c78b8a213a061c5b903c5030615285f481730bfc05c40bf8556085a03bd02d00ed013e2db804e81771ad415140b98146084484481cf20b60bd4353842b0832425484785148163153447c4013a4c6004a002c005179502ae0029190814b001427f40a1800a032204fc0050f15026e0028b1e812f00141894095800a0c52049c0050e2d022e00288be810f00144894085800a1c62040c0050a4501de00288ee80eb00142924073800a22aa038c00510f901be002864080d700144864063800a18ea030c00512090176002864280af001449140558b7e3be2022c52b0a6604c4022405188f61d6c1a4915309d1012e0928612801b003486140478b5a16bc13440398b760f4c2f5402983ee07f47bc4027854a002c1d184bf17160c941e985eb034a391c7bc82c701e9005e32d83950cb1004e035914c802300143fc400f800a473a006d09f08ce124c7b490c11daa400a002c005001e245a002c00511da015400688cf068e021c0eb400f800a009c0804005800a0034467800f0052334a007c017001e00442f78013004e18e41d78ad901c900a600b800f002217bc00980850135005e00885ef004e001400b80290e2600e47a6863f061a146c30340398052005c01c8005001a009c467800f002217bc009889711f100a600688cf001e00442f7801311f21b5401388bd09de001448a804722fe46748dd889f10a6216444387ad0e6a0d3c01440398e2637ea00bc00f002217bc02840119216005c008800f010248c200bc00d000a003c09f8d051841003e2778027117a003c2f7806f002e012c38a8056802f00344678027117a003c27785ef00de01d2007c90b001e12d428b8027000a26cc31985b70a82278c20c803911f2017448a804b0faa299c12e801709c62f442ad86e5033a164a02ec00d119e009c45e818d03ad00e600182bf0e29003e02a8027117a0034467800f03ae00e40af805b0501009e02e84c9004e001400988f9094a003403188ce804f009c02e80730a16001400688cf00c222a41468c3080c3018402e406383ae22a494e8063051a36ba030c047122a003426484c280bb0174002800d1216237c038910d004e00340018fff0372414c4cd8ba7083610640548915006610ac030906a80bb009c002800d119e17bc13e80770116000c47c809303ae22a494e88df0a2e012c4b58915044a240c02e902281270c04051851b19de17fc362408b80ee0c0401380a111bd01de002800d119e334c2f78027000a003c04988de804f003c0138005001a2a2a02ac0051151009e00288a900ee009c038830103c20b64002800d119e003c0eb929d11da1f6c879815f010e245c00188f9165e333c02a84ab1d121c4c13d87e70fd61b0c585849712f21874481816b0179021e369838719ad01de013890b00e3104400a8301000a18dc13580a4804f003c00288a911da009c0388095001a233c48b8c6b19aa1f4a038c071002101d60028cd280e3003c038800d00ea1aa423d83a9015a1aec27c407580e218cc001800d0b7e090c343895b06ae13e441187130d72351405840718f96000c00685bf04861a1c4ad83570c2604944114011813e001603b800f002a0014008801300ea039400688cf11f21b5412884a70bda1c4c644807080ef004400780050026003446788f90daa01d445e82930116021c03b408b913621e2043c8bd001a233c25286d50802242c2f48d59112501de00288de80eb0bf40088005001e01d4028807701031c4c26940778d8a282c2904075853a0bf40088005001e16e4268853f08b2276c26982510ea23f340294051802623e448b856d001a237c47980d2800b003c008800500a2012c25a825118ba18fc95e803913e2499c3ad405180220014028800f08da1c4c03a800d122e0c1c251829d18b201dc06988610fd20c1c251846d0e26245c25d81550ecd01de2b38c8b1a6a30cc2638e2e80eb003446789170da6172c06f911480a30034467800508da1c4c48b86d3001e004402887db00e1014614e84c105fa18fc95e80bf0d8e13540568173225900160028051000623e4008890b11da01dc2384051800a014400688cf001e004448b807515c215fc47688bd0102055447c400580a2003400780110a2e27bc67c8a27060e18fc00280e880a3014438a4075922a1f6c0088917001a233c367800f00e207b447c815911f2004448b800d119e1f6c4418865100221843f48e89071d01c648b800d0b9635bc0454051801e0044006807105fa014409a4071802201d40388517010d01c600686c700e218fc0d0819708f6023427484e71a8a119c7c39140811b0b141db40718006003403885b9033e1784666847b03461392043c9150fb6003446786cf069a2cb403bc15f03ad01d648a800311f2003446786cf001e004403a85170fb64a0c42988570fd220041c78b6d121501d6001800f0022003403a889500fa01dc56982cf00a21a9c3548eb903a600240c7885d016101de03e8003001a43bc161837b18b2209c11f813b0eb501d633482d305ae1aa4877820a8023)))) (q (q (ReplayFast.packedGroup 6 0x24c3a086ed127e046c08884eb1a8a152404389170d662c4c41b40598126033202ac4eb1a8a052a025c9d31b7500be6a28eef0cbd00b62ea8d470285002604380091baa0dc41b9855901da00b403d90c3038e028435b8839101600bc14e84f705f60614025808900aa40c44748b8b09d616a45f6405581421adc41b8a571ce607fa025c2f105e60e9c796816103ea032a017c00906d6007c0048dd50ab200b486188ed0012021c6ea855901da071c05086b706d620dc52b894103fe3a1c20289850ce243ca016c009005a071c0ff802f001200b40e381ff1baa156407680870142020435b838b106e295c02a805d0ce631742e3804b004640c202ac2f90159014624b856b0b4900be25a829d06e60dac6b88c59098e1aac68c802f229900b6004836b010e0d146ea855901da007c05087af10f5007e8de88ce803b0a7c04188f514f900563c687e48013021c00e8bd10ab21ab433a81c70142002403d8319037e06ac02e86b7106e250400a86a7053e012c4d04015810e007435680a117a2002435b8837128201ec0df831909b2256c4d0801d17a20024603823d030a13640e3895b010e1ab405086750ab206ac35b8841100220dc4a0883f12f220e43f6807b037e0c6411381350106304c22a80df11ea00cc1bf80d714fa197423785a9086622f47da8981002a0b6c0db876108ad005634d86a10a6500260e3801d17a219d43cd86ad00120a740038c5901020142004c055003a021c35681c701421adc41b89410ab6059400a8bd10cea1e6c23684d9026a01f400f86a71d72002402c808d00c6026401681df013627a44d0409b8476196c0c78089117a20dc4a08eff119d02663538aa511ea42ac10a8ffc811b3ae4353868708323ff410a810880b3020405784e9031e24b202ac01d0d5a071c00a8bd10cea1e6c26c84df0eb617145c580591efe02340b582c107ae106432c80630cfa0c84079402f82f603e428a802f00a90166043801d0d5a028435b8837128200540e886ad09b2156c5e88135053e02fc22a80590eb602a404d806303be081c11d8c471d660e8c07b401f85aa066c00f407d8d5a15645e880bf00f9007e00f82d480fb0a7c8a4801f834202aa00ed0271ac61bcc03e81c7003a074c00f80990b8a20ca00ec1c703fe358c37980a108da021c86186b7106e295c00e809f08f640c41f687a302e601741418023a1e63a1a00ecd630de6198c0508087038e430c35b8839101620dc52b81ff07c20074011901d1215008e4748e89120100766b186f31d3e0f3c6a28023003902660ff902700fa1bcc6b181d30132007c00285c5079e3dfc0709067005a058c07e812083a31d3c467401f81020742003c29d01d6007c00341d38de6409c74f807d0009074600284e707a63a7a0d5d09f0a3235141fe83cf234e07c2025c0e70d0e012a070cda9183a2a9204cc36b053e291404190270cea19cc070816300fa025c0909149032e11ec04c891f1efe0202054c29f04f23962011d0c300f60a7c054849300463cb402e8cb7035503b633680ed07d60dac6ea8a1505960e2a056c559010202b41c541c7812611b2056c1c7015906fe1b88818826f04dc78d41bd83aa02b20ddc5e50bd618740c282bc80d300ec03441b987120b720dac1270b8a196209fc6a70b8a04fc1a041b18b6e2d620d7c2210d1e196a0ccc19903920bb2096c5bf0d1204b20d6c1250049068e2528748825b04b432c419d827e05020aac42b1a3220bc64185148227427c1fb8eb9096a146484f8ee108ce05548af8113033e004a0c6c2d105aa069404b40e385f633fc071418ba06e1bbc098903a830f12d4676417f827e45320bec117160104a60978129006505ee0a380f882f3050c8b5814a828b01cc790808a81530dac14f8c0680631fb43db8d7901b20c4200fc3a520e600b4018829d03fe1a3c8c189070d56171468c888105ee09b4759865d029a008422f80f90de60b248a6400799060a740ff8a0b000e12d462c8d71098e34648a6860d0a2a05147e0839f0e0a121407c801f1769001e505829d03fe05e434688f50e0a39fc19280a905e20be43df81db0766002c2e3817b0cbe05340108165000e063a0bccc83053a1c448328fc102f21a9461790890cb23a4c10c843b004a457c91141798e223f04832829d1ae21aac2e28d190a2a143c2428075055e2ed4071806d103105de318889282eb3f043488fff030d041e056805305e5036e2e185c1053a0bec8fd905b01b5033e2df86870cb6039c14e81ff09f2021435580eb07ba033c7e08107029a0ddc8ba40cf8b7e1a1c32d80e7053a121c83a843b0f1a3f7c91180cf003e157a0b8d08907e2446c5f740db8b6e036a07dcf7704e603ea0b6c12d0285011e34e8046804f16e4013416b896a1dfa000c28f00010116350804481eb106407a402380460ba200bc2e1002d03b621280ec81d31a4407440d18b7603420adc01f1f11055629385628013149c00440078a4e001a0a8c527055103de29380f681fb149c07e414f8a4e2d6a0a6c527089503e629380f88297152c47c41438a8a23e20a0c54711f104fe8df88f8827b153c47c413b8aa623e209cc55711f103c607888f8826b154447c41318aaa23e2097c58b11f104b622388f88253161c47c4127889223e2092c44111f104667f388f8822f12f447c41158db20a8c370410f8db2) (q (ReplayFast.packedGroup 6 0x48546d38d07032249946538db4803f006448b80091152000446f80570d6220e44218735106e26fc049890312162d8400f8c6b119e07cc09c81312076305200fc6810cfe15e437b86f907d21cbc0ee822a8033002402b8093122e000446f80bb0d5e20dc42089bf100211d400c40098126245c00085bf0012268c5c3861d0c6a334c00d867d170a00bc467401b8cda196c32c88032262037200cc6af10721fb405d81950b2205642b681a31b36096c081400993a6000446f89030b7e245c36c800916ca233c00c86b31072271c00d83c5022e2e2200dd1f912ca1bf200cc91716ca233c46f80930fb623b488286fb0e021a5c34d80bb06fe47e445482a50d662bcc52588390112271c3cf82f7194e383c0e7866b1c0e224a004c00111be19f400486b31072271c00c83c5022e006c33181b50e3d006e2df8031077a240a00cc00111be1acc42187351082200441b8941107e1f3c41c867d120616fc2f789170db247e445e801b0366098430d84051f8a359400c84990d063bdc2bc8d010cd5006e45e91f9122e26147ac802311510066405867d1206252400c86970035002633e800111be16fc2f789170fb623b4004801f0063187451b8a98803f19f446f85bf0d5e20dc52b8727080a30a400f8612801347e445e86ff0d66027434d883708fa2504004401b938e202c6f9894900761a7434f8d150f02006a017d037031604e44fd402d8b0223b2015c3bb04620ee2011c5bf053e0dac1ed8b6b0bf64224111860e80433ae43428c7a803f073c02e401b85b61fc400d81c503c2017200cc903181e1a845b140098122303c341400582320672000c087000216e433680190042002445481ff0992233c14683470d6620e441b88430f3e1edc4a08a570e6a0adc15a818501ba110c1fc802b1216008c7bf842b003e001445e402b83fe1b5434380e70cb6053410784870cee0c72011c02311d9008600086790012006445481ff0cda00ac34388f50e0a008425086a908f640c426b8083044618b45a686b30ad206141a2843301ae20e45e98d76805716e433682e114fa11ec5e8802a804322a4015802100de0ab2015c5b90cda1bcc1a2903b07f213ac02d81ba804316e433681ff17a2156410d815b25122fec1fb814c8033000404983c68003021c0008902800b0014727803b020100161a3828d0daa1e7c3db8c230fe22ad415b8ab9063a12cc29480d902d22bfc3928759246d000600c8009000207fc02b86b11072001436a80210b56242a002c005119d0086454834712fe0a340ff84c90f3e1fc47078ab5056e12cc2588189107a1c943ac80210d661e5c1a388430e6a095a010c15d0079006648180010012001400c8021096a00b2010c8a90d6620e441b879f14ae07fc46788ed105a3a1c4498405214500660048005000200840ff84b1096622a42648019016d0086004800500021c2445481ff099200ac25a8021006a02843588839177e233c00c86d50e8900ae0048005000222a42f7802b03fd00864ad85bf0d0e07fc0c08f551ffa19840108485029900ae35988430e6a20dc52b89410fb6233c47688bd192a1b541a3873112fe08dc5e4808f005500b60758fff02ea10ac38884192142145200cc8390f3e210c39a88cf117a007c94e872f15ae00fa002c087000a11ec00080a10d4a40c4358883714ae07fc743840521e639ac34381c900ba184a002c0871206001400080190a3213bc0668be30fc20e5c5e8855b0ab21ba410d8079005e446c06380e480330004004800500320e7c5c482a517c6035462c8cad05ee02540e581551906094c83240198002002400c8005115202840ff86f50d622104400876d106e250441f897910721e7c40588bd02ce21ec485828b0382014490f85ab203e168c2b7846100590066000800500320a940754019800a00044ad86871da225cc20c8b3702de01740e68c8303e214643de4005810e240c3ed80090002028400c869b0d3222a447686b110721e7c7078841100220dc52b8941101607fc36c8e87006243cc2038ceb08121f5c39e866b117a06e414a80048033240c00080a1003223b4358883714ae008e01181fe80331f5c0008009014222a447680190d622104400883714ae250441c879f03fe12ac73981371b7200c44ad85bf22e20a241df8e0f0fe222f40478389008e2b0c24a89328063057454140198d6220dc52b894111da07fc74384051cd606cc75788bc800b38ec13440018002001448b80870baa1b4423d90310d66023441b89bf14ae3cbc4f38c090cfa10142068add1519001648b8087000217543688d35009611ea000c91700b2018c002807d00c2132400484ef0032233c16c856d070e01cc14686d1099228441da815919a601c4430886510ce146449580b90f4227644008735080a01ac7278ceb069e18842d58863000202f200cc56d119e0e1c03983470da2319c0458081076a218442f886700fe1eb40188735006e01a41a7801880fb016403e8004811b15b436889d318cd001602c8063001204d40028567011a02640388073119e057c3e28d828133002403180590d6620dc4df8135000a159c069408d826a21140c38d4502f100b62b3856f0a2a10142fb858d045900160168141028614646b48d45000902060a2808b10a21e72031c91700b2018c09a808700fb1b444e98f2f13ce1be4069406380b2) (ReplayFast.packedGroup 6 0x210c03889c7137e250439a8051003500d60068117011e07fc48b800109de1ac441c88371086271c4df89410e6a017c45e88df008e15dc00d40198002003404980d3017604b4063810f068a04ac07b8625133e198c2f5913107ea3b640364001801a024c08d807b000221146a08b8300de04ec09880650cc603fa006c00d0032015c00f4019801a015c27781ff122e237c3578071107220dc4208843138e26fc4a088010e6a012c00d80191179006e05a838d008a022c254401980ae1abc41f8979022e03ec094890b0032240a006c03d0126034c03d800d003621146a080b908ce198c45e8ac501ca03d402488371ea6245c4df84891526171c09f4031806a00c200cc019006104de342803081c7038c01841359da600c2099c18d00610006000803081f703ec01840db81b600c2013c027006102ce60380308117022c059413188f200c2068c0d1006104b61ff8030825708bc018412187aa00c208fcbcd0061046e3e0803082270a840184111902a00c2087c365006104363d1803082130c6401841038db600c2080c4f7006101b6036803081ff2824018404f809e00c207ec3250061037e06f803081f31cac01840f79ece00c207ad149006103ce517803081db420401840eb89a200c2073cf770061039676a803081c31fbc01840dd960600c206cca19006101ee03d803081af0b3c01840d585a200c2069c29f0061033e1b48030819b0b1c01840cb834e00c2064c19f0061031e0d280308187065c01840bf85f200c205ec2fb006102ee1828030817300c4049829f001a019a047c08f006102460488884815f0e348fb8627110902b6444862711b902ae018855d013e0c6202cc031060a024c14f87ef068a0162054c031060a024c14f861d124230e40e780db1f1d029e0188197019102961758030813f0d14030400d801a00c2049c093005d00860108030807700ec48b409d8cc6026e359883913e600a201bc037122d001e00389168133029c46f40958fb623b445e8b4b10f5007e00f88de8127353c467408d822e16e404640918c4e22ea047c0d1011b2e2c018401b8062006c27b408b856200c2044c917010b2c844764083807a012201dc8ed10f600ec45e4081803a39cc65f8a8280ff0e744d44041907227cc0208bf480fb04ec09e802480f30a9425a8750803b007452840018002044a039c01d100900460008010801f00040074071803a0792035c0011ba101a600e823280cf00740d44065803a24c2031c01d2429018600e89f880bf00741b1405d803a445202cc01d13ed014600e8a1a8097007423a4047803a0e62022c01d0df900fe00e852a807b0004042402b80021592014c01d0db9008e00e861f0d6220dc4df883f12f2008c41c92170b56202c4f9803d10861cd4014812b0722486c1af802a8053007430f8361005100f600e86670dbe08d42e7403b8af62d2a01cc12d21ad00de476801d14ae26fc255857b1d3a284c28f8b8d0d0500c60188086805b0d140164031805e22a4359883913e6043a017c001122900b63eb811917de088c00a9096805300741c14023803a1a0412f401f8d5e029c41c40058286049c002401d80020a8a00dc0fb0f7e3dda00bc117025205b40a080f10065002608b812701ea0f7a003c8ed0af6237c0169005013a2bcc131847d02661a0a001c45d029900060438003001222a435988390f3e271c00b800703fe008c2528dcb099a0f8400d80dd030a2ad400082a5119d006e00480031152006c35988390f3e001c4e381ff0046129426683e1002e03740c282b506b20d1455a866d0b720294114805f108220041328031106e250441f89790dea22f448588cf038206bc00e8bf103d611bc24a803300ca020c1df8ed0803b007c0a985a30b4211dc55f401b8006002445486b31072271c00b81ff05121a84145828d0046372c26683e1117a00060048007000607fc00088cf10f60e7c33685b90ea203740d785e500521efc13382f70146053a00bc0070b6e000c00480010cda1a1c07391310362006a003c02f010d000e043800903fe00040178017053a19b42dc8751000e053c00e80351c8e000c03780c280070dac00180ee806b4aa40d2803900990076003829d0d0e033c073906506d6121c2178570802f002401781ff000219b42dc80210046129400b80370039005e00481ff00461294000802f0cda008400b801d8186187453d83e101ba06940374017801207fc01184a5000200bc33680210b720ac418b836b053e06bc00e808310aa23d401986b3033e069442d8659002e111421d8839106e210401a805b0866283c01287ed128220040c6837f01fe02d403387530ee2011401d85a302ae14b201dc56912be23ac4b0888a806f0dac0b88b6a804316e434380e7009e196c0868e6b07ae44c40108d92805f240c011800903fe12945b140238002237a00fc47f045900667bb80a3036648cc28a4009810e024c00480190cfa2e1c30e8001134619b437689b1023e245c5c2802f06ea09240fd40198cda1bb44d8811f0b72196c32c823f10510026004891700021b6400c801f004500c667e92648047015c35888391016210c39a8841100220dc4df883f12f21e7c46f8903121622a42d5881300462ccc68081930e020a4434d843d071a407c3a1866b0f0a381c0e14023938e25942d58b550f3e271c40583e90dfa))) (q (ReplayFast.packedGroup 5 0xe747e6810715ee00cc4e685bf0f12421c88e8d931e262fd4058401b802e007c357883913e600a408b80130002024c069803900ea03c409780610a1e0d140a4833c802f004c04980d313ba006c00b40158126034c4ee85bf00020e4c11181d5037a005417680cd0181006e00985ef0d5e00dc41b40178026024c2df800c8027004c03389030032005c35781ff0cca242c2d5804111d900663578839106e210442189f3137e200439a800110f6245c0af80690216018c485401380ca004c0ff890b120619942d5801711da010435740178106024a009c1e11216240c011891680030004017400981a616fc34382e107250006012801901260004069800902fa07fc0444009813607fc48b8093004a00040698663007216fc706812301e2006c08b8017025e3bc40588009024a03940158c250025006e01288df0d66007441c88371082210c4e389bf1282200439a8b210096006c45a402580b200940bb807b0002024c0698061068a044c23d8b00804b009402c8a990d6220e44f98bf50126000400e80591532034c33185bf1c1a01841a280b31ea63e2c228402580f6000404985d5006a16dc01284eb007e0fe42f180f4804b04f409d80f50196009201fc5d500f6034c27384eb02420fdc0708113018a05fa01ac059012605dc358883913e607fc48b807b000200d40788048806b037c03e85d500a90076000803d012600fc022801d122e00d45908076806b00d40238093017a034c357806110720d144e380d500a3016c72a88de808f000406d80bd0126034c02380dd023203240ea80d703060ca4177404781260004023803f008a00f400e891715321abc41c89f300932e9401cc6630071011e1ce80fc808b02f404980d301ce3314051807f03aa42341bf839f2112145448b81770ace01ca01fc00101b602f404980d3023e03b40798af7039e02dc1bf839f073a20dc48b8033137e011433e861b082e029c8fd40358002044404980010156036c0868b88801b034c2ea86aa8003003400080198d66026441c4001803200040ff89170d6620dc45e89bf071a017200cc001012600f400c801d873e010c5a380fd1a55006648b800101090036000800d0d6620dc00c88411002295c41c87ed13e6024c18b88ed17ea007404081150ad212ac0828777047200fc2298728803326fc0ff891723f20172006c109068a003400c80930212033c1a280d102ee01bc07f8663133d006602b8060801b04241a28101018e02a40304001807a024c0008049122d000600680010d6620dc42888bc801b0064006806f01c5000601a800d022e023c0ff89170032000427780af015a02443598839106e) (q (ReplayFast.packedGroup 4 0x3a4337804d01ca04ca001c02f0016024c00381ff000a000406980030d6220e44e3809f00a204ca001c00b000e07fc002800101262dcc001814f001a19bc072813501de10e46df400d96e60e7c2dc80d30062391c00882f711ea009c029400b800e024c06980050b723dfc0ff8001007a1abc41b8a57012a034c1cf8043168e0e4c47a81471699001e0178005003200242f786b10016001c00286b10032002c0048001106e295c00a803a80170024049800b001a000441b8a5714c9003606e811903aa03e2005c0930b6e0032004c0930002034c63d89dd0006066404b80ea8007000404980d300f2000c3a8866f2112039407580f905ce2fba001c5b9011a2e2484483f1001604dc0018ed8800b00bc0048005003e07fa004c093000a004c0ff80d30b7e0024343839300d631fc08183a302a1001600b801f0d5e20e44f980290036000400e80970026024c0698663007238340788061068a11442178c250436046400280d5016204740d6401d8126004c00e802d133d00760498013007203c41ce809f01b1006e00080130d5e20e44f9801b003a20dc52b803b0d5e20e44f980290126004c0118119002e034c01c80f100c20d14217833d000a02c40a48125024e029401540238b7e034c06181c9205500760e7809301a6000405f80f301da) (ReplayFast.packedGroup 1 0x43802f000605dc00040038006001404e804e800b028400040038c4a00060058007000a024c0698003160207fc0008009029e003c1cf911b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h56 h58 h59 h64 h100 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u36 := (R (R (R Z4109 u56 56) u100 100) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,Z997,(R Z1744 u66 66),Z2621⟩,⟨⟨(R Z469 u66 66),Z4031,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1186 u8 8) u56 56),(R u71 Z1988 71),Z2824⟩,⟨⟨(R u6 Z635 6),Z4147,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1410,Z2201,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z835 65),(R u32 Z1535 32),Z2398,Z3500⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3817,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u117 Z1045 117),(R (R Z1796 u67 67) u100 100),(R u36 Z2650 36)⟩,⟨⟨Z507,Z4053,Z507,Z507⟩,(R u121 Z1251 121),Z2064,(R u57 Z2928 57)⟩,⟨Z682,Z1452,(R (R Z2271 u100 100) u112 112),Z3320⟩,⟨Z882,Z1575,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3566⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3863,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1093 70),(R u117 Z1886 117),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z557,Z4075,Z557,Z557⟩,Z1298,(R u121 Z2106 121),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u71 Z721 71),(R Z1479 u125 125),Z2315,Z3376⟩,⟨Z916,(R u1 Z1644 1),(R u121 Z2528 121),Z3615⟩⟩,⟨⟨⟨Z433,Z3883,Z433,Z433⟩,(R u7 Z1129 7),(R u70 Z1941 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4120,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1347 u28 28) u59 59),Z2158,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1497 32),(R Z2378 u112 112),Z3425⟩,⟨Z951,Z1693,Z2583,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R u36 Z1751 36),Z2627⟩,⟨⟨Z474,Z4037,Z474,Z474⟩,Z1216,(R u71 Z2000 71),(R u117 Z2844 117)⟩,⟨⟨(R u6 Z647 6),Z4152,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1417,Z2211,Z3257⟩,⟨Z854,(R u32 Z1539 32),Z2420,Z3510⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3830,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1060 6),(R (R u36 Z1820 36) u44 44),(R u36 Z2657 36)⟩,⟨⟨Z519,(R (R Z4059 u56 56) u120 120),Z519,Z519⟩,(R u121 Z1258 121),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨(R u7 Z694 7),Z1456,Z2289,Z3325⟩,⟨(R Z892 u66 66),(R Z1581 u96 96),Z2488,Z3572⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),(R u117 Z1895 117),(R u117 Z2730 117)⟩,⟨⟨Z573,Z4081,Z573,Z573⟩,Z1307,Z2117,(R Z3104 u122 122)⟩,⟨(R u71 Z729 71),(R u32 Z1483 32),(R Z2326 u125 125),Z3384⟩,⟨Z928,(R u1 Z1656 1),Z2541,Z3629⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4015,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1144 71),(R u70 Z1950 70),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z613,Z4125,Z613,Z613⟩,Z1360,(R Z2167 u122 122),Z3200⟩,⟨(R u1 Z798 1),Z1513,(R u48 Z2383 48),Z3433⟩,⟨Z964,Z1701,(R Z2591 u122 122),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3783,(R u36 Z161 36),(R u36 Z161 36)⟩,(R (R Z1027 u5 5) u53 53),Z1760,Z2639⟩,⟨⟨Z493,Z4042,Z493,Z493⟩,(R u57 Z1226 57),Z2005,Z2849⟩,⟨⟨(R u70 Z667 70),Z4157,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1424 u96 96),(R Z2220 u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z863,(R u32 Z1544 32),Z2425,Z3522⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3840,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),(R (R u36 Z1825 36) u44 44),(R u36 Z2667 36)⟩,⟨⟨(R Z525 u67 67),Z4063,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1269,(R u57 Z2081 57),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨(R u7 Z701 7),Z1462,(R Z2300 u46 46),Z3335⟩,⟨(R Z897 u66 66),(R Z1585 u96 96),(R u57 Z2502 57),Z3578⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3875,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1110,(R u6 Z1912 6),(R u117 Z2738 117)⟩,⟨⟨Z577,Z4087,Z577,Z577⟩,(R Z1318 u122 122),(R (R Z2141 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨Z739,Z1487,Z2361,Z3390⟩,⟨Z935,(R u65 Z1673 65),(R Z2565 u58 58),Z3663⟩⟩,⟨⟨⟨Z453,Z4021,Z453,Z453⟩,(R u71 Z1152 71),(R u7 Z1962 7),(R u117 Z2786 117)⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,(R Z1371 u123 123),(R (R Z2191 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨Z814,Z1525,(R u48 Z2387 48),Z3441⟩,⟨(R Z976 u28 28),Z1710,Z2606,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3789,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u117 Z1037 117),Z1786,(R Z2644 u123 123)⟩,⟨⟨Z501,Z4047,Z501,Z501⟩,(R u57 Z1234 57),(R u48 (R u36 Z2022 36) 48),(R u57 Z2924 57)⟩,⟨⟨(R u70 Z674 70),Z4165,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1434,Z2253,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨Z875,Z1553,(R Z2431 u112 112),Z3548⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3859,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1077 6),Z1879,Z2688⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4070,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1293 u28 28) u58 58),(R u121 Z2098 121),Z3095⟩,⟨Z709,Z1471,Z2304,Z3353⟩,⟨Z905,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u121 (R u117 Z2519 117) 121),Z3593⟩⟩,⟨⟨⟨Z417,Z3879,Z417,Z417⟩,(R u7 Z1120 7),(R u6 Z1924 6),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,Z1322,Z2150,Z3158⟩,⟨(R u32 Z751 32),(R u32 Z1492 32),Z2372,Z3417⟩,⟨(R Z945 u67 67),(R u65 Z1681 65),Z2573,Z3707⟩⟩,⟨⟨⟨Z460,Z4026,Z460,Z460⟩,Z1158,(R u7 Z1971 7),Z2797⟩,⟨⟨(R Z630 u69 69),(R (R Z4136 u56 56) u120 120),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1403,(R Z2196 u59 59),Z3231⟩,⟨(R u65 Z828 65),(R Z1530 u96 96),(R u48 Z2392 48),Z3462⟩,⟨Z986,Z1736,(R Z2616 u59 59),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,Z998,(R (R Z1745 u66 66) u100 100),Z2623⟩,⟨⟨(R Z471 u66 66),Z4032,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1190,(R u71 Z1993 71),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u6 Z638 6),(R (R Z4149 u56 56) u120 120),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1411,Z2203,Z3245⟩,⟨Z840,(R u32 Z1536 32),Z2399,Z3501⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3823,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u117 Z1048 117),(R (R Z1797 u67 67) u100 100),Z2651⟩,⟨⟨Z510,Z4054,Z510,Z510⟩,(R u121 Z1252 121),(R u57 Z2067 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z686,Z1453,(R (R Z2274 u100 100) u112 112),Z3321⟩,⟨Z884,Z1576,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3568⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3864,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1095 70),Z1889,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z562,Z4076,Z562,Z562⟩,Z1301,(R u121 Z2107 121),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u71 Z723 71),(R Z1480 u125 125),Z2317,Z3378⟩,⟨(R Z919 u3 3),(R u1 Z1647 1),(R u121 Z2529 121),Z3616⟩⟩,⟨⟨⟨Z437,Z3884,Z437,Z437⟩,(R u7 Z1130 7),(R u70 Z1944 70),Z2753⟩,⟨⟨Z609,Z4121,Z609,Z609⟩,(R Z1348 u59 59),Z2161,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1499,(R Z2379 u112 112),Z3427⟩,⟨Z952,(R u36 Z1695 36),Z2586,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,(R u36 Z1752 36),Z2630⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,(R u57 Z1220 57),(R u71 Z2002 71),(R u117 Z2845 117)⟩,⟨⟨(R u6 Z650 6),(R (R Z4154 u56 56) u120 120),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,Z2214,(R (R Z3258 u123 123) u125 125)⟩,⟨Z856,(R u32 Z1540 32),Z2421,Z3512⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3833,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1063 6),(R (R u36 Z1821 36) u44 44),(R u36 Z2661 36)⟩,⟨⟨(R Z521 u67 67),Z4060,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1260 121),(R u57 Z2076 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u7 Z695 7),Z1457,(R Z2297 u46 46),Z3328⟩,⟨(R Z894 u66 66),(R Z1582 u96 96),(R u57 Z2490 57),Z3574⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3871,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1102 70),(R Z1900 u69 69),(R u117 Z2732 117)⟩,⟨⟨Z574,Z4083,Z574,Z574⟩,Z1309,Z2126,(R u57 Z3106 57)⟩,⟨(R u71 Z730 71),(R u32 Z1484 32),(R Z2327 u125 125),Z3385⟩,⟨Z929,(R u1 Z1659 1),Z2551,Z3653⟩⟩,⟨⟨⟨Z448,Z4016,Z448,Z448⟩,(R u71 Z1146 71),(R u70 Z1951 70),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z616,Z4126,Z616,Z616⟩,Z1362,(R Z2168 u122 122),Z3204⟩,⟨(R u1 Z806 1),Z1514,(R u48 Z2384 48),Z3434⟩,⟨Z967,(R u36 Z1704 36),(R Z2592 u122 122),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3784,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1032,Z1763,(R Z2641 u123 123)⟩,⟨⟨(R Z495 u3 3),(R (R Z4044 u56 56) u120 120),(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1229 57),Z2011,Z2850⟩,⟨⟨(R u70 Z668 70),(R (R Z4162 u56 56) u120 120),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1426 u96 96),(R Z2221 u123 123),Z3291⟩,⟨(R Z866 u2 2),Z1547,Z2427,Z3524⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3841,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1073 6),Z1852,Z2675⟩,⟨⟨(R Z526 u67 67),Z4066,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1286,(R u57 Z2083 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u7 Z703 7),Z1465,(R Z2301 u46 46),Z3337⟩,⟨Z898,(R u32 Z1590 32),(R u57 Z2503 57),Z3579⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3876,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1113 7),(R u6 Z1915 6),(R u117 Z2739 117)⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,(R Z1319 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u57 Z3118 57)⟩,⟨(R u32 Z745 32),Z1488,Z2362,Z3412⟩,⟨Z937,(R u65 Z1675 65),(R Z2566 u58 58),Z3665⟩⟩,⟨⟨⟨Z454,Z4022,Z454,Z454⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R u117 Z2787 117)⟩,⟨⟨Z625,Z4131,Z625,Z625⟩,(R Z1372 u123 123),(R (R Z2193 u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z821 65),Z1526,(R u48 Z2388 48),Z3443⟩,⟨Z979,Z1724,Z2607,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3791,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u117 Z1039 117),Z1789,(R Z2646 u123 123)⟩,⟨⟨Z503,Z4048,Z503,Z503⟩,(R u57 Z1235 57),(R (R (R Z2061 u72 72) u112 112) u120 120),(R u57 Z2925 57)⟩,⟨⟨(R u70 Z676 70),Z4166,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1449,Z2259,Z3317⟩,⟨Z876,Z1571,(R Z2432 u112 112),Z3550⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3860,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),(R u117 Z1881 117),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4071,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1294 u58 58),(R u121 Z2100 121),Z3096⟩,⟨(R u71 Z714 71),(R Z1476 u125 125),Z2306,Z3372⟩,⟨Z907,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u121 Z2522 121),Z3596⟩⟩,⟨⟨⟨Z421,Z3880,Z421,Z421⟩,(R u7 Z1124 7),(R u70 Z1935 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z596,Z4116,Z596,Z596⟩,(R (R Z1344 u28 28) u59 59),Z2152,Z3167⟩,⟨(R u48 Z752 48),(R u32 Z1493 32),Z2374,Z3418⟩,⟨(R Z947 u67 67),(R u65 Z1682 65),Z2577,Z3708⟩⟩,⟨⟨⟨Z463,(R (R Z4028 u56 56) u120 120),Z463,Z463⟩,Z1163,(R u7 Z1976 7),(R Z2805 u120 120)⟩,⟨⟨(R Z631 u69 69),Z4137,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1404,Z2197,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u65 Z830 65),(R Z1531 u96 96),Z2394,Z3479⟩,⟨Z987,(R (R Z1741 u66 66) u100 100),(R Z2618 u59 59),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3764,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z999,Z1746,Z2624⟩,⟨⟨(R Z472 u66 66),Z4033,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u71 Z1997 71),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u6 Z641 6),Z4150,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,Z2207,Z3246⟩,⟨Z845,(R u32 Z1537 32),Z2401,Z3505⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3824,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1051 u69 69),(R u36 Z1800 36),(R u36 Z2655 36)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,(R u121 Z1255 121),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R u7 Z688 7),Z1454,(R (R Z2275 u100 100) u112 112),Z3323⟩,⟨Z886,Z1578,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3569⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3866,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1097 70),(R u117 Z1890 117),(R u117 Z2727 117)⟩,⟨⟨Z563,Z4079,Z563,Z563⟩,Z1303,(R u121 Z2109 121),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u71 Z726 71),Z1481,(R Z2323 u125 125),Z3380⟩,⟨(R Z921 u3 3),(R u1 Z1650 1),(R u121 (R u117 Z2531 117) 121),Z3619⟩⟩,⟨⟨⟨Z440,Z3885,Z440,Z440⟩,(R u71 Z1139 71),(R u70 Z1947 70),Z2770⟩,⟨⟨Z610,Z4122,Z610,Z610⟩,Z1351,(R Z2164 u122 122),Z3198⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1500,(R Z2381 u112 112),Z3430⟩,⟨Z958,(R u36 Z1696 36),(R Z2588 u122 122),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3778,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1003,(R u36 Z1754 36),Z2633⟩,⟨⟨Z484,Z4039,Z484,Z484⟩,(R u57 Z1223 57),(R u71 Z2003 71),(R u117 Z2846 117)⟩,⟨⟨(R u70 Z661 70),Z4155,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1422 u96 96),(R Z2217 u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨Z858,(R u32 Z1541 32),Z2422,Z3517⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3835,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),(R (R u36 Z1823 36) u44 44),Z2662⟩,⟨⟨(R Z522 u67 67),Z4061,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1261 121),(R u57 Z2078 57),Z3052⟩,⟨(R u7 Z697 7),Z1459,(R Z2298 u46 46),Z3331⟩,⟨(R Z895 u66 66),(R Z1583 u96 96),(R u57 Z2496 57),Z3575⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3873,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1103 70),Z1905,(R u117 Z2733 117)⟩,⟨⟨Z575,Z4084,Z575,Z575⟩,Z1312,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z3111 57)⟩,⟨(R u71 Z732 71),(R u32 Z1485 32),(R Z2328 u125 125),Z3386⟩,⟨Z931,Z1661,(R Z2562 u58 58),Z3654⟩⟩,⟨⟨⟨Z450,Z4017,Z450,Z450⟩,(R u71 Z1148 71),Z1952,(R u117 Z2784 117)⟩,⟨⟨Z618,(R (R Z4128 u56 56) u120 120),Z618,Z618⟩,Z1365,(R Z2169 u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u1 Z808 1),Z1516,(R u48 Z2385 48),Z3437⟩,⟨(R Z973 u28 28),(R u36 Z1705 36),(R Z2593 u122 122),Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3786,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u117 Z1034 117),Z1783,(R Z2642 u123 123)⟩,⟨⟨(R Z496 u3 3),Z4045,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1231 57),(R u48 Z2013 48),(R Z2857 u120 120)⟩,⟨⟨(R u70 Z670 70),(R (R Z4163 u56 56) u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1427 u96 96),(R Z2222 u123 123),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨(R Z868 u2 2),Z1549,(R Z2429 u112 112),Z3545⟩⟩,⟨⟨⟨Z368,Z3854,Z368,Z368⟩,(R u6 Z1074 6),(R (R Z1875 u5 5) u53 53),Z2677⟩,⟨⟨Z527,Z4067,Z527,Z527⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2093 121),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨(R u7 Z704 7),Z1466,Z2302,Z3339⟩,⟨Z902,(R u32 Z1595 32),(R Z2511 u53 53),Z3589⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3877,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1116 7),(R u6 Z1918 6),(R u117 Z2742 117)⟩,⟨⟨Z579,Z4089,Z579,Z579⟩,(R Z1320 u122 122),Z2147,(R u57 Z3124 57)⟩,⟨(R u48 Z746 48),Z1490,Z2363,Z3413⟩,⟨Z939,(R u65 Z1676 65),(R Z2567 u58 58),Z3666⟩⟩,⟨⟨⟨Z457,Z4023,Z457,Z457⟩,(R u71 Z1155 71),(R u7 Z1967 7),(R u117 Z2788 117)⟩,⟨⟨(R Z627 u69 69),Z4133,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨(R u65 Z824 65),(R Z1528 u96 96),(R u48 Z2389 48),Z3445⟩,⟨Z980,Z1725,Z2613,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3792,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1041,(R (R Z1794 u67 67) u100 100),Z2647⟩,⟨⟨Z504,Z4049,Z504,Z504⟩,(R u121 Z1246 121),(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z677 70),Z4167,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1450,Z2265,Z3318⟩,⟨Z878,Z1572,(R Z2433 u112 112),Z3563⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3861,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1089 70),Z1883,(R Z2695 u120 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R (R Z4073 u56 56) u120 120),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1295 u28 28) u58 58),(R u121 Z2102 121),Z3097⟩,⟨(R u71 Z717 71),(R Z1477 u125 125),Z2307,Z3373⟩,⟨Z911,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u121 Z2523 121),Z3613⟩⟩,⟨⟨⟨Z424,Z3881,Z424,Z424⟩,(R u7 Z1126 7),(R u70 Z1938 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,(R (R Z1345 u28 28) u59 59),Z2154,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1494 32),(R Z2376 u112 112),Z3422⟩,⟨(R Z949 u67 67),(R u65 Z1684 65),Z2579,Z3710⟩⟩,⟨⟨⟨Z466,Z4029,Z466,Z466⟩,(R u32 Z1168 32),(R u7 Z1977 7),Z2806⟩,⟨⟨(R Z632 u69 69),Z4138,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1405,Z2198,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u65 Z832 65),(R Z1533 u96 96),Z2395,Z3488⟩,⟨Z992,(R (R Z1742 u66 66) u100 100),(R Z2619 u59 59),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,(R u36 Z1748 36),Z2626⟩,⟨⟨(R Z473 u66 66),Z4034,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),(R u71 Z1999 71),(R u117 Z2843 117)⟩,⟨⟨(R u6 Z644 6),Z4151,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1416,Z2209,Z3247⟩,⟨Z847,(R u32 Z1538 32),Z2419,Z3508⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3825,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1057,(R u36 Z1811 36),Z2656⟩,⟨⟨Z516,Z4057,Z516,Z516⟩,(R u121 Z1257 121),(R u57 Z2072 57),(R u121 Z2943 121)⟩,⟨(R u7 Z691 7),Z1455,Z2276,Z3324⟩,⟨Z889,Z1579,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3570⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3867,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),(R u117 Z1892 117),(R u117 Z2729 117)⟩,⟨⟨Z568,Z4080,Z568,Z568⟩,Z1306,Z2112,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u71 Z727 71),(R u32 Z1482 32),(R Z2325 u125 125),Z3382⟩,⟨Z926,(R u1 Z1653 1),(R u121 (R u117 Z2532 117) 121),Z3620⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3886,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1142 71),(R u70 Z1949 70),Z2771⟩,⟨⟨Z612,Z4123,Z612,Z612⟩,Z1353,(R Z2166 u122 122),Z3199⟩,⟨(R u1 Z795 1),Z1512,Z2382,Z3432⟩,⟨Z963,Z1698,(R Z2589 u122 122),Z3718⟩⟩⟩,⟨⟨⟨⟨Z141,Z3780,Z141,Z141⟩,Z1004,Z1757,Z2636⟩,⟨⟨Z490,Z4041,Z490,Z490⟩,(R u57 Z1225 57),(R u71 Z2004 71),(R u117 Z2847 117)⟩,⟨⟨(R u70 Z664 70),Z4156,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1423 u96 96),(R Z2219 u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z860,(R u32 Z1543 32),Z2424,Z3521⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3837,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),(R (R u36 Z1824 36) u44 44),(R u36 Z2663 36)⟩,⟨⟨(R Z524 u67 67),Z4062,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1263,(R u57 Z2080 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u7 Z700 7),Z1460,(R Z2299 u46 46),Z3333⟩,⟨(R Z896 u66 66),(R Z1584 u96 96),(R u57 Z2497 57),Z3577⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3874,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1105,(R u6 Z1909 6),(R u117 Z2736 117)⟩,⟨⟨Z576,(R (R Z4086 u56 56) u120 120),Z576,Z576⟩,(R Z1317 u122 122),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z3112 57)⟩,⟨Z735,Z1486,Z2360,Z3388⟩,⟨Z933,(R u65 Z1670 65),(R Z2563 u58 58),Z3656⟩⟩,⟨⟨⟨Z451,Z4018,Z451,Z451⟩,(R u71 Z1150 71),Z1958,(R u117 Z2785 117)⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,(R Z1370 u123 123),Z2170,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z811 1),Z1517,(R u48 Z2386 48),Z3439⟩,⟨(R Z975 u28 28),(R u36 Z1707 36),Z2594,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3787,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1035,Z1784,Z2643⟩,⟨⟨(R Z500 u3 3),Z4046,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1232 57),(R u48 (R u36 Z2016 36) 48),(R u57 Z2923 57)⟩,⟨⟨(R u70 Z673 70),(R (R Z4164 u56 56) u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,Z2252,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨Z873,Z1550,(R Z2430 u112 112),Z3547⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3858,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1076 6),(R (R Z1876 u5 5) u53 53),Z2682⟩,⟨⟨Z528,Z4068,Z528,Z528⟩,(R (R Z1292 u28 28) u58 58),(R u121 Z2096 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R u7 Z706 7),Z1468,Z2303,Z3341⟩,⟨Z903,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u121 Z2516 121),Z3591⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3878,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1118 7),(R u6 Z1921 6),(R u117 Z2745 117)⟩,⟨⟨Z580,Z4113,Z580,Z580⟩,(R Z1321 u122 122),Z2148,(R Z3129 u53 53)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1491,Z2365,Z3415⟩,⟨Z942,(R u65 Z1679 65),Z2570,Z3670⟩⟩,⟨⟨⟨Z459,Z4025,Z459,Z459⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z2796⟩,⟨⟨(R Z628 u69 69),Z4134,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1374 u123 123),(R (R Z2195 u44 44) u59 59),Z3225⟩,⟨(R u65 Z826 65),(R Z1529 u96 96),(R u48 Z2390 48),Z3446⟩,⟨Z981,Z1727,(R Z2615 u59 59),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3816,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u117 Z1043 117),(R (R Z1795 u67 67) u100 100),Z2649⟩,⟨⟨Z506,Z4052,Z506,Z506⟩,(R u121 Z1249 121),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),(R u57 Z2927 57)⟩,⟨(R u70 Z679 70),Z1451,(R (R Z2270 u100 100) u112 112),Z3319⟩,⟨Z880,Z1573,(R u48 Z2444 48),Z3564⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),(R u117 Z1884 117),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z556,Z4074,Z556,Z556⟩,Z1297,(R u121 Z2104 121),Z3098⟩,⟨(R u71 Z720 71),(R Z1478 u125 125),Z2311,Z3375⟩,⟨Z913,Z1640,(R u121 (R u117 Z2525 117) 121),Z3614⟩⟩,⟨⟨⟨Z431,Z3882,Z431,Z431⟩,(R u7 Z1127 7),(R u70 Z1940 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R Z601 u5 5),(R (R Z4119 u56 56) u120 120),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1346 u28 28) u59 59),Z2156,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1496 32),(R Z2377 u112 112),Z3424⟩,⟨(R Z950 u67 67),Z1687,Z2580,Z3712⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4030,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u32 Z1174 32),(R u7 Z1978 7),Z2823⟩,⟨⟨Z633,Z4139,Z633,Z633⟩,Z1409,Z2200,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u65 Z834 65),Z1534,Z2396,Z3498⟩,⟨Z993,(R (R Z1743 u66 66) u100 100),(R Z2620 u59 59),Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
