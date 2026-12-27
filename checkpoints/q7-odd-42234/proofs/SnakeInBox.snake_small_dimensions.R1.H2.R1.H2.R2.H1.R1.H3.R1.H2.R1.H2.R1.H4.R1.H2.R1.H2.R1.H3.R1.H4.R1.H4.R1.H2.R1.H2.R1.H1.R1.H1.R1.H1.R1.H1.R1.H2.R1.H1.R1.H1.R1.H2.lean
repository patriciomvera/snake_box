import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224751809) (lf 286739) (lf 286739)) (node (lf 101716168335497) (lf 1572928) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 51133398294605)) (node (node (lf 117110136348821) (lf 3522857) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 56629748359235) (lf 1892455)) (node (node (lf 120409073868947) (lf 3490135) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 14698504387) (lf 15906676909)) (node (node (lf 6644080675) (lf 3383707) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 51132995625029) (lf 811091))) (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 1135028616763703500)) (node (node (lf 118208171548823) (lf 3408183) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 127008023044291) (lf 128108608659657)) (node (node (lf 10805813403) (lf 3375461) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 15906513101) (lf 69826572574767)) (node (node (lf 55528894341157) (lf 126454038577176) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 120960574849172) (lf 25233924152))) (node (node (node (lf 1543675923) (lf 3211535) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 138552827412566) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 140202699612375)) (node (node (lf 88520954929289) (lf 3375425) (lf 88520954929289) (lf 88520954929289)) (lf 3557187603) (lf 128106595147973) (lf 136904835670185)) (node (node (lf 2080595991) (lf 3211631) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764056) (lf 14027448519) (lf 16040911023)) (node (node (lf 1026919682362613922) (lf 136350717116456) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356244511) (lf 14430036119) (lf 1711436585126035516))) (node (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 131956697071716) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 59930162520133)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447573) (lf 8560226109437932765320) (lf 68727060930661)) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637210) (lf 132505178595529) (lf 141303419363537)) (node (node (lf 126455112851618) (lf 105565599039546) (lf 126455112851618) (lf 126455112851618)) (lf 106115691405471) (lf 51133398278171) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 1157564759124410560) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 136352327729216) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 68725718605853)) (node (node (lf 954862087519273109) (lf 3260715) (lf 954862087519273109) (lf 954862087519273109)) (lf 8781505959783715651750) (lf 56630687883331) (lf 1612349146651181094)) (node (node (lf 981886983818403986) (lf 3440987) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639541) (lf 5436448837) (lf 132507057823949)) (node (node (lf 6644129827) (lf 3506559) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 1531274456545771588) (lf 2089209))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (node (lf 12550774955) (lf 125358553464916) (lf 12550774955) (lf 12550774955)) (lf 9445602263833815416992) (lf 1135028616360984732)) (node (node (lf 117658348617879) (lf 3522871) (lf 117658348617879) (lf 117658348617879)) (lf 132504104607919) (lf 1035945575865450695) (lf 132506789404841)) (node (node (lf 10805813397) (lf 3539301) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 8707854109071898132676) (lf 13503584177088541343790)) (node (node (lf 95119098552483) (lf 139648178307096) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 52232641470487) (lf 16712016089))) (node (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 46734143692867) (lf 1144036915530088654)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (lf 3959840803) (lf 114912455614601) (lf 9150666052579047833768)) (node (node (lf 6375596055) (lf 3375473) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 14966972619) (lf 1974385)) (node (node (lf 56627600613411) (lf 105565196386356) (lf 56627600613411) (lf 56627600613411)) (lf 8523358271) (lf 119311441764505) (lf 140754468831452))) (node (node (node (lf 10182836931263069331474) (lf 3277089) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3154468903) (lf 131956831289446) (lf 3154468903) (lf 3154468903)) (lf 125908377182403) (lf 1603340847750594596)) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (lf 101167217803412) (lf 1663051) (lf 68727060930605)) (node (node (lf 1297071879269629980) (lf 3473785) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 1548349) (lf 131955422773448) (lf 141303419347153)) (node (node (lf 26940786663461) (lf 119859250413626) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 12765561280206010400794) (lf 141304358887647)))) (node (node (node (node (lf 1122313) (lf 3162371) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 117661166649416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744801) (lf 12839492372788972978204)) (node (node (lf 2080579607) (lf 3309873) (lf 2080579607) (lf 2080579607)) (lf 62125695672361) (lf 113812943986883) (lf 16040927463)) (node (node (lf 4093878299) (lf 3162463) (lf 4093878299) (lf 4093878299)) (lf 3825541145) (lf 7315497029) (lf 139104127590605)) (node (node (lf 93469629776035) (lf 102264782405656) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187757) (lf 121510599237829) (lf 2089175))) (node (node (node (lf 647199) (lf 3178761) (lf 647199) (lf 647199)) (node (lf 12550758563) (lf 138552693194836) (lf 12550758563) (lf 12550758563)) (lf 5570601027) (lf 52232909938719)) (node (node (lf 13745439023113) (lf 3522875) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 40136939708425) (lf 132506789388489)) (node (node (lf 14832345237) (lf 3457383) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 7449747535) (lf 16175194319)) (node (node (lf 125905692565667) (lf 109962437656616) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 1540282755446358038) (lf 141303956185273))) (node (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 1144036915261587614)) (node (node (lf 101715094446217) (lf 3227973) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834773) (lf 114912455598217) (lf 15906463915)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (lf 11584834534455803985946) (lf 16040845519) (lf 1657386792662171696)) (node (node (lf 56628003266595) (lf 119858847760436) (lf 56628003266595) (lf 56628003266595)) (lf 4228341791) (lf 136903762026649) (lf 1153060608667254972))) (node (node (node (lf 99516071190675) (lf 3309861) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 136355548954736) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 130307766132901)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (lf 4228276247) (lf 113813212455107) (lf 13429788193594314162220)) (node (node (lf 88521290514584) (lf 3219847) (lf 88521290514584) (lf 88521290514584)) (lf 68723839311931) (lf 5704933443) (lf 132506789224625)) (node (node (lf 10920724715757726105608) (lf 131953878499386) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1144019871287689374) (lf 121510733373595) (lf 17114587327)))) (node (node (node (node (lf 110512261243017) (lf 3227907) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 126457259802696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 139103053766861)) (node (node (lf 5838725143) (lf 3473717) (lf 5838725143) (lf 5838725143)) (lf 11216124826914795126824) (lf 127007486189767) (lf 15503777959)) (node (node (lf 6241394717) (lf 3342687) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 14832738507) (lf 69826572574823)) (node (node (lf 55528894275619) (lf 117657945423896) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 120960776315076) (lf 3080313))) (node (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 125358687682646) (lf 4094009387) (lf 4094009387)) (lf 6644359235) (lf 69825364418591)) (node (node (lf 10330428900450345582600) (lf 3309885) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1080969475564880040) (lf 1477220814650114056) (lf 128108474212521)) (node (node (lf 2214846491) (lf 3244397) (lf 2214846491) (lf 2214846491)) (lf 136902151184553) (lf 6375989319) (lf 132507192058031)) (node (node (lf 125906229469349) (lf 1376296) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 14967054551) (lf 68726792364093))) (node (node (node (lf 1220629) (lf 3522841) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 2031736) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3342663) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363446580124630417428) (lf 128107668971721) (lf 130857723052202)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 62127843418185) (lf 141303419363565)) (node (node (lf 96218610196643) (lf 131953475846196) (lf 96218610196643) (lf 96218610196643)) (lf 8523341871) (lf 1117012018962530456) (lf 210015244632126))) (node (node (node (lf 117110136283283) (lf 3309863) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 139654620758136) (lf 12819243183) (lf 12819243183)) (lf 1026937276964839618) (lf 129757943210148)) (node (node (lf 120409073885339) (lf 3359063) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973103820822) (lf 14698520779) (lf 16175177933)) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 101716168335525) (lf 109964048269376) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260913) (lf 999920078253801626) (lf 141304359002353))))) (node (node (node (node (node (lf 548883) (lf 141304224686273) (lf 548883) (lf 548883)) (node (lf 128105521160359) (lf 125357211287616) (lf 128105521160359) (lf 128105521160359)) (lf 11806208974138999439392) (lf 68725718605909)) (node (node (lf 810733705035423890) (lf 3162411) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819226791) (lf 47834058006599) (lf 61029808365607)) (node (node (lf 837756402579759250) (lf 3539287) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543157) (lf 981897982156300482) (lf 16980484301)) (node (node (lf 2886000675) (lf 3408255) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 51132995624981) (lf 811059))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 11745468587) (lf 117661971955796) (lf 11745468587) (lf 11745468587)) (lf 9445602264933595545760) (lf 995415378645057692)) (node (node (lf 118208171532435) (lf 3424567) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849709) (lf 963883583378350274) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3391845) (lf 10537361557) (lf 10537361557)) (lf 35737953443865) (lf 14832738501) (lf 69826438291535)) (node (node (lf 10773132750418941878306) (lf 131951596797976) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557138589) (lf 990910679573102740) (lf 17249018089))) (node (node (node (lf 1812111379) (lf 3244303) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 139652339056726) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 122610245099679)) (node (node (lf 119307817394327) (lf 3408193) (lf 119307817394327) (lf 119307817394327)) (lf 483379) (lf 110514274869385) (lf 9150666052579048063176)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 1116994424494424216) (lf 14966989007) (lf 17114718415)) (node (node (lf 1026919682631049378) (lf 138549740404776) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956091) (lf 999917878962077846) (lf 141304224653533))) (node (node (node (lf 46731190542357) (lf 3178785) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 136354743648356) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 59930162520101)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 8560262138234951729288) (lf 62129722662989)) (node (node (lf 35736342749209) (lf 3408249) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 132505178579145) (lf 141303419347177)) (node (node (lf 126455515512999) (lf 109963645616186) (lf 126455515512999) (lf 126455515512999)) (lf 140200686117051) (lf 52232909905947) (lf 17249067247)))) (node (node (node (node (lf 1597587) (lf 1157564759124345024) (lf 1597587) (lf 1597587)) (node (lf 128105521225897) (lf 138551351017536) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 68725718556749)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 56630687948871) (lf 1612345298024710182)) (node (node (lf 1286173) (lf 3195229) (lf 1286173) (lf 1286173)) (lf 4362543145) (lf 6241787981) (lf 132507057823917)) (node (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 1531274456545771540) (lf 2040039))) (node (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 126458065109076) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 1826911)) (node (node (lf 117658348609682) (lf 3359035) (lf 117658348609682) (lf 117658348609682)) (lf 106114751766697) (lf 1035945575865442498) (lf 136904835915977)) (node (node (lf 12684894365) (lf 3359079) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 1695823) (lf 13503584176538181550126)) (node (node (lf 99517145063587) (lf 98967321215016) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 47834326425623) (lf 16712016057))) (node (node (node (lf 5570224147) (lf 3178773) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 131956025983066) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 1004422578034032798)) (node (node (lf 88520954912905) (lf 3490115) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 128107668906183) (lf 9150666052578913616040)) (node (node (lf 6375858207) (lf 3408241) (lf 6375858207) (lf 6375858207)) (lf 94902964506261946789871642) (lf 16040714443) (lf 62129856946257)) (node (node (lf 3154452519) (lf 109963242962996) (lf 3154452519) (lf 3154452519)) (lf 69823350956079) (lf 119311441666201) (lf 140754468831420))) (node (node (node (lf 10182981046451145187346) (lf 3178789) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228243499) (lf 136354877866086) (lf 4228243499) (lf 4228243499)) (lf 117111747322053) (lf 1603336999258325028)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366241058964) (lf 50033081294923) (lf 68726792429645)) (node (node (lf 106113677910173) (lf 3506553) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026805) (lf 131955422757064) (lf 141303419347121)) (node (node (lf 26940786663433) (lf 1523770) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866527) (lf 12765570287405265141786) (lf 141304358756543)))) (node (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 119860189937736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 121510733455565)) (node (node (lf 47830836387863) (lf 3375413) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446957) (lf 118210990497987) (lf 16040911047)) (node (node (lf 6241361947) (lf 3211615) (lf 6241361947) (lf 6241361947)) (lf 8120639529) (lf 7315628109) (lf 139104127590573)) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 121510599237781) (lf 1892567))) (node (node (node (lf 647215) (lf 3178765) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 139652204838996) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 10330320810210796666888) (lf 3178813) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 864788446912544936) (lf 44535120453641) (lf 132506789388457)) (node (node (lf 14832607389) (lf 3506535) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 5302214727) (lf 16175194287)) (node (node (lf 125906229436579) (lf 116559507521576) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 1540278906820018198) (lf 141303956054201))) (node (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 1867876) (lf 12685025453) (lf 12685025453)) (lf 46734412161093) (lf 6913040483)) (node (node (lf 119307280490633) (lf 3342661) (lf 119307280490633) (lf 119307280490633)) (lf 29140480991253) (lf 128107668906181) (lf 16040681643)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (lf 11584825526706189451290) (lf 8781650092566125297862) (lf 1657386792661942320)) (node (node (lf 6912532515) (lf 1474612) (lf 6912532515) (lf 6912532515)) (lf 8523341883) (lf 136903761928345) (lf 2089087))) (node (node (node (lf 117108257235091) (lf 3162407) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 138554572243056) (lf 7449600047) (lf 7449600047)) (lf 954875284611965122) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (lf 3422871575) (lf 120410416455883) (lf 13429788191944442740780)) (node (node (lf 105563922088092) (lf 3375485) (lf 105563922088092) (lf 105563922088092)) (lf 33539064504365) (lf 5704933395) (lf 141303419117745)) (node (node (lf 10920724719606218145800) (lf 136351925076026) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1144019871287591070) (lf 122610245001371) (lf 140203773386943)))) (node (node (node (node (lf 11275534473) (lf 3260675) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034107016) (lf 131954818023496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 139103053766813)) (node (node (lf 10256777031044749778962) (lf 3506485) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11216124835161333678124) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 15906480331) (lf 62129856897103)) (node (node (lf 29140078370853) (lf 119856968712216) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 990910679573102740) (lf 25233924152))) (node (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 126458199326806) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 12913148743045081579550)) (node (node (lf 88520954929301) (lf 3277119) (lf 88520954929301) (lf 88520954929301)) (lf 434227) (lf 1477224663142154248) (lf 136905372803273)) (node (node (lf 2214846487) (lf 3309933) (lf 2214846487) (lf 2214846487)) (lf 136902151184537) (lf 7449731143) (lf 140203907735727)) (node (node (lf 125906229502117) (lf 125355600674856) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 14564384919) (lf 208915598770268))) (node (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 2064508) (lf 15906349229) (lf 15906349229)) (lf 11953868503918762827842) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3457353) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464594523139899412) (lf 119311039013001) (lf 15839346858)) (node (node (lf 12819095703) (lf 3506547) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 1513254010252525640) (lf 132507192107185)) (node (node (lf 127004935774371) (lf 136351522422836) (lf 127004935774371) (lf 127004935774371)) (lf 8523341855) (lf 1117012018962432152) (lf 210015244501054))) (node (node (node (lf 99516339658901) (lf 3375401) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 139654889193596) (lf 16040468655) (lf 16040468655)) (lf 1026937276964864197) (lf 127558718357668)) (node (node (lf 102815008776339) (lf 3408215) (lf 102815008776339) (lf 102815008776339)) (lf 1396146674166186006) (lf 120410416439491) (lf 16175177901)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 6107586627) (lf 9445818464107209818288)) (node (node (lf 92919941079177) (lf 116561118134336) (lf 92919941079177) (lf 92919941079177)) (lf 35738356162593) (lf 120960977551514) (lf 141304359002305))))) (node (node (node (node (node (lf 548899) (lf 141303956250817) (lf 548899) (lf 548899)) (node (lf 101716705222821) (lf 126456722931776) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421881) (lf 51133398294557)) (node (node (lf 954848893111279762) (lf 3195179) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040452263) (lf 56630151028807) (lf 56631493189671)) (node (node (lf 981871590655615122) (lf 3359067) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 1679437) (lf 16980484269)) (node (node (lf 3422871587) (lf 3441023) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 46734814781461) (lf 679987))) (node (node (node (lf 147339658756124) (lf 3416479) (lf 147339658756124) (lf 147339658756124)) (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 1135028616763703452)) (node (node (lf 86871620378770) (lf 3473719) (lf 86871620378770) (lf 86871620378770)) (lf 106114751783081) (lf 1035941177416278210) (lf 136905372803303)) (node (node (lf 12684861595) (lf 3424613) (lf 12684861595) (lf 12684861595)) (lf 66524816023593) (lf 15906480325) (lf 69826438291503)) (node (node (lf 10773348923201055662114) (lf 136349643374616) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472885) (lf 1761367) (lf 17249018073))) (node (node (node (lf 3422724115) (lf 3260687) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 1785946) (lf 7315234853) (lf 7315234853)) (lf 111063963566275) (lf 140202699612367)) (node (node (lf 101715094462601) (lf 3440961) (lf 101715094462601) (lf 101715094462601)) (lf 417827) (lf 119311039013063) (lf 9150666052579048063144)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 1116998273120665752) (lf 16040730831) (lf 17114718383)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (lf 4362592303) (lf 119311441764553) (lf 141304224522429))) (node (node (node (lf 46732801155093) (lf 3211553) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 138553766936676) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 55531981545509)) (node (node (lf 50031738724379) (lf 3342667) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524836) (lf 8560262142083443769480) (lf 62129722662957)) (node (node (lf 35736342732825) (lf 3424633) (lf 35736342732825) (lf 35736342732825)) (lf 103366643761306) (lf 114912791199944) (lf 132507057856721)) (node (node (lf 126455515504802) (lf 116560715481146) (lf 126455515504802) (lf 126455515504802)) (lf 140200686117039) (lf 12765570287955625001034) (lf 17249067231)))) (node (node (node (node (lf 1597603) (lf 1157564758855909568) (lf 1597603) (lf 1597603)) (node (lf 128104984289417) (lf 139650862661696) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744825) (lf 68725718556701)) (node (node (lf 1677910035) (lf 3178801) (lf 1677910035) (lf 1677910035)) (lf 62126769446959) (lf 12027664488512367419458) (lf 1612349146650951718)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (lf 4362543129) (lf 7315529805) (lf 139104396091597)) (node (node (lf 11476967587) (lf 92369177608216) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 1531270608053633044) (lf 2040023))) (node (node (node (lf 13691617436) (lf 3547567) (lf 13691617436) (lf 13691617436)) (node (lf 11745452195) (lf 131955623329876) (lf 11745452195) (lf 11745452195)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 1646665) (lf 128108608430249)) (node (node (lf 14832378013) (lf 3408231) (lf 14832378013) (lf 14832378013)) (lf 106115288703129) (lf 5436465223) (lf 16175194343)) (node (node (lf 125905424130211) (lf 102265856147496) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 52232641372183) (lf 16711884985))) (node (node (node (lf 3422773267) (lf 3227925) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 46734412128323) (lf 1144036915530088606)) (node (node (lf 101715631349909) (lf 3178821) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 119311039013061) (lf 16040960203)) (node (node (lf 10805829787) (lf 3441009) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051498) (lf 14966972615) (lf 62129856946225)) (node (node (lf 56628003282983) (lf 116560312827956) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956063) (lf 136903762026697) (lf 140754468700348))) (node (node (node (lf 10182981059645553156114) (lf 3195173) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7449468971) (lf 138553901154406) (lf 7449468971) (lf 7449468971)) (lf 125907840344261) (lf 1603340847750348836)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 1486230763086635074) (lf 68726792429613)) (node (node (lf 106113677910169) (lf 3539321) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026797) (lf 5839167571) (lf 141303419314385)) (node (node (lf 26940786647049) (lf 125356808634426) (lf 26940786647049) (lf 26940786647049)) (lf 864796144299262110) (lf 122610379350219) (lf 17114718431)))) (node (node (node (node (lf 145138219417609) (lf 3195139) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560081976655523119240) (lf 1638472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 139103053766869)) (node (node (lf 5838675991) (lf 3391797) (lf 5838675991) (lf 5838675991)) (lf 62126769446953) (lf 127007083520195) (lf 16040911015)) (node (node (lf 2214830101) (lf 3277151) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 14027432139) (lf 9298240007367613317292)) (node (node (lf 29139809902627) (lf 109961363914776) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 119311307415701) (lf 139654621610198))) (node (node (node (lf 148439304618014) (lf 3195149) (lf 148439304618014) (lf 148439304618014)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 10330428900450345598996) (lf 3195197) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1080961229026328744) (lf 44535120437257) (lf 136904835899593)) (node (node (lf 8117414157133615939732) (lf 3539303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 6375989323) (lf 140203907735783)) (node (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 1540282755446259734) (lf 1153058409375531192))) (node (node (node (lf 10403111059) (lf 3408153) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 1884262) (lf 15906250925) (lf 15906250925)) (lf 55530505183301) (lf 6778806339)) (node (node (lf 119309428007061) (lf 3211591) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608782372) (lf 119310502109321) (lf 15973843146)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (lf 11584834533905444192282) (lf 1712209) (lf 1657386792527724592)) (node (node (lf 6912598055) (lf 125356405981236) (lf 6912598055) (lf 6912598055)) (lf 69823216705583) (lf 1117012018962530504) (lf 69826438225983))) (node (node (node (lf 99516339626131) (lf 3211559) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 139654083887216) (lf 11879702699) (lf 11879702699)) (lf 1026932878649893058) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (lf 4228177943) (lf 13893214411) (lf 16175177957)) (node (node (lf 105563922088088) (lf 3391869) (lf 105563922088088) (lf 105563922088088)) (lf 33539064504349) (lf 6107619411) (lf 9445818464107210014928)) (node (node (lf 10920724719606218129416) (lf 138550948364346) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1144019321196232862) (lf 122060556427466) (lf 1153061708313116862)))) (node (node (node (node (lf 13423018121) (lf 3285391) (lf 13423018121) (lf 13423018121)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 139103053717709)) (node (node (lf 87421443301523) (lf 3522869) (lf 87421443301523) (lf 87421443301523)) (lf 11216124835161333661736) (lf 118211393151171) (lf 132506789404901)) (node (node (lf 6241361941) (lf 3309923) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 14027432133) (lf 62129856897071)) (node (node (lf 55528357437477) (lf 1245208) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 120960776315028) (lf 25233924152))) (node (node (node (lf 13825851550) (lf 3326221) (lf 13825851550) (lf 13825851550)) (node (lf 3288703013) (lf 131955757547606) (lf 3288703013) (lf 3288703013)) (lf 97322144410151951708749891) (lf 12913288357382577569822)) (node (node (lf 84122774184073) (lf 3309887) (lf 84122774184073) (lf 84122774184073)) (lf 3959857203) (lf 1477224663142137864) (lf 136905372803241)) (node (node (lf 4228128799) (lf 3342701) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 7449862223) (lf 17114718439)) (node (node (lf 810742502202319010) (lf 126455112319016) (lf 810742502202319010) (lf 810742502202319010)) (lf 4362592315) (lf 14967038151) (lf 208915598770236))) (node (node (node (lf 46730922074131) (lf 3195163) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 2080894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953940561512800755778) (lf 13060754226330580041762)) (node (node (lf 7969822186296669536392) (lf 3490121) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608667668) (lf 8560262142083443769540) (lf 15973564586)) (node (node (lf 14966579351) (lf 3539315) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 1513271052884099148) (lf 141303419363561)) (node (node (lf 127005338443943) (lf 138550545711156) (lf 127005338443943) (lf 127005338443943)) (lf 96114251527134608856825886) (lf 1794139) (lf 1720444884026638398))) (node (node (node (lf 117108525703317) (lf 3408169) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 1630279) (lf 129757741613220)) (node (node (lf 120407194820755) (lf 3424599) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103722518) (lf 13893198019) (lf 16980484325)) (node (node (lf 2885984291) (lf 3539325) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 6107586579) (lf 9445818464106941382832)) (node (node (lf 128104447402149) (lf 117660629778496) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568176) (lf 122060489179290) (lf 141304358904001))))) (node (node (node (node (node (lf 141841429446674) (lf 1157564759124410608) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104984289445) (lf 131954281152576) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421873) (lf 68725718605901)) (node (node (lf 954862087519248530) (lf 3244331) (lf 954862087519248530) (lf 954862087519248530)) (lf 16040583343) (lf 56630687899719) (lf 1612349146651181126)) (node (node (lf 981886983952629915) (lf 3391835) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825639449) (lf 7315497035) (lf 139104396091621)) (node (node (lf 6644097059) (lf 3473791) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 51132995510293) (lf 203416228479026))) (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (node (lf 11611234467) (lf 1736788) (lf 11611234467) (lf 11611234467)) (lf 9445602264933327044768) (lf 1135028616763637916)) (node (node (lf 117657945956498) (lf 3506487) (lf 117657945956498) (lf 117657945956498)) (lf 132503030849705) (lf 1035945575462789314) (lf 132506789404873)) (node (node (lf 14832345243) (lf 3457381) (lf 14832345243) (lf 14832345243)) (lf 66524816023577) (lf 15906611405) (lf 13503521126143398363182)) (node (node (lf 10773348927599370608674) (lf 138548666662936) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 139101174472877) (lf 52232641470535) (lf 17249018041))) (node (node (node (lf 5570207763) (lf 3293455) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 140202699612319)) (node (node (lf 119307280507017) (lf 3522881) (lf 119307280507017) (lf 119307280507017)) (lf 417811) (lf 128107132035271) (lf 9150634525732254580904)) (node (node (lf 4228112407) (lf 3342703) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 13893198023) (lf 9372026984762097385646)) (node (node (lf 2751782947) (lf 102266661453876) (lf 2751782947) (lf 2751782947)) (lf 4362592287) (lf 136903762043093) (lf 139104127525053))) (node (node (node (lf 46732801187861) (lf 3244321) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 139653278580836) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 1603340847750594628)) (node (node (lf 50031738740763) (lf 3178833) (lf 50031738740763) (lf 50031738740763)) (lf 103366442524820) (lf 8560262142083443753096) (lf 68727060930637)) (node (node (lf 1297054836638056472) (lf 3449251) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 104466155389082) (lf 131955422773452) (lf 132507057856689)) (node (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (lf 140200686117023) (lf 12765570287955625000986) (lf 17249067199)))) (node (node (node (node (lf 13020446866) (lf 1157563659344281792) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160329) (lf 116561655005256) (lf 128105521160329) (lf 128105521160329)) (lf 106115691323553) (lf 12839352759550854397980)) (node (node (lf 47830433718291) (lf 3211569) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 12027736546106405347394) (lf 13208364209366475784230)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (lf 8120705081) (lf 6241755205) (lf 139104396091565)) (node (node (lf 11476983971) (lf 98966247473176) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 1531274456545656852) (lf 2089191))) (node (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 12550791339) (lf 136353669906516) (lf 12550791339) (lf 12550791339)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 18143619768341) (lf 3440955) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607917) (lf 44535120453701) (lf 136905372803301)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 6376005711) (lf 17114734831)) (node (node (lf 99517413499043) (lf 105564391079976) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 1540282755446358086) (lf 141303956185305))) (node (node (node (lf 5570256915) (lf 3277077) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 55530505150531) (lf 1144036915530023070)) (node (node (lf 119307817394325) (lf 3195205) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834789) (lf 128107132035269) (lf 16040960171)) (node (node (lf 10805829783) (lf 3457393) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051482) (lf 16040714439) (lf 1657386792662171728)) (node (node (lf 6912548903) (lf 117659824472116) (lf 6912548903) (lf 6912548903)) (lf 4228341807) (lf 119311307448473) (lf 139104060407996))) (node (node (node (lf 86321931657363) (lf 3227941) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 139653412798566) (lf 4228243495) (lf 4228243495)) (lf 125908377215173) (lf 130307766132933)) (node (node (lf 87421711769747) (lf 3391829) (lf 87421711769747) (lf 87421711769747)) (lf 4228276263) (lf 1486237360290627659) (lf 13429734148748914294828)) (node (node (lf 106113677893785) (lf 3187075) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 6107603027) (lf 141303419314353)) (node (node (lf 10920724719606218145828) (lf 126456320278586) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1144019871287689390) (lf 122610379350171) (lf 17114718399)))) (node (node (node (node (lf 145140366901257) (lf 3219847) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118005452542083208) (lf 125357748158536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 121510733455517)) (node (node (lf 5838659603) (lf 3424565) (lf 5838659603) (lf 5838659603)) (lf 11215908654132681343016) (lf 118211393167559) (lf 131407143297191)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 13758980293) (lf 1957999)) (node (node (lf 55528088969251) (lf 116558433779736) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 121510330671253) (lf 2039929))) (node (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 1753174) (lf 3020251173) (lf 3020251173)) (lf 5570617411) (lf 69825364418639)) (node (node (lf 10330428900450345598984) (lf 3277117) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1080969475564880044) (lf 1477224663142154308) (lf 136904835899561)) (node (node (lf 1302559) (lf 3178861) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 7449731147) (lf 132507192058063)) (node (node (lf 125905692598437) (lf 119858042454056) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 12617996332616565440534) (lf 2072701))) (node (node (node (lf 84672462880915) (lf 3490073) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992677) (lf 1966192) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 3227975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 128106595131529) (lf 15973843114)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 62127843434569) (lf 132507192107241)) (node (node (lf 10847144907794660253730) (lf 126455917625396) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823216705567) (lf 977398781112287384) (lf 210015244632158))) (node (node (node (lf 117108525670547) (lf 3227943) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 138555109113976) (lf 11879702695) (lf 11879702695)) (lf 1026937276696404162) (lf 129757943210180)) (node (node (lf 120407060603027) (lf 3539285) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973103820838) (lf 13758980291) (lf 16980517101)) (node (node (lf 105563922071704) (lf 3416479) (lf 105563922071704) (lf 105563922071704)) (lf 68723570860085) (lf 5839151171) (lf 9445818464107210014896)) (node (node (lf 97318121824421) (lf 139650460008506) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 122060556427418) (lf 141304359002361)))) (node (node (node (node (lf 13423149193) (lf 3293443) (lf 13423149193) (lf 13423149193)) (node (lf 1342097980676988962) (lf 138551887888456) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 7121298999747529801888) (lf 139103053717661)) (node (node (lf 118207768879251) (lf 3359031) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 127007486173379) (lf 136904835916005)) (node (node (lf 6241624093) (lf 3342691) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 14832771277) (lf 69826572574799)) (node (node (lf 55528894308389) (lf 125354526933016) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 118761551593620) (lf 25233924152))) (node (node (node (lf 1204243) (lf 3162383) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 136353804124246) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 122610245099727)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (lf 3557187619) (lf 114912455614661) (lf 132506789159081)) (node (node (lf 6375612447) (lf 3162479) (lf 6375612447) (lf 6375612447)) (lf 1116998273120764072) (lf 14027448523) (lf 16040911055)) (node (node (lf 1026915284316102818) (lf 131952670539816) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356244527) (lf 14967038103) (lf 208915598639164))) (node (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3162443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447589) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 114912858317001) (lf 132507192074417)) (node (node (lf 95668787273890) (lf 139650057355316) (lf 95668787273890) (lf 95668787273890)) (lf 106115691405487) (lf 52233044189211) (lf 1720444884026638398))) (node (node (node (lf 117110136316053) (lf 3457321) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 47833655337027) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3473751) (lf 120409073901723) (lf 120409073901723)) (lf 1396149972701069334) (lf 14698537163) (lf 15906676941)) (node (node (lf 3422855203) (lf 3359103) (lf 3422855203) (lf 3422855203)) (lf 35738221977629) (lf 1744981) (lf 9445818463007429755056)) (node (node (lf 128104984289447) (lf 119859653066816) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779568160) (lf 1810525) (lf 141304224751857))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31861b487be97b72f6c6264c5f833e2cca62ecbd912c123e647c896098b715b462cc0950b6120ae415890098af23b447cc095105e23e42d84c4f989e0b5a62ac2950ea1314e2b6858898a31c5c3434c4f97b2224a626c56d0b15312e5fb866898932bdc3344c478ff21f2a622c7f90f91231e1ff882d905a231a621c2c305f12a46548892498830bdc0f483fc987f11543334c3d8aee2ada61dc09518730ef417c4c378dbe1f3a61ac1cf0d1520564b88814957b2af401a4c33812a16ca618c243047a100a617c2bb05f130b603082d6970701945c14c2b8b260baa614c31b057a0dac16a483390660092613ca9312c930962b680650b15308e22b8666956f204c55b4c21890e16ba60fc79900ca30764b58b510b15306e1c087be9833019416b4c1788ae199c5a68588982b00d43938847122e25123eec3c30fb9237e4b788de8767110428b847887630ecc01383b096ef200c6098b570e1a2dda609c7cd0f96187c5dd4c118ca61cb45354c0f8f7e25cc606c82f12fe2a825abc3a916ad302e290851d0ced302657d8502980f148c2394c038a4611e25ffcbff0e221c4c6014c0597fe1c3c3868c03959200b4600c3a90f992ffe3e487cb074e2b225fec14f02b61092564c61b15912fee1d282e6973f04b42938b9e97f30c6c3ce4bf795ee1e625fac82517e7258c5414bf183b2085a477c58d11de20944b1879897df2614413879891b7254446d4b4196821e625f6c6df0ced2fae5a3896297d3095c0164be787921f625f2c7bb17c72cf44b94be1930224825efc3c90fb52f7659285ae91fb259c47e4bdb959a16ba5ecc98111f12f5e12b82e897ab0a540fa492796322482414c9270fb220a44c348bb908a250c45d48b592e222d25e9c1b90d661bd433c4ba58a5e2e925b3c32b16cd24464b7891097a30e3c1724bcf86560ac420f48499232208e01a882310912f361bb834e979704042fe4bc985760b625e3c39b0f9d2f16384802c97870e943e64881905a22025e0c7230fad2efe5a78b14977b11bc33b4bbb8e1a2e7a5dcca91112d2ede54888f0976b1c645d9c6530d0d2ec62438baf8ca61a2a5d6c6530e321a225d5c28300792ea623e8686974f2254461482b905625ac3ce4ba58a621f5a5d1c8b3071922564bb889497432d543eb492392ee248a5cfc70f0059215e48d8856973b11ac2cc4b9b913e26044604827904e259242dc96f10b52e660af83f2972f1f6c29e87d8908300d4076884110bb25c442e4b958dc22c4a5c6cb8d11252e4e3ce8b3f0fb52e462d7853b0fad2e3e38f87d6971b20bc4bf87da97170e6c1b04b8985c619f25c3c96912621a225c2c47100592e0e2b6858c97030dc43df487f905221fa5bfc787112626044a94b7d8c7e13fc2fe4b7b88ca16625bcc71300592dde30e87c896eb1e7c3df8b7392c62dc64bb897490f7227c417887a96df0f8c5514b6d904a24b2595cb2b03e121ee43d81f096d70bdc5b4cb2d113d2d9e158842896cb2bd416a4b6386d60d325b0c5010bf92276416889c96bf2d6c4774b5d905e25fc3ec4b5b904a2d664b1879c96af0e9c0164b55967e1e725a9c79f12c625dc44a82d896a320ac47a4b4f8b1a2d36493895111e52d2e47a8b499236226a5a3c97711dd22665708898968b1c645a1c7a116831f6459fc961167b26044bf4b3b8d0e2ce658c8960966f25944b3894c903b20740764b35890a1a1a599c6530cd52cc64098883043d21de4af8876965f0d34455c82f11552cb641789610f3d2cae595887e91bb20ac46e4b2b905225a43cf4b298dfa1f2a593c48b0b5e14f43434b2591fa259c4c24b239086235e4af88d6902f00d440b8840964315d4316848b0b5d205e40b8885043d2bd63cf888995ea225240ec861103a222410f4b1f8ff62c761d287ca96370af41bb82d4963326044954b178a4600b258ac4570cd52c4e3298668962304cc31385190a4e1b6a587c2eb161b0e8c1d0802c95f7146457d40af857625fc4c2882f104e224c46088a305ae0ffc05782f8961719ec33c85250e1600b2584c67b0cf214942394b0784621b72582c72d0db92c0e143803c9603146c2fd4aff930221ea57ec5b1012a267257dc51b0f912be61f583e900792bde4918af592ee258a579c099012e2a62578c99d00ca274a498c95112612bbe41f803495db01642c54aeb832619f2574c13306c12b9e1b0815f0bed2b9608085f695c70f841b04ae19052249a56fc09505f12b7622b858895b7073c17b4ad9933a025403285b10b162b3656688f895af149c36a4ad58fc61f2a569c64715a3191401e4acf80be162a566c82f11d92b2e33e86770d6e06f2557c00703422aba564c61900592b1e1cf8aa8958b1b5c36e825b1587146c0164ac18e8a2afe3a1803c957b210455dc025106b205c41a4ab99026017c55bc811000d2ad628086da9567019c558c007155f0094408896f10652ab64b08aab9302227a554c7050e0600b2553c4ff154b19142fa4aa3871e0d82550c3d30fb12a7e3708a9d87021ef254dc4fb08892a660e981d5152f001c01a881512e2210254ac84100692a4e3dd8a91904e25e2547c7870f36254c4c08960951b110436a4a8b89ca138c28e856695130c3c5034a8795062802542c07f0b3d2a0e187879c950329fc5408313061e06e44d74a8186020b9453fc309061e272253ec1230059) (q (ReplayFast.packedGroup 6 0x93c36e4943849606f248fc2c3077a0c2c0e782f712372e6c1fe4917833a2c4a45fc2bb1b5d0ade13a82b6804b22fc0124007917e001a01ac9170069207e48b881e9073250c41c48219286208240dc943103520664af881890df257c437485192be2142426c95f1099242e4b8890a91c325c4470488592e22212436c97110d9220e4b7888290e725bc43948cb92ce232a483c97712a924164bb8906915b25dc45648479302211a464c981120922c646488b090b3232442c443d923610f2480c91b12011e1e4ae8786923b256c3c348cb92ae1e1a423c9530f0d21164ac87868cbb247c32e483d923a197221ec8cb087900d642380349073211401a4025907a009241bc8370049208641c8024800f2084003481f903e001a40dc81b000d206640c8006815f0c1c05748bb8e3222ea493c653124d36d63ce8a58980b200c6024d078ca6341a6a8c33d1aa1352e19e8d4a9a9f092c6a74db39002354a6d8c32f17a134d61958d349023194c32c865b000e0694408896f10d536be3c182c5034619a215bc249056d36b6099862900560ee26d5c01901bd36a627f85f49b4f13fc36d4da58abe137a6d1c1b50059368637b87ca9b3f2e7c2144d9d89fe1b526cdc5510a861df26ccc7770a8a1dfa6cbc4af0e9d365627f873f0da9364e27f85529b230c1c56f497592ea1e726c7c3d90fb1363600c80e09b171b442fd489792ce225a6c4c1b70cf1361e09084229b0b1bfc36a85170ced25d64ba89629b0705641b04d818aea288a5cfc7cb173e1f326bfc6f90df600b26becaa90f9535ee114835e907f20fc01a4d7989ea1b526bbc4871a4d35d6291867c9ae7091416a4d7184e609c417b4d6f80c20e2416b4d6d823a0b5a6b5c54f0a8e1b5241dc025122e20ea6b4c62f0aea16ba6b3c7810ccd35963bb85210ef9358e0a984269ac30e543e587cd0842108c12a85271abf04b40164d5d8ca628a240ac815000d356e14b8835804a20d444748d192be23426acc26504c60bda6abc05905ad35563c28c58919f25c44674d53872a1f2a6a8c6c10ba61ed26a7c18d0385353600c80d69a9700642e980de9a9302544cb4d47964a31626a2cbe30f7925d64bb89750f79350e0a780aa9a83092c1af4d3f83a6196c34448bb8e361c7401a88bb07b934f6118835e9a77154401e4d3986d2064c16a4d37845e00f269ac1b917a134ce0c581c29a630a2c0e282109a5f0534090817096732ce43cc4d279a4e1a1a64cc75103260a2c108492b993224aa696c4fd088934ae0ae803c9a5315d45124d278f0216ca692c7510f7a2dc44a54d2388da19da5e2c36706be0494562470b8e162f12690c73d1455347e334866d0caa116a497c967125e1a2268ec2c307a60d3a68dc6150f9a34662fb85f504b604941f8cafb00590fbe1f8803707dd345e243879918ba16d268ac3db1a2718e43ed4ce199c224ba688c9b914ae29744f5829507860ff2687c4a30a82153c3bc4d0d8c3e18740164d0b8a5a16ba684c02900560eba683c79b16721a2a682c2e905ca04bc0424d038a42159260bc653182d34061858cff85860ef417b495592aa1e1a67ec457142533ee0d6867899f30a9c39d877c99ef0a0c0ef4add8ade2b7267ac253075d33ce2e3859c99e30f9401e4ced833e33b45f04cef824a17ea41fc96f107d33b644c82d4924f1a1c493866698cb1e1c63285ae927f25bc49f4ceb857a0b525a6c589169a19aa674c6df0f75339e14a8754905f20bc3434a938dc22a4a478c96711e12a4e22b8589152623c2412c74f104a252a492c9671249337e66f898699cb1b844178bb499c7228c17c48a9919222a24b2c3c912c933864b389850fb12cee3298b3a99bf24c43434cdd8776109266dc7170dad336619b841e92cb1f644b2898499af24c447f4b2d965a24aa66acbb518e61f6a613c6e1184d334e5ad8b8099a32fd45c0496592ce2594541497f864a25fa4a8c82b0b5d253e4a8894e97d71e645f58588999f1ac45de4b4983721a8c33d48f591ea2d2416b4ccd87861f62665c3bb168933262438bb2998f1c642438cc597ba1f5a661c6a30ced0bd617a868c99830be457982f69087210c01a4c27984e1e6265fc4870b6532f659d879899772dcc3cc4cb98d3a19da65bc96712ca1e8265ac707188d32ce38b877a99630c843ce4caf8bfe309a656c6e10ccd32ae2ba8c5899531b7c33c4ca786ee1efa5facbf512e932963f686d4905f24ac41789730f75328e0e782fa904b20944ba87ba95ff1e1c0f88aff12a5328638c87d6993f1e6c3708c2696b72d6c4ba4c9d8ca630d264dc97d113a0b5264cc9811291325e3a386d4992b01fc0704c9397c61efa648c7bb17c61f5a647cc270f352bbe38c8bef0fad204e40981d515dd323615d82d498a311f46284c8780b2321a645c07905d5322619f807f0689321e223859e97c3067c589489f97c2227a642c1e90ea1320e36f86669647123459180349903019416c4c7f8ca631f60e7868898f720bc4a982bb0f0d2db60e787870d122db44aa4c7987922f7c63bc2f718eb2614451c967114531ce4c28c7192ce24ba637c19f05aa226458a4c6d86121e7260ecc1d0f3d31ae193879c92ff1e744b0882f12fe2f7a634c9011236229a633c0d50192015a632c8fb12ee2552566c56d090e115c2d78acd0b1123e647c8c63862a1e7247cc56d11f1) (ReplayFast.packedGroup 6 0x1e7437e89631406248c715c19f0cd932de30a87cd0f920d1c4e08d191c56261465b8e031a730ea45ab8afb0a4a17ec69c85a09c57185468c862b1c5539be5398e6714d9388e539871914d9346e13688409a331f3468c87c896db385c30c861b16d933be30a87c90dfa18543e687c904b6346c677812f005a2bec2fd8d3980a63742677c25b0c2a16742d085cd0a4a11d4016844119dd14de4e98e2314b626e429b8a59063e2bd47378a45144e26e473a8a53063e15bc69c4e798cb239de32d8a969a730af43ce8963168e162422386fd165234e433e4e6f93720c7c2ff8e33068e25b44168e6e9ceb0c7c2b782bd033e1e6c4b18b47112a241c73482d90caa195c033805f156e20cc739c6011c0114de3c685369ce322c44c54e6f9c2e1f343e48a0106d21bdc6884e6d8d3e1abc735ca550e32295a734c31f1c9f0af4727458585b21e042c2866a9ccf1c645504e598ae215cc55b4e238a6e396452d89b914a6274c3c68a59063e1e6c4b1889512b6388a732c57d10312e4e1e183251725398e701879a9cc3067c643c923112a19ac64382d89cbf15ec4834e5d839a072454b4e5b86d60b5a72cc83d14b5395e5aa8dcc9cab19ec33b82590379394e60585649ca30a541fe4e4f86e6391e0cd82d4907b1bf441e8c099a1a1f2241ec7130f96095c126867d0dae1b6c234854b181114de29b883d14b629746fc8e4714b21e644b08b3d0fae1c5c37e86d50f921f2c57d8e4a9c8f297451b8df91c8e393637e87c90f9619dc2918e4b8266188a723c6b50d3e1abc7238a251426292c524856d198d392659287d69c8f1ad434f86af0aea295c52a8e41998e285241ec5371bf220f472089dd138629ec723878b14d9391e6e683d3060a073c7214e45998e287a720ca5d1c82274a721cc751bed39066fc83471372387450083c306d60c5c3ed89851316225c4168ceb1a22064c71fc7071c7b1abc33c4e3b852a0c5c1fe4e3986761ed271bc30515b538a61e982f89bff0c0c16b4c4193061f5a41ec53714b6274c32f8df9057a310453c89c51486294418f85750f3a258c4b08895120e2f642d785b1087238a41b58c2905ae064c0ca8041103e20f437e84870cfa11bc5104c419bf231044e08dff1c5531066fc8c41130a209c712ce3314b131063ed83c31c4514de6fc8649068e14dc7128a651376275453382bd1c6e26144c58897114620b470e8a0307860c5c1b58c4119d538de3ed83c31c3a280a712c649068e389429b4e3587ae0f5455e4e33863e1e72712cdf91c49206e035881b109d38c64c28e2f8586232a716c0e9156138ae3ed83c31c3a26ba714ce1d1419389e02485ea9c4b297452d89b913a62e34711ca011c3b385c30f861d16db2aa45ab87ca8a6f14dc1dd8b6d1c3a27aa710c2bb120d38765138a530f1229142b78e1c9c3f211c4b08c6c9c3b26e452c89d3063e0af43ce8963120e194c70dc78f14a9386614a891e9a43194c6904e0f91520bda702c2c3120d2db66fc89eb16da29743ed8985104e3812706c2bd120d38164dc8a591c0a36d25b6cdf916da28cc51489b3144a288c4e68a310fb6067c5c68575057a26144c189fb124a23f446589050ca6195432b8e170bfe179c2f280e91032238c70c85ae96db37e451b8a5313a62db4704c7db14b92db62b68e0d130514de5b687890a6e27aa703c81910bd14de29b89d29313194c32b8e088a6f0af46fc8e0f146628a44d98a2314622e340cf89fb144a15d47038923120a241c32986550cae385c2ff85e70bca039c07488151032238c70c85af120226243ed87d707aa14dc54a4e198a66382427684550a0e19b270bc7c90f9a38561d48aa89c1f383c5294e1390a2210a707ce0f1489384648389829c1f15bc6fc8a5d1c0e383615e89070ca6382e3c58a549c1314cc247800711b1381e4c18dcc9c0311642c44b6d9c021fd438b8e07145e27045318a4d13e6276c2b782bd0f1e29ac3298b6c9c0f380451389eb13a60af470389631bf9381e3fa8e070ade241c52986530e7a2952703ca47146a15b4483878f0ca62922700ca5913d629746fc8e00971b0f0c5c6895a9c0b0c7c4e94e039c060c9418d89aa9c0726bc18f89c89c0337346ffc985104e37f63ce8dfb86260c244d5495b86d6256a6fcca5d148a18bc51b4df785860bda6fac2230db137ce2a1854d09c937c61b883fc9bdf08c45e24ded899a134c3bc4deb81020e8c1734de9812a16d26f3c315062626326f2c329002607d26f1c15302e13786385802d08e219f26efc2311afe1b5a6eecd7f0da9376e01d85491bb31b744a982329baf15342a484449bab05740544dd38a9a12aa6e7cdcd1b9d37460ac81029b9f2f7c4f04dcd87a61f6a64eca67138a32745374dcb8aa21d1c326c0370ca1192632680390c9137263ae87630da9371e185830d1319371613e803c9b7f36fc4f54dc39b82189c2cc4dc18b3e04c42cc496f8c2625ba6dfc7bd06ee274a6dec2b504aa36ee12486d69b7311042328b9a92cf00244b34db7994e1eec37089d497730ddc370897117721ef26d7c653039e241c34585ab05f52e6e36a89530e29260636b89778cfa250e0c6894292e3067c58d496f8bda185c4a9802c92cf01e44afc2e905ce095c0df495d8a0213e42f684750b31256e15e8317033e0b524acc3bd06160ff24abc46912ab140422249538daa))) (q (ReplayFast.packedGroup 6 0x18e431b8e691c66258c4b088ad15563bca61bc62b14b20c7c61b8eff9bf20f4c3c98e9914a930de0568a59063e0af430a85f71df216742d084471962258c4b08923155630dc529846f0bb60f4c17b81cf1cfb1e4c52a4c37863e39f47158369186d17ae15e8895120a0b6c035800301d213b42f54efd82b217ea77dc83910d13be6091805301053bae45688c29d33073c3cd8aad1bed39d630a859d0bee016409182d706d2245655487ce86eb0af41ba434994b629646e68a2713720af429b8915148a18cc31a8e7514a63bac7348e330692258c30085df115a2aec7738a951d321f621a4c56f13720c7c7198963168e22544828589088e1bf433e8193128633ac36d86d709d21c5c2f483490fb124564dc831f144e0af42ee8eeb1cd238cc48a89630bfe248c44a88ad07a61f645cb8d1b06d23bdc529819f05b2017c2c18587120e19b432b86550a262ac268dc2bd05ae0d3c1a6805f028a346a48ac5dd13720c7c51382bd1dd639a47198e9512c625845558ef91402200c52b83d30fb22e5c390891502920be248ac8ad168e113454a883910ba2454076863b06aa15b40c489069df338cc4b188ad112a2d1c18f8e951cd23bac15e83c306d630a43ec8b97069a0d3c0ca826d028a113277bc6fd0f9d0dd61ba8d6c9deb144c55d4ef387a62a846fb8d7106aa071c40b4ef18dfa19f2616c2bd06ea30b2777c34d1ddb087436b4eeb863e1e744448e869cd30c7c73445378a6e274a774c3790f7a08ec1a64ee787ae0f5454a4ee58dda245a771c08b060238a61618e289dc301dc09a4b6b839e2daa746c5150ac914de52e89b9060a26e474682bd0a6e0ddc52283d31dc2224c44e88ab167a25f41a787db0bbe329a770c3d31dba3b8c51382bd06ee33ac72782d712e2064c0ca805914a63b84679ca45057a0ddc1a38dbf194e1b7c28985ff0c1220dc6798df9146e1f6c2ba89851306232c456834f0cf203a434f88190cb22952771ca450c06329c770c973167a1f6c76fc78d1bf13b765228a5916b60ddc15e8ca70f3a258c4b088ad167a0d3c2ef87da9db7296457a8a5916b60ddc7278a591cfa29141ea83d7068e36fc65385130c122aec41d8a95127618cc377871f17413b6609680e09daf28ac38c8a2c9dab13b401288e49d1b3a3452e4ed3828201240764ed184d6087a746ce8d0bba14dc4dc83d3060a210615e83771d962964597897912e6225c4558b3d05ae0d3c3ec87db172e043c0218ca9028a2102597c2bd06ee329c3de8513165e2434089811d069e0b5c44b88ae921b183c410890c9d972d6c1bb82bd194e1ef47658ecf823a3b3657a82d69d97144c307890f1cd20092597c2bd165d3b260be8237043d3b1e27c85648cff11bc33f4ec588de1662761cceb1c9e3b060ca8ab09d7f11a42cc4ebd857a393c16b882100863ac643080ec9cd32bd47344e8d94ba0af429b837707a63ad4758802f0f1a28dc2b686391d1a1f6a75cc78d146d3ac675a89b90bba3ae418282bd06ee32a475887d899530af41bb87210e4a09b452b8a55069a1a9445788b1112e25f467589710f7a064c6548a529d7326e42ee8eb89d1b26144c188cb16e222b465387bd069a182c306818904763a3275cc3051d713aee15e897912e6225c46588ab069e0d340c4821f0042066c076805f05b53ae615e83771d6e2e5c758c9851306225c5b888ad1d0e393c653834f0c163ac442d88329d6f0af41bb8839107e218475b8ca70f7a182c3068833165f393c11d8b2f11253ade15e897912e6225c4558eb1069d3ad64dc82bd06ee296418f8db512c625845b888ad167a1ef41a687d90dbe336e10e8cda9d67019c16d4eb1857a3a1c16b805f01d92b3e2b98ace9d5f24c44224b918c6e2e42756c53b0b5d2f7631b8bdd17813aae18f82bd06ee258c5b88895115a329c3de8e6919d63a1c16b8513032a017c419885b110603b410f8352889b20fc2268a948a6f14dc4e94d398c2a1f243e68d391a313a5e4ec871913ad38fe3e687cb0e262b2265bc08b1885231e02082f8889b20cc22688149137195c32a88148a6f14dc1a38a5d14b626e444d8a270c2a33bc68c8a590c560c7c5aa8cb6913729744dc85dd068e2db450083c306d60c5c463810d12b633ac529819311361f644c5882d1c7e344244dce6d10c71bf433c410d862e0dac1e182bd1126226c44a88ab167a2d44461834f069a1f643ed83ff07fa0514136853d021a0a3c41f8a951046218c419885d1232059c076863b00ca15e4626850f0b19231e4dc8b6d14020c5c52c8b55137229745b68a0114b20f0c18b836b1cfa294c1a387d90fb636d4463896d0e0e20b468848c78a7a0dac3ce8e9712da04fc4634ea98ae215cc40a4e43839e390c3ec4ea7831e08ca752c25715913a8e2b68a429d4323d46264e9f81c617da74ec4570b121e0458a4e9b84ce09c40f74e978bba3a5a219c433120d3a6613683549d2f1e744b188951d0e22b415e87cb0f920da42ff834f069a346c74ac57300be3072226c571089a1622709c2f91ae2384c04d4e9388ae19b2748cb3d1b9d3a3e38c8a049d1b2cc44194e8b844e1b5a744c56d0b613a1e15e83751d0b019c16b4e83981a2582740c6f51cf539fe380867c9cf71a7433c4cb7996e0d1c3ed83c31c3a39ea73ec19f15ea33aa73dc6150f9a1f2412d86df14120ebc09785a1088e) (q (ReplayFast.packedGroup 6 0x1946278c589f07038406e814f02e53e0637b86d49d6b138c75a84e69eff241c47d8c589efb115c0cf8b4c9ef711642288ab09ef3211c4b94f778a9217ea7bac7010dfe00b27b9c1cf0cb20bec04b88189ee30cd466bc07f05cd21662d98cd70d150fee0e78095090e004c61988ff120621fc42c88a903e602dc1fd82fc9edf12242458a969edb0eac1d6802c962f1f2c3e483ab075a2c5a7b5c7cb0f9219e40998be89ed31f2c3e687051a193d9e037800e9ecb03e42fd4f63887e12aa7b0c90711413d7e50683bd13ed3d761b0824d06cd3d6e50689c51d670dc470c4d978e9e2cdc3cd4ce5837219e2474c55b1d6623a2642c38502ca100a557c7bd0f760e141c1850b1e39261e4928897129b19a44a5c78305a925260dc892b8e021bfc17282e9025e00b2467c199155d22e61c386ed0f7912be32b82bf120d0bbe37086530e3225243ec892b05de1a1c4938ce5125a31c4287892316e2253458987bd0ea2047c121883b07f2224445c829717c20f4c1c542ef8e3225243ec87d70ca61b842578539130e25344a5892518e22dc45898667175a1eec21688cf11aa12342d382ee919f143c0bd88cf102a116c2b982ef85de232a4c3c71912921f5c29c84af0fb224ac0a586530dc21d3c41f88e7130e199c570897b0f76142c2ad49878a7214242ad49498e32194c37089851306261c4928c7116e2253c5898667175a32143dd87bd0ea2090c0bd850f04c6047c55d883b111e21c414b8a9d034512be38c86530dc212bc3eb8985130e24944a78d970ccd12be25787190ca61b844a6894b129224945b88b3d1626199c3dd87bd0fb2090c22a811f12563d6655d8f52895f1c6432986e10e9e1d442ac84af0cce24845708b3d12f61f643dd87bd12563d4c08f823f157524ae38c86e104de09945d6892b0ea13d5e555884705f20bdc32c808d01222a627aac32d17a102960aa80a49ea714e47a8c14b15293d3e17c826f05f511fe2bb847f0b653d3602d82c105ad3d2e2ce859f02662e127a4c6b91e8f00642714f4588d62cba7a1c633178132e62388cb89e8315bc2f34f3f80a2020a79ec2af0ef522260328cb111120b5a662c71f09063312247c48f0b653cee0c081a49e7315b441585b096bb2d744b94f378dc21d3a79ac5131dff20ec77f4f338c0e182471a4f31916225f2797cb5112393cb614683fc9093130421f84748c77212431d4f2b98e223f478b4b4b96961632794c487141d3c9e1ea8f258e421f625bcc71116f13c8e22984b69e43226c4834f1f9062005a78ec55b004a23aa55ccab910653c6e22c86e31c553a463cd8e9112c13c664ad8a469aeb35d44e94f17890e3c5634387810b5d3c4e1bd87be9e230de4787c6e90f7932165d686e1190a2c4a786c2450f793c2e1bc87bc9e1307cc0f8823d05353c0e1e98b449df7073c6fb4ebd8cb607243444ebb8b323ade220851708e93ace4678abb033a347a734c5f71c9f3be42d04e3d890e12da6bac10d14b934466ba867d0cf21d743588a8d08e533ce2b78588995311fc7814b8d88de2cbe2e285989083194c53745eb8b92167229bc26503e50d2630a859c84db1954468845a832b17142ce410d857a14dc1a489b904da296c1bb85eb100a28041e18317032a289c42087db172e1f646548eb7021a25e44b9897d112e22ac4168e87069e0ffc0a288c39df6059a086c31706ee329c3de86030dbe04344ad8b1b14a6064c71e4841862e0ddc15e89851306262c44b8b71115a20b47438ca7069e0ffc301860b02723af20cac317078615fc420857f062e0f0c1bb82bd0fb62e344c2898314a6225c5b882d71636393c5978059032606542ee8cf28bd714dc1a4826d14b60ddc4dc82bd14ae0f4c2f58a271a221f6c5cb87d91cd225cc455834f028a230c7594e698e2e0ddc3de86df0dc2294c36b8e6d1cd13ade1bb82bd063a3064449889d115625f41a78ca7028a180c75b4d11944e0ddc15e89851306225c5b888ad194e1ef41a7834d1dd2180c305860d0dbe1b8410e8a45104220ec529886111162ad436d84f91e0e064c16d805f0b0603b4465802f0313062410f45eb860a17ac2bf88419082230e2ee8ede902f225c16b45eb8afe0ddc15e87db130a260c44b8b71115a329c3de8ee9069e0d3436f86e70dc2044c486883710760094529883301d21784426888b11ca232c0c4821f156e00cc32c8a550d3e19e40c98b1b063a17aa136c9b9057a0d1c40087ff14020f0c1b583171a22231446188c1112e22b459e8e4f19d60d3c1a687db172e1f640ca814504da205a759c2bd12e622ac1a6826d069e25e444b803510722a5444588611d7615cc75480ed032a3aca783c6790cfa1ad42394c19863a306266fc723090a337c5e04f0588de167a781c5770b5d3c0614886e90ea13bfe49d86ee9dfb15b42d74edd8daa1f0c2fa4e3b86d638ea76dc65311953b2e1e187da9d6b15042b34eab9dfa17d21a4c34914b1389637a86769b6b093436b4349869226e418f8ecb0bba38945138db51d6a0f5c1ea8eaa9d973b6c76e4e258afe0c7c2ee8eca86930d244c288271c4a26e2779c67d1ceb250c36d4e69928619e209dc13b05f138ce34e87070cf130de1e98ade86930d2452d89b914b20c7c6e68c371dfe267431589b9063e296c15e8e330b922bd473a4e338c56296c30a85f701c626e418f82bd146e) (ReplayFast.packedGroup 6 0x31b2892c5cf0b39448e11886d6a2430da47d4511f80fe0baa6b3cb471246359a621c3bd1885447619885cf00fe3632132c3ff0806099414c511b8ff62f0a88cc00d08f1445e15d82faa22b224c5558df6a2270e0c3de51118cae05ec3344947928e1caa887c7250fb209bc8804cbb99761efa886c9632217194c884c9230ccd21ee43d82fa9b230aec6c851078016020a6b3cd670b11441664987d8a20708fc14c4e9d83263a72880c6530d1143fe0c581bea1fb0c943cd50fb8dca20ca87cc3c90ca6073c670868899370c2c0cf82bb0702326c54e492f839e24ba699c21b1a66086287bc6f70f9143d636f8aeaa1e704641ff50f19e562612877c5750c5e3082876c6090c0e2aea6dcc4691b7143ae0048102a1d31f6c873c1470b6143962b68beaa1c70e14870c60d0f7d437e30584530b1143760718360a1b70c3c17e5059851a416286cc6e905261d4286bca990d15435633b867d04121b22869cf9f08b943463908d8ea19f419c1ff50cd9046246431e50cb87061ba44ba50c9812618e42d84ead8a7a3ab25c8cbd9167a2e42863c1b305d543161e587250fb12f56009832317a92fb64c2898311e22dc45f68588976f2edc80050c38c0633ca853d0a712c543061b887bca17f0e0c1fe50bd8a5e14f43a750bb87922b7a85cc5010be942de22b90b2a16b09041fe50b38f322bdc33550b182020d92857c37705ad38862ba8e20a15b079410850ab80e6176a854c56f17d5428637090a0a14f2dc4852c6030f75428e08085faa143199c570897b0f7538462ba8e11203d427e2ff8c1c97e722545f9509d888e19da5f6c44717da1eea84dc0df01c20144055509980fe167284bc4e51ec6139a84ac4ab08861b52849c6ff08ce1b542a78444a1230ac43bb508f87360d7a775c131180e002c0424959877a0b0c4ac8eeb0699423611886daa10b0ba4172812f2109422e1729089872e0e64016508785d20b9433c867b025e1494842c25b0059251e4118946a10708bc3a286d6a10308bc1af82870dad3c961328f24a0ff1eec3df86e706f620ca83ec36106ce04cc126802c9e2b2c645ec8f14a0f7006c27050798a4e04cc0164e658af6399283bc39d0f9541d63e687c9073e2eea839c56f151d41c655483ad0f9941be2d0867505d530fe3758c3ea0d72014835842320db05ac016506b900a0abc210506990060ac43bf50678fb22e5c80a826715294196331894a9eef3ddc2fb4fcf85763f3a831c2bb06060bda830c12f0105417e82e82f705f2073c04a89a09c3326ac4eb89d9139238644e3505d94763bec4f3505b89a6301a82cc2931579415e099812706c541562928474a0a718bc3eb50518b9e020a827c5170a0541360928102a0972fbc3ed50498262188c2cb859309bd411e1258232a08b092c175504388ae2faa820c129084940fe0968170a07b049c082503b86120aec5b24f518a5e3d4281cc2e705d60ccc0df50358306075a467c45908a2233a277c72d0d3510f6593848909de10f20cbc653206a065c81b9038922f16cc29c85b0832f2c4c48b8196a073397454a81ef04822aea81bc1cd1d361a2281ac19d032f065c55842bf83320afc16c5033812a02d2818c065169540be35e87b4969f1d047d14b4b88ae2d3c5a542dd86fa068416e502d86d60af4676502b8c6a1f6a814c423083e1dbc40350258aea40925a5c19f16961e0c58a50278896195433550258c5e16c2811c831002940861e68abca03f18bc3ed501d8a9e1fd280dc56d120d40662fa90178aa21b5280ac13d027e1f6a809c2c1120d40462ff87baa01f09bc8074185830a05ec16a500f84c60ff2806c2c7201715cc4834fbd9f7a0baa804c0411561401e4c2809511460bf2802c39b05d5400e30187bea00315bc301858a9c8f0df47234fff86fa0b547fec23d07f93fee2e4859e9ff321bc0d24ff78a721a1a707c1cf1c1d3fd611786dc9fe70a1c1f94ff1845e0fa41b341e983d23fb27f7c62f18f13fb61c083fc9fd70aec18183c701320be2760c19b1d813a161bf8e84890718dc24185ae9fd3114440c4fe78fb62e5c31d4fe587922d12612cbf5183523d603288f51849315e2b78c250c5e315a7f1c8050d761ed27f0cea915293f7e1ed82f902921f6a7eec6eb1c563f6e28787ba9fb3010c0754f0f870e3c3a7ebc3db01220be27eac4550a1612da62ecc5d0b653f4e30a85a0916f0e3441088b69fa3121c7e7c65318c93f3630587ba9f97071c10f4fc985d210141754fc791520bea7e2c575151d3f0e41088b707153f0632385f49f7f211c4b04fbd86d225d25c3c1cf06262e1c3cd4fbb872a0d7a7dcc38f06bd3ede13d82b491130c844444fb58e3e18dc3ef4fb38802045c1fe4fb18a12142c62941159f5e0ffc08c811518993ebe08f811b18993eb61468d710ea1331631b8cc49f570ddc4ba4fa999761ef27d3c1a106fa0b527d2c3d91ae21f627d1c22f0dad3e861e482f69f3f2dc43dd8661968e241c33085889f3b067c624cc490f353e6e0af815906c53e66158821a9f2f396443581a29967194c0e78df711422294491887f11b624c433381f3097a1a2436f828b0aaa32ca7cac6550cae2ada5a5c19f08ae2c5416c878116953e4e14a81ee9f230a547c7c1cf03dd3e3601c84a49f171c646924f898caa195c5584f87852a25627c2c487123a24046194c4f8ada)))) (q (q (ReplayFast.packedGroup 6 0x237448e529f833e0c5c0f84b2d965a440294ec3cf07a22a5294dc1b906560bb294cc6e118954a5e15886a904314a561d5870f0f954a4e2d080591d994a4630a86fd0f914a3e3bd877504ea092435982b2a51b314c2c4856f14694a2e22f84e10a2a1112944c02d161a491a8c9c1ab23254a1e18d8b5b153d4a162918b0ca5071acc8f952818b9249ec03f859d0a4634347b6927f836a0bb293ec5c9213149ee03f8ffa9c5b03947164e51864a394293cc3b309c149de3fc9232a4eb009449e86f29e633cc41a7527381fe00f2938c5c5238949be3e683a916f149b64488264a4d7167c6e08082a4d30a9410852678a021b52932c4a1001d498e13c877aa4c313a42f24b038aa2057c581525f8e82497639f803ca4b71cdc39c803ca4b321bc41b52578a02475a74fcb81069e17fc74f525582620212929c32900262caa928c2510569493e0d982e8a49b06ec842867c90d7125c2e1423782f609a411b886aa49709dc15a52498a4e20049248425084204b419d802d049e34bc1b152498a4e0954016905704ea1bdc15a4d5f8672108421182ab1abd3c8e7d88f2298bb15b462e8798a48f01ec17352458c0617a2921c76f0ec609727f6c5f70bea03e477ac4f9005921ae0eb886b034906161e486830cb20612120c381118a25e44c28fed07fe2a7460d824120ce046477a52419146232c32c8cc0974f0ff45d382d4a47f0e746bd523d862a0c3c4c95233982648cc804c7cb0f9218747b6418587020c0c15d87d9130a260c4c5889711462dc441682f705f2306c54e8fff05ae061408e8513201148ee0d6867aa473145c36d523783560b9291ac7cd0f9248ce3868f6c96ff256c3298b7ea463200470e50ed836619f2799c96312c22dc459e8f2721da3ccc38f86330fad3cce1eb8f111e6620fc83f50ed92c22cf4793896316e23c443ed8b970c6a20fc54a90ed20fd2cc61de8b30a45f08b401e522d8ff63872915c31b15eb2bd4614522986ca055c082522787260e4401652258f9e488e1cf9221873a00b290fc7cd0f920e7c5bc521d8462003a90dc2e519120baa90cc7d9172e305285ac24721693ff61218ffca42f0c2c16281c71f4148564c188ad1a39484e082802d02ae0e74112835ea4230c041748dfaa41f1cc4906c7330079482e0399124a413091c7e1503d86ca0d7c0ab903ca40f15b4547520583422c4c12382d4a4071a9c39b84990d354806527901f14f547fe37b86d8a3fb185c309802ca3f704ac66b51f984ae070a8fbc3191e9947d612c82eaa3e706e4672867b0a4a42128f8ca750792281a8f7cb19155630d43c182faa3db073c52a4b31861e2cc43cd51eb96aa407a8f4c25723cf04cc1da51e584b6096417651e380f6478619682e6a3bf2a0c1de8b309b072aa436b4359873e0e741ac802d159213e42fc4ba382be360a1fcc305039e194c0cf866b124224a458c8aab11022274880868b05ee0bec81b81ef05aa0b6429d8147047e0fe408d883f17454776005800908f200ac0e151db98e644028ecc6130bf5475e36d86d5050208ca8eac7ef0da9474e1de830f1981474613f8232a39f186430d91cd9eda35f2838d0710f91472e09882e6a39320045b651c78e0e348c7b551c588de3b1433b867b1b82149c8e1c259005940be19c8805205d47062a384430a0546fe07985f6a2f305548bc51bd8ca6308a8ddc457096d458607c836490e71afc8b0486b90e621aa8dcc38305260ff28dbc55908aa12da598c96d105a25845558963115a2dc41b882c3170243047888df7069e0d3428981131066403c0c18b30a36b00642ec4fd98bd217940a28fd8a36701dc02b51b1843a09728d7c1c5220146b61f38cf0a357056c02b51a98dbe15543ba51a7867a36328d2c53f1d19468e4c18aa0a34302544c7519f87a60b0c17f519d813a003a8cdc7bb17c62f7a8ccc2ef13b1465e12482b2809b013407551958dbe305a8c9c1db042d4646483918f93061f828c6c25706bd462e5f18eca924f121c49351898ada305a8c3c2c3138d30e61818c389ef33de43dd518593da067c4d651839392271c1b88e18a303056c1f6517f8bfa17d40938102a2fb009c314517b93e21b844f6517980aa040a8bbc6530ccd45d651386031489132626184c90a5145ce8b785fd0bea049c8b8c51f0c5145be29f85150acd45b61d985fd0bea049c2918628a2d705cc0ba8129003203728b4c12f0771459e255916589c6139428e8478a2c7006410d5161803208628afc28500794576370872f147942ee0f3915a821b0b340864c4f861a42ea312c2bb189d188631080290c49456e3e98d7487f70c2c1fd4d118dea3442086c7d30219424e27890929f3b0c7c7ce4c4f860e313a816c3172059391e18b8e4699731c2465c4989887626226edc5511bb545663c48a5c831308ec0c44ea784fa3a9a823c18d208d029602a80a4a2af01cc02b5155872a1f328a9c62b1b99454623785a0a29f0f4c6fb514d801206cc6824c8d860632328a5c71717cd45265a38c52a28f0c2416b514580b60b628a1c679032640ea8a0c009010544fe032830705ad44f61838c80a27701fc89cc33105d144de1bb87bca26b06e4899c32b05c944c61e49062a25f062c0ef512d9f8e24d271cc8051c712266182819f1c562264675512b831a06fa5d4cba909bd44a6020806aa24f0ddc3de8979104e) (q (ReplayFast.packedGroup 6 0x129639786d685732c0c82d833f1806301c26086a10d620ae42524fc9a5d208a436b86db09fe1d1a3f9d08d001d1296974938d094a13fc36d835d0bf9129697487950b86056c01e435995920e7471f42b99606300c60386b10d7219cc19f852307d20f8c15c87f3094a2b241ac8ad184520972252c3eb07d218a407c9388867f2c0c2918ad10ce64ba419f9345094a1adc783859707de3f249bb5345801a4d1496044a5867e4ba4252815f07e94e362f686d50aa21d1a82dc59120b5129619f8ad125d219cc58185ff07764e3423785970b2218548fe83ef269a0fd40ad81511f924ddc35186b3055612943a388070b861b5c9c7824d08520cdc95c8b7127222614413879926e229da9c8d39125e227da9c8cca714b54e3e4ef930313b54e36603905b09821a841fa815b270b170c3ca433f96061fcc3c4833ea6eb460c4ee47f38bda1fcc36a537193e6329c4ed5361970227ea19fcb0325821e4456892e90bfe4d8423785970b2218548fe93710f1e0cfc8c091d509fe46b28c0c3bb07da46049ba815101b2083c06d433fa5d22c0c2ff83bb0d92007c39786d50dae13fc12493130ef61ff49ba833f230203729b8cb0325824d848fe859715a211bc291878f270a1b249bd9370a70b2b44339872f0dae093417553618f222b443398b030a46301c82d84d70d421ae4358938525d2148c2ff936107ce4b9c314938b824e4e262fe938389fe00f29b0c3bb088e0cfc1f6918102a2037c9b48efb118a4d844f289b3145a27ec71d89cca6c34da477d88c514ae4e0c6fe89f326c227029c3c31316d54e163f3937d239e18a2960c00b0a024b025ffc80117fd4e0e4b18961168e2aac629905ca7034df4314534b91e2209c9a5537f94624394520537d826204cc175534d80724d329bdcb0d253538f650a8e3d14a94de66ba936f93ca4b445f55361941238ec4ed53478322003a97ac9e5146604344e652e78ff62ffa5afcb5f18a52b4658192f50bda4b9c0af83f502be2b4297ad36116064bd49a3859708c24dbc9bc91fd26c600e401b815b02ae4dec9b5535394c629ac3299352a6f73a2c34887469b4f089c6d3803ca6f31aec3538794a6ef35d44f5536f96064bd49a384610b2e133c291884926ee0f9c1f28abf957e4dba9bbd1fd26e31fbc9b8537594b627ac9b987bf26b62dc495c89daa6e70ddc1b889c8a6e33a2c8ea92e90be246049b5536f9b2600f2850c65321414db63fe8f3ca6d7015c00753699c06371c50452ed9df625e452a93690f364bb44b08aab15be417274cc9f514da29dc74c89c2a6d327cc5c08a08a6cf27b45c08a029df7228c413879b13e6270477d8a6aa5eb148c97a53618f222c0c9b0815f0bda4d9697383f4a6c32c0c291884926c2134c2e1815b26c74ba41fa53618a4611ec75b86170b224d729afcb0d05cd498e1439262a5eb3adc97a8474a6bb170c8bc85fca6b71e649acc96326af2dc49aac7bf14b54d4e5318a77214229c29a6c03b07e94d2e3cc8a2f18a628fa9a3cc0307664bd600592c18bfa049c0ab810296074b049a38b0325d24bd423492fd26964ce400752f596064ba49a392c125ea057c99c934d26a3118c007534da5ea057c974933126994d3e38c8b40a69342241754b03a6924bf49a392f525d24ce49608b0308c2003a581ceb716054d2e572800ea6832b949a05349a68e4b041d992e521464d249a5934d9a761b529a5c287151a003a9a4c5f906ba1b6a9a3d2e925824bd49a2c15f1bb600f29a1c15f00794bd697492f51b5336a401e533ba6624cec2395341a172003a99fcaa700794cf62fa85f71d6e4c2496d530594c629e453b930514d54cee01591d6a67300f42a490a2a66f29e499ad31d0f354cce5868c8a818f031c10853318a2e1104239532f93e629e408689daa0bb41744da532d93e6276c15e834ea6570974016532980ea015a993d2d113ce31644c85325857a0dac1a753239aea27da990d185138d4c7e63a87e0a63b0c244ef531b80f2003a251c43f09454c664b4897b0f3243045045317a6261dec3d78808a62b0cc41735313899e14742b2531183820972987ca7f06062822986c30f13f54c2e401877aa613014c970530791621e1a982c2ef14e14c0e5f792f0a60300a401583b4a5ff06bc12e52fd82be4bd297dc29514054be6141822b03214bde91e879aa5834b04974803d02be4ba401e92f582ae17da979cd751bfa27ca978ce6b0fb14bbe38c8a54a5db2dac4c652eb93e627944448990a5d30a1c13f86d696072c0c36a52e7850e1b52972c15f02ae17e2971d2df1aea27dc4f689ef05de27c2970c12302054b0601c92c100762a9c1fa52df9aea27d296ec1ab03214b6e269859c979b0af45e652d981ba037c0948086a5af28b42b68a3ca5ab47b44dc52d396ae1f3a968c9e70ada2792205c40d08161dea967c32d19ad4b364c2882725971e6452c52c9856620243bd52c7866648da962c33305c90fe615d83f8a587078c0c852c189fe423295fc7cf0f920e5440652bd85ca0bac1988084a577145c84652b99142258c3cc89a51b2228fa95bca9d14014ad61cf802ca567147423952b18a1624327abc0f9025e0d9273ccf57108e0f6473c52af848e2af2956c64300794aae01692a989f23772953c6d70df235fc952d08922c14a8e0aa805501554a86536860314912376243856d096e) (ReplayFast.packedGroup 6 0xdc3a34abf86a21b2c82286c322da11ac26784c109ae111c3c893190bfe165c8fe935327ce2afc09b93ed0e2e4d649f78a65148229b44ee865318da0c248598969165a064c0cc8931038a07543438f6f007e003c1138190a7df4d4c9f5c79912c62dc49f55359836a0bac1748b0f06d20cc49ac92f6a7db4d4c36b8e8b049a092c12481e505d60844180879b12c62dc452d93eba7d236dc61389eca7d327c465389d8a7cf1d149f2c2230dad4f8e07e800ea7931b8489b53198bee17d4365904506a21b0c269916d08d6135c15c859d267a4ee453e8053029a055438b86d3001e06a43f18191038a080c0ff80df084e09741b493c913e6298c53b8a6b14e24404370893126314f2691e93c914ca2cb453653c992ea45ec9e48a61279b2cc450153c9965a1b8453450458d5a36549e38eb708ea4e9436a91d90e82056401e46cb86a2111c36293c70d96165c8fe878f0d8a4f2434886d7049a4112365c3510d961b1426993c708d6111c3c793c90b3a01e40408691275d4f2697992df1aea258c8bd89ed2642248c33653c79b2a300c23c83b300561b6c755922f23ad4efe5489136a70b06d4172533385de281a738c2e704120baa424cbef1b990d46424939d188a4ccc6d386bf0a2e11dc9d285fb1d561f3c5bb862b01c60da490786d9043a4e144f583d31b9a39c41a8538593ee29e4506879905860ef44b188ad06954cce9b48849273a311487b87cf0eba4f3423593179eda4dda976c3c913c1212615c844725da4c5c9df852320b6300c8fe884908ea369c15786a727922c349e393330eba10945fe815327094cce9e48e8b001e4ccc9f0c24b0dad4f1e2918b0d180647f415782b9278e1d742128421065a40fa9e3cc0323fa3a2c9e384ff27861b5a9e3cdf51bb14efe98b92ed088e4f1c75584f907663adc6d384d30d4e4efc3af86d32792167497fc08100f22c3401692ff001d4efe9e38eab1d6e1a9c26984f91b4e0ecc97684470b3a4efc9e4cd7513e627b44d69321138e27bc18f93c8a78f4f1c6d386bf005200ac28b93a527bf17ec6e8800923ad4f766e689eaa7b727dc53d89df27a30ddc1a953cb80a2003a9e2c59d26da13fc9e29383a45e1b5a98bd2ed088e4c5c2918c030b2e47f423a8da7099e1a9c9c1803727a24f6c2f886d327964f74007805712be02741a253dd835e4b0a9edd3d7001e03f42fe93d982ba015a9ebc2270db54f464048dbb0ef54e0e404920f0ef609241519382a62f4bb49e88da70d7e00a4015851708ee4e942fd936d1d563744004920f0db208cc2ce803b054e4c5a9eac0f301fa4eba9e8d2ed26d21a9c26084d3278e3aac1d9859d27a24f4e3218794a7a317dc091917927094f1e90793c6a79f073c59653c7a6d2134c9e6846b0b3a4db427f93c6a79b0ecc36a53cb9aea27cc4f6932113de380c9e4c79b15ee2cca9e3c6d7245e4f169e093c3844600f29e0d3b100594efe0408079275f4edc016536d8bea4eac2fd53699d6e1b1c39686d4a5db1cbc9d78523180647f423a84cf26da4ebc291884908ea133c6c9878f0e5e300c8fe8da727264bb432385ed1bea00f2976c523109211d42678d9305721e3c3c8872f180647f47458da70b2e17fc22387f51b921b5c2f88223049609341759187007a003c02b808b013a4efc9b492ed13e64ef61de8a08a75f1cbc15c8aa7275e133c9de87fd0fea1dec32382a900794efe8c38dfb1bfa258c4b08923112a2aac9df89ed26422ccc4f753bf85f20ef450189af12e227229ded3af0d7e133c269872f0daa1b5c27c83b30b3a4ee43f293bb8ef609d48cb53b98bee29f402993b79d16003a9dad31b0b394ece98482eaa76301dc00753af8e5e3adc36a53ad948229b46108a1ea30f0aec8c353ab82b24c229d4c3d313e9350e07089671a8603729d3c2c307a634745508fdf1dd22e5c1bd8d7115794e9675b84752747148c2fa53a193ea0f0c505539f833e27729cec61518054e6e154877aa72727d453b89c314160c4c1de8e98867f0ef450142b9867e34ec15c4b03865e0b9a15cc2b9067e2c0c2919399272619cc34f8f0723fa1e247e453939606148c15c9399067e212423c847523fa133c35593931f912f2e5e5800ea7331abc35d847485730cfc69d82b8a72b17f409386289a77110436d92e9151a0d742fe815f1a754e4618489d49f1b08a436d4ad18aa600f215cc33f1606148c15c91fd27222b446d38f8d0d463f227c6cb0305724e442918ad11b4e0cfc23a86ad1f9247f2656ca6714ea32b453d4da78d661afc23a4ad195a22c0c15c91fd067e3e342378da70d913e36581833f057247f456886c51b4f08a434886d695a32c0c15c91fd067e369c3398f8d07220abc5684f8d96060ae430a8da70d3a11bc9c8905b10124e543ca93991f1a0fca9cac03b2626498a6d3cb03057247f42cb833f0a464e6c1ef83e107220abc9ca82291b4e4c42052c0a50b854e6e581852308ea1a9c267884927220ae430a905b1012498c3ca939987e6056c0af85c2a72b4d2412581af271d4e4658182b9067e148c1f483eb272a11bc9cc86a30d6615ac3c884a727214e6615c939508de4e643c786c8a7332c0c15c833f268a47f29cbca4113ba36444d3539596060cfc291884908ea133c9c9c3eb07d24e4601e8d938c8a1d0c6c9538f86ca4e26080800ea7074e0c36c53458452))) (q (ReplayFast.packedGroup 6 0xf414085f300ae508c016941b00de04a41a19028a847088c150825ca6070d4406393030f294c6601c803726321d1ca0fcdbd084a054c2fb53db818e0d4435c93932846505a981c46d2862130426986730bee170c02a9428a02f13fc80b521594ba507c9814e8f9d1e281a758d31926110ede0638351284a0edc35086a31b2a3ac4238942a9d634cc4755940a876f509406383510ce650b4364884108e2485452c862b161a0da42ee879912c625845b888ad167a0edc2ce94330dae0874126802d021650ec9ff931d230e27dc53a8a7b13be4f6c75880431d9950eea1e9187174250ec4fb8a7514f64f6c0218eb0a86718ac38b8dcb0aa250c42e4874722be00741528211060250ca1dbd18706d2016409783b7049a1b5c38b943b287b1f5c98e543b97423b344ef5215961a0da42fa85f709fe038c98c8125261200f41db859d054a09343ca86d70b921c5c8af801d04220c0490a91870f32258c4b08b71115a2cf4555943b13ea29ec9d4834ea8771ef43df851314ba4e9e9d389eaa8732e845378a431442121c78a4841a66211cc99d86d50db60a040148009108200e43a3542da84a031ca168350a84b031c1b483510ce64c041d894250d421a8c23986910dae0874126802d0102049417485f7060218aca1c89f3138229c45048959852a2562a1cc7a112c22cf452d8dcf286b27dca1b8a74a84b4c0406383510ce6509423983b126020da43ca9431286a01e4174859d060216e42fb80e3024a0ed412686d70e2e50e490ac9f314f2485455054398f32258459e941126a550de5988a0ca86b41347bb9428a84b031c1a886b9284950ce5d08a5ca86300e498c86430bed50be6e585f4a85b1ae4236942b961a4ddaa14d427245e003aa13c6d722be4d1aa12ca59284729743cc8a0112c22cf4a1192f1064a0f0c4d654238f42258459e92f1283f28041e189ea818f031c3e487e5283d50861a6814301d9507e06387cf0f9217dc2fa81250a2e00b412687e31b05504e00e834104213f0651d8c5913410d2e4b188ad13d628041de82c306953b465138a3713a62e0c4ce4dc586a63b441a741ff81e600b2063c2b9018e191c1a88dc50f1e00dc3398fc10bee145c079814d01fa4f54016800f0da61f8c0c892c3040607fc35c842704ba11cc1d882e900fe296452d923d28214fae4e9837713d537163238fc10bee145c39793d498cf00f407b86cba7ce00b226bc38113c1083639787f4818f0d4426b846f08e219cc15c8aa728261e3c3c88ca50d92319c106803d0e8a4f9c36582a50dae00b42ce8dc501ee031a106c2b906a219cc26b846f28261e44652878f0d92319c55380ab041a17dc3f693de841b4c24081859d024a048410685da98cf2a9c40793eb007a1d149f386cb0dae1fd4753859d056e17cc063c5db18ce031c02b4eb19e221ef43df8353069a144c1e888211d61504e26b8aa726260d44339872f27061b5ca0985f70fca1dec94782af055208caa09c72f270650649f88de09b0f04946c3420d866e035c106841ea81f121c61a540793ce27f41de905ca42328ac5118c21141d135e1a8867305721e443c78aa7280e502c26984d70d7211b4652940f0c561f943f685f327061b5c007803d27ce09d401692112836461c82080571baa05bc84d830128262962820c12f2081504e3cc8961155618ac0459413283b28ac65189b2a8271e644b08bd92825506e03a8b0ea81f2a9ca05846d0bee503c3f193f5a7064fd4a0cc0f7001d48469c99211282f27cc4e08a6b14e23acc50452118f3225845ec9211282b2a04a08ca5713d6477c5005211825e015c908808b2822504e7448a36a82328b44fd91df13c9503e55382b90fea50363a2803c994b32942fa540ba6625026140803ca80f1ac43979383267550162108425066e34ba975d2eb138d4ee645188aea5f749640d151a191de04745f54fbf9f7e1e62267d2fb13750d46267939d06a2468475584f90f9e2d5c3e4880d099e4e748d08eab07663adc26983490f9213e432387e32771500e0ea9401812e3dba9acc96125ed4c165218a3318b626a28d0c4cf273a0d4415c93050d86134c9ac87cf08d60d243e4933d06d24b4c7b68059261204bc40683af1eee19043f48253049a4e0c8c391a113e6276c0078a09261e482c1de82d7112a4ae28d0c00f241600f491e82890f4207144b18961112a2aac91e82d705f646844e75359a73a0ecc9ac85f4a78f0ef44fd5305899e4e746ca93c7267a1e4c3c78650a08b0d144af4cad94a62afe3298a549083040c91785510bf11b2e14084f927061b5c11193c085031b5414086da899f0d4422386cb208a2afc31584cf260a1e644b18961195a248c59e884127ff4ff438c8dcd13e14ff66e689ee995b258c4b08923167a1f5c420ca67108232b29f9c22327e6003a9fdc6d9007608ca9f7d13713b5133e1a886cb208a1b0c55f84c1099e364c9ac864727de47f49fcc5ed007a4fde3a28df4a7df0d4436590450d86134c26084cf1b262afc323935908d616749f793f5a7e200b29f9c1d903214fc69f3803ca28f451c4ea53ef80ee4fae01e874527bf4e0c0075359980611e41d9802900564f7a55fc3510d96411455f93050d8645b423584d318da17fc2cb91fd26b24c149f58a5aa7db06a40c8535393ea2a8453d5319806e1d1c9ea4c6d8bea13fc2ce933d2772) (q (ReplayFast.packedGroup 6 0xec326496780a23ac442092f512ce3adc23a80290056148c63685c70bea17ec7558dcb1ba2194400493faa14308cc36c4c6da6da16724b3c84125ea014436092e321423ac423580510d8221041978b0d12ce31b42cb91fd05da06bc00750a180a21b0497a884125c64bd4028884118da17fc3608f5b2856111c850542b94da299453989c31416508e38c90f8a14342847ad53818f564e0412b82e6a143295452b90a105de27b2636ceb108d60144269859d010200b403c884125ea31b43c6800f1b963a2a7adcf5b14f5502e35586bb192d3ac6028884108ee1aac35d8c0325ea0ecc64b484180a23ac442087a325213ac602886b70ce64bd44208eb10b2e4ddc9c0c7ab05d13ac602886b725ea3ac49bb531798fa26aa758c84108e201443398eb1065e2c341724eb180a21a7c35792f51d62325e1409019192d3ac602892f50ce61abc34f884108e23ac27adc9f714de3d6c53a4eb189fe1ea43c687ab0b3a0b940408eb1076a17dc1268dcb0dad210602886b50d3e1abc97a8c0710814bd63c48050a293297c4de8a0512b6275a850d0a1137e50ac50350a1a14226ec7598a02a0b70ef4502435191262aac680420ba656296a063c2eb05ca0cd4042405186a219cc063905b0416185460384c10d421ae4358914900a24cbc5388a7914d61c6430a8a2f138227cc56485ff088e2c5c1d5880d039e0f4c1618aa1284626149c688f111460bfc0458c530b8628fa028c6150bfe111c028932320524bd46ba89ad13de1c645f58781170d014630d8ac90c2a148c2ff8447162e0eac4069317161e0b94196808500a2170c31f864326df17b4a045317a62e4dba8a4c351018e082c30a8c070d721a842ff8673088e4b9c3c8938113e629ac4e08a2f141228fc680914911414e069738ac90c2a17fc989936f0f32258455593811c06461ca0390e5145626cc9e38b6aa7030eac175805912c625845a38aab0b1e28ac99dcd011365082e1058a58994720b471d420b99460d4410580c70d42301c2cb86a30a4619cca0586a30bfe4e0435185ff14b61e644b18b7118c2486a651c78f0417082c06385230bfe0d443398ca30d621acc6038597267627cc53589c114ee35d45878a0928572e044bc9429914634028c5d18b17014cee2ff933aa84b258c5b8932aa6774ceca05cb0f26ed328e6518a58a6f32e045f18ccc9947082c06385230bfe0d443398ca3180e1b242cb9378a6ff1c6466653798f324cec4b1937b28154cee3cc896316e24cec52d4ca3a0b6148c2ff8673088e130423786b926f24dfc96f8ca30c5635d499189ad13de27c44e38719063e2e82651c5c30116461c6fd8dfd12c625845b88b3d15564fa4a1289ad194627baa12cca713be399c4eb53819c061e6c4b18b7126564b7a9bfc52327014de69bf937926de33449899317961e01643cc896312c22d1c59e858f146628ac7338a2ca62727ec87289fc8417082c52c4d01839e3402105c2b9018e0d4410591fd0b2e17fc33993170d66509439787fd1e7a1fd42a19312a84b4e4c3cc896316e24cee630933aa62f031c1a8820b08de1e442cb85230ce61b242ff931726f6507e3cc896328172dc49f5ca5b27b74fac3df53178bfe1e644b1896116e22aac98b933b14b54f163f6896ea6770bac995c7bf09af4dcc26b89c6a62f17fc1b483b1227248f43df89f51482282c4d382c31875082e29185ff0ce6111c3148791041629dc5178a3f18a623c44bc937d26e1082e2ff936f0f324dfc4b18b71194e4df44e940c7a62e0d4434e80c704161f2440692d30a2e1a4436a4e519c0640a43cd896d105a394499589ac9ca304344e489ab07863942995c9e10792394298bc351018e082c3e487cf26764c5c359884108e24caa98bc7c90f9e4cec3648dc90a2e4c5a99dc46d0d624cae5ab880ca41b483453c5319a26e275a979c2e908260baa90acb0d226548364fb8a75286e29ea814c9f1021a276202ac055001d3a8e4f783c3140937860ae81550bf136567518a32876f4ffc3eb420b818e0d44339820b076e11c480c8d95241a1b5c9c18de10bee4064328920d0dae16e49e24d9586a20edc80c8471018e082c34e86b30d6219cc15c93131b2a40a49ea93d30bed40a675587170ebe1d7481485f70c56054c3218425084e2c3418092f31aea2584a1c89f2a05350ac8144d958d661a7401b81e31d561ac44048f170e2e1b4c90a85f70c56190c6ca521581fa4d1a6f0d4192786378278bd28f0dad36566ca85bf130a23f463888270f3228745358f17147d365653c8a0d138a1e64192943912c116fe5008ccd13d50ede1a8820b0d624cc499d86d50db61cc4755922e8417031c1a8867305720edc10586a10d4636542df8471242a4c643c986910ca24e0c2fb9419005a508c01e531986a219cc06383b704161a8c6ca82b90d4216fc2389215100e1a4401b93d5283d485690d9376a0534f5407986d3265516fe998933b28161b549eb87171f6e16fc403842502a605342fc45bf94ba2964540879b12c22cf45f38a008417031c1db8351057216fc364884108e2485498c880704161e5481485f70b721674094802d1bc60aac19b8420a0534c242f58d2e841740a41058424a63350c43ca530380fa167290ad21514b116fe2df901989fe40622dfc2b906a219cc06383b70d724f6c403846d26324c0c32885bf2852) (ReplayFast.packedGroup 6 0x43c67ae91fc853720fc446829a980f095c8fe4be389f600f2546c02b22f9210679e802c8d3f095c1b1405188ee1e2c23b878f00a10ae601e80ff0bf9014623b82b900a21a4454642b9a84e0ae430a8ac90d3e0ecc7c6469fa84e0ae4564861508ee1a849a942b988ee1a7ca138523057221045f18051001611042fe8127020600b40a68a8d156a301c38b824d0492201c212920d259a16fa5f1d427057243c49ca8841a84e0ae4a2d84770d424e6223bc4771082509c291847928c62b24a30847710820ecca13852308f21a7ca3185fd0c36002c5f181030072374423b88410766509c291847928c62b2455a824d28a9518e23b8841272b1a7c8b64d11824e17f2420cd11284e4e545648be3108251865468ab5049a2b52688cbe31082002ca1393950c36110434f85fd020600e46e88477284e4e545f188410ce62b246888ab5049a1f2aa2ec3d31ebd4e565f18841088211dc34f94270a464e529ccc69f284e148c998939497c7509c15c8be328ae2b229a9d3311f192f8ea13852305722f8c01680f915d1369e280800e97c7509c23b852322f91d7e0e789b288ef11dc3c4869f284e1d7c30b8be300a2002c22085fd020600e46e84be3a84e0ae4878475f88ee1abc35d8eb70d3e17f4a1385230d7a4e6430a91fd0b2e17fc15c8a8d156a0a047c687170e621d7c126824b007a0534a2982eb25be4c8c9958be30b7d11dea1385230572517423b86c308c24d4a23bc4771b4e51663978a8ca6a701449a991fc88ef509c15c847728ba1b0c2309458a8bf07649f65457a8ae3e329a9d07d0be23e3223bd4270c2a51748fe85970bfe11dc6d384610d8e11045468ab51f1a1c5c126824b28be0bb41988a5925ee258c4b08b71167a4d4c2df8a010f7e0dc44fb545f94b21e644b1896116e22cf499585bf14f5369ea1382b928b111dea13945d23fa1a7c15c8477088211842fe86c7055e2ad46e4824d280911dea2e942723fa148c15c805108ee369c91382291a7a07049b7545da84e0ae4a2dc46928b30144878d0f123fa1b6ca2bc5f11eb94dbe157922704b943c611491fc9e57093436d469f9e561e3434f4cb3a44e0d8a34fd4270d3e191c322936e8d5747f4323864527f11a7e6598f2b284e148c87886150c9a1a7c35550f199663caca1385230d3e193487886ab88f61aac9c650f1a84e47f48788f2b0c5617fc15c8ab5202e08a412682490ca2054ca29918b14b9514e21287b1083d43c6a1385ef057243c234fccb31e56509c2f6869f1b961b52878cf5d00a132ce79587890f1a509c79586af0a461aec23d861523fa165c2c886bd003e4e6435285ed0c5617fc15c8447151a2ad480b8dc90e2e1d7c114824d049619440ae815301b2109487882ed0602462c5338a2114de27144fb8f5f1352004c659534b93c626c450c8d0113f1462e52d89eb23162802878d3231aea16fc4f189e721e227ba795d453284e17b42238a8d202e0a0438b92ad007a3cac9a554559b921f2a9a5c6470c5617fc52e87d726962612795d453284e17b41409017007a191c0a98a8d0e2e2ad431585ff0572165c8fe861504520934124824b1e56201c212945505da48341808ba114b13caea2994270bda0a0480b803d0c8e185455a91fd049609241268229255a11842cb8153151a1c5c31585ff05723724396842528aa0bb41808f2b14ee2e8453d4f2b9e5629e44fb8cd114193cae6e78ba1130a28745358f2b147d5156a2a8a7713ba29ec505831b17415156995897912e6209c59e87990fae29e2a29d4270572014429185ef20f951462e89098a55b18fc956544f871e0cbc9d9c35f04ea1082826d04d27650cfe19f89eca89b0a9420f82030511512e0f08288a89327340cf89b2a4431f3c2329220a84f509c2209408a88f025488b544597be280aa21c9fd13f6316c4c954418ada3082a1fc30f062626baa1dc5430aa21deaa04ceab20325022a13c0510572509ca1f82b900a2509ca2093fb05720144a1d9426a88342342f985c6a87f50dc28b93d9a86e17cc2e38367045208bc016812f001e4f6499c543d9ba250ee2f98360a87304bc02b54378bf60d6c36d54338c8e04047f89338a84f014415c85f50bee3fb427f822906be08a407f8ae504ae509aa18c1d905114e6e39d87fd273550b62fa85f70a2e03e40164c078d4e301aa05c39d0f9d4fee851800ea73f299c4e283f913bd0fee53789c51442290c50683fb135107f60fe8288a6d34e7c4e152bb879228122e3c23106cd11de02882b908ee171c291859723fa35068448d412691171e02884770b8e134c2ca92bb1d6e342297ac38f259d4aee33984712691301e35493688b8f11dc2ce8079001e014423b82b90b3a020495d90891af600b223bc0510572171c6018477180d4b8e17580d505c942868878abc9d631cbc9554dd18daa0a043a345c780a20ae42e38d09a1461fca23bc67308da422423b45c78a2e0ecc844867308ef0d7c1b09349045229f2028c44700a24bd442085c70f6e4e743e487cf0ffe20041b484771a1211d436086ab1c3235d44b3c9ed135a0fe44f7447780a2171c420939d0f921ebc3e78f6d0a2e11dc9b6834888ef171c420939d00a21f3c7b6851725ea502c23b45c780a21e2c0288eb110824bd44b386bb27323adc014802b0a4631b42e385f50bf63aac6e88651001200ec39890a08c9b))))) (q (q (q (ReplayFast.packedGroup 6 0x475c56484f929071f24969880c9ca351dc2ab86fd0cfa39bc7418e5126ee52061d2946f83762b2477b4e519dc60da4728946784ae1bf40d98f6d09f2475a9b8c1bb269f2b243e7414185864c9461c814100922a62771c80d1c7d3a9618a898e9d07155c37e87f29cdf155ca3b87070fe639bc33e81bb03662b248eb8ef709f23db2737c55728ee1c1c33e93530f923a9471f45578aae2972591c60d0c1620ca542c50128da42e42aec5fd024e3dd22abc55714d61574538871928de27cc53b947707a62a844c2898318e22dc44568d3f150a2c8c0dc867d0dbe430450488eb865623aa591c9f314ee29c44ed93711e2244dc5e68aeb0a261b7c089821d0dae1b6c41d84ff11161d1c12f821e950b155c535855d14e21c64a3789f31542261445183d314ee27040869417039e276c6fb830106222694a3b892b1d0525262e78a8491d706e44a4867c8aaf23aca37855d28ee155c25686b9164639bc3cc492b8ce224aa741c67d1d0606ec0d984ff23ad3a0e33e8dd1037613e49444e6f92c22cf47378961167a3a0c9ff853d0faa1c5c4b08aab167a258c4568b7105863ba477186df1eea1c043dd810b19b64d3c38c8721137a28ac189860b1fbe2af29a7c9bf270e29a2771c2c312c22aac4b188ad104e51b433e86d70daa22bc0dd81b3043a13e41b48355001e00b4071807500ae3b8c17350f58cb21a1a591c9ef13e226b4a408719170e1e6c3c1896912c224c459e8aab1645155e475946f0aba51dc2ee86c9037219f436f855721ea29b453993a9269d43d60dc8e7f0cfa1e6437f86df12c625845b88b3d0f7643042ff8aa127fe3a3c315948326f5155e4f189ef13e21c643cc896912c2253c4988b3d17b21d3c3ec87d721a2155c1ed82f50c7523aea37855d11d612b435c9029230e37ec6fe896912c224c459e8aab1646043474b8aa0964727bc4d68719170e073c8688fdf0fae196417d868d0b5a14e45914efb912a2dc489b90f51635388e2ff8ce891d71574a3788eb230e1e641e98961167a1f6474b8e231c9f258c5b8882706ee44dc6bbc6df115d23aea3791870aba278c4f789f1138e1c64184879b12d225844988b3d17b21f6447582f5890e0bd46bb48eb93de15744f88719138e0c243cd8961167a1f641e489e107762aac7ef90d112d2253c5d085dd11d61b7c5b2d0bd0c7523ae2ae86c928ee435433e8193040e40ec1b48807084121ee9ec91fd1c9d1576a3794770d661ac437a855d13ee271451088eb0cfa064c0dd81b323ae13e4280802d001e03dc03a8057011629e453787950586073c189809f10f6004c4d448eb94f627dc35986f528ee277c15e83770cfa29e44e289df063e064c5b2455d8dea1ac4359946f28ee157433e8193037606cc8eb84f90a0200b447589c1143a27cc00780f700ea015c0458a6b0f2a0b0c0e7809f134a004c188887a91d751dc2ae86f50cfa06eca3781b30d621acc3ca819323ae140427c802d11d6003c16183d301ee01d43cc805712c2022c04f8aab1bce0be266dc08128cd23ae4f189ef135a003ca4080f700ea073c3cd805712d21e5443f809f03e2004c4c8455da8de1bd4359855d19b629da25dc82311d612ea66dc9db13e60af41bb83d3115e27041828efa915f22bc4c2834d19b61f622aed46f0dea1acca3b855c827f052409f4aeb86ee0af41a649818cb63dca29bc1cd0a6d15766fe8961167a26042ae89ee93032604550455da30e37ec6fe8963112a25845558969126226b44e381cf16d60bec1ec855d13031c5c4c0455d97421a2475e868d1ea6196440a804115d60b6209fc13f016d12ee25c84bb0a121572a41ca7d0bed520618989aca8ef19bc23b546f8fe619c437f8f7528de03e4844937d28fd51be3f98f750e021bfca379476a8ff51f42fd54798792282aa3bca5901f21b7ca3c922728ee3fb42fd86d109fe32cc7cd83df007951f63688364a8ef17fc3cc896316e21eeca3b830913b951e636f8a7f0f36258c5b8947914f6283454e89dea8f31b7c53f94790f36258459e947b0c563fb2a3dc7db0fae47c438c92baa8f317fca3bc79b12c62dc4a3ac7bb14b551ce2f785b90b3151c61c8824f06bd51be37a87f2a8af1084212816f068550f603d8344a7b347f42fb5339a6722b92684c73b05520a223f9c0510fe619f49a1835926a651b49cc8ac91dee0e7c01684f91a114e6612b8fc928ae3bda9a9c6b30eba250c36b435986b21f229a1cbc703762b2282bd08906c11fce9cc87f3202e415c9749342a0af405c6e885010bda13e49ec943c8fe701449cc867d28da4d4c3f9946f09f213fc11881b10dae3fb4016874725d2415a9a9c10128c62b942fe8fc925d213e427f802d26a600f2a37c051001e51b628084450daa153c6e8546ba11a08c40c884ff0dae0a143a3546997ca1f62a33d1fd0b4151962498444a8c704045728f5d06c217f48fe8133284f146431453d380a219f234fc9430d3e06f29ccd42727a64e62a30c0f907320d82a2dc32d2511509e7d1920d0d66014401e80ff284e19f40dd81b30bee17f48fe84f90a0241f4314800f26a7056c9a95427a41a3e8c01e867d01fe250c36d942709f23fb44a19427005a51560998364a84f095c1b253999f464e56906803ca6a704c402b52cd8ada32fa7d1c7331f4546368c681bca41b13fc39886d4a2fb16642d0807f0bb5) (q (ReplayFast.packedGroup 6 0x163c37880650029530e2808952a97f27bc5c08a04a6c34d844f24bcb8c56155c01086bf17961b7c37d93a70f32258c4918b71282651569318a64a8271b7c3dd85ff1fd9498e5368a1f237a28c25e5c5571796294a8d7c4f921192f2e31594cb00421afc5e593a7045252f48d78a6d13ae1e644b18b7124c617fc2fb85f501fe13fca6152638056306c3df8a0506d252fc9b751af8c564e9ca5e8229005646bc0d48e8b27da4dbca6251af8c564e9ca5e82ad045200aca65800f0202518c85885fd0722095c27f88090aca498c8d5807303ca504a5e5c0210c561e644b48931235e3fb431594cb28aa08c411794c70c5213e45e554c7826203e42fe84ff001e46aea3191ab00795156a2a94c70c51515607c9454a99b531c95254cb8a0248347d182b8a993472c01654c789f21b6a952d2a5005946be54690b915ca2954114800f1d164fb438b91aea98b1c5c0e28a7f1659530e7d1803c802b005428684bca9830974a5fd0b10352003aa5ec397055a08a40da825ca8ff4224a3f54bb84523a2ca5ccab5271d52de15d88caa4cf37bc933800ea96b0404a318b7d06ce190c69b54b3a11a34f427c9226a9631c8c24586868043008452c54af87be52b61f0803ca85350a476554aba11a4e22a14d4291309444e4508d0095233b9454891128043155c0108a52a74f47f47f645ad8a025192010c5570d8e00844bf85ad0c2a1bdc02887cf293e1684097802d073a4dda96dc9c71f3a26b25c9d1fd19b6020496d45ad8aae1b1c010897f0b5a4e9c3cc8d7512fe2e4c4b08b3d0fb60eec4f59489a44e52629d3cb930f32258459e87db077649349ee4b9393722e4c731931192c22cf481bcbdf14012e4e3cc8961167a1f6c1dd949b14022e4c4f545ad8aae1b1c010897f0b5a29524bfc6f909f2158c23586130a5116b6010862b0b5a1bec8fe93d914fa2fdc3298c830b4116b64dc8bef0f32014432985570d8e00844b4893112fe16b481b93770fb21c5c4b489312922258c4b08aab0c56252497085ff23fa08d452d8b97115a2dc47ed87bf133a0ca44f5837b15762a540a293a68b5b524c913862b291216b47f682af04523a2c98845ada44e16b24bfca0100a200844bf83c9064a209c3ec8717295635d496f8241138d52ae31592e10bfe52aa970c5f7217239bc2d093d525c152ae4b18a5b16e252a65c089ea92ff0f24010862b0fb21c5c4bf9497a3fa08a436b54898c5642242d6897f95ca52247f645ada3fa08a4a4b86d8804329542d6897f0041529e6ba89ec92ff25fc4dc54a58a5a1a1aa4bc5f106c925fe4bf9496a9471bdc27c85630c3214a2a50c4f90ac614a295ad499247e4ad2a4fcf6d0f9d00862ab8a53137200845135467978238d43ed402186260082954c9eb06f638d2010c5ad17421c5c01080292551072602982ea8043155c36384ad0b5a008450086530f3625845ec8ba10e462cf43ed946714b6258459e87db0776258c4918b711fb63b940e489d3249a52764f592c99c6a3c4e3068f12804316b42ab86c7144e0fdc40490fd064a1d245d080210e2e00ac37c84f90ac64b243bd948f84ea1b62420cd7f10814936586948f154500861fb865312c6248c4b08b3d0fb649347728020a9374224a4cc361291f0d7c07c948aa49b0fdc4b489312922194c4b18961167a2f043ed90210043523c01089dca0432dc47ed90208b5b521c2d68a5513720c4c3cd8a270dee1d249269497980a2802926c6530f6e00844e9949712c22cf45cb924ca92f0eec1e189eb178e525691f8ac8a49b25a449894910ca6258455585dd249916b652a85ad1371444e37691128b5b1e64a43831314b6289c4b189231dca25a449894910ca625845558b3d0bba3d4c5cb85aca9271c5c63e5491839a1c94880548f87764e84844835f1a7a0d8411481bf14fa0baaa46c5130ccd522e114802ca91308a474590f3956a003a809c96d105a258c5b8838521e61efa7edcb7112461bac7ed91768393194c4b189231cba3b944b4893116e2067c870866b157620cc41b845111aa072472c901310313d4e3298963124639744b08b3d12d224c48878b71168e1f540a586870a723d4c31d54878aae294aa42cac91fd9363e3928d8ea17f13e4294428f851e42faa40c5110f7543861c490e09907111c6418476a8df092c89554679d120bc49035021a1c64082926c3250b5940de3ea8c7c9ea718e454a8ee3157516b60e785ac9dc718347d787be839300140e4848d0d15397622c86eb0ccd16b634582fd0b5a052431d4021833e0c7c3cd8963124619ac2288f9d0a2225a4498887f206e25b44168961167a225472e872300420f347714021863e20fc49b86f10042481416081969dc742d43788937127620fc41d901506fe0ffa72ec19f063e1e6c4b189230cd611444b4893110fe40dc18f879b12d224c475e86870d12258459e896317421f6429c814b1ea6397475490129d07124c0074ca3805649323f9c325064e26322abcca30aae51dc74186fd0fe619f47289323036e06b456491d709f24b4a741cca314f2155ca3b8a0d0dfa1fcc33e89f70326394491589de9cdf01e42d04e51a8ce51ba651c55728ee39bc74186fd0cfa39445358a710e3252144f989c1194652046ba4ca393e629c45048ee3199a0f0ca33898b1946276a728d4770aae1bf433e8e6f1d063944a42c1ad036e) (ReplayFast.packedGroup 6 0x1bc637b80510c2a17dc2fa87cf21721f242d084f90eba29f49ea839d261109be35f86f700a209bc52a86bf0de21e644b48931109228546648a368de31afc2ff86f1142a289c22b90e484df18ac37b826f0c2a17dc2fa85990b4213e42e4949f1df109be52a86530f3225a44988961167a16942ee86f110921f643439101029609bc29c863a909318ac2fa84f909fe159437b949f0bee038c85c87990772258c45687170faa4f544f589d3007a4c94153930b14011bc63cc8a150c56194c1dc89691262258459e85ff0de21f643439101029609bc29c884908ae42dc5f5817b1fc1212655089e48de32b2415685ff0ca61bdc2ee87d50a7a1c943cc8963115a27ac513863b08ae42dc0a28beb03261e141a7835506d246c21dcc6f7299652141ce82ad2379099608c8264802b005452c41799bde499c00786fb1afe14048fe8f64802b155c5298bef077200540bc80210d7e21243cc89630de229544b189230fb6194c641917d167521261dc8179002a00843cc89630de24ff46e7896312461f6c1dd87d70e2e194c641884916774ea45e089eb1c6a274a424d27d0b4202049b68d7f09f24b845868de3179d1bc652a87db17824ea48fe82350bfe2dc47ed92a90f7d0ee65f786f1002a05e4010884914da194c3cc896312d2248c4988c8316761f5c3ed8717077637bc007810128c652d47ae83610c9a47f499c8c3f02ba46cc1dc4b3b8a022cec07c86170bf52126378801502f2155c01086bf03ce1f5c3ed871707761e644b1896d105a2f2c4248cdf187e4aec3eb87db16e209cc2bf87490bba2f047ed89d31172359a61fc6bf056230fc2cc85db066e489c20f80cf0b41359e9368a0099bf1f5c38b87db07762f2c6f794b5001e140485c8ff5255930fe37c84f923b214a436c835b0eda50125e5d1fd0df6525a378c01500421afc2ab926325821bc48fe84f923b22124a39917c926f121c6f4484988ee3adc7b28d7e8de3498c8fe949b254a00b41ae8cdb28fe11da00aca5902f2155c01086bf03ce1d248108c3f126e005442489ec802b30fc3298cdf143e28c45e589f513ba42dc12282bd0f32066400a89630a26241c6b386f099bf194c86f8cdf234227944e687991c6b0af41bb896312c22dc444a88ad1fb62cf46538bf70fb63b9c71a8885023a044c16d81991b8946863298cdf08ae42dc3cc896312c2248c5a38b711fb62cf461187db0dda527496489c6a1bf278c50789cb0f32258c4b08b711fb62cf45fb90e128cd30fe50c8a5f145629b44eb879912c625a44b08923168e2dc446d8b3d117243843eb87db04e624ec419893f0e4e14ec29891ba927730fc3c090de926f1afc49b8a1714ca28a43cc896312c22dc459e8bd90fae1f6c38b83bb1bde510451c94b5001e14044a986d50dba08bc9569412926f1afc0f387490ca652ac50f8a311796277422b90b70342066400a85130de224dc49d8e59234152ae35f879912c6258450a8a271fb62dc45a389230ca6115c85b8c23048a52744e9526d87020c6c60d83cd121a00d408c926ca93b43840cc88331cb2211c169858ca043296c2ab8a5314aa40840bc86532956337c3cc896312c22cf451387db1fb62dc4491865318461bb4a4e502194b6155c5298a5502f20084a558a270ca6337c85b87990326258c4b48961124624c459e8c23221e1f6c3769021140252f61c79132a957008435f8a14a7cb075488052c1a4c64e9a0bcc17914b1498e37d94bca37b08a4a604f53a95617f2785c39727092fde3768f0a97972fdc93141798aae294c0bc8d7f0df61b7c315855700421afc5e591fd27b217d40918ef59d6e16825e5c79912c6248c50a8a55237a289a0bcc179290d15ce628800e82f315cc028862b179605e452d4bcba3fa4f642fa84f914fa16820bcc799179615cc92b862b00421afc0f3896316e24b049ed85ff13d63bd40bc4e4f917220ca0bcc96316e2177452a8a2702f20af445c8f531c9d4b062b98bcb0c56008496093e51deb17dc2fa80f71de94f9635f82cd12c6495c0f3817898a3483462841799246295450a8a27001e194c7ed845702f2308c58a86ed03463e5c43891a1a34220ea960c021179615cc4b18b7124ae18ac2ff92c10f7e0da49f284f9005a0826098820926f94f962fe80531ce1082610482e6a4af003492b52c19796258c5b885ff0f7e008435f87bb13d60dec375824725814bfe0d592bca5832854513800f08ae20cc0bc8e5917d5314601e8733270515ce2ab8a530ae6296a59dc501088a31446ee45738c562f2c9f2805100421afc59d85f70ae64b0402985a0a58317dc85c82ad004e00ac0288103001e4f540ab814d12721d741d88427066e41842d045738bea42e4156802b25c206d48be87170da6168493d879904ba0b8400e896912c24bfc1088931167a15ca59dc62b17964f9401085ff16761e644b18b7127b5318618489d2967717fc0da879912c62dc46308c8b0bfe0ab401380510d7e3184a628501258211149068dc90bfa377423e84a9280a1c5c93d94bf16764bda9f2cbcb0c561e644b08b3d151a42e4a67800f0bee03f490793e51b51533e7458717298f2a844f554c598c224e40074d679cb224da49cc1a9044e09722b9c1c50fb24404751401594da287c51889dd0ca6115c85b879917d606644b189690ae615c440c8e59168e359c46d89391062))) (q (ReplayFast.packedGroup 6 0x547589263219e014400a872f0d8e528401690892975433e00a90cf28ff1fe48e750cf802a433c3638ea9265b04cc10452eb813e003a95ac34505d948ae2ec84dea19f1afc8678014a37b52a450050cf951a1cbc754813102661b5c89582eaa01701c40074ea9951a3ac21f6d3d506ba0fb270ac07d22493336329879912c6248c66642639262253c38e910104c61d4200ac01514b9346e02f88ce999b14b4160900a983f4db42d04015a90e005452c452d8ca614b22abcaa90c362b1c3e6452d9626233c3334015802a2952134cef90b3900562ab80150d8612b4a3f94cf04d21b7c554810b13a633343cc871912c625a4491894f12622c4c8bb874f176a0684284852d1e3909a652a80510aae00543618269183e13e468d90be983f0054a3f948304d3533ca3f801504d2194c3cc8961167a258c30c86151c2a289a606d16f0ace151436a4269a8fe2b2430c86150bfe194c0288269299e155c00a86c30d8a16b46068b570556307c754879912c22cf438c94c69d530aac8de4d319932003a60fc79912c62d1c4ec8a2d159e307a658c9c70642264264cc2292161307e4ec89a3145a0c846588065183e258c3c28b47112a09bc2c78193119e0974616822913e1303600a94cf28fe18544068c411d521c6413487cb25ee461c1b48961181a4baa596d23d1659310630c92230f952eb613e818f03c909a61348a5897533834620426994aa33342ab80150d8a1b0ca3f8269066e0064a678ba909b2173c26985cb0f3225a44a78931175a071464c86df1a622d5c30c90be9a631e644b48931175a07144b186531a621f3a64cc7191932536a70aca3713a64bc42b683bb1c1a4ad44f54d31866e2b2438282ab127208446a78ab5144e003c51b89d3216215b470689ea9753155c00a86c328fe09a45d48b571c2a186427c80510a52346e2af8dd0975333342ab80150d8a1b0c00c8ba90dbe534a5d4cba90f9e51fa5d4cccd0aae005436286c328fe09a419b8019299e1864564870505561e644b18969124624c45d68ba9038a45bc2b382110a8a353c36c4ccd802a295a21bc5cf0b3109a6a67947f002a346c5358a71141234c41b4880d04d22b1c86742698e32194c4ed89f307860af466689851306225c63888cb115a2eb45da8437265a0d34027818304d2207c4458ec91919433e9118ea38c321f22698c01528fe20346988aa90c361f32698c7cb28fd346ea67947f0aae005436185dd219e53741b494df29c21b7c5548ac7025e449468d8557002a1b0c36294cf24561e6438c801912d2253c4988751175a3a8c69854e1802a203486787c928fd3a8e38c83010f36258459e94c69a3728144eb8a2b1d4627bc18d82bd0f363b344b1896100ce22544568b3d199a1f6c5cb8d1aa9bf537486794cf28fe00545348a0713b2194c18d879b12c6248c641880d0f922aa4563812f0b423aa2a6ed0cf28fe005440687cca457064ca6d8a0513ae48ac4f754db8ca6312a754ca0713b23aa41b589f0a9a71e6438c896312d2248c4a789310e9e15545d4c6530e32320c5d450cfa99e51fc2ab80150d861b1430a8ac929a6536c1b4839d04a65374180879b12c22cf486794c6a9bb3aa400c8211038a53744c28c71104e2eb43cd8a050636275aa6ecea9219e53745028ccd13dd53760e28b391759433e9778ea994d2281c4ec8a2d13e2194c18d879907860af44b1896112da09bc4838b3d105a066475490cf1091536e00a947f101a186c6be54d98e0a0adc14f8d830db6152c3a354d3802a51fc4068ac90c36095c6be54cfa8fe155c00a86c529b229ac53886530e32533ca69832b074a0b941d287cf0dbe064c3348921167a0e943e7870515521c0c6c58aa113e55366a3f94cf074a155c00a86c50656534c3e786df29b2064c17254d98f32258c49194d796262952a6ac0751b4e4db26c5c0f91b164a92a69c32b074a4e1456454d18f9e4c5403d8aa8a99f51fc00a880d239d53161dd908ea39f473c838547fa8fe2972a60c953274d52d65b887bd0f76090c08f850f23662432a55cb710f7a438c4838383293b20dc0bf886f034546ce5b887bd0f76090c3068fc3236620caa3fc55728fe294a23bd2a900fe252423b91fc85a70b4c335547f802a51faa4bcaef14a951fe52b8a5505de296a934d27b25524a14967490f83b249a2308c025121e1842a39c309185d519e1188190a8270bbc52b537f94e6282c9bf89f4825704a409582e6a59326444c98b81134d3a363bd8e8d0db14b0640187d1085205bc5dd52a98b9e426223bd1e508ed10f618a89a88593194c48382c90596248c72e860d1066237c8d9843d156d49b637c91aea4cf06fc0c694cca36711442c0890705960b2455b51a1844a06bc9214015802a297286fcd7f18a142de13f8360a04309345624ff5926a22a417e4fe184420d7a2c2c61521ed0ee66bf87331be909be49188950b0a241a010c32b036a084200aca5904de00541dc80209acf2b242f68f8c8773359c1dc879912c22cf437b80510fb60eec95a84f90a521db43e44bcba4461f421dcc6f7159217b43cc8961167a3e345e5402184de00541dc80209ecb1d7436b4e3585a623ba6b3c79919bf258461fcb3d27b92f3e6f7800e87731e644b08b3d07722f2e6028dce84df29642ab8015004209bc5294b3b81c64c92424c36b06360ff2137c62b04de) (q (ReplayFast.packedGroup 6 0x1914684872f00a20fb462883b1256a003c3b8859b1d610fb636385650ef60a9c01e41fd802a0704684872f0ae6072437887f525d2475436b8a7f0a020fb43cd85ff23fa258c1248b710ef634dc35f8bca838315cc02881c9002a1cbc3fc876d0eca0ec40e086c71ace191432387eb18a21aac95a90bf007a003c0fe802d00ee16820fec76f1ce2088c0fe4d678eca1db42b98051002a1cbc74690b90bee42fc6b34e8d802a1fe452d81c90eca17fca128798972740ec4e341c1802a1fe40e48765076215cc02886bf172619143238c5103821aac95a803d12fe003c738802d0b3703dc03b859b026a173c0ba4e718446490a5c9c57312fe1d9402880150e5e2e4c85c85f71acf4f54682d3090b412e4e00a87f903921d9435f8d048ecb15cc00a876523fa3a622b9c0150e5e2e4c35f85730ffa0ac43bd8d091a6f34dc32285649a1300a46844d378e5e1fd48ea920d1d8d15ce00a8573194b329487f4573802a1cbc2b98d3717261afc0e48d670c8a191c01e82a70ef63a342b282231ce1359e39787910d7e17543fa91d50dae4ba427c850107da17fc7548131230115ce69b8b930d7e072400a85dd0ff21e644b1896912c225ac5b8893117b228546b385730c56190451b933b265627ac52993730f7a1bb41648a26a67729b4a208a30a56b1404a0445738e5e1e4490686d5146e13e428092b50bee4f546338572a56b140427c85ff0be218a4098812d256a022c02b81610ae54ad69958a6d259a28c26b3c7e7002934de00a872f1a6e1fe495a87f51ace311295acca50fe2521269bc0150e5e4ad499d8d370fe94cee1f483eb27294ad63f3872f0dae08bc569872f1bde532c926d463001d2e4e0e480150d8e2e4c92692b50ffa3ac492b872f1b4e31443c886d71bfa4744119941912c21fd4154800f15562f64315904100ae022c8c38dfb146e3a24a0e52b58e5e1ff46d38f3d0ac24fc2926c0150e5e0f8c3b286d51d6213e41c99498a1ff2b246224b93802a07245c98e031cc625845558791280e461c4b4893112c622544f58a532292194c9038daf136534162ff8e6312c62dc45e5d32b27252e4e0e48b930d8e014400a8d050ff2528c5648bca9a0b07245c980151a0a3a6675880f91d3134de32386450e5e34dc36b4e99a41a3e8ca434d05802a36b46824e7180523ac2682c72f241a1b5457c851929312e4e00a8b93194b009c3978d83049a311a5c9c015151a2e4c3b8c72f0056329490686d727ce14041f6877100792e4e00a8a8d0eca0ec43978e8b038200ac92182230e5e1f9490690b90bee4f5401e4765a68a00520e4c01503921d946bf86fb0f22185c0408db51726167475b86c70bf6049499685da8ecb072402887651a0a36d60138cda9a0b00546828d0980563ac2682c02d0e5e40840da8e8b0daa0bac280931a8ecb01440e480150e5e1b1c4bf89491a0a009c3b287fd1b4e2c341578f3d02e2158467884249a0b2e4c0164765802a07243978db50dae092c90d41c9802a072436f87630ece35fc37d86f90f32258c5b88765074634141958b6702520b9a682cd050e5e369ca3f8e711d3243fc89586dd09fe00f41f28d089d332c3c09190410fe217da738c3a30bfe04b4214842506020eec3dd8e989a0b0f8ca4d4765802a51fc39781c90f221e644b18b7112461be437d8d7f0eca1d9c36f8d050d7e493495a94550f7a0da4738800d094e364c0d582eb210a4db409182030da250f2738d4d51ce14cb603d9314a56b4cb46bf524d8732526c3f882091fd9341600a947f03921e443cc896316e21be437d8d7f0eca1b7c3638d05249a4ad4006847927261ef41b4933b00361764a0d533b80f60bac0c9933aa87b17dc32387f1051200f299dc79912c62dc4491939313d6294c8608b1314094ad63c88799037e4cec00d85d9287a14049b685fb024a4ad2a1ec4792837137c55384aaa67701ec99d85010bf60494175524da8fe17fc0988133249a0b9a99dc07b12c625845b88bd9001e03dc02b85f70116027c3158a37272616c474492d1218227ea926c301219f1e6c4b18b710f764e4a682c6f90df635fc1cc92a522564214a1e82ea8393005439790cf1a0a1ff46d38c5103921afc158877b295200a455385649b4f0f9c3b8c6470fe9072600a8d0500a2433c36394a10392369c0139257037e506c00741c99a0a014486786c729422c3400a87fd0e5e21043b88561249a00b4586872f0dae4f9c12581c9010a2c3a926c32d085210840b68cf09b4f0f8c92684f91949341686780150e5e369ca5d8029004e495c68286bf0f3225845ec94dd0b693ca650a845714a516d600780752832003c2fb80570c5619040458a371d1216d47948a2a9a0b005439786d71b4e52ec013925722564ceca678009068a3412a67d4cf001d4ceea5d8027002a1cbc6d392570052433c99d94dd98a2191c9ea85f6a9b7258ca69cb7123794cee03d9419001e17dc315864100ae022c3cc896115562f6451b8e89145627ec99d89e4a99f01d482254bba19e0054a5d94a99d621cbc74581b5241a1b5c36a93e7049a52a2a5dc0150e5e014486786c7294200b4745920d0dae1b549f3824d049652a6280800f03930724a43c03d0c8e17da1f6c7f107da17da164c56d14a6295416489ea9b4f433c00a872f290e00a401380f929364a947f883eb0daa08c499c8da6a90f) (ReplayFast.packedGroup 6 0x204c3cc896316e2329401b8e990dbe40448df8f74994b51dc0e086c9002a135c2c084a912aa00f465285f50bee13e49fa8f750da20484092944c994b1b24152947715ae18a409681270266513420f85fd0da24352409c79912c62dc440787f51d521b7c3de8369282916063c8801489af00ec27f82c90dba1b5411986ff001a15ac6c98791094d11de101947708ee135c2b483ec89af51dc2b48ec50bee136426584d68ad3185c8fe8f7527c239fa23bc01508ee1e4410181c128ee1b242b484a90f32258c5b885810bfe47f40db8ce90cf916062fb83ed09af03cc7ba8957217e4f5223bc20328ee00e41f691fd059313fc4a94209836e39fa101ca5b219e070436281e7002a17743c882030f32258c4b48923168e2dc44988a5504121c5c3f787430e8a16044f5803d026e0b242ff8a5714a642e42fb85f5172a440407e86d3032607149a342c98f7e1eec653836906f20dec4098a39145227546268d2f00b2081c97942098382080c00a90cf0f32258c5b88a5512c22f644b4893112d61e4436285dd0fea082455385f70bea055c98484f9007a0b2497486df0e2a096412d87bd05d6135a101c799002a070492684770e8a00f43f790cf0d8a258c5b88e23194a17fc85c85f70bea03f4079814d09f21b4c007802d05564fb41018426994b1efc1b48ca5065634dc21048138e2e194c880915d0dd61a1c419848b1025388e4b489310e2e070436186c522f6388c2ff90b90bee17d407e80f309f21b34369800f005a01449f68599038a173c880923d14d228148ef89ee9c4745ec902896288ef00540e0924d219e1b0c3fa91ad1c461e6c97b830108ee29fa711c96316e245ec71181570bee17fc8d04e2392c62dc401e85731c464ba2926c0390ae6184c3a1924389fe2e6a2c0c58114a948165b891a0a3a70b0c8e943b5958a09341da4581a2f6258c5b889230b0146ce0a8815b01bd45ee53093cd13d9160632991a10b023ac43708b9522ee430489b850f236627ea2c0cb71234227c44f08a9f0ca62dc449189f122f62e543de858122ed47569b391a18f761efc8bd86e106e2281a867ca5b03821e644b18b711246203c1fb85dd14aa27ac52b8a530ca61b845ca9137296a45da80dc32b26bd0b261648f178ca6294a164c9eb1d620b2451c8a290586406a164cb711e224a6461386e1032628dc89b8b0f05922732758d2d71c0908262ff87bf06d22b5c314820927b52b5e27c8ad69a6f081c1724d098556107a66dd10114a532969f48db722f61eea2f7c3e7007916d629385f48383070452c43598e760f943fa41c1838200542da83590bde32921acc70706b132960e085b5002a1cbc37a908329961b5c9068231007a25de1f5924c86b31fe41ac45b5802a32940e086b10c8e19142da872f0dea342469b86d727063c5c79e939b046516d600a8ca503821ac435994770ec61d7432086470c8a1b5c36a93830a0217b466d879912c200f45ec82231d6216d44bb4cdba2fa25da652c015194a00548678cdb041934be2128421065a34bc2fb85fd025a509a8c0c1bb23fa45f2878cd011355336e0e09477002a1d8c33e875d0ffa1e4435886b30dae1b549a9824b031a1404758800f2832336c03a85f700ae17fc09993930f32022c540896312c22dc45558bd9142a28dca5f92cd13ca4f1c87850cf838251dc8678014a1ff052486650f193ca1d7c6fb50cf8e5e1bd47544ec782ae4c22754d2e91d331b5c746d0470cf939c6564870f20ed17be5698fa31afe03e47f8417995a61cec1f481790bde50ca688c4ff1a0a34445534da789fe53026b3c3972341329637b8ca49a0b35fc90641c183822962678c37116e222b4860834d0dbe3bb2625d4930fe916062878243023e3f0c486858129552f3e5e78a168bdf17bc87842f38d160bcc4234bcf94be28a4a208a38908328ac5118cc9141d1db62bc88148b3726ec5018d0113d907f650589f513ba07261b5831b057a4a4a0e0c0150e5e07240e087630ece1bdc6bf81fd002a369c08587910dbe166c31586450eda00f41f288410f32258c4b0892316e22f645e783690f7a29b45328a3113ba290474480970a592f3e210842528ae048410185fb0da20a22420c0150f2241042d0859d09a6176c363816f0ee30cdc213476d825a04cc8d684248b37369c3fa83e527164cfa0fec015038207f46bf80f91fe21bec37b81c90b362b4c7f685fd1b5a51f22cdc1c11afe07f407c80150e5e1bec30b93a7154e17ec32394330a0200f422ac3e9179d07f60fe81c10dee1b7c0e4879912c62dc449189eb0de24e4c35f945483fb07f40e08d7f021600543c886f70dbe07242cd862b08aa1afc731896316e21d963b286f127251d964f689ef0ca64b6a22ac79912c62584491889517b21aac5368a65141627d450f89dd275a29043298c4b22ee0c6c15e92050aee15e40cc845515611aae4b18b710d561bc69b987bc8d57258c5b889c7153a27822cdc5f701e615ce99e83ec83fb07046bf86f70dbe07242ff86170f32258c4918b7103fa1afc70190ce83fb4caca2a41c1802a1cbc0e087fd1b4e15cc0288d0903fa2a9c2cd803d273613642cc459b802a1ff439786c71a6e0ac43bd43ed9a0a17da0fec0150ffa34243978da70c2e47f44208d370ac24fe46d38cf10fe907062b981c10b0a1d9400a81c90ae607040fe86ab0c8e)))) (q (q (ReplayFast.packedGroup 6 0x3cba666ca5514b6294c51389eb146e46f4329856d19993a662938e988f5f04ac3d782b106723e5e7548133025a10a2754cd7f0c523a6628f877e8f5f4ddc0958a8d065e1e343da916d0f5e174c00d8e231afe18a468292570ac612ac2704e238746472a3d7c78d065e2a342ff85d7251200a437c851915ae475c36d8717001244ac0638369040627bc5368c0f14dd080e52989eb142a194c711412b840604ac74c8cef0c2a1ebc2ce85f70b32048c55480509d333a6409582031d523df635b93770f4638fc3888f6c9d53080c3c6812b04063aa436086bd14aa295c52987b70bba2974308c719144e28543088a369e5f3cbc2c44ea99d524dda758c9df144227146ca8f7c9d5304ac1018eb10d823aa452a81e710813ac67588a54908342b41668a5314ba27ac38c86531542261463888410d1228544928457162a199c122817b05863e5c46550ad9e62295a758c20302563cc475491c91d62294c52e89b928462802758c9f114c2194c7584f318ffe4a5456492348257295474c812a9237246c831412b84063cc435b812b26ed05061de8140911f20544478296a12b461c4654ec79d8e29725dcc305177141b614181e4a04329cc38c8a7aa023298438c8a66856f353c11182b721593fd629387149f1f28cc52188f513513ace0dd8e7e9d47322c007412b82563a663c48202950b26e47598a008257080c3c68f311d46080c35b86b5003e51dc3d587a9150a328c495867d0366475c27f84f91d3200b401b800f025601d407b909b0152015a74cc7471d313dce52b82ef14b9249e22b8a208c2315b422b8cc9124e24b437286e30c213cc652d8f3122b2080a758c9bf1d62444c5034f319d463b1ea098a529d47295410187891d4629726a1c07f066a17446a14ea384061abc52982030d761e3450a8ea313d53b16643892c9d47080c75187890d7a35d47628a371372121c329899d07a6073c61a809506223fd2762c07f0ba242649c091fc98df26d44fe89cf062e0af46374bbf865e2c3422b82e705ca01640c98bbe9d5f062c0074ea384063a8c75489eb0d76285432986bd1c4726e451b8a27090e15b47114ea98f1a080a751c2030d5e294a308cb470c22314a731c3d313c91846308858c9a33185468c47118e223a8a308c11d0c2138be18289da9c470b0c7578c349c07025418882fa9b3b06dc12e4d37a1724f8c2fb4d1b80ce346a666ce2f12f13296161837121820ef47984203840629625c4c1bb0cf920765c487ce902729a45038d01137d13ee5bc87cf0cfa095c1d742618c2a0fb211ac9e525a2162a107c039001613ec08185fc84133bdc2fb8257024a00b2101c20303820824362801525ce1bf4a3b867d03263944731896910fe380c1078a0112c22aac4b18895185243c44eb420f93de27c44d689e1052a204a104c203002a083ca3b86fd04124b9c33e8ac903723bdc1d781250bed083e1018015189600541078203046a1f8c68c4235802a083c10182350fc6473a11ac203159208d430d86150bfe00542ee8ccd0f2235f43cc836912c625b444a88ad105a461c53f8d371b3a0d3c1a68ca505aa3b340be8043021e098450189fb119e4c4a130c3fd07fe098409c881c999b00543f1820f840600541078c4b8ff62db25b5c50f2919083e00a820316d60704361820f002a080c3cc896d105a258c456889516d6461c53f87911a6e367462585f701c60d3c1b487cf0dbe2aa40858ccd194b27544eb89cd194a273a666d3251406281466689fa98972b2430d87052042312a6cecd37278e0ef419f8a05194a27f269bc9ed13de27944f38ca58ca6481a625cc4b140628144fd89c913fa194c15e92069897274c15e8c2906d621240c9834d051646c2107c791041e17dc85c8aa70bea13e4a4f8aa90da203cc07b800f007a076496e420fa39e005456486190f861f140da80511d16312c01c8567212a255400782eb05ca01c4107922a98974f9c5fec2c900792dae30a85f70ae642e42fa80f309f22aa49ea45818e86367223bc5190bed080e10185810d7211dc00a87450e861c5c5fe8a6d13ea00f43cc89c3026e25a44b0893115563af43c887e30fde290462582c30626073c5b58f730d1a0f3c245884297fb080c2c086b908ee00543a2874328ee07043f1879912c62dc401e8ca50cfa411c9288ab50db613e469b81b30376003c01680fd00ea17dc02b8133013a2ff41a282e69a6f37ec4f58efb13a534be54685f699d342e4546855c90273e3c4d64581840611dc52d9477002a1d0c3a281c10d92160425489550f32258c5b8803d194a19f40dc81ad001e03f42fb85ff10264caa652c6df1eea1b343dd80f30bfe17e2409c01507ce51dc0e086c904121efc3dd83690dbe435433e81ad040e475c20f84f920d9157628090b90aba495a23bc47714b5135e4c0883688ef005410184770d7216043cc896309ae2dc4a3b8813194a17fc4f585f50bee42e427c8ce9006e4c249fa86df0ce244dc58789d299d33a647ba80f3007932963dd87bf0dbe0da436a86d71d3219f427c8501044608b401b894327ea00b4007807505ce015c19680a89027070423b879912c62dc410186b9002a51dc40787f51d521b7c33887bb0f7a4adc2ff836926ea17dc76382ea89af00e401d84ff0daa3dd49c58aa688ef080ca3b80150382135c40991ad002a080ca3b81c108ee) (q (ReplayFast.packedGroup 6 0x54c6a5481b8606323416b81991035484e90991de98df28441b58c6e9a931ffc3578d4881131af4044522b8a42159a909c9eb0c560af43c48a27146e15b4465898514023b2c52e45778aee12246325205855606dc45743c187824c928f7c16d084d2ea638c8ba8a3cf019c2c551e38dca068458951df8022296283fcf1120fd319e07e8c66a35b00248d647c78f8e36ca8e3c6b1238d472e1d191e2a37f0cc494051b18ade491241ed2911079362e6c5802ca35704048d5491b8606246a633c58118cd46b6909810897bb122c5ee51a987be4eca3e3c7c72491469e0e791eea1770b3485d41d18cb60742688c6451a2146861ef944ea2c700ac9b74d418056350261cc2bb1871393641e8e4c9c2b185c70a43b9804e0ee222ac74508a900861558020a25750cc57250f3857a4f4283cc34728b921561fb885486b31ff41ac504f8c2a16627c7c2cd261d3bae2cb8eea9ee711048274c7f84b641e260ccabb10662a540e88ab6957f026474448af866e458a0e8c71d03a21a22420c71b152904e609c80ec8c23194c7df40d18dea4832062c0431b8900463c68a55018a00448e4878922b2034409582b7115e295c4f5871915422614638884118fe294a26dc61114a50ade37e86771ee619e2068c0c5002204ac15b91cf0a8e034419a84db15921f143e182e705ca01c412581af21e5034600891592392031452b89eb14aa28dc38c8aa1130a228c55f80d113252afe4518c18856f45643c48011018a04ac55f8b83056e4dda5c1ca5713d64bbc37e86770cf2064c22391c9144e2a844c28a3711e2225c4e98b831326338e1b58c8c957f45643c4801123920314457ca53230e27aca2e8a2725e228dc4c2856d157e232a2a3c6fd1ca219e215bc2b70dfa19dc33c846d036e2b2410442b7867a174c00c8d512392136c30c861b15921f143e194d91272303415b84e707661b6a26dc5d30bea45bc2a340d192e22802062c789002204ac3ff8d4901131bdc3ff87cb21ee2b241268ab522561e341298d9909561ddc3998257273a02246a885d303c61ed427180c501a21b6c0c885f126d502263ff90f70dee1f2c564824d156a4e74798918722561e341298d990956095c1b4861b0bfe301404489eb28ba1b6c2f88d750efe2ad426d83010f5a138c1008191001e015c04589d31f1e338c45744db8f6a136c10d512b8c32186c5648bbb0f96094c85fc77f1b3215926a4c7110e0e3daa674c85b01d92a166a48a2280231e340084845a10e06e410d8217054a0792008ca5b146e27ac52a812b00222114542832f217e289c8ac8a57231615b48438719154226144c18b711e220b0c46586590cb633a4895800f0c1a182c01f8ab0987b15e461e50878366421a8c5c9eb14aa295c38c8aa10586261447e88a30ada232c4ce83d3012a16cc8aec68505fd44ae3df836905ce0b9403891158366003a85fc12b00222114542832f217e388c38586292203148c33b505f945628cc4e68a2d1cc6265c38c8d9118ea1f62607d05f13192a1652d89eb146e295488087890bba2974513856d14ae274c38c83d30fb2260c4568b71130a0ddc607860d0c162a12889c5d3234d4406422801102561e2437a86771cea4ddc864c805205e0ac4266877e9ceb43246624a859e1e2a1489b4cc58dea19dc33c93311ce92156467830d131d211652d8a5513d604ac662884500222154878c33323e521166628845002204ac86ac6f50cee19e499881bb0366475a662c78921aa21144f59187144e28dc50089d314ba285452b856d07860c0c6629241048143564228789002204ac4f58d7521931bd433b8679266206dc0d691d6a06306cc5844f73a66235de14090470db521164f5812b00221e247b98d77066a47cc42280e3140229744dc83711a3a4ee46804845908a17da6bbc789133a28dc5008a5d06e20f4c16189711142228c5b88d7721813dce3c489eb1aea3dcc4058d511da13dce3c48011025635d476885d3067a00646a886f519d2483433c84ab036e13943b087730dae3a9c4394ed1944e26748c3808fa6e628044e9808f14b930ee09a815102e930664b8899c950b208441d88611116228c1618d1d11960d34769818903aa467a4b8c2c3061a30ea2a3c3b309ba110c2a384aa91bb0c74818408f8786023a467c303060e264a42aca8514ad21162fe8a8d0a32479c8e5862880231e24008881794b6294c7b98a548f5f38c43eb40b391960902008c78d0021023e18c8065102e0902008c7af13d6297452d8a5514a6194c0088a0106e2289c51b856d0bee038c16193071a3900463d790bf00220c0419c8a5b14a627ac52e89d313724b544b883d3222900463d790bf100a0fdc09587b50f1a296c5298a2713d6295452e89d3146e461c1bb86530ada3834465884710aa23ec496897911da224c9ed860d0c16211450a85d3133a3b4403290c918320b6c4dc81930342233c158821b1576023c008886502d202ca422c56d0ca621145708457199223743338717235142fe402812b065e1ed42fb85f521e2435485f50f1a19e0b9c86ac4f91619433e0298123010942fe17380cf2612055c21147af8f5e20142ff85dd14aa296c5298a2713d62974500918b237a194c1b883c326f214f44bc89730e4a22ac161834f119605142b6863a999b1e14576caed05cd1ebe3d785ff0f1a3332856c65308ae) (ReplayFast.packedGroup 6 0x417e399822f254d401e28085811f923cc43cb8011200e00e475582b90bfe18ac5d183692112148c4aa847d0b5e4d5c47d5007807a0fcca308d049f931e247e442e18202422417084f900ae37542fe4d8ba8de06fc12b90b09a630e6c6988d8a9f931e5c00885811706401c40b823100120e6c84792c706ca03e455480c71f92499a803c79700221604803906320d60b941758335219e0d941b08229045e0fcc82f8039001e4bf43a3807515af2b5c016506ba1120e5c27c905f001e040458085fd202e3742831c7970022418c0df946f04b2095c7e4835ea0c71e5c0088333036a417c0078101160253341ab90170ca237445d184f921112c0638a8ff516010d5e0808fed28c617f41ab84f92991417e280905f0e2a3fd429290b91d56375c328505f8a02325ca368281271a45b2803c39b239e401c3d382e4a00f401c0df82591f9248fa803c1b51b172b245e387031b153dfe3848d2297071e245c14f538366519a7a4c02703762c2a5c1c797002216045658b830d5e03440c286f51f4619e40d981bb1e92526c844802d1a760fcc5d1800f00ea46aa7a4c4f908ce148c9fd4b838b021e5c0088d491b36526c1dd8e6d17060c0452e92d5133a401c9784b83a112422c17381bb219e4a94016813100ea2e0c2fd4e6d866a31026cdc6ff09f20a046e88c97271a424c7a94d498d6e43c2620d08921160b9c0dd807b0059302e37f92a495971bf49a187118cfa014433c4581946e295462087970022160438891590e2e1c647368a570dea034433c8fa30daa1b5c01e824b01fe2e0c9558d9b17460574a1c47118e2e352437e87110daa1b5c998822904622b2a2c0c58114011c4637e87110d6a218c33b846d2732488c9a74581981626144bc8c4113a61e5c0088be714ba1c4452d85811539302e5008f7f13a5150600c8f4909ce150460585669eff289c3c48c7110622974451856d17ba3dfa418c48921e9005e4188833002e066c0fa4e3f812e445a0c2c6af1c4902ce15d8303030a02ca718c18b03c9160636f84550b023df2388c7f71c7e1c449114c4193a6294c5008a3714aa289c7188c4114ba417c4c283c925e1417e329856d296d3dfe15d83c906063302620cf7f0f2e00443fb85578aae31027f8c28d0ea1310662087c89eff38c43c488169efb00f473ac3eb1ce93b4657c8e751d8f00f422ac45502023fc273ac0ff0b8e25de01b864712ee39c628082b888ab1d1411784550a021b72718c797002238c43ff8e7120e938c64e98e3114b5391618188a311fa3fac83182f9280616ba718ca37144e1e2452e8a5314aa15b432980b3140136b63ed87d707761c5c6f740b385760f2418180b29a37346c16a4d9b806e03fc2fb85fd0a3236b43148365026246ac5c1c50124391ebe04c940084ef4ccc501401180222962101c6fd1ca2151ca3b867c82a72b242fb40898436085c13b81e48023295473a808913a60cbc10191c90f02004431586530f1219345c18a4114f629943d78dcb204239143eb86b5130a421c6c288fd1bb62c34328815f02a6107c6de8c59246a269a3d7c32f0f5d2e0e0448e7513a62e0c4f587891d8e28dc51380111b960cbc3158a5d1b9a261447e9441142a1ad48c58d85161a0b940dd945a970727ac0448e750406274c3c486530f061e040088a530d5e136c51b80110c561abc5c1924d21a92e0e52e899d13722f741e98dcd06223b423d7c6f501a21abc33b865121aa11b40af8b0d20d5080e008862b040628ac51d856d0f1229bc4f78e3127f9080e5c189eb146e1e2400882030c56289c2b68a5d14ae1c643d7420393d628dc513820300221e24328862b1b36472c6824203944e2014197801102be054c211842707462c347be8203146d3df6357870b0cee11b499885231d55080e15880110c56366c92682029707004431589c7139e27342b68f7d13b21e245c189de9efb1e246ba86bd09b539d652a89eb1cea194c0448f7f0f12274c82f8a531efa151a82fc0111b9618ac500878320f2297452d8ecb19e2260a7bfc0110c561e244e98a010ca6294c35786f519ca2974a1489b89da349044c24e7593d639d45134d9b8ada366c4ce4e7580221e243159079058628dc2b688cb130a3822720ce311b99366e1618f7e9ac74304500408981122962312c62513512ea607b8134830b06147d04b838e321f5c84a89848113477c5d48a5513d628dc3c087890112194c5c182cd1aea358c3158e411b3539163c08a7b1c8a29ca6cdd18b14b9358e3158a23146628b438c87d7130a23f482f921097070b3452986af1aea136e40283390562366c328815f1ac502264f58089146d023e37e8863208e1b5a044c789059a02246ba86530bba023c3db8b83246a136c35b82b689b7299c26d8a6097070b346ba8a5d14a61adc5c1408f859a35d43c08a270c56023c720d23514ae390452e408f8f060b3452d808f133902263c48653059a39d46a48089294d39d61668d750d7a3b4491a8e7514a53b461668ed114b5340e3be8d030eed2ea652a91df242628dc4f58a270f1247bc315856d14ae2ea452e505fa46a0b3482f51ef93d60b348f79248a49b0cec2e98fe2a3df0cec40287891aea0ac435e8d9b0ca2057c8f75249980a18ac5138a37133a296c1bb8624a48b31644d4495b83aa074ca00435186a2256a91ac5d300321b046f9865102ba))) (q (q (ReplayFast.packedGroup 6 0x2574040866f1eea339223ac07f262a44e498081b908e94a463cc8961155631da86bcca926661e644b18b712522435c2ff91bd14b54a4665486410f1e4ccc78a92910c5614c62238530a1af1e2432090d70bb61662948ca1b143e27e459889e2a1af1e3c3208645095225543238ca926661e6460f84f9281a16840fe807300fa1aac01686df276d3c5653492db13dd32a630a8ca925221f243e68aa9024a04bc2fd8eb71fa532a630a87890c821e3c31587e9266632a48be84471e2a3adc52a879912c6248c2988a1722ee1b7c36a4f158cde151a654d3330c2a1904315878f0f1232a427c8f150bb6413c1a4895d1dee19bc097930e9e2b1e3c31586410fd24ccc65484f90a02185452a8f15088e3adc77b86fd0cde19e41b481930a6240ec4e54f159fa601cc03e8aa9275d32a650a861526da3f4c2238a550a6328dc025c79912c22f644b4893111b6121c68b8ca9184212dc78a804b01321e0429890d6a6671154569532b855a06d410d5313803e035a987cb79005a1f3c12b8678a60f1fec68c510da21a1e62979c73b0ffa0aa468152ef855a086c12c8778a5bb0cc48f952db940a2cc453652d793ae0ddc5364d398ff634e27ceca6513ba3e744e141f98556107c0fc825c993729044b88a0a8cdf19bc02846f18de227844f689ad1936271a966c7f90b092ee65318a77138227cc5dc89daa58b33fc500449f893e00f2855d0ab0b3133660b68cd8a56f0e047664397a6920e5c1258364a54f164c02b417382e6426a7b1cf6315154a962ff859c92ef25dc22a803d253319143a18da682e705cc094812d0b393b1632982bb186a067c76252958c8a3b42134d3d923fa09a214fc223053e0a22944c0730b3d4a0652986e114ad49b686089eaa4cf3adc36e525186663c2a924ca05132627f44fc8b09135d49068a489eea25b2c24243878118652c2624381cf062202548968c3488e72c2472a81bd005611ca91ac50122fd1d063a086dc841f17f42fa8127041d487645184da9927324c3eb5213947236444cf520d9486277c6c889a8a3df08a437d86d6a3bf1a5c3bc51af807600e41f94225844a0d928d0cbff23554666053817702c1127e24f8a9aa31720048aa4be3807600e45f185f4a2c70aec4ea5161969e00f289fc78b03093f3e2438fcea1eb09d41af50f19f2e269a48dca6f14ea28344ef89c507020a540e7891aa1ab29b453d8a0b13ba270c8108541057643260e782e0a16f0f2415d81cf0e320b82858ca39142e297ca0789ba9a8b35143ed50a3845e2f1284ad07d0bed18965198a430c4a277a82fc1290851401e1148f750db53fa600e821a95873cc456186769f930aec89f4f979342268c177899e84ef09dc5024f318cf6096433b4ea99ce203fca3185c7001d39c601b80391ce125de01c89769b3736dc9f44d8b94ea1b845334d6b93ae277c4ee919913a9331601480270e2932660f282188f8f20043e3915498ef28044f58d01137130be4fa8a0b1a02270a5ffd0b706c909ee3bf877504f60aca409c81313e12efe5018d01137521f69ff8dcd25da1f7a2a0c303061626aa26dc303185d06163c6818488f7149423d4185830a28da170cc770fb106163c48a55144e0614529865305c10d5e9268a1485c306145298797002215b417085411b620d5c5c184db10fa06fc50a802b177d21f6197838f05ce36c492690cf06ca136ca3745418f1229545138357030a0b84602874907ee1e5c008856d13a6294c52e8a5b0ca60aec483884710fa2284496892109b626e496a819f060a524477281ef05ee52c41ed829a89b7301440282b10d7a0ce426d8f9715ca42e40078fed046206a437d916286af1e240c282e12392205a0c2c2e10f2e00445ff85411b620cbc6628805234206ec0d980d1030a1bd464c800f06ae00f2662c78905c21504197879700220e3c1738db103760e3c6cd9499005a29f41f083df02623ddc01e454185c215043cb80110d5e03440c286f51f4619e46b58cc512863dfc2319227216200f400783e1296535ae40286af05624324729877e8a831e245138a550f2e00441708d9b244e526452e879700220b841ef83e1077615042b692f113a626e401e898505760c1429592408a8329743cb801105c2150411881ad1e623aa4a35454185c22ffc3cb80110a8218ac6cd922729320f841ef803d09fe362a2a0ca570e320b8419c86b70ada2ffc3eb898511fa510462c8a15133a174c00c92350a8202248b9867509ca35ac7b14f318dfe46ba754cf75244e45826c5c5f50bfa03e431442e185c228da69dc589058e0b147f44c9988ce34eca4d4581858e2062170c797002216047e48b830f120b825c1c23120be4a9c398803d01fe0d94936908885c316047e48f3117061e5c008905f21ea401c08090d51b1600e4835909500ea428c3d382e10f5632641b082b31d524bf2851d05f21aa00e4080906b212a01d402c908b05ca00ac27c83692556428c38b85ff21e228ac4fd8a29146643e44d94bdb8ada2f6a87ac797002216047e4905f1e620ccc93190070202435401c906b06ae4254962908b00b20da437c84f9286e17fc51390f1989a23c44bc9354a1ab04041f9803d26720d8463f920c86af040401c906b212a0b8c8588ba306ad425608080571baa46aa835c071013a015a803c797002216047e4905f001e401c831c56d144d) (ReplayFast.packedGroup 6 0x14049ef407795a61e3c99985a126da13e428082bf0c8e191402587890e8a1f943f884fb03fa01dc150802c83fb168402c85990b9e18f4830800f02524e0c36f8b010686108c0fe9417272507f68c38dfb03fa460c7d592b713c12c0635c923a89f71fc43f287450c821e3c99985a126da24648b784f90a02016402585990b9e0afc32386450c561e2448884fb039201dc1528de3005a109412d93e68fdb0c2475244fb8b32173c2d08ef90c7a13ec007476da30e29fc4e989eb215e296a27dc02716024e0a15fc64100961e2430a904f1fa6173c999936d09f21e3c15f8db51552527a15fd22d057e13ec0978ef6857f0164916862b039329643f6879912c22f645558963112a29fc52989eb13a6072415f89fd132637a42458d9118b212243b6929c9953032c26f4a1b8d423cc24bbc3371b55257621b8e6887d30fa47f049198886374a068c0d114d9244e24a8444867f0cfc90946f196e21bc2488c6c520f5203e20a841b213518f62cc90510b4111d633c877904ea411a150cf7527cd012e3c4804b14b109869d38455253214c47be40d194d2275c4f793c914bd012e23a878f0f12012c39781c104c218f415086f501a238947a48d8528b24fd49ec463d807203cc30b91fd0c2635fc74585650ef209241298251156a3a8a2aace8b007613fc6ec426180961cbc3c78789038209842aa8475054200e4079861723fa184c6bf856521561b5a079d0b90bea17dc27c80f31afe4f522aac6f501a2394c33c86d70ef2411c15389428543012c688804b04c211d4150861723fa35fc9f842a1a1724e941f6426188ea1cbc107d1ef274d012e3c882610f1211d42aa878f02560a84107880f007a04dc3e98e1b142a17744ae804b088e460433d404b94ae27ac161879912c62dc4788896911b622b451b8e3d009614bc2ac863d122624644888abb104641fc1bd8113079e0d3a4aeca570f3225a446d896316e215fc4f58f11146e294c24386e1184e46dc3de837b1219203e3c4847504c215543c7812b14b618542a390b9274a45f2130c7910aaa09843c7847502562574407879912c62dc452d89771436272c4f18377226e1b7c3709143142d25de38b812b0afe17744bb4bb1946e332452949778f3225a44988963112a2dc451b8dbf14ae461c4e993db19921b7c3dc86e70dd2294c33c890d0326047416d480f8f1e11d42aa82610256203a4aec555041e098423a82a1007a296c3cc896316e227ac4e98957a26e329c36f85ff0daa42e42fb84f927a9083e23a878f154e13fc1078613094e15ac6c9480f94d2275c4f78a6d25ae40ec184897503261b7c370867914bd09863c784750256185468c85f7217217d413084f90d5703cc55487e327a9155623a93a70a6215541f183911a7a25da2aac475274e14c41508789101e11d49d385310aaa1d0c7be455588ea1fd41f58da7007914c630a870528150a8623a878f08aa1e4415085550a6217fc8fe93e70dbe1e644b18b71006e04ac13094748cdf1eec536453188ea1d1422a8037007642e42fa85f707da13e429893f48aab1e243a28475006e11543c7812b04c2203c3fa92e90dbe15543cc896316e215de6b189ea8aab1e3c01b847508aa04ac1308a5a8543285423a8555260e386c3cc89691262258c5b88a5b14ae1d141f284550aee17fc8fe82a127ce088c38082891b6e07144f38bb113d915de3a28455006e00ec23a90b90bea17dc27c93f50dbe36fa2aac4750e8a1e2401b84550f1e04ac130880f0fea4ba436f87990d56296a130c61504c242e49d284710412218a23ac78908ea296225bc6590aed11d623a87890f1e191c32284b703824bcc01e44b78c8e191401e84b7142914c629290551eea19d40408b0e896f18ac320878908ea386c22a8d3914b61d1425b879912c62dc4298917d0bfe47f42f687bb04461b7c36c44b78c8e191401e8a150c56190423a8e1b266634e452d879912c62dc43a289eb0a6212dc2ff85691b3512de3c786410c8a12a44aa878908ea4ccc3cc8d3914b6258c5b887450c8e36fc36f938312b911d63c48a590c8a191c3cc803d096e2584555896316e218ac32086450c8e1e243c7866f259a32a422392db1c363b1c4ab872f03824a4499989f913c6430436f8c51001e01e42ce85db08ea4d2a25bc6410c56386c654844726021e24320862b12c22aac4b488db12c62dc432286470f1e19bc9668ca9088e4b6c70d8ec712ae1cbc0e0929126664ce436f8c51001e01e42ce85db08ea12dc4da8325280d12de31584871a2e12dc045855500ae1de42f9948ea673430402589e692af1e3c3c486410cde4b34322872f03824a446548447266612a428092b512ae17ec36f80e3261e1e644b1892322ee29945018ca513d94c3e5028a6d194a27ba96dcca9088e19bc3c792cd0c8218ac2bf933314aa3b1c50a85dd25b64c0602589fca5b71e64355879912d2236c4b1889516e228dc4f589d327b638f4614831b0a160dd4122890c9d8f287c0258a4099531914337872f0f1e1e240e09291259a1904323917d1d8e32a2948c61723fa184c2f68d7f0aca435e36c90ab84921de2654c799095225540fe86ab0dbe31444aec00f215616823f6ca0513ae07244f7466f8f12296465493330cde17fc52d94db0f3119be320878921ae45f43c78ca926663c543f68db9252211d42ed8c6d0b3a)) (q (ReplayFast.packedGroup 6 0x1e243a2800f27064f1438a825504b609640fe87e50fe2421495482a105d605c42128c8881a31f948e7408381a21e2403b82170f1e111c025846f0352020c69c8593053e1d0c134803c853f03440d48217053e36a45fe91fc853f1e2403b8447009611bc10b878f010634e42c9826981fa17dc2ff941e81a31e2403b8447009611bc0d482170f1e020c69c859308d61e644b18b7101a208b436f910d14a508b663393e727b106a610b80830012012c03b846f088e1e2430a85f7260e34dc895920b0ae6014c3c783490b8a13540d4421780ee111c025846f0c8a020c323803d08aa08b43c4864104d21e3c2c9879912c62dc4068896115561d14004834307ca294c88682170dbe47f42f693f6842f111c237879912c22aac1a1896316e2034449185dd221a194c64182170612276437089dc842f111c237910d0ca642cc12281930f32258c2b488950afe274c0cf863d054a085c0e28cb10a260dd4486421788d6118414f82152782085a31ec9c30dc226fa2b4c9f113ea15a44f6434394ae18f419f86e114b509a602586450106191c01e874512de482a116c6450106191c01e84550c82002403b804b0f121854916920b0f1e29648c3846f0c2a111c53f92f70c7a258c36f88950f9e01441b481a913a6135416b8059069106a61a08a590f6e29fc31e86df0f9e0da48fc80891c3209a44b34083845a020c081d2991771020e3c4804b00ee11bc116878f08d611842238103068639d400781ff004e164c3378083035119be025807708c20d0c00781031cea08b43c787890f221aaa2c9ca7114c629dc3708592835311ac0ff812b08de111c3cc896312d2248c5b8893101a219bc38b8cdb038a4fac96a85ff0352085e26a859c835306a410a821705560d020ffc1ff27b11aae095846f08d6111c2e78e151ec600b400c8b9b1bfa258c4b4892316e224c4068866f0e2e1aac02c91250bfe344432993170cd6067c99093691b6e26fa355cdfd12c622548c386ab165a2752355cdfd12d224c44b189231bf6461c32993170cd63b34990837726d119be74586df22ee27544f6895714c90d0e3c8866f02061e24025807708de1e3c2358461088e3b44007803d245e1d140fe86d7158a00b40b886df04aa09640c885930c7a4fcc5d58343083d19be3c8804b00ee11ac70a802d0b9e1e242378103045a1e3c2238ed102563d8c00c803d17364f9c6fe8dfb0dbe258c4918b7101a245dc4ea89ed1f562992081c04b00ee08b423584610c2a34642fb86ab020509a63cc896312c222545558ceb067e501c0cf898d12e226ba081c22d0c2a4c1c2fb80770f1e012c235846f088e1e24081802701f2385409282690f9e1b7c2e2863d13b627cc5318a6b277a19ba31ec79912c625844918aab067e45dc51d89a113ae28144f7809518710cfe19f89d4820700b42988102845b1e2403b8447009611bc230878f045a4a54323864515a61d1400793830dbe164c3cc896312462dc4068917713aa27b453293911f55164e4ed89f314c629dc53593bf22ed15a6370910c845b1e24320804b00ee1e3c3238645245a4ccc2b4863d281a1854223846f0b2616743db8461045a2aa49ef4593a0c2294c52a87cf0dbe164a116c46108de111c2ca84d5068208b44ed89f314c629ac0078a0927060ef436f866fa2164ae2116c03d0f3225845558963112a248c53f918702ea003c11693830dba1b7c2f9813506d219bc0c98bf11c32259c19f910d229119be33682d513a918f63c48077009611bc3c7844700a21b7c5298a550b27443452c45698c2a012c23086470c8a385455487c90fd24f7a03bc04b0f1201dc31e85ff23fa184c30a878f0ad225242c9800b00f2167c2e2866f02563cc45d98c2b12221d0c2aa49118ace12ac4884c2b80f206d480d8c8b06d24b2c4b1896116e22aac3df92c9193627d25d9cc7f23e919be22a92992355164e3c8804b0ad2252403b863d0f1e185430991fd0bfe1e246b1812b17723cc42b38c2b0e2e19bc26e8593176519be23e866f14e2298c53b8a6b105f1b84329882e8cdf1e644b1896916e224c43374bb39e6225542708911001e06d411382e904020642337cbb30cde3c5c343466f94be29a4370866e976729945d98a6c985747f430b94c3001e12ac0d7822709ba2b146154d638c2a34e622a89189a2f064c9a445698f1201dc31e86150ad224642ff941f14b1344653089ed1b6e2992658c79912c625845b88aab1a224fa46db89c713ce264465894469a2329044d389dd0642511a5dcc03909fe45fa5cdcbb914e12cb64f68a6506ee451a48cd2991ef915a63c7861323fa012c01d803708aa1d142b3812b0ad22464596800b0f22254c05484ab0be24a9c26e4b2d807600dc22a89190256088c3a2804b0f1248d4935800f0b8a4e0c255825904aa2444a1881d907ca0d0410949198256012c2e7859f09ba01cc91a8791095518f603b804b0f122a9c85c85f50bee13e48b7863d255236d47378b2f005a2464939800f0f1e06bc113812b095639fc9618191242a13840e28201210a527c970871714a629644aecb2d1e29246601b8455020518f603b895d009513ee25584dc80ef4f1403b42bf9f1e29fc4ed4077a6661904025878f00ee4aa46da8e6f0b424db428084f922de24640168eb300961e244888ad30543003c111945e83fb00a40138b9b0e2a) (ReplayFast.packedGroup 6 0x20c025879912d224c439e871713ca28ac5148d210d0e122c0fe81c881071f4c2ee879912c22aac0418a54811f177402582a10382312c3c780110256289c047879912c22aac52a87d3010727ac500815301060b0c18781d505ed0a860e0804b05423b443a184ff154a17f454680f915ad0a8600881c105421d0c57c803d1ce203fc2e3800f292a2b92150c01103820a8401e84ff1dba155a1dece31115d0ee6657879c85470c2415143b1906e20cc40c829f012e3d3a1acc0ed06a50d0e52d89eb166228021a0c1b906620b9219fc7510e9e3ec482c42a38576481a150c0ff07d6425430c85f6853f20fc55b8097122d08de71d8237069909a622b88ee84c33ca4513425b92622eba116c791146d085e1b88e9e80231e440088a3682eb0ecc8b781d9236a13720a9c9eb077a2802008c04b0b4a1e3c0a984550021054e0a981c108aa05d439d835914b606a64f58a0105862a0c1de8cf112c505d62ee804b0382054c3c78455144e05d40958a5514b6295c12f87d30ada1e644b08bd912c62aac4b48931129e2dc44f58f1116620b0c0d489070cb2196c116821706260c2418a89b913a64b744ce422d8e3614bc24589170ea61a3404b81cf111d085e1618cc107a243320bac1750ada1e3c22a879912c629544f58a530ca63812100cb0b036e00b20a9c153189628020a9c78f038211540958201006e00ec3a286fd1b0a4f9c92b93f502a508060ba878f0b4a012c22a801104be1f4c2ee80838ada1e644b08bd9155625a44988a5513d6294c04186530b5e317459390fe83fb0c3c3d0896912c224c4555883123a507668b792788393312c4fd41c18c8e191401e8641146e05d422a864100961e3c008825f0c5629544f582c30f3206a62b6896312c2241c5ec865b1dfa1ebc74441958dfa4f4c4314083810629520bcd43f0f3905d60258a2682e30e0c55e40f398de273a051d2c513d5020e245848923a501de52a8a27142a510451b4057944e313451b404b80ae1cbc025878901a2028c30b91fd1afe01dc3fe817080ef028c8fe80570e5e185c6bf8e8b2986020c966807701e6003c1da86d7208e322a079c05701064b3448c4077814647f402b872f0c2e35fc74594c30bfe020c03b8789009603444bf92cd04c203cc00793d50f1e296436b81e514fe411c124879d12c62dc40ba834104262f2a0bac09d22ad03ce3c4804b00ae034404180a30e5e47f430b8d7f007a158427f90d681472a9c041807700ae1cbc079803c8107012c02b897f0106185c0e4408380ee015c397835908aa00dc025897f0f1242e42fb930901064aa41f6859d014603dc09281a9001d020e22a803700ee17dc984804b02ea065404141758f122962041c04b0106015c96680770bee42e4397878f06b211542378447006e4c24071897f0402167497b80a312c6258407b89231556003c19f8c510dbe45dc987408388aa00dc1f680778f12012c02b80d100ee020c5694171855e1dda041c0570ffa012c4bf872f05520f940fe877d0c2e41042d084cd0b3901de56980570106115403b87890096015c068897f0e5e4b3495487e503fa02046da859d099a1dd43be8cf90dbe0a2c1a2878f05ce4e4c1b4817113e62824535891f138105c66f38974814735fc01682a31bd901de02b8ad300ee020e8fe85ed077101de02b804b0f1203444bf872f00ee07f470a80570e5e012c4bf878901a201dc0fe92cd02e20ec40bc846108de191c0ba834103821e3c0078c510dbe294c52a8653010633e415381d909a20862041c083014507f66bf802d05461dda03bc78914b2191c025805702f211841008175259a05c41d881fd0fd611bc3c480d10e5e085c3c78076842f012c02b897f039108069058e1521be003a0fec97f0ed60a8c628802d001e38540ba81c082f3015c0bc91fd0bda0ee456941c99afe1b2a03bc34107621e644b18b71112a1db402c81350be61b74140827d0dbe01dc3b241c181ee3b820bcc17902e2190431587890096015c0688e250b4201643c781c882f310dc025417182f2015a081c2d71355033621280cd084103f62e78f4681a31a9c0e040a393b627cc5318a0914d640b44e04083a5ee3e74378896280ef084c6a7828880af012c3c4807708de11ac04180d10f1e040c03c81711a7204ac0fe8201042e00e407e81ff0bee41ac02b85ff0b22028c7b18c2b0035085e01e8da90e8615548fe4201809601dc237846b0106040c0688171045a07f60fe871482e3002430a8d3702e1040e3c4804b00ee11bc068878f010611ac2308103042e096c100871704d239d400781ff004e089c0d787910fde064496181c5242a44ec8cc8a5701c60a7c4f98a6314ee28243708ca4853f25748bd8a6484d301dc04180d104b6040c01e420180ee020c068825b00961184235821702061e3c01e8e75001e07fc3c8812b004e089c0d78ac505ca0bac0c892c30b2a08047b1425b809611842358217020611bc01b84550e8a003c9c1871504b6096482682eb0b2e17da10bc04b0f121854983949f1eda4aa4554800f010206a617582e703560d12068c083009601dc23586410c8a191c0688079007a1d140d4920b1baa015c2f980f7005a37d40fec25b04b2322a0d4d1fd0bda2ecc6fa417180f2012c30a922d293e3db4905817517522aa2068cad3009601dc230846b01060344323864508de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc0b68019066e037403880cd05723a0c00c8337013a25dc0b682b90d32005410842b98356243c01e421180320cdc04e900b01b90056066800d0f261e443c6864f002a02249458da2819b192c0088650817f02fc04e869912ee0e9406684111af9033604e897700320cdc06e807100fe1a640fb800f02da124401e82a5092612541d280cd0ff620043ca40bf80320cdc04e80dd00e201fc34c81f7001e0e9405f802d036a008415588af0d5a07940bac28504fa360a05fc45f09c6137c35f855f2456147c3e7409d866e05d415c83a517f60b9405d8207013a107a04fc7cb0a4e188a04ec09d0142027c34a81750d82030c05f8699020a0cdc00c879107ea0a941418211004206ac016800f08be1bc627b946487eb00f41fa8497071e0d941148231005a003c22f8da48d9748dc0074699866e01ec263c16f1b190ae604e81750d721a5435f8791102d027605f809d00fe167c95485232035027634a81750d82030c35f86b9017e0cdc00c809d213602ec5fd820c8187004400a409d82ea1b0435c92a30d7e1a5405f8337003200e401b809d02b605b40ae8d8d00f619bc01580c30982131c25584430d32149c00691d705722e2c31046ab8f3229e234cc15b0cde37842948aa90419030e0ad866f0d821afc35c80c32796117c26f851f0a4214546f0820d074a1f3a061c15b0cde1b0435c86bf03ee030c26f916f0a3e378410640c383ee00341d98c031bc24bfc1b480c28a9f15bc2b68a34841b296452b8a5b14a645d461341f783560e9495e41758d2a02fc19b801902ea00e4050816d108a44740fb800d22cd07de05f833702ea05b46c6807b01421a5400c8039212e05540ad93cb041a022427181b505c6110c016852106c235da0bac695017e0cdc00c86991b1a07dc2dd8175007a125c6f9854f015600245fd81e504320ac420e840f0fea205a0bac0bf03ee1a5419b8019054a22bc10c81ab02ea027c74146998d2a02fc19b801900fe01c403d80bb0d324f2c10684e3092602aa34cc00d0356421c5f8803d0156125c8b2420da796117c586802d0556083234ac0bf066e006435686470d2a00f424c81f700e21e4c05546958d5a0cdc00c9193017e02740ad816d001e363424a807b09ca138c28e866f961a3424016464783ba0a9410c4641893217062af84e0880f4dec2368b488187109c2e0879914ed02fe20386ad017e030a2e0d17514a6295c6138a58880f0cdc05f82e7080e173c2e98369074a0044965842792c62dc452d91750f7d101e00c8337017e16ec213840705da0e9440b45bb8d722112213c2b10d7e101c4574409866e2fea203c1b9017e0cdc5fd88170d7e030a106cc99040700ec01b82a504322eac20f41f7866e00646c684e509c605bc28e81c1961a49fc016417583ca00ec01b864681870cdc00c82e70186086420c84171aa236342e581f70f2a006419b82e70186086420b80d7054a47cc5fd901b06d20ba40d5828b0562101c20c8d51223a36340fb81c1007a172c055800b02ea374c80e41c18b96022c04e815d0f2a003c00887f5251610fc22186210e2e11f426285290dbe080c5368a65038229da101d1751a4a08341018c5d147907de19b82e70032030c10c841701ae0a9417481ab203607dc01e809d0c82003a0fbc4990e7e1a6a061c33705d206ac173838f20362fec00c81f70186444c6c684090f1e077434a86992516003c32283f5007a109c2af880709c214946f64409866e0ba40d585ba81870cdc17481f703560b9c80d801902da102420d8d51018603742e585c103ca00ec14287950022192c3fa45c1866e0b9c1d183a1071e3a9c34a8ac48187006406185c103ba1a6401e855f09c917060f2803b050a359454585c10c8f12ac00580aa8b770cdc17383a1071e3a9c1d181e5050a2b120bac3370c8a0b9c1d0838f23e6006415882a50832105c01e8d51223a035c6c6855f0b7613840ba852523ad191604e816d1a99190624a928a8c7b0c8416091448c231a8433b45ef865e37aa2d7c6b50b2717348e240e181020cd42e891fb01c1164648188a91a0115ce1d288010f9515a60cf8b4d1696017c0338f888aaf0b9c8458081238507a61c083c9183609044be8897114620b416a81e91f41155618c83c9189e228c12044d59eea19f40dd81b323ae146401644d1817a170a09dc13d02751336519892714cd122e18689a488ab1bec6dd8776886f06ec33c43ed8d4633921f2c9911f92271a1e8c9af0652264a1e7c6e71f990d0e5578ce6854305b43b8429f8d621592008c7890021031e9be80c6841b29c4535882f14c5080e5188a2d184e28a2008c791002107063298cbc810731dc52a401180222962025cb47112a346c2c4401183820a8402587430022020a0d4cb711b7d020e27f82c90dba2ee40048232809728dc00881a90bde012c15080830352296c0e080110f1e289c52a81df0ada27ac01e8a57058604dc3cc896312d225845b8890712622aac5ec86590cb60824101871d053d08267888b2320fd080e1618d3f106230f414f8ab703aa0f3c04b82fe8353020c1508a5b068606a43978a5683fb1c749f241df8ffa08320e4c2c30c2104ae0c781de811f064c6714083946e0704150804b011e1cf4095808325ce1bf41018863056e19dc53f844708da1e744b18b47144e314c2ff82088107312c047873d0542) (q (ReplayFast.packedGroup 6 0x26143c1892e8efb0af45bf4773a04a18bc72447718aea18bc663476d8d761e2c0b94555857615523b5c1cf060a0aec04a912d18d2445a3b2c69b0f291d163838c4485e3025c1788f208e87009c1148d828e77200c6d041738ba200646a8833d02e600e401b90970ee621cc39bce3104351c2e04b8af30d1a1a2c38e8e768ddf0b0c4fa46ab862e0a540cf83c917be0aec63c8985174e071c492889711960df41bf8f1b05b2195455c4699a50a167a34bc08120dd1a5629182eb26fa165c311466f98fe04cc33e852308823cac016465198fe19f2168c32b1e1505765b88b470ade400c3dd8589048e046c28888331042009442788d3127a1944337806905a20574483466f800601148694651968e15bc2c4851108ae1bba325c003008646c47a085358a6a13b2323c5230c4d191651b8641940226744b889ea8b83355462745bb9402297452d83c91a89157e62c88fd130a407a2a7d063146d13ce6ca801109b113c61b2835f02ae3fca26cc4d90a9e288a26dcf5f20f24bb226cc54f1a51132e83c8df681df03bc99444c594f640843eb4485839e121438d868c88133d748b48360880f2f7c1e4921d13090fd69118360842321f44c28c71054a41e452a821113aa33544ec42a593e227b45da89ee84230a9443e8985112e461c83c8a550422280c66a8a06877b274c50083c909b50a964d489a1133e268c4c8907919a90a869c2802c84230c6472d42078ba24a22101c6e321f507e60cf86e1130d07de2408485152d02c615d892112522aac440889d222e07c405882d883b3295c52a8ca114b9070e8ba8a5a82eb0aec839415d9f2a1bba067ccd7213202fe63f9008813b05740664089946636542c64087892a118c270406f805a2de4691402180320cdc323801505624a5c457803d02da008401382590496095c0db81f9085246cc0ad85cf01ae021c8ee806f0d2e1314977406f89c21d8436b4021803200541588337252e22bc0ed802102da00b40e1806f1d5e125423184e101120a84214815b025e035a044c7690c2101be19b806f0c890086014802b0ac6070c236870b23be138200ac337003202741fa80210d5a191c8c980cf005a00541589297115e022401e816d01ae01c405f84951d5d02262b186410e6e14943bc4015802a173c1fa80cf005a02740108019066e1ab4323808900e2191401e84071a9a126432081d90a4a05d410c81f7071e3a9c36c801900421ab419b8647011201c4322925c83ef0cdc044807105cd05d620b82e681130fd4067802d00420cdc00c86ad232602240ba8495001d05d6010833700321ab48c9800f002a006401086ad0b9e2d240ec8912819f0084356869480430fd400a85cb0b9e174c19b8019040608440ba84d90996081c0e0802d00e2033c01081f720da19ba103c33717f60e9419b80cf040e0a9420f828704fe360a103c07103ee003c06780c3074a0cdc10383bd00721d1c554820d89ee1b52103c07103ee003c06783a5066e00f427892e3040e107c1dd803d00b20e9419b820708521fec3248df90aa6289c38b854f29a217fc2c588ed168e2cf44b187df0d5505d610183a507ea00542e585cf0ba60cdc00c817505560a94016840900e2033c0fb800f041a1e541dec7fb07ce108a0bac20307ea0cdc00c821902ea0ae2108c3a507ea00542e7833705621afc6028bbb258241a428f8622841b117c01e84910b81080e00a85cf0ba60cdc00c820308fa16ec10682b110e6071452c879912d224c45298baf14a9080e1fa83bd040600ec00a85cf0ba60cdc00c85bb04210fd604e833700f605bc6a643bd866e00642dd8037002a173c2e9821184220ae4158820d841a004440b42b9866e00641de8218840700542e585cf0ba60cdc00c820300e200f42dd81c1054a0ae4108c6bf04210ae601e80cd0432457c13e82b90ac61de429284e0857308340ec85b50db1080e00a85d309e60ae4061803d013a006419b80d7054a080c17188ae857300542e785d307ea006419b82b9002a173c2e98651017f0cdc00c932b017e00b2279c019066e0ae400a85cf0ba6033c2dd81c109e6083435f80be89e7172c06685cf0ba6006406180bf03b2003c22f85f50a3e138205fc0190ac61384044c45f001d005604e83370032037434c897700fe01c40b680bf002a13cc15c855f01121d0c39d81850186192a3a1c4f3013a25dc0b68019066e1ab4323803c8e771cec325d09709c62a2c28e932b0059022604e8019066e0374038801512ee05b427982b90abe02fc03f8699001e1254221864b01121cee36083f4811302744bb8019066e03740388699002a13cc0b682b90abe003c24a8443007a0a9484b8089043206d48af827d005a148436c464b830a030c2fa9171212d157e74185c289e7005404e886b0e76005400c8337013a037403f86990c9606140618743055600b42af84f32746139a3a1c73b013a006419b80dd00fe061406180710d320864457818b001e06d4248928b00591cee34c80190d5a1264272855f005a1a560da82ab115d192e01d809d12ee05b419b80190c961b046a8880f083a4b1c64c464b817e027400c833701ba01c403f83f50c961946422820c8c970cdc00c82b10ac2086445784e50316124400743f58d721afc1064015817e027400c833701ba01fc00a8df30d721afc35686c10423030c1064015813a) (ReplayFast.packedGroup 6 0x2cf43ec933692cf441453389df14de294451986530576259a2ddc78d1bf216ea5cdc6d70a961b6a28dc6d70dba146c2814b8580fa04cc2ce4b7fa4461ffc30e9074969b174419a807f01b912ae2e980190d824b646a5800b22d600e42558a8a959b289c4f58a55058642b2203c78d227e1884042840713a51fde1b2835f02ae0fca21dc71920a5101e5138347227e17fc5a68acd0c421ffc3fb84d91bf229145008a57146e297420382bb06063fbc5bf83c91c222f7c04c8097030e224c4c18e85120a3d042f280eb0876381a566ca27170a44fc31085ff0f162e6c6a8878d14aa28dc50a8acd174e294a5cdc78d17352e9e35b8e4c9737289c5c2913f0c4202142ff84d915b3274c56c8a3697170f245004b858f1244fc76f4b7f87922cf43ec87191c152d3689f8a45227e18840428a2710021e2c6d98527072a357c1dd83e30672188c0968429056229542b78a5d14ae274c38c82bb1dbe1f844c288cb0ca62ca45294b4b939651044e74b318c2e0612596c36128e2049c01647c7872a462c6d988010f8e1c0c6af4b25830a28ac5248c570bfe462c9504b23857644f2262c4c514d92c065378a0d138a34044fb4af3976e4292569c23106c92ae639283d50fb12a4e32c8e5e8d9711bc58044a18cf219dc0dd8b84893f1a8c8f9447b987e25ca038c32b15e601c43658b2315e6016417880150c9a2ae47ba847b0dbe1284221913304b23fd4349878b0dba2a4c755936d045e127a549c19315a613645138a930f3223bc4b18b4720022c92591caf300e20bc400a864d15723dd423d832b16460b92592ccfd148d2c8e12c81ab0e2a003c28d844495ef0f841af4af386560b9a549ca7114c6261c5498a1c95cb474413f94ac95a729dc50f8a6514621e6457b8e92957300a401383a300f64a6c38a464d8c9a2ae4554464d874a0cac3268ad3074a0cac173864d05e249545e14ad397f60b9403a8259005a149c5e14a4f92c223e659e8bd9149e1f6a326c7c30ff61e2c1d282f106561e4c17382e5219e09640d588f90bf617dc28d864d0a9237540168501007a03bc00748f994b237e447c879912c22cf45ec87db07762e2c527c3d3264d23e64d48a4311f228ca178c32b0542149428d85271cde0bc41d282e50356003c489844524ca1e2c8be42f1854214942938e6f1692146c19586df15e60da41c78a4f03b606ac174913b15a61e2c3c7936d0f260bc2569c6a90562084a527caf3071e0da415085251692149c28d832b001e244c2228ad324ca01fc171801d0f16293c3548f98949f1b7c3c7936d05e32b943cc896312c22dc459e8bd90f7a29cc5328a4f148229ec9d48fb505e12bce19582e705ca01e40d5800f0f160a84292832b19ae146c48985270b320b9c03c82e50356111493285da85430cac6f58b0d05412b9653c89a5149a27cc51f862f0aea351c6e64ad792c625845b88b3d0f7648045204ad386560b9c80d8c7f0a4a168255cc0291eda4cb2277c1c509dd2abe39686f90ef22a9e28a86d4954b180c5194a978102168251ac0370466489c1f084248e6f1af42e8801d0e6e08624c3ca2f0c0629324bfc1cf1a0d0bc668a85750c5e407c812892905e22a524bec249056925de53493cf137d25c616189e692cf15bc7bc495da03e2c948124957a3fa4aa24a4c6b925b924be8fe8c1e92531f5c13987da924f221440a80e91b89249635c8bbc923f1bf4488c7c90cee22de2918f6a8f671d34201459b93fe3c644db455f9146232c329859a849f14942cc40858f1a28dc48f855f010a093c1cd807919160b9c0dd87b31a1a16722afc39b116e093c3fb89271bf2297448882e7219e0d841dd855e923f093c3fb8927010a200445b839b124a0eec48f8a5c924f021400580091a612496042800907362e2c0298d412071247e6fc891f0abf1364522855f1339247e005800900f2322c81c802b04b2092c1cb84f101f60fcc01d85030db1021612787ff0fee22dc042913f0f161e3451b8df909b224664ce8d4703b1245e5128a2d150a1c643b949118f4e093a447c8fd00ed02160428bc7111e2f1c55480810b3922fe0408aa8911f093c1cd87b3111d1ec62cc859d0a4a29f2042c24f116e0e6c3e1890f207a0214063c2291a190216063818d0496021409887a705cd0216042802d05ce40e429187b10ced093e1cd87cd117e093c487c615227d22fe1cd87cd10fa00246be8027026240e2127c39b0f961f34293887d207a093c686802d018e04c40c69038916f0e6c19a8cd705ca0b9c89f807b00e222bc125802d116e1f2c29387cc916f0e6c19a82e700e20b9466b913f00f622bc0c6800f049600b43fb88bf0f1a37e455484f70daa1c5c3eb839b066a0b9c03d8cd715522f1c2ff878d00b222da457c39b115d22fe3fb8a5c916f26144788056915f48a4847488f8e06155a440cdf3151521f61cd8b2890e70eac3e5486ba1c221161e78aba905f0b6416a811b048e22da415c313039e453a29ccbc10e4614e4346480f8f0a1e0463e87d5270d1fc637e8ef285eb258455581cf062625a449886890f060bec17b81470cb21a3475e8bd910fe0bd404a80971ede2adc78f85368fdf20ac65f47eb917e241a3f4c1991cca241a3f2c5e90a0e1eea11cc3551a3a08e410f470b964215d46108487197e18c438547df8576387a277c6a909dd1ebe0e787d905c2))) (q (ReplayFast.packedGroup 6 0x2952079c78d01e507c6452893110fe22844918653135e073c61a819f060a096c0f84351914a24c443f88a11246194c0e78c35033e4a7c12dc4b1166503ce5d9804b0d761a9435e891101e624748c3825b142e28445098a19269615d43298f6084b7244452980f3123a012c35286bd04b6279c4e789fd136a0d4451d425b81e624748c3804b0d4a2ecc35e89110ffe096c4eb89ef14922814920905b0aea0dac44988ab11920d3410e90f70dee1b6c2ff926084b7244402586bd176603cc48e825b090e194c61a89b7135615d47e7425b925a225412d857513a2166c4f4425b9266240461040f380961a945d986bb0d7a244426c80f3144628a450789b3145648440e7848704b623fa079c04b0d7628543ff80f320ea17fc02586bb0d4a1af4488855f13aa458c4dd8a391406297c5e78305090e23ec47f890317b62d1c44a88db126222a40338f231c8e135c858455f8ffe03cc83a85ff00961aec1a38bb309b21af43db8457251a23b447988f717b22b8444e855f18422d2c1fc89b48abf012c22b8bb30d4a1af43ff89d7140a26f415d8e2b1c8e150436f85690a0a2c5a079cbb309b2012c35286bb0d7a24448c3855f0b2203cc4f389e31fa227ba079c4d912e2262426c8591230e22643298fd101e627f244cc457230e275c50289bd2482416c1b58893113222ac36f834d0e5e3bb22c8c9ed1472285c52f8bbf18d230822afc04b0d4a1aec35e89110b22244402586bd0d4a2ecc26c86bb131213645928add0abe261426d88f11f9e2952592c9df14ce27dc50689c50efa29ba2c8c9bb13da280c5e7859114bd2b7651c89e7139e27f44da877d1475262650b89cb13c626c44fc877d143125c651489e5136628ac4e6877d13f524763ff8b7f182523c64e88585a03e273a1f2c3e513c9104e4e68e630825012e37b804a8ae70f9c2124413945628a420289b284f727bc4f18c1713c9040e59289a080971ffc3e487cb02661e2c0258523005a09341298d99020616147b986da8207148c0c2862280971e243ff87c90f96040c01585051d32186430e851f0eea012c2b9827b14ba1e242b9808509b61c5c3ff87c90c3a1e3430c84d91bf21e2c2ff89110fc226144c188f111fa24142098a2b1476297c4f78a491dfa16c404b8add0bca26247204413810a1ffc3e486191bf215cc26d87170fc2261430e84d91222104c4b88edb1471104e4788333010a1f2430e8afb0bfe104c02c8c4d144d104e6bb82e880971ffc3ba87170f1a13643c48df90f160da42ff8911176a36cc20982b1082e1ed4025862594ce28cc53786250ca64934758404ba30e1e343c5891d13ae28ac51d8a5f137a27bc1828ea107a6012c8c7491d923a27544dd89ed060a073c1e9931f1bed24768c3878d0ca62474423890716a2240444989830fc2398c797858b08a201645db89cf136a279c1828e87159e3b0a5dbc78d1dfa16c423e808b176e493483d4bb7a626175a5dac13304f6101c1d741038ffe1f243e5813306d200b47b68b572446094c081476d947618bc524455fa30e225c2af924082071ffc3bb8717230e1e2426d878d0f16244485f8bb30c4637e42e687b50b3e0c048ac80590fc2261444b88a302061db416b898f1392313c4e74103a30e490456d810297671e2c3ff85850309244638386af0ffe244245bc8b70f912ebe1cd900506ca014c09188ae97531ac47bf4b2da3962eea3e6c52718fe2cb234ac62f1d95065637e8ef1032a1a5204fc09f0f9920a604a831118b231a4714466f905219ba5d3c07b1db12da6006903096bb057c0664b43874a2eec3b3905f05cd2c5e3e48e4b0f9521f615987788d2b1a543e744d590fa1bf48388b29162e04cc26a496780ea003a49ac713086d12fe25f92b2913f433c17345518aa20332422c335248d20ae211842904f20ad2337c6fd16521f24099802d04ae19bc78348298e061f243adcafb0eb3148c3f847578a9a34aa036cf730a961b5a020c0b70172010403645bb8e3652943a7452d8ca6195c0eb444f918a25e48dc90e310891016182889e82af20542278aba81631bd437c8d7f0dee1b7c38b87330d9e1cc439687570eb21d6c366872f007a055c0a88405016229ec5328a6d105616ec4ee8a6d14ca05441dd84290602227c4e1852d067229da296c3bb14ca29b44ee8301113e270c19b89a705762da4a39939705ee02340e28829021645dc589852d088e064c5188215003a17146e0489f85762f8444f8ada9057194c53d836507de27d45b389c318fa24c4214832f114a20ac53b40b181621cbc52e40b18e5e1cb437b8d7f0dea1b343998731007a1be420281570d9e259c2dd81510eb61d6438b86df07760f842148ba7230e02c45ae86df126a44dc4ea493586021c5c36f8b43126a0ce49f749358e2e1b7c49a86df226e26aa49ac653126a4c5c1bb8cec926b383c49a40b1860227b44e38b4313e60ce419d9185135a26445f081cf01612e9e38b86df077651a40a881570bfe04d497280810385259e0a881570eb61d6438b83bb0b760f84214830116ba259c1978b4314d5259e4f786df263116ee1b283ee880b1d6c3ac87570e2e1b7c63f92e506d20eec5d38a5b175216ec91384050f6a259c2e6873726ed259e0e1896697530e641d183ee974f0da41dd8ba9161a2e9a5d4c36907760fbc1cc8ba794b61ef44bc8973104e) (q (ReplayFast.packedGroup 6 0x4040d488dd11e2296406187010dfe23d42ae85ad0f32258c5b880110f7a1eec1b485ff0f3223dc31585f714fa03dc88a82ea8abb06a400886f502021c047ba86df0f32258c5b887bd0f760da42ff869716d223dc315855d283217da2d6c4630b5923de4b08b3d076e297247ac8f100221e522b4c56925e123c646e8a5911e2004452e48f1820227ac478831506260c3c0d486f50f321b7c4b18b710f7a0da4500899d00e226e2478c6df0dea1e744b18b710f7617fc4b08aab167a25d41b481a91eea0b0c1e98aa11fbe2e5c6b8869714ae289c476c83f041106a647681a90f162962476c9d30dfa296c08089eb0dbe449a0d4c6f50352295a3b2d3a9272d06a637e81010dbe29540088a5d14b627ac38c8aa10352260a2dcc56d12a1040608085b9227d040652c88dd00221d94080862b1eea1b7c47688f11a8a1ef44bc8827266923c663080f906d21b7c478815f077223ce7bb8bff007923b67ba80f9077623b4478c36906c123b646e86df1f5116e60808f7501f21c042dc48dd8dfa296a2dcd1fd0bf63ddc368836706ca3d5c0af8f4b0b720332080c7651eea03e438086ff0dfa1b7c9ec913f02022b4c1b4922714b6296453f897482033dd407c8b610e021bf49a08101001e31fc09891a08ecb3dd407c870111da1b442fe870111da1b3c7ba80f90dfe42245ff8011174600f45be88dd1eee153469a8e2326fa44bc19786710ec923b660594cc91bb004480b86ff235e526a080d34109fe17f40938101005a424c00748af8ada2e4203cc1311a1a185403c824b115d233e1d28bc30f9604c455448c9a236149c3e548ab80fe446c196900923ca3432452c31312d2258417a893115562f648d38c3501321e043c189811d5a22766b88842913311f42328444840f228c059414f80fa185c2ce40e180fe0cd400f80e1029e1e346a1847119ae2fa4174414f969a0cd42e88c95029e081c93d80aa90ab3adc6dc90550da91ffe15d8653060a39823d7c18b03c11df601b87f68ed73da41ce8ac718111d9e2e88615069201f448a470d87c6108a352c07f1f05198635e8339205e201415885cd0e6e00ec68146258666174403f9099262a301c17445a7860e26722cdc9c90792277a2c8c4290842054481f455f825e095c17183ae89af487c686871320ed132e18190b685070a0c0f144b192422cca209c681139226ac4ef8e9707921eba0f4c31703d107e618b8a9f070207e44bc427784ee282a1fcd37f14d90c7687889a884f703c41b3425b90aa233c4e441f18326218a079cd751359012e26b804b0d761af400f86a51222096c13d81f1123a1e346a1898904f607c402586bd12221aec00f825b0f1a350c07986a5123a135c5d987ff0abe1e24592862f0b3507c60f88a2684f707c45bb8a2684b709ec02586a50ffe096c0f89233145509ee12d87ff2466096c04281f100961aec35e89111452283c4d9899713ca194c1618b090f1a288a12dc1f109ae012c35d86a50d7a096c13d891d141e26cc5158997139a51243af8653063a004c15d8afe84f7135c5d9804b0d4a0fe44eb878d04f61db43c48a6e87f3461c12d81f109ae012c35d86bd0ca6104c50789b3132e2734a24875f063a0fe2209c04b0d761e3412d8653230e135c35e8413136226d47c2898c8827012c35d878d04b6194c8c384d7039e104c50889cb132a02541828f6105f5104e3c6825b0ca6461c209898f1612273a209c04b0d4a1aec3c6825b0ca6461c26b86bd033e0c1420989910efa2ddc9244413839e0fe60098afe84b7012c35d86a50d7a24444ea89bb142e297c4cf878d0ed628e20f8c4cb0f12012c35281f109ae2ecc35d87ff0962096c3c6833b1bf20fe46d987c9230e17fc13d89d7215a272a12dc4b1099607c426b804b0d761a9435e891104b6104c8c382bb231636cc4e585ff2329104e488804b0d7a1a9435d84d70996096c258865303e21ffc209891100961aec26b857f04c23cba265c04b03e21ffc2c8425b94be096c50c43f98e1a1d9c5ab8d9e83e31e2402586bb142a07c4042857f0ffe012c35284b109ae41c42ff8acc84b7275c4de88dd134107c60f8825a86a32aac04141f180961af448887b706a2280c4d789c908ae073c18281f109960fe21a8c91114a6274c02586bd08ae24443db89b9057615040e783511a023e849cf459b948e26dc5248a5113fe274415d81cf06160d447d044d79766135c3c684d88b230cbc1d28b430f95135e48e8bb300961aec35e801f0d4a24443ff8b7709ae17443c6855f1a8615d40798a47136e274452485a7060a3b1226bc7ff00961aec35289110d7a24745bb8bb309ae1e342afc9fd147228444da8a3b13ce34041a89233139d135e3c287810aea284c4db899b1612292213dc0f316ee03cc3ff827b082717fc70b427b8ffe012c35286bb09620aec3c480f30abe164426b86bd082609ec70b45918ad228845218fd114dd15a61e989ea882f398c51944138576104c4d98e371455104e15d866111f601da13dc91100961af435286bb176612c43c480f30abe17fc37b84d70ffe09ec39d8b1706d2147c312841307a6105c18289b1136a46244de44178e760da415d804b0d761af400f86a520ba0be447a8ea101160164607833b01ae105c0b6920f2615157e37b8db289af012c45389010d4a1aec03b44b19222294a12dc04b0d4a) (ReplayFast.packedGroup 6 0x411c01d8f7289871e2c55f40d98986036255fc6b500ea06142a3c6790cee250c23684630a9501b635a8547227e218c37e89430cee01b436d4a9795b2289a2a3c6b5010a151c04286b51517218c37e8d770cee3dcc23684630076411c2a54a51866a06144ab807f17ae335a524c51f09bd291e2ce859900fa2aa49104a19888e3bc24dac07f1369285e4b38b028e8f42043a3454b8dae1b6c2a5850293ff18bc4ff44a38076128a509cb71200516466868c7f04aa1642508c0952049278e4b4896112622cf464e8aa10549274639686d6939b259c9b548f391e603fc57349c9870e3c344a549b79df210224dac2e903763d2c17349b18aea3efa062c06b0002031240ec71f0c662e821d6c3ad082734341d58412875b20745bc8081075a41ba40ec9b5136220724dac5a1136311c4a4f44139a1a06ec20982ea8a8311a433e44139a1a06ec30f8b790b2e19f2177c7d3082507e617781f91379104e4e489d70a82104a4d5c609106d210638e884093371b84860466f8c062e02318c4d50cdd024e2ba8631012616c24cac60302b91a9619886a484e31a2c138868693231e7459f9052931b496c5d5869a9313496c3bc49818c7243a20aac98102aa00224c0c05502aa04124bdc83304060684336472397821c8c7fb4169a02a05a24bac6a3018525c63cc8b7321c1254618482bb1fbd25363918b3492670aec18483891ada2dd2495c6a9056224768d28778923718d41e687da859f194c4918b71120e2e5416787bc8317062c0de49198c6e2e3a48bcadb0f0631f2488c19316451d9e2e88e38817f3da405f907080a317440a7833d0ece1854827834918da2aa42af83af00a2094c431821b00323ada47fc7830d0a0bea3d5c1990f5612ba47bc615290500c62b785e70bca192c075803109d918363068063183923d63ce896316e2182ca408b5e91e33f6c850488f8dca0df40d0894c90f30f3468948298e420f2c3ec415d968e057480048258582017c16c47ab8f021e14137467190f2075a0abc89b0cd2199c0cc81568bdf3dd425042118fa608420b9d24d02e516ee3e9947a8b5b1e0c4c041318b4a04c22c9c6530b7514260088c9682130b0c61b40f58e5a3772007c0f5001d03ee07d800e80e701cc007405380a6003a01fc03f001d002e0058108820b002c08240a78016029a004c009020902ae00480aa898b26f44d08a1914d22f54502432386463e4a248c9b70c0626ca242c4970b96170a229c56f0c02114c5f544738ade18042848bea882f22943cf43fb8c622afa1aeca331456245c511416b8dbe1bd437e80f702d61e340e1878914b61eec6fc85ac82d71e3403a816b01ee1bd43c48a57148a295450a8a370ee229720b5c6b70b25048602c900080eb1e24090807514ba05ac3ed89851146274c52a89b9057638da0b5c0f71dbd04861ae87890dfa03dc03a87011eea1bfc37a83bb07f6105c2489377244e34f42428e5508e64cc421f8121098a1e9c20f41218ad6070c36f812102d632cc11786cf007a154c31594750b5b25cc59e81d8898b1c0437f86f5244e34f42128e55056a3edc13a93310db912461dd835d0f1201d43808f750dfe1bd49bb9227090a514c0908360890b43d415a441787f60eec1ae878900ea03dc37e86f50dbe1ad4242878d2646105c96f44859eea1bfc9138d3d06c2395407a935087f716bc37a8f750f1201d407b810b0dfa1b7c52d8a5d13a626e452b8a4514aa285438c83d907b60fec303849115762a547a18c730909124614883871f150fee1ec87bb104a32444bd85591ea2253c7808aba86bb1e2452e86fd0f121b7c37a80f700ea2e2c86a891b06ba3a3c50289c9135e0aec18290c886bb295c48d854106ba104c4eb435d953a0e044b98d45167a1f643c68828835351e453d41518ade289a098cfc10b62308404a899481df371c4c98311135d01d63c486ff026239b4844878d01ee37e437a8f7500ea0d84093869709b2246451b4075826201d437f8e6d0dfa42240d4878d14b61bd46a4801b01ee3dd436f83bb235e48ac248822f0da20d741f9815b02a203bc00784c52692422c04087ad0f56136447a909707f5131637e8a5b01ee37e437a8f750dbe19d4338844508fa12a42c98621038623d409a8a37146601645ed449180ea46bc1dd86ff026239b437e90890f1a296c37a8d49003603dc3808f750dbe0d94278812714fa1b7434b934905ce470426c88f50ce21eb454583fa835308c40d98d3d25f21fda03ac1310dfe39b484486fd01ee1c047ba86f50dbe17bc1978db1229a0b9c33a807514fa003c1b2836103861b44572878d088a37e4248888f12f226143dd84c482631bf407b8f750dea1b7c3c68d49035217fc63f813126fa0b9c33a832f0f5a136c7ad8dc114ae0fe42d6946910531c643b641a981ee1c047ba86ff0dfa1bd436f81a91256421433a8a971a921e3426c88f128b637e40e188290f76105c4bc8a4311fa4912414ca7b13ea29044e18829134d105e0e18df909b223d41db8bed082d23d697881c317c923c63c684db1eb60fe46fc85ad8f1a0edc6a2898513060da447e8b71108a4c9c86094428353352419781a887f329b46178c7507f106a637e86f51eb6136c97889851146020a07bcf75035203dc2d68185166236d404086750b3a1eb417445ad8f1603da2aec3bb084503de36f86f51eea)))) (q (q (ReplayFast.packedGroup 6 0x13c000817d069a0d4c1eb80ec809f011c5b89137048a0ddc3df85131076222c4108861115a0af46e2804f01da00bc0a188c080b7011c5b89137048a0ddc3df851308fe26aa023c895057a0ddc16d811316e244dc3df8513023a011c32f8eff112a0ddc675830916e202dc15e88ad1dd210e41e98a78808f225415e837705b62dc43df811d19d6016c2c1804706322dc41bb87bf226e144c21c88ad057a212c427885b104222e411d8ee914ce0d4c1eb85e101d9016e44a82bd06ee0b6c5b887bf023a44dc2898ceb016e241c062832100b6298c7ca8e4e818b0af444a837705b633ac05b82cd018a4e4453140c596e20ddc3df811d226e144c45682bd117212bc410883b10c2213c44580c51b8a180c1ea4113816e22b444a8b7106ee0af489b87bf1e1e144c0c4857f022618241358ceb05b6208441d884f111603141908a5884d7044c4568b7106ee10e478787bf226e144c304883b111609ac2f08871057a0b3448383590865044e21c82cd02260d660f38d748227177c1ac8b71226e1b841bb87bf1e1e22b408945df868e0b345b880b7087244dc36f86e106ee1efc0c4857f0a263c3c4568895057a2934531932f12ea19e40c98ceb05b60474410883b109e222c2ef418996e202dc4438439145e0824441885b21c229e445383770f7e44dc4568895057a42ec3ee82db0b06017c1ea890703120d3a443c8a716e210e489b86e11e1e0ddc3df88ad06b2240451990bb02271f7408990f304d605f47fc88868fbb2dc489b86e106ee1efc2898f0f115a0af4410883b062e2184438888b120e0694135804f0fb924061ac8b71226e1b841bb87bf0a263c3c4568895057a4384104883b10b6220c438826b07aa0b5c18f81a500021f760be942087ab2dc487083770f7e44dc45682bd0b06017c48380ed02861f721accb7106ee10e43df91370a263c3c4568895057a0b3467582db06420474410883b10c2213c44580c50b06017c48387dd263a06261ea83d703120d623eecaeb179a1f740c448a796e20ddc05b84390f7e44dc2898f0f115a225415e85dd200618244c38a33104220ec41b884f111642ec23f8ceb05b60c84062447f96e20ddc3df8609226e144c45682bd08fe229a460cec915d509ae1bb82bd069e43cc1358ec8914f0c5c48347e9945a1b8451446af8ca628e2337c6b3212112e62a48f730cf911fe2f08e6502fa43ca21cc37716e2169c3df91370a26182444a866f1636091441b884d1076222c15e82d70f6e00440e1847f14a615fc05b8a590dbe22b40628f4d1df6111c238846908de152c50a879b043a25a41a988db0bc22a3c18b8ec3002610e425c466f816e0c2452c45a78022291223fc011148a02dc5b88377057a44dc3df88b90a2629643048837112a0c2481d90650fd10c5e12292590865085e23890be816f456418b8217112a0ddc3378a01016e294c09c8ceb060a26e435e87670b4d04e60c9819f15ce26e205bc66f042e280418b88ad112a0ddc35785af0ece1e3450a899d146e34741e98095060e2bac6c88b1b185a3d340be88a70326215c4808ae7204a11fc4dc88190026217c09c80b68cdf2dc433793c914ad1f7601780ec8cdf2dc41bb87bf226e144c36f83170afe225415e878b14aa294c52b85af1e1e043450a86b70f1a19e451b819305b604743b8890c8bbf0c1c0624317a27e0c5a18cc30700d50c5e5b887b70386329a10bc8ad16e20af454e83c318361b7c5758bcd043a0c5c18c85df13a2085c51581850ca62b945124217878622b45b88a9d063219bc15e8217179a038c60d85ff1eee177436f8aeb043a0c5c4e881130a263ba43c680cd14aa04dc32989071066013c674466f857a2dc460d8a9d0dbe22b41e18aeb043a0c5c2ff889506ee1b5c36d87311ee6168402c8dfe8bbf2dc41bb857f200629144e8818486330c5c3a48b71183622b41e18bcd02262a7428982bd1dd23bfa18bcb71183622b41e18bcd02262a742898aeb057a3ba444a8377062e010c41d8837106621c4445884d10b6295c54f85df19d60c64035866f0b0603b40178189120d177e0be81a51836044c1e182cd068e079c8148e3b1d9223040178721167a03b42ef87dc862f0b5c16d831702fa295c41d8a9f13fd2b9e81786bd06720ac42e885cd1fd12b962f089068cc71aa484844338cc63cea218c43108652b8e3048b7495c31184883859e8c4b1af4312801d26552b765468be295b303fc57144e78b96137c273849b018529262e2927b165e167c6e0801b263600b42498a48959b493c975481390261c42563ceab019a17d250bc799166e1d52509c6a1018527fe43881a48173045c08d80b892b300342a54813835a06dc016941927b1151e39986d704464aaa261c9fd13fe510a1e5d4910e4a0f2c67044918f16205a03ad13f00da124435a832f210e1e2c03a86790cee06ec2368463161a285c01644918f161ad403a854680db01b426143f98f1605aa036c78b00ea1ad433c8677037606cc409846d005a118c8d7806d2112003c1b0406d958e03bc0368075030a29744f5849107f2136c4ac86d70e2e45d49bc4813830a3dcc6e8449193d6061452e821d01de0fe426d895906e212444098a2d1496284c4504959935e28147478e4289230dc44ac89bd09221c649bc4ac78d6a130c3c58075030a19e433b846d08c639b42a58d77157f) (q (ReplayFast.packedGroup 6 0x97c9348797054a45cc14480c18b961e4c2e180c301821392144c32d0bbe015c12f879700220a24152816f0936030c40b82e7161a11b456185b50ced0a9602b92ad0c56004412f8797100e177c19683a3002229743c98b55076d0a260088797100e297493485cb065a032c05d879301860a2431592ad110211f4249900b210e1e6c4b48e5712620a941d1c38f23510a263c980c30b96170c8b9849309ce402c843916c84bf015c2e585df002a0cb43cb83a504be004460283a302de05b45fd80cb01761e4c0618431090a170c172803d08fa233c2f087af08221074a37835f051110c62e585bd11010e8e1968bfb0b460e9419682e5002a01ec2f0946f180a095456487c3035e2ad4805425f874a015c93487dd07460e9402b85cb002a0cb43cb8bfb05ca032c05d825f092e12146f9854309be19cc218425f87460cb45fd80bb074a0b940b6816f002a015c934825f0b96177c327803d0b86027c23e849b0926104420e87af201606cc0c6908f05130a243cd871713c50e8e1d1832d002a09543e185a28747005402b926904be0e9419687970f9e2fec172807b0c46147c291851907461e4c6e843a38b96125c26e84df017a12141d184318f261b121d1c1b31bae402a12ac3a510560954439425f874a0cb43234057802a0cb402b80110746097c1d2864684bf177c02b83a3095a1e7412f80ad00221d2424041018ffa0044196838f16de0f8c0808d8702da041400483a1a0160b9a12fc79d0022295c12f83a0884f09d44be43a194b628dc3ce896316e22d1c00881c3059a0fdc51387bf0f760f3c335425f884e0b0c4b18b710386136452d87bb1e220dec373802511a6221c5134101871e1c3202bc0570202255c1d092ce8203015c2ef832d14ba1e1c3ce896316e204041b48b0d071e13e412f8a270f7e1bbc453425f8f3a258c45685ff13d60b0c1e98e57069e18ac07185f88203289c46088b10202016417341018f2e28dc3ce8961115e2cf468a8963168e15b4256858d088e143c21882c313d62b6412f845d1426040433b425f84be0f64494803d0fb218ac27f8717160e4d0222ec8430b02114452944318f3a25844578b3d1a2a258c2b68bd915563e949038431107e208c54a88cd11b2117444d8653012e123a460c5ff144e22c63ce8963168e3334453c79d12c22aac59e896316e22d1c7ef8fa5146e296c45788f50f7e1eec77192ae910f2d1c2c48f9f0862144422e47878bbe015c52e83a50f3a258c4b08b47115a2db42d185ff0f862b243c38a2715562cf41d285dd065a33347ef8fa513d60f4c5508e29172e1c5c41c86d710c208743b247879eaa08a40d794b88b470e948e5891480af177c02b83a314ba1d246fc80ad0b46200c3c347dd9006472c04f4787865a1e7472b8961167a1f6c1dd8d6113d5168e3ce848192c6296c513899514890e8e19685cf00fe4bd41d140578bbe005424083a1259e0cb43ee805704a22f42240c5df002a12043ee8057071e0ad41ef90f48903173c03f878728b611ac2d185270a320a0202bcdf9065a1e744b18961168e2dc459e8481074a1f747aa8bfb00b201ec52e88870bfe015a443c7cf16f21f6ca3794c48fbb1e746fc8cdf14b912063cb880714ba395c3ed83bb08420da41c784808f0f0cb42e7807f25ea4b3c1748bfb28b6411c2358b110b451d961a6835502223b4a3acc3df06be09d420f466b9f5e4822323c7fb013e1f2c0b78b2d04a9177e18985de8c1706bc80545e196f24dc212ac42904aa20aa2efc01513710e8e96782e9161a11ac2d185270a3235da1acc32b06b21acc0dc83a31615160e2e28f048b030b142c04515a8324daa240c9e513ea400c4f443d7947230cc4cf40f187d60d7c1b080f1057a2aa456a86d4857b08c411480fb01e213dc01641898dee012c4018b1d13b60f5c24082bd03121f2a240c6f710061f2c39686f70daa200c57d8b5687af1bdc4018b1d0096298c3e48b29123e2d5c35985190eb10af602586f7100628743e5804b10063874517845714d6194c37b8b1d13b61d241ca89f3180a0af41eb856f0a2a120415888471382248462f451596ae200c28f8e168903012c1ca89f30e922d5c60283d710063874517856f0dee2c744ed82bd0a0a0da453584570ca614549858a790e2e38344238787125a2484458894d0d0e1a24335848102f6068471689271dce0d3a0c4cb5710061bdc0258563238e298c0c489c10d7e41a228acb5710061bdc397847f95f61b520c4c19f0312012c4018e1d145e1d2460283d70ade0e544f982bd06d2211c449830505a910ce35f90908313200c0258c110ca629ac35386f7212206221ebca4b0096293205bc9eb154226144c188a3016e1d921eac60b1c010dd620985a108e23db4175435983720b921a9c04716b10c661ca91550f9a1f2a16dc00f00590a5e230859884d71bd44e8423b90c608ec49a86fd0cee35dc545851726623434a4f423b959639420c4c72d0dee1b5c36a87770eea115413a851505662d5c39d417d9e4a0a5a0a1c047063e2d6208ec0f714262ef2089c1130c12181c41d41138f7e1eec1c286eb107503b663d8960818b03e4479405b8b3e2e14323404f8ed633ba023c43914ba011c05b8a58808f22545b883770f7e011c1848374808f2dc489b83770f7e144c0238245115a0af44108861021a079c18b890700b6) (ReplayFast.packedGroup 6 0xa1c0d68731095202dc01586fb0aca013c5638f8d0db64f5c4f58d77175a09341248191003e35d46a182eb1dd6255498d41918d7a1dfc3d38212809f0a1c0d6920f0e2e013c3c48a5d0da6064407f836706ca0eec0af83690bee17fc0f4d10514b506460d686d31d6e14041438731016e00ac2b286fb0e661c5c027878b030a1e2452e89eb1542260c5b881e90b32167c2ff81911aea088410541918f16061498d81af0322078c199862483d31e243d287a90f5a1dfc156825104a60b946ba40b7850e06b49078717009e1e343c581850f1229748fe8eab09f23adc36981e9005a07fc6da807d1eae18ac4f580b71b9a273c4e589d7051226120d6c2870f1a1e2c0c2820f054a47f41548ac70bea1b5449781ad1bb50aa614382a525561e2c0c291fd0f12297410789eb07a6013c8d28eb703d237046da807d0f4a1ea46ba887b0eea088431586df14b64dcc6a242a58df6254c36b91a504921dec3d18778841f1e2c0c2820f23de25bc95580f90bf623cc09781e8851331c447e89371992267a143c04f0f12124213dc78d0f1606143c4827b005613e48ec8fed0a122b1c6e5854d0a4a2c1c2d08a9b00a509ee3c4878d0f1652241ef83e1007a490c27f942e809f1e2c0c2804b0c2a013c3d2904f1d6e14242fd87050f61097e1cf890f018908ae298802c81631b6c36e8d7f016209ec90742218cc240bc19c82b10e66173439b41e98b4216742e68eb6835b003482a4155902606dc0d6809d0be600b49d8936a81a327548b18a03137607a453240cb871e2bda060c487287e105a05ecbef298d015e4bb8a6080ab015c93485df04be030402a836903862dd452d4055865a0b9402a802b00ae005419680bd037e11b437883a0817b015402b825f0bbe005419681b3031a02f48f087930b7a18ac2e587970f221e6c4b08b3d02aa032c36282870ac632a2065c4e309ba032c2b180d082ab149491c413582da028406d40bd865a0b9c0c681b300ae1e4400680550052030402b92690b4a177c00a832d015a04d43c9800906ca02f4144847d083902f63cb85cb0b4a02b4144847d0b8602f48b286c504561be49b141358b96169405680a115ee170c23e849b0511015606080570b960cb41108791055e01540b6864f1be6032c1734055855e015c06087910b960cb402a80db00f60b940168251049606bc20f845d02be04141d9864e80ab0abc1548057018208843c8825f24d218842e58015065a02843278df30a8602f426e82ed02aa00b41528135210e118c02a4155865a0bb4060802704a2092c0aa841f07670d949a642af8552015c06082210f2249a42e5832d083a170c05082e705ca516c03d80bd049609640dd825102aa138c20f836507664d92154c05704421e4412f85cb0bbe0054196847d0936124c24b82a902de00b4173860b05c90aa63cb85a5065a02b422e908705120abc050803d07be108c20f82a9100d0abe06d807b08350a9688c81be8443015c152816f005a1e4412f80570bbe005419687970f36258459e822114ba201c157862b0fb60eec172825108410abe20e849b0982328c362422182da030402b85a50bbe005419680ad0d4e1ac41578221084210c4327803d083a0f7c23e82888863125c20e82e504b250ea110c2af0bbe015c060816d002a0cb4056876308221d74110841d0c9e1524172824b0db108863ae86b10d4e169423e8497051200f46b3822128950a9602b8015065a1e5c3c982e528b6092c12c81bb04a21b147b28428850f034411583bb1c1108ae211876f083d03463cb8a5d100e15743ed40c180ae1e5c06087930185030619680c101a22c3402b85cb04be08ac240843108ba11dc01e875924d211e415282a9083e0a1ca619247005911e62408b0d065a0b9ca2d93091a5d11de934863f15ba516a218c0570b96097c06080d1161a08ac2409269065a0034843847909ba11dc21844818142190c2e144778ac2151492144318ace00f462882a90ed210a2115c01100ae172c2d285df002a0cb4056879708fa126c24980c308ba421c1448ad904550346060825f0f2e004402b85cb0b4a177c00a832d015a00ac0688807054a20ac1c7843108fa126c249828908ba030c843445da0164bac06d44318052170c9ae917908ed034601580570b960cb43cb80d10ac610c41c78ad90eb208ac95684dd0a4650b2218c0570f26158c3cb80d10022015c2e585a50bbe005419680ad0862036c22e84dd08fa124c566828888bb00a48bc85170a4617ea218c5630f2e034400885cb0b4a02b45d4828908fa137428b852326d90a263cd896312d225844988b3d1556327414482c3154237341e982391fbe14f41d1c0011c250a264f789ed12fe26b211cc8ad05862a846e683d31c523e947ef853d1c2600d4024888b0471030612f879700ae0cb40b7816d0512030424983a30196402c218856309ce14946284431961a106e01681af05c90e8e196935f02da015c3cb80d1074605bc00a832d092e00f415482e70b7a2ea44af841b21d63a642fb40c181a20e8c0b685cb065a030415484310ac6139426e80cb0a4a1dfc20d82e6886305bc934832d161a18a401682e70b96032c2718f4907664db220ec5cb0b8602ec17343a382da08ac1d180c1a55a00f42b080c087470e3c1ef822f06bd08ae1c78493092e00f41ef8bff06be08ac9c4428980ae))) (q (ReplayFast.packedGroup 6 0x324c4c186e90dce0da41bb8389120a2a4c4f585e70bca038c1b08bff07c200f42958ed480a7013c0298a4480d7013c52240538f161e244e9805300d639ac52e406b8096296c3c4804f00962974029878d1bf21f5c4c288fd130615d46b48a5700d601b47b8807f0ba21a64a28406d920a2dc40e187bb0f7e179c2f286e90dce044421a85331da901ae3c4878d009e37e462c8a5d0f163e5c0988d490b5e01d2029c32f0f12013c3c68df914ba1d24029924d1fc61734036806b0fae1dcc4c18095132a2a12036c04b14b501ae027804b00a60cbc7f185cd03861e243c68df914ba01ac1b4838f08f61efa035c06b0e2e014c197880516060b9402c806d15e61b7c2198085a8de1b5a036c053065e3f8c2e68a2680d7014c19786bb1752421c7a48b0d005a2c0c4b384631c49014e3c4804f0f1a37e452e878b14aa285402987d7130a23f40354053900a0cbc3c4804f0f1a37e452e878b0e2e01b447e898527ba1f6c1c791ef1b5a0eec5818361084604a453e805309ee3772036ca1514aa01ae49b8077133a0884070404b80960aec16189eb010a274a025c04b0f121e340278df914ba1e2c04f85bb130a23f403584d91196033c51b85b100da02542618a55131e0f2432d8e4480db29746fc85bb130a23f426c8a370b62022c465807714ae2974081806d05de03bc32980f282070cf425540cf8f16295402580850f122974027878d1bf21e2c2dd89851146194c5298d49010501ae025809f0f121e340278df914ba1e2c2dd8985114601ac04286450ba20cd4a288f710f8a033a035c04b013e1e3451b87890f1a013c6fc8a5d0f1616ec4c28103119623f403583c92576194c6108a030b5e27e2035c7890f1a013c6fc8a5d0f1616ec4c28103119615fc4c5882d1146225c52b8a5513a628041de81911b220c0c265809710963ffc4088c8d05b20dfc035419191fa228c32d8659156e025c8ae85b6826f2b6c4084103946e15d4522409f8f1a013c04f923109b1027e0f488010096013c3c48a5d0f1a1e2c0d887172462385c09b8407072a02143e3874307be027c74b82b5025a295c21487190676040c51d41378f121e340278df914ba27ac720804f100207a40d8923103f21e2452e878b026e1c640c88a2a826f012c3db8a690ca604da0fcce4d0d6e18c20f4c8010f1229741dd83d3063227aa0d8c7890f1a013c6fc8a5d23221f844c288fd03221e2c0d89231037b357451541b190021e243c6804f1bf21e2c0d892110d6a39320d8c1bd0c3a34345ab87130f95064640081b1032206f693787c8832315fc400804f07f22c5c6d987cb15f635dc0c841b18f1632b20d6c6af147506462918650830b08f414d41738606081c12040d19366265c51180d1141d05561e4895c826f29840258a6481ef115c58a8667048a4bea079c4d90eda28ac50286ab137903be52f8a031376132c4ea40d1890e073c04a83111866216448187831f8d02de11480b1a1021fda04ec28b244e1082028c09506220bf2027c78b030a1e2402785af0b9a02dc02880b101a2205c04e85ff0b3216742308081263600b46bf8227035e151c961409d8f1a28dc3c5804f013a01445008a51133a02543c5878914ba061402785af013a014452885cd016e02c440b80d101de296c1e48a5514a626e496a90f905fa1c5c450820f29a503463c6878b030a013c2e680b700a202c404e87890d820ccc3da880b01a22cc48fe8d051afe49449c281b5076a09341748761156a165c27d40d18f1a1e2c0c2804f0b9a1b0402883330f6a1e2404e80b70162202c52e8a510b5e16642ce846101024c6c0168d7f044e2e0c9638e8b27da27ac26d83690e2e07141618aa105c226144c188a318e222b417f834f01c617dc3158a01061a26644cf89a10ca61a3c2d58e4081631854a4f88bf0691014604e878d0f16061402785cd016e16bc3c48a5d0162034402586150692055402c918709b64db402892f109fe096c77c89850bee228c31580cd05f20bdc52a8a37042204dc4ad40d18f16061402785af0f12205c3c5878d030a013c04e80b113a61b040b98a5b14021e2452e878d146e15544ce40b1813a1e2c0c2804f0b5e1e2452e80f30bfe185406880b1285609dc6b581f914ad02c63c5818501e647f43c486151aea27ac11485ff013a29748f780b10e2e483c27885ed06d23aa41dd81e881e702743c58185009e173405b85af0f12297407b881702aa136c97882ef13d61e243c589851306225c4519241177e1ffc07941558f16061412f822a81ef1e2c0c2804f0b9a167404e85af0f12012c6ba89eb041e483c07f92fd081102763c58185009e173405b85af0f12472404e80f71aea27ac91381550b3a09ec4798ef90d761d9a0aac78b030a013c2e680b7013a47242d7878901ee35d44f5922715b252641ef803d09fe0eec52e85ff166247f468282c91f1a35ac38b86df28d229b45328405138503de8e4878b030a013c2d787890442205a05bc613173902763c491c90f16061402785af0b9a0cbc7f18816809f013c3c6878b030a03dc38880b723fa4ad480c8ac709f200b40aa808103661454a0c809d27b105563c6878b030a013c07b80b723fa406456384f9256a1c440aa802d0f1206f49bb93a701f22d742e340b7809e03dc3888789036e06ec12581b104ae2ad49c79376809f1e343c581850f12) (q (ReplayFast.packedGroup 6 0xf9c0ef423d864a073c3cd8aad21b508ae01a8890842726dc2ce859f0a46189c0938ae883c7246c7a1883e83c31b5c8cb877a8397067c591418f83c2078c14182851bdd05ae2768fd8821f42742c440438086043c075415f80ca26520a7c12902ed03ee07d836082731c840e582e0825709f409541318e12440206ed15b13d5036e02f8ab281a3207c33840bda3761d2c611406180c20284916923116ee297473580bc818b28545d88a54818729e45108a6f135227140e79252817b02f452c40a1874a48b470e923116ee030c05092bf1a1a08a491f8baf081a01e45fd40a19c3a1bf455487031bd60204150840d200a51bc8474061a462296405080db16ee1e644b08b3d00c2343473587d9077648fa030cb7701420e54061922d24624afc77b86df148a018452b40c38c2a031448a40a196ee295c05080db01ba00749188b7707ee18540618ef7122a1f3c08586df14b227ac4e9879912c6248c4b08b3d12d2253c52b80d106422672068cf27217639ac50a8a5314aa365c3a891e30ab2356a061ce1d06d248b49188b77018608840a78d75265e4c845c9406196ee387406d92310f32274c4b188950d86037400e899d064204e40a780d1021601846168aa9122a343415589eb045204c40c98bc8829f0e9c20c84151a6503463cc8963124625a44a78321103a295438c80d115de1d3c31a8a53142a156441f91e3106504e63cc8963124629545298be1137103769168b7714ae29745bb807d01ba295450a813924622ddc5778a3f14c61dc411080c3149904e6916923116ee37e452980c30441037652a8a150e32197c9188bb11672296206dd22d14b9028606e80a101b648b45bb87ed00fa37e4a4b40dda45a48c453c931d01b748b452e8b7701421e6c05dc961167a15a2050d23114b101f670e922d0b9204e403e80bb1a1a187430a87c5014208a47c687430a9613f43c9874680fb38742e48139245a48c403e92bf072a343430e8615041e08a406e807325d60d7c208840d01b503762e484610926081c7fd8c0d02d6134426f407d8b9201f44f540bb9c3a04e49169231257e02869bb83371c3a48c405087cf0b32167420c8b5708ca11c428b80730db635dc0c782130f261b0a050c337029e48b470e92310c3e343430e820f0f8a0aac06e859700e6081c050803d0c9e4ba41408d09238202ec2e140a1814233640af85c3019b1e4c0664207893a34b206ec2ab066e3fec09a810701ba11a422086db1aee1e4c3618bad04250376975936a80fb0d1c0a78207066e006403e8aa901ba24547a28b5681bb18741078c0d04563fec06e846125d508ae03984932091081e9168d7480fb01f4103414f8c2a053c636891509f22d5a112c3a50c9a1f3a110d22d24621bf4431867708e211a45ab88f70a963bdc1258d0c842318746868615244646b4112420f8c3a343430a822712b107a618f81e8841715d44834207866e131a0ffc1e5175a1ccc36b41f980320cc45d386a483d3067c5a941d98e3e2a520d8d1db0fb1033622180cc8337250c8c6419184f2340a066c49d1ba100de01d80370199013e3c28b1917b2013a0c6c8eb08e20a820b9c62b0bf237e20b5cf9b0c9d057603f8d0d0f8a0556198927e82731f0c9818aa882631f3c12e8d0c820701fc19881b905d103ce6b8894681df02045c4802c81c31ac433f40d18e3225a44b0894f167a3c943a840b383360e1c81d409f835652f203bc11f121901d638e8ff080db37ec71789c080d706cc7aa405b8f062584555831305ea16b444e405392c22f644b48931009f0bcc2d9404b8096296c75c8053009e1e2452e878b148a29545008575079201ac02d817313a501ae3c4878d009e37e4025805314ba28045ef8983120a2dc44c288fd11463ae452285750f16295403581c30c4201dc8cd80b3237a1efc2f385e50ba61b7c4e9836901c613a419a884506c22ffc1b282e705ca0fcc125818d201646cc016845f0992111202dc06b0ba2012c027805a80d7267475c878900a6013c52e8a45012a0554500405b9ee201fc02d945080a71e3451b804b14b601b403a80530ba22672029c789009e382c035857514ba2f7402982bb0f1a37e425b8075013e034404c809701c224a421d884314ae206432d8c65090e0d5c4ce40e1930a260c4658b71120a2a4c32d87bb0f7e179440c8389070e141c41b40d180a61e243c6804f1bf2382c035857500da012c3c580d1060a26e4110881703b216bc4c28a1511fa121c2db40d180a61e2470582bb00d615d404f806d00961e2c068865f0ca6205c483902f11424b5417d40d18f121e340278df9057629742ba8a530b5e285424385b711f623f45b88895120a241c4c287bb0f7e27242f2843b0a0e0e2477f409f80ea382c036805300d615d415d8789009e012c3c585ff0b3a16644ce807d088e027c529816b1d7e11c42a58073019f089c016409f8cbe194c40b8847027212c203ace0b00a601ac15d8789009e1e346fc8a5d012a0c1c2ba85b10ee623ec481890711521a0c17d406d80a601ac3c4804f00961e343c581c300da29546fc8a5d00ea289c2ba8077142a23ec663815c80eb15d452e80ad18ae175c068902f06b901b6027804b0386014c0358575059a1e243c68df900da493454b406d8f162954029878914ba013c3c68a570096070c0358575057637e438c843b1922) (ReplayFast.packedGroup 6 0x15d40e4427f809609c46bf86df04a6048c00f827f14b202b40858011148a09e44fa8a6514da0b7c0e48799221a15fc2be857b12c6111c161889524f627741b5881a85bf27d4518856f039109fe13886df04a6048c1fb841925ee258c5b8926d14b509e65fa926c84e310646bf86f90dbe094c091801f00221e3c52d83f71506258c4918b710f7610140e18a53010229543298d170cd1048e091841884a71cbc3fc86f7188e094c23f8b5684a71fe487b825306fe1cbc09983af049a360a129c6f70ff21cbc3e5847f1ed908ce210927c824708cc00f8011148a294c50087910f1e28dc52a85750ca6048c3ef89d282471cbc8f783e31bde007c5b7833d0862048c6bf4233803e004452287910f1e295451b8a5313d6194c16189b0839329b40e48a64842709c439441df8caa195c1d840df91062adc764902681af121c17440ab809648f42458a08803f02ac06f843b045e1cbc37a86d5003e0fac01e853f0fce4a3a00fc04b0156037c06b843b0e5e1bd489186d5057a1e440ef8e250cfa1ac4359801f0d3e0d8416f908907320b8c28c8f8307a217520efc0ab01be035c1bf843b0e5e1bd489186d5057a106400894590a2e0c1482b83611ece1e3c1b4936b14fe1e74045896316e24d54055837f08321e440088a45038628dc21a8575142a1fbc52a40df88761cbc37a91230daa0af400883e30ffa19bc5b781df0d3e12e206bc0ab06fe10643c8865f00221f4c3a480d709e6070c97b8963168e2dc452d8a27140209e42c440d7809610ec39786f50156448c36a82bd06fe1e440088ccf0746176c3f3840906c2084c28b9088815702ac22584190f221cbc37a86d50876004406b86b10d3a1acc8d280df208e19f428b93310466077c3fe8f3d08160eec6f3802d1bd61e7c4b08aab20ba26746c889d284671cbc37a86d5002210ec06b86b30d3a110206fc04b0e5e1bd436a80110876035c35891a501561e442ed8419007609fc13a939b1ee648f41b387a114b60ceca6d40d78dea035a055c72f0dea1b5421d801101561ac406bc679157e3892055c72f0dea1b5421d91a508ea1cbc37a86d5234a112c3c8843b0d66007c22b81df0ffa4e6c1298f3d08161dec8238233081e19f405580df2662165406b44578d661e3c220c4410831112e3c8872f0dea1b5421d80110a9200dc7b98e8c88831e641a8c35112c110ee37a84a4886b1bd46674433888e4422218c6d7057a1b52214cf6726d510962c4858b00c63dea211c04b0766486a210d27b0a460ecc89d91bf211247a220ec04b141a3a3c5a08a088837173c8e244198096296220bc8c5130a3ecc2008b971236230a20ac581106d10466558a36849f149c12744098b32370c29385190da9101e8448556880b1ef44e9838114010fe66bc802c850f34341434319863216721f3c1931de10f8618d8fa686eb16841ba84710cea527a1e8cdef178a1bd419086d5057a0d821d1c6f50dae333c36a91a5251d0c1e7b782c1060d011602288c684732e5c16183a304710ed63c0866511dd0ece03f9314874f1f3c1b49292818f1dac3e180c687431f3c063c0c70dad0dfe39787f90dee311c911839f15f637721bbc8ff0b650d9e39787f90fea1deca1d82ef0ac90d7681a876486af1a24346865909190d2648e86d4867b0e3c17582e7065606fa19dc5ff0b32070a19cc3a50e75084630f8210866b1bf410781b3293e11c4778433382c6024405a432f8cd2308c7fe8f1c85bb313416e858d0a1e1144419881905823a12190d08908e219f417185a0852f121c41f902309750a1e14b8286863f0a5c9da4319948e01ca183c579120d0c16a45854a8607011c8d142f99c523f5c0468a9885b70aec7d242bd845e08a415e803d09ea13f416d42ef8a422a9a174c0530f3d0b86158832b08410b265bd93b4856b3c9c47642af8ca61c8c47842ad802a07e62e781f925510aa688882c505ed0a9608d8fc285131ae48e2427d8cb62062102c4510cca160442341fb92c22f644b4894f1d5a42f46858d968317026417c814b1e7104763ce8961172223d455e40a9866e3d9c06b40878d422ef423786df24e247142e685cf01522d2436586fd1eea021c9d89151023a0eec3c7818a823b021c3508bbd01523dd408e86f50dfe1bf42378b49238a173c2e692710cf61b7c3c7880703f5021e3508bbd0dea11bc48986cd010d07ee13e86cb27624544096818b040a41f426d408781521a84237867b092a021c0fd869a840b108c102842484fb049c0919150831717fc30b8df915ae09f43dd897912e6228c59e87db241904760978c7f22a102a63508bbd0dea1a845de86fd0d4247142e7801b010e1734938846f143619ec5de818b03661e3c2f786ff100e02042d08c7f025a049c173936b051204742138345146a02a2144ccf7249610941a2408788de1a845de8087122614fc915418b8d4247142e7801b08de286c33d818b1caa250c006811d8d4247142e6846f177a0474144869b0932146a144c73f24561a4c27042878b32167423593c0850b0dd42ca867c85070ac455782a084ef181c13b42818896199a13eca7718c6269a13dc7f307a109e63dd87bf21c6091c2888efe84ef24244bc87e484bf07541e282f6827725b4416896115560f1c09d83fe84bb1d34420813d87fa04f4201417ba1b21a2441b817b1ff1096e4a8883e84a7))))) (q (q (q (ReplayFast.packedGroup 6 0xa14164455da41e47fa1d5c1970b3905561d581548aaf10642aac30f140115363cc827884ff09fca1f82788a97052c8734549998612dc2388d0d25a5151e0168d0d0b3a04bc3e742898b8a0a222a2c46112250fd621c87cf122a1c0c07c84d90a9252bc1fa454388460d12006c00d1bbe2c1c014847a8a7f48dc98d453385e61b6a298c431154514be1c7803b169e52bc01e80ff06c114ae07c81d51bbe117a292c92b0da9148654c8843233e214404d41d586121b520d8c3d90e4a07540d8451b85e6374228bcb9b0a19145601d82f323ae11dc1a2815909c914361148f8d295e10ec6594509884652ba283cd3f0a06196440c45039a7e1a2434381d503ed140686887d71ea21f620edc1db28cd13ee15583910452367215ccb4f22461b54211830905e652bc01e922701f5076639081d880771cfc15c403989f61b52010c021007200ea27fc6d523de13ee179802c89f32cf44578d151529139e333866d0cae090c97d425980321afc69982590435139601e922f0e81138e2ac875489c308fc3de42b58c720ad226fcc610831137607c847487530bcc1a2406f875201ba15cc4230da900ee35f82b1007615844c482b889b303e423b44d18dbe323a20dc6b90835132ea5783608993117c23a413182661a7473d813117d10c46009831103e5085e66786b30562085c33b44c7a4f611a42e4927b2132148c240937d024e06cc18244c385ce0bac0dc82ca854f19e433b8943116e148c3e2847f024e0d92054c46300de05bc05441dd8d461ce40ee82a70d361de41b38676897f445c591809a8977073c70144b988d219da25bc6a31b111276220849c8963117c9b544ab88be11da254c5c508de2cbc8768dc1082629240158480894b150498d449d886e00b2004c1050012402a210c429084200f224dc7cb0f9210dc5ab449982b2041a24bc345275611da24ace65106d124624688d511b220540e88822891f429c3cc430ba33a00f204cc9610cb22f6458c870a80b7026402d427f861e0c2c13f44738f32258c5a3852f1f6211cc31d429d8ea214343a941df8f02077a0bec17d0539122e24388a48863448c218440b8ff6102a242c027200d12062ee862688ff1774311400b8bba002a004c5dd001104162ee810488f7177428141078bba041a23cc5dd0c9111de2fd8a4488eb17dc522445fa712291222ed4191489115e2f68a448897184c52244438c2e2912220c61b148910ee2f88a4481f303e452240ff81fe291221cc615148910de30c8a448853190c522442389fe2912210c63f14890c262808a4485e713e452241df8f06077a018c60300610b6e58c82f284270c2416d413987b204e209bc783026d015e02b8212882b180c32542838d7e0a0a1bac7c30b210c6e18d888e80a73c54029404da2f60132100c6b304010cce2098374861b0c34199440f95ee1df2010c6ad00410e5e015839688170e9446444098ff622aa202c6b92409070619581c0857b08c415e43d19512084a1d8c61d1e890dfe380843686e3004452e4367887e12fa1a2c5f514890cee2fe8a44860b4bac21442bf805a259c587901b037d012e02582be80db012c03642fd80964112061c04b01850ba6025917c85c7012c90d42df80964afa165c04b068909fe02589c084f3012c504427180962032129c04b0bb1084e0258a708393012c40341c3809620220cbc04b0bb5051602589da8247012c4d240fd80961e52042c04b0d91014e0258a6a809f012c361404d8096298a017c04b0d89007e02586c68023012c00f825302461e3c3c8802f14b21f4c27980110386291452d8a2714a628dc52a87990ca632ec8728fbf12c625a44b08371070a0e0c2288459120a24c45ec8833164e216c46f84ed0bca17a40a2804c805f1e3c3c882530246007c0088a450e9200bc215841900a628dc2ba8a5b0c12181c5298a550ca61e647df89631246013c4dc8ee50829013e397801f024607243c78791005e1064a2c86d50022110c5298a4514aa1e644b08a370aea194c7df84f709fa00340278085146e2aac1fb8641057610c457c905713a5013e52a8a370ca62854243804e810b1afc07e405394b6294c52a8011148a1f4c32987991976258c1c2838316e21eec08986eb128a20dc187858104fd00be0258a59005e0044522801f04a61e3c3c88a5503921cbc3a4879912c625a44b0893117b2014c51b8b2113a6296c0088a450aea2dc43e986090c0e294c13888b90ca612bc8918837106600fc40c893f032d014e01782530246296c61289d2805f007c12981230f1e1e4452a81c90e5e1d24017841900a601fc1d9913b06d2064c3cc896312464d6c2ff85a114a6111c59940538022291400f81230f221e3c52a8419146e15d4529899d0ca61e641938fbf12d225844988aab17b22c9c0498095058e014c16284891ede2a641e282fc805f012c52c8011148a29543e9879912c625a44b0892316e221fc4988bd9010a28dc2ba8b2114b618243038a531372194c1928ee51f7e044c41b8945032e00bc165803f224627aa0cbc489042620c2017c819032e3af40178728810b296c02583f719760da4042827922464c6c8224085810a108a13fc79b12c22aac4b48931120e097c73281d31a7e341c29d872884f333444f5427193d610e44e941c98f1e09c436f82530246007c0088a4504fe106413c89f51482) (q (ReplayFast.packedGroup 6 0x84425b825104961e4c0cd840f1a1e46bc4c641238016274a083c04f04e220f2073c0e7078103d61df8f2c800f06044088007102a0a5449e88410ea20a74379407394aa054c51b8b2115263302027c04f0f221064005804b00e6013a06ac79d12d224c44b182bb15263efc2be849105f901ce3ce896313a6169c5298a370f1e29543298e20809f297420c800b00962d54005804f01aa01cc6e7804b0f26461c5008a5313d6274c26d8a550ca61e6c4b188ad120e178c99240d58016012c027879d12c22cf406a80738016012c3ce8963009e258459e88ad087201cc6e740d386121512039c62b13a628044f5847507862cea027ca5d083201cc02783b1244617143b582710dee151c1148743081e483a027c0d30016012c3ce8961167a15840aa82730faa2f644b1804f288a041c2ba8d690a9612bc5c88035128a1dac138874901ea1c9a083cbdf13f903d6329830681a710e43b582710dee1f3c09d922280e7297420c807301ea002c0258e910096461c5008a5313d6274c26d836b0f36258c4b0896d115a2cf4416834f10920ffc07485e320ce226c70640af9d6e125a039c00b00e610e4069862b01ea137c8c384db020e09e40a289eb06d63b2c05789850246225c6ab85ea820f002c07a80730872034c315815881eb297420c876b04e21bdc07a80730016012c08385c9024a2e8438b9123018e0c62092c5c90c6618d43c98a5313a629543cd82bb0ca606c44b18961190e211c42181991cc9041e005810700964c443ce41078016012c3ce896115562cf44b1876b04e21d2407a86330c6a267406cc9d314020ef404682bb0792084c89880d9243103d6039800b0872034c214842108721dac11782710aba1bdc179922481a702fc23a83450b923be477a407394ba106406980730016012c3ce8961167a035626d856081a710e40398125001643dc37b87cf020e0ebc67a824d04ae037c2d08599032e034c06a8ac50eba086c9bb407380e6297420c84390016012c5aa81550e2e031a039c12500161bdc3e79223073e106409d847914ba012c3ce8961167a04ec2b0815507761c5c6f7820d00e616742d081971d6e147493380f5045e0d6c253936b0aa60c2a039cdef00e6065c0a78ef9220e3cfc2cc81611d6e147493380f5045e129c568413b85e611dc097c52b01fe483a092c00b14ba09c409284391a1a187c7b4824d0832012c5aa81550e2e360a092c13b04e23da43e48aa9025e04942d08eb702e6106452e815989b6412a09dc2710ed5041e097812501cb168475b847681c71b3c1178ad081bf3adc36d40bf9d760d12027c59b0b0901262ce8ef9009204bc1ce9141050d012648a8ad3004e0a1a005ca0100160e6c0a9800b1eda1874024927d146e155c005836908323db430e8285009e49dc1cd85a70a0a15d43d0896d105a0ff44b08bd91556258c4568a5313d6295c14982c302763efc1a780e503bd013e0058f6d0c3a012420c927d0736155c26d80bf04e20854381861d05e60d1423b8159241e1b52024c00b1eda0e6c20c855700920ec41f4404980163db402492770c3a0a141cd83690832155c0a9850514ae28043d0896d105a25845558963115a248c1fe83ff051a0a4c50a899d14a627ac051816518860b0c419808d069a060c06f4049817e09c43a4800b07360da420c8557009e297426d92f712c625844b688ad167a2aac4168dcf172e028c50089eb0c6a403c71482c31a3a486402480d995262a62027c0bf04e2002c7b6839b0c3a0da420c855705e60d1423b815901c6157410e834b0f39002e20c855700160ecc02782f91a1a1e3c3d0896115560cd4041404f8016013c1d9807f06660baca3785cf017e10642ab82490ac610e4686861f0c3a1f0c13881af0b3e083c23089d1036a4bac9b58499020e170c0a680d8836b1e844b08b3d15561584580400b85f2104c686800b03690fa63d083e912c1002e17c8d0d0832002c19a879126b20fa65558644866b03c456087428017002c17cc563122a02043e786df1dee10642b385a084930eec84784da82ef2d542b04155a0a628da03cc5750ac218bc1dd90dd0bcd013e20c85570aca01e4686804f0f422584555807f02aa1e3c04185651a1a013c88f824b00f210642ab87050f221e844b1890500fe10e42ff80f1072e2b0407186d909d228dc2ba85e8809f013c0bb8564809f01e43c8804e80f315946868705017e104c30e861f087210642ab827100f201fc107824924f63adc6bb911e8493136c10ac7a112c22cf42b08a5c841f48fc1148397081e46bc082847b0ab901e62b2807902ef104c0da8d0c80f31594005c00b1a1a1c14107931b085602fc13884130832155c19a87930f3a258459e8aab09b629744ce89eb014629545cb82c305f1002e6868705041e4c6c21c84791a1a187c05f827100f205dc2098335014e0fbc005816080f3483c6ee8d8309fa4f0a027c4190aae15943d089611556007432292770826187c686843904220fa403c931b0f1e0b8c02781e5042a09241b2908f07d604120dac2eb035e06d217eca991a0d06d617581b505f915962b1856524fa0ba477b87cf0dbe10642b18567888e1e3c2af4565922a02043c883aa8ac71f3c05f86f704e1158680f8a368abf294c8868a54866b1bdc10780bf0f8a343493182e300f20bf2142c6fd06660cd41cd8f6d0abe) (ReplayFast.packedGroup 6 0x2fac60e8fbf12c625844b6845908a2194c32b88ad155620b4091804501a23e541b7836d1065036605e80670022169c00585ff1402289c2b786050c02295c4f58153061e0b0c3cc8fbf12c625a44b0896d0ca6195c32a88ad129e2aac416812301a20da41b687cf1c5a20cc36f835511063eb410f40bd94a6019c3c880e900ce00442d3856f017a295c51b879912c625a44b08b4712622f641fd80d914aa194c0fe8b271f7e07c442140d98f1e019a05ec0e900ce00442d387d30bfe28043028601178e295c36f8799045a25b4416896117b22aac4b4893111b6253c4b18b4712460c3c2b783fb03f60cfc82c875501ea251c05e80d881eb0c3c1e28d710f060cba074c00b144d034616180f51f0e0d3c07480d0811f2d1c5678b470ade162422884af1c0e010a033c41914ba28040a2808f00ce1d2400584df0f3a258c4b08a270ade2aac59e84df13a60f2415d91310fb2241c3418180828b106452e8145029e28020a2c067028a2f4c13f834704761a740cdc3510f35053e005808f00ce05145e9827f0f3a258c5a38961167a289c2b7891b15561bdc1e48561172e27ac4dc8793178e47b490b8a550bfe0bdc86d90c50b121e0c16382db152a10b440a4145811e019c005819b028a106452e85550e921e74513856f1402294c161814e8337106452e84df0e9228045138a5313a615bc15d879d029f0f244b18961120e194c0c04145883227ac52e814517de40da0a2ca5d00ce1bdc5e385ff011e002c319862f0c6a28045138a53146e15bc187879314aa194c3cd81b112c6210c5a381f1120d023e0a780670dee002c0f081b5011e051426f827914ba27ac1b5810d0d6633ec15b88630cee2ea40c981b708c60804675845d1126066c59e9152811f002c033814f03c206d437b804b13d635d43598cfb056e218c33b8ba9036e118c100845d033618ac0478e571419023e00580670dee053c0f081b513d635d4359886319f606dc15b867708c62ea4100845d033618ac1068bf3011d08360258e5683bb09ac0ee9046836b1bdc26a823b0d6237241799331293e3acc0da41e180ce1bdc0f080670dee04bc106820f25d22e62107d22306c608a40da87ce841b1bdc0979223033608a41b2414f829e10620f0c4370275066e0cd8475036b1104016414f94ba002c0da814f09b6289c0f08a00829f2804033814f00961e744b08b3d07921bdc3ec87db0e2e18ac0ea91230992110427f41b5829e012c3ce8963115a019c37b872d0dae08740da84db1402461c4f58b6313a506d603386f70e5a1b5417981d5025e2d3c89184ff24460d845cc84410991053e500800b00ce053c0da8a2709b607820f8c7851a75078652989eb14aa0c3c16187990ca606c44b09207167a2aac7ef8fe6836b1bdc097839b178e0d9422084372915053e03386f70e5a00ec7c081d50dae0bcc7b6949f0882115c21d803909fe089c125822307de0bac01e900b2796053c0b040438ade2d1c482858b00863d020d1c09521b5019e0338418833710dc1d441338dfa1f2459481330dae1b5412683f080cf28040338a5d1cd62592051d071088210dc8e6406784e2297403386fd09aa2ca448f87c913a61a8c08689eb0eb6488a033ca5d14022a1c4b08b3d17ce295c52e8a530016280481b8793150625b4416896117b22aac4b18b4712460c3c1e487210e3e289c2a78a371302019c27c883f0145061e2b7860523cd060659e8aab123606020c1cfdf03033e9490c41658d5207820a0c9911479023e4fb823b10c6023c4ef411585760a8c549865b1032025c1bb40e78802440c1ff40d9907e059401180e680cf076443686370e4220fc3ea879912da20b44b4894f12c62d1c49181150406019c41f88e70406036422c84730cda199c32b8140820f0a740834165952a20fc55d820308b245da0acc5110a26314a0abc2f30a51050650b8ce70526068a033c79912c6248c44a831b12c22cf45a3856d0e421c7c3d5887903b2210c41f82dd00ce017c0ab40e791ce039a09bc6a3056d04962ac85130ea9048e1878cfe817b194c66484870179000632f844708923bc432e81930002061c25f41079e3a1d4a073c20301b103862b78e7281b3156c82c8754814715b408a82690406011444d8c2280732aa401c404f91363efa005c4191402002c06c89d30096013c08380a308de021c07086fd1de224940c9879b12c625a444a887f185227bc4f88f91135903863a28cb50e0e343412b80e08147036400881070016274c2d3804b230e27ac50a8a5706d61e6c766896312d225844b68895115a24c4555882d05aa039c0918a551526054c0518fff0282011438d81370a05048e02780d90022295c0058107230e274c025865f0d0227ac1b58153046e028a083c0d90016012c02784d713a6041c68687e30e85041e37e815881b3280406c8123009e041c005812513ee4c8c359879912c622540f88c28824b002c027804b230e27ac1b5810d0f361acc4b1889503e20b5206cc1650246041c3a481250016012c52e8a550f36258c4b0896d104e225459e8aab105a3d0c48d90c5006a224406c82bb07924e1c20b8fff053105ce8778a3682cb048c02781070e0e002c025843902b31f3c911847105760e9a092c00b0096013c0838e330326048c0928af513d50496027869d0e0e12e47198cb9010e002c91187cf1a1a))) (q (ReplayFast.packedGroup 6 0x15244318911144d005e00b8a5680730b0c3298ab91f7e40342b88520802f294c00380a3009e015400b80ad13d628540228313137202843cc8a2712c22cf40a08aa1044a1c5c2ff80390ade410a050c0071c3a01840ae8224808b27ac1618044809f005c05180ad09be461c022c79b12c6258459e8aab13d601147ef83d31542169411c4045a7ba28dc317804e802f295c52980a3002e137c3cc80a112c5005e02280a30f36258459e8963112a0d1c056800707ee1edc4dc80a113a60aec0cf80170e3e2e946cb86e3105d02865a38923000e01542d180a11eaa28542ff8e9d144d005e3cd8961167a4344555896910fe253c4b18923000e0fdc3db82bb12a2067c0f4883f2076046c459838d047e080c01181f50eaa38ac25a8016808b001c1ca80a301aa011426f80550142029a05ec42101e5011600383950146011402a80a101aa029e50a8a2729a215bc2ff9042808b1e6c4b08b3d21a22aac05189d3057625440538a3712322a5406a896117b2258c022889b0415029e4e9800700fa1e6c5138961167a029c3eb80d50f3625845558b3d12a20aec8688963112a2d1c491863301c2061c2b780bc814f1e4c73540a394ae029c6f3879b12c2028c5558b3d133a27ac0a081090f2628da051c0a71bce03b407180f5014618bc52b8a37029e0eec094414f800e0e5469e814e81eb029c0a880e381da04c431780e3146d03b607a80ed02a6028e00383950146031c2208437005a08a491f8365081a227a0a9c0f5014e05463cc8963112a294c513899d13a6072c4dc40ed81ea1e644b08b3d1b5a1f6c1dd80ed029f001c551923f219e0cf207ac0f5026310e406340f5800e02840538dfd12c22f6407180f188222672071c0070142029c6f380490f260182053ca57014e04c4078879912c22cf407a80e2828b399c8a78e2905860f4c1ae414193d6399c52a40f58c5e27ac51b8e671cf9029e05381310f32258459e80f511f104c600380f10656029c5fd90cf15460eec06a904b0c5e295c4ce8a37062a04a63c98b4514a903c605384df01e2461c076804e8247293c3ce40ed89be1e744b1889501da289a07ac793076d03c60538a2701e20352079c54308ea03fc01e40f189be1e744b1889501db15bc26f8a53133a274c57882bb19020ed454740e393d62a8438b871914aa00e6003832b074a089422093850071033618480cd088903560638007088210dc554802d0452145a063c007072a1f3c48a84d908461b44a578fba814f035421c80c7014e038c26f9187009f295c529804f13d5035606380a701aa2fbc07640e3800e038c11280fc81db001c07181550ac21f5407983b681c7001c1d882a081ab031c26f80d501e21e7206ac0071c3a031c26f879d12c22cf452b80a7095a16942e283b116ae038c686861f0f860aac5708939007e1e4c1db881d0c6a27ac7938a5313a6295454a889b01a9038e00383b116ae1f3c59786df088e1e4c2af40c7800e02840038395018e10e41fa84dd1229031e26f879d12c22cf4053804902aa158438b83bb1cd6001c1ca8def018e24547dd8361057a151400740498b8a01246868793247e29546658a56814f001c03080f50f26029a057c89b0ccd029e26f879d12c22cf40cb80a701da10e42cc80af0b39029e0cb8007072a048c0aa856108f21c5c1dd8743018e0e843d885990b3a2454127905506c63adc094856b087e029c0b080e28247001c1ca843907ea02fa07ac00700c203ce1d2832b044a4e1468640f192c22cf4076c1550ac21f549ee40e9800e0cb412a40db800e0e9489a405f800e0fdc3db805f104a0b5c121838c817b3efc54a883f1086226c4bd82051049025e51e862f145a05048f585b91e7209cc29d81471829023e3cf896117b20fec4b18b47030e03845558905112a248c15d89070f5619540ef81a10dca0b5416c88250cda0dcc2c38819011e217c471862d02d5019e2b78d80809f1e744b08b3d1e4e2aac7ef83d31cae2a847148fe703b2025c2d4804e808b025c812400b968e010c5678e06800f106403380111402036c022806713a6012c2d3800b144e295452b879d0ade0aec4b1896912c225b47df8b47112a253c5558bd9105a061c12f80bd000e0fec11640bd80ce169c2b780bd008a274c412805f032628642c6400780ce169c02289d305762a4c482856f009602f432f87b701b2219c42180e9111240ec0b38c31000d03a642f80bd00ce01144e985a706d20dac1be8ef701d620dc2ff84eb0bd1036e05e806701d2036c65a40e99402019c2d3804513a6012c3ce8963168e03a40c3856f12c22aac44a80bd0d02197c3e987b714ae0aec3c98a371fd603b43ce8961155625a44a78963168e07ec079833e81db056493a837d1ae5036e3a28707026102f620c804500ce002c05e40d9952609f448340bd8b4e05444e985a7144e012c05e8a5314021e0c3ce8963112a2d1c07083e1095e1954068c0db076a0b6205ec0ed0f3901ce0de8906808b1064033879100ce169c3c780450f32258c4b08aab17b228044f5830f058601ca022c0670b4e03a42b780450dfa0b341a3839b178e420c19a80f1150206542ff8ac1007a1e740d98c1d0daa13f427a8963007e0164274802d120a130c08580ad00d2212c42d8fd8808b294c05e800b01b2289c50080670b4e00442b78a5713d6054c18782c30f32) (q (ReplayFast.packedGroup 6 0x35d406389d3005e15fc03280dd01c1038e7ee89b881c31e744b18b710f7a1eec45c892301c238ac4dc40e18a1e01da06ec6df0e5a0ae44f540b9802602e2063c0c706e229d2063c0c70f39036e8d286d481ab05542b080d18faa40da063c6810f26258451b80a997b22cf42ba862f20a62e444c089291829018e07d803c8047018c64f86e10f36258c5b880230f79018e64f86e10f36258c5b887bd023e258459e90d112d2253c40e8607018e2aec054891b00c5031e64f86070f36258459e90d1155625a44a78963120a1b84121823f18921d443c087830caa3f7c031884311c2226c43b84ed0a5a0bdc17d87d51c4d02a63cd896115562cf44b1892315763f0c43a82c307a6453c7d282a903ad008e4b08b3d21a22aac4b4894f115a248c08f86e101421e0c32b8fdf00c6217444288b51216183c011821f07160f4c3b28e28814f0f4c0c1408f8026023a051cc9f0dc21e6c4b18b710f7a047c4b08b3d103a3ccc30380a31f8620cc414891b107d028e3cd896910fe253c4b1892304860a44336875503ea12d447440a1823e19a45b582431219023e4b5885712c22cf455d883710ca21340b4804080fb2f6459e8575203e414c4c0848304e63052039c2bb1fbe4344031ca9503b22e9479b40618ade036202fc15f12c500be017841880430184010402f89be289c52989d30f3a258c5a38b71112a019445c805f00c600ba02fc79d12c61e0c3c2805e80c71e0432b806280df1cb415c40658002296a031c65507aa0342030c2b1066e096202fc923168e2dc43d58907117243841608f7b05a61632027c3891d9e2dd2024c0f91afe04ba021c6530e462544478402f8f3e258c3d5879912c62dc445c892312e239744198e591f7e0b047bd8e352165002e0058798803742cc8bb8245293900663ce896117b22cf44c0811c802f1e74005c99512c5001e1a283090991000620c800b00020ce4003400b883200640218019000e2ddc00c802f0092001c00c880309be005c52989b9146e274c513879b033e0aec4b1896104de22543d58bd90caa252c00886f707f60da452e801b0fa218bc1a385ff0015012600c8791000e200c00b86f71aa64dda021c0071006005c59490f70eb62d5a00dd377002f001c00b88030086006c359891e8087001c40183a5173e2d9a00dc007002e2ddc003801710061bdc24d801b002e001c0c48a27195a010c4e9401b8036005a017c007100600ba021c4df02e900be24d870f17761274600401b800e200c39686f70cc5005e20c80018032010c00380010ff6446c20585a7002e11fc09680e900921f4c279801b074a009c4158301163e1b7c2ff86fd0f1e1e7c01789631246013c3c1937d032619a4529404f968e094c0398589088e3ad41304043800e000400c840b2236169c195804308fe001c000801922360cac7114043800e2c7c88d840906e9006652b80010032001c02484df0086274c3fd85a70f3a258c4b4896112622f6444a8a55146e0aec549870b1652017c50a40498f220002021c0010032001c3fd873d026500664e984df0032298415d804314d2194c00080070fa648b43c884f3151d010e3c780008033005c26f800113a6169c513856f0f22294c513808f146d005e000922d000d000652e8049000e000419683a5002e3bdc1d685ff0f32258c5a38019093a3acc0dd844705da01642c78a2680331e644b18b47144e15bc576400194ae005c000804f09be0064024804301b9017e003836916ae0b5423683e6809f1bf400380c7093a10dc0534043800e010c20286b9009d010e06a82b70f3a1a8c4b08b3d0281006600080170872001c0308ef716ae11c417987f08003295c26f80170dfa018c00c8d7513a626e44f582bb02721e6c40e82df12c625a44b082a712622cf45558fdf107e210c41188391166235c4308001095a1a8452a92d51cd60bd41ab40018576289c2b78907002e000450a401989be005c37e80630092001c5138043080a1ae400c8cfb0cee01bc054844708c63bdc97585ff16be28da021c9d30576018c51384df002e28543cd896312c241cc40e8b3d155643447ef8a951086208c42e88b5000204dc0a0400190a22d1c0c388950ade0aec37e834705be017c2ff80d900861624317800080c7018c0248017000e1bf403e8dfd12c22cf40aa85610e2e1f5436b89431de211c45ab83a127b9018e0308016809f1274050404994ae001c03283a5002e3bdc024849d03760652024c017000e01941d28ef70bfe1bf4024804f1bce1e744b08b3d12d224c443f8963168e26744dc8a2721a215bc40e8beb183a111c02e80631de2064c0518611142a114c6f2925308920a440e38ab0814747b452a8e6b03de2d1469f829107b61132032c049009e35d46f3879d12c6225400b80070dfa0194051849d086e27ac053c50d08461212051cef7018e0da41f24065802e1bf4024804f1aea379c4ce89d3144e27ac032856f213e0b7a024c017075a013c0248dfd12c22f646ba899d146e27ac04a9025026101260278de7002e001c11089d3021a27ac02487930109013e00b80db009d02860378ef680c31bf400389250a920182027c4df13a60aec4ce80170dfa001c3cd896312d225845a3889512622cf455590d112a2013c0a08a551cd613ec06a82df1a7e207454985ff1a1a210c5138acf1031013e37e80070d46) (ReplayFast.packedGroup 6 0x1c64868806280670194019800f07ee1fb402f89d314aa295c4dc92d5133a1e6c15d814301664e1c4b1896912c2013c5b8893115560bec048808d117631f469f8659103220dc37387bb0a16365a02fc0330fda00bc32f800f03ce017c2d389d314aa295c4ce879b01c20aec4b1896912c22a4c0278b71112a24c45558f0f013b20ec41b8abb10e201b40d2863d103101b60e98d3f05f60244420405f93a6003c52e80330fda017c3ce896312d225844988b3d15562f647358a5514ae267451b8d3f057602548688fd705f6349c342830680bf003c52e81e700661fb41fb85a51cd6295452b8ba10f362d1415d814b12c625a44b083d9009e2dc44a78b3d1e1e018c37380e116c900ce032805f001e0fdc036809d0fa6169c4e98a5514ae26e496a879b01c202cc15d93870286258c4b48961009e2a4c4a7887f12622aac41d802505f622f446c814711760f7417a868d0066356429b848d09661d4a04ec06d001e29744e98e6b14aa295c4dc92d517421e6c5a282bb01660bd40a5896912c20f640278931167a1a3429c8f5901c218ea02fc06500be274c2d384df005e003c52a8a570f36038415d896312d225840278a9316e224c45ec8f0f106e01845138791146e106c3858a1480c3180c74a806080bf01944e983f700be003c0b58a5d09be0cdc0f38e6b14aa295c5a2879b05760f641dd896312d225840278b71129e2cf478780630a0a027414e40639576356c074405f801e297426f806300be060406dc153015f2d140ac406389be003c4eb89d91e06271a02fc00f14ba39ac18189ea807f112c23882f305de14a2007c4df0022106452e800f01b5005e396806e801f003c52e801700ca274c3a4803f144e180c2b7879d00be307201fc1a90d021d240438a150f3a25843c9807d146d005e0d4800f002e00fc0314017801e06a403181a9010e0ac400b406384d6250c740403f8e5a1bd415c81dd1d01005e34e872d0369003e20c8a5d01b6003c513801714aa274c0328a370a9e1e744b08bd9167a26044b18b7121c222546c782a31392047200bc03f001e289c03289d314aa06a43a486f50f3a258459e8aab0576363c4a880630c0615bc00b8f431d2a39e2031c5a500923f9c1dd80630e66108405e80af0135018e02485c70dae1b5427f81d5045e108c1c98062815f0cec28c92268137012419d8423099500fe4e981b700c9003e20c8a5d001e00fc4e98065140226e405790fc807f003c01f879d0136295450a8a37091626e20e2c4430059026e21a81a8807f274c52e800f1aea01944f581a9086a16941fb87490dea063c52a8a1513724b543cd82bb016625a44b0938710fe24c459e8aab07b20f6c29c82fb053620e40f7831110a6064c04d94670a8200fa0e1c7170745003e4e9806514ba034c4e9800f00c906d637a8348801f03f40da81a9001e06da0d8c443089600b2007c2b10d661bd471281b119f612e423881ff244e0804007830506c200742068218836b06d40d441b786a627aa0dac6b308de38920d8c6f5042d05968f783f8818f1cb45a786d5018e46940b241a9805e1062000c001098d06860008480833f00046624199800221520cac0010639062600081a880a7000402941878002205a0c1c0011519060600093a882eb00049d0416b800207220b0c0010385057e0008a0a82bb00045184159800229ca0a9c00114d905460008a7a829f000450f41418002290209cc0010c5104de0008714826700044e14077809201dc096c50908ed00be0178a5280ef04c4024922706c1010e1c387bd048a40ea017c02114aa000452d804313a600bc2bf807714ad010e0088065025a274c0218a5c8263112c37c813a80871e6c4b4893112c22cf44b1865312462dc40948aab0576013c021412f80920d845ff94af0842108c19d412d8042295203bc6530f36258c5b888b912461b8464f82cf172a1ef45b58199023e125403b40e78f36258459e89691262443c4b18fdb0ca6248c5b8812912da20b40969015079a404c41a80e6825b194c391910f055e00d41c2889104ca2dd2094c6ed0f7a090c334410d8c6a0f6c3ed40fb8f36258459e89691262258c07d837b15c503ee5b88bf70ca61c8c47883d3205503d63cd8961167a078c41980ed870a2b8a010c78f0041038e0088a5680e71cd43fe866280432974529802f13a60084039806501c615fc3708c9f0f36258c4b4896116e2253c59e8aab0f7a0e2478786e1250e079c9588f370eaa1c8438f817d04b62232071ca5313a60084032879b12c62dc4787892300e600bc2bf86e1193e038c03b87bc80e700844e9806514a6327c3cd80e10c12258c4b4896116e2253c59e8aab1e1e2aec03940e98a021d4a070c6e70c0e323a010c02114b9037601d91608043008406dc9d300ca034e3ce80af904e02ba063c0db0ee902be50083c90481028636f872d0dae1b5403786a7234a4eea037c6d708aa1ddc13a82b2808f110c05e402194a6038406389d300ca295c3c9879d12c62dc402380dd0f7a0da43dd85ff117225845558b3d12d2236c491802f0afe28dc03b82130a1e008450a80a11faa1e0423e84ef015d008615d89eb0d5200bc010899d15be02541dd82fb038a1cb40378d7f1a7a034c34d80f927621324851875726d502be3cd8963124625845ec8aab167a26045c88a951c7e02ba070ca5314ae)))) (q (q (ReplayFast.packedGroup 6 0x1e740aeca5d13d63ccc52b41598056112c28a4097812e29d20a9cf49001d05463ce8963168e2dc42c49360828f28043018a3313ca1a545114119802204620a0c0830f3904d65ad85768233014c3538111022b1e744b18b710aee1b7c4f5896d105a136c0b080530e5a1ddc1458df1140102864f581610f3a258c5b88053140202848604111801e014c02a879313d62674087ca37013a2972069c79f12c62584069890681b3265451640d395562f641bb405380ca0454029941080bf2d6c0a3405381a6045402985a714aa295c4f58a150586017c11640d381a6045402985a7021e1e744b18b4716e224140888a5514ae27ac4ce8a271e220824373856f0c1a400446f8837082a0b0c06c410f821e034c02985a70f3a25845558a5513d6267416180db146e042425d89b881b70a2408c80da821f034c08a80530b4e1e6c4b1896912c22dc44988aab13d6295452b8a53133a03847888653193e0b0c3048847157620dc0368e6481a701940698141033503a6007807f0b9e3c12069c1350282045402985a701a602143cd8963168e2dc407481110dbe289c301856f021d053e0058a2c82970f3c04c40e9822a034c09a80530b4e03a44f582c314aa295c50a805f146d04d608a80530b4e1e6c4b18b710286003c02981150f36258c5b885a7028e034c1968135015d0506007811500a6169c3cd8963168e2dc40a081470372040c2bb86df0cfa111c8618a26828f27ac52b8a011336294a0a0c00f0f36258c5b880530b4e05040dc810302221b7c33e844700a6169c513860321510506007811502821e6c4b18b710662014c2d380af026a050e9408110815f294c50a8a550ca602bc51b4135801e01fc2e4927b026a2b040cc4141801e045402985a7002a0ab44a4879b12c62dc48ea81398c06289a08ac01100a5035e941800e81a7015400740af8aea035a041c96316e2044202dc37b0f81014e08a805302a605440ba8083015d014e08a8139286a04e408a80530272045426d841d00b6197c5a280d313e104e652e811500b6058409c413d97a6003a041c1150f3625845558083001e2f4c02d4139801e1e744b1896116e22cf42bb85bf0dbe1c5c5e986d70daa01bc94786b12349045608a8a5c814b003c016813906fe3acc23a84c109a60292092c02b1eea0bcc8eb411d801e2c3401681bb05ca003a08ac1150f35036e007846f171a036c2c1411592c22cf408a85688233003c5c6852709510456007805b12c22aac4f5835925aa453a084c18d001d03ee7848539045503a6007832d0b9226d2027c00f08de2e342c1804f01b703bc2ff84d081a72d143cd8cd312c625b40698b71105a430485a8f3481a70f0c809409d8f3a2ab4084405b80b603f2019ca37144e153c019405b80b60192030c3d305862cf45558dcd1f4a2e5c03040998042400c152900080b7294c52e8a550f3a25845558b3d12d224c42d28653221e1c8c4f5805b27ba0b0c030cfdf0c75016e07d8a54809f112c7a2404b801e01fc93e844308960702021c44b08420ea2010c2cd001f003c20c401990520062007c9d300ca00843c7800e80432974010804b01a500be4148098801f1064010804b01b6274c2d38061001e010c0a9815d17f215bc15d896312c22aac5ec825f009e0504590818b022a210a007c0610042012c01780db13a6169c007804302a605645fc82bb009e05042ba805f11ba016c0a789250265013e3c880da8087295402180db13a601841c08021009600bc32f85a717f203845ba896312d225b43048b71112a253c498882d1e1e2a7455d80e910ca0aec54982d5009e0a547608403027a47dc0b3404f862e05ea021c0db13a60aec03083810042012c017865f0b4e2a0c5ba804f12c6181c5b88a9d00863bfa030c0210096036c4e985a7001e057c5028a070f360aec0708963009e2dc47878837013a01844fd409d81b61e4406d89d30042057c0078a07009628143cd896316e23c3c4b08aab12d224c444a82bb009e169c54980e1005e197c4fe857500be016c4fc89af013a106c4c940e98f66097408c8aba81b7106452e8021009603a40698021001e062406d40e98042003c4eb859b168a2762031c3911af500860108418806b28f450889a280673b8c00c40318a6a00c2010c06500421e3c019402189be274c074800f0f3a25ac42b896115562cf44b1889516e200cc0108a5d07ee00d452b899d146e3c3c15d90d112a224646b78839152a21a40318abb02d2289c3739033010e1eec02c8197254900d6074800f0f3a25845558b3d12d2236c4a78963112a2dc4019802114ba02b401a8a57137228dc78782bb21a22544499891910722a5442780631576289c37380870f762854287850b024a12f40f681eb05b244a488b403581d2003c3ce896312c22aac59e8969129e2dc452e83f703ce047452b8a15146e3c3c15d90d112a224640278035152a224455d817d0dce138a08ec0e9001e1e744b08b3d12c62dc4019802114ba021c5138a57146e018c86884f88223429451340e98f2600ca04cc81d01c22af202dc1cf12c6258417a890715561c6c02d82fa80bf3f1404c879e80071e6c4b08b3d1b1e20fc473888d152a23844218969126234fc73280e1129e258c482805f02fa18243a98b750ab6044428385e9000613b2059c6e909c21d4204ec2bb0139018e787886a80bf) (q (ReplayFast.packedGroup 6 0xf61188ad321121be42994029801e00541b4908919761be42ff813a8013003c00a838f065a0024620806b06820b9c014900b007a169c0808b6f07c604147dc816d084e107a01ec06500aa003c1968015071e0024173806b201631041a0802b02d620ac8d4816d212600f202ac00f00b60052026c79901de258a004c015009a017c004805500c90026007832d071e169c5b783e31f7251bc21382ed083e01ec0b6800880ab003c026805f002a4bd41fb80ad00aa1e644b18923168e2dc45138a1514a6020c007802107ee00541a3893b030e14bc36f8fa90f763a4c08f8fc3033a26e202fc065001e005497a8a27009a0fdc056805f0b4e020e00a83470f3201140a789630dce1ba4038cb4716e2026202fc00f009a005497a879912c62dc4038814300bd01c6026818680bf003c1c780710a5d013602f804d01ee003c00a810100b50136032800f002a013402dd2f5015a016c3cc405f80ca003c00a810125ea02b43cf805b92c61d24077801a809b003c158838f16de0f8c3fe94048037003c00a838f00922a8c52e83bb209618ac04d4019801e0e3c09740158032005400d80aa80971294007401b802a0064a1f80150032033c007804b020606e4026800f0036169c3018019060232ec3cc836912c60bb45a38120809b005498680188097006400a80cf018a0f4402686e1003200540678577014e25e200ac04b00ca003c00d85a7002a04e402d879912c62d1c5b887bf06d24a6c02c9001144d016e03280c5002a006c2d38053a50201160418798802b0424029800f0036047402f81e7002a0114032879912c62dc4491801b0b4e27ac52b8a53001e00843708c271f52016c2ff860705d2111c273411d80a6003c062801b0b4e00540228065022b29543cc896117b2294c4b18a15124625a449892810ca6295c51b82810e150316008801a814302844fd401b8036031201cc9b30652265a00dc04b022a048c032801b0f3200e40ae811c8247006c3cc8961167a258c5b8806514ba27ac1e98dcd172e295c51b82b5144d047600782f102b20a8208ac793007102ee18a81948073006c52e80bb0f31006e00c85570096006401c801b022a003c15886a9028e2abc6bf8b0d26590466007851f0a3a0ba208ac00f0032015401c410f939a003a07bc313026503be4ca8a268037006c06240cf861e057a062c5550031029e413830f0a99028619289b2813b267c1938a0280df1b5436b806f05e6108c14f928e80c308cc007401b80ca006c025c04b0031006e007801b0e92079c1ac805314ba003c02a879912c22cf44b4893111b602b452a8a5327ba28dc50a80c5221e345429e829680a700e400c401b8032006c025c3131371006e3a48019007202b400d800b008a289a01cc3151339006e007802100960d640f389eb0b4a02b402a879912c625a44b0892316e224c459e8aab14aa289c529826114ba28549ee86530e463f6c7898039003603dc1e9814903a60bfa025c9eb0032012c3cc843d12c22cf400782a10896454c1d44045801e172415090990a4649ea00cc06500a61e3c02286df0f3a258459e8963115a2dc400c8a5d013a1ee48de4045803204d201dc00f0d4606e42f780811f790066029878f00321e744b08aab167a25a44a78963115a2dc452e815d00761b7c3de89eb14ae0de47938dcd1542453c71483d3058642f40a4884303b221dc42e8885028a3f2c3b2403b80321e740ae8a5d12c22cf44b188ad008a014c4f5803b00c2267201dc00f065a0fb40b58a5d013a0da401d802702de20aa01dc00f00760cb41f6811d00560494179882b02da139204ec9eb15420f4c16187171ddd00d601a8a7480c302740304073801e3acc07781c50b4100660298045003201ca044c3bb0fb64c12043c0210f36258c5a38b75054a163a039c69d02a61cb41358e811c4a3a9c823879309461a6a02dc60900b5017e00782f100e50116029878f00be059c022407d946e285403e8a5c80bf014c3c7874914ba021c3cd40458232169c02f8a5d13d6043c022405f80be02242d380a08113017c02985a70d52045202fc5a70032014c08c80cf02a2017c36f8d7f014e042c00c879f12c62d1c4b5885712c22f645558b7112461ef404489f714ce28cc51089c51352290c1bc893b1846004c62d813f03bd02263cf8749010f25845558b3d00a61a0404389ea80bf003c08c801900a6033c0a8879f12c62d1c39687490b4e1b5436b81d505e651bc586805f05d6016486780890f3e25845558b3d12c62d1c0298681024618ac23a85ff010e08d2044c4cd01110546007801900a60cac35482b1155e2c340a38d7f0df6054400e929723263a9c5828309057d0546996800e828f1cb429240cf801e1cb408880cf1afe020422191cb0755033e00781590dae0754a378b0f0102033c98d4111801e1cb41788524814f472c00740878586029a02fc00f161a0cb4176900b00f6033a00cc0530f1e014c02f80870222006408c80670f3a258c4b08b71167a051c3dd86df0c22111c0a841198f26014a00cc00f00a6017c350837f02221e4c26d879d12c22cf455580190dbe05a200cc00f00a6017c35086110cf211b423181b3005a259c22e810b26d632dc029805f010e04644fb801913e1017e08c811100bd05a60888134803304444f089e513ce4b4486580188223014c3c7811082cf) (ReplayFast.packedGroup 6 0x79c00080150f2202ec6c59011168a0f241ed8a0300a62074001405581c6015203dc15f0335015602a8a5680d30c9c07340558dbe015403480fc80d71e644b08bd900cd01a6000801d0155015602a80fc805f039c0174067800228344c98a1113f9015e51d80a914dd015636f801d14aa079c5008a5d01ce294a00ec015028e000406b80c50562027c0b3819b03723e8c23284f7088a07941038493295e00740d48dc90431014e06b80c5013e059c0af819b089606e428d908101e611946eb4047802a00040a38131009204940b3802d06c202042218c3a806f051c0988049024a00b45ff8046800300040324021804226ca017ca390c5e511200fcb7114c2281c4df8a69147a015c37686eb022636bc32981cf128a1a2c29d84890e52160413382731f6620da004c91b005d000600f8001008a002403380370dbe05a4a1f879b12c624145b88001003e04e45ba8247144e020c2b783cf00d100de00f800100a5007e01b800100ce01543c9801f14ae00242d38a5d0dbe1ba40b4943f02f2258c4b08b4716e22cf4868803280ab01ac01bc01f0012169c52e800114ae00dc3cc8fa912c625845a38b71167a43442ab8a01070600ca01bc79300cd0006004807b287e01543cd8961167a00dc00080670f1e035452e4055806e002403d943f00ce1a0400f879b12c625a45b8894f10fe1e4c0358fa90f7626e45008a57146e0da4303811f00aa31541c1857503f606d455d819312823a6c395406b803e4a0201bc07f002a00dc05385a100d611c433a813a814f112c221813b01a200b2035c07f0b3a16840d784690246063406484b0806f002403d943f002a01ac3cd896316e2169c03f80670f26029c07f80a31f521eec1b485ff036a1684a378eb70fee00dc1a240a782a206c4072407b80ce007c0538195250201ea051c6df01b9019e004801f015a030405180af0272019c067943f02f205044b18b71120a03643df86e70dd2289c034c0ad183a046c012883711ca213420a8068819f03a405180ce81d3028c0578053803e014a057c5a7018203f2051c0c10012040c05780e91372028c52a40af8012007c0608103287e1e7408a89691262253c4b18b71015e12b452989b91402295c9408a550b260d0a08ac5a701f9040e03f80c1003e002400a810300f604fc0c58153018e1b7c092811502320bcc225815708ca12aa060c0c10f222972060c0c1001250fc0b7817d0272007c00a83470f3a05040b98b7512c625842b78247168e2cf42c5858925e2046c28883c9029105f60608009287e007c2d38a5d0f3625a44b08931155626e45008e6b14aa0f2448b4173803e00240a1ca2d145602845a240c182de0304067c015014e06cc06781a702fa0da40a18fa90dbe19f49988467211a05ca0b7c0c10012007c081807f01d200042f5943f010a110c2ff8c8f0dbe05ba060c791030e007e008801e814728dc0608a148043008405140238042008a047c021011d06fe01084e6801f14bc00741bb8a62003a0dcc53f001d06de261800e8003000400741b5a23e003a0d9c341001d06be190800e83570b2400741a985c2003a0d3c949001d0696141800e833b0c7c007419b867a003a0cac49f001d027e04f800e8207040c00741919f72003a0c6d0c7001d062e0fc800e8313008433541819492003a0becc41001d05eea5e800e8197032c007417796de003a0bac5ef001d05ce805800e80830084020416f8942003a0b6c2f1001d05a61f6800e82cf0a84007415f85a2003a0aed057001d056e34b800e82b3101c007415580424bea0a9d13b001d05461cb800e829f3d4c007414980423f0a0a3d263001d0516174800e828744e4007413fa62a003a09dd349001d04d6171800e82674534007412fa3ca003a093c02124110496844800e8247335c007411da116003a084cd35001d0206040800e80ff01fc00741059546003a080c021034d03de175800e81eb0b9c0074069804201a2077c399001d035e1c7800e81a306ec00740cf8372003a063c1ab001d0316195800e814f0cc4007407b801e44841d9401f80ca007c52e406f82c201247d1806f01621084369833a803f003c053801f00f600243a48161287e1e6c4b08b3d010600040e18154814f002400f807b287e1e6c4b08b3d02c22e2c3ec87170dea01ba050c3c913f501ee007833101ad018600786f51f460dfc43e401f803e019202fca2b1236029a026c6031402181c4d98a29014228ac013ca91079603d200fc749015a017c026805f00c2009c0048161002a1e644b18b71287e007c03d805514b901ee3dd86df018d015600780090bfe49f403d401f94ba003c0308027003e002402f943f0f3225845ec8161002a285402a8b7506d2447ca37835f0fee13c48d7819080ab003c2ff927d02e62952013ca5d00c21d2402a80270105029e1c282ae80f701ec3ce4027801250fc00a879b12c22cf4013817701a20552013c00f00fe17ac93d846b211206849a48027024e2b4c0df405580120152035c00f00fe173c954859f0886112c230802d269206bc22f839680c3019452e806b00c21d24041c0ad0099018600480610f3201ee4b08a37167a18bc81b406b80ca017e004805b94ba015600a8029007b003c024803c80531e644b08b3d002a0124014836517fe0d841dd8b9907e61f6419d815b0e2e0c24368810f09fd))) (q (q (ReplayFast.packedGroup 6 0xbcc0ac401f802a000401b800f01e6067c3158ba30aa2378c8258dbd19b900160018001002a007c05581e7001a006c3c9857f0d0229743cc896312c2248c5b88aab0f761ef42ff83690046294c00284ad028a065c0cc80bf1746497a002c7bd07061eec08f8001000a2dac4ce8a370f06313a002c57f106e06fc1368004804700040558a030046281a00fc16d001d006e36f80a3001e2d3c07f801b0896110c09280b70059006e079847717320bcc0ae400d8036009c00a800d0051006e006801b00061e4c00092f7003b25845ec8030803700540238054801b0034013801a801b005406b874900061a04000872d006e47bc00e8de70f3625843c9801f0dbe35fc64780810bfe03dc0cd8077225e0034901807c803f47bc0dd9123295e066c0408164803b06940884003809a00742d380030002007c028827b0f36258c4b4896b12462dc44a7893110ae014c64787bd0c0e18243018a01145a265c5148a2b13660e0c2c9917719ce098c55d8837068612d454a884d02c60102029c0250fd1014600a800101ae05dc1f190cf00c634f40cd401f809a005400e85a7000600042bf879912c625a44b0892316e221fc555805104f6007c64787bd0c0e18241b48791026a064ca37835f00a60eec4cf89bb14be280c51c81cf0345014e0008015068e014c1c1883711a22c4c68f84ad0989014e4d78a051dca052200fc0030002014413d879912da20b44b08bd912d224c443f804d003a169c3c8801f133e26ec52f8a0314c228e426790cb01c2024c5908c85157a20dc0e881cd10de0404191401f800600740288791000209ec3cc896312da20b44b08aab12d224c402685a70fa61b8400f4051800600043cc896316e2013400a801d0b4e0d1c1fb80d702ee0f8c69e80631bce066c53e85052502323c3de80530c12090c0a4404d802200760c3801d009a01440008799004a25844cb8a3314462f64508405180b600540248001009a000c06b809b020a18ac6f383bb0f36412c4b089c514de26a45218aab039e0142026c01d0006000402b827b0f36258c4b4896112622cf402e804d191e2dd4123802513f628cc02f8a28809b0134552405d80b6015e00a801d0032009e0128a26803b1d2400a80010006007413d879b12c2009c02a805700d6000c000827b0f36258c4b08b3d12d224c4482801500ba2dd451b836900f2297202ec9230c1228dc52989b914ba21e477282ae80ab04c4024812500aa0d92013c015007a0074001800104f601743038a0114aa294c4dc802714b90176001800104f600546478b750dbe0da484087f700ab51bc09a403d826201240928bff06ca02f411481c4803b007407e4031800203c451b862f14b900760018001002a379c1fb8347003200f46478b750dbe294c3758127021601542e28031003901560008de70f3626e400a8347191e294c375812712d6215c4ce80b9142900f600a80190002379c3cd896312460fdc2bf85ff0c0e182400e85c5142a294c4dc8a5d133a2954772808e8063068401585190a4642340c0401d802a16642ce80811afe00746ef82310196483a00ec1ab033a00b411480de800700742d38003004b15bc3018015068e1e640178cbb17d6258c1c28383168e2dc448290010f761444012882111ca21847ec842f0061000e001801d007a00442d381e7000227ec4cb8a2d0fd228a40de8a2b18d60c9c0708c9f1892258c4b489610c12248c5b88931155604a455d815502fe01b201ec0150002035c0628177219e03d200ec187003a000c0f380010e9200f497b8963168e2dc402a86030ade400c3dd8247132a00bc8008cf321c601742888eff084a0b147cf40558002265c4fd8a33145201a4515403d802a0074014c03d0052297200ec003003a289c1fb879912c22cf45ec802f00aa061a017c79912c62dc4301802f0f75015600a800101ae012404d81050c56022200ec003144e00742478015006e000400c80bd01760ee201bc3df045e064200ec003144e0fdc00e802f8ade180c00a83470f3232ec5f58963048e1444038401d802a00649404003805e169c02a801d0006079c000801125ee02ac4b48961191e253c5ec86070c1200dc4cf8a6114be280c51c8093219601d45908abc806f000497b89631246169c0558c8f0c12181c4b08bd9155625a44988b71006e194c0d689a114d2281404990cb03bd00de2d38c8f0c12181c55580010cd204a40aa8abb02fe211c2ba8999147a01b451d4005991e1ef408f857f000204a40df8669006e20dc0aa819711a20014256845a805f061c02a801d0006079c0008749008e01ac05592f7191e258c4b086070c12248c5b88b3d00ae1ef4017838314ce290c41b86530aea21bc3f54055802a05ec0c9800300a71e644b1892329ae294a00ec791003a061a01bcc8f0f3617fc4b184330b31007600e87490006079c0008015006e4bdc055896312c2323c5b88b3d0c0e18243de805314be299c5018f43123643140b84053940229540738a5c803b059c37c801c8007000402a86e70dd21b844cf8a5f000628e43cc896912c225b44988aab17b220b402985a70aea024c590807b013a280c1eb809511fe122406982c5058e30647b7828d190901ee51c85a70aea005400080d7018a027c0b3817707c601ec0c881b907ae0af444c40538e92061a001c0550dc2297c37487490dbe) (ReplayFast.packedGroup 5 0x25b4416896b10ae258459e88270006000400a801b004616ec3158025004e00341dd841d168a113c5cb88291342007c54a402785e61bfc28d908d0676424c22f4025800229a44d18a0723e2431400f8fe68047001c00d857f000600543cd896316e20d1c1fb8109006e063c05e8421029e17fc0c18c8f16ea1b7c1238a57079e049c043810b088e0334016845f05e60cea00dc0230286000c0008015003608bc0128125036e42040408f74804b1bfc2994023802a00dc00d8a26804326cc00089970f362584555896912621d7c5c38d3f0d1a196440c808d11fd006e00a80bd0bfe323c36f80030002013c02180a71dd601ca006c12506c20d7c07c948a800f03f400680070f36006c001401f8002058c1e3830d07fe0da402c81b68037258c5b88b470002005400d900306d204840db401b8dea3e8c09e804900de02f4210833b0a32049200cc02b01a20472006c0fd00061bd409e80070f3625b4416896115562cf44b48931104e000400a8347001a00645158a33132e26cc86282cb0ebe0284099921717be3e8429c87d920260a3c11e862b101e1e0c16387170116024416d84311072210c54a81f710c2160455d8a0f01d610ac2828277021e029200cc003000e1e6c4b08b3d14ba004e0b0914b0745003600186f5027a001c3a4879b12c22cf44b4887f000200545068a05135e264c4fd8ccf007a27e47a18013021a363c0e781f3030a2caa003c007002a0fdc3a4800b003203f2005c79b12c62dc45a38015068e180c2b790030016323c679860d0a22049a003c005144e03f400186f5199e00043cd80150212035c1fb874912c22cf44b4893110fe00644dc818f029e001c50a91ed14aa363c086801301f5001e0618193009603da002c0011339000e03280050f1e000a002c007001a0004002801b004a00e45198a29004228b200dc0070002000c002879912c22f64555896316e2003400d801f059600a43dd85ff000200bc00a800108ea03cc1a290cf169e0bcc0978136803f006c00180050f3225845ec896316e2007a003c023000200340028799003602ac4b08bd9167a001c029803500ce00947d480ed070600245194007802a000c013800500021e644b18b710036008c4b08bd9155600a43dd85ff000e00be315944314ba28dc2e0899c805300349404027818e076a011c01b000600143cc896312c22f645b883f7144e00bc00fc015000200dc00786df0f7617fc079854f0c562bf451b401b8f26000a002c00500061e4c00e8798800b00540018793001a000400d80051bce1e6c64789630bfe2dc43de8369004605ac00f8a5c8047005400082cb026a51bc27880b10dba)) (q (ReplayFast.packedGroup 4 0x540008347008a04e43748b75024e026408b811b132e02d43c88a84801f000c00a8109000e0f8c0c8800d084e0f8c0bb80d7001e06ec56087e3029a15ca007c0d71eea1f340ad400d8022001e032800700061554005c015000204246f34009801628b2003ca5d0006001c3c986810f360054006800f0026002404b826b0d3a04f4396812b1c4a01841b3869a80131e6c4b18b71168e00541a380e1001227ec4fe900303124292004c79b12c22cf407680088027000c3cd8007001a003c3c9800112c22f6459e806701da004c01a8009a1960022007c793001e005c4b08b3d12c62dc45a38a57140220a48658032802f005400080170596006400d80ef010206da00dcf7502ea00b4348803e802f00ec36f8168801f1a7409e86f502c2005a006c007001a1e4c00e879a801b0054001800f0dbe1bfc7ba8c8f001a03e42ff812c800f297407e801b000e1e6c4b08b3d003e16ec319863512da20b452b80e1140203b44148fe5257646e455e401f8036001c3cd896316e22d1c0018015068e0fdc084801f0042400c85282470296002a010c79b12c22cf45168a2b1dae20745a290d107b60084421401f8006005408483f70036001c3cd8969129e258c5b880010afe036c0428175137239ac52b899d142a042c05980e1011d006e2d280070f36) (ReplayFast.packedGroup 2 0x83200043c7800680030194001800700221e442d380010f3225a44b0894f17b202ac52b8a01219603840768abb000a28dc2ba8093001218b404a8a5520b232fc42081068013001c2d3800101e1000e001800f00161e6c4b5885712c62dc45a380070b4e0fdc006800901c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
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
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h91 h112 h113 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u117 := (R (R (R Z4142 u48 48) u53 53) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,(R (R Z4094 u48 48) u112 112),Z985,Z985⟩,(R Z1612 u64 64),Z2334⟩,⟨⟨Z466,Z3515,Z466,Z466⟩,(R u71 Z1152 71),Z1749,Z2594⟩,⟨⟨Z625,Z3722,Z625,Z625⟩,Z1375,(R u117 Z1895 117),(R u117 Z2786 117)⟩,⟨⟨(R u1 Z802 1),Z3881,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,Z2122,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z4112,Z1032,Z1032⟩,Z1635,(R Z2376 u112 112)⟩,⟨⟨Z507,Z3574,Z507,Z507⟩,Z1191,Z1786,Z2676⟩,⟨⟨(R u70 Z661 70),Z3775,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,(R u70 Z1947 70),Z2815⟩,⟨⟨Z863,Z4026,Z863,Z863⟩,Z1518,(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3384,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4130,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2420⟩,⟨⟨Z558,Z3614,Z558,Z558⟩,(R u57 Z1226 57),Z1828,Z2693⟩,⟨⟨(R u7 Z697 7),Z3820,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1424 u91 91),(R u71 Z1991 71),(R u117 Z2845 117)⟩,⟨⟨(R Z895 u66 66),Z4045,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1537,(R u123 Z2216 123),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z433,Z3446,Z433,Z433⟩,⟨(R u7 Z1113 7),Z4149,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2547⟩,⟨⟨Z579,Z3663,Z579,Z579⟩,Z1307,Z1848,Z2764⟩,⟨⟨Z735,Z3858,Z735,Z735⟩,(R (R Z1477 u89 89) u125 125),Z2043,Z2893⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4077,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1563,Z2283,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3313 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4099,Z992,Z992⟩,Z1616,Z2339⟩,⟨⟨(R Z473 u66 66),Z3522,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1158,Z1760,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z631 u69 69),Z3737,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1379 27),(R u6 Z1918 6),Z2791⟩,⟨⟨(R u1 Z811 1),Z3885,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3335,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1039 117),Z4116,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1639,(R Z2381 u112 112)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3579,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1198,(R Z1797 u67 67),Z2680⟩,⟨⟨(R u70 Z670 70),Z3783,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,Z1952,(R Z2830 u53 53)⟩,⟨⟨Z872,Z4031,Z872,Z872⟩,Z1523,Z2183,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1695,(R Z2429 u112 112)⟩,⟨⟨Z563,Z3620,Z563,Z563⟩,(R u57 Z1234 57),Z1832,Z2698⟩,⟨⟨(R u7 Z704 7),Z3826,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,(R u71 Z1999 71),Z2859⟩,⟨⟨Z902,Z4050,Z902,Z902⟩,(R u27 Z1541 27),Z2253,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3472,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1122 7),Z4154,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1727,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z599,Z3690,Z599,Z599⟩,(R (R Z1319 u89 89) u122 122),Z1852,Z2768⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z3862,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1481,(R (R Z2062 u72 72) u112 112),Z2899⟩,⟨⟨Z952,Z4081,Z952,Z952⟩,Z1575,(R Z2301 u61 61),Z3245⟩⟩⟩,⟨⟨⟨⟨Z141,Z3317,Z141,Z141⟩,⟨Z998,Z4103,Z998,Z998⟩,Z1623,(R Z2353 u48 48)⟩,⟨⟨(R u27 Z480 27),Z3550,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1176,Z1773,(R u123 Z2625 123)⟩,⟨⟨(R u6 Z641 6),Z3750,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1383 27),(R u6 Z1924 6),Z2796⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4018,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1509,Z2154,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3351,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1048 117),Z4121,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u1 Z1649 1),Z2395⟩,⟨⟨Z529,Z3596,Z529,Z529⟩,Z1207,Z1803,Z2685⟩,⟨⟨(R u70 Z677 70),Z3789,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u7 Z1968 7),(R u117 Z2835 117)⟩,⟨⟨Z878,Z4036,Z878,Z878⟩,Z1529,(R (R Z2193 u44 44) u59 59),Z3096⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,(R Z2433 u112 112)⟩,⟨⟨Z567,Z3635,Z567,Z567⟩,Z1275,Z1838,(R u117 Z2736 117)⟩,⟨⟨(R u71 Z720 71),Z3830,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1452 u61 61),(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z911,Z4054,Z911,Z911⟩,(R u27 Z1546 27),Z2265,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z450,Z3495,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4162,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,Z2580⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,(R u27 Z1334 27),Z1879,(R Z2777 u53 53)⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3868,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1485,(R u57 Z2072 57),Z2904⟩,⟨⟨(R Z975 u52 52),Z4086,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1583 u91 91),Z2311,(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3321,Z187,Z187⟩,⟨Z1002,Z4107,Z1002,Z1002⟩,Z1628,Z2363⟩,⟨⟨(R u27 Z493 27),Z3568,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1186 u8 8),Z1778,(R u123 Z2640 123)⟩,⟨⟨(R u6 Z648 6),Z3757,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,(R u70 Z1940 70),Z2811⟩,⟨⟨Z854,Z4022,Z854,Z854⟩,Z1513,(R (R Z2164 u105 105) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z4125,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1656 1),Z2401⟩,⟨⟨(R Z553 u44 44),Z3603,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1214 u72 72),(R (R Z1823 u44 44) u52 52),Z2689⟩,⟨⟨(R u7 Z688 7),Z3813,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1419,(R u7 Z1976 7),Z2839⟩,⟨⟨Z886,(R (R Z4040 u48 48) u112 112),Z886,Z886⟩,Z1533,(R u123 Z2202 123),Z3178⟩⟩,⟨⟨⟨Z421,Z3439,Z421,Z421⟩,⟨(R u70 Z1102 70),(R (R Z4144 u48 48) u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,(R u57 Z2502 57)⟩,⟨⟨Z575,Z3651,Z575,Z575⟩,(R Z1293 u58 58),Z1842,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,Z2023,Z2887⟩,⟨⟨Z925,Z4059,Z925,Z925⟩,(R u27 Z1552 27),(R Z2272 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z457,Z3505,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4166,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1744 u66 66),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z616,Z3716,Z616,Z616⟩,(R (R u27 Z1345 27) u59 59),(R u117 Z1886 117),(R u117 Z2782 117)⟩,⟨⟨Z792,Z3876,Z792,Z792⟩,Z1490,(R u57 Z2080 57),Z2908⟩,⟨⟨Z979,Z4090,Z979,Z979⟩,Z1589,(R Z2326 u125 125),Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3305,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,Z4095,Z986,Z986⟩,(R Z1613 u64 64),Z2335⟩,⟨⟨(R Z468 u66 66),Z3517,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1153 71),Z1751,Z2607⟩,⟨⟨(R Z627 u69 69),Z3724,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1376 27),(R Z1900 u69 69),(R u117 Z2787 117)⟩,⟨⟨(R u1 Z804 1),Z3882,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,Z2124,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u117 Z1034 117),Z4113,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1636,(R Z2377 u112 112)⟩,⟨⟨Z513,Z3575,Z513,Z513⟩,Z1193,(R Z1794 u67 67),Z2677⟩,⟨⟨(R u70 Z664 70),Z3776,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1392,(R u70 Z1949 70),Z2823⟩,⟨⟨(R Z866 u2 2),Z4028,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1519,(R Z2169 u122 122),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3385,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4131,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),Z2421⟩,⟨⟨Z560,Z3615,Z560,Z560⟩,(R u57 (R u27 Z1229 27) 57),Z1829,Z2694⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1425 u91 91),(R u71 Z1993 71),(R u117 Z2846 117)⟩,⟨⟨(R Z896 u66 66),Z4046,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1538,(R Z2218 u105 105),Z3198⟩⟩,⟨⟨⟨Z434,Z3469,Z434,Z434⟩,⟨(R u7 Z1116 7),Z4150,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,Z2548⟩,⟨⟨Z580,Z3665,Z580,Z580⟩,Z1312,Z1849,Z2765⟩,⟨⟨Z745,Z3859,Z745,Z745⟩,(R Z1478 u125 125),Z2049,Z2896⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4078,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1564,Z2289,(R u123 Z3242 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3314 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z4100,Z995,Z995⟩,Z1618,Z2346⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,Z1163,Z1763,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z633,Z3743,Z633,Z633⟩,(R u27 Z1380 27),(R u6 Z1920 6),Z2792⟩,⟨⟨(R u65 Z821 65),Z3886,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R (R Z2140 u44 44) u58 58),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3337,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4117,Z1041,Z1041⟩,Z1640,Z2382⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3589,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1200,(R Z1798 u67 67),Z2681⟩,⟨⟨(R u70 Z673 70),Z3784,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,Z1958,(R Z2832 u53 53)⟩,⟨⟨Z873,Z4032,Z873,Z873⟩,Z1525,Z2185,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3412,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4136,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,(R Z2430 u112 112)⟩,⟨⟨Z564,Z3629,Z564,Z564⟩,(R u57 Z1235 57),Z1833,Z2699⟩,⟨⟨(R u7 Z706 7),Z3827,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1449,(R u71 Z2000 71),Z2862⟩,⟨⟨(R u27 Z903 27),Z4051,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1543,Z2258,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3488,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1124 7),Z4155,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1730,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1320 u89 89) u122 122),Z1854,Z2770⟩,⟨⟨Z768,Z3863,Z768,Z768⟩,Z1482,(R (R Z2063 u72 72) u112 112),Z2900⟩,⟨⟨Z957,(R (R Z4082 u48 48) u112 112),Z957,Z957⟩,Z1576,(R Z2302 u61 61),Z3247⟩⟩⟩,⟨⟨⟨⟨Z161,Z3318,Z161,Z161⟩,⟨Z999,Z4104,Z999,Z999⟩,Z1624,Z2360⟩,⟨⟨Z481,Z3563,Z481,Z481⟩,Z1178,Z1774,(R u123 Z2637 123)⟩,⟨⟨(R u6 Z642 6),Z3752,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1384 27),(R u6 Z1925 6),Z2797⟩,⟨⟨Z845,Z4019,Z845,Z845⟩,Z1510,Z2156,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3372,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4122,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨(R Z549 u44 44),Z3598,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1210 u72 72),Z1806,Z2686⟩,⟨⟨(R u70 Z679 70),Z3791,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u7 Z1971 7),(R u117 Z2836 117)⟩,⟨⟨Z880,Z4037,Z880,Z880⟩,Z1530,(R (R Z2194 u44 44) u59 59),Z3097⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),(R (R Z4140 u48 48) u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1704,(R u57 Z2490 57)⟩,⟨⟨Z568,Z3641,Z568,Z568⟩,Z1277,Z1839,(R u117 Z2742 117)⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u61 61),Z2005,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u27 Z913 27),(R (R Z4055 u48 48) u112 112),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u27 Z1547 27),Z2269,Z3211⟩⟩,⟨⟨⟨Z451,Z3498,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4163,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1741 u66 66),Z2583⟩,⟨⟨Z610,Z3712,Z610,Z610⟩,(R u27 Z1336 27),Z1880,(R Z2778 u53 53)⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3873,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1486,(R u57 Z2074 57),Z2905⟩,⟨⟨(R Z976 u52 52),Z4087,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1585 u91 91),Z2317,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3323,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z4109,Z1003,Z1003⟩,Z1629,Z2365⟩,⟨⟨(R Z496 u3 3),Z3569,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1187 u8 8),Z1780,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z650 6),Z3763,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R u70 Z1941 70),Z2812⟩,⟨⟨Z856,Z4023,Z856,Z856⟩,Z1514,(R Z2165 u105 105),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z4126,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),(R Z2404 u48 48)⟩,⟨⟨Z554,Z3610,Z554,Z554⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z1824 u44 44) u52 52),Z2690⟩,⟨⟨(R u7 Z691 7),Z3816,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1420,(R u7 Z1977 7),Z2841⟩,⟨⟨Z889,Z4041,Z889,Z889⟩,Z1534,(R u123 Z2206 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z424,Z3441,Z424,Z424⟩,⟨(R u70 Z1103 70),(R (R Z4145 u48 48) u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1715 u2 2),(R u57 Z2503 57)⟩,⟨⟨Z576,Z3656,Z576,Z576⟩,(R Z1294 u58 58),Z1843,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3840,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R (R Z2033 u8 8) u48 48),Z2889⟩,⟨⟨Z928,Z4060,Z928,Z928⟩,(R u27 Z1553 27),(R Z2274 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z459,Z3508,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4167,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1745 u66 66),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z618,Z3718,Z618,Z618⟩,(R (R u27 Z1346 27) u59 59),Z1889,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R u57 Z2081 57),Z2909⟩,⟨⟨Z980,Z4091,Z980,Z980⟩,Z1595,(R (R Z2327 u105 105) u125 125),Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3308,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z988,Z4096,Z988,Z988⟩,Z1614,Z2336⟩,⟨⟨(R Z469 u66 66),Z3519,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1155 71),Z1752,Z2610⟩,⟨⟨(R Z628 u69 69),Z3733,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1377 27),Z1905,(R u117 Z2788 117)⟩,⟨⟨(R u1 Z806 1),Z3883,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,Z2126,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3331,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1035,Z4114,Z1035,Z1035⟩,Z1637,(R Z2378 u112 112)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3577,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1194,(R Z1795 u67 67),Z2678⟩,⟨⟨(R u70 Z667 70),Z3778,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1393,(R u70 Z1950 70),Z2824⟩,⟨⟨(R Z868 u2 2),Z4029,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1520,Z2170,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3386,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),(R (R Z4132 u48 48) u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1687 u105 105) u113 113),Z2422⟩,⟨⟨Z561,Z3616,Z561,Z561⟩,(R u57 (R u27 Z1231 27) 57),Z1830,Z2695⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1426 u91 91),(R u71 Z1994 71),(R u117 Z2847 117)⟩,⟨⟨Z898,Z4047,Z898,Z898⟩,(R u27 Z1539 27),Z2251,Z3200⟩⟩,⟨⟨⟨Z437,Z3470,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4151,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,Z2551⟩,⟨⟨Z590,Z3670,Z590,Z590⟩,(R (R Z1317 u89 89) u122 122),Z1850,Z2766⟩,⟨⟨Z751,Z3860,Z751,Z751⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2059 u72 72) u112 112),Z2897⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4079,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1569,(R Z2297 u61 61),(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3315 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z996,Z4101,Z996,Z996⟩,Z1620,Z2348⟩,⟨⟨(R u27 Z477 27),Z3545,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1172,(R Z1768 u3 3),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1381 27),(R u6 Z1921 6),Z2793⟩,⟨⟨(R u65 Z824 65),Z4015,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,(R (R Z2141 u44 44) u58 58),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3339,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u117 Z1043 117),Z4119,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨Z527,Z3591,Z527,Z527⟩,Z1202,Z1799,Z2683⟩,⟨⟨(R u70 Z674 70),Z3786,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1413,(R u7 Z1965 7),(R u117 Z2833 117)⟩,⟨⟨Z875,Z4034,Z875,Z875⟩,Z1526,Z2188,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3415,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1698,(R Z2431 u112 112)⟩,⟨⟨Z565,Z3632,Z565,Z565⟩,Z1269,Z1836,(R u117 Z2729 117)⟩,⟨⟨(R u71 Z714 71),Z3828,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u61 61),(R u71 Z2002 71),Z2863⟩,⟨⟨Z905,Z4052,Z905,Z905⟩,Z1544,Z2263,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3489,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1126 7),Z4156,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1731,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R (R Z1875 u5 5) u53 53),Z2771⟩,⟨⟨Z771,Z3864,Z771,Z771⟩,Z1483,(R u57 Z2067 57),Z2902⟩,⟨⟨Z963,Z4083,Z963,Z963⟩,(R Z1581 u91 91),Z2304,(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3319,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1000,(R (R Z4105 u48 48) u112 112),Z1000,Z1000⟩,Z1626,Z2361⟩,⟨⟨(R u27 Z484 27),Z3564,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1181,Z1775,(R u123 Z2638 123)⟩,⟨⟨(R u6 Z644 6),Z3754,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1385 27),(R u70 Z1935 70),Z2805⟩,⟨⟨Z847,Z4020,Z847,Z847⟩,Z1511,Z2158,(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3373,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1057,Z4123,Z1057,Z1057⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨(R Z550 u44 44),Z3599,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1212 u72 72),Z1812,Z2687⟩,⟨⟨Z682,Z3792,Z682,Z682⟩,Z1417,(R u7 Z1973 7),Z2837⟩,⟨⟨Z882,Z4038,Z882,Z882⟩,Z1531,(R (R Z2195 u44 44) u59 59),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3433,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),(R (R Z4141 u48 48) u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1705,(R u57 Z2496 57)⟩,⟨⟨Z569,Z3644,Z569,Z569⟩,(R Z1291 u58 58),Z1840,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u61 61),Z2011,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u27 Z916 27),Z4056,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1549,(R Z2270 u112 112),Z3231⟩⟩,⟨⟨⟨Z453,Z3500,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4164,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1742 u66 66),Z2586⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,(R u27 Z1339 27),(R u117 Z1881 117),(R u117 Z2780 117)⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3874,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1487,(R u57 Z2076 57),Z2906⟩,⟨⟨(R Z977 u52 52),Z4088,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1586 u91 91),(R (R Z2323 u105 105) u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3324,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1004,Z4110,Z1004,Z1004⟩,Z1633,Z2372⟩,⟨⟨Z501,Z3570,Z501,Z501⟩,(R Z1189 u8 8),Z1783,Z2674⟩,⟨⟨(R u6 Z651 6),Z3773,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R u70 Z1944 70),Z2813⟩,⟨⟨Z858,(R (R Z4024 u48 48) u112 112),Z858,Z858⟩,Z1516,(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3380,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1069 6),Z4128,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1661,(R Z2406 u48 48)⟩,⟨⟨Z555,Z3611,Z555,Z555⟩,(R u57 Z1223 57),(R (R Z1825 u44 44) u52 52),Z2691⟩,⟨⟨(R u7 Z694 7),Z3817,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R u7 Z1978 7),(R u117 Z2843 117)⟩,⟨⟨(R Z892 u66 66),Z4042,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u27 Z1535 27),(R u123 Z2213 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z425,Z3443,Z425,Z425⟩,⟨Z1105,(R (R Z4146 u48 48) u112 112),Z1105,Z1105⟩,(R Z1716 u2 2),(R Z2511 u53 53)⟩,⟨⟨Z577,Z3658,Z577,Z577⟩,(R Z1295 u58 58),Z1846,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3841,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R (R Z2035 u8 8) u48 48),Z2890⟩,⟨⟨Z931,Z4061,Z931,Z931⟩,Z1558,Z2276,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z460,Z3509,Z460,Z460⟩,(R u71 Z1148 71),Z1746,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z619,Z3719,Z619,Z619⟩,(R (R u27 Z1347 27) u59 59),(R u117 Z1890 117),(R u117 Z2784 117)⟩,⟨⟨(R u1 Z798 1),Z3879,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,(R u57 Z2083 57),Z2910⟩,⟨⟨Z981,Z4092,Z981,Z981⟩,(R Z1609 u64 64),(R (R Z2328 u105 105) u125 125),Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3311 u112 112),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z990,Z4098,Z990,Z990⟩,Z1615,Z2337⟩,⟨⟨(R Z472 u66 66),Z3521,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1156 71),Z1754,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3735,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1378 27),(R u6 Z1915 6),Z2790⟩,⟨⟨(R u1 Z808 1),Z3884,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3333,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1037 117),(R (R Z4115 u48 48) u112 112),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1638,(R Z2379 u112 112)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3578,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1196,(R Z1796 u67 67),Z2679⟩,⟨⟨(R u70 Z668 70),Z3780,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1394,(R u70 Z1951 70),(R Z2829 u53 53)⟩,⟨⟨(R Z870 u2 2),Z4030,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1522,Z2181,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3388,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2424⟩,⟨⟨Z562,Z3619,Z562,Z562⟩,(R u57 (R u27 Z1232 27) 57),Z1831,Z2697⟩,⟨⟨(R u7 Z703 7),Z3825,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R u71 Z1997 71),Z2857⟩,⟨⟨(R u27 Z900 27),Z4049,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1540 27),Z2252,Z3204⟩⟩,⟨⟨⟨Z440,Z3471,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4152,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z596,Z3689,Z596,Z596⟩,(R (R Z1318 u89 89) u122 122),Z1851,Z2767⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3861,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2061 u72 72) u112 112),Z2898⟩,⟨⟨Z951,Z4080,Z951,Z951⟩,Z1570,(R Z2299 u61 61),(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3316 u112 112),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z997,Z4102,Z997,Z997⟩,Z1621,(R Z2351 u48 48)⟩,⟨⟨Z478,Z3546,Z478,Z478⟩,Z1174,(R Z1769 u3 3),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1382 27),(R u6 Z1923 6),Z2794⟩,⟨⟨(R u65 Z830 65),Z4016,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,(R (R Z2143 u44 44) u58 58),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3341,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1045 117),Z4120,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨Z528,Z3593,Z528,Z528⟩,Z1204,Z1800,Z2684⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,(R u7 Z1967 7),(R u117 Z2834 117)⟩,⟨⟨Z876,Z4035,Z876,Z876⟩,Z1528,(R (R Z2191 u44 44) u59 59),Z3095⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3417,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1699,(R Z2432 u112 112)⟩,⟨⟨Z566,Z3633,Z566,Z566⟩,Z1274,Z1837,(R u117 Z2730 117)⟩,⟨⟨(R u71 Z717 71),Z3829,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u61 61),(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u27 Z907 27),Z4053,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1545 27),Z2264,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z448,Z3491,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4157,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1733,Z2579⟩,⟨⟨Z607,Z3708,Z607,Z607⟩,(R u27 Z1333 27),(R (R Z1876 u5 5) u53 53),(R Z2776 u53 53)⟩,⟨⟨Z777,Z3866,Z777,Z777⟩,Z1484,(R u57 Z2070 57),Z2903⟩,⟨⟨(R Z973 u52 52),Z4084,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1582 u91 91),Z2306,(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3320,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1001,Z4106,Z1001,Z1001⟩,Z1627,Z2362⟩,⟨⟨(R u27 Z490 27),Z3566,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1184 u8 8),Z1777,Z2639⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,(R u70 Z1938 70),Z2806⟩,⟨⟨Z849,Z4021,Z849,Z849⟩,Z1512,Z2161,Z3052⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),(R (R Z4124 u48 48) u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1655 1),Z2399⟩,⟨⟨(R Z552 u44 44),Z3602,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1213 u72 72),(R (R Z1820 u44 44) u52 52),Z2688⟩,⟨⟨Z686,Z3810,Z686,Z686⟩,Z1418,(R u7 Z1974 7),Z2838⟩,⟨⟨Z884,Z4039,Z884,Z884⟩,Z1532,(R Z2196 u59 59),Z3158⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3437,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1100 70),(R (R Z4143 u48 48) u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1707,(R u57 Z2497 57)⟩,⟨⟨Z574,Z3645,Z574,Z574⟩,(R Z1292 u58 58),Z1841,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,Z2017,Z2886⟩,⟨⟨(R Z921 u3 3),Z4057,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1550,(R Z2271 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z454,Z3501,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4165,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1743 u66 66),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z613,Z3715,Z613,Z613⟩,(R (R u27 Z1344 27) u59 59),(R u117 Z1884 117),(R u117 Z2781 117)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3875,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1488,(R u57 Z2078 57),Z2907⟩,⟨⟨Z978,Z4089,Z978,Z978⟩,Z1587,(R (R Z2325 u105 105) u125 125),Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3325,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4111,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1634,Z2374⟩,⟨⟨Z504,Z3572,Z504,Z504⟩,Z1190,Z1784,Z2675⟩,⟨⟨(R u6 Z653 6),Z3774,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R u70 Z1946 70),Z2814⟩,⟨⟨Z860,Z4025,Z860,Z860⟩,Z1517,(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z368,Z3382,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4129,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2419⟩,⟨⟨Z557,Z3613,Z557,Z557⟩,(R u57 Z1225 57),Z1826,Z2692⟩,⟨⟨(R u7 Z695 7),Z3818,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u91 91),(R u71 Z1988 71),(R u117 Z2844 117)⟩,⟨⟨(R Z894 u66 66),Z4044,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1536,(R u123 Z2215 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z431,Z3445,Z431,Z431⟩,⟨Z1110,Z4147,Z1110,Z1110⟩,Z1720,Z2541⟩,⟨⟨Z578,Z3661,Z578,Z578⟩,Z1306,Z1847,Z2753⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),Z2038,Z2892⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4062,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1562,Z2280,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z463,Z3512,Z463,Z463⟩,(R u71 Z1150 71),Z1748,(R Z2593 u122 122)⟩,⟨⟨Z622,Z3721,Z622,Z622⟩,(R (R u27 Z1348 27) u59 59),(R u117 Z1892 117),(R u117 Z2785 117)⟩,⟨⟨(R u1 Z800 1),Z3880,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1493,Z2117,Z2911⟩,⟨⟨Z984,Z4093,Z984,Z984⟩,(R Z1610 u64 64),Z2329,Z3301⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
