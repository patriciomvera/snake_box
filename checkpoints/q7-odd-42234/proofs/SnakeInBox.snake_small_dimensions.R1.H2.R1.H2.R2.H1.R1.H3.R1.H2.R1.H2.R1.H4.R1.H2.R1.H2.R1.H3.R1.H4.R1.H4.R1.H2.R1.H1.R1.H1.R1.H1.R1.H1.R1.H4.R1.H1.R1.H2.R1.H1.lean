import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2466980 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1007715) (lf 155653) (lf 155653)) (node (lf 127004935774371) (lf 3424633) (lf 127004935774371) (lf 127004935774371)) (lf 17114325179) (lf 53332555767837)) (node (node (lf 1302673) (lf 141304358969569) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1105944) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 6913024035)) (node (node (lf 32437673631771) (lf 3277083) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286629) (lf 688152) (lf 33538930286629) (lf 33538930286629)) (lf 14832771277) (lf 62129454227497)) (node (node (lf 53330676293663) (lf 3359055) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221098) (lf 14630469716) (lf 855787295844221098) (lf 855787295844221098)) (lf 51132995624981) (lf 16980484301))) (node (node (node (lf 1089541) (lf 17181909176) (lf 1089541) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 3408255) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557171377) (lf 1135028616763637916)) (node (node (lf 1319057) (lf 9482770506747171700928) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 15033491552) (lf 12819226795) (lf 12819226795)) (lf 5436416069) (lf 57731139018789)) (node (node (lf 120409073868947) (lf 3424553) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308695) (lf 125355600674856) (lf 12819308695) (lf 12819308695)) (lf 7449862223) (lf 136904835915945)) (node (node (lf 2886000675) (lf 3293529) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311925) (lf 126458870415456) (lf 68723839311925) (lf 68723839311925)) (lf 6510256201) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 1711436585126035516) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 11275378728) (lf 32438613270563) (lf 32438613270563)) (lf 5570617411) (lf 140202833862863)) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645356941328) (lf 11275477032) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1044949476249731208) (lf 1044961022799544484)) (node (node (lf 10805813403) (lf 3391797) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023593) (lf 138550545711156) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192783) (lf 9150666052579047833768)) (node (node (lf 55528088969251) (lf 3309923) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138589) (lf 139654083887216) (lf 106115557138589) (lf 106115557138589)) (lf 51133398278171) (lf 17114718415))) (node (node (node (lf 1679505) (lf 14093884496544365527102) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 15301910628) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 141302345490653)) (node (node (lf 98966516703364) (lf 3211535) (lf 98966516703364) (lf 98966516703364)) (node (lf 3959840787) (lf 15302008932) (lf 3959840787) (lf 3959840787)) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 6375596059) (lf 3375425) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399003) (lf 123158187999296) (lf 34638710399003) (lf 34638710399003)) (lf 1728595) (lf 68727060930661)) (node (node (lf 125905692598437) (lf 3285391) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 999920078253867162) (lf 13577312604388730732592)))) (node (node (node (node (lf 548899) (lf 811059) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 3539321) (lf 11745419427) (lf 11745419427)) (lf 17114325151) (lf 68725718556701)) (node (node (lf 1433735) (lf 141304358772929) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 12080701492) (lf 7449485359) (lf 7449485359)) (lf 13893181639) (lf 15369789635)) (node (node (lf 50031738740763) (lf 3277089) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 15435874328) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906611405) (lf 66528037642313)) (node (node (lf 87045020344130017658339344) (lf 3244369) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 855786745484361882) (lf 16107044948) (lf 855786745484361882) (lf 855786745484361882)) (lf 5704818709) (lf 132507057823917))) (node (node (node (lf 565253) (lf 8523849851) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 3539327) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115288670369) (lf 69825498701903)) (node (node (lf 1543675923) (lf 9482761497348356702400) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 15436144742) (lf 16040583343) (lf 16040583343)) (lf 99135754491495030974873608) (lf 13134550210374361710628)) (node (node (lf 1286173) (lf 3195179) (lf 1286173) (lf 1286173)) (node (lf 104465954128022) (lf 138549740404776) (lf 104465954128022) (lf 104465954128022)) (lf 14966989007) (lf 132506789388457)) (node (node (lf 11208532131) (lf 3440987) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810909) (lf 139653010145376) (lf 68723570810909) (lf 68723570810909)) (lf 5704851481) (lf 16175194343))) (node (node (node (lf 756683911430455428) (lf 139104127525053) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102815948431523) (lf 12483338298) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 14967070879)) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751766697) (lf 12483436602) (lf 106114751766697) (lf 106114751766697)) (lf 50033081278531) (lf 61029942616163)) (node (node (lf 10805813397) (lf 3522869) (lf 10805813397) (lf 10805813397)) (node (lf 12953526453) (lf 12482936890) (lf 12953526453) (lf 12953526453)) (lf 101553310987325458780586000) (lf 15906660523)) (node (node (lf 55528894308389) (lf 3424613) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 104576584816600607743361050) (lf 9372026984762097385646))) (node (node (node (lf 1417373) (lf 141304358887615) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 16107217008) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 123709890896033)) (node (node (lf 10671546515) (lf 3326223) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 16107315312) (lf 12148170915) (lf 12148170915)) (lf 5436448837) (lf 62129454243941)) (node (node (lf 10805829783) (lf 3522881) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124558541550665754) (lf 136352327729216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107586627) (lf 68727060930605)) (node (node (lf 8412490009117514285188) (lf 3441009) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732417495893935505438) (lf 1810525) (lf 141303419347177)))) (node (node (node (node (lf 1597573) (lf 1859763) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 3391869) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96716463925156082222497824) (lf 123709890977949)) (node (node (lf 1695919) (lf 141304224686305) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 12886007872) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 15504007331)) (node (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 17046683672) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 132506789404901)) (node (node (lf 123708011454621) (lf 3375445) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311931) (lf 123159932829786) (lf 68723839311931) (lf 68723839311931)) (lf 14161600663) (lf 139104127590573))) (node (node (node (lf 1613957) (lf 8523833403) (lf 1613957) (lf 1613957)) (node (lf 128105521160357) (lf 1106053) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 12913153249393756454942)) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 62126769446959) (lf 16644104312) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035271) (lf 128108474425541)) (node (node (lf 6241361947) (lf 3178801) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 109963242962996) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 136905372803273)) (node (node (lf 11476983971) (lf 3440993) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187741) (lf 138553766936676) (lf 106115557187741) (lf 106115557187741)) (lf 8120967193) (lf 140203907735783))) (node (node (node (lf 630801) (lf 1153060608667254972) (lf 630801) (lf 630801)) (node (lf 11745452195) (lf 13422862408) (lf 11745452195) (lf 11745452195)) (lf 14161600707) (lf 17114587295)) (node (node (lf 29139004497941) (lf 3293449) (lf 29139004497941) (lf 29139004497941)) (node (lf 7084346957107568115856) (lf 13422960712) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13893214411) (lf 13208337187768711561254)) (node (node (lf 14832345237) (lf 3440955) (lf 14832345237) (lf 14832345237)) (node (lf 16711688377) (lf 126456320278586) (lf 16711688377) (lf 16711688377)) (lf 132506252353743) (lf 16040681643)) (node (node (lf 88255274414894044026257412) (lf 3359079) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808194401697948) (lf 122610379350171) (lf 62129856913489))) (node (node (node (lf 253969) (lf 140754603065534) (lf 253969) (lf 253969)) (node (lf 15906218155) (lf 16912523388) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 9445746397716005126304)) (node (node (lf 2214797335) (lf 3277077) (lf 2214797335) (lf 2214797335)) (node (lf 1466515) (lf 16912621692) (lf 1466515) (lf 1466515)) (lf 7315497029) (lf 66528037642343)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559963) (lf 119860189937736) (lf 105016045559963) (lf 105016045559963)) (lf 1728707) (lf 13429788193594314162220)) (node (node (lf 1368103) (lf 3359091) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 53332555816989) (lf 132507057660081)))) (node (node (node (node (lf 1335443) (lf 206716307046456) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 3506557) (lf 31339370061863) (lf 31339370061863)) (lf 11806208974138999439392) (lf 139103322218653)) (node (node (lf 270353) (lf 141303956250817) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 1106004) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 59930430972003)) (node (node (lf 120409073885339) (lf 3309863) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 109962437656616) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989323) (lf 136905372803303)) (node (node (lf 1335331) (lf 3490133) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 136354072559706) (lf 68723570860077) (lf 68723570860077)) (lf 14899888278) (lf 62129856897103))) (node (node (node (lf 581639) (lf 1711436586065690684) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 1187973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 123710025195679)) (node (node (lf 10403094675) (lf 3293443) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 17046757502) (lf 62126769446953) (lf 62126769446953)) (lf 936859236700815496) (lf 128108474179749)) (node (node (lf 4093878293) (lf 3309873) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 125356405981236) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 9150666052579048063176)) (node (node (lf 15235113123) (lf 3539297) (lf 15235113123) (lf 15235113123)) (node (lf 139100906021045) (lf 138553901154406) (lf 139100906021045) (lf 139100906021045)) (lf 1549304248956157976) (lf 140203907735727))) (node (node (node (lf 630829) (lf 69826438225983) (lf 630829) (lf 630829)) (node (lf 1417261) (lf 14630821978) (lf 1417261) (lf 1417261)) (lf 8338874188302428700867) (lf 53332690051153)) (node (node (lf 83418980732527781374738436) (lf 3260685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 14630920282) (lf 3959857203) (lf 3959857203)) (lf 13893198019) (lf 131407277777063)) (node (node (lf 2214846491) (lf 3211583) (lf 2214846491) (lf 2214846491)) (node (lf 136901614280873) (lf 139650460008506) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353737) (lf 130857723052202)) (node (node (lf 99517413499043) (lf 3539303) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 122610245001371) (lf 13577312605488510992432))) (node (node (node (lf 385055) (lf 141304359002353) (lf 385055) (lf 385055)) (node (lf 12684992677) (lf 1187847) (lf 12684992677) (lf 12684992677)) (lf 1026930679425286276) (lf 6913040483)) (node (node (lf 3825410069) (lf 3490073) (lf 3825410069) (lf 3825410069)) (node (lf 31339638579237) (lf 12080021528) (lf 31339638579237) (lf 31339638579237)) (lf 13758980293) (lf 66527500754985)) (node (node (lf 8191210140627843104918) (lf 3195211) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276715) (lf 131954818023496) (lf 105015911276715) (lf 105015911276715)) (lf 6241820755) (lf 16175177901)) (node (node (lf 10846892702916925472774) (lf 3539315) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200686117039) (lf 68725718605901) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 286727) (lf 1007699) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 3449251) (lf 11745435815) (lf 11745435815)) (lf 140200551866543) (lf 68725987057741)) (node (node (lf 1433745) (lf 141304358969537) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 11274616839) (lf 3288719403) (lf 3288719403)) (lf 12027628456416746422278) (lf 13060754226330580041762)) (node (node (lf 50029859676187) (lf 3440925) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339638464533) (lf 14630469656) (lf 31339638464533) (lf 31339638464533)) (lf 15906513101) (lf 66527500738633)) (node (node (lf 35736342732825) (lf 3457359) (lf 35736342732825) (lf 35736342732825)) (node (lf 855787295844221082) (lf 15033172052) (lf 855787295844221082) (lf 855787295844221082)) (lf 46734814781461) (lf 16980484269))) (node (node (node (lf 73733) (lf 16712007864) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 3441023) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728441) (lf 1135030266232406172)) (node (node (lf 1450129) (lf 9482770506747171569856) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 15301640199) (lf 16040452267) (lf 16040452267)) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 837756402579759250) (lf 3457321) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819259543) (lf 126455112319016) (lf 12819259543) (lf 12819259543)) (lf 100949364644900102929465414) (lf 128108608430249)) (node (node (lf 3422871587) (lf 3342681) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311917) (lf 131956428636256) (lf 68723839311917) (lf 68723839311917)) (lf 8120967253) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 141304224653533) (lf 1122313) (lf 1122313)) (node (lf 1342097980676988962) (lf 12080021509) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6644359235) (lf 140202833862815)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 12080021521) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 10537361557) (lf 3424565) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023577) (lf 139650057355316) (lf 66524816023577) (lf 66524816023577)) (lf 62127843418185) (lf 9150666052578913616040)) (node (node (lf 55528894275619) (lf 3342691) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472885) (lf 138555109113976) (lf 139101174472885) (lf 139101174472885)) (lf 52232909905947) (lf 17114718383))) (node (node (node (lf 1286277) (lf 1720444884026638398) (lf 1286277) (lf 1286277)) (node (lf 7315267629) (lf 15435874309) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 141302345490641)) (node (node (lf 1237015) (lf 3244303) (lf 1237015) (lf 1237015)) (node (lf 11289668610479358230546) (lf 15435874321) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 5436448843) (lf 1044962122311188646)) (node (node (lf 4228112407) (lf 3408193) (lf 4228112407) (lf 4228112407)) (node (lf 33539064487963) (lf 125357211287616) (lf 33539064487963) (lf 33539064487963)) (lf 6107603027) (lf 62129722662989)) (node (node (lf 125906229469349) (lf 3309935) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 999920078253801626) (lf 141303419363561)))) (node (node (node (node (lf 9518817198302440767492) (lf 679987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 3187075) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751483038) (lf 105180088500219139439820828)) (node (node (lf 1695879) (lf 141304224751857) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 12482723847) (lf 3154468903) (lf 3154468903)) (lf 127007486189767) (lf 15369789603)) (node (node (lf 50031738707987) (lf 3293473) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 16107044888) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8707854109071898132676) (lf 66528037642281)) (node (node (lf 87046200935750735069642768) (lf 3342673) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1548349) (lf 16643981396) (lf 1548349) (lf 1548349)) (lf 51132995510293) (lf 139104396091597))) (node (node (node (lf 1122437) (lf 8389615707) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 57349) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7121298999747529801888) (lf 69825498701855)) (node (node (lf 1812111379) (lf 3162371) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 16107044871) (lf 1450033) (lf 1450033)) (lf 114912455614661) (lf 13134568224772871192612)) (node (node (lf 2214830107) (lf 3244331) (lf 2214830107) (lf 2214830107)) (node (lf 101167016493206) (lf 139649252048936) (lf 101167016493206) (lf 101167016493206)) (lf 16040730831) (lf 136904835899593)) (node (node (lf 11476967587) (lf 3277149) (lf 11476967587) (lf 11476967587)) (node (lf 95507501207548606221221916) (lf 126459138850916) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8120868889) (lf 17114734831))) (node (node (node (lf 900799099506311300) (lf 140754468831452) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234467) (lf 12885426181) (lf 11611234467) (lf 11611234467)) (lf 14161584323) (lf 140202699612367)) (node (node (lf 29139004465171) (lf 3178761) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833321) (lf 12885426193) (lf 132503030833321) (lf 132503030833321)) (lf 1486230763086635074) (lf 61029808365607)) (node (node (lf 12684894365) (lf 3178809) (lf 12684894365) (lf 12684894365)) (node (lf 12416622761) (lf 119859250413626) (lf 12416622761) (lf 12416622761)) (lf 101553901283135817486237712) (lf 15906463915)) (node (node (lf 55528894341157) (lf 3457381) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 104576584825607806998102042) (lf 1974385))) (node (node (node (lf 1679517) (lf 141304358756543) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 16643981317) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 1153045214564942032)) (node (node (lf 10671546515) (lf 3490067) (lf 10671546515) (lf 10671546515)) (node (lf 12148170899) (lf 16643981329) (lf 12148170899) (lf 12148170899)) (lf 6241787981) (lf 66527500755045)) (node (node (lf 12819112095) (lf 3547567) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550600218) (lf 138551351017536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6107586579) (lf 68726792429645)) (node (node (lf 8412526037914533249156) (lf 3457393) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953575611) (lf 53332555817045) (lf 132507057856721)))) (node (node (node (node (lf 1204359) (lf 1728691) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (lf 11806208975238779568176) (lf 139103053766861)) (node (node (lf 927837191354318982) (lf 141304224686273) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 13422362631) (lf 7449468967) (lf 7449468967)) (lf 15503777987) (lf 1859779)) (node (node (lf 120407194837147) (lf 3309861) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 98967321215016) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 136904835916005)) (node (node (lf 864779649745649808) (lf 3391829) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 33539064504365) (lf 125358956118106) (lf 33539064504365) (lf 33539064504365)) (lf 14966907031) (lf 9298240007367613317292))) (node (node (node (lf 73735) (lf 8255135803) (lf 73735) (lf 73735)) (node (lf 128104447385737) (lf 139269) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933327044768) (lf 15101321435)) (node (node (lf 5570256915) (lf 3227907) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605737) (lf 16912449543) (lf 35737416605737) (lf 35737416605737)) (lf 128106595147913) (lf 128108474425509)) (node (node (lf 2214830101) (lf 3211569) (lf 2214830101) (lf 2214830101)) (node (lf 35737953542185) (lf 12080283700) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 136905372803241)) (node (node (lf 12013854883) (lf 3473761) (lf 12013854883) (lf 12013854883)) (node (lf 139101174472891) (lf 139653278580836) (lf 139101174472891) (lf 139101174472891)) (lf 8120770585) (lf 132507192058063))) (node (node (node (lf 368645) (lf 139104060407996) (lf 368645) (lf 368645)) (node (lf 12550791339) (lf 688133) (lf 12550791339) (lf 12550791339)) (lf 15235342531) (lf 9371954918371161129118)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855234388183685070992) (lf 688145) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410282221763) (lf 13208364209916567142438)) (node (node (lf 14832607389) (lf 3522875) (lf 14832607389) (lf 14832607389)) (node (lf 16711622825) (lf 131953878499386) (lf 16711622825) (lf 16711622825)) (lf 123709085556937) (lf 15235375275)) (node (node (lf 95119098552483) (lf 3408231) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 121510733439179) (lf 62129722695761))) (node (node (node (lf 385041) (lf 140754602934462) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 17046683653) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 1153045214564843680)) (node (node (lf 3825410071) (lf 3293461) (lf 3825410071) (lf 3825410071)) (node (lf 12550824099) (lf 17046683665) (lf 12550824099) (lf 12550824099)) (lf 7315628109) (lf 62129454243913)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (node (lf 103916399648939) (lf 123158724870216) (lf 103916399648939) (lf 103916399648939)) (lf 1728659) (lf 16175177957)) (node (node (lf 56627600613411) (lf 3391859) (lf 56627600613411) (lf 56627600613411)) (lf 12953575599) (lf 51133398294605) (lf 141303419314385)))) (node (node (node (node (lf 1597587) (lf 141303956185273) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 3539325) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421873) (lf 1135030266232520908)) (node (node (lf 401425) (lf 141303956119745) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 14630469639) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 59930162520101)) (node (node (lf 102815008776339) (lf 3326247) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 11274977320) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 132506789404873)) (node (node (lf 2617548835) (lf 3178841) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 138553095848026) (lf 68723570860061) (lf 68723570860061)) (lf 14094483606) (lf 62129856897071))) (node (node (node (lf 1122439) (lf 1711436586065559612) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 196613) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 15101321423)) (node (node (lf 14161191059) (lf 3326211) (lf 14161191059) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 196625) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 6241361941) (lf 3162419) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119913) (lf 126455917625396) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 9150666052579048063144)) (node (node (lf 8338730055520019054755) (lf 3162467) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021037) (lf 139653412798566) (lf 139100906021037) (lf 139100906021037)) (lf 12691900407449651839000) (lf 17114718439))) (node (node (node (lf 9887797121271134814212) (lf 1720444884832075870) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 15033171973) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 6510338129)) (node (node (lf 99516339626131) (lf 3293453) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 15033171985) (lf 3557187619) (lf 3557187619)) (lf 14698537163) (lf 131407143297191)) (node (node (lf 4228128799) (lf 3277119) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184553) (lf 109964048269376) (lf 136902151184553) (lf 136902151184553)) (lf 8265082710607389065360) (lf 129757540335786)) (node (node (lf 125905692565667) (lf 3178861) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 120410684874907) (lf 111225344864161882050265136))) (node (node (node (lf 647199) (lf 141304359002337) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 1105937) (lf 15906218149) (lf 15906218149)) (lf 1026932878448541828) (lf 6778806339)) (node (node (lf 2214797321) (lf 3162395) (lf 2214797321) (lf 2214797321)) (node (lf 33538661834789) (lf 12482723864) (lf 33538661834789) (lf 33538661834789)) (lf 14832738507) (lf 57731273269289)) (node (node (lf 1318945) (lf 3244363) (lf 1318945) (lf 1318945)) (node (lf 105015911276699) (lf 136352864600136) (lf 105015911276699) (lf 105015911276699)) (lf 5704933445) (lf 16980484325)) (node (node (lf 10847144907794593103878) (lf 3252619) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200686117023) (lf 68725718605853) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 286739) (lf 1007667) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 3473785) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 68725987057693)) (node (node (lf 1695889) (lf 141304358904033) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 11275395112) (lf 3288719399) (lf 3288719399)) (lf 13490512067) (lf 15504023779)) (node (node (lf 32437539397651) (lf 3522845) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782372) (lf 15033171992) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738501) (lf 66527500738601)) (node (node (lf 53330676293661) (lf 3178833) (lf 53330676293661) (lf 53330676293661)) (node (lf 855787295844155546) (lf 15301640276) (lf 855787295844155546) (lf 855787295844155546)) (lf 6241820741) (lf 139104396091621))) (node (node (node (lf 172037) (lf 140754200363192) (lf 172037) (lf 172037)) (node (lf 89464347790445215167578120) (lf 3473791) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557105825) (lf 1826911)) (node (node (lf 1712273) (lf 9482770506746634698944) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 15301927012) (lf 12819226791) (lf 12819226791)) (lf 5436416009) (lf 13134568226422340206660)) (node (node (lf 981871590655615122) (lf 3522857) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819161239) (lf 131952670539816) (lf 12819161239) (lf 12819161239)) (lf 14027448523) (lf 136905372803301)) (node (node (lf 6644097059) (lf 3359067) (lf 6644097059) (lf 6644097059)) (node (lf 68723839311901) (lf 136354475212896) (lf 68723839311901) (lf 68723839311901)) (lf 6510256153) (lf 13503521126143398363182))) (node (node (node (lf 40134926082057) (lf 141304224653501) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 12080685108) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 14967070927)) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 12080783412) (lf 132503030849705) (lf 132503030849705)) (lf 43435877294147) (lf 1062977070777794724)) (node (node (lf 12684861595) (lf 3473717) (lf 12684861595) (lf 12684861595)) (node (lf 66524279021593) (lf 105565599039546) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192781) (lf 16040960203)) (node (node (lf 29140078370853) (lf 3375461) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472877) (lf 139654620758136) (lf 139101174472877) (lf 139101174472877)) (lf 104576584825608357357961290) (lf 140203773452495))) (node (node (node (lf 1417349) (lf 14093884496544365527102) (lf 1417349) (lf 1417349)) (node (lf 4094009381) (lf 15436128358) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 123710025113761)) (node (node (lf 10256524826167014998022) (lf 3260687) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482931) (lf 15436226662) (lf 1482931) (lf 1482931)) (lf 5167996997) (lf 1071983720075411622)) (node (node (lf 6375858207) (lf 3440961) (lf 6375858207) (lf 6375858207)) (node (lf 34638576115739) (lf 126456722931776) (lf 34638576115739) (lf 34638576115739)) (lf 5704933443) (lf 62129722662957)) (node (node (lf 125906229502117) (lf 3375473) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 990912328639266970) (lf 132507192074449)))) (node (node (node (node (lf 1204357) (lf 1666398938913718322) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 3219847) (lf 15503515811) (lf 15503515811)) (lf 1581121) (lf 123709890977997)) (node (node (lf 1433759) (lf 141304224751841) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 12483354682) (lf 4228243499) (lf 4228243499)) (lf 15503794375) (lf 1892579)) (node (node (lf 10404224882845128286226) (lf 3178789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 16643981336) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 62129453998121)) (node (node (lf 106113677910173) (lf 3227987) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026805) (lf 16912449620) (lf 35738222026805) (lf 35738222026805)) (lf 12544200348022960848916) (lf 139104396091565))) (node (node (node (lf 1220741) (lf 8389615675) (lf 1220741) (lf 1220741)) (node (lf 101716168335525) (lf 1105925) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 69825364451407)) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622121) (lf 16107233392) (lf 35737416622121) (lf 35737416622121)) (lf 128106595147973) (lf 13134568226422339960868)) (node (node (lf 1946378261) (lf 3260715) (lf 1946378261) (lf 1946378261)) (node (lf 104465954029718) (lf 102266661453876) (lf 104465954029718) (lf 104465954029718)) (lf 13893198023) (lf 136904835899561)) (node (node (lf 12013838499) (lf 3318163) (lf 12013838499) (lf 12013838499)) (node (lf 106115557187765) (lf 131956697071716) (lf 106115557187765) (lf 106115557187765)) (lf 8120967241) (lf 16175194319))) (node (node (node (lf 237585) (lf 140754468831420) (lf 237585) (lf 237585)) (node (lf 12550774955) (lf 12885991488) (lf 12550774955) (lf 12550774955)) (lf 15235326147) (lf 140202699612319)) (node (node (lf 46731190509587) (lf 3211529) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607917) (lf 12886089792) (lf 132504104607917) (lf 132504104607917)) (lf 113813212455107) (lf 13208364209916567371846)) (node (node (lf 14832378013) (lf 3359035) (lf 14832378013) (lf 14832378013)) (node (lf 16711622837) (lf 123157785346106) (lf 16711622837) (lf 16711622837)) (lf 123709085573321) (lf 16040878283)) (node (node (lf 88253503491431971867082756) (lf 3506533) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 122610379350227) (lf 62129856946281))) (node (node (node (lf 1679533) (lf 140203773386943) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 16644087928) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 1013431976714698912)) (node (node (lf 1237139) (lf 3195157) (lf 1237139) (lf 1237139)) (node (lf 1532083) (lf 16644186232) (lf 1532083) (lf 1532083)) (lf 7315529805) (lf 57731273498697)) (node (node (lf 10671579287) (lf 3195205) (lf 10671579287) (lf 10671579287)) (node (lf 94905178115550791936065562) (lf 139650862661696) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12470404363979179180050) (lf 68726792429613)) (node (node (lf 8412526040113556504708) (lf 3482023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 53332555817037) (lf 132507057856689)))) (node (node (node (node (lf 1335431) (lf 15168323762) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 3441021) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779568160) (lf 139103053766813)) (node (node (lf 1187857) (lf 141304224555201) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 13422878792) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 1859747)) (node (node (lf 102814874558611) (lf 3211559) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 102265856147496) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 128108608659657)) (node (node (lf 1008894837821505680) (lf 3424597) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 33539064504349) (lf 126458467762266) (lf 33539064504349) (lf 33539064504349)) (lf 14899888326) (lf 1957999))) (node (node (node (lf 188423) (lf 2072701) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 1187845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 123710025195727)) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695672361) (lf 16912539772) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 4093911069) (lf 3244337) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542169) (lf 119858847760436) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 132506789159081)) (node (node (lf 15235080355) (lf 3490145) (lf 15235080355) (lf 15235080355)) (node (lf 103916399665325) (lf 131956831289446) (lf 103916399665325) (lf 103916399665325)) (lf 1549291054011318296) (lf 132507192058031))) (node (node (node (lf 368669) (lf 1153060608667254972) (lf 368669) (lf 368669)) (node (lf 12550758563) (lf 1089620) (lf 12550758563) (lf 12550758563)) (lf 14161633475) (lf 1843297)) (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320592) (lf 1187924) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13758980291) (lf 128108608643271)) (node (node (lf 8117414157133615939732) (lf 3277117) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703145) (lf 136351925076026) (lf 106115288703145) (lf 106115288703145)) (lf 132505178579145) (lf 130857723248842)) (node (node (lf 99517145063587) (lf 3424615) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 121510733373595) (lf 62129722499121))) (node (node (node (lf 647185) (lf 140203706269886) (lf 647185) (lf 647185)) (node (lf 12685025453) (lf 17046741118) (lf 12685025453) (lf 12685025453)) (lf 918844288368394372) (lf 1153045214430625952)) (node (node (lf 2214797333) (lf 3227927) (lf 2214797333) (lf 2214797333)) (node (lf 12550824083) (lf 17046839422) (lf 12550824083) (lf 12550824083)) (lf 100344827939109294114947140) (lf 62129454243881)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (node (lf 103916399648923) (lf 125357748158536) (lf 103916399648923) (lf 103916399648923)) (lf 14698569923) (lf 16980517101)) (node (node (lf 56628003282983) (lf 3424627) (lf 56628003282983) (lf 56628003282983)) (lf 12953575583) (lf 68725718605909) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597603) (lf 17181909224) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 3359103) (lf 57727649128485) (lf 57727649128485)) (lf 106115691421857) (lf 1008927827197264028)) (node (node (lf 663569) (lf 141303419248833) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 14630838362) (lf 16040468655) (lf 16040468655)) (lf 5436416071) (lf 59930430971973)) (node (node (lf 120407194820755) (lf 3375401) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416606359) (lf 119858042454056) (lf 12416606359) (lf 12416606359)) (lf 6375989319) (lf 132506789404841)) (node (node (lf 2885984291) (lf 3227993) (lf 2885984291) (lf 2885984291)) (node (lf 35738221977645) (lf 139652607492186) (lf 35738221977645) (lf 35738221977645)) (lf 14899789974) (lf 69826572574799))) (node (node (node (lf 1237127) (lf 14020088513050138345532) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 1089560) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 17114603743)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 1187864) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1044945627757707400) (lf 1062977070778040516)) (node (node (lf 6241624093) (lf 3227955) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119897) (lf 131953475846196) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412365) (lf 8855486620552901755048)) (node (node (lf 1351717) (lf 3195235) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 136355548954736) (lf 139100906021021) (lf 139100906021021)) (lf 1794139) (lf 16040911055))) (node (node (node (lf 1286289) (lf 1720444884832075838) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 15033475168) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 6510321697)) (node (node (lf 85771907383428) (lf 3326221) (lf 85771907383428) (lf 85771907383428)) (node (lf 3557187603) (lf 15033573472) (lf 3557187603) (lf 3557187603)) (lf 14698504387) (lf 1071984270166999238)) (node (node (lf 6375612447) (lf 3309887) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120764072) (lf 12885590080) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 8855378520966094717072) (lf 130857051963562)) (node (node (lf 125906229436579) (lf 3309933) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244511) (lf 999920078253867210) (lf 13577312605488510795824))) (node (node (node (lf 647215) (lf 141304359002305) (lf 647215) (lf 647215)) (node (lf 15906349229) (lf 1187975) (lf 15906349229) (lf 15906349229)) (lf 1026932878649892996) (lf 6778806307)) (node (node (lf 84626873552489231146975240) (lf 3195163) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33538661834773) (lf 12885426200) (lf 33538661834773) (lf 33538661834773)) (lf 15906480331) (lf 66528037642341)) (node (node (lf 35736342749213) (lf 3342667) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015911211163) (lf 138551887888456) (lf 105015911211163) (lf 105015911211163)) (lf 5704933397) (lf 15906676941)) (node (node (lf 96218610196643) (lf 3375481) (lf 96218610196643) (lf 96218610196643)) (lf 12819325103) (lf 53332555767885) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 548883) (lf 811091) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 3506553) (lf 15503532199) (lf 15503532199)) (lf 17114325167) (lf 68725718556749)) (node (node (lf 1302663) (lf 141304358904001) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 12080021511) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 1876195)) (node (node (lf 50031738724379) (lf 3211553) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 15301640216) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480325) (lf 57731139051561)) (node (node (lf 53330676293657) (lf 3211601) (lf 53330676293657) (lf 53330676293657)) (node (lf 846779546229620890) (lf 15435874388) (lf 846779546229620890) (lf 846779546229620890)) (lf 6241820693) (lf 132507057823949))) (node (node (node (lf 303109) (lf 140754200363192) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 3506559) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728417) (lf 69825498701915)) (node (node (lf 1204243) (lf 9482770504547611443392) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 15435874311) (lf 16040452263) (lf 16040452263)) (lf 7047028745) (lf 13134568226422340206628)) (node (node (lf 981886983952621714) (lf 3162411) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104465954128038) (lf 136350717116456) (lf 104465954128038) (lf 104465954128038)) (lf 14027448519) (lf 132506789388489)) (node (node (lf 6644129827) (lf 3391835) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810925) (lf 138553498501216) (lf 68723570810925) (lf 68723570810925)) (lf 8120868937) (lf 13503584176538181550126))) (node (node (node (lf 79791760533807327459983364) (lf 141304224522429) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 12482723845) (lf 11745468587) (lf 11745468587)) (lf 13356277955) (lf 17114587355)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 12482723857) (lf 132504104607919) (lf 132504104607919)) (lf 50032947060803) (lf 1892455)) (node (node (lf 14832345243) (lf 3506485) (lf 14832345243) (lf 14832345243)) (node (lf 11511308769138242289688) (lf 109963645616186) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 62128917192777) (lf 16040960171)) (node (node (lf 55528357437477) (lf 3391845) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472861) (lf 139654889193596) (lf 139101174472861) (lf 139101174472861)) (lf 104576584825608357357961242) (lf 140203773452463))) (node (node (node (lf 1679493) (lf 141304358887647) (lf 1679493) (lf 1679493)) (node (lf 7315234853) (lf 16107044869) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 141302345490593)) (node (node (lf 1252017190627065862) (lf 3293455) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550840499) (lf 16107044881) (lf 12550840499) (lf 12550840499)) (lf 7315497035) (lf 1908841)) (node (node (lf 10805829787) (lf 3473729) (lf 10805829787) (lf 10805829787)) (node (lf 94905178124558541550665770) (lf 131954281152576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5704933395) (lf 68727060930637)) (node (node (lf 6641602578041397330052) (lf 3408241) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 999919527894007962) (lf 132507192074417)))) (node (node (node (node (lf 1335429) (lf 1859795) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 3375485) (lf 15503581351) (lf 15503581351)) (lf 35738356260913) (lf 139103322218715)) (node (node (lf 1695903) (lf 141304224751809) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 12885426183) (lf 7449468971) (lf 7449468971)) (lf 13893165251) (lf 15504007363)) (node (node (lf 10404368998033204142098) (lf 3195173) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447603) (lf 16912449560) (lf 103916265447603) (lf 103916265447603)) (lf 5436465227) (lf 66527500509225)) (node (node (lf 123708011454623) (lf 3277139) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026781) (lf 17046683732) (lf 35738222026781) (lf 35738222026781)) (lf 14967005335) (lf 139104127590605))) (node (node (node (lf 1351813) (lf 8523833435) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 1089543) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 69825364451359)) (node (node (lf 5570207763) (lf 3195139) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688745) (lf 16643981319) (lf 62125695688745) (lf 62125695688745)) (lf 110514274869385) (lf 130307766132963)) (node (node (lf 4093878299) (lf 3309867) (lf 4093878299) (lf 4093878299)) (node (lf 104465551376534) (lf 105565196386356) (lf 104465551376534) (lf 104465551376534)) (lf 14966972619) (lf 128108474212521)) (node (node (lf 15235063971) (lf 3342687) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187757) (lf 136354743648356) (lf 106115557187757) (lf 106115557187757)) (lf 6510157849) (lf 16175194287))) (node (node (node (lf 368657) (lf 140754468700348) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 13422362629) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 17114587343)) (node (node (lf 46732801122323) (lf 3227913) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607913) (lf 13422362641) (lf 132504104607913) (lf 132504104607913)) (lf 120410416455883) (lf 13208364209916567371814)) (node (node (lf 12684861589) (lf 3391803) (lf 12684861589) (lf 12684861589)) (node (lf 12953526441) (lf 125356808634426) (lf 12953526441) (lf 12953526441)) (lf 132505178595529) (lf 16040878251)) (node (node (lf 88255274378863047984037892) (lf 3539301) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 122610379350219) (lf 62129856946225))) (node (node (node (lf 918828892453732484) (lf 140754603065566) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992683) (lf 16912449541) (lf 12684992683) (lf 12684992683)) (lf 125907571876035) (lf 1153045214564941984)) (node (node (lf 1302679) (lf 3227925) (lf 1302679) (lf 1302679)) (node (lf 1466531) (lf 16912449553) (lf 1466531) (lf 1466531)) (lf 6241755205) (lf 57731273498665)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559979) (lf 13422461000) (lf 105016045559979) (lf 105016045559979)) (lf 1794259) (lf 13429734148748914294828)) (node (node (lf 8412526040113757855876) (lf 3539313) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405471) (lf 68725987057755) (lf 141303419347153)))) (node (node (node (node (lf 1597575) (lf 2039929) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 3473789) (lf 31338833174565) (lf 31338833174565)) (lf 11806208975238511067168) (lf 139103322218701)) (node (node (lf 139273) (lf 141303956250849) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 688135) (lf 11879702699) (lf 11879702699)) (lf 8486430125394151096454) (lf 1876069)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 105564391079976) (lf 828761849185206420) (lf 828761849185206420)) (lf 5302214727) (lf 128108608659625)) (node (node (lf 1008911880453079184) (lf 3473749) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 68723570860085) (lf 131956025983066) (lf 68723570860085) (lf 68723570860085)) (lf 122059885166742) (lf 69826572574823))) (node (node (node (lf 319495) (lf 1711436586065690716) (lf 319495) (lf 319495)) (node (lf 8560118009301034123428) (lf 1089553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 140202833862875)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 17046683655) (lf 62126769446957) (lf 62126769446957)) (lf 1044949476249747652) (lf 130307766132901)) (node (node (lf 6241394717) (lf 3260721) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023605) (lf 123157382692916) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 136904835670185)) (node (node (lf 12013887651) (lf 3514795) (lf 12013887651) (lf 12013887651)) (node (lf 103916399665309) (lf 136354877866086) (lf 103916399665309) (lf 103916399665309)) (lf 1549304248150851608) (lf 140203907735759))) (node (node (node (lf 630813) (lf 2089087) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 14630469637) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235375299) (lf 6510338141)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 14630469649) (lf 1466419) (lf 1466419)) (lf 14698520779) (lf 131407277777095)) (node (node (lf 1302559) (lf 3162431) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 138550948364346) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353741) (lf 130857723248810)) (node (node (lf 125905424130211) (lf 3457383) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 122610245066955) (lf 13577312605488510992464))) (node (node (node (lf 647175) (lf 141304359002361) (lf 647175) (lf 647175)) (node (lf 15906250925) (lf 139271) (lf 15906250925) (lf 15906250925)) (lf 8412634141899923931268) (lf 1859683)) (node (node (lf 1677893641) (lf 3424537) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 11274616856) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 66527500755017)) (node (node (lf 14966841503) (lf 3162443) (lf 14966841503) (lf 14966841503)) (node (lf 103916399583387) (lf 126457259802696) (lf 103916399583387) (lf 103916399583387)) (lf 14698569875) (lf 16175177933)) (node (node (lf 56628003266595) (lf 3473779) (lf 56628003266595) (lf 56628003266595)) (lf 17114341567) (lf 51133398294557) (lf 9445818464107210014896)))) (node (node (node (node (lf 873787397950718084) (lf 140754200363192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57728185999397) (lf 3383707) (lf 57728185999397) (lf 57728185999397)) (lf 141300197744829) (lf 1135030266232520860)) (node (node (lf 1187977) (lf 9482770506747171700960) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 15033171975) (lf 11745452199) (lf 11745452199)) (lf 44535120453641) (lf 59930430971941)) (node (node (lf 120409073901723) (lf 3408169) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819308711) (lf 123156577386536) (lf 12819308711) (lf 12819308711)) (lf 7449731143) (lf 136904835915977)) (node (node (lf 6644080675) (lf 3277145) (lf 6644080675) (lf 6644080675)) (node (lf 35738221977629) (lf 125359358771296) (lf 35738221977629) (lf 35738221977629)) (lf 122059885166742) (lf 69826572574767))) (node (node (node (lf 1368199) (lf 14020088513050138345532) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 11274616837) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 15101321375)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 11274616849) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1044949476249747592) (lf 1062977070778040484)) (node (node (lf 85837127663781805736280084) (lf 3375413) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953443865) (lf 136351522422836) (lf 35737953443865) (lf 35737953443865)) (lf 62127843434569) (lf 9150634525732254580904)) (node (node (lf 29139809902627) (lf 3228003) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138605) (lf 138554572243056) (lf 106115557138605) (lf 106115557138605)) (lf 52233044189211) (lf 16040911023))) (node (node (node (lf 1417361) (lf 1720444884831944766) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 15301640197) (lf 3288703013) (lf 3288703013)) (lf 55530505150531) (lf 12986944728738600452128)) (node (node (lf 98966046916740) (lf 3162383) (lf 98966046916740) (lf 98966046916740)) (node (lf 3959840803) (lf 15301640209) (lf 3959840803) (lf 3959840803)) (lf 981897982156300482) (lf 1071984270166999206)) (node (node (lf 4228112411) (lf 3350935) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (lf 8855446076609906966672) (lf 1941613)) (node (node (lf 99517413531813) (lf 3342701) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 8191345281055680184474) (lf 13577312605488242360368))) (node (node (node (lf 9961593105864873607174) (lf 141304358969585) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 196615) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 6913024067)) (node (node (lf 1269787) (lf 3244315) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 13422362648) (lf 29140480991253) (lf 29140480991253)) (lf 14027432133) (lf 62129454227529)) (node (node (lf 35736342749209) (lf 3391821) (lf 35736342749209) (lf 35736342749209)) (node (lf 102816351084699) (lf 139651399532616) (lf 102816351084699) (lf 102816351084699)) (lf 51132995625029) (lf 15906676909)) (node (node (lf 11342766243) (lf 3408249) (lf 11342766243) (lf 11342766243)) (lf 12819325087) (lf 68725987057749) (lf 9445818463007429755056))))))
set_option maxRecDepth 524288 in
private def p2466980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x309e20284030125308e3db887910dd30764e389d7942627fa268cb0501aa2cda1b8c9ed13ad03060de86c2817f0dc45d480c109a21d443a9825304aa2b745508a5d17ae301c049852d09b214bc2cf801f017e2052603c4050ca221d21b8cc1d174e1344060825304aa093456e8aa114ba20bc6038b9109ba136c26b8371003e024c037812105ea185460f4c1d89a203041298255049a2b745508a5d105220ac5d48b9109ba136c26b8371003e024c0378c1d02420bd420281530705307e1c181770bc1307626880c104a6095456e8aa114ba20a44158ba91722137460f801f181b04842f044d1818209545508a5d17ae1342605c8c3139513460608253049a2b745508a5d09a2302c5d48829105e2e9c5c8811f024204640498bff17e601bc3aa86130a6e1772605c4d10182094c1268add154229746068ba710562e4408f81210232307c6058bff00de177460dc5090ea9303606084d106fe303460d80c109a20dfc60e874f102930760608add14ba051c1be8bf304a62a843aa8bff10ea046c60e44d1984e030460684d10bce2e444178ba910562e9c6118c2b108621ba615cc0d09a2179c5c8882f175220ac5d3884d10ee2f72613caa115ba303426885e7172220bc5d48c0b080a30a2611cc2310a61d1c43a4c2386f2306e42987491029134660680c104a6095412684d1172220bc4158ba9174e308c6138c1b185621ac4274c2b981a30a61768382984f1d1c433884c984720443a4884d10d60e0a60dc755108621c41bc881489a32b745508a5d0bca307c5d48829174e134430a806e981b0304129825515ba2a8452e8377181a2ea460d8ba710562e441b885e7183f19343258092983730345d480c106de0ddc1b9825304aa0ecc1dc8b61166e306c6118ba3184a2e8460f8877102a1d3c4384c258d1a2052611c8790f5621c260fcba5066e0e2c40286f1103227fc45f8941060e031460f4c21915e002a60fcadd1542297440a874f17fe21d40618175183b193c0494c1b954229745eb4c178e6e207260ac6c30d7a1cb40f34c118dce20725fdc00b03962fea606c0c106ee09541268add15422974414882f174e2e441de806f09a3184c2f283718aee15d400f40c195ba29740608371101e20441c384d1181a2ea4414882f174e2e441de83bb0bca303e309806e981b1344060837110220e1c1c4880f15ba2a8452e84050806302c049875918262e9c4158b910c96179a268c0c106e220441c3838915ba2a8452e8c0717521014201809309a2136c607437181822b745508a5d06e22ea460b8c0b0eba30341c3838505e60bd460a801e981b2a8456e83711752305c605875d0eae030452e8c1318222e9c4158b9109b6024c2018c0d0711305e1b88ba901822b745508a5d080a0e141c4881305e60bd400f8c110eb6304c5d3882b172219342f34c13877a2fca608cadd14ba137426a8c0f972220ac5d383bd077601ba1b8c0c115ba2a8452e8829105e2e9c5c8837109ba301c1c38c0d85e60bd400f4c0790522e9c1de8c1086e31d6c5f983bd0c2a0e1c40985e481832b745508a5d018205141b8811f02422ffc6028c0b175220a46088ba717e6303a602c7570eba09f427e806e86e303040a28add14ba2e441b8882b1809030656e8aa114ba301c09080bd05ea030408a811b17220e04417882b17522e9c2018bf30126303c296852f0b3d301e56e8aa114ba2ffc60b811f0232303400f82f30702301c3ab875d17e6136c5d380931052304a60bca5d15422e444178ba9182e007c1798c1988020e0260bcc1714ba2a845ff82ed0702301c60a875c982f2e444158ba7105e2ea452e8aa115ba0444202817102da2fcc1c08c0f10260bcc00f844f0b3d303656e8aa114ba047c08c8c0109ba2fcc3ae8ba71052303260acadd1542137426c8b91012620bc609c4031751301e0b78add1542297415480930f8214c45d48c0f105220bc5d38b9102322fca1b8cb9110562e9c4178ba9181e2b745508a5d07160dc40a2837507660eec1dc8b6100de2cdc26a84fb09a2301c08d8171003e1a543ab87950f561eec5d18ba118262e9443b88729827201440083370de220644fe89ff119222fc4e889410d9e0c140f881bd0375301e5c8882b174e20bc5d4880515ba2a8404987c30eae1a1c346884b173e21e443b8ba317922e9419b8bcf13fa27fc46488bf13a2250418281c9180e2c7a608cadd14ba20a44178ba717220eec26b806e981f2b745508a5d0eb61d643498695003e048408d8b91105e30366058ba8980f297456e8b9110562e9c5f98125017a301c1974c0b8f861f040494c0795ba2a840f88c0709a2080c0494c0991c2235602d88b111a9301e400875b0eb21a343ca86cf174130165f98ba6980722b406788ab9156002a600c69309ba1d6a5ffc6930d2a007a5fec00b17f7016c4558a0b11a52fe637e86a697ef01fc2a48bf591be282c4c24bf38f061e040374bf189b6192c2ee4bef85ce0eb41c14bed90222f425f5c76117d30e8441c4be7891a16525f2c00b00fe22bc50688e097c7238403f4be1906e2f7e4608a1497bb2e945c18bdb8b562c125ecc44d08921d525ebc5710ae6007a5eac2010dc52f4e378881897a3081c3714bcf8dfa20625e6cb3b0de22cf25e5cb870de22e225e4cbc9175e2edc3748bbc97932f245d586f117592f2637586fd1769) (ReplayFast.packedGroup 6 0x21e44264969882a231e463896897bf2f7c4e44d71869a0b941894d6f8a8e1f826b6c0a3013e081c11a4d6b869210d26b4c7950d9d359e23186a49acb1d7c4294c2187160c4a457ca0d115d22c6458846118413026604807e9ac703441834d61866e0b641c6830497c3081c19748d391a6016a500cbe11401357e38188ad88ca1a92455c8ad115535761ec838b0861356e1d0883a9ab303541834cb18ade32c23d2c07f0f4a239c4d689e290c30f7c4304977941625da1e8c44909f211ea1e7c3d100d20f3a6abc34f1aab081c11d4c81878e32026a9c7b504161b7a6a8c34f064d35366a686170f1e212a6a6ccad1a99353e0c886190cdd3536425884d0c3232026a5cc2b09bd34a624a8d289a93141423a4d478a0a11ea69dcd3b1a8e2c643808b749a8f1c3437f8b209a8300f4020859e9a7734ec5d64d3d9a7a1e3c3c88d409a8b1a143604d439a7a1e343c58d41981e01bc69fc3c7109d34f6425884d078a303a69dcb790e0e2c9269ccd3716ee1c1c5914d378dda1bbc58c4c0f8c2a303a69ac3f710e534ce1e183149a63122c36e4d2f8c7619aa4a4c7a90db923a64a488e9103134b631d8d2b89121672694c7b30db9349e13c806e9a4b213c4268d238c2a2fca690c68d0db9347e19888209a3b345c41b4d1b8662208a68bcc6f141d34563cb8c829a0b1eac6174cf3857208aa677cc3f138933ae5318c6714bd256e03f83e911ca27844ad4ce583c61ca435f4ce38eea212a670c6871029336e0f1872919b31a1c66bc7730d7d33462898cf2991f123425f4c5b86aa323a474c8c7141122f603f88bd11d1293e1cb8368946720443ab4a2d8242179a492c56f19dd24862238496916b0d34411400180023342079c3b910a500060008ce1149e03cc6828cd9116a29ca45fc121071122d64148cd714dd00060008cd0881f1e1c03740e7918e2492000c001149631546758a52800303cc00080e682c71e8442d40f194062482073cd0519c5000607980f101c6000451588bf02c6039c47a88b511c6346c1ec8cb9148628cc51583e107be01fc523850d05da316c19481f106a628fc20788c9143a28b442d879d14ce339444b8a5a945b18943168d150b31103e01380250046247449f8221081e0c3245fc8bf19b629ca45fc8bf05ca31241a688230dce07c451680270046008468b8a3f044e247449088c9118228744b2885f082a18941c58599062606a45eb4d1b99b229ca68ccd11107522fe5218ce514b6223444b8a6f117e299a3f7c7ef0d89345e014802718ee1b9c399872d0e42299c52f8a630f2e19e442e8a1d119227143544d158ade295a633c029004e319a676c78b19d9344e1fb8c929a232f7c4a14d0f8f2e343633c86cc9a1719e43684d098cf21e5c37486ce99870fac6614d0785da10041c14d058052009c0118821103a0d4c1a886e70e621c7c3958a3f1496299c5318a5f057219e411586a9138e247a681c48d0db932164388c8510e5340628784ca99ff0a940494cfd8e4a207267dc719103933e623f86cc99ef0d344104cf59282258a679c51510b533c61ab88209283284c4a04cdd99ba216a677c6330b3133466688a6a938f284c4e34ced8f1a01ba47cc9b711f133ae2d585a519d531ce5e9879718e533ae52d889b14d533a6398881c99cf12342ce4cd7911a335a672c5a514a5338e5278ce18b52294a66fc8c1140133766388bd291f7282c47d4cdb99a229ac66cc88119af294c2d28a5a99ab2804501896499a71cdc63b4cd18b56294a667c85f0a422172666c2e70705238603f810f11c223f650688fc99971d843748c38998f331c49f4cc989ba1792663c8c9143a217a662c3b90705330e1768328917f009c01283a1061a24fc4a088bf1285248e49184131186259a45fc8c9117e230450e8963142a217420987cf107133063208cba997f15443fd4cbd83c61cbc35f4cbb8f8221ba65cc2e5069a0ca265bc391107532d646189229967203449f8a1f13e132c632284db0bcd32be31985e0995b1e440374cab8e4232a61ad881e994f1ec44384ca59076328e4ff8ca19426284264fc89b1039327631f8598993721fc40e4c9987e22fba64bc8bf13a53256313885e99270b941a4832898cb31944914c918c92167a647c2cf086932363ca86de99171eac4374c8989ba179a643c8c71291321632887b90125320e4648a1d10b932061e2806e98ff27fc509894106112666172834b06552316462899898fb22fc4e386a898f7223c4104c79933226dc4a349939426264a63bc359104531d6605894498e72174638c9fd18df287c50e4c6d987e27f2635c6470b3d31a645b810e98cf19e43544c6593da2812631c2f105de007a48bc9fb122d31861a8881e98bf1ea436f4c5d86ce2536464894c98b70bb41978a35145a0ffc1fe809298b30b6462bc027004a0c2262ac3511041314e389881c98a31dec4264c4f8c7e19ca626c48d0dc525c64fd8970989701fc47089d7916224a4121492d93ae250245bc901116e24b41214c4985ca0d341954c47912e2072622c48d0e3e1b8c407859a988727844964c4185b20e5c1824c3f943e274261ec50500dd30ee23286a8987319e43534c2b89f630aa61bc6c10d7e141c23a4c318a6a30c261ac2550eb930ce3d4875c98630aa40494c2f90fe21ba616c9d1143e2472615c4fd10950dd640983750bc1)) (q (ReplayFast.packedGroup 6 0x237c03f4e7b8a0a1b0a73cc63d10e539de3028e75875220ea739c0d107520c1a738c13b060d236e02d89ad11b539be3af86c293d717bc5c049b393d627b44d94e399c721f5a736c72d104539ae41488389cd319e45c248af915e002a519ca33070134863ca8797170e12346904e6784a60e024b6ca0d12d90ece1d9884c9ccb1eec43841b3836606c41c04e638ebe398634386be9cbf20ac2f7883694230e2c5098a11107139763dd88749cb70a7c1c44bf58a962fd403f4e5984aa0e0272bc2e7070139562b785989ca711bc35e4e51890a1652727c64710e939362b788149c971ccc40f4e498e5a207a721c8290ec220e25ebc2ed069e330c7218bd71715370e3b08e3a93a3370c4e84bd7869e0c9c0ff820317ad391e39b882497af0d3c54c8ad514aa2f5c07780ed1602024c00f848f0b2a18ec5c185af16de391639b88229c870d3c176832703fe080c6618a9915aa29545eb80ef01da2c04049801f0b62123c5c1863b0b29390626c84589c7f22742ac87fc9c7b14ec25f4e3b8fb238e641c8e379942279a71ac4730d7938ce1c48381028a30123c4c75f0fc1103e3c4840e9c63081c1934e2f8e023602716c20d065d38ae2ee827d028a30ac0374d798d2235e2712cb1f17462ea45a68e2185720f7c2094da587fe30c26c2c92d0609108e30b861900dd107e211841f064d360e035806d079935ce0bb840a9a0b1bac40c8c6d0da1321618b8313029e037261bcc37184f00c43604c23984e308c01e803f18922a22611cc231b0a21fc6428d0505361ee443f8d8510de18f46118ce91c4238946c149f393e62032682cd851846024c3288d049a83075c35f4c27984621fc6c28c270c8e15bc439886f1a821ee4204809299ff00fc67f4c279846361443f87750f5635cc4388da506de309c3ac80171a9538a63dc840310e1308e3278c229c4f1c943624e238ade17826d2c87f1b4a2072710c7f70ffa1e2c2ad4da590fe3614438886f0c9e1944711838b0dce1c6439287310e66101c710809305b22aa45488a95154a2a1433c83331b4a2a62712c7eb0ab614044254e2387f20f141e3841b012628c4676806f109614043fd4d8590fe3612710ca8d0126387e2048e1d8ca221ca70cc1c91c32230270dcab10125264640689910d99237e50588de9c3331d41824cef8d9a33bc3524e1790ea21bc1f888a89c2b0adc3f04e1385b20c12708c87710dd383e41488369c1b0ae43f04e038dd21a924caca0313290dfe1bf88149393280c4e44c63864220825ffcdf70ade19842ca8599147229f40768c6317fd23de50188f698c7380c631844f0bcd1d4e3a985e69c171c944114e0990521d846878dc5106d381e3a983889c0b1e5c6d84dd58ef63752631ca3914fa318a701c08100ba0bb4700c2f1024537fe1728814915b19e43b088ac9bfb0bb440a4dfb8f2a1d5a6fcc5a315a937de33080a5014201740308ad50c3a18846f18d9715d92ffe5ff881498e331c442d4deb9bd6217a6facde512cd37ce05180a107b2373a6d0c7951b4137c665b8ca3103137be1738ce09bdb0bb46704deb98e220626cec0a5013e1b9c3788d9d097d37a657685a715a9379e51287df1bcb27b44f54de3911a19ca6f0c2e71029377e1ef885c9bbb1c9c3ff48e391c601fa6edc4e50995376638886bc9baf1eec43749b5936e26d26eac81309ba30041bf85e69ba709541c44dd18ebe1afa6e7c351086537364168397107532de4168cb69b971e5c42d4a01979e1d845004dc990b6371e6d586d29b8b30fc5074a1d943a370e50f89e49b831f243aa4dbf9a2e20ea6dec8371a2e216a6ddca01103136e638488189b6f208c1a888a4986b1a5461a4db585da0e026cac75f109927561ec87d90f2a21c2460c1c918711986030805d0cc218f4323861c8cc3365456a866115ba23044ea8ae89b0f072435449d59b0e27526d7c74f0711361e2d18aed0e62325a4eac775014a028c3ff888b1b0d23066ca866115ba018402e861d0ade173c56a85a115a2361c57a87cb0c4a029404f8085010629f40308a3913962b943e487971b5e2b8437486791b6a11ec25c847f0b261b344ea88c11446216c431883107b22b24176881506520cbc34a8353042136d6041805f003a1a4c3ae881505da095a6d9c2150fb136c63468ae49b5f020c02f877b0d0e1d6c40a82ed05de095a6d3c7130f91368e3af86a49b3b12345724d878b462bb264bc5a115a1272e052809f1193123438f84be91870354184466195ea2b5431285e90cc218cc56c8563105e3674576881d1b4e33dc5628daf11862b0439b8da291872b9457086790dce07244648ae90e622b442328c3b1396230c4cb858d01aa2af2464c21315ca2b8433c86e70f96232439e4991992e27ca464c797014a027c55e80d510b6287451188c9118226444ea858d1b0e1b326d7c72b1b4536b62d48ad09b57288c6d4ca0313a9369e40e871f1b47368c5684da583920c1463a8c3a9b4716a455e4da18f2e2b946cfc68d0ea936766cb8ad49b371dd44264d99818a16326cbc5ab15793656030805d0c4618cc3104d9385ca364634288149b1f0d0c55e4d8d87b2217a6c5c38b1075362615c82289b0f116c23f84b89b0b029405187ab1b071dd43fd4d8185721f626bfc577024535f660e86a69af708343724d79841a1b8a6bbc60f109d35d61ef8c949ae7) (q (ReplayFast.packedGroup 6 0x3c5e22d81bd1a893c56343877b1096213435e85051e27054c30e4f11918e28a2787c2b90666104a786ca23144228a44a1894f118e3c2e18383691d52105409580ab02b2043c06c88ef11fd3c264c78f079442216a782c7251cc13c0e34287130db93c0634286bc9dff149c2ad4efd87ce0f946044efb8e32207a77ccef316b53bde410835115f93bd60858bfc9de71c7c40e4ef197e632044264ad995b2005c0098015134d3bbe16c898e9ddb20c44198b9c9dd7212c42783c717e53ba6177821092f7132c459897a9dcf241c0c44ee38cf63b8a663c3df198e28e2772c8fd17c53b8e33e8be49dc325e42654edf9dbe0d0419b8b129dbf2c5c19d8b2e94730e3451c4edd906220bc5a54edb848e1d6276ccba50bde2e6276bc64f0ca2005a76acec108a6166a769cb170e022d9a768c2551c6515062a2854118113b3e0b881249d9b0a8c15381ba9d97082c3724ec984aa3a043ab4ec79d021d52762c0910a5e3b0e3ae8a1f04ad3b06020803d0b353afe5858e0d15ed3af60b88122984f00bc6134ebb969a2d1c2d78afa8daf14dc329808d02ea1f2436b859a9d7300bc01683169d6f1a5417488149d6b1f8c3f487549c5b20b44148b589a9b353470cce190b5a16cc5824e1996e616c457f4d4d974a2c342d78b7a9a1f1a3c36e4ab98e021c2c5d74ab5862a0c6c17481e895632c9c5aa8b3f15322eba556c5b1160d2aa60768328954b20ac4168b4a954309ac3ab4a9d905a373441b876116712a661cb882d0ec229f46888838952b00f401f832c952301ac0914a8d808200fc3724a898eaa287c3c94a8593da06c41934a0d83562832540c70b103129f60e48c4094f70c5c18a827903d129c638f882294730b6419981c9060928c626e8458943f1d54138875c9427061c19f8418941b09b40f34a0b838e30e24d9c65f13661f82501c6ef1c3127ee44a8d4c93f31ba4687401f94d2007a4fbca5513ed27d652689f493e729c44f949f194ba27c24f6ca6d13d9278653a89e0938729444e149c1948a27024dfca3d137d26f653289bc937729844dd49b7948226da4d6ca491359269e52c89a6812728e404949a5947226924afca3712bd00ee015803a809300ac024404b8056012a023c0970066011a049ca310125005e00b8092802b005404940138026024a00fcaad003d27de54c801e93eb2a4400f49f3956a007a4f8caa1003d27b6558801e93c32ae400f49c3952a007a4e0ca89003d26fe540801e937b2aa400f49bb954a007a4dbca85003d26b6546801e934f2a7400f49a594fa007a4afca7b003d0226044801e810f021c00f40418082007a01fc03f003d00ee01d801e8117022c00f403d807a007a02dc95f00b5002e4af800a9237257c48d407f935a01fa45cc9ad117126864d689a0921726b448548d1935a2342479c9ad11e523664f088d89177278445d493793c224da482c9fb120923ae4fd88ea91cb27ec47248b393f622ca4cec9fb133924464fd891091eb27ec47a48ef93f623ba467c9fb119d1a0e506868292f328344bc4929941a24a2487ca0d121d23b650688ec927b282c49e42e394160b8a4abca0b12ad249e50589269307280c4c1498f942627ca27aca1309e9263650989a6929f284c4a74981943e2602473ca1f11cd25ae50f89a4827f25ac09f495392d6254a05ac9b70169148e4f68522901b27e4406498393ea20324c0c9f1101925fe4fb880c8d0726f4341493d93761a0a49dc9c30d0524164df868292072704341456d931e15b2475c98d0ad9148e4c1852291cf260429144f592fe13d2171c93b05c5239649e82e2827f241409f48dd920604fa05ac8eb016901fe473807e91b3239403f405b91ba016a46bc8d700b522ee46c805a801722ec00548b99172002a459c8b3001538263748e0899df19e467748ad8de622b26a1c8931a85341633c8d0490c320c44304da580823692654c72d1951354e1778e2c998b0b9c66248c18dde23026a7c6911aa5039644a8d4e806b00d407242bf81360afa619c68d18650af604d82bc8583026c1604189813206220c5c0990315036601280d88577026c15d41d1804e07420e6c0270399073e01381ce83f300dc0fc41fb806e07ea241c039090511ae014846a88d300a42344549813a1522023c023008d152e04e854a9d6720a45f44eb190522172757c72b10450ece44783b2924301044904d49806235226a3c0311a8d125e020849688f300c423c455b814a156a2afc0a50abd1576052855c81bf00b406f40dd805a0372169c0a305a50b4605182d0832702840c941978142065a024c03b0091012e01d804a832b02840ca4c31808230c223ac03108e9038601680e085ab028c16a41ef805e07ba108c03f042111ee018847a88ef00c423b447d806211f20f6c02f03d907a601781e883d700bc0f541e7805e079a1e8c03107a13ab61768e309d571a1c3be86be9d53061c19a84149d4f054c3118ea580da0f5a751c4db0bb93a8644c8e4a9d3f12543724a1d943a21723fec5370a521ff224dc49b0fad3a7626d868d0f7a1d5274dc72110452f5e1f58bd69d33136c29c4e9789123a562b785949d2718943364e918e8e1afa747c74b0bc9250e50189429d1b05042174e8b88de1162744c4730d893a1e37388229d0b1a146814e8382e20e0a740c7770ef201ba73fcbf3109939f6126838091bf) (ReplayFast.packedGroup 6 0x2fca7ccc3e71f313e6e0e48a29118e17f45b1877b1f3328a446385fd1f2b0b647ca4f978ef6298210ec7d7043a1f727caca2312863e4c4264f858b7a096442d8a231442253c51488c709ea250c16c8f851f270e2c7c8c3071f13035477b4f858b7a096442d8a231442253c51488c709ea250c7bd82d918ae213c4268bff0c2a3df47c483091f0e3e127c6c6970e021bbc7c68d431f1f33ec5324f8d9a763bcc5da4f858ebe288c4e48f851f1716243564f899446250c7bd82d918ae07247c28f878dce31827c2c75f144a37947c0802b006229843c28f8394d216843eb8a510a761cac2604f818ebe33b469e8aa315be2eb47bfc7d90fae0abc2a04f7d8c2a24de5268bf289eb250c7bd82d907be0e342098e13060e0da41b382ad056606fc0678c6884b3347c27a82d904b2216449b8b17071a2bdc7b6c0d51d5233d418344c58d2a092c3ab425994822b042de8abf147e2a0c27a862b0c4a15bc7158c0f04b2131458b861319023db2262c3df098a217227ac937162e0f7c42f8d1f1452231c510894f1446250c1c683df150628fc55f85bd1c2617f427a84c4926f29045608ef08bfb0e340c0841489eb0e4c5208ac105b2072c12d8b2106ce34f41ef8b16898b288c4a18f7b1452231c510894f05b20f7c1c68d2508260da41b38e13060e01f4055819d021e23fc4808911116624dc45d81cf08c20af42fe84c50ec6151427a4f7b85b20e54772c0d7060d349651488c71442253c511894305b20f7c1c6836906ce0c1c20980ab021e0a0c7724d019a0220c45c74d0188d634946808b8c9ef3005c009803e9e5b1b0435e81a91e593dde47e892904860db4055810e9eeb24a45f14f6f8d0a1dcc7b74f738d0e1dfc3614f718d0a3dbe38886be9a032e3c6808b8a9ecf1d8c2a287d69e1b062432f4d0196360cec54b8ad314aa2b5478686250c5618a42b78d011c5627fc5048c0f1282253c4638f6716ba0f147b6c78310993d9e16c83df071a3d9a7b5c77b15c123a60e4870511d2384a7b4c1c90d5934962358d2517193bfe1998efe9e1728a44638a21129e288c4a182d907be0e347854eff86723bda692cb8f05b216f456a8a5516362b4c54b8f0d0c4a18ac314856f1c56184c6078d1f1a4a2e1469e879116ba0f7c1c68f691dfe21744b289631286253c183836906ce02ac09688e1851e23827b4c38d05b2288c5108a291286253c4638f67860e0da42098ea9082a02ac09582ad01b223bc4714d2595aa295478686250ade38ac60786150c2634944b28a2317e63bfe52a8ad5109a0e2c640827516ba0f7c209885d05721e545c48ce90ff63bfc2ca4e2b909e212c71585e09a4b072452a8ad51286384c1c58d249e1b295456a82d90b7a3d9c5c28d3d16ba0f7c1c683331e1a217a7b3ca5515aa331c5ae8ef19dd6184c30a8ef088d711ac7b2cb371ec72ccc7adc5a515f111ae2358b831eb63d865ed8ba49ebf123438d89489eb711ac5c18b910ac63bb47af8b9f1eb62c127afcb1f05b23d7c49f89810cf22e8458285a91de62dca7afc1c91a3e0b641848f5d81aa2c127adc5a9103a1cac5b94f598e261c947abcba10f2e2e8a235c46b1e993d561c58c509ea71dec3614f4d971e3c662d28b1088d73bb479f846b1e32189c2d18b808c0318042fe88d49e770cec793c2d91e4d3c662d18f189e370c242c1c8070b061aa278ccf3f06762e045c68d0113fe27f44e38941131a31bc42f885b1e362e141ef8b5d14aa2b5419d81c90e0a384c1c583611dd621342f4875f0b8e201c3534d0190321b9c38286f90e1e1c2c5c28b8716de2e24342848d0f0a1b8c35e86bf08de06a44fb85730bdb0bc440a446b9dda11ac5c68b9b1786189c2f6885f07be3cea2f6c6270bd6158c5378ab305b2288c5108a271452260c4c689b5118e16942e285c7020e042c0848d01176220744108ef70e4a0cc41ef838d08260ae45df446b9dda17b47a68f18887b10f42354f199e323d465c58f4f8b4a2c3278cceed10be0f7c78a885f07be23ca2f6ca27136a28844c68a2305b20d7c2f68b8b14d62abc5cc85630bd6189c4c185a50b8e171433b8107021604242618d01175e3c643bd884d10961d6c0a9826f0546187412b850503561b0a680c445198e19f4457800b120e25f40c4865f09c634022f6c5ed1e9b189c7a545ed8bda3d2e6ca8b809e8b15942b388aa9b2b169458145ed9b2a17b44798f158b4a3bda479cf45104117b651488c7144226344a78a2312860b641ef838d06663aa41b48e13060e10541b3841318ae041c08581bf038a026415c82ad048624bc49588f311b603642f685630b8a260c22288b315462aac3928f149e932d8c3898b649e8b0d445ae4d959a3e072451189431c260e2c7a28c111b293d1633c8a2312860b641848f4501aa2c2477985a115fd3d1e2d08b5a9e8b2e1c7798f43960216bc5b74d95944627246ca86a69e83168c5934f3f9636169457b4f3d81aa2bda2b5c56b116537ae1ef83411bd5277e3b8805b13bd3cee62a8b6a9e732b8c5538c089e6f284c5884f358ad2263a799c1f503e62f92638cc7110313cc66b0821d08253cbe36086bd1e5b09ec0f34f2b964e3c3c5de4f298572104a793c3931e4b07141824f23845608a40cd81fa9e430ae45094f1f8ad615a40848be49e3b0d445ad4f1b8f2a3c66343877b0eaa212c4268c2b1e25)))) (q (q (ReplayFast.packedGroup 6 0x246c0fd84a69ec301fc4718903119e1b2c25348ff91fe2404467891711b2058c2538f41834a07ea34cc8d511b622ec48a893317c6277448081630f3a043c15f876f000a072434c81fb044523ae16c8f27060e22ec0558901021d15b651189511b9a180c1cb88391cee0f9416c865711d60db412e88db117624bc1218005001215b2475c3e507ce02cc08788ff1202233c48b88eb11b222ec0048163038a3c9c13181fb128a32d4253c2230442129c023455b84b2156c5d48b2b1be737cc19c8b109be717fc6e68a1512860b641cb830701aa2c422adc25906be38b46f9855b163e3d047d782d9072e3d8442f8a231442250c65083070b0e37327b0c2d9072e05841b489511ebb250c7ae4f419ec22c7c2de8fb11f5e2b6c52d82d9072e3ecc7a0885c9f670b641cb879f0f460a3c5d18ba106ce1a3438c895112a6250c50d8e1314fa20e40de8dd1173d3ec658f8adb14b62a7c2de8fa51f5f0ce45824fad925e090a7d5c2d9142a283c4a18983129a0da41b381a7048601540e2810f1f53033c1854fa585b20e5c4128ccf1e83288c51089431942253c7bd8f271b9a0da43038f4111f6234a412c2d9072e236446f8901104a373441c86070c12234c62ecf2704ba317449f482585b228545078943129a3d041b4455b8b7a0b641cb85ff1b9a28545078943129a31bc1b4836710ba217c14786250c5618a476985a10b4a156c55f8a83163223642b789010b2a3d042468331164620943cb87311649156e50a85bd072e156c14789431f493e9e06b830a9f4b384c79388b79e8206fc45b4f4185b23dec18380cf021d37ce12c83df1e8237cc62a8b609f3b0f7c77b4f918bfe373450a894307be0b641cb8f909e833e747a08b1e9f3b3e747b04fa384860db27cecf9d1f430cec7cfc33916193e762ff8dcd142a250c16c8397060e035427a425984b23d927cdcb3d0f2e2cea7ccc84f109a1e446074f978b462cda458cd0113021aa416f88b09a0319f433d88ae88d719f40fd425988d609645d38b8317522c7c56d8a9f05b216f46808b61071a0ccc4d78f5c9f071a1c7c149af871a0f7c41882d9127e2534637836906ce217442f8161051e1484318c8bd135e18c27aecf5d060d340656e8a5d1de1096668082591f2b169458745658aca159c4574f8f88b61b027c5c6851e06124c61b4f198362095a12ccd0108d609644188f1884b309647a64f6d871a3db27c1c77b0d7d3e0617782f113c13d3e10684951ef1096612c8ed38b463d3a715c033006e089a713c097013608aa69fc23f0ead348e14482930445310e42885e1071603fc1b4493799be254227ac5a31619096612c8eff09e9156e1998ef689eb315412c8c4309ea0b641af8e2b1a7e189442c855b1c4e25444b28937109e0e2c1b480ff1c4524de691875f05b2185449b838d14063b4c7c78cec8ab70d7c3ca884d10960e2c6c186151c260f344a0827504de258c2ad87951da62d9c3cb8b651efb1a343ab4ed39d52104c15c8b0a8ab71fdc3fd87310ab614943ac4d3f86be38ac12c84f51a7e389c511885f07be24dc30a8ed30ef62d8a769c84f0716384c4a28c0b04b2389c511885f07be1d7c16c8a031da62d9277cc4650d593b4e3af87751da61ab42328ef89c4f250c709838b071a3df44274d3f909a0e2c709893f18de37cc42f44f5837a072427a8d3f109a212c1e28bff181e00c453086c51c4e1c4c534879714c913d627a81c906be3e043128e2b0c56348c7c14e2b80ba017c5ff83cd109d348e7cb856f1a4638aa7c1c1c9037a1e541af884d109618541e682751f162d8c78a8f830d7e2d9c3428f8d8f2e2d927c5c84d04ea0e2c42c81c90f2a3e2c4a089631d52104c58382b91f062c2a7c5c84d04ea0e2c0e281bf03921e5416c85bd1ef60c1c06780d5160e3e0c58582b90f3e104c4b1894f06d231a41b34f838e4a1fda7c0c85f07be3dae2d28afc9e2b2d8c7a487250f2e2d9a27ac1c905b23c5427a83e71f353c5678a8d3f9f2e3dac69f4f159446250c7c544f58b7a28a44638a21129e288c0e484f516c61dec7ca4c4384b23e0c3158c431f023c5269fcd3f17e53e1e395881c9f030b645118a251286379462b8f7b1e4e384c1c5838d109e21345ff86151efa3e1c7c68f809f0f288c4a18e13071621343af838d109e2ffc4e48f7d05b23e1c1844c4398863c527c9c6870d853c5642e8df387be3c52621c259038a07240138f830c5218ac31282d9144628845128943129e37947bd8c431f163e3469f8f8117fe213c2b7838b0bc203fc6f983689a7f185469f4f8d8ebe28bc51b8a610f0a29a46088f7e9f0330447c04f8b909a212c1c583c517fe0c1c6078d2581aa28f2621ca2312863dec510894f038a06fc16c85bd18860f941ef8a4d159a2b2c5478be30ade38ac7be884d07163ddc1834c439446250c7bd81c90b7a310c6928a4d159a3df47c2c56f1c55349651488c7071a105420980990572349455187851555310e51189431ef628844a781c5037e0b642de884d07160c1c1b48367019e0354087890118863bdc51488c708260ab41214f8384b20b6442d8a231452250c4638f271f0a0f9c2fe8f831f133e241844f879f1a3e2a7c1c3e710b628a446385fd1446250c16c8f9b1f323e0c7c9884e9f07072442d8a251bca2ffc30a8f870ebe3e7469e8785005600c47c14f9d94c2) (q (ReplayFast.packedGroup 6 0x1654076847f090a12344fa8b6503320bbc37a8565102a19dc4c84fe390b61e543cb8b650d1a1c7c36f86dd041a121c2f689f49fc32e245b383df1ed93f7e19c8d631e4e23527eec3df1e1f0e347874d7590622e5c6ba8b669fb70f7c42f4ebd9d7a1792253c2d90726129a7e2cfc50bb93f667698ba49faf1dcc35e4f519ea22e927eacca31b993f4e3618fd1941a1d6a7e7ca0d0d7d3f2e2d18b8c8bdb15dc2f645f18be23f2a7e6c3df1d530e347544f31871a3cc27e5c1070b8d3f2626585ca9f8f05c40614fc582e21792786c5411e193f0e0c48fc191b224227dfc2ef1f7b1a5440a4fbb85e20bbc26e89f49f73083c3724fb787163ec2738c209064d2f7616c8e7091ff23fc1b644f589ea2f727dac7151a053ec63bd88529ce30e54738491b89e6235227ac4f50b4a246a6b1c2d9072a358a7b6c2d91ed93b8e50283710da534fe69f836c89eb13d45804ed98006090a6f9c399107209741b34c6187ce0f945f1497d8eda282a47cc3df11f100060008f64929716c457c4365942a283c4b585c70b8a042c1b2851b1dc6260a47cc391030e105212ccac50026005c00a89c0800309640008346898f131c2e2434796562e3c6f98ba8800300041af82591c5a23e44be8b1f157e2a0c58e85ef1d0a37341f383e507be283c4b58c6f1636189c42d85630b4a171428d85a311be252c1a3497d91f2000412c833912fa2c141af8e2d1d0a2c0a4bec8f906722c1447c833106660cec19c825900020d7c716882112f927ae2ff89ea92fb0f941f382d917162e6476c8aaf15d6158c3138dcd142a283c50c898312d631bc4da85c50b8e216c28d8445020e22f446c897d1212132c0c484e30cbd23e6000825906be38b46308b1f163a3a141ef8b171eba23e22adc563019e260c2e2819f0ab53d7658f85a316353186000825918c23d727cec9ff13fa253c63783690b7e217a7aecf5d17213e464a78f9c9ebb0b641cb8b830bea37347ae8a1498c300041af82591c5a0b641cb8c611d0a295c54d8ad7170217fc6e68a0f129a31bc1b3885d10be333c147862b10493a162f786271b9a345c42f4c6187be3a147c88b8116ba17bc3138dcd142a283c4a18c6f14fa216c5c28c610e261c9453bcb870f2e2e22005c4cb12fa016c53b800a9d0b0e5c7d88b81171617bc31388e91b9a2e1450a8a0f19be31bc40c885b0b5a1b9c37c879516de3a145c34fb187ca0f9c16c83970bfe37342d18a15141e2e645358aaf15d6250c4b58c6f0c4e158c709830710b617144c181bf019e156e28d844517c900062ad8001171d3ebe33c86ef0d513eb60af88ea9f3b02ac1b689ab851a090a000c55b00022e0a479c2d9072e373441c84f318ba182c098813b06d20c1c4a189508c17182c45d89aa8003156c12c800111e62c6a7b0c015136d23ce1af8e2d11e53c7618580ab01b13bfe00a89ec97eb236c475892f00f2090a479cbf51dfe2a5c5698a530b7a0b64479885f16023b9c47048f39e1623ca773ce771a2239ca470c6290c560b641cb8ee7142a283c4a1894d18de0c1c1b4836710ba031c4704ee78c5218ac16c83971b9a20e43018c5d11aa236c5f189dd1dce21745118a211286253c47583689dcf0b641cb828f0f3e0d9c3b78951128629f262ec2d918b92fd65c589058b622c02000c55b00022c6a47ccc55164d19760ce825b048500062ad835f04b238b4000833110421972468cbdf10711a0e3928c608cbb09641af8e2d0ab6000419d8b8a8caf236448188f1000a036229ec85b02c61e545db871b0d1a1fdc36f875705320b341068256894f0714185400187be129c0008c551595000625383df0002250c53e8f9d0b5e2342011c3971286384c0df8a7d05b20c1c7938c5707ca0f9c6e68e770c0623ac45d88d711a623c449388df01b2001c057898304860db44a98a2902c62412000c5bd12a22854511853d1b9a251449f89470cae197465a88f91f3a16bc0008a970d0500060128023000203f2341c85b07be16f4341879d10420d4478e8ce916cd23fe0df824291a32d745c28b6f0d970d44757468387ca0f9c46c8be3120237343018397107239dc1f382d911aa071412e876d04c60db408780b3000a001c4c086830d921b2c111453d942a0b6462b88fe894f2b4c1cb82d9094e28544a183071c2606fc7938a19136a283c637894d19be0f941f385bd1716206429e870b00ae1814099812d06da2a5c2d688d10cbe33445fa48d18c52312a29eca97072e28544a18e13037e0b641838f2718ae28644da8a0f18de25341f283e70a7a180c468453d8b620f7c1f283e70a7a23544838be3031218a4668865e8a7b16c41ef83e507ce0b641cb893b120614f432f8f771dcd24ee1f283e705b20e5c31489039eee2f8a253c2d9072e373473b860315a6129c4a18cdf18ae384c793830714fa06fc46d88bb11e22e2c2d880d9000e02bc4c188190df2240a468c8eb11a1129e253891b8b622e2a47fc9511b9a180c73b83e507ce0b641cb8e131e4e23ac0df88d191b63eb41b646999c263c9c2b6c1bf17f9129e5298a97144625446e68603072e20e473b83e507ce16f416c856d0cae216c253836d04ba235446d8be3125e27743ce82430ede069c6598a7c894f216c1ef83e507ce0b641cb88eb128a24fc65a89810d3207143b6826311fe043c00280071ec2058c481893b11a2) (ReplayFast.packedGroup 6 0x20c456d8333072e2a7c6e688390bea1d7c4d78a3918822e7c0de8f0491ff0ccc1cb82d91446288451489431942253c4638f7b1b9a0da420a85f50c0e056447548e1872e0b6419c812b127e321c4a68a1b06d237340b085f510491f46480892f0d0e30043ad84d70b6e06f418580cf0b02043c4c180790cb7069c121460386a2208a300c943060d17f600084f5004610f44528ba3174e2c7c1a88b83160a0ce454c8b9f1d5e16a45b945f183923ea4680456791b624bc1cb82d911fd129e1cb8831127e321c6378a1b10b6373441c879d0c0e18243b48efc887b2c7c56d8a9f10620b641af888f11162d841ef838d066638944b2896312c2250c4a78c6f1e4e384c1b4836710be0626667885d037e05841478c4a80473cfc2fe839709ea20c416c800100463a1421e88990312129c2ff8dcd141e2534637836910be333c42e81610acd129e5808189872e0b64253833910623a145ae81891e16217a21ec8311d0a0e5c21e85f10c5618a430085ff1b9a283c637885d0acf29fc55d82d9141e25341b3828f06d228544a18f4700fe23645f1892f12023eac2b38565021e06fc7d34601887a2c022f8c39710620b6442f8a231442289c4a18ca1129e26d47a38dcd1cee20e41b483671be635d430185ff13d61d7c11f88d7171223bc3b08b850d0e30043ad84d70b6e06f478e45b78d7e1b0c3958474887b20c4742839705b210f442f8189094f17fc09584459a2237320c4c339031220c416c8ee71d0a294c54b88e0887b0ce40c482d91dce0e5c5118a21128632844a78f4718823c9c6e6836906ce06fc3018bf480470e5c16c83df00462d742ff8dcd142a250c57e812b86723562011c899004604ac1a8843d16022aec53f8b0b05b20e5c6e68a151286283c4a68a171bca216422284a70b6e1da415a865b0fb916de16c8dcd141e2534418839707ce035c3148c6111fa189c067810f06da285449d81a70afa260a253c30b043e086c0e4865b0b421f7c7d6444585b20e5c313883118820c1c7938f7b0b6d04ae1cb82d9067206240958a970bfe03546e682419a220c1a0c4c5a515a504ae41882d906723b9c31383970256373450a8a0f1286253462083071e4e16da095c83105b20ce477388590c52180c2ff865914a63c345c44023872e20c47c583510046283c50c8c6f136a216c6ba81890bde3f8c4188a0f18de216c16c8a1512863d1c50c89b512d625341ef83e507ce205c09585630b4217c41b289830b8a18047f0844500b23b84630412b9062216c4a183df07ca0f9c5c4879d025506264188023141e31bc42d8fe3004628644da8d751062283c637885b129a28544a180f107be0f941f3839705b2062402a8059038a129c21e8b01019e16842a08c61117a238c7e188fd1316233c48b865f021e011c2a5836d0f2e0ad43e8824103f608922a0c79d161510f62ff8b008313008c50c89b51aea20c45078c6f10b60b641cb8a1512863d1c2a08b010312015c06b830b037e07242d0843d1fc2318221ec99512da15944c1843d0b190626418885b05b20e5c4a18f4707be0f941f385a10c02072418580cf0afa260c680890718c2062428a865e8c033f843008fac8a8318142a04fe3952e2aac3cb85a1154e29c45494d7595a617fc6ba4fe18f3a3eb65d68eaf16f1150630185ff1dfa1e745c4402387ca0f9c1cb88311b9a39dc41c86030bfe17bc5298ad3152e2e243b487610a823bf45c2879d10b6288c5128da90046379474388231d5e1f7c3898b6f04322e1c24086d29f170e5c41882d906723e2c50a8a0f128631bc53e830710b603545c48b8506a21e5c4c88b869f1720c416c83391dce0f941cb8dcd1072180c2ff85ef14a62b4c54b8b890ed23bf446d879d125e216c5118a211286253c47fcc411f5a23fa7bec0050156129c1214f6d856a1da43ec4f47804a009c1854f0d98c23bf47ef82b50ed225146f287dc8b6f06fc49d412b91b231844cf89290b6e04ac7e14d75813a026432f4d21847e1e543cf8243125e236c7be8ae28a8302742a0413393ba1dba095c05505b204cc09588ff061516de32f85470b6d264638988228bfb13d400085fd1652223c58b83df16362bdc481c3351ed917f627a80010bfa3e545c640e99ef20bc407483288bfb20c416c888f111617f44c88d2107be0e3419982b9082625944b189611286253c63783071c263c9c1b4885f10ba333c09681bf02c2189c3cf8a9b15ae240a690cf6b16b9264641882d917122e5c5b38d750c4e158c2f583df071a2884663898f129e26345d6867706ce171411f84c30ef61d6a2fec5bd1a4226445118a211452253c46385fd1fba2bf245bc96f090518065f188d90c02242478645fd928620c416c8b8916ce0f7c1c683330bfa104c709836906ce3c9c15688b6932316f441882d9161626443158afd07be0e3419982b910ba104c3cf896512c6250c4a78f27060e384c1b48367015604b40df8c68932320c416c885f07be26447a38b5c9a430ce47f08d211452231c7f44d21867220c46908fe510ba1e543cb8feb12863f8c1c68f6d1472384c5c38b85037a1c4c7c54feb92ca3fa67e68fe29fcf0bc417789f49fcb0f7c7f1c5a516b9348619c883105b2264442f885d0c4a1e5c7f18f6d170e1c7c6904fe396ca15bc5f3499190620f7c5ae8a4b15962a3c7f186250c522164630856f0b32))) (q (ReplayFast.packedGroup 6 0x233449980471aeb08ac1138285057d0d1e5348ae9078d041623588311f1604145598aef1786233c4ff89fd18de217c42d83e707ca1e543cb879d17c60d1c5dc4105800204146ba8b0c9f67183c319866e9f4f152402d898a9eab0b641ca8fa698070b647938f7b0612300c4694e2b88ce1d8c7b44d7590620b6419d870b150227fc50289fd138e250465a8c6f18ae217c42d87950f2e1e745808d75160e072471383090b06033c7158831116231826bacfb514ca2b941e3cc51078e27ea082c83105b20ce47aa81051aea217a082cf55067220c416c810510b635d65118943171603540958309071607246288bae820b0f941f38aeb155e29ac19c883105b21e543cb879d176e31844718b8b0d1a2fd4494891701aa2ebc55c81c90612251449f8c0b196a25346ba848d0dca07c411187cf1ed21a9c233867d1a023bf41218105072a0db27aac33910620b643858a8113fe28144fe89c7128232d4637885f10b61e543cb879d01d23d542d58b849eab3ecc6b1cf55025503a619c8d6305b2315c79381c91c4e0c2406a8a9718c203a477e4f7f9efe2c2a7dac6851f6911ae41882d9000211ac7f48fe51d0b3fac7f78e851fda2abc5758b6907be3f7a7f6ca811412231c7d58fe116b6169c5ae4e859fde3f9441882d91fda2abc5758b6916f60f7c1c682b90e1a0114742896512c625840788943129e31bc11582291e4e0da41b38ccf10ba06fc1498ff382c2312a7f6ca811412231c7f98fe11fd93fce1ef8fec9fdf3f9441882d9177a2aac5738b6716f20f7c1c6870f103227fc4fe8941129e31bc79381891ac13fae7f28feb1fe22da47f78afc9fe320c41ef8fe11e22217a7f7c8310e1637ac7f6c5b316b53fae4188bbd16ce2de43878dea9fd322547a0cb7d178616cc587446b800211ac7a088a11f163ea47d58fe51f5a3f8e64389411412258c7f14fe586760ccc5b44fad9f163ea47d588311fca1e543cb8fad1412231c7f08afc9fcb21745118a2919be231c7f1ca811d093eb65408b69176e28e45fa8bae9f570f7c57e4fa99f1620c416c83391f523eac7d68819155e2bac5b48fdf9d0a0e347e1c96512c625844a1894f18de3c9c709818986d206241b34fad867220c416c89ff13fa28244e3894118de231c62b8ccf10ba1e543cb879f1f5a18bc7e18fe115962a3c5b18be301d23f7a7f0c38d1e513f0e16c8fb302560e345fa8b649f5b0ce416c8fad1f8204ac06a838d061207245b14fc196ba28e45c24fb796be28e45c94fad85b23eb43078fb31f6e04aa7d9cbf5170d3eb65fa8b949f570b643858b691d0a0e344b2894302562e2a7d4c3df16d216ac5ae4f8b96162ef47bfc5ab171139de4638e769e832254798cee717853cae0d082429dcf2c3c2d58b8c88d720c4235885f144628a44a18cdf118e233c44a8e850676206419d870b1ced3a165b4838d1e5539de5de8f3116cd11ae1ef846b1446337c467889516d23b7c5408b66919f2f0c5df833b150111ae1ef83e507ce126441882d910b61e5473b8b6b16d23b7c5b38a4b15962a3c38587970f3a20645b28c6111c627fc5028bf5119e245c4e38941196a2d8c79d81c911d20e5477e80e90ec6011c353846b044d39de418885b0f2a22545598aef17862efc19d870b0f2e1e7440c8bb918c227fc1a3c68d161e25044e3870b067629bc5778ab305b23f7c0748fb5176103a60e4876306121a9c0638d00800300041a38b4316262cdc7428e7701d222645978ee7196e286c46388f915f13c1638c882291f30cfc47c4ee78bfe2cca074ce771d0a20d41a38b43166e00044528b3d01d218943138b350ade3b9c7824de78f3e0abc6f34f3f8c0a3cde1cd883a9dcf20c42ca859908fe1234244848516761e5c773885d144636a44fc86cb16713b9e1ec835101de03b412c89c11ce30bbc73840e980023a1441a88a5068e2cf473b8b43166e2c4c77380e89e3b0e64538c769107103a65988f3701d220c442f8a231e7e28946f28da913920d445388b3b1e3a36ce68487611b6630e279bc3511e6d3cfe3cb8b3b06a229c2074c83115862a1c52183d907ce0d4479b80e910b628845128ca11bca3db479f86051efe1d8478e4f3f9d5e2a72074cac5148a1e543cb8b3b0d1a1c7c36f86dd041a083c243848b01d200fa79bc7011e3b3abc59c4f0d85120a4c1144f0b857e098c1cc88389dc30f941f387a49d0b0d1c5a18831166e2c4c0008b411cee223c4458b2f167a0f7c77086250c4e2cd42b78e851e0b3b9c5984de79bce2172773c5af15f13a1615c8595091a2cec3cb8e8510b93b865898b2f05720f7c4188b3710be3a1651488c715f239ee19f8187082d39de1a38b3712962cfa712c68103e61b3a6bac2b50eca071c1118f410d4d2fd6346877b0e2a3f3c3ab4907889213e423b434780460d1c48349b98b422ea2470c8e11751241e0118001178e241c5d48b2b111e2db44458bc105720e344dc894112c63cda4dccb8f1656223c5b6838d05b204ac58849af918e26e2483c02311ff2ea45e288e18b462e3a054c6871cf61a1c36186bf0fc61c9c5ec8474806b02a401a45fd8d0a1d0221ec2870451008e16c8001106213d40118a9f14b62b6c58f843d174e0e5c2fe889916c20f7c1998b8311fe217c667885d1f6623844838a15141e286c4a1894d118e3dec1b4841502c224ee7e0818a920f) (q (ReplayFast.packedGroup 6 0x216c40c86f90b56150477042b3872e0b6466a40e9800203a41598b29164a0f14312888d15062afc41882d906be0d1c58b8bf507be0e3468f8b1d0c5a18bc58d8563190624fc4a0894d18de26044b183671f66069c2098be3056e275a641c38d05b23cf418349478562104a467c3351ab10f161a38b17071a0f7c41882d910be288c4a1888d1a3e0c1c79e8b1a868f22341e242b381d220c416c8001119e11ac1598ab315de2efc5b583df071a0ccc1a342b385662234312883105b20d7c5fa8d1f1a2a251449f89471282302c4b58c6f12c63ecc6b18a4b15962a3c5af8c830c5a18bc5b18be303921c044bc8b5d0ac638ac4588981000e02d408586790996038c5b285c90b3a3bcc24a85e90cd6212c3c0855c9ac70f7c7f04c83911a314c68f881d0e563bdc5ad85a91905345644682d91a2a358c7e08f15071a28e40958b069e2b0b645b181c91f11358e317862d1e4e223441882d918a6320c6b183df071a3f84709896312c206fc4a78c6f06ce3ecc42e879704862a9c5718f749ac73bdc16c8d62990720c45ae8b8707be3f843cb8c8312c134564188b5f1f6e0f7c7f08c5312c234545ca42b396ce0ccc1c683df15ce2aac446862510620b641af8bf5172e18b43178f15127e25044a68c6f12c60d9c1b4885d0826170c14782b313022f8c0d389d69e2b0e34742c2d9171233560958b0a988719fc4c74bf58c1e19bc425884f029609f41e64a59895a111c23b493790622f8c6308de6921729841ca48cf81d20004467890b177e27ec5b5490b921627ec4468ef7121627ec49b8b63039220c416c833914b2288c4a1830901aa2d7252cc3390e020724446885b0f2e2d947798b5b008a2d7406a8465061225146058cb51ed21f3c11549fb86663fc249bc88d0d2e24dc511894305b220841988ff11dee358c5ae49379062217c42d83df1e2a2072485c83105b22d9c1ef838d0666217c5118943060e2c2c06a8b88919f03a42358000878f0f1c3bd8bff109511ae44d8c5481d320c416c80010caa03a45948abf15062c9c592846b162e3b7c1ef838d119e217c7d9885d199e1e543cb8b230d1a242c590877b17ea1d5c58c823f0e120d9c49b881892170e3416c8bcf13fe25044a78d6106ce0da40e181cb1fe5233e1c682d914462884514894319be253c4638d61060e2f3c1b38369082a067412d812d02b203d40e7818b1216244a235c0e908d62ca23a1c9850a9111ae0008895078b290456083959dd618641e241058c7e18ec7bc40e9820a03a47f2883105b23a121a3cfc31fc103a6082846b119e3d0400080e9068e3e7c5c589fb175e1d0c5bd846505b220c43868aeb155e2bb45368a6b14b22e643178563188618b466a8945127e302c4a68c6f130238ac7b48fb310ba19f43b28be31dfa24a41ca81071f4533560e482d9061203545864c4383922bac5578a6b10621e5429087970f3e2edc34686df03e22f8c6218945181632d47b487cf0445310e0e482d91e4e3dec18488d5019e38ac680897f981625fa52cc60f1dd50d1e19d870b1502281465a8fe91f5627f463789ff1282271c418834714b221742d38cd50c5a0cec54089fd18de20c442e89ff1282281465a8de5138e1c2c5c28cd5170223a4668860f07163ea43eb4a5986762a044ff870b13fa31bc7d9894f138e20c442c852114b218bc2d38f3a94b3189416c8f8514c2295452c856f08ca183c621875f1ed13f7e0198037154607241134f3b86761c2c5408a05196a3eac4ff89411e760b6462b89c7170a2a5c4748be3072a23543b184631ed13e1631285a71fbe3e145c0434785b2250462b89c715262dd45b781c91c560c242c18347131d3fa63128fdf078d3f8e04e809b0fbd3ece41883e51f5b1e7c42e4cad8f1e32b27d5ce2703922b7a7d4c75f10a103a600080e91f172e2c73bcb7b0b522c32074c83106762a044ff8a0513fa271c4a08cb518de217c42d879d0cc20f1c79d833b05b2315c3858cd51ef639dc0e480e91c56389c53f8efc9cef169c5ba4cd5970a03a458043c7878e300e3438fea8cc33f7c05080a50cc219d2467cbbd119b2de42d38b88868f19ec33e8c02820b00040828fe5068e2efc5b588cf07be33547f043479fca0d1c7c58fa91f5a3eac7f143479fca0d1c5de8ff116d10d1e7f28831068e3fc43858a8114962b2c54789ff13fa271c4a08c6f1e76217c42d87950f2e1e745b28bf516c623a41ca8efd1c562d721a3cfe510622d9c1ef8deb10be288c51489431ced04162358001020a18941a388cd14da2bb47f48bc29f0b183c7c249fb95da29b41e348cd9dce0cec54089ff12823cec16c8c57140a32d44e3870b093220c400089fb1ef63ecc7f681c91c56389c18488d501aa160c466898f008e19ec33e8227006e300a7f6c62514c22b847f4c0e5078b3bac73f83c508453ece19d8a8113fe00044fd82d90c4a20c41af8fb30ac6263c33b8fdf1fd23fae01780311ea53fa61e38000816b158c16c80cf021602d27d9cfb3078e3f7e05080a50ce53ece072800d14b2183c2b78fb30bc2063c09149fb867618944fd88e907162b5452a80e51cfd27ee5c28ad514aa0f1a1a3c62510622ef45df8ae914d20cec072834713fe206438289fb17590d1e19d8a671556103424c82d9138e250479d8b89068e2eb40e487050612206406a8583019e28144fe88b1196a) (ReplayFast.packedGroup 6 0xb640c4839710620b646e688390c0e182462e88db11aa27743b78a7d127e2534637836706d221746678161051e2f8a0c4ca15141e250c4a68c6f18823c9c0c440cb872e20c416c86551a4227ec065885f1446288451289431b5232844a78de51e8e373441c8f1d06ce0da43af87670ec204c422188bb11b623544698217120224bc4c38d1f043e17d415a81a704863d1403c879f0516260c0878007127a1bd43698937093a15220d3c943037e069c185858113050ad603d807d1efa043a10fc9fb1a3e04c422188d31b5220c416c8655098e182c37a87971c4a087a10bc94305b20e5c1838c41037e06f40988f4701e220c432a88bb11b62354478892f130e090c03c807d0f3e0abc14588eb0bea17041a389830cee085c37387df045201142a442178d7e207444d8b62819734844fd8443019503de3b087e0819734844fd8d1f042e032c4188a0f18de216c3ce82d9072e28544a18f4713920f941f38be301ee072438087610be21a9a07bc2171062283c637885b0f2e03dc4fd84c6819720c45078c6f10b61e743cb8a171bca03dc19c83e507ce27ec1cb84c70e021d8453f80cb013a026c3f040cb942a272438081c90d4e19ec4038f6912860b641858f47141e25ac4a68a171bca2f8c06588ed12f20d941a384ef1f91032e4e4870103921a9c33d867d1ed2250c16c830b1e8e03c45f188e312da340448b80cb03f6195c02c82b508d21f842518224842f03dc19883e513f60e5c41882d91b9a20e478e87670ec2347c69f8443042e17ec66a88db11a61e74497885b1d0e131c5118a211b52253c712824306da087e08585c11156086e33f8982842f27ec418839710721d842218d3f1a3e1d9c78e8dcd01ee0f941f3821f0c12345425388bb11b6240449788310f3a216c5128de51442253c5118da9066227ec16c8e87098e3894121836d021e033c185821704361b4c28887de843f27ec2218d3f1a3e0cc441882d90caa182c09d81311d0e131c3cb885b144628844a18da9129e0c2c712836d043e312a263c3390662131c77b421f843606fc10f8339102e20c416c86550f3a216c5108a25129e37941b687df048614fc49789a10b75131e411889b1e9103de1f283e713f60e5c41882d91a3e34fc22180f7142a283c4a1894d12d631bc62083071e4e216c0df879d17c624a4121836d025a02ac46a8f77115e17e478f84c6888711ac56540f790620e5c41c87671b9a3c744fd8d3f1a3e0f9416c87cd1dfa22ec46b88db0f3a23c448b892f10b6288c5108a2501e2250c4a78c41060e159c0df8f910bea22cc06c85690992260c221867f0a4607ec3e987d501ee08a269fc46b1495347e2358a8e8f9b0f941f3883105b22f740988945127e32d44a68c6f06da216c3cb879d0f9e1f3469f8243125e24ac68f807e9a7f06fc0d082229a430e5c41882d914ce2b9c2a0885f14462884650894f1b9a20e46f983691a420ace19982b29a4304c427988db13ba250c53e876e8a830f7c159c46b16cd06660748001056615046908f9f033215046908aeb155e29ac1cb883105b234fc316862f12a628545078943129a31bc6208f2706ce3ecc0df8c4a92a718bc316839710620b646e68f1d0b7e17e42fd836911aa254c5f18a291f6534fe2a08d2115d62abc5358d3f141e20945c54d3f8a8234845758aaf14d60e5c41882d90caa23cc412893f1a7d20961cb883105b2253463783691f66333c0b088249bcf1d843eb41998a8234845758aaf14d60e5c41882d91bce24fc643894d1436373441c8f1d0ece06645cc862d19a906662f483e515d629b4535862510622e2c30488d3124e15bc49285950bba1784076844f01fe00f41b681990485379e690839705b235665c58d3f82562c32690c39710620b6419d870b150227fc50289fd194225044a78de518de373441c8f1d1e8e0c147d98bdd0ebe1d9c0df8d3f06ce21743cb8d209a7f2f7416c83971e8e20c442c8fe311a6159c49385bf1f4515062a08bbc99070b641cb89d78b0e0c1a2a0c33b072e23a45d68a690c4a15046438a0910321b9c38786f916f22ed4342848d0b3a16543718d7901da15c401f4541872e3a12099c8db02650ace074839710620b6400086550566150442f8a23144203c44a18cdf1942253c6e688391e3a0d9c1b4875f0ece3e844eb4ab199062e624ebc13105b20e5c7a3883106be31041838a81037a06fc5758ab111aa234c45d8687130e249c47886bf04861b9c03c807d055e379c14588eb0a9208a42fa8045068d15067d083e5072e20c416c89d718ae3c9c2a08a231442337c650894f1502373441c8aeb17ba1d9c2b38c838bea2e2a2a0c9d707ca0f9c418885b0f2e34fc64185409a7f0b641cb83071a7e2c3406a8b8a9a7f1e743cb8f2705b2315c1f2839710621c2c54089ff140a328465a8dcd10722f743b387cf11ae3bf468fc91700663c8a68ac6090c0e3bf266ac5f90bf63bf2641caeb15a62a042fa8fd497eb283c4b585c48a8331040df8f2715d6150454081fb13fe245416c8397060e32844a78dcd17ba3dda4ebc39710620b641af893f190e25346378a1b1412217c42d8dcd10723c7454087950f3a1d7c3b38a6b155e2bac55886871dfa04c469f4541812e026c57583c58e162a046328228868f042c08380d8856720c45de8aab15ce0cec5c482b3127e321c6378a0910be))))) (q (q (q (ReplayFast.packedGroup 6 0x34246d9883710723f8c3ec8265033613bc142813d11aa236c499891305763acc0e644638f2e1ba433c88290ec2118c42d8a23144a27246f2849b0d49118e3cb88250f2e1ba43b08463093a1f5a231c0390f2e1ba433c88290ec227a44f389e5139232846378c390d4a319c41b883910ba0994231813d0fe2214646a87d2904b1ba47f189e9139222b456947f18f2e1ba43b08291050e34244e887d88fab222473c47d38a3a1f460b28be28f9b081c1a982388be3031c16e83068b770e8419a894313920c3418280d1018e202416d86a70d521dac3b6845d17f9150644c86828a7f2044761453d8e0a206215ac015002e00f20d3c2b5034e0e5c29f82b5034e03a4000853d0be10ad63e68b0d0f9a069c15a85bb0ab60cec074800106be20d41e7889d0cc215643938541142a337c40c86f90092323c58445bb8f9a2c02264c62d02c50ad626481a7072e03a400082b50a7e14f61cb83df07ca1f2c41882d906be16ac0958a6b155e2bac5b48baf127e321c2dd889d18de286c2ac8dcd107217a430386090ebe1db43358efd0c4a14f215ac4c90f9a2c3415a855b8b4e2bfa15ac3df15fa0cec0d3839707ca0f9c1ec80e910620b640008541142a283c4a1896b18de3d1c620830713ae15f44c18677037a227433087270ab21afc61382b5081e053430886730c4a216c53f8abb0ab62c0a2a0c00101d2227433083971062373441c85e90ebe01242a047cd8992069c1cb83df01d220c416c80010b5604ac5768b69190e012450d8dcd107217a43af85410b522dea32bc33b11d113261ef8b5d034e0e5c26485f10a7f2c1c29f88e9161917c60d38397067217c22ddc339072e20c416c8945127e321c65a894d143628246e6883909e616ec5358aeb16f62ebc02281c90e0e1db4113822b1e1624c4499892711aa04c4795836c8b770e5c47485bb16e917c65c588e9170913262648b008b771c3c40c453f86762c32264c00101d222743308049034e0e5c418853f190e286c6e688390bd21d7c2a084c88b73154469745678df220622a0c89d0cc2156439384bf0cea1ffc3fa8e610a6a063c16382cd002a079a29fc0e90672069c62081bd03f61322291c535124113265c584438b662dba0fdc72719b1069e074800103f60f7c0d3889707be0b6467d844316ca3bdc40e833901aa1c943988b6316b6072423284c7861231d47d74443912e31520fdc3df01d2000422181fb17862da44488aed14da0e520fdc1fb0b562c3c19d838b0b5623a458388910cc20b6419d85ab07be20c41af8785098e185c307815309922d7c1e6856304de09e47b88b650df220644ff898f0cee3dcc3ad87570a6211246a544c9947a3202263c7851122212a0fdc33b03f623a42d58b0f098e2c1a0fdc1fb072716ac58742b5913a0ad420741fb90621f2c1f283df072607ec26442b583220ad20fdc33b05b21a5c0e48705103227fc50289fd138e250465a8c5706123f7c06785831162263c48a89330cfa19e40fd44c9912219841ef84c712162d8a263c89118a1129e2b185c6888703a40008b8d11220f7c5ae8a5515aa0e521b2c9ff10310d1e16687fa856b10c43f8867483f707ec15f8222843b224442742179122183c3ba885081d30004074807b164a085c10e425b8cba0d9a10eca83147e2afc1cb883105b22c6c10e8b2704b6217c7d9885d199e1e543cb8b23056a28545078943129a0d9c1b4816111b201fc5f18901125e1974620830b1eaa0cc4067810f0ac6260c680899116410ad63468397106220e43af876116421d5c3898fce84b728fc55f839705b2288c51089431942253c6e688391e3a0d9c1b485f50c0e18243af8761047e2c7445d88db0fa22c8210ecb1b15062afc1cb883105b2096c15a8a15141e250c66f894d18de0d9c1b48fb3199e05845f1890f04390ad65418a3f157e0e5c41882d91b9a3c74303860911aa0ad44a1818913ad0ad6418895114460da47d98ccf02c22f8a147c92d060d096e58d8a3f157e0e5c41882d910be288c510894319be32844a78dcd1e3a0d9c303860911b6244c10ec189179e0c140ce825b039d085e1ef8b1708d60664593419f8dfa2c820cccb1b0b562bda0c4c33d15ed032e0cf81ce80f703a400081990196062410e807b06660ce410b407b856a0a3c1b2839710620b6403d8347051e0d94253893f0885129e6e6860910623c7430388db125e0e5c2fa82d9129a31bc41283671f663b62221c28f1906373203dc83100f601dc03e862d1f490a3e1b282b5051d0d9616c8c57128234fc4b18d62856b2a641cb883115be0ad45718c530e26226c5658d6312ca258c34289431942310441c81bd1ba10ad637a8797143a3f8a147c39710620b6432a828f056a0d1e50a8a0f1436250c4a68c6f118e3104793836706d23ecc6b181bf02c2090c4978d1f00fd0ad641888f3152e254a147c8310c5a333c68b88f2843b032c0c4828f043a0ce41ef82168567033c459421d90b20f7c1f28817072e20c416c8655153234fc68f84430566285450b8a0f128637944a68c6f02563dec6208f27056a08743b38efd0c5a159a15ac3e507ce20c466888df1dfa266c2a185b8856718946e685e90bea11ac1ef8b6316be1a1c2b788151f761772147c3df034d087e2358b5e842f2bf444d8ef6834f11ac5ae4189819615045738a6715562e2415983971062) (q (ReplayFast.packedGroup 6 0xb7416d839f1eee17a466c858c9fff1ccc6234445888a31027fec68d0f7e3b3a7fdc2b91c5e383450985150a913fe643c8870806305b4092402b8e3e00c4015848d0979300e0168a61073a30e41868c0306110e761ce81cb06193fb624b859e9fc300b453081c9138e25044608faf061a0c241348c03873e300a7e4c18301a604fa7c9c38d05b2280a601c02d14c228dc01084f108c2300c4694eb98c5e217a692c0ef065d03461d480d106193486231801e861f0c3c5224d1f87ee1f52647c2ab0ff1117622e867b0d51300e517802105ba0b6c4554a7587c63022534c02d14c20044007800d111e220c4f9846314e90c3e1878eb8805f00ac01787cd8e421f32524c67f0d0222ca508c5dd0d0714dc3aa40938f82192c43a406782b6057442f406590ea1f8c439402d980600b2031c2a5042100b6007800d00223494536802d13820c3c03389f300c629d47e48d21003e3f8464786e70e5a1c4c4db89bd0f2e01ec7f989ad13ea0d441f5832703e2084404882a7053e0194670875d0712176c26f40658cee1b3c1c08a1113a5018e6928a6d00ca00c4017806314d221fc3418725103e35141a98fed080e102416880931a3e1ff4617406394920f640314a499a4a29b43e58031005e29247c94ff385720e8471d402d861e00b4017834d062d29267f0871314920c3c35788151fe60c9c197881b0b1e21ca7f9c011001e019c1088091054e0a7c43a8ff30eb929261a98e490e5a220c5284063801a003c00889f3191e1f2c6928a6d061e0194031802d005e0fdc2008a4d07a6292418c882d13822fa450d88c71e1e29041a9872d14a13fde20988391feb32844b14ff38bae137a7f8c82d10713fbe16e898e9fdb0c3c007887110e6347c3dc81751fd708441974d218d0e34827e4c011001e00344148fc89fd317a47074fe1806200bc7954fd58b4e27da142c29105093f3e0d1819b06090a1614284129f93300c4f94f538d0e3d4a7e1c63d19153486018802f1a413f0608f8e229f7716944df4c8f8ec2323c3438a609dc33b844df4fb78bea20ac41d4cfb912e33ea370c68d0dc13c961ce8f249f53097c2094fa58bfe37327d1c911039d3e8628e86cc9f3f258c6508d5a9f23094c20183889f130e84209456d838a15b2772c39f1dc93986018802b0e6a39827c2ca1510753df612983889eef0044007800d07160e844f9888d109d3cee008800f001a16a44e18f7714d21cc479d4f778ec221027bac8990e62209a7a3c24110713d063b58f6909de20da538c3a714e13cee018802b1cc13cae34386c09b37224c6cd4f27801e003400889f69b17181c41b49559b160e0a1d5c8bb12aa0eaa78fc98113f93c561d68380826b105c09a84129e1721ec4374ee18b5627da76cc33d1479323e018802f191d3b3e12987569d87168c4fb4ddf9062377a692cd2514a90c3e008800f001a0c3c4fb4e859052356a730c5590981382638281c91afb35f440c4dd182ee05c41c2430f8022003c006830f1ac727b4692c5ab147934863b986c29a3f1ee43db8092861f347c1878a3c984f19ec33e88aa94a30194015802f047208f414c82d4861f2954006800f0022309c4f9830f111a169452e44c78392131a187c81d14a200340078011184e27cc39587370e3e208453089b7137a072469089cf11821d7c187884c9a430cc452a82d71a49309e52a82d70022003c0068c270dce34846b189c30e561cdc38f873114c226dc4de801f03921d8461c89cf1a4b321c692830894cb1b9c008800f001a226c4408897149a29d400f882908c61d845f48a65142a1c8449e89b69b6720a43cb8e3a9a430cc46138821147a0ce46908a410e5a2982690c011001e003419a833913ea290444188990e4229d4690801e984f346c4088c2714c22954018802b14a2130440e88231a4a295416b88130022003c0068353136e07241848943142a0bb418e8a490b3237343318db294a3358c5284db38bfe29726b1ca551a7f0044007800d0b5226fa697c17b0cd9349e44d8cf09a43118c4de430f861e019403182ed06a20f3268fc2e51489345606b8cd988ce11845fe4c8f8ebe1d843618a60990726045074c5d8f8621c2625c877104130f63bf877d00dd2fee39884c0943b0f241e5806e93f7213442583c9079630f24ebc84d10961afc0a98d2693a309e40a283d69343051c1c3499b870609bc1c4497f824a3b3c0b3866c92a7078c35f494985721c2c3ef493d87420ccc0e48914926f271c4f34931874a060c20c4921907220dc1d283a309d63e9a48ac9c912861a9c487c8090609242e4bf86a491e7078c3bf877d06260c5c0a7806e91db20b4475c0bf169923a656e8015002627c245bc67d05b6260a458c1c317f51fc634689488cb30e9c3b68838893719f416d898e88c720a43b086790dd21e5c24d885b08c61b346778e0913a636a401484ef138e32844f48c3910723f8c3eb813d04ca016c6688659131612842a444638f2e20a424d885b0dd219e43b084630a3a1fc44f489e7139232843528837087222dc277896d0b0a11a2428c34d064d209601c88508fe320a43cb849b10b61474231803910ba1fc40b286e90cf21d847f187d711be22f44c28973104a1a946058a17106e13ac32c8548904b147424ec4390905126e3cb86e90cf220a43b08a23144228944e48da91942379461c86a518ce) (ReplayFast.packedGroup 6 0x1d5c30784dd04aa3ec44d283770aee32ba505cdb915a2367440c405d80ba2ba24bfc3b91ac9017644a8acd0d2e2ffc37e80a50142020c040805f010a19b43198ad9105e363c40c8a0513fa32d4637885f10b60f641ef879715922b941768a0b1aa60cbc0f88207158207a415c822300ba072412c405d814a01741dc8cc5063202e44bf4a0b87be2b24176802f0b1e2052017c68715c201848178a3515e22ffc0178a0b15ba198431e889115ea2ba47028c209b630c5c05b8c84805f00bc5768ad517fe029405085a32039114e2298496992f098c2094a3597fe28d253cc121070d28d653c80a1014a19b451a4a7994f23086568802f1bd129e60178aed14f22bd4414862510220294050809f0106018434686870d2a2b9457084630dd62ba451a8f3b159a40bc25c84c10b261cd46c78211103227f4637901e94f318f451acadd141700bc6fc8aec93131d8481186a4805f00bc56a45459fea1052017d021014a027c0308687205e00bc574889717f6325c56e402f8d0e2b84810802f15a236c42d08add012b22344408af108c62bd2017d02900c21a1c8178ae120422ffc40880a5013e017c24c84c109721b9c40d87370daa114c5608ae51c0a2bd4441887711022b345788add0bfe40ac4b189e71c1a151434a89a503d200bc6058a171082282c610402f814e2b04570867714f2025451a86a70d4a070423088b3005e26241d28ffb157940ae4088677138e328435388c1108206f46104e05a05a40ac1b88a251c0940be226847aa057029404f84c109721b5423f89f915c93816702885b106240ac564502d901e0294050808301020214312866d15ba16542cc862708a62b642f08695017a2692814c68715c240845ff880f01060204042876115e2223c44688770d1a1a543498acd15ba2bd457289a51c0a40a44fc8371144a377c564902b0c4a189c6068ad8a0571a5434989a51022203c0418081010a216c431882f07b22b640908e070bc940a6407847f01da166a813c1210bc930866108ac4a04b36ac42e50239816285c41b50218cc22b7455e85a515a9407e6c6832ea03b19b456e501b8efa11c43aa853508b140661f5901702862fba80bc3490629405616787f69caf0ee472b5013918e104a031c32b00c60ca2808c01b01b9403e12a875aa0130c5c189814f201140361da83b700dd402e174868b062e0c4c35f86c1029e141c804c27d00dd3eb61438faca00f1c8463b5005906e20ec3b3839b11a51dbe34d876ea0071a2c361456b8a12054c03745698ad215aa676d0030c32108c67683bb1099400e427884b077a33b21e5cbf30796213a800c9c91286243c3544fe18ab219aa7ccc71d040b081436f4d678ed6359a7bcc3fb10e53dde17482eb14a93d3e42e8ccf00ce0a245f14f3b8ab2227433a4f278052009c3564ef194762aec46d4eeb8d36243a770cabd002a005c00989be9db30c5c05d8c8493f70adc604400d801a27ea50ec00d143904160068104856b003415a4cad801a32b261ec00d187939fe0068e7e91e7003447949d7801a275a76ac00d1f313b460068ef09d9300347a74ec7801a3de2761c00d1dd53b060068ec89d0300347684089801a0222730c00d1d8d021e0068086807b003401e4a95801a2a52045c00d011500fe006803e808300340204a8d801a2a32725c00d1da9103e006840e884700342114e33801a38ca6c2c00d1d0132160068c8499db00346764d3d801a34f2640c00d1901350e0068d42981f00346074c15801a3052037c00d00dd30160068c0497e700345f94c13801a304a6b1c4f909bd34fe0a28122980709bc3ad4bfd84da095a534c00d14d1291652289ec94db051c0924a659b0a20623e8c5130fa12906520877b137629844f68775003e29344fa8bfd179e003453089ed134a1e0c532800d1412231c1728775003e26945f983cb109e293443d89f513e2003401f803d13320cbc4db83d9057239ec4df4a41801a29844f6877b0eea007c52689f517fa26ec01f804113c22f3c5208a6c97fb0d0c4df4a6d801a1d7c3bd8775003e29344fa89bb007e00f45028de51c5e26644db4a698f2a1e5c54689bc94cb108c5224a61801a00fc01e8c4894bb0c5418c835903d129564098a51801a3b02526c00d007e00f45268c4913d929364d28395148b3b0c4f84a418f2a1e5c4de8a3d8d1a1b921cac00d072928de43d884a94170e8442048b188ce1184458430f8cf20c3c0178a2f146d00be61c8a0b005d28de7998be30446098c46a4a2f83ea348c3674395912a0e52187c1c7005f07045fe402d869e0fac756402b83860b6c1844021869e0cb2008c0ef0651003e1a98e4a801b0044007800d00422914015834d1dc227b2015c30f0043008476c8a6d06620044007800d14aa26fc69f802b06720cd44e18a5d148227d444d8e4680430044007800d1e4e358c7938011001e00340158a5d004229040178353137a34fc4e18e610e6e007c5288a69104d00ae2d28a3c804300840168a610022003c00688231042223453289f2804300b453081c91e4e0044007800d06a226fc52685a901aa270c01589bd1fc21bbc48f8963004223047d7875f0b0a300c4a18a15145e3cec4f9888d19d2007c15c822b01f61062517c011001e00341c583a113e622344264021805a298451b8a2f004227344e788c5190e0c24186839d1016))) (q (ReplayFast.packedGroup 6 0x42c62b785e718d61774741c14720c535f60bb8e82955b29042bb857513e620a44f04a4194822f1c4158b9c948320a44178b9a934f2efc4148bc0909300bc85990b5218a1d7c3bd877510922fcc3c1814702a218644d382e7216233341c380bf06320cc41508255037a29745208aad218e35f45e0882f172d431e5cc882f178935f640086fd1af929062028cbb14812ab65568bae948300bc00980171481269e01790b3218a2fcc30c89a72185431601789a7216621341e483b90846430e5a490c1a17a2d3285fc75b0eaa0a8c12b50bd8b4a2bea85dc02f002a004c00b89aca16f1d5485d8758934f00bc85990b51dda20cc85b83c91092287427d89a710e621c429b87c30ca22b624d3c02f06be269c3ad8755054642e43e084090029269e017835f0d2a1a4c4d390b90eb20aa43e08409002542ee34a90b98542095a85bc02f106642cc85a8e7f0c322e445c088331b2942d601786130c2a287473f50b3805e0f2c42550b1805e0ee473f884f02a20c52857c02f111e3b42750c35b1d413f1e408880f02ea3f1a856c52d089e137a626c723189942ae076832ea153075c76650a78f8e21d2831c16d20c542962f390a386fa1d6a850c2a905421d5a84fc5f51c1d427608c8386a13709343ab50998912165284bc5ab166542562bd86a8a1270e8c15b8412a123249c469508f8c8242363db886ea1171cd43ff50898a5e1d52843c0eb010d42160b980c2a10715743355081831e19ba6dec8291b7941fe2318b3ca0fb09ac168507b805e19940c88d850ff541e61018d50a0ef02c4086400b825a002a83acddf1a2e282a839c20f0dbd41c64c78a2110c941be44d8b36a0db282c835cd171fb541a65a781c91629419e0348622a0cb2d4c3b08b4ea0c702f40915061805e21cc822886ea0bf00bc00982b4a0bb416c5c34e038cf2380a82dcba10b4a2c224f5c9eb170617d45c85059a0b2179c2ee81470a02188a82cc52509ee157a82bc3d10bce17740a385050c4541561018326a0a7053c1eb505186a60e240d88210a09f05d4821504d880e317265dc64f1975412e3e78412a09300bc00a8017002627ca823c4bd097e13fc23d504582e630c2821c2a71d8d410607785989d8f00bc763501b805e194476b80150026403e01f803d065d069e17b81a680f7084c03d40e990ae03a2011c2f70045133634984cc95530bc4554461f805e050c037461b8c3601ac30f41a78426069a03dc85700f53e764188f9c998f20c466348b1804e22c2074c2f701d137ce4168df281531dcc054402390ae008a799c0371e651336266901a9c130cec7044f3994c63ce27edc8311fb53e4e1998f929e4b0ccc7924f3f905a3cfa715c7011c553c764168f1c9d8b14dc7624e4b901e392a6fcc82d1bf125f6377897c9f331ed47cc47d1813a1f42264c82f09911f4e01c87d29d971a447654c198d2a403a51ec7bb1479196e1768c1884bb097432d4f19853e3c62574c52d15d12ff60d58bfca07f00bc00a8013002e26f281ec02f002a004c00b89f49a6334c481dc02f0026005c00a8a8c99ff00bc67f4ec7802a3b1a81cc1e70d8540de1a483f7064d40d61ec885ca06700640ee8c84a063112c23a502d85e62052815c88319e140a6182830d05ba0362063c0c706112b967d68ae4a047011419f822aa043115426f501f85da1004193501d85ca32146d8801900c53fee00d81229dd328343ab4e938e4a326a702c82d072e3d1a6fcc397107109861328261044532360f88c8c8a7f113c29f4df7835607a267cccf9097137a612a875698d715bc6354db983fe0c9a15ec41508320a1c15e4dad87e221c26d0c019035232126cec01d08f5365e33e819b0d4d363e1fb8d509adb1e8c75882911579359644c8ce899e736fc42e4c218e66208a606c5ff1c1d2ffe13082bc957b19e4367402f805e2af25e8c2e510a12bd61a0853c95e30bb47264aed8eca234a574c44f092d2b762b9881495ab1ccc63b402f95aa00bc2d28adc95cb1e7c3ef402f805e2b52060c75f01812b8609b841495a317ec2fc88d4959b1f243ab4ac9874a2b16304883a93f7116c2c649cb856227ea330c769056e1f62052c3291dd20cb2050c5c5106e130c560409f8e26207a04ac5751029021606a830c81070d3c71840818aee3032030c1dd06310176022833f19e500be55e805d15e200bc05280a1013e020c040808500c22ffc6cb8aed0cc219b444088970c4a18cc57a8ae915b220a42fa809515c216a456889cb0e562b943e484c10f2e11bc42d84df1442328441b8ac18ebe1d5204ac661112e2ba404a8ae5139636b251ac82910b5282e41683911071148640985730a27037418c40a38a2614843eb405d814a02840518661111a224443d8aed1d2601724eac4dd0bb9269638b8bd090c7275420942598572106202fc44b1029017644a8acd15ea028c574802f010a018402e8ae100be0f7c56482ed04b21dec431885b0f2a36843ab8255102a115426f85771349218e0418081010a20bc56c80a5014218cc336425981462ba40418081010a288c66f8fb10772096419b8a0a8147183c6fb405f95ea01745708895159a2ba401780a3013e020c02f808510c6288c66f8a0b06620d0419b8ac1158a078c6b682e5062608d43e4884507723c643ab4863805e020c040808510be218c418882f0f2a1dec5648ad90eaa) (q (ReplayFast.packedGroup 6 0x47c0bb85e309ae095423a87570e2a1c9c3e442a585e60a948ccc24f0375465e2018405002945d68ba8ebca30f2cac57a8b6c9d7b007400c9187101e1ac423d83d100d63af42ee51878bbe461c25690a1002a05dc850801502e616728cace2d10622d5a8c9cb5523232d248c7c5ab15f5463603d8b3ea31722743fd5161a2c22e3a8c3c01d08f211d434586b900d613e48c3918982ee05bc2f151878032005467f81230542179440981baa30b10242038014a2fb00045ab51778286048a527c2d9149d177e26d85dea2332d4c5b38b3d1746240c585468387ee44622efd17722fa1a2c34185dea30732044295181877e0d2418945df811e007400c856f0bbe048c035847522ff12b42ca517da2ee023c1e88019003a11ec035812300da178c29b90b6a2f7192c2f1517985a2228c3fd50fb86b243ea8bbc4db183145d61e88c18a2e70ef4037517189fe11d2534ca690f2e1a344de516f8ebe20da690cd21137545b603784d71cc14276806909ca2d705cc0b68388a2d32ee42fa8b94a2cf01ac03683d4a2cb07241998226a2c71bac55e8c6d98da20628b0c5a30c662ea24eac57513a944e631f863b0f1b005489c43c987921e34426515f8f5a1ebc82f515d8e52254a8adc2e11301454e34687bb1a05453e3dd8fb4814332844c680a0a29b1a1438b86de9deb041c77a512786823ca2853c6510c9e3b1a80dc2f105de295249dc15b12753b5e204864310e91f1e36a86e58ca2193c36d886b10ce1b9480d881120751b96328864f0f8e083c76b881105de453c3724ed7841e0cbc8a685931d951f1e1788013041e42aa36dc6d50c9e194436d80ed05e2004c20390ca8db71b5432786510f7621c42039125056a392c81d46d58db61b546eb46db803244d436d84070812449a36dd13505e221d436d90aa8dab1b5443a90a70f8e354c8a7859f1dae204c01f832e8dab101c2048869224a449c36a808b0d1e454c19286e48dab0ad436a515985de021a7fcc7b91ff1455e101832e890f1c8c2438beca2ab19047855153802e123c76b515185e2101c10190aaa29f124c02047c781de1f1a8a6cd25065e42ac3e3911b228600f22adc5ab0ab534962048d24a29744c436f5149874210528a3c4951b4a0ff41ff86d4934b1a144d2514581de0fd4197514389261b928a0c3eb070544fe076911aa27b4114041513b81de44c27d9c29b0ff5357e3fd875f1abd08764258fb3043944e6009801713c144de29b81770552005289ac0ed0ae6167a899c3f519fe0b941a483f320be0caa898c7bf0f7a417a897c91111ad44b626e90bea027404c50d512b85ca0d2c7185129857238ea893c493092a004c0205125841a1a4400a87c51d3d448e0a581928dc30b941a591128dab1b8481d86d5101e167a890c20f1d92167a16ac049097d08e611d823904e60b5288fc7c110e94476172834b20a9446e348868f0079321664280dd00d207a23e3c7c50f8e417a88cc8a910dd3b5e76b85710b3d445e2008874a22b1ebc16287f89c530a6416941b98eb21d540dc82568f6f38a443887b720bd444e103832aa22334b467f4f4f8bea17221dfc3c1077e01ba48dc5e10bba046426b806e84c70e844148965142a288c7c484151d66356c1318f4f026e246a887c80f0eba287c78c510d882633d4182510b86a60122884c3bb1cf9441e43d8e78a20b1cdc881c353104544061a582e5201143fe3988c9aa1fb13e43ad4e7b857239ea87dc1d5062543e6427884b1f671e2c50e4cd5947219e46594ad1906627fc4fe8ca118de3ecc5688cd50f3a18b442d4cd587ce3c744198cd511be4012568c9fd18de3ecc4ff8ca11e3a20cc42f8ccf0c5e237c5f18ad1200943de02484b884a3094400a441d883a21b433850f58f8e21c2879c20d03fe1d02878c66d0fe619ba877c3b1075e01ba876c3bd077601ba676c89119d943ae12a81baa1d30fac19347a590ba333c3d24c9784d2325a7d4c2651f51439e5f98852a1cb0df485c50e38f5a1ebc00950e1a1c21a4c34a89b6a1c31d543ad82a30f5a3d822b5c56b16421be45d5456b8dd61c14591402f805e15aa804c02f20110f2e01783ca99db00bc676500b805e402a1cac02f07290036017800c943b00bc50e4105805e041215ac02f056932b60178cac987b00bc61e4e7f805e39fa479c02f11e5275e01789d69dab00bc76a4ed1805e3b42764c02f1d913b0e0178ec29d8300bc7604e81805e3a02730c02f1cc100560178014802700bc0094017805e005a76bc02f1dad103e017840e9b4b00bc6d24423805e108a719c02f1c6536160178d849a7b00bc69e4c81805e32026a1c02f1a85303e0178c0e809300bc024404b805e012a618c02f186101be017806e980b00bc6024bf3805e2fca609c02f1825437e13483aa94db0e1c1c0816f14d9437618283090d5204e427888d6a1b71bac0e58c3904d20c12370c02f1d8e004c00b801500821b8286cc6790dd61a9286bc7750eb1435619b8bd29e3f0b6419b8f1f17a5434e1c490d1828a0492867c27b06313bfe01780171dfd386e017864b0c9a386a866c8af11aa0b6c79250cb90e2410c1974953805e078c4a986c10a0e4022864c66f0ce614042ae50c7912e33a2806c02f201943160178bf30ead134e017857500de303c26985dc9ec300bc00b8f60a08b00bc19586e3208a1b7a71bce370fad) (ReplayFast.packedGroup 6 0x499e2cc8533092d49965a980e9167902f605e803c992315bc648526396a20f7c5b24a118c7228442f144b5a43a12d439386b1239247343aa875b0f5a498c1284a1182ce19c2161c4db1421091e12382c304fd48a612891de896b499425a921d0d620a9474e91c9239a492c3ad82ef1aa648a40ba85e2a4cb12d4924921d0d62490a92fcb43066e2db27c6cf8d16cd495e172834b062512d6924921d0d7212b425a872f08e6497c8c08f8124ad497e932925f05ca495a932c8a10c6619aa931c56f1f89498601b86d2a487472423a91cd0eaa1d6c91a806b0032490c04787c8a34718cc2b785e12346167208ec56f011e047432485e0a4bf479400091a52319497692c8639023a178292dc6331d293e067c082ef05e226b407489c0a4b3136c31a85dca3bf1d5c82191df0f91495e2b79220a4ab0d9c0af810ea49b204c1978ec7249a00fa12ccb1f174609645b04f2196022c6c7908b5c93570db44d58368a45f20b4917525387422d12928c2f1249f0d3c54a50cda19a2f8a746c1451d1949262b79248a49b204c104832ea49747248e692350029492632385dd22fe4722765d12f0399177e2ef8b20951b40ec7658a8c851f0a3c40c52478c661772922c0b7007948762b7921ca46718e491952438246094429b85e2a46b1d54151875aa43b487491a8739095a4892690c0131a4149068ca8c709a43412481f80151a421e320fec1fd037548fe0099049207e00544dd801f0ec2436208ec08d0f92047291ec08d0f9148ee5a98dcd167948e63e182470ead46265aa8baf17862edc8c48bbca2b30bc48ac52378ec237e291ac68d1d3a351c23d83d100da1d6c7e28251217d48ce2f1866d02ce048a918c46316cd48966a39224a43b15bc90e522f872e0db2916c59b016e2942915c69504a21d5a90ecd472439487e34a824b0eb5487690f873508f10476089811d243a01ba914c16d023a0cbc0d88086a44f0d74193521fa43e12b4912c47b07a201ac2f290630b3536ae6d58ddea44730747d752218b3620540768695007948562ee92150bc9487e483873f0f52367a90ec4c5010d45de8bb8318a43712b4852521986520c9c01e820920bd485e8b08bc4a42b05c48bb52138c8a19242cd8aa920be39c452852118b4a2e2a23bc90708ee14142ee520f96ae0f7c5b5520d83922d02905c2c70ff548260098122a3e70d5c18a51db85ce47ca76dc7250e6211da152cedb054a113422485750eb642845ec837d0bce05dc8ed5207849a1d6a902c5a3163d480e394873508ed480640a82f505e629428fec6b1102947ce17981eaa3af204434a91d6a3bb192c3e08e98a14b191c74a45d385ce4772152c2a51db6351c6a486b1095a1c5439391f3214a15dc2e990a118321d5404587c8a14b42848fc91fd09b642928ffc37d0bcd47f6850859d23f705cc82f51f3854a47c632391f09db70a9476d86b1214247cc00e8a911d8a05dc00b51f3854a47cc76d86b12142352438a872723e247e62e787550a6e1f2285dc001217547ce76d86b1054a47cc2e7886d0ea947de5aa8dcd167d47d6189831b05d60372548c575152147ce152856f23e22a4600d84dd152147c66a484ad1d2947be2d78b00a3db00045ac4f4d9e9a2ea28f5c61100dd47a62e686330c46478c8f3c2e905d629428f2cb49171e03a459951e382a2054c18c51e1869646da8c0c2e52301477e0dd8088a3b714dc00b51d9872e0e4459751d78186021a8c4c82d0cf2262287ecb4f196e2d8a76dc2a50a0a43f40bb85cf0c8a3b6c00b847aa1fb15bc152850514b216527d9c2a91f653a8e4528cf695232a442f34da7911e3152548c14702de048a2ebcfb107760ef41b790fd00dd0a968c486b121422a4415291d923ae05dc8e58da70e2a1c9c237808b0f9247442eb91da9b4f475c0bb8a9123121ac485091cb23b20a948e491d10a6e005c4e18da71d4547768068318a3b7472c52851d98c8e475e54882a523ab275404091cf807a01042ce518995220a941e89189204e428c8e791d110da14dc00b847913ee022c8e98eff0c66168c47451d38e621c7c3e451d18eaa1d64407837d0bc9473e1548bd90111428e2ee85e3101e428a751c0130b59369e3928da695232a4435890a1054a3a8c0bb91b18ade46c2751ca910d62428415289d5239a12b48e78ea3007a1672751c5771d46004a8e7c16f010e15dc2f051cda392473423a4a91854a2a428d0cbaf178a2f0c8d08bb695230f448c48edb1522469c2ee8ec50a6e40bc03690b695230f4454880170bca11ec40791cd80da42fa76dc2a91db642da2d6c08b13da16b431988e8a397004c29790278aee409a8c6cb55178a463459351c3a3862d5a8e4c4f9089211d28e3cb510f2e2d4a8e2cb57178e470e594807b168147061df8318a37f2d5459f82d906d146f61728db1065546ee16c838d06d1316662c8a46a3732e3c58885ab178946de1728316a0d341a459651b5869229ea8d9c89918a946c632291af802e004c52851ad86a620828d5c013003d34ce1728d32a353192c2ee91a78aea15dc04551a58b462d32548c01700262a4423d51a3828a418a8bbc0b922ed46862318bbca33f2e348cec5a3174d466e2d18ba888fb12d427f847ca32f01ac03683d2a2eb12b422384789d7b2d8c1d08b388bbf0ae45b142a58bbe007475e91750d161ae48cb82a5002a)))) (q (q (ReplayFast.packedGroup 6 0x12b48078acd1c0e409c2f28fc513da02244de801f01160ddc9478bd30eb227fc3e489c710ce212c91f4acda4fe13e487690e1159a476c635500fa51616b44438739095a0a9425a8c1d21c2403c7038853204e31aa807d28b0b5a221c39c84ad054a12d460e90e10ade0b0c8079027250a1d54433885518d5403e94585ad110e1ce425682a5096a307487085d910a60e0c17a8c6a910f221c15284b5183a43842d6856f201d438660c85d91ba5403e87088111c0e409c8074e079022176470350e187a249fa443cc1d0c4a15bc25a82a50dce3964443920300d601b427c90271f8a214c4f6803f007a02244f9808b251e20644fe8c6f146b28d4408832e946b4a248b6878d0f2a28d272cc2f31cb1221e2b784b5054a221c408838302422942443d28b0b5a30742b784b50ba60a94373885308b643843d591db2446221c43850e18c4a0f44870517f83223cea2d6cc1d251615bc25a82a50dce1ac435c82c30b5a1ca48bf927f09f243b43238acda4fe17646e982c30c4a0dcc1c4824d04a601bc0a78acd23be472a566c9ed137a007c4f089f3251e1e5c946437385ea0dcc0448acca2ff3ec48cc86470c4a4a142ec838305ea27b400f89e113e64a3c8bf45ad8d721ac460e856f096a174c15286e724fa3ec490687270b5a46661798255036606ea2d6c6470c4a43842ec8383070a0bd412980870b5a270a870d0271f8a1d5487089ed138227844f987952331483693e8fb10ade1ac41618c1d0c4a4a2c25a85d3054a1b9c32392850bb2374c906527d8d6215bc25a927d0e4e472493fd27f0bc949f63588c1d251615bc2e984b5054a1b9c3a0847321da0b0c32392850bb249f46e9c2f31ba5477e0ba80c2a3b7193417a81211f22472a60ed28b0ade12d4152845b010217742f0891b250e13e426d811f049a4a4c52c91db2406477c1c082f313da02244de801f251e30728efc24d023e02041ba8279214a477c34a927a983b48fc60e8bd2a3b74a4c2e984b50ade246c12685e1023e177426d928b054a116c373873b252e0e0451991db0fce09fa94bc08106ea0ebc13c92230d2a3a047668014a44727b44e089bb137a26dc94881c924454a4e25a856f1236093404082a525260e041799295808200f42cf5293896a15bc1ba8ce0a5233b7c40c423183fe0c9c11881baa51f00f401f833106594a2e25a82a51d3a3ff494582f304aa005408f8388a5171a342b784b524da295440a52878ade12d448d83bb10a549f6312920da41a49b617a8814a41b27b44e0801f13c226dc4f98a69233320a419d8c70a2ff29a4946420b8d2246641058014a2eb09240dd4a45a41a2ca2508d17f1711174e25a82a51422351c2e98d48942312d4152927d204e03cc508847922ea2914398871f183231aa522c4b5054a49f4813926d18322912941c01504124662635c03d18d649ea936c4b5054a49f48d14a11896a0a9493e90270d62284439287130e56491c9434a118d7212d4152927d204e03cc9418f710e2a11d403584ff251649b450887152521284635c8f7111421c5c35884b5204e1b9c3358a110c4a18d49475199a3320052947c755246a1e547b09049207a3bfc947878ca51b20a4638526da4da18dc72e5283896a0a9493e92830e4e4a348139291983227dc4e185a113e14a3625a82a524fa03cc94190270d721c9c23a806b25164a3427f806d0e521ac481386e722da3ad491a8c190f2a1eb43358a111ec2412481e8eff13c21894947c829068231c2946c727054a491a945c2e7075a144a944c7ab22d94a0e25a86b1054a49f48139283250f306404592858eaa48d43e45283896a0a942e99246a503178c93fc3770eb5174e35c82e708e640342e9527d85ce13e41e8900d0d72174e1c08ccd0ba6093430f527b8112022c0438d20a4f3118c5a75225841e0c9a90ed24500c53e4e5958b431f262db225ac4b5238211e438f873122ea351c90e9279101e489293cc3d10ade370293bc7970da5370691a82c31b8149d65ef86a4a4e70b941a691b7102a06bc53d521da38245d48524f938ec23e4a8f8c2b91b85470625a872b0d6235248e486b90b6e01ac7008e4ca2ff2efc2ff8ba29c03204c2f28fc51c0112d690e86b10d7212d48bf8d49095a1cbc39391f1238246343078505001a460445351c18c1e47048d2d1e5000246928e0c60f0c2a141400688a70ade470406e80b70b3a191432485cf246a004a8bfc4b5243a45fc38a8d48a4e3231c787526d915239928bfc4b5243a45fc3938d48a0d741ac65b51c1a3ce4702929ce2d107545fe8f884b50a0a17a490e917f1a922edc5e28bbd0f2e2f0c5aa86b90e5e4634925918116d1492e65b8d171bbd45fe8f884b5243a352435c86e7095a1cbc8bf8e950c4a18cc00091ed162a2d445a98b2d0f2e0cec92051e99c5a20ec8ec8b59165a3a145a2517f8ade14148f4917ea3e347c425a5249907647645968d5b1689491e8528e4f0a6a125a921d1d924a62cb28e6c2eb13d93c467888ddea34715bc92344b5a486487438b8711249212d4425885323461ac48e688a7078600048c95233a03620528e6ce9d239211d48e6924b00d613fc00c9232a487487492484b51096214c8d186b124da1ca4921526f90623f6c7c6885aa4db212c42991a30d621d048e48eb4a34712b423987271902468c453526b9bbe2cba934c1370831) (q (ReplayFast.packedGroup 6 0xe5c147881923ca27fc06b80cf1942250441c8dcd0ece160462186988463182430388d2823b15bc3198596818345dc8fe80c105ca47aa060ca6523fa1a1c5db8951177a1e5c75a8b55178645dc59f811d06620d3c5b48ddf0182288208ec56f14ca2cfc3438eb516aa2f0c4a89177046228846508df923ee1d7c2f48edb1b820b0c26b811d18d642847388aa9152908c62b791fd0d0e29945db8951177a1e5c75a8b55232a45dc42e8ddf10b60f645b48625155248347f38a850462493a906c68709ba399c4ea92038bce051c61e51fd8d0e29944a88eb516aa03a46fd8b3ea2530e4489451eb869623ce0f1868711e61b0a8efc2e50d860c5c344868b243929968e08a64a2df1adc3be90089f03168c3184a659d6a2544343916f0e5e47147c08a6500013e0637391950e5e49948bb8b51162a2cb43cb833b2482189458a8b2d067620644ff8ca10d0e3e028b7ceb51a9b35343198e189fcf0bbc9288fe6818325046508df9018231027c0c56f102a0bbc17889ad13aa399c2f4916e9a9b15bc74a859915d235342ee85e70c22418a532c56f0c663a5440a84851f01254675a868712a237ec5e38b590e521dcc343917716860b641cb86c3178a2cac5a1833b0dce06f4532495192a247063438dfb8ade37fa4a8ceb5232a1dcc39491c112a22f0a6acc56f0d0e1b0c40a8a0d035a0bc460089ec92a32cfc5aa82d9072e2c9c34381a712a2250c6ac495192a2288c1b3885d047e37ea8e0ceb50ee61a1c25a87270e521b9c8e051d3872e0b641b351c18ade465434391c1000218cc0cc91d30f2a1d5426e8ae9226a167c077922b0079474e8ed881913fa31bc42e81a723a62cc28edc33b068a2be28e9c1a7239716cc57c51c1968e16cc57d443d83ea10f28ccc183181145de35a80a8a28343bc81750e19236178c409874b070d419e1d78271070140be1769140a01f17fc5d44fed8c964232774c6870e521f8c7744fc587fe0ff400a4a7985ea29e27a1c0f303ca303a76dc5751ccd3b3e850817718d53ad63438af09ccf137422c87550a6a4a1268ecd1d10b9381e24284589a8f0484040899b0706179c443815309f6188a69fc8870cdd324633584270cd931ae0098efe97b31ebc7674a59a142399a443c60d23d5173600b905f1fd912d626d87ad0ea911f6036906686e71a24345803c841715d400b811f0bcd048e105837308fa12d422386150aea173422485e720c6006c091447d84160dcc60785051a7e082c1b98c0f01521ac438a8c6a86e71734105850506e6296444384b5003615d422485e7028e11f2443c373041614146a3437381521c5435885cd041614148e48475003615d422385e7028e0dcc23ed0630247324409140a98152082c2828a59214a02a41e8820b0a0a11ec2ba85cd08fa179c30a801b205e2f64091808f250a02a41e8820b0a0a11ec23e8c0f205e3004137888697b302a41e8820b0a0a11f45ec8c0e88fb02a4105850514b242941058505015211ec2ba85cd20ae18441e885e7003611f48178e070246023c0b386731d6a4a12703c20b0a0a02a46a3c47b0aea173482b861100de34fe1e88bd9a05e481a124cb6907422cfa054c2492382111c22485cd216209248e0801b04162f6430a84490aea17342f38123011e1ac4942820b17b209248e086b9181e02a4600826f10992f6612491c1088e11242e690b10492470422485750b9a179c00d820b028e048c04786b1250a09248e084490aea17342f3801b0416051c09181670a0a188c35c80a917b21f9433942a5978a2d549258b688493092490d86b10b9a082c28291c908ea15d42f3814706e509262e6820b0a0a0a94124806f0232054c1c1881305e60bd42f38c1d89ba2942124cc1d0d62082c1528d3f08de092269fc6b118d747249034c1d8416141439391c90b9a11d42ba85e7028e1ac41b9d20700dd0926903824d0baa136c124899b06e60e12566cae90b2928d67a18b82938343bc1c249bd96ee169c5c34907927a28522e6c5cd089a082c2e7923510cd221e75a884c84930bcc12483888b9b082c15284b50b9a438444382f514a1221e2e691fd1a8d219e3228649002d1d365c68f95174d174e5ba8b850b522c1a256cd3f22ed082e105844d08920dda23ccb3303922c6a23bc1c9164d0dde2ba8fc5058648d400b420b895a15bc25a82a508ee11e404085dd0bc2246c9438375023e0ddc13c820b10ea1d3440a420b89f23b6c26d84b50ba61a5410592288ba713e476d84db0112174c3ab86b1110d11e623b856f096a0a948708479077a0eec03784f90bb3409c528447988f211dc32382a5096a43842b785d910ce409c93f88878d1a49ea433c5d9054a12d487084ad0ade14bc70389070e3e0dcc40a45d9854a12d487084ad0ade1ac438982c306e6338223cc4ad0e4a1cc423c44778ade12d41528e5910a611dc04092948ba71f248e98713120d11de3238477054a12d472c84ad0ade174c2ec90270bca49ec346837f86fe1d6a2ecc5d9120e0e0c38f82f524f5174e23b82a5096a3964256856f0d621c4c6e085d9070616b617a8a5488ef0a9425a8e5910a612b439284b50e62241c81389bb0e6626dc38c89bd08b6174c4e081c91f5e271463789f30116022401e803f0ade11dc3128fc51db601b403582a5146912b6945856f096a0a9422d86e7183a16b487088870e72) (ReplayFast.packedGroup 6 0xa4411149db8eee048c4ed400781821cfc0038b1b240a49c6312815c9db71db41d18e6a82bb156449280ef22be49043bc87e91db5001e373800702ba49c440c415d800e47ac060873f02ba49c61a2926b960234f62d18b0482bb05748cf923f1a7a24164828b829a7b20a43738a0506e2487433c920d13fa31bc31284990b7a168c5b08d3d199e18c47f78157166e3a54928c34905ca1224242913315524862518c693146149062b78e950b32122424280ed2456473a0aec40d1146467c0ae923f95a648a62d18ada82bb27fc4e3897d08d21b9c5028371243a19e49068c67194218943028b8302ba257e2588e948c0b20a4314862b17c6235430283a5107505764ff89c712fa11a44148a0506e2487433c920d18ce282446389fd18de328431285bd1592168c46a8d3d1d62333c3ca8be302ba105c20a856f05560e443fd8b4d0ebe1de470785e91235001e8f5862501821cfc3738559000e2bd440c834515fa2274159860d0cd50ace2ac889d068e19cc3d687af031e3b82003c0c10e7e15648f586790c4a27fc5028a09138e32d446380a905660bdc4ed895f000e3b9a911c18f1ad548760fa87a315790ad61ec920f05ce40341c08e59070609340f4861f0631001e2ac89db0dce001c15a495f92be47de1a28aba92bf1b9c71381bd05ca257c8c08aca92bf026c04c895f082d001e4ff846913fa31bc3738a0506e235b44148679241a195431285bd1a7a217466787950c62019c1a3800706820b8e1a28afc800f18940ab89ff140a0dc450488c7000e0b8a1a3c559113a37dc3bc83469bef01bc0c88d3e9b47093403742e38c4a37dc90d4007938e25f43738679241a319c65084991592105c20a88d511a60e444b787d31e8a263c17180a7000e120c36882150d4e1d7c74a8489090a48ac02049db8eee135c306850a92bf026c04c83d907be1064563838b070239641c1824d0242221c4ea895e856b27f46378a0506e235b432a86790b7a276c15a834516012b8650488c713fe32841d28ae110750ad641489fd18de21743ca8ccf15a628141b8920d1412231c32a86250b7a37dc3188b5d02ae019c20a8e9507160e444928489090a2d24076803d056a0ff472c49db95a619e45028371241a21646d144699942271c3b590d909de383a159c6e70cf228141b8920d13fe271c6338cb50c4a1f2c8fb846916822e34159830f0f2a37dc5b544698dce19e45028371241a276c234520d807200dc36849db905227f463785bd0caa34f442e87950c4a37dc76f89da9fdf19e44ff89c70ee225f46338a0506e232840e48ac50d52235446988d708c225bc3e98f451fde22ca4edc9fd18de28141b88d6d105227fc4e38c6719be19e44ed920d243716ac57e520d84c647f62d58af89a7b19e44fe8c6f140a0dc46b6885902ca2af436680371a7947de561833b1f5511a64fe8c6f0dce28141b88d6d105227fc4e38c671942337c33c862509322ccc54b847915a60cec7a086a908d21e5442c82631bee2d728f5c0c121b94696607891aa203183c4488ce2a1bb3fa45c250db89ae142a7f4c5ab160d2b161d48ac49fcf168c5cf4df7913a1564774866b0ef2221a6d1c1650d9a34f628e863081531b9c22d8da30151061646a854b0c0a061432f4a7584da37da4edc63313b528be5648a7493b722742ac8ca11a7a1d7c7f4866a8fa700240f984830da11dc6233876b0d490876307889104390ace0e4833b103227fc4e386a908c228141b88cb5145e25047048e250fa6201486d82b2861f072419d881913fe271c35484611c1213c45028371196a28bc50488c713fa31bc4a08fe70f420c3c1f18c9721ba1dc440289dd1dca236a187c33b11be276c3b8805521b60b7418750dd992e1dc44ed89dd11be236c033839f08293f9e0e4833b103227fc4e386a908c228141b88cb5145e25047048e250fa6201479282b3a1ba0acc18447d38676206450283711c4a1b3436789fd18de27fc638885d0a3a05943e98f330aca3fba7c0c16712db05040c94469903227f46378a0506e231c43668eb10fa610e44b684689a7b16f477487951a793ba644e85590c660d1c76dc8870cd534f640c89fd18de28141b88c710d9a3ac428e81651f01162e2c5830c995f03b424280409887156c2218b0092a344cc194492da202465c92b45978682079e1a18af68183079c06091770b2e34f444a86870ef63ad4361878523da07840eb8c0f217e135c8c1459783ce2f145dd80c122ee2db42cb8bc10d0e1dec75a86c316b206f43c28b4321aa24b46b0478598863f9a0f3c0c122ee165c75a86870ef63b6c36181e7176e2ef43cb878503ae07844f690bf181e15dc26b8fb11096460c03788a7028a32ba3c2cb55164e1e141ca91a500011e165aa8bbd0ef62da43c28ddf07be310c5149271167d079e75a895122ee03043bd86870d86165c75a81e71dd246961e18fe783ca303c7d84ee9872a46920f3c77b0d0e1e1413c8c4303ce35361778e4c988709e43bd868703ba287426b90be952b2d246ef8b5c94cb49ac596478590a63b5430788a68b2f03048bb87851d6a165c34386c303ca077460790bf1f62135c50e4597818245dc3c286870d863ba44258ed504f2303a060ceb501822f142cb89518e5e35322cbc0c11d6a25445dd86e723822cac5e38b59105a2f045e28ab714e62bcc5a182d90676))) (q (ReplayFast.packedGroup 6 0x1b9c312858b174a000469187d30c5218ac5aa856f061e155469e88f91bd627b46fbcc191cb2135c8774deb85ea351a69ecb3f03922bac5578a6b16d209247f28a2f1a7a27244a185830619368e3d78c6b031e19ca69ec9df039220a433c8a2f128636a48008983061a487423082dd01ae4332517c829142a098c285c3e1145d0d1e00380c1175e2edc39f8b8b0a160d1c7ec4a3385ca0d241934a27a0c61662311c8290cf2188c3d190252439188e5f188e312e2188a3e9c97d0eda28ca311c92911aa04a479f839b0c46285450785e11b52253407f87d304860daa4aac8f909b61eb460c91d10eb211f48728cb091f30fb41f78c6a8aab1eb42a784891d310d1e2ac889d068e18e431a8c6b0f5e482a1a3c55913b60efc44e8df7068e0b343d687af244631aa285cb8b17862c9c5b4850b0aaa2d5483585ff174a162e319815c8aab2c9c5e18b6913be20a433c84990f961b9c173858b174a17fc6918181251601b426b855511f21e543d687af10b631ac510811f1942255247cc8a322f106062ff882915d62abc53583d910be288c5108a271b5232844da921d1592016c46a898b03021434302c3ff07fa31aa0c0cbe30a96060432f458b8ab2276c806928b0b1618e431a8c6b1d9e094c34a869314f227b2285cbc31052048c312860509ae155428585e90ade0c3c2f380ff11f22d541ef8391196e492c5078795129a1d6411f836a91f3306409089ec8c0b18945e189df1716048c33c8aeb155e29ac3739271174a17fc314862b0ade0c3c69186051a7a2d5465b8a1b118e23e45864d3d978620a49458d3d206918164ef8a23144236a4650921d0c0934f65758aaf14d61e543d18be311aa04a40378623098a02044f64d238ed61dc4519cbdf1819277e4be8bdf1db5162e806928b05ce162c04089d5214627b426d869504aa2f641c3811f1dfd162e443824d180229e41c389ed0baa3062187c69309ba381a159c2ed2511061604c809b082d001e060873f000e06145918bab170e0acc8808d2285672e1c159855513b6348a159cbb9170e1b9c1878b651a460acc5c3430f90520d0457a8deb13fe27f45a889c719422504637885f07b20bb4944838b201a39ac41d8b3b1dd607242c586a8830b001c060873f030a0c3c5c291011fcd0c3e880830f1eb921260098f60861f44043ba8123140e20d43e586e7061e2014418929715a6294c5a48849166611e493e86791c120d0457a89ff138e25041828f251f5e0e7c27889de90931dd450e81e705ce212460787e3049a28cc86b44e18a221b32187ca07061e138493e4a338baa0e1a270caf51bd627f45a48c6f10be0f64270430fa50e19e457a89ff140a27f44e3837118de319c906923f061d281e3ba84d70aaa184c28549f380022d32187c85f0cf21dd441a87cb061e49fa270c2ed056b4a24884917283cf287442941858182437400380c10e7e061458d8b29240a2c6c373855913b6079c58b82b38b5618cc15941e796362afc5418a3f03ce20a440c8c7113fe27f43d087a3194231bc76d91eb10bd0616947923f251e241494781851052467a0c2d28f030a0d1469e4185830a4a3c33c800701821cfc373881918e227fc3ca87a1138e02a415a89f3140e01ac03684e10eee135c2aa916d0a1620442f485d1233a27f4637885f07b219e45028371241a27fc4e38c67194225f441d85a307160e0c5a6839b1df9281e4fe8c6f10be0f6433c89ff138e02a424c86e7140e191432490491b462d048be88c121de094c3af8a329b4719243229049058e0f641df834924a210b402487f3097127ce37380c10e7e1264003928f030a0ad440c89fd18de217c1ec867913fe271c0548c710f2a368c035806d0eee135c2aa916d0a16203c40886950d2617a42f381e91e6e27cc6a380b9236a45f279bc679103227fc5028371241a31c43d08ca11fde20ec2d1838b166e27c405c83189b471b9c060873f0932001c9478185056a206463887a1233a281e4fe8c6f10be0f6433c8a0506e248344ff89c718ce3284234897d1fde168c59b8da3169a3bf43048f36856b168c5b04185a51e19e400380c10e7e12643e586e715ea27fc50289fd140e271c650837118de26d4633920d243a48fc15a8b8d170620a476d846902c6217c1f18be311be26140c242b5856a4a5e2d188ea856b10344518af506821f2c63882b50f2a01b43bb84d70aaa45e68bc87fb052e1d62949c3bf085d4a3e319928c9b470efc1738da317dd48a63d782c707da41ec21842b5881a19e45028371241a27fc4e38c6713fa31bc42f922912fa0ad2946c0c102ba1cfa945d00d05ce4a261c18da3870204646d15229881a28141b8921d0cf248344ff89c718ce27f4637816310be47ac15ac2b5061e2d028f5cca108d228ba003c0c10e7e47ac00391012452348c5c35229a2023d74373928924522062944c341068a350c57e5229a20248a4482527d9a862d72914d101245249f2943c5a3250d49fe2d1927f166d49f688087750f96168c93e92879a862d8293ec6e70b4623ac50283710cf248344ff89c718ce20d4187927d166d23ae41888eaa4fb168c93f89fd18de333c93e527f87b20f7c5a682e701e64424607527d8dce168c5028371243a19e490689fd18de21743ca86250b7a18c40ab9240800f030439f8007170e49c4691c5a317410a1e6918eb1050e) (q (ReplayFast.packedGroup 6 0x18540708c0f063619142e885cf243e4a144088a5101da030a18dc00701821ce418d84b31d290c6e06080070e761ce4091856f061e1b9c262860f114e1e34516831b181e184c30f8275046a0cc42948818945b15bc74a81ff0b3203b402048e18c2643b442648b990620a2c78345298ade27fc50289c706e227e4470847f0abe14a42ca44418242022a145c8311ddd06863cb8679167e2abc5358b5510620f7c16c8ddf144628846d48983129e34244fc8441237e0d9c05981a1051622e448c81f893c3184c42548e18dce19e43cb80a919f1187e30a8e7e8637001c262860f114e303c30a82791cfd036e262861f0182001c39d88e106aa15bc4f083c306260c6c17480da93c315bc470835503aa34cc06dc3c310a61e045f9878311fe036c90a84dd149923fe08c8e8f043923861aa83c3181e18540ef91f48aa7154c86d461f898a030400387390e76187c45387f3a16a42ca30fc60f23460f442b7863302de183c2f091a3061e135c50e81e70f062fcc30f8117063207548e744c58182131400384d323411fae2d58b8e8f1b2e8c2d88b0a8f17118c5d144c5800e03048d090dd000e03048d084c50e7f2e1c2a5c5ab1611131600380c123423b9c003808108c603048d085ab161505260a4814b062905be72891e682bb2bec57e8cb7161d02065c484631719001e00392170102350c0ae4081800e2f145c7919b0102001c5c7815d01822f14262816e89a72e3c10bc5ab162105be44e8fe10e7d02060038b8f01022d645e38e2d01822ecc5dd8679178a1b9c0b78b43072e0b6472d84d282df001c5c78bc502de466a0c0cf4522b622aa0b7c08102ba18341df928d0e6a012c0c04081800e057410b808102de275487789e10eee18a210bc007171e001c0ae8bc5042e0ebc443919a89a72cac262c7351d01085e0038bc5098a466a0aec00701822ecc10b84d316b20e2c5e2815d1686195c6dc8b2a82bb057400387f3178a183c47044d3842e057400390ed0f160ef41dd84d3181e020431489e0842f057410b800711fd057600380c1176639dc50a878d0a960572315c2f322e9152e5e3838b178a2e3c2a58a2d0ebe1fa43f5827d1b0a2104315900e945b275404089e11f82281a2a5cbc7071617a40a9883b1b0a152c767900d09f630645568a2d13c13b3e40286e71686497c40c89ff1282169c1828b7f03921cd4595478d8f1a05760038bc716da39dc50a8b59196e2f145c785ff17520574740c5a716fd1e360038e77142a1e340b7c08113aa278412a82f31cb20e1c0b781191b0a281a3c6cbc716da2f142f48cb70f1a2d6273bc0c1000e2ecc5e28cdf230e36e639a8b7f0b4e2e3a3c6c8e1098b18444438d85098a09342a587ad0f5e29e43c689e1023e35fe1798386898b09342a584c514f22782548c2a107051fb616387af20f509fe2ee8d7f0bc5060644382cf0c2236140e9818104fe36e454887ed007d396e0e4833b060a251449f8c0b212a2602474c01711d137de4e389411e36263a6dcc35503be08d23f9c7750246079c85987f321b535ae1a78cc71552493a6a3c38d066e104a69fcb4d05b22cda691c1370579331e1778db893b70bb41f590ef251106060c082cf06aa22741df842c8303155c4ed40078302001c5c54abd957a0a4442e4007800e1cd473b4c5b8eda0e647354a078d2a12d44aac955002926d600e8693225925563d7922a84ff227462d424ba3962cc20e9c1d3049609fa3f6c18f0cd2438c8c547d38d26137450f462b8232221c870814b0ce118a626b8c188c47135c0a8806e8b170bd46a390850025155610e84d70eb5152e34984dd096a2f64105434782a20c6a10ec2e7213a01ba0c0c0070e6a310a003c1810eea001c10e8b55178603040c087ed0fd21d7c5938baf176e2bac535873f09321f2c37387791b0a1ddc094834720da2da42c58ba5000215540bd8b8b105219e460685ff1a461f4c5078a1911aa31bc4da89870cbe058c2a5458b96aa41b45b4888722fd15561e08d6a868f04a4593862516aa2f0c33c8aeb155e29ac24c86e7171649c45d286290c56348c3e9856f1dfa188a10ec00703021fa43e587791b0a030439f8bb7175e2c9c5e18347025220a43af867915d62abc53584990dce2e2c10e8ba5181a17fc69187d3142a283c50c88d51b5231bc4da8987243a058c2c5421d8c6608721a3c1290ebe19e45758aaf14d61b9c3128b8b043a2e94314862b181a348c3e98a1511aa36a490e8be2843b04644438d3f029643820c0c1811a86001c5c580c10e7e06041a38b27175e2da42aa8b55198e2cfc10e8fd88aab030439f80070302048c503855505da0ad40bb83fd18d6136c3d690d723a209346074555800e0604060873f0246281c17682b50aaa0ff41ff880f096a31aa47cc58906110d1e312856f068d15561ff83fd18d6136c3d691ff0eb10d1e2cc80ef22be49020c0c007068e03040918bb70e7e23e40c0855500022d544aa8df70ade0c3c4f68e078ade048417a8d4719620e246d1c64904a6004a69ec69505e63a022c5cbe30a96019c32f455582460d1c060873f000e2edc47c8181113a15643198ee90aaa368a0c0c0c1000e2e2c5938baf167e2f0c5db86790e7e12643e586e716d2331c4ef8b5505da15bc187858b15e22e9434a8d23030227b491381211cb6084247ccb8b1786048c5d78679164e) (ReplayFast.packedGroup 6 0x2eca513c08f24791ace28487928d5f1acc35791de90a30b9404683f504222142503c015235527861749032936b491453d496d88ca2dfa3eace37106d1ede3db8b588963004c25847b7a4f22d4a123c1a9007d029e05387310ade091c2cc4529869a14a235bc5a1168d14a675b82e524e62054031869324890c3e50a8e6a848f165457480ea83a71e3c4f04167924a03ae2ee8e830bcd029e053917702ce1a1c075877b0d861e146ac86870ef61b0c60d81d7181e26d44f690bf0aee135c12340eb8ade029c0e98007061e03ac70d874081d703ac0038167061e1f043e18c6b07f6029c003872f0faa289a187c0a701d6001c67c896c81d7001c0b380eb0f821f0c63581d3000e14a443988a901de2492075c16703a6001c07580a702ce074c343800710de0c3c45488870efe322c91c8c6a814f15bc0b380a7000e1f0c3e085d1a08231aa060c0d70181029e00380a70d6e15bc0538167000e2e2c0e9873b10ea0f645b48f0b174a2d542e88b3f12062c32053c56f014d1ce65038a888d070fe41fd8c6a814f059c0e98007014e03ae5f886831dae1edc43a40a782ce074c5aa86e70bd246240538dff08b61cec39c86950d2627b40038e9722a203aa053cbc3175e2edc0e98bbd105a1d842f48837142a27246658a0f129a1ce40038b3f03862e2c2308e97061e31ac14080a7000e393c2cc8323102928c6158879b1b85029e5578a6b0d2a1a4c43a89ed07b2029c25988b3125619724facb53162a36045a249ad96ba2cbc4618afc879b32b442986c304f20f3243ec1e323c11fce2038874861f14a472742479f62178413c814500dd059e1238007046621ec307866f1e161f043e181670bc61d1451b40eb8b320c3c075905e82b3104c20a828302b231a2187c30f25291ade43e8ed08ba31fcc2e8887517e2101c2048cff20be26622e8cc0f108e077c92b44ad8d2a393213fc8891ef1091e00382470f86350c2e8868703a638643a0827f1bd5091e0038d430ba21a1c0e98e190e8209fc76b8247146221d2123c0071a86174434381d31c321d0413f91770dce21bc43a888907b2091c6338cff0ebe1adc30889d51ca237fc409857722de12b419885e310321d2c4ff81bb194226b450589f49ca34a444ff8a091942231c2a98b53162a2cb45a283a1224d09fe3e084db1916221c13f4e19800e350c2e8917718361cbc44389d51c32125c8524e198ade49626a1c5d11c32350c0038e1b8f861f046f5d1770d0e15bc1878599102a417c0b680eb007a179c0d687450d85289e6f585cd08fa289a6f5c0070ade173429492471b7313744ea92031369350e0e98e190ade350c24490591d31350e003856f10de25b44544cf98d0e024426d8c8b0eba095c0db8e4c92db393c4b685989917136c50f4c67987a091a341c68310e9306e0f08f729297136c54445d1929617440034a319dae101c824494b800e252c51887c30ade1664556c0ef20bd2936602826f07a528c6003894b10ea001c2b785290b32101c82f4a2da1fa20dc41d90650ec20e445b34a278bc205b42cc443988721b32503c4d7183526ee50290d492db0fe4294905e84ff1534047917b04fe0504336494b811e074c00387c109b6252c4af8a890f26203c5f8896d111211f24b6c00703a61ce4454854d091247724afc06b0a1209fa4a5c4db000e1f0404887550eb2203c34a82570bce01a45134879880a021c436c5771bd512d634384b490d719c40b3c16702824822259c82d23a5091e34390a10eae2ff436141d38966091c00381d310da21ac7fc8e1a90db091c00381d310f2252c70d886d0542435c2e78ce29297001c435c8791915074e00381d3048e001c2e887e31c9e1f8c3f4886b0812101c6358a0709b6469c85b847d0bb91ede2038c6a8ea70bb43a9478d867629f23a9c4010f6e432a258c015002e26ea032c6470ade12c42cc8fed00ca1ee48fd45d1a14a15bc32390610b3114a632385288807100c69e80888aa747647f8452982e616621bbc69309ba0dda262c80f02421d4c53c44b3800e191c003840100c912c6323886e863715d451842478466001c0e9c8850f5618dc43740c1819e22c2003d1b90182001c86e8bae81b719e406d41a197e61854072cc13109d036e61c88b10d49001e0e98b0d000e48445d2400783a62edc0038bbd01b61314060873b0426091c5f98783167e15bc31991a501ca2d545b4838d0341091e262860f03a62edc0038bbd01b6030439d82130e72048c2a98853072a0e2c87681a116d1074e39f8233000e030439c84c501b6074c3af8bf302520b2424c86e70caa3dfc123881921aa0cf457e863301c9091e3cb89ff140a271c6f2837118ce30e486c8fe30fae27e40e584e9048d0b2684b8af8848f14447d34233a4d616c42d58b8283a71cfc0e98123098a030400387390ade0c3c119918309ae436c6e084b110224882119c0c1000e1ce426281d30466229c4254233824615bc18785530c6649742f0896d12be19b20e9c4c50c260c6c64080c1000e1cec60782c903a61ce4091856f061e036c30a80e10c1e12cc32285d10b9e19242af92851022294406180130b26091c11984b88967131430980c1000e1ce42b7860f01b61b9c3c6894b0a5212cc2ca494b9032252c19e8b011da62c124a5c94b166d187e1268a788637001c06d84c501821ce4091856f061e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2542b78903098a191432489bf0b4a23a407089f0937f192432282ed1dc203844df44c585da0254578856f120633e475384c51dcd26662d48b7c8343222c0d0490385e63ef22afc55f16de169457f455f8b4247ba1bfc56f0d0e3b543b991c917b20dfc2f385e510ce352227fc4bf097a13fc2af461f969a2e0c5b08b05166e0e3446744ad8b422de2054c61f01522294256890319ee41747c38c66920712b405488a50c3e33dc48144ad815222948d640a98c3e03ac322856f015244144cc852923da15bc05491050c3e03ac32289990a5227cc30f80a9220a15bc0758645133214a472884ad182a2ccc67a8b48982b02a430f80eb220a15bc32289990a5239da4ccc56f0d0e1dec72685ed250a0bbc60e40a98c3e15bc60a80a90a52240e0008eba81530d4c30f8c1501d618942b789d51046080c0548eb705ca266404a80ed007902a62568f4d1ca23ad46b68903174223ac0544d6d970e35b45a44eb5968a2d946b6c8310151240e4818eb50151240e9318b091676240c5a840a98dce15bc3cb867910b6288c4e48da901521b3423f831b0b3648841918d6c9d6b20c435b4c1581d619142b78f1b0d0e1dec7ae8e4d250a45dc17785cf0d86305413c8fb09c933cfc5da8b230e1a2dda6d1c3531c91113625e844d208d27563228649002a4062423c2ed07fa4152070c1210ade03b41fe80c30706053c070461f8ade211c1738eb719c2025430f90fa908f15bc75a89d50102211c6fe49d59d6a368c41a89d50d261a5487dd27b1c0e048465890f987fa0ffc6904db584f207ba4eacda31d6a20d42b789d5205a15bc936927a93ab20d42b784dd1b82435c4ea85e510ce0464129875d055236d47cac27d07ad368e75a8da31f2a1e2a52cc27914b1368e5788847834215bc40890f90242211c65883871b46131287cc6950d262942423c84721da135c81350e385da2bc41a980950d2a00f4554812101da0ffc6588cff065500f601e803f0655415e87192069ccf10cc216814b03290906120883a94c3136c8d385e491ff0c441c3461f877223fc30f8a6091ff303c079878111fd02060408b869b8315d426e8dc11cce48d48fc9056a1ef1e1c71a50e58d0e0b9c0ee90ea843b1df410e4f438d0e1dec7a181238d86048c35f50e38baa0e12870c2ed064d436e1a98e6c9dab1c947eb4df58fb237d420c41d390ee3b540e990ec9f2321dc0d0c1a110f1238615887d890f3238442546b3880a1aca201c40305ea04847c846b3823e374c326c08d0c9a21e4105c4dd0415100e3e1825308061a4c26e875c8c97192c04984db0f8230d48d391a90bce11f4359837d0eb1435e23e86b2a0a30bb41949051065d433642f885b07b21e5469e40958d260252040c081171d432e4168831178d42d63ef87630a9142c69188b62a157078c39786c11e0e254c23791cc9faf1a1c7eb50a986ae208a851c3591cd9391e1ac8e468f73101c3dc509d83e22f4284acb63119e2c1a62ec5a51dc10fe61fc8c5ca0f7004c00b907aa10b21dc82647b990fe1ee443849c38026005c00a89c2a0f700544fb4cf596ba0e3458d8f2119ea28e2831c38d05b2233c51c8af6a0b309d43fd50498a06157a819c3dd237540163b281cb1871393e78e90049adb393c74a45d78ef6175a358c0191ad91abe35886aea03319248d84ff18d263fc27a7c5631e9d403e17890aa9d930edc76443c991220f2421190f88a1720a42854921813a2482802c82d200923fe47f806e8b1704842c5500b905a44a2727c56f2425069e42b81a69adb0bc472746658cca43da518c6e914611abe34286ae9a43005c690441d90d210723f6c6eb1ad901ee17b807a83ef1a040fb46678cce1fb27fcc6ef24393fc640791d69fdf0bbc9414c95905e32527a7c82b1e9d3fb632390b09c0b0b64702416f902605ba201c7c3080509fe321827e9fcf0b649174a4f905a293a7f2c2e921f535ee3488d7a9fb31a2c8544ec985ca4062107c20f1d913b0634a8ec09d3318cc74c4d33869234ca7e0c63d22710f1e44a83c69f77215c8ca4d638892358a017c27d005d3e4e04c809b083107de3cd81f70d9d3e3e3cd82850d9d3de63cc8be2896b1dcc25a4f73815626aa7b0c88d10393d76343877b0d7a3a2677486be9ca339445a94845908a3a2450e4f458b3232bc2ca4e5196ce0f7c7284f3f9e7e1bec3798b249e7f2de437a8b189e6f226c4134f2583c6495a78dc6871bfd3c1e0ee900a9dff00048614eef8b4a2d32747c3df1d1d3bae0ee8c369dd34724741d2351d053b9e7dd89f09db70d347574ed3837a3e3a768c6890d793b3e5b58bc7177e2fc46d589f89d3315bc2cc859511024182747c39105b23a3a74bc88110391ffe3bc87fe95332e145998b8915322c6a3c5cba7173e2e843c58ba8810302045c24e8f866a0354300c60104c502e605c814301b93a0e5fe875a9d032d6c2d48afc9cef000485e4e5b96722c4c7178b2e9ca344645c44e4f81da018a256cb63169e2ce45d98b85173e2c1c1ef890281d715bc2cc80ed01d61654227804105de12b271bc88d19ed386e15c910c9c331cb40744deb8a7634ba6acc16b2191350e2038e70959b15bc56685dc99f327542b785dd102a2ba434a8c8b8b3e44d401e4c6798d247143db8c671f262eca634d2651781319e2318c1b81d22ce25f8cbbf0f2e2f1a544cbad0f2e) (q (ReplayFast.packedGroup 6 0x1872003c093000d031e19e82dd018d319e34287150d7930be29585370ce52a86168829705360e0254cc5631739281e1e1888f109927b630b8a1c92db0d4c74d806492bf0e8415c8f9f0825252e5aa8e05167d22fe3438c3d0d8607940ee90bf09f601ba3f9d0a50b462f2a3a7cb8f12da2eca31bd0cf1715024e049874e8b9b053c52644418ef22a843fb416783ca1afa049c4db0882024c31b856f02cd110626d87c1012618dc61a91a70b9a179c3e984408f63005c503474f812618dc3f9856f0f6203bc3a747b1924a024a359c5a716b5192e2d38b7c8c8f14ec7064513880221ca171c2e3162d12d63b38d8a8917248470643759cf20aa4437420ba3b22cb2049c6472176024c03287bb04163c0c1ba8065091612d2105c0930c8e01943d8820b1c0242ec28945d195322d22289c68d1cba0dd420484db1d3a257c4a544b580ca1a143898c2f03a630dc2f6824686fb478c289420b8126019432387bb1c21024e119809317162e9410584db1fda1224858420b846615bc85d86470ba1024e11990bb0c8e082c04984b50d65024e105823321761acc3e084db1962024c3258c35023204841be88bf13d9082e11990bb0c8e082a25ac7c1096a385a45fcd8518011d3e0098c6686db043c0ce836c84633c741188e4e8c272e0c5ae8b331d522c021bace5d0f761a34204903a8417184c635820b080a0dd477346138f82438c4374375823e374c1ba80870e9e22fa1bac61306e9438e26d8c35234e46a48d28843049a1d6286bc10f06d940b60f186c49dcf101443a4ed5840e453255cc7090e162c620cfc19f177a40b45d6419f9572067c59347039daa2ef45d6870316f13b567738ed516f5433e5bd8465175d42ee32387f2a16316845bd4ee78dfa3b9a852cba10de22e8a3f9c7c30fe541fe5058b4887ab10b421990ef077e09f40a583d4a0f717fc924465796360e3432b4f3f9e7e2ddc3848bb4a0c315ac40c505783fe0cba82ac40704120bbc197504795863eac55f502d8e0a2c9280cc7611679284e5d68b9f160e2c842ef8a1316c5400e5d88faf16513ef65d88d0d177137166e28d0a9f2307748014c7f98fe20620f3c1e7143a433a25dc73b009212ea359c6b318d53dae78e8ff521253cfe37886f716f13bfe16581df04793b9e3848b749dab1bfc5d74ebb977e1bf45d84e07977e2ca46c08b6a94ab0bcc52a4c2f8d1e381a3d8c7b1185d3ade16c910c9d6b0ccc57b4ead976a39247068b229d4f27246654ea58e02262274cc77f0d7d08163df820492971ef44a54e77840e0d4c8228e3086f70dec2278a90990b321453d4e678f7e1d72728cb831e422e22703c7c509221b72700c0650d1a2bc26e0c685091a01242264d4f9a9e00526dfc8291b7e216a6bbc5330a6e1b7214ec29d05321b7a6b6c663103934de14f82a30dbd34c65e08b2b1c5e2eca68bc24d0ef21d5a546c7bf151933e60358ea499eb136c3de8c348a5b14c42968d7a99e72a4467f8c310dbd162e0d0858a807f00fc02086e29957223c6554c67802e005494a4c1d971e2dfc2d48b108c2b3dac5b046138c2643b4607861517e6093482b437586ea204c15a878109ae4a044294375902a46941ba878310a52b361a98eac95231b8c82186dc86ff1ef4698437b8a6214b436e41d38dbe14d4371409588e643b2032c0951d320192075c353108d0256032846b00ca18cc07580950c6615bc2ca90c715d2179c44b8af108a63e042a88672812b019431980eb0ade074c04a856f0c6616541bf8a91090a0dec0204a918ade18cc2ca8acd15d22a4260ac64d161d2b5637a8d8094f3068453c82f301112a7637a8ff2917f0bd445f4a918c2221e444349f39052217c68b8e6a93e32e344dfcb7d0b522c3a48dc82919e509ae168826b04ea0e0247fcb4f16a22d645a9846316ad21e6343824d187a1d6a436c8291a3919365848b0b08c62c1a2e6c8871235140e8588b64812b0bb404a890324f6048443685e709b643e2201c06708290dee17a8ce084170234047820a83a722343078d7710f243b4281866a80cb15bc01e864701d6019485285990912418443b837b0806417a032c03d03a621fc032881c83a700f432380eb03a63e44325803d0c8e03ac7c8837b0ade100c2e6437b811e1aca0e9c03d0c8e03ac2b781d306fe100c1bd864d0b990dee2b78ce101260dec658432d953a48ea0dacb3b16862d0483f8b38807b02a4857803d01d619243228351036a0cb444c88ff058e0fcc73348ff91d2317483d432d9a420fcc5548e7124f6025434984dd1b82435c700806b00d21e4a0dac0a906a200f407586490c8a15bc78d8687102a17b417781b511fe45dc85d808907e6137418d8593065923fe30180a8865b0cb414f82a70eb90b1652f8aa315be30220dac0a906b639b201ec0a907d60bb41a890e1155215bc6fe81b5012a00f2070c2c5040608ea054c0e101522b542b791c10a51038607080a91dfe1ccc881437f8d1640b20d0ca91070d03860d080a90e62208c1a682ed0ade240c04a8f4514a203844ea41a1a1c60dfc0d044c5898a157c2d48b04898b157c5b9437f8ade0b9c40a834d0d6240740d7803d0d1249cc53a80b911fd06867a690e301520dfc0d0874d0ade240c1768095098a2e1c5298ad3152e2d745c28b0116362dbc599847913ee34dc19f85bb1c0e0f6413144c585da) (ReplayFast.packedGroup 6 0x40ac5b082b91dc30d345829023037a4072644c575191135fe12a8d7e9db31e8c1f2885c9da319fc79a441d910a423a1bac63d01262c0c2f485f5161e21ec7858375109e004c2958671083a448a152c2a517853b1e34784931c97165431d8e1d8b36456c2ca4a8d9c96387462184f50ae615c40438d7b151a339e89d8ce6951b15cc2b8880f0c7618fc54680129c9713d470e859b0b2a05d431d8e4b0026446c3df8fb89c970bac6124e3f90263b62421c68d0f76210c51e4e1d891a310e6218f8a993b1a3427e90ad19391e4e13d87929bc7189c5c14d6d96e6189c5bf4d4b97662e7c3138b929a430fbc1c04cd78f7e004a66ac3ef002533062bb8cb38aea021a64ec7450db9044e08985e498f717d45c74c778bd2221c520883698d71ddc2ab87f498bf43bc1f7843098bb081c38e8ad88f6b1ed43d98012988b04142cf44eb89d6383256cc68d18bd2b065e18dbf178929b65c98701163929765d887011651275e5c286fd171126b689c866a90873c643ae47ff9daa00fc10389a5186205cc195849322b1185e04986170eae1d5485c806d2159185e049877d0efe42b485c875c8a8f19443278012852b216c14a885e88af151c2f787d488ab330400943bb877632b430c83bd109d05560aa882086fb1a1c3bd884b0d7a09c628289d684db1f3c20c422f8812004a0f3c84f0c3239fa0b4c2f7071a0c140b4906308f106ae65989ac832f16a45a34155911a1dd467186170c32183c426842304ea09bc09387ad0f5e004c0aa875b09be115440a831d193905a684a8b8482ab22343ba8ce30c2e1864307884d084609d413781270f5a1ea43d781550ffe1cc4009880f0d2a1a4c229922d0d261a5404383951f8e378c7c081691fe1055644687e51039049e3ac8c050ff6115c2a884de816f049c0cb815481130d5c63d405f8772017c04481e7035602ec05b82e70d8e0d346248529062608bc63b41e785ce017c2b98ce081130b9c02f8573102a0224446868d20b906ae700805f0032022444682e70772297403680690c3a079a06ec34d0629017e17383b900be03cc1a6831501720e1c3a48255010e15c46fe408b8ae2021a02fc08905ce0ee44218e0114da0df40d5826d010e03740a8808b062a1a2440d805f0d79037604380dd00de0c5452e850510363b42044c2711c020222138c3b9109e29a417380191cfe022e034815114b902261dc884d109e142453482e714da09c4037837d02a206ac52e408781160224043801294d30ee462843fb91060fe465d801307f63872528c7611cbd27de3138fda938718f41ba49b782c61e8428e86d291d3202416d82dd11663ccc47187a30d9d21263bd86871fa511ee23d83ba8f631724273883689630b3c39a8e3e88f7304c85d411d849a108a020c2d919a900ee4c08a0f1ab500563928cd68027005400b801313ee007c01d87b1023a431c020411d802e004c00a801f14a215bc8e788e90ca6168443f8ce9138500ee01d8c5d11d100ee08e801f00760d4481e403b823a00ec020c9c30b523b8201dc0170026005400f8a510ade2b648e78fc1105e29a431e87cb0c4a417c725804100763b1c622903f0f92216c5128de508f6207439587371a4221246a58ac115a911ee40d8663097d047600b8013002a2944409905f1d8e0caa00fc4b1002e0054009905f1d8e31ac08e801f08f6204c8e7856f0c4a27dc56c85a311d23f04534882f22e631c223dc015235d047663584b1002a005c00980410076417c4db89f70b46169c47489c3023a392c8e787271faa2b643128fc108f60f44417806b14a2417c7638d6d18e2204c8b9c33106553f562ac84b89adb1e5473049b798d6005400b8013136e3f544e149b798d6005400b8013008200ec8b944b1802a005c009804100761b9c8bb903f096231ac37b86f122e912c68bb903f0dce005400b8013008200ec258801f0de6270c27f84bf1ada473a258c4b11386005400b801300821b9c01d84bf0ab245dc82f8c9b00ca194c2ce44b1a2ee40fc00b801500261bec37689b721b612c28bbc0131d8e005482f801700821b9c72586e2a2eb1ec44e19173897e15644fb85a311d14316034824d2189426e3bf909aa2db208441187331149457e5c785ff178d254e1728952a2b7164c0ba8a909fb30b941ab8bd119260834642403f934a124c10387170d0a074c76a900f007e0bbc6a98fd9155945463358673227305340c94ca5994a2062601c02f02a61a4c36185050892300c037513595ae024c57945198a32132a896ce0f17be3da2187c915061d44a63468de0a233189c8355109978e189c5cd4c8594f602dc6425101898a2e0a87ec7a90fed43ee38c88b4a1f32dac2fa8b5ca1c729045e38bf110b5363e1018d8ea0a7266c8298382a1bf20a4707883b09ce04bc86f50cf91162072576c76315d942ee4278783084507960f2806ea163081c6264a5585ea295281dc1c90e021d8448a425f9286265419a8b8f119e035440582d9061a2d640de8e01173a16945d49105165601240e48bb30e563d845e385f50b1a116c26086c11ada203c3458f44842b30e43ec8d9704be08547654fed93d62e6c5d385eb17190eee426884b0776108a7cfc941131e126c18682dd1e0722ac1cf88d28c030e843004ee78e42207a754c68d1c9f1c8473b42ad8826105415691989c2f118c5cb4d8b8a12))) (q (ReplayFast.packedGroup 6 0x140640e86e705ea15bc409880f0a0219ac337853b0aa214942958f812246213c1c18a41238a1b5c29391e50bea2c0c36dc5f514ae2a6c56b8b35173a3a3c5a54501903a0bd42b78813101e1b6c0c986730aa2140439e822d0c411b6e2f486e70c3205340a38153148219cc61783830a76154429285270daf3a045ae4527a38a47a450b8de50eaa1d7c7568c690faa38343cb8b2a898b125c293808f22a10bd62b783fb05ea1314321461598c61672309c64f2119131644088771fda0f64200874d0c2a492450d88c7098a184c5a4461590563d2c47645b78b4a2e02291c61516b9115e415845684a3022c1288fc685eb15cc2b882f50ca2193c2c7924c85eb204c43a82f51a4a0f363e087c300250bd617a88750f8215c424b904301de167217ac6db110208ee2af9100845b08b40aa86870ef608ec389806505ea16dc43b888f111a148c36b808b0ae215cc3c091c91ea628347f8875709be1f2403584fb011a0aa40928dd307991e062b8808b0ef6212460c90311a92360c7d845238ef61a1c57488490a461d5236bc5950b3605d436b90890ca50bd611d8687117e206c4f0808b1bfd08ee11682398d0e1dec35e8f831eba472402f8fd0845b1cb47b0822d0d1208e43bd8f830d7a11243c042398e5a0d644a9422d84721cb43438f83045a091c72282f51eb908e655a872d02aa0d4c722804b047608e414d8e71201e021a51ac2011899222e85e8b488e672dac7168b5d20f62d820aacc55111633dc51a8c2302aa444c86787190e663b0c88d8b48946b308c867873119da28d2611cc23072a43da611cc2311163d6486787330e62438c8898b7116fe20bc38c8ec302aa33b41e49132a1c7438c1e490f791163d62871d0cf0e623b0c2e99113219e1c6487b90e322e716a458150f78b522c22871d0cf0e66438c2d48af6a1c7433c3988155183a20bc87190f7227f16a457c50f78b52010457d8ced118716845824155a19e1c648898ec30e6615840aa852921ed0556889913f219e1cc48ad8ec322b21ccc89d880b100e1b9c19c81c902aa30ec63a88c282ab433c44587310abe05545c14c55911631526f1cde3170145c65ca8563170d456e5b8856316dd45665c98563170944ee89d8b1ca27f2c042b18b02a277158c58d511b970220cc88d513996862ecc5ac8b6d16562eec7768040a2672dd45988b4716322d6c0208b76a2372e145a48b1b170e2ccc0208b5ca227433c38c8064a1ef2cd42b18b32a1c72bf42d48b5ca1072d7c1ef8b4a8187030c0434fa78b522d6a781cb5905b22d0a54cca99171d09c6138884a9d871c94445837c9c531c7c2468be70a6e38726d6c8831b5935ce864806b029a420a69ac72721ed2ea6284802f175106260c48b1299770bb47148326873b03a458a427f9a6a09fc65d402b80560e74781830c8abb35cc205866d011e1572175c2e905d539fe2878fa69c3f1e546024d8b909e362c4264357911e0f0c7618a071cfe1e0c1ab4cbb8c82004a464c38b03cd190e65d904d1c3e004a2dbc6430b6d13fe39588c9091a3ed429584fe9dd700743458eea88e311c40374f1390963c4c4264dd98d0a376285dc08b1bf942ce2f485c694d3108c51b48bf94d21dec8598c51001a054c45f4791909a213c3c884229c8f1e440b344ab895645c22d6c6410b5936f605c8314956b223c65449238e1a0cfc15c839107be248c02e4a7981163782175c2e705d642fc2248086802b1a1c00a42d3885e10d414d82d286af05441ab8e47156916de343877b18a2212c0a9806f04f2300c2db47818d0e1d6c6de8a0c8c871e044258c2b0a0a21222d6c643002506de53c81a1036e16b285cc2070e3a38c4889913f20893fd67fa8418a12b1a1c35e86bf1d062834847cd630a621d5a833ce59028a374a831c82310421cc445246d9803a006412386d90d7d417e3d687af00253e7e19981c90dde19e44e3894111821aa41ce830909e21184402880b1f3d40fe0458d90a07b22344254bf597ea20da270c6e90f3213843eb4d318d2e1f2c6988b2b0a2a1c047064e4390ba246c51085f519422e5c7218b9288bf22bc22f88d4a05712dc5be502385ce0e1a7f8c80f1fa71d5c298875a9d3f1ef474f4fc7901e15c42b78fc18eae1d7427e84de9f1f0b9c1a68f8b862629d418a80b9070d3df62d48b82811715cc0454f5999d21312042c3a101093b2e1a78cc297db0ff47be4add811e0244205497b97da444a2f9c67908c2119c0148da90ac620bc684879713f2260c906885b034628844c684a70b8a02c428b897a85f3068c37486790be617dc10a88d719b2245c3548ecb05f60be210ac6e9200a1d9410a42f983463b2c17c8f8f03f127b685989ed03cd0bd617a8adc9e6b2de45be8b7508c62dda6decf3506a636f279ad10514693b8627d90ac9c831f0c2a34dbd9c8a1312678c6271b792ea61c19067028e01ba3a7c06517762db45ce8b1117662f0433c83a10bea3edc3748989142a097c3a7403180d633e401883828d63438c5dc46af9c5210ca0cac1490329107e109870d1b523cd4770835719e20b9435786b103e20cac193841f22660c4c18a81dd0d7249142b88851891e3902358c71306ae1ac43578ba117523d64369847f203a077435c8851010e15c422c831b0b2a13643294ee18e1a03c45b082b916c21c4c1098ee09e6b1c4c109870d01e2) (q (ReplayFast.packedGroup 6 0xccc15c895f0a2a1e6c45f893b0831096601e8b9d0ef629043af8b11178e2e3c2fa86cb16da20dc1d0818784be285206fc7971fe502de5af856316b902961fd85cf046600f461e877d0ef61dcc052855d01161cac05b840120cd02de2b980df0092204c2b08fed0c361d7c1e780b7011e34948249021221e13043ca845b04b2061c55292430bda285450d8995118e4174728858d01ea2be45858af7153a2bf20c3cba716d6061c58742598f023fb412c8bbf16822ee45948b6b16ae0ae437a838d1be909663c092430bda285c50d8de5118e417472882590b4a2c2c57b8ad515f9029632183fb0ef600f42e7861b046630f43438dfd102a3efc1e782f1010e0c74797881b01be02dc046840901de029218ec6b5088e208c18e859a8e9728540788d888bdb2a94921883c8b9f22044d68455a09a102422a458b811620522bbc1dd037513165948b1b213e2c721adc6f51c1a1f547c68b6c84670b941a6916f1045054e8b48b86807b470401e41138bda3efc043403d82a608cc7a8875f0ee61dec04980bf02a600f4262835b238a044c5ac8b8f16222cac5a1833901aa3812089d1e50b4a044a1adc77b02a6024c3b9803d1d360d6c62944c5969a2cdc5d38b0517060354702833113210dfe102837e8467054c119403d82a608cc049877302a6131401e8bbc898b024c3bd877302a602fc3bf875f00ca2e2c5e18bc516aa2edc5d2918d167e2c342b787970bfe03541cb8dbf1236252c31283d9066236e41bccaa9198e021a0a9c77f110e30f42b791a30c66054c2f084dd022f045c043421da19638b45ab41fd83ae07f20a9c6871a99044e2628af8817f38042bb8633012615dc61e877d0ebe162c05f8ba5178a2e2c6068829141e31bc17686250232217c86683d902264a240a98a60817f162c04985770c4a30f43af8687017e08744f99160843b04641c58d7f043a05dc1bc8a61002615bc66481b686f305dc1c58379034215521bcc5cf14aa0de43ae82a910cd02fe61e857702320f6405f821d87160e141c18a5504a6219a05fc21d0ef6024c2c589050ebe02fc50a8cdf0e963e5a05fc8391cd621048af80be8e971dcc3be85770c4a024c2c589050ebe1d2c8cd88291cd6283c637885b13b620642d190a493b70cdc4ed8f8c8e97189465888291cd6283c637885b0f2a1d2a658c09322c11d2e2d385a31f6a2dca2c5c77b174e3f2c5e1411382320bb45f680131afa0ffc0a983890e96044c8138cb28aef30f408c85771afe054c7114577987a04646448a550efe1dec8ea8d19010e00bc0a885770b15087661e81190efe1df4806821d1afe1d2c65885e7191215dc0434cb1987a04643be900d05ce06846be85559962004a10ec687043a155268cd1d5234e136c2f38147024201bc26680869a2b18cc2b785e11f0219ba1bfc37f002515fe4038803106e15fc352414d8a1210bc216814d04ee01ba421c68d143e210a4d3cbbf1056269c0498b9699e317bc6784d0f9a2a0c32679c563171131de68c830498c733cc0e98d77064a448262ac17719e5313638f87cd891a37046bc808b04e50d6e1ad88a483db1c841a981ec84e738a468141ed8f9a355413981ec985f0d4c74d4c238926343a1ddc88d077508e63898238982b168479a49ad910239e23a7c70d08ca1d3a4ccc33317d60e8481d8a148e9f1d84896455d806208ea0cbcb49032e2bea018c46b006114961c490d1070100c6018863b0c7e004c2c785730ae24934281c2a904a10bd62b785730116094489b8dd321a239620c9c50316d505ae57b85a9163100c617a808b101e00c4106816b0a4a064c74f8fc48a4b1c64045820d1026354c193859101de206c6bd8525041730bc29589ac83271c64045820d10262b740c9881b065616440778d7b0552004a0c9cd590a4905ae01881930f02022c10682f50ade15c44078c471ec235e40e986df148216443ca8d5307b233cc8a382a902d61b5c8e2820b16162c045818af915ee17d44af420b8f020f6436b91c51482157460e85d11a76082c1d08e4284172cf41058b1323e22ce22aed1c5186e42540de81db0ebe1df42ae85e918ee28544a1884f010a11145a441939026203c727403185ea15bc0c98897111a00c486d80810a0226640da80810a0229043a789d18b523cd2280cc15162100c62b782f51482392428089d115fa2c2c57c8b0916222c3c57b83a10f2e0ae471d875f006127462b782f50f0214044e88999171900c62b785730ae2022c409880f00612746724856f1482022c2b985711026203c4278c2317122d745c78b8713a22c6a611cfa70ade022c520884f1c9215cc2b888130ac2203c45f85f522d22e5c5ce8b1d13a31e5c7f9875f0063095460c87571fe22ba426f87c9055200c42ce48bf81aa39246ad8a15132a250c2c680850b52116c0de8b7716f22dfc58c87971e6a39bc7f9484f966616a459846db8ed20e8c6d94501a38a479436b85010db647a450a8a0f128631bc4248b43165a3e6c6ef48498742233c16c81968f03185457e8eb515f1185630a8339066a2c5a30acb2f067e2c4a293c9d10711140657c8b11098b03a457d41938ae220841a984c50c2a167407785010a4a05544108353103a15c4262859d01de185428085250e4a004c2b7808b1026203c0c9806903de3b341284193832643c433985570c4114968648d730325) (ReplayFast.packedGroup 6 0x490c6ad8b151b7e246c1208a1514361bd415c8ff307c220246d488c712621b6c3b388250d99241e0a081970e56327c86148ad96a6222e5a4888b15f51ede3928c468b9b0d4c8b6414195f617345a48b510b5216945a38b4d08d6050471b90c70f6d050657d8b49165a03542d285a9168e01942e68b591dba2d445a58b4f148e2b1c5458b45220a2c543778f9f13a6279c5108ff9099222b45a981410f2e0ae4717862f0fbe1d8c5fb48ad9692222e2d28b4d0b52431c5a345cd87f601945a58b49120e2d5c2fa88bf032e2d445a78b45111624ec410887f16a6419451686e9142e37946698b150b9a27d2445cb45120e065c5a7888b169a220467488ad069a2cb249dcb45165a43fc4564907969211548604905a0363382456cb5316ae22fc4cc8b15220a2d445ab8b53117e2fac50a89c9168e22b45a448c3920e2fa230fc1c30c3e126a421c843117f2d5c10e80931549210e421845516b1210e42183950f06108c22a8b591dba46445aa888d1a29219e31e8594908720c476e8fbb0c1e40f48c948418e26048c77486bc907b1bfc3b281c71df117363ca821301262d2c20686c7169e220443b8b4d16ae29445528a15133227245968ccb0a520d340de880f1ae217348db481b8e3e22d23dbc7b716ad07860f084228d6b1e8c35a480388d21fb460446c18f3e1ad61f0885c8d630cdc5e78ca317d5194616e80cf0611187e4018807101637da22ac87b08aa39e222fcd010d4e1a940e1845e8c3721dc43842ad867e0ab210ac0590429184e4148e4282d310340b4405d9c920172270c67909c117b680d92208b23022c622458f8666257a2bbcd3f0c3d15ce7bb89b48a771eec421452590623b62042c3350109140e3749004898b375452a448785d215da20ec5711d8d02a604980a886eb022c7a2437385da2fb2092c7bb1b3d0456243901a810f0454043411b8236021a076c0ed010d04860908086817702ec043401b8036049200cc019024901765918b0916ee2ed402e8b6483770b9400f81bb0ca2193c67f837283770b9400f81bb06ea0dce1948aa906e637fa1bac40919fd06ee0dd8325223d0c4e5808b031f6e2c3a123cb1d0bea2c6a105d0f916bd06ee2cc801f8116204c00f832b03620ca48c281bb187a3fc20ddc813003e0ca42b9832b0116415485391850ae2091c407806b03760c4c2628d2b186e11d487986c30fd2184a0ddc813003e0cac0458329230a10041fb85730ae2091c0d8820d029e0c5c1e7883504b23fc200fc08b0ae6204c04980ef003e100480f81b121a606ca00fc01f01162784262919101de15cc2c78571102606ec43a87c1243106ee045809307b20fdc2039185224a06ec5808af916122c0c57e8833071a0cdc27a841d04160dd45858b0f0de23292105c87b04163c2a0ddc4f50b56425c20e8b89170e2f2c5ae833705b22f4c1c6828f141203d44b4401f8116278426285910b1e03bc2b885731026203c0498b99161a2e2c59f850301aa2d5441982d9188613d468f8b69066a0e34183893f129a007c1ec8325230a0d9c2a6823f0376075c02484bf0d7212e200fc01f10e9140e0498401150a1492262ceaf0ab9115e56e8503081510ae39f8bb686b7075c11a82370e5e012a18ecbd310321be4592401f8f861f0400f42af8a9a122425b42598ef6087c7984233a2121ac210fd0db0149054e52a8ce082972cd40748b4a8283216c93791c681bf052c0a08d7e814b09643bd803d014a2904119877f187a1df43b9875f0d0e037c5df8bb916522fc48e286f51bfa054c70389e518de21741ec90670115054e1a883eb228243bc0a08cbb0855037e12c877b007a029452082330efa1dcc3af80df167a2cd459d8f9b16262ccc2fa909f1a3a1bd450b8a0f07b237946378ad50fb2216c59782ab0c4e0d4483783d481bf0964052803d0ef61dcc3af868701be1cac10f8153055e03a45928b0b172e0c7406a83390bea427c50a899512863abc2c6835108b62d9c1ad86c082a745c45ca8b2302a62c2484f80d5067228544ca89430b1a416c22d846b0d822d941adc1bd01090abe395803d187a04a43bd87730ebe1a1c074831d1d5e0cc41a882af0dea2c742628af7162e17d450a80d5074226544a1830d1da61632157c797009229041578eb307423fcc50a8a0f1c7638e455f8a3f15062c7457b899518de17d406a858d0992217427483e313950c762b085631bfa2d2a157c7970e562904757835115fa2d7c06a85f5213e1f5450a853b132a27ec260421f81be09643bd803d014a29043b9875f17122e1c58d87970dea3fcc3658b5c81bf09643bd803d014a2904119877f187a1df43b9875f1c92037c5c48b8723ca2e0458d8b6f0f2e3fcc22b8b5d17060d4444d819121de0b4a06fc7731c9209643bd803d014a2904119875f0d0e08ec06f821f0bea427c50a8a17141e36a46f28c6f161203a458582af162a15746fe42af8f2e3fcc7f187d9055e0c742358b64863b13240748d1d10b605941f4895d00fe00e4930421f972e2c745ca87971fe6087a06fc75f0ee61dec01e80a504b208ec5208e490b5211ac5bc8b771632037c5ad42f191862bfa12cc77b007a02941198c3d02521dcc3af86871686096454c8b8f173a2f1c2fa8b7f168629044dc8bc7106e286c4638a171bca2f045dd8b2b0dea2bcc55b865508d62db41ad83a11fe6)))) (q (q (ReplayFast.packedGroup 6 0x1941a683751b422f441ec82430c2506be0b78a0300162ee41a6837506ae0504024901d1b4229d40d78bd11f8a15342448de11f1e12e47f8850720190d5e1a68bb106be3b3c23f85950b3a03bc6d0845717a1002e693800a85d3118c3b091691c1d002e501810121521b9c38f806506ae2ecc040878b1fda0ba454c800b188a019420682f717ea2b7c5c98bab16422a8c52f91590f2e36fc42d838b1446288451291f3132a36a4650898d1bca031471284b50b8e17147b6858d21be10ec77a4bf580ca118c3b0917116462e545318ae3154e2fb670784e597ea283c4b585c70ec2383c5078c6f142a265442d885f052a1e740af8be312f202b42728461099502b6752858d01563402005ca6f16522ec45df8b9b17722fc411985630cf2288c5108a25139226546d489830be626346f290031f7a38942c685c70b8a3d9c0e3843f0a2e02b40054a998f16352c54c86272212118c5ca42e99022204c17482e71eee05bc242859b02ea3b143294bb39482380410e4a99972e189c5d14a038e563b6c3438a03146309cc2468d790115029639580a512fb1a1c4be4a038d0e1cac052806512fb1afc35e8a0d08e611bc0d5494d8d0e3e0c3bd8a0d0d7a423c3ad48c98d0e3e0c3bd8e830d7a358c239846f01222ff40d5436b86d62942274c1c906660e846ad88c318ee28543b682dd05b6250c6879000820304047a6447b8a52022c6d08c4917a203bc22b436b9d4e285212fcda11909070668a80648203040460e4187831e317a080c25f119222345f688c9112e2f040c38bb3111a2f1c3b0889b16da097c5dd8b2b0dde126432a8a730202302c4e38a1713ce34c4245410184be2eec0c388c9112e223444d847b16862adc5398af31656195424c8bb3178e2db45e081010ec21bbc33c897d0d4a070441c824387163e3a0e0cb2b17822db415c8bc70ec22eec3778af314e62adc50b8a1b1bca231c6a687e11a621e6c2748549130a261c46f88d502fa0e9420c833f1621040615c87610dde19e40a0821d0722282c8058a31142a285c5078799139237944a68ccb12fa1a943f081c109d215244c28987124e237c46a824307ba04041b548c9919233dc5a148c984be2eec0c3881d0e6211ac23d8bf700ca0bdc54c447b96562db41998bc117662f1c60487610742201450141878e56207412f888d11362f1c5b68065171e29045ce85f50e5622d45a18b110742061c6ad425f88f6097c629447b99f61c7c7b08bc708f6327c6048d551c5911ee40d8b4284bf1c7c12f88b51685097e44d8b6d0d1a1c7c7b08bc707422c4412f8b8f142a3edc4928b9c83571d5c3ad853109bd0106863881d0e561c7c0a085cf1dda010419881ab08f501065cb8bad167a33cc02041ab83561e5c4648d72835702dc0d54d7387be377c0748a291626231c79441ab96c62c5c597867903920b640d54a99953244e26acc38107fe0ff40094d559c022902654c89b195135365e08d8116d934ae4528c529a3b0f8c0bf914897bf2f7c7074bf197e22ee223dcb65176a441459182b91ec2223471b872b16761e045d581c903ce11ec1c5814124c63ada68cc7131e0134563468dfa99d31ea43ab4cd788c21aa260fcc1f034217842f2852f0025307e08f8c1e999303640028f729977374c69e8cf5023e335a659c82f0f3a18b463840dd85ca03723c7c06d0f1e40e2554caa915f131162d28b0a986f118c4cc8b2298132f1c5b68bb3178226645954bf7911a11ea5f6c0651481050e0a1801a97ab17ec46b4b7f8f363de25a7c2a923f52d363b08a0a80832d9c592804117692d2e2fa8cb6953b2c0c06a8b8094c3215c0da8b39167a1d845308553153a000444d8ef3109f213c57c4aa98b522cca54eca6110ae000459f8b3d16721d8442b81b51666427c542cb35104a169c5984a61942a337c59c8b3d16261c045308b3f23b62062530ca1b118e0d7c59e8b1314c211ac9218b2f0f023882530c857000128fe34780ec93f72dd458c8b5b11862cc24fac2ab0ff51b4631f904085271b4414986cc88070f8c20145458a8a20ea4f9c89d059e156484549db8bf639d24dcc5ad10dd26d62cd89ad901e2f54045495187e60fd4009442f85ca254205ec89d077e10bc2168191059a01ba00dc01b02da006200dc0bd02da006a0b1c1630f423e824b4d045064d257e56c84411e31222e31783e310bd22061d08fb68d6f18943394141a186257c5ab86b7117e22044459065106e28544a18141032e2bec38f8b491de6226c88288b5168a2cb4834808492bf05040cb90c312772234779488196922bec440893b111a3bba49dc881032e050438f837c9103065c0a0893b16b2430c4408ef292772bec5a4885712763bba4aec71f1b6e3bca49dc8bf16ae065c57d81410e3e2d2435b8eaf116a11ac1988b2d248647a45a280d5142a09044ca89431016163478b8084915b1c8473b890705de0b9402581ec82271a3408946b7969222b42f58b4b0d6e050434689258e3e15bc1394907822a3aa2456c141115a1c7c0cb48ad969a05047b0841d16ae17d45a58925028203b40778691041a452a412c48d24b505060a08b4900ca2d2c0cb872b104a17d42f58b57169a22341be482596922bec7778141032e1cac45a8907168a05040cb872b1d2e2d645a888ad0f2e210c57d8b49148e2b1c59680d5066a3abc7b08b5706a6) (q (ReplayFast.packedGroup 6 0x23c44978cc90b02033c4c780b707b2097455b8b9d06ee406c7188a49177509761f283e704ba435a05bc4b3149e02dc12e420b994220b41cb81ab01961f2c41d8df909e629c43b2894f12820b642de8fb70bf62ac45c78a53152e22ec46d88d711e224bc03d80d91c260c2c19e8cc881b332844168397107617ec6fc84f30eca253c16c854107f1032e0d58765129e2504650882d072e20d416c809301b237e441d84f30e66207c62b8c41060e2f7413388bb11b62404489892f04160a3405583dd021e3edc2e08a97131e032c34c867f0f8e10aa1eec07907ba197632e84b2851b20b41cb82d906d23f9c146865c903f20b41cb883b106a0cdc10547338356328441683971076024c55843f9848e263a13fc8890f7622b206cc0d907f2222413f43f981b222241fc47219f6e2a5a34dc8851f850f56216916707a9177e5578a6b17c9160e39490148a8317042b4819d1fcd036641a809301b1091e133912f019506ae0d5809f19420e5c1238b9d1f6e2e3a123c1ab194220d42e785828357027c2ef41239aee315206ccca10b0502de03c810e813f2504650839705b20bdc05b80650356027c06c8fa5173e1a146fc875f024606f4268830a81b306ac06c8ca1246e150444c8ca1035648dc2a080b700ca1a341234541906a28446e6424785b20e5c4a080b700ca027c65092370a820d7c6fc875f0f52091a04fc0d9016e019442b8ca106be37e43af809f246e2e2434687a911321c64123c95f0ead027e65083971bf21d7c032894105ee0d7c5c28d190e261a1435f81bd1c260cc404f88991d06479448391c88357036405b8065048e06ac5c28713193d06ae12380d91282328491b8b891d422c040d583391635091e06c80b700ca3284123923712820d4444d82d9072e207c2a0c7190e422c2c0958b24848f036444d80b700ca0d4404f82f71e6e1c643908c1a81b302dc03280d910ae25046508397106a0b6417b835f0e662d74123923716ce1c6444b882706620c1c06a8afc848f0194363894119420e5c1af8b631e921a146fc875f1a321afc0de8e831c2647241988eae816f03646508835016e082c6e640b7994216fc1a880b683570e5c16c830718820bdc53e8f3d08f102de65080b70a82226c1cb809f0d3648dc77d8ca1105a0e5c5c481ab14ce2aac2fa8247107d1a6e6508fb71709150644d894117020e5c16c8b03153a04ac1838b1d06623b9a05bc0d9128232841cb82d9016e15045c08b9316be16fc44d8b030256368c58e45bf906a160e7f68dcc8a8302dc06c8ca1105a0e5c17b835f0b062d745c2854110ae20d441d91e519523fb22c1cca1072e3eda05bcca1072e02dc5c38fb71729091e3b5876d0eca253c4a0882d072e0b64145849b0cf61a6c77a89ab1eaa424205bc0d9105a0e5c16c84630cf2263c05b81ab17022e5c1238ea12275091e4a089c703921bbc2c1830a835732842b18b891b9a158c4a0839705ee3a8423c82471c260ce458040d9929e328441682d91d660f7c742875f0966293c11f80d9035616fc4308b8700ca19e44b68b808b7f25041cb82d9119e16fc03288618d1a33a22dfcca1072e20d418941ab81b21f2c6508e85129e0f7c52781311d6613cc16c8df30eca25040d58c57026506ae06c8331066606ac7058b20835703641988c2081b33284742894f07be293c0988eb309e612cc16c8df30eca250441683970356009405588db11ae234c489892f11de23ec4308beb0b7e384c19a80d916961604087807904ba263a2dfc19d0b7e073a430cb89119e2c2a2dfce8502620f7c17b835f04264994787865d12c201e43cf8c6f021e16fc43041ab860e0c2c1998335004e067458588db17d606aa3b2c76515a526e649589aa92db17044c748ad87f226e242cc68702451d966508dcd128217d456b867d15d61d9406a8aba8ecb019403a807300e20144026804f072e0b64183830b0662264416281c9157e1d8e34688ac8cfb16ac55d40cb8d36032a277c4f109de20fa309c5fb1949139627285df812625b408044e5812646e21abc711000d0ba638e800680c3204c030808a848719f40d7c2df130106ae48981ce81cb039442540ad803a1a540d5400b8016280c05688a51de602043c5816f8b4a1402056c81b0caa002c5d98a03093204040328193010202b40b781af10b6288c5108a251b5232844c68de5048629bc5598aef16522ec45cd8bb914ba3ef415c8d810a0e1f7c3b187650a2215244c2898711be23542fb8103094d090e56484b505d22b7c5c98bab1642297c2ef91590bea1bd436d87df1cfe17120d7c08117e21e5c8b8916916462e545318ae3154e2eac3b084e505d105be0408101032601945cb8bbf0bea41ac0a0816f0f2a3e3c1db834d203a14a453a880f180905be5df810120d605041218dbe815b280c04081010016064c0328bb30c4a02b45558a6715ce2c945d68b0b172e2efc5da86ef13be19e419f862f0c5a17d40b784e30a0e237c46981af10b20d5a283cff90f460f8481244e38ed62f7c3b841af83060e942a240ad8c4a280c04081010016064c0328655176612640b781af0a0e45a45918b9514c62b8c5538bab0e0218bc316876105d2285450b8a0f132a37944b58d811c1a1e7c46f8be3130a152423384e31e9e45c4056450794060204080800b00ca1e5c2318b930bea0d5e0c9924b0282) (ReplayFast.packedGroup 6 0x8fe19c8aba8263013c028807100e601d40268131058a1b9c04d8aef047e2b6c91f8aeb0e321c7c5738acf0ec235bc4f38ca114a244d46068ad2847f059c11f91f715d508fe0b38331104208fc44d8ac306662b2a11fcd2704632b2c0cec33f1575059e027805100e201cc03a804d02620b14373809b013a059c57587190e3e2b9c567819d04622bbc3b081f30b9e00143f0882913d2279c0788ca11c4e20e40de838b1ae108c671b81f2833b084c0b38aeb0e3e2b3c38c8ae7009e0144038807300ea013409882c50dce1a3482380f113d2067457781f3037e026c04e8fe30fc21e543af8757207a082e137842283e72b6c2d08ad2838b1e547f141bf911a079a0cec09b013a03da0b3c19d140a32d40b3419d809e0144038807300ea0134098853d0589059e37381310426411c40b8a8c82631c4c5758715159e169c569412b9f5a0aea087cb11000a1fac5e241018d0e059a070c00306760d9206cc2e5202d032e71281f31a16147c24140b78d1a3d7a059c18f0cd2417c8c540799962177203bc24d070d008e01185fb0bf2236a011c83b106e0e943b588da800b307488281008007032c00181ab178a0014065800312820e5c16c8307162203545c74005867a2c42001cca1105a000c1098079158a0012001c0b3194220b41cb80771076250417b8edf004606fc001407981663284416839700ee20ec4a08213000a2f7419b8b5c800b328403b8df9105a0e5c41d84f30416099c0138765129e0b6445d82471202263c05b83e707be2a3c06c8079000a0db205bcca1105a0e5c41d820b129e12cc527819d01c102ce65081ab00ee37e44168397107613cc1058267004e02dc3b2894f05b22da41ef84b3149e067409888db13ba02cc4c780e18b8201e2059c2670edd01e61058ca11bf2099c4168397107613cc3b2802711b624bc45d8901129e0b644d580b3021e01e40af865c80ef02dc0d58077177a2aac585807b01b216ac095407780ee038465085be81c316f40708ca1105a0e5c03b883b038a17fc5ed41c5960204ae6508df9105a0e5c41d84f30416099c013876512820b6419e8e730b62182a070cca1035601dc5d28fa5171501de10580b703561d94416839705b201dc11f80e1161a32840de81c9175e250409583390be239cc0e28e63107e17e45cc877310b107160e48baf038a2abc32a8027037a32842b682310c1604cc41f42319da23dbc5db40e1835608fc03b8231106a0bdc1af8b27113a0d3c070423f80ee08c44a08ca1105a0e5c41a835f107606fc11f800397ba000a11fc89d05ee0cc40708188800720b416c87650416009c6508397107637e42798247131e099c46d892f0caa253c4a083070b02182c06c85c1000626aa0dfc20b194237e4133882d072e20ec2798027016e1d944a0823e80ef19541058027016e1d944a08ca1105a0e5c0df8df9107613cc1338077047f1e3419d8bdd026501de0d5807714fe2bdc06c82e9160503661058ca11bf2099c4168397107613cc013876501b22f5203bc20b194237e4133882d072e20ec27980270eca250416c833d0b5639cc185860b11ae01dc06c41bf8dce08c4105802703561d944a789c7105a0e5c16c8aaf161a0a345cc81bf164e1ca439a871d175e2dec5db81cb03863b4433c898f1ace15a477a89b8837f06ac105828d17321b9c3b28941194220b41cb82d903920ce45d78e730be21c9c388825d16f62edc27785f9008a20fc27684e7037e120431687a111ce25d425441bf8356082c146894105b20e5c0e48baf194220b45cc8765067239cc2f8825d0bf220fc3af81bd0d0e1b0c6b181c5004e2abc0df8711176e3b44459892b129e26ac08488af0e4e2dec02286e7113a318479985df09660a0414187a3047e004c1148759031e24743f28c6f0d6e2192146c35705d211dc5d7425d955e009c0e4856d175e1c447688bb6846322742a88231051a06ac047820b004e02dc3b28ca1105a0e5c6fc883b0ebe13cc133825d173217ec099905f03921fec1678b26851b1b9c28681ab194237e412e828c8617082c6508df904ce20b41cb883b09e61b9c01381ab0eca250416c833d1ce620643058a051f3a0dc41f381a71dfa0f94123920d15061c7479c428d841632846fc8267105a0e5c41d84f3004e1d944a0883505b20c4c19e85ab1ce6206454b8b811dfa3e7212ec75f1d3a001a118c551113a32846fc875f0f5a1fd2070c2cf12a210cc1ea818f13e6004c02580e08417250416c839706163284416883b0b0e25041cb8e1304160cf4580420b83562e2a05bcca10eca06ac1468a6b01961f2c5c58231124e23ec4168ac5178a082c1cb883b1bf2253c4a082d900f60f741858581019e02dc4c7825d06d10a361058ca101961f2c6fc8761105a29c41cb883b129e0ddc1fc8b8f00f60f740988fe7051a06747d1892a87bb009c6508df90ec220b41cb883b09e629c43b2894f05b222ec46d82471202244c497898f039e0a3405983dc87f30ddc0138ca11bf21d844168397107613cc5388765129e250416c8ac50462236c47d892712260a3405b83070676073c00283dd833a495205bcca1105a2b141cb883b1bf2253c16c8581019e263c087815f016d0dde650882d072e032c41d85e91bf213cc3af8a710eca253c4a082d905ee384c185833106760cf4012813b031222ec46d88d71202))) (q (ReplayFast.packedGroup 6 0x2b0c4b280c50dce22d2062c0f111ee2b0c04d80970132389c11481bd03e20b941a68c49062e038c06280fd157501ee0388073009e01d4026805100c23ce410982f706660e847c9896501e201ec16286ef208d01ee1d083331f26258c6508965128603c441a807100e6013c03a804d00a2018479c8015037a389c18286fb100a2b3c6ad90c700ca3fb2030c131022201848548a8c80c304c43468acb02a22bac1a0806115be01ec57387731ee206f411c870f016e2b3a03dc09b013a1c2c03d8a81037a281435f8de50f1101860a88aeb15960184577809b013a2bd43828a051bca059c07b8ae682cf026c565815115d60d0404b87050262097457a4151959601840888aef013601d4039807100a2013404e804f02a22b6c87d8ae70356059c16287610fc2279c6508b4d14a22b1c7008ad682cf0544088821302ce07cc5674167a1f6059a0d5c11121f62b9c10987010e1a2b7c5678167809213fa0a8c111026233ec5738d1b02a21c043868adf1db62b3a0a8c11119f62b9c565806115de099c7c9818507160e441ec8ac701ba02e4666411180c22bbc04d807500e601c4028804d013a013c0b38ae702220b143b087010fc201845778ac302ce2b9c027805100e201cc03a804d02220b140e487010ec204c4346809b012e27a44f380f1127a1d947d5822515962b1c19881f103a62544870411182a201845778ac302621a3404d809902220e2c0e28aeb03621afc0d5826f0ebe00f461e86df1e322b5c1d8882b159620e41998ff4838b059c5738ac302621a340e2411182ce2b9c56181310d1a04440d88aeb038b0cec3858a8103d628140f88de5038a1b7a0d8c16715ce05440308aef158604c4346809b013a06c435f87950f761d7c01e8a4115ae1f744f38ca117d2397c5658c9f15b507ae04d809706760f120d8c15102621a3435f803d193a1d72088c16715ce2b0c0308aef02621a34109809b013206ac36f811115960e84199841904ce1c2c3868aeb14062b3a0d5c15102621a3474841118d1a04c469b8151036206ac126902f03d61ef43a390430d8a046c088847083d71a3436e81eb187a021c0888491002507ae3628755088e13e409090ac835706c474c825682cf05440b38f6f15bd059e0b38ac300c22bbc0988ad903e206ac1188acb074207aa118c06115de04c456c81f10356247c3b28ac7196a28141f5902f035a2bac70083511132330c110ce8d003507ae65a896706663e4a0b3c16702a22b0c03a807300e20144026804f1ede0b14137813115b23c64098806115de0e2c56c81f1035632d4502891f194206b45758e0115ae3edc56941ad867614f20b3c7a91586018457781310d1a01d4039807100a201340278281058a06b40b381eb046206aa0f5c38b0136026448f8cb50eca259c5638e33180a0f641d88acb066610420d6c04f00a201c40398075009a04c414082c500c22bbc3f88ad91866113c0f88a5503562b1c001891e82cf013c028807100e601d4026813105020b143d48ac300c22bbc346816703e206ac48f8765158e0e1c61987571b0a046464e41ab8392026c04b823f0441059e0988ad882a32b0c346821300ea01cc0388051009a013c0de8a0d02ce0b140f581ef1b6a06b40d4827b02a233a4573415180c22bbc098868d013602743b0870102a22bac36f81d30f2a1efc3ed801313d2279c49e81ab159634845634167842628340de806115de2b0c098868d0136025c04c816715960e84199828115ce054420c8aeb12ca258c0788943035608841828ac703e20b5c36f81d30dc635646d2852685031dcc430416784262834561813102ce0a047eb8ae685032b0c1098a0d02ce06f40308aef02621a3404d809d02a22bac7978d191e5a06b43af86df03a61e543dd87bf000a004c3ee89e7194206ac7358ac7071634820b3c1bd0d762184573815115d61a34109875b140647220a8c33b00f71c2c0a88a8080c304c40b38adf06fa0184565888f00f62baa11cc81902a33194713407b878e48fa030c16715be1a34098877b0d7a3e0c206807b1c8e0bac11c8281077203cc28284230c3a05440308d9085033e0c11c877b0d7a3a0c46491c884733d0c3c2407b842604c40b38adf04720df4346877b0d7a3e0c561894d141a16f40498e9d0eae1d6c89a87a90f7e13e403d88a700262b1c3078639098a175c15a4239940608e20b3c13105022bac68d828115d60a34565816715ce1c0404d8099052e017c71b8ac715b6099c20b8f9307be0e2c15d913484cf04c4346809b012e25944b380f11bca099a15dc09b013a0aec3af87e113d203c471381bd1ae10aee02f8ac701320274429884d0bd221dc002862707be197c4d78184852f04c41468acb02ce2b9c38086970d1a084c04d809d1586411c48f8cb501e225044b389e914723e4c3f08fe3158e0e2c3af8795218a214c36e8755181e3b82146c39505072b4c56d85a515750a068fb816715ce1c04098868d0136025c40c8a051bca32d4133cfe3191a08a20b3c13104260554575870502ce224c56583410262026c04b881904bb281465a8229046307c456c41678d1a1ea43ba87570eaa1fdc3fa8441052e13dc1688c811b3504c61098167026209745758231072a38dc3c0425da3ee059a118c13102ce1a3412e8ac305ca20542b782310786281c4478d331b1605441e5425d82ce) (q (ReplayFast.packedGroup 6 0x2a1c55182e5152e029c5578835151e00dc0198a2b156e228445188290362041440c89ff140a264c6508cb506e22b249068677100e1dcc7268ce515362a0c2fa8fb7213e089c130838b026606f418c84f11b3104160c28a8705ca029c55786e70df22a0c0f1834b1e0e46f471f8db1040604120ebc0a7155e1bc4555888503d506160538aaf030a2adc0eb86f1155622140dd41d7830a2adc0498a9b014e2abc0eb8a8f066e20644ff8ca1152e2204559887b03d7168c54f41d7830a2adc44481ba830b029c5578185067a29fa0e9c0370072074a0a9c153153d074e3789276830b061454781b1038b2aac44e81bb82a22a7a0c2c857014e2abc19b8151153e06c45558891030906c60538aaf006e00e437887971dc62f4a0c2c039006e029c55783371a0a2a8c343840d156622841d0818513fe32840018a8b15e21c8454d4185807200dc0538aaf1a0a2a8c3b9868710321b9c37b86f91fae1afc5498a8303ae1564237808b222a03b43688d2d0025054e2d18a9682a32a5c05385a3155d029e01b803302a62a8c0c28ab7014e06c455584630dd2342455989d9111e22340738a8f153e45945418353152e39140a841b1814e06140a98aa302aa226444b8a8f006e00cc01c81b11a16276407391650b9a2a0a0d8c6e70dde440c54140a7830a054c551803700722a1c0d88aab1132225c5478a9f014e342c37686ef1526334c54140a7956e1b1c1b88a2503762a2c7ed89f70c4a2a6c05388b48377055455988290376022c2b790cd0c4e2a6a0ddc2e702aa2acc41486c71206205434980651536189c42f83d901da32e20d8c185156e054c551803708c61e5c6848ab306e2223c02f8a25151e377c545418582a62a8c01b8039012621dc2e7887f15362acc54f8aab0dd237145284167980a09545264153806e00cc86d8a8302ce2a1c0a98ab7012621dc2e7887f11062a6c5598a9f15562a3c41585ef0dea0ccc3a58d5a82a7059c86d8a830d8e00dc01c81b1156620a40a9889911362aac54f87970dea1b4c1b88a2510b6189c0c24153950e215c54186c7151e0ccc0d58aab0e4a311c0008141043e3f5c00a8a0d0d0e1d5c3ad87ad0892358c2b78152835700dc01980390f2e1bd40d541b182ce2a1c86d8a83006e00cc01c8155111e2aac54787970dea0ccc0d5c6d3185a36220b3d0db150600dc01c81671566055443b888f00be2aac55b8a8f15161e5c37a8dc71bbd059e0b38ab70b9e2a7c53f85af1db62a4a0cec5a1152d059e86d8a83006e00cc01c8167153e225c44d8aab151e1e5c37a86d313b2039c6c4833f14fd059e3638167030b019454d41679052189c45a803700721b9c3928aab0f2e37220a8c5a1152504c61ac809783c606ec8de400d83c60034362407595063f7c19c8a7e80e71c54342848d1a061b8c25b8d45035214ac0458e1c80e32a944198b9a80c32e5c0aa8b9880a329445ba404f85da3aa2026c09715d6018455f8353009a2b6c569804f0b422b3a027c09715d601847228abe809b054404b8aeb00e201cc0278075009a01440988f3900c22afc2e7888d112e2bcc5778ae71cda118c1624151812e2084575413180c22afc04b8aeb1d36018455f809706a62baa082c1050b3104464ff89fd194231bc7358d5d1d6103f62a887fd0cd503de2a8801281c721ec1388c66818b12246d8859503aa022a04ec53f2035026e397895281330bb4874406180c22bac04bc67d15a501ee172903680c3025c5678ad300c22bcc2e785a115b5018603d8aef02aa2b9c04c8acb00c2019456b807100e6013c03a804d00a23ce437a8797105e03147f18adf13ca31bc6ef885b158e189c1dd8ada813301ec6d38aee812f01ec57780e315e621dc0499135012e2b6c0388073009e01d4026805100c23ce40aa8ae70dea026c04c809d01ee1e5430d8e110c4a2b4c2f589b30ebe2134789806d18561d641b790b681ef01ec57780e315e621dc0388073009e01d4026805100c23ce40aa8ae70dea084c7f189e901e23e1c55d8cf707f6185482340e3842603145018ade818b01c4039804f00ea013402880611e7201ec577815515ce1e5c37a8fe313ca31bc4f48da901e2272410986971a1207c40628ac3208e03a44608333158e1d7c1d98aca818b017c5e88ac707b220c442e409780f62bbc04b8e371585025e03d8aef111a084c410806100ca173c57982f717ee0e54020407b818a2b0c03d8ae700e201cc0278075009a01440308f390dea026c04b80e301e20a0c2e78d2715e62b2c41487971fc62794637885d15760f6419f909d0451038e03d8ae700e201cc0278075009a01440308f390dea026c04c809d12ca26c44f487df0f2a1e5c57991350b9e0fec56d8acb0bde197c312887507b239ec55d40c5818a2b3c55d85a915a5031603d8ae7018a2b7c395807100e6013c03a804d00a2018479c86f501c606f407b89ef118e3abc198835115960e847c940f795ce026c04e8e630fc1038e03d8ae7018a2b7c39582f700e201cc0278075009a01440308f390dea084c04d809d01c603c44f487e10fbe1d7c3cb8af3012625f2071cd1b1c4d03160388073009e01d4026805100c23ce437a809b013a07243b08ccb126e1f8203dc07b23662b2a03dc19d00f62b0c0308213018a3e4c0c2838b07220f6456382e71ae22f440d4821101220a7c6ac40c580f6) (ReplayFast.packedGroup 6 0x61c5af8f4b172214fc2a08b9b0a162e4c1888b350a762c744cc8b970aca230c3af889705da160467c826b0b760f5c037824d1336049c056801b0f5e3faa1ebc541173600140c38b5f0a762c742858b931e962e4429f8311166a26645cb856511861dac3b690c716e2072452b812916060aec50a8e850b520a02135c2ed04ea09ac1eb814506e5061e2c0838b0a762c742858b9306222cd40e48541173600140c38b9714da1d8418783391605061e2c083b121de3d2c5c8889b0a76061c1f78421083631ac7608719058e084404c441b91361f9c41343ef8eee155c44d918b20be063c6e74187a1de1ddc1f783ed0836417c8c585510aae061c00945819e962e442c08565112e14ec58e850b17260c4459a81c90a822e6c29f8a5704422d7c863833307422dc4461875f0b7e0f641ff83fd20be004c2a887fb0556104c4b282bb160516fe17688971cb20e041c1824d04a62a842dd8211065e05b482f8cbf002516ee38c90fc8b030c4459a854117363d2c5c8853f0a762c742858b93172e26645af889b04430d4466183eb044240ba188c34d062115b63b082b91fed15a61c583b71c3e38ea188c50b0a763d2c5c88d2716be0b9c2a08b9b0a7e2c745c9856907160edc1888a7b0d2a095460287951042208c44b86e723e22e5a188c50b0a763d2c5c88569076e15045cd800517260c448088e3f24021a345ca8463172e225c410456985ce3e2a2b2c53b163a142c5c986ef19f62e522a0cf4b17ee2e4229fc00514822fdc76e453d8f3a097229dcb811606142c5c985a90b4a2dc45c887370b9e3d840028b9b182e30bc44b8e17172914ce4f08a788a4f078c75583be8a17142c5818b811406147e2d48b708a172e04285917316e1142e1a98eae82eb100443885370f721d4c0ba817120a1048e6eb81231cc913fe1738f1489f7375c73283f10d0614bc299853a89ef095c48b81f889df225c67b44e9a03603b403144e78d1a1ef43ae44c58d1a37f225bcc97026512ce3ca8ed48953207444b874c83cb07948c0422f880e08ba248c6c30bfa1b12240cd290f6a41cc00944778d2a1d6a238d00d034104f609e828088bf15ac6dd44498f362382220ccc10bb110ae7348b868823098410f43f9847e087a026cb2308c62c82011c04d00450f7602685de848f01341234133809a04ca019c04d006613a21eac033009a2dfa1e5c04d0066117a1e3c033009a256a1e2c04d0066200a10ac04d04290be6019804d05f10f0e0268aec80570134019802a877700cc0268f9e8767013401988e8875700cc0268cd886ff00cc0268600855b00cc02682ac86fb00cc02689ca86ef00cc0268e8e830300cc0c040c1809a00cc06040db809a00cc06d436d809a0eaa1b4c033009a28ba1b2c04d006618c21acc033009a142a1abc04d00661e92189c033009a3bd2131c04d0066098a185c033184d0bd6026803315a10bae019856885d300cc02688b0858b00cc3e842bb806601342dd42b58066159214bc0331a010a3602680330d310a0e02680331df90a06026860a84e300cc4574267806622ca130c03311550976019804d17c5095e019804d11c508fe026803311bd08f6019804d117908e6019804d11b101fe019804d00fd08c602688ba8453013446d405b809a016a113c04d11ad089602688d4843f013446941eb96462c842318b2483af306427d80ac83a71fec7d982d0838b1cd425b41bb8eba14bc7e041b18e461a341bf41aba0224912038c071117d06766ce81e8830b006c2cd4105809a00cc2fa856310521d845f640e78c7618fc009403380660412053c48d0e460d3c858897b1af228fa03ac34f0ffd00de2468723135a2f9a019c033154e00dc7798074806f00cc5538037152600e638f8c2f0f9900de01b819d153d00de0198aa70b9e225c446889b156e2aac5598a8f00722a0c01b871f00eb2a4c0c28a96807300cc6178aa6806f20a401b8aa3133222d4543403780662a9c3428713006e28c41a6855d00722a7c368841d1c96318c107901b0dbe44c4197403980662a9c53f87130d0a28c42d78a92806f00cc4c88aa6806704140538c11020a029c3638037007201d433b86791546087c01986d30f2a039c55b879719fa2aaa073c87110de42842a34075a41a27640738033035601d40828353020a029c41041ab820a2a1c0538cf6806700cc4ec41858b5229fa019c0e7020a029c01b8033103a2084392872d06622aac5418d8906a22a3a082c105155d054e1a18bd2820b29fc2d58a96814f029c5578185150e04140d58153154606ec44a888915662adc414879703a606c41b88331144a21741ec81c51506078c1728db1192507161a28a7e82a7029c55781530356041444a88891566118c55b41ab838a04120a8c1e324ae0d5439481e3059e08f41df87870d8a11cc02541058376054454180a7020a2acc0eb8a8f10f6224455b81ab155505460f58aa3030a2a1c0828ab3151e029c55781e324ae0ee45458151153e21ec4488ab715561e5c6d581d283e71a246ff41d7951e075c55741eb951e029c5578037007207aa082ca8f014e2abc01b8039020a07ae0eb8d04820b2a3c0538aaf020a075e1a18a7e820b2a5c0538aaf151e061454380370072041404981d71536206441585f5140a32941b88391241a1b4c54586770f2a445c6038de10c9e0bd2082c04d030a))))) (q (q (q (ReplayFast.packedGroup 6 0x250c3968ded001601442e78005028221247ee8af68623002c188431785e2049c2fa800b00a2173c0028c9f0aba311c41190db06620c5c5898b2f167a0ae43438dfd028247a492183df20250c5e0288c470b9e436c00280e91bda0502188d13f16610bc6119800b87ae002a026c0d5010a16340de845b1e55002e02890c700a2173c0268141000a002c88280e88017014441a85cf00160134002814114c230bc0da400b99a6002a026c051218e4414626883500a2097c70081270bea12642e78bb3000a19540da846b03263a1450a8943009a2c2c5d68b2503920212026ce85141e31bc50b8de5009a0ae461b858f17562a241f183e10dea2b54264823f0fbe1d9c3a1425f8b9e334c863800a83e700a4012858c826302e46bf407b90fe329a028c07b00a21b9402886d500f7014403d887f1eb101ee02883fb026220d40f9910500f60d3467b8529062e350c045407b80a2024c093807b04be2d9c5b18b65165e2c5c0e4836a84bf1e040288093024e01ec2ff825f142a286c4638c451eb60e842d28a1320762bda12fc82b1cbe20ec6ad90191d7907ce2af807a82630144098823b21b60292098c05102620d344f0801f02eb07cc274416f90fe05d4289405180a246cc41a807b02de0d342d085a520c62bfa0b7c07b1eb601ec2ff80050a46097c093862720d620d45d9816e84bf014403d80050bfe019470090fb0282000492584b3084105be31385630bfe3a141d08a15141e36fc4ca8c6f12d60a5444585c50b8e146c12e88fd12f202a42c6843b1bb5014603d8005106a05bc1a6805104be39148518c1484bf0d3441a800b116a1cf44f0808b1e3501460b7807b000a20d45d9900712ba097c68a8127062233dc02888a51b1a3f6212fc16f00f600143138d151b2905be03d883502de257412f416f82de283c637807b000a20d45d98065024e31143138dcb20b505be178816f00f620d42ff895d0aba0c443468dfd065a0502188c835082234aa0b7c07b106a08ec501816e85e301ec1a98e4504bf1694178423380ca1a141e740a9815604b408640519442328425685a100a101ee03d823b0152097c50188350466368a12fc23b220a097c11d807b0622029604980a4862308ec8a7807a846708cc452425f84763b6c03dc0a9174608ec4768835173e1d841f786e70e6e1c7c58f806517421e2c4f5844d069a01ec5b080dd057220dc6e18a150f2a27242948ccb101e06f46b88311076e15a4056901f053e084203dc34d05ca344c12f807a889b08ec1f7871f00ca2e7c5d089eb015220d4226878a87df02a45cf883507de01945d0878b13d622d4226c0a917461d8411d88ed166e126c50a8beb107e2d841cb844c89372cdc4e488c1220a2c7a226c27302810fbe054823b106a454c4ae40a984761cc46b2882322160fbc0548065124a123422643ef84761cc464d88351aca173458f8823069a2cdc2688b0522162d8440e812713d6158c4408a15132a250c2c6808508b606f40e48bfb0fde2e7a1e7ce01007a2102139cdad11060d442898099198614dc82742338d9608ea020c061008208cc446827313da2cc2139ce37155108ce1398061046605042e7800502aa38647b04233846609cc0308041079e174c0a085cf000a0e3416c82f707be2234410833107de0d4c23c8e1b16350fbe446882106620b641f7835302d10fbe44688210b9e00144a089631fba0d4c0b543cf80c201040aa8b0b16f216a45c4427397ee0182119c06100820e5436b404180c2369c71b8f610e6e2234410893b00ca173c0028bf7008101864f880610e6212a2030c9f1171a0fbc5d883cf178e2efc1398ba712ba2ee403282331532126c37480611fda288c594800b148a27242f98fae893744144f8427393e244144f88c4d13e20f3c0058b4107de2ec45228bbf14ba2ca45c6827300c2158c32a849917662f1c5378bb917e203a428f89c70936400c2818e2b08c209ac1dd846b16d5147e33c89d313ce28840b18ff910b6217431783c7047e38bc15c898521690bbe445829504b907b675482ef03d910863b18064831710840c5450b89b6004a27ec30b0d51108611c89088837152402d898a88231c4c30143ef971a26fc1ebc72b10460d4c5014273904a0192054c72b0ade02a43428272879f173c3a6431781260b9429483cf1ae20c5c188814f0802407c65c82110036374a1e7c529101e29d41e78bd110d21d743ab84fd0f250f3e0d482108623203c17280931ae20c5c0a79197149a0f4c80487c104de40843ad41458d1215c46f04143828a006a06ec38b072203740a084011a0e050c65c426b819e035c20841d3869e0454103913c82cf0cec0b341bf8f2a34320c3c2291271059e38281c918fd052e43b8642824f2c0c03085cf0b6e2e42056c69502cd01865c08061172e3d2c5c88b03218e147a030cb03015a14ec00287cb0296049c3e580611e962e4429d81bf0015049e28f8b8080c301847a5846b172101861c580ad024e02b4002908316be05047a58b910a762c742858b93102e018444682b916060cfc2098965128628e44f68b34824f0f3c5af8005173602b48418f4b172214fc29d8b1d0a162e4c2778b970ada0cfc58140ad9e962e4429f853b163a142c5c9854117360c4459a8581030e2d7c4cc8b97112e1594461875f015a0ffc1fe905f0026154482c81d2815b) (q (ReplayFast.packedGroup 6 0x20434385328153005402f8061081a00cc176800b00622e240278b1b069a3a1c15c8e01024e20ac612868d0822264471f8b8514ea1d842b44031881a2ccc0e080390062309200ac40d00be018403d8005009e002c58d8a531c02049c7f68de301ba2ccc1998e85141e286c637896b118e02a40a181bd08f22e2400a8b8481bb017c03d804f1d4643ec1a682ed116a33dc39287e90fc6018c22e8c8480f7017c030800b1c02013c2e782731fda2d7403d8b8901ca286c463814316660374728414380162d745c183a11e41039600581271056356c41d80dd166501ee200807b02dd00ce005889719f633dc0198b32811b0d44030800b00723abc6b2808080bf017c0278e01011a2534395822c811b12a401c88350082017c0aa804f1c0206ec0728dfd12061a4c1ba80ed0bda12240a1808d07fe046c8284143906a010400990850ca503960aa844d0116095422e8fc503ae050c07287c883771e0c60981ef095a203c045857104aa0aec72c8fc50cb60c94244859d087606ea256cc1317e60bb46fe89030d261d2404383868953017c2ae82ed184a12a2075c9030d2613a2027c0eb009e4414254c05f0aba37f4481869301da499c2f640eb86a60bb407590b900c2002c5eb80eb1ffe0d4c0b7916c81d7436c030800b01d6173c617808081d7018400590db170a2e243b08bd71c02049c41583531fda20dc50a8da901d62294773808081d7018400590db170a10045668b870cf21ba41a98401159a2e1c80f81f101d61b3c3ca8547222d126e01280270619039643b80e4892705045aa4465800a2f12182c75b0eae14c46ac4139839238240b3830502720f0a031c2e506563684031445d8d2a37a2041c2dd04cd008634682071d3e25440418021203603bc898914288b31b3c369867f090507a61d682e706320c541aa81e8889b022c12a8ff0887714dc513865288430ee4208c2e50d1a44a4045820d04aa3a7c6ac43ef837a077c5fc842312fd0f3e7e784f68777094c3438e3286f71fdc33187f886d70ff4073432d855205dc29b8012862f0fb466a43118ed60892180c2df0301006e6498ec900362fba178c67902c60f12171c6a7060220e2151c5ad1151050e17682a3054e0dcc1c08143065d049e0938b9905c62e02177c68104cd0b8e2d58b0285770bcc87542018116167a0d8c7150d0a1eec0d8914d0dba10141008616856f0c94822429f8e2a1a14246808b01de03b4237837b08b10a5e87a85ac852719e4685829309ed08c62fc823082471a34091426b88ce11844e383bb0a0609aa054c82f1ab634441d08c77088a0c3440582db0b8e17146df812d0a3602a214ac59705c508c641589a9142a1ec2110c6070449056e3e783d50826056c20c41f3874a49a20f6c76709d507060198040820b43b47d881e11f0503361a485570aa2254405e40a99d0a283c4b5882910be0f8c14a83a105de095c47e82eb0b8e02a412082dd021903262858758806700cc86d800b01921edc5c440c98016173c17b87cb14064794176803119c100ce2e7800b106a02047ff800b106a173c0408b8500ca2e0401985f90bf600145c38b5d0742294c41482f7163611e48638d390666141c4ef8b6f0462087c478805d1446250c15d902880bb222c264823e8067173c002800b170e01945c08b5d0742294c41482f7106a3a1450a8a0f139236a4637888b099200cc34b8081112e431c5b786ed001e2c6c23c833318ee11741d9403380162e1401983d716dd00ce0058b850b9e00145c382f709321edc5c48797249605042ae8dec8017002c346803303da0f3a028c2b70db500ce343800b80660144693803300160704093400b801601741108a15142e286c4ca8de5118e174c0058e81001607b401980510b9e00142b185f5065a401c69d81f3106a2ecc32a80cd15fe2de458c876105720cfc7178e0d12621e7c3ce80c908ce15244c28987047e08941f1909281930cfc15c85f50ac607cc2c68989019203d414b8417058a0412066c1ed019a16a458542218bea00cc0f6805100ba20d42e78bb31f6e28b41c58de11f1e3f9404540cd88ca17d42b181ed006620d402885cf176600143b086ff0b52427c4c48a3b0a02285450b8a0f200e27244ca8de518de2bdc2c68ebf0d82222c41e8e2f0a86145411f825d043e033414b405d80660d344c8800b03da0dac0058e8100ca049c019834d13c201746508b4b2176050202ec033069a20d400581ed214640740de89e105ca01442e78bb3000a247c510805d0f2e21746ef83d902822f4410882a7053e38ca0f6c05109de00ca0b5c0130c764542089c75720fa1fea019c00b05e2174c18881ed024e17d42b1811300a2225c007800b044228544ca894302d607240198aff010a11ac740403383e620d402885cf17661c1c2d480331ded088609385f5001601442e780051b9a3a147db81410716088474041ed862e044e005805107de07b42ae86331d2a124c08941ed85e2002c0f68d3b106a01442e78bb308222de45ba876108d627ea208c1270bea07b4178800b00a2173c00285d30b522be457b874f16150fbe17883cf801601442e78005065b20d419641ed8016012c17880510b9e001441a81ed065b2744326431780a233ec03242f1862e0bc4093800b00a2157423583110dae1c94005832d06d72c2c2d48b78865b220450d88c7142a) (ReplayFast.packedGroup 6 0xcba01cc80f0d2a1a4c08d804e806700cc02f804100020014093882b148200543dd8bb917861eac4d386f10d2e1e5423f803880bf00141768070806700cc0228005148200541e6805f02e2167202fc045000a01c45208015079a10146e98e4104010116002807114aa290400a83cd22d609548434033803a00cc2c54041800a290400a8071079a10141988010807331b47de4033800a204c52080151c82165200ac001002a0014093882b1786290431e919e802b0014520911700e1003e045859480170bb420083bb000221c41518874800f000473282a31cb90016049821d001e002c52a812104aa1a54002875d007238ca002c01501260874007811f000a002c52a8121105215bc019811900821d1403c4005801e024c10e800b0242295408f8119000e001405f8c190bb60102002c00f000e024c10e811f20be002c0908a55023215bc02087450bba44dc65d800480831a5431482c300de004c52c8ecc806700042328829178500560078033000d002e2728829001e001c00e800a800b000404991a1196220a4002400f81260054644800f105232c423240158126087452a8015036e0e0c1c38d7f049a330460f8555198205dc0b985e70c46030a01ec3730025005600a80339052139200ac093008200cc10e803d076a40341db84d7015a0052020c033012608741d790ef09ae30d400ac015088100f60198093043a29541b9803d19820104061814f20a63e541b783ff01910106049821d006603b401ecc351ba600e626d8fc48067024c10e8a550066136c3a88389169e0cb472a40338126087401985e70bc6330412a8477005e35fa019c093043a2954196838904a6275200bc3431621003e049821d09ba15d464485e5002a003c3e9401580022f0c443919e801f14dc349824d240e09f41c28dd10552005a003c093043a04642ea801502421a4c00780071cc21ce2003c093043a005409086930baa047c0038017055248d4284802f0565001e0008093043a0054090800f1786047c82f8ebb177e1e545d886930baa046440087bd0a6a2ee4003831b08b61414037920704ee09ec3af86a5138a302c4e38c3f140a279c36788190fb207c41988219046e2ca200ac0010baa024c10e811f02322f1c4008bc305e6095434a8c3508ee1e5482f875f0a1200bc01e8bbf00de4a245d88ebb04f618ac61881f119fe33d42958bb9000e34244e98da9138e27a435287d708b61284815400f823e04642ba84dd0d2602fc43c923500de1334009400b8126087409084dd000b2e340008093178e2f0c2d191a311d500060008499047611ac0074001801e00540a0803916de002c030804102aa42bc5bc812722b600cc0028d6d008a2cc402f8b770f2e000445c8ab50151017e00a8141007201145b7800b00820184019800f19560002022c00f00722dbc005808900c100e601983d7001e0d446d380391eea0184005808080670fec007c07b006600540a08045220a0004007800b0119003e02f800f170e00e42af400f801e1264022400f8d8e003c03d801516de44148f2814b00f62ccc5ae8b1b0666003c00a8061014a1742007c00f0e32019443f812280cb00140aa8061001600540a0807b00be2ccc5ae800312c63f34580400f82aa0184005807b00be00cc00a8141102e2ccc0328fed16ba32dc16c8127142a250c88c846510fe2c0419a8e93001e05a204fc093024d01ee02f855f013e01941a680e505ca00547228eaf00f611ea072c033002a05040308fed00162d741c88cb71436231c72288230e623942054c67916e9027e40d804480bf00540a0881700662d8404f8b3701e22c7c0548ba301ca2e8402f84650126049c4198045026a01844cc80a5173d04d607280f1013e00cc0548ba316c22c7c40b801502822cdc5d0805f02961192072c0f1013e00cc59b8b1f16c202a45d1801502821f1c0028fdd12ca250c2bb409f869a027a054c03302aa02a204fc09f132200cc0788b1f013e3abc5b980e5000a2d8400a8141174205bc5d18f5700be377c59b8a23083e22d204fc015028200cc5b080e5000a0f7c418809f01e22c7c19f8a5b173e050c5d086ef0a0e05bc5d18f570572377c5118a25145236a46f288c713f22b543ef8417026a0f0c288817f047d05be019815520c601120a1c033173e00540a08b6101ca00141ef809f01e22c7c19f81431a7e2cdc1c681c9221a0ae47828ba2828700cc04f881b1efa2dca072c0331706002c07240f180660d4c722910081d7000c51040e59896018206ec965144604d420b8ccf1116062a02fc05f1fb902a6030800b1705027e0198b04811b052c030407b869a312a022c23b006701040058033008a2ccc8038041001620d42e78fff21460202022c033185e0702019c041001600540a08b5d163600cc59985cf000a027c4b18fdd171233ec0e040338082002c58d801502822d741c885cf000a0f7c529882d106a0bdc12f8b6f16020cfc0228033171215b415c8f6b0e1a248c5c2841312ca258c4b380f1194237946c48cb703da066c0e882331226049c2fd8228806700cc020405f8f2e3c42027ca551b5e4802018c24d07020e144088a55240e3004227818480371a5415d401580f6017c030800b009e3804176801516ba0d441f5808d003615746fe8c2501d5005603d805f00c2002c176840d002a00cc018834d0152))) (q (ReplayFast.packedGroup 6 0x11cc50e41b18d1635020bac34d1b21054e6c98174824b0ee472b8cc501720c5418c834b14e9046e06485a500f1038e1e58373002500ce19c80788047041c1fc400b95722c943878b78800f08f47b18b3700161a3c0118ed7000e1d7c092844f09b23ee4009400784de0014225842700822cf403d8b130e164a444ff8ca1168208f42a98839088e2cb41c5800704a6196a011c7bb0479002e20f87cb00462ce40058033109e08f438b84270362081400340338016008c59c8f63166e08f443d884f03620a5c439400b80661d7c589842700f63b7c0118b39165e1f2c7b18b37047a027c54089ff1942046c59980e316822d2c3dd800b1659038e38a868501c5046e019875f00462ce43e58f63166e046c43d8791146e29a46a482790381046e03d8427165e2c4c76f8a811412231c019875f047a008c59c86850f963d8c59b809f16821eec0928757141a046c1fd84f90381046e3dd87cb0c82447c1ec91270016490a019c427162601ec76f8a811946008c59c8427165e2c4c15c807b0e163b7c7b18b37013e2a0401980051682046c41b40339412231c5028de510f61e441c58862804701ec2138b2f1ec62cdc11e86970dfa11040a98bcf13fe28146508de5196a112c5898e5b1c1a145411581c7004600cc521800512422d02011c515162612947868022889701ec7b18b37047a18f401b824a888f3d8c59b823d084e2cbc200822f165a1f148aa8a0b168111067b18b37047a1d8422040239ec62cdc11e86c7084e2cbc521809f10ae00cc3d38b410046278a115c07b084e2cbc5028de50dfa383415c8cb513fe32844e38f63166e08f452186a70d5a08ac40084a30066122c5a04441968200ce3dd887b22aa00cc732423d81423d9210cc48312de25cc13881f70479028622a807b084e08640508b3900822cf45a0807b013e0ccc08dc5f5166502860208441165a09bc5a08005014201ec2138b2f167a097c59d8a4300160f3410c8bd313fe2814650898d1bca19845998401013e158c2fa8fb7159212d41c5821f1a0e39644bb80ff0236171c2e484370a3111061378b4100f6109c597825f013e2ccc2fa82191be109be7b18455166d02867b18b370f2a1a1c050887b0ef629a4628826f0ead028603d8b3d1676054c5e989ff194202820a9c427043201ea050ca09118e2d040508625167a1e5403d8427165e21d41ec800b165a490c10c904b0aa5028634387951ec62cdc2138b3d1676027c31e8f0b000a2d040a989ff01422cca0a9c07b165e054c57c40a18bea158c050443b8d7a1b0c3978a0c885f166c2ce808b20aa151a213cd1f1ec9107e0208b3c8583158c6418fb6856f1c6c17282c106560c9c15b86850d1e31742b942c18d2208344b4426b8fb213b43ef40c581ce0314009412b86ea0fca014c02904d5015609582c080a7015402940cb8dde032a011c82b004501164058044856f0c8415b441180d221e2202c5bd0c4100662de801887f716f426f41278bca049a1f9c5dd024d0f762f08126824304840934117822e049a1ebc5d5024d046608c8126823f047c09343cb8c92049a1ddc639024d0ede31a8126875718cc09343878c22049a1c2c60f024d0e06306812686eb136c09343738c8a049a1b7c4cf024d0d7626e812686a7135c09343519982049a1a6c56f024d0cde41a800517d50cce41a800514010cb641a80051ab5085637485f280a7014c10a428d89360a32065c009019501164028044864b3c9c1e5405d905e0172191c3351a390ade19182b6863720bc44542f38d221b62161c02907550aee1f9907885671a4c42841d38e46074a04dc34b0135091e3479142804f009c12342a985da35620a6c349085d00be017814c83fb1a2c0fe42a58696254a102c68d040904063bf810085471a2c24342a18d2228d213ecf7f015909ee4eb808884ef497c23242739796022212fcbcd00f5092622384aa8313062407242338bc6049a116c219066e0cf457e421d8bce049a10ccb2f06862be2108c811217107be5a080a5066e2daa0f6c6890d1603b20ebc6f10d9d0746418885e833f0a6c19740018002067a0e0c001092106ee00084fa836f00041ee41a980020a920d3c0011581066e0008702830b0004621417980022a320bbc001129505c6000863682df000425d416d800242aa0b4c0010c0905560008248829700048d041458002464a0a1c0012319050600090f2826b00040d3412380020d72078c001114103960008b26819300045d240c3800229aa05fc00116d102b60008bbc8153000444f40a580022f0a049c001115102360008b7a811300045c5407b80022cfa03cc001161901c6000874080cb00045db406180022eba02fc0010e75013e0008bc8808b17142e4816120ed010634d8039800213d2019c0930d1a375c0bb85ad19fe0a8451e8e67089e3f0200ac68908961b0a002c001100200140938a4100e220ac5e180150f2a0f343e187bb0f5610145dc89a70de200e40198bb100820074176814516820114197832903e208441a786cf16d60dc44dd4045800a290400a80ef0799010600281271056290400a8071079a101401c8033176229540208dd307060114720808b10e605e46f780c3084e414a020c00500e229545208015079a05b408d8005148200543e08071024e20ac3dd83cd080a00e40198bb104b230646b186c30352) (q (ReplayFast.packedGroup 6 0xae41c68833051e3c7c4ff8a0501ae033c340867f1282253c6f2828d04e2128c1ea826a80b33b7c32a84cd02461bc43cb831d18e632cc50289fd1bca31bc53280e9168a2c541f0805d057225244c2805882472d440748b3a820b37fc04581d903823e42079c715083a406c091400d80a600a40c2872f001a1dec34384d700af3e0c0d881051d0612142448d8307f5014e01481850ef61a1c02980f30063015c5138031214237f422687c880630254256877b02d23ec472c84230c32022c01841698d0e43b41de84730f1e00646e941238e2a12346bc903e820b214c0f086be801b1cbc43e81e31e4a053c4228cad00190256343877b0e5e38d4082405984d6152202bc6870ef643143ab8423087602547d8405380521a1c3bd80f3030a1c546338f8308e611bc876810514aa28341824029830a126432a82a100ae030c05f8465015a02240308029034601943cb8679026201ec1b58123105e158c2498ddf144628944e48da913063794684805309420162098c0bf02130cd403c402980ae018404480ad08ca02fc06181850542126432a81a300ca1e5c33c8029099a124c6ef8a23144a27246d48de513f2342423f8053073e158c4c1805904260ae402f80491c7a1f7a02cc2e10ac61e5c6ef8a231b5234244fc8a29118e28946f28a21131a272417c8108805301840d180650cf2022405680c30542126432a835f097620bc2b1812300f600a44c18455130227a4511862d0c5e271449f86c11dca0162014c82f0cf21e5c32a82db0262147c01481c918f904c616e82db0ac620bc061865500f203540988d0913a60dc46d489c7132628944f4831b09921b0402c81b70bee0f42098c2dd05b6158c3cb8125144628845128a29139226546d4898d1bca231c28189f905f20a6c2c6828509ee18bc10a4125905e0c6c26486c109ed048e17681a30772049409181691b4a18ec69685950642022c098831480af0fbc02b827d030a133c1a08343045a0dac5888b010ac6068c58486790542126432a879702de133457d8ddf144628845128a29139236a44c1898d1bca231c675821882df068c25d882f024a048c1ec8da510ba288c4e4816e843327e468482e105f2014c084c29b043218bc08484a6853720bc31685170b89086617082df09ee0864158843f0836041c14d405780ae0fbe90d8b5c873f0d341d5859480af015c269436b869a0eac255859906ba3efc07641a383460e7c3df80e680af015c0c2827d054220644fe8c6f06d6377c8c78a94873f339c0d1436b8f2a1e5c20b81a38d1a0e7a0b7c12507de048c1fe805f00921f242a684be824704941b5816e80af134c25d8185054209f409190dd103227fc4e38ceb13fa31bc41786c119660c6c11f898504ae245c50283711bca126432a842110ba0f6409281a30ac6152c33c80571a11068e40c89ff138e33ac12b8971122e28141b8842b170e2ccc0eb89f9027212746c381a288431e5c20bc54b14ed0f46230858c82df0bb409283ff07fa004c696854d09120c8429c80c507a205ba02bc05900ae263a091c4bb105e0614150881913fa31bc346842105da0e7c3ca903502450e7e2468d7b1f72022c0738be68543013c150800086fb105c5ff841480b308fc1e1805906f90a161588285073e106a1f7c3b907de495a08ac68d0e46081c08a896889430cfc03c40578346015c252441b84d6106a1e1c25d047e08941e184671c05068e0d181f882732f3c4ff8941138e08fc09c84f71b2e12847e744db869a2f9a150c48d05421c8c20e80ed13690df64c2837c823b233c03c40f385ce0ee4079811d06090c9e176832683b3022c42984230c32076429044d7869a12ac1ae890482471efc3de83290026048c0778be0824b0bb409244d18776004a20dc41b0fbd133e1a18b06899b20c4421437d878615241be87e0895b1a1c3bd844b070a12b423d835321d912ee1d58385069a12ac1ee8353023243b487344ad870a214a193d03f007e083419344ab87560e14254c34d07e512962a48948864f048c193420986a20822041c2db0105128e419810920650f6e1ed8946837f11fc0df44a1873e0f0a04ecfbf013a2052090c121023e417a24bc52d09cd0a6e402880b0b9105ce17281d503fe331c195823502e60a6c2054491905e189c63840df8aa2007452a8ec1186a095406f83b10a5e268433844878e5240b221ac38106320efc1668779016610d211bc235046e1cd4025448386a61d6a090c11909023b04090448186ba1a4c3aa4441869a11021ebc24d240e0c5c1eb89c085d70dd418b421b85d6086c133447ba46a3064009835107760fca225c3750822306422544778f3e14f2235c7551a2e0d4c03744558cf21e5c78442e3938e328417144518d0a34a2227c06f02320f72225c31906a2111e1ba83b707e511061a983f288631bd437880e4884f0bdc19d818883df00140528bb9177e07bc66e42019aa60802194d225155a0ca2127c1e3069646f20d8c72f0362022c2cd81ed1ca603b2117c22f220d082609083dc83fb1b44891866e835f204c045824f041207f47384181835e0602180ca15141e0c044c1441f80da01a420242a38b3a114424b41fd854607f409143cb8d0a1c44240431987020e1c03742a792a210c214bc2c7054e1fea137c89d07764202115c551076e19c2102c5591bb9071e055858c8383) (ReplayFast.packedGroup 6 0xcc072403b913a00ac198816a805f003400280a511a21aaa015c041030a02dc02d806100ca19e4044807b005600bc37780e5007627cc021875f0af61a840b4403b801a001403d80a5017e055401d8307048224fc2bc8980807700142c3857d0075010e02d80b700ca018437780e50cf2022403d89f30ebe01e406a8043037a00f616784b1113a0d3c08d803d046d010e1848c750d5500f610181ff2086039c0459098805f0034002802b0ab2016c23280b700c2019433c808900f60294017845b0af616242c2898f1302274c507893f1d0a0c2405f81c901ca12c40df81c4805f0034002802b00b602dc0308065011201ec052807901aa131c072802f02aa057c120402f800a19e44f984b10ebe1e544858cef0ac611fc1cf402b801a001405b805b00ca022403d8061014a030c16b82d905ba124c01e86e70dde0394021846108ce162434e86a1005e02fc0aa88391a2200aa021c05b016e0194030803d0dde0394373807b05b2124c40582d700860034002808900f6029403c80d5005e055441c8a15132a07f2017c89d07d627cc25882cf069e3544017811b01fa410a021c0650dde03943af869f13e602fc006880b0112029403c815f01aa021463c858c807b01ec07b8005001a0194232803d018602242308083126a16142c482dd014a1f2c03c80d10392072c17d82e9008620fc05f8a1b0306231c15e40d185ba0b6c61c89cf190e0c3406883a70585010e16e81c905d203940948d8513e500f600682db05ba030c044846104c2232c04189350b0a162422d82d909260b5c2ac8499014a1f2c3af876d0d460b0c1d4830d128a250c65a8371142a3a1405f89f301ca3fe46ba82bf0086011c11184b901f607c446e9145091203fc01e40f7801a01ec40580650cf2022405281e701ee1a944e688c503fb057c2c640f780f60224032867903ce1194006880b011202940af858d132e26546058a150d523a1407b80be83cf001400680a50b0e0bfc17e90011f0903de3af81bd039203dc07241e18ef20c620ecc60709c5070600283a90c12035c120415f8bd217d40d64159800a1e8c55e405b830a05645c280b7170e10ac59980e900b601045c7405b801a00142ac84990dd62e345298655103227fc50289fd14123284001846906e231bc46386591692058c0af8561101604ec02d83c51346055c17685b51bfa0c8c481869316ba03b444e816f07d634b41978ba9052e004a0afc00d000a1bac5c6881913fa31bc502837102c627fc0018b49038200340028b8d0fda294c650865908d226344ed821f078a01743178b5d02be217a0e0c34d073e04b44818cae82bf22740b7815f216504ee00283a9194a04ec147415980820562090c1191b0a04820acc1591fd106b61a683ab0ab23f8433683dd113a3e020acc15903090636006864a8227003433c8a6f165229140894159a3fa02dc10b818902b21bac2a54159800a15640ac8331045a02ec19e889d13e60b3c2588b090ebe1e5433c82e314423ac442d83d90c4a10b40178c9082b3001440c89ff140a27f466f89c71942187c1b88c6f19d6196456281590b562c2457b867902c611a43f68ef106d2246457e81f91ad212c20c4c00d072505be2ac8fe10cea199c07340f7913a0b3c1a7811b046e417c10180f72315044644e89f3059e12c43af8d850f2a417c0c6811082d70b3c258811b20bd05a60028981138a24fc47c86aa82b3001438281c9035a27fc4e38ca11282187c32c8ac51e82194410f82c309f904b61d5834d0b3102de05b818482470eac26d411f859e1c746ab4005801a001208dc18f07ea10ca082c951065103ce34383d706ea1042074cb01067a2cca06ec34d01c60372006c00d0071037609583dd023e004a05dd1db0311025e150819a801b0e54006405989f20fea02bced105de263a006c039001a21ec883822f138610240c2854d02d5005643e81e3002a02ea029c34b012d00c608d8088801b00e40068891006202fc23280890eea01641e4806100f603a4032867900a6124c26682d9071a03742b1880d190e0472018c4d3001a00c42d5805715f903761c2834d075607f442a4057801a00c407985ab00b20f2402b822d10322c243758b0680af003401885a701e6014c02b84cd0b560f243ba88910f9627fc4fe8a0919be25044a78c6f118e0c6c05786b50992097449480dd231e0f7c082411399ae0eca06ec4cd0caa2cb45988a6507be08b42ac879513ea0372082c2d9071a096c6b040afa4c62d4459d835710ba0a246a3403180b20f245ae8b33045a2e140188b8708561bac40c89ff13fa28244a0894f18de231c67684cd16920f7c16c838d1ac20a2c7ed91bb1f5202ba018c059170a0f245998b5d0062317432b8b4880b31dd44488058815f0d9c18381c3015e170c0968158812b0d042b3405990960e141e48775112233b43438c51109602546c18059084503ce00680e98eea1ea43468757012b2244671820b03cd016613c8fd30eb6300c1fd405791220e14671405399da0032018c68d0f521dd44488ffd1a2e108c42a90ed0aae31ac38e81128053047c1dd83dc801b0614014800d01e61dec343810500a600c40a140538ef61a1c08284d70e5e025402b400d8052061424c883500a6003407982590d0e135c08291e51dbe31a42b1805914e62db45dd8b2b16b23c0c5a190d50de2)))) (q (q (ReplayFast.packedGroup 6 0x167c077895501d902ce3b982a90d0e22741a682bf102a17a418c901b24a60b34240838b01661eb415342c38e520af2160c00100721dcc15482c1031a04e2160c00100721dcc15482bd0dce20644ff8003032d0afe39487730d0e0d341d5844707e60f748e486c3141a1d5c3d787e510d50af63b986871d123f5a154c89d07563f8410282cd06310916877806f048a0aa2053c773014d0ad609c800316910ac62d1813883a318bc0e840af85da3b2c15d8aac800b001405742a1800a0c020c0c0050301086e002821a801b003420f4297800a276a147c00505810a3600684048517003447f4289800a117a121c00504850a1e0028dba80ab001402a4285800a31ca141c005091509ee002854482c700140b14279800a141a135c0050d6909960068bf084c30014360425b801a14020c9c00d032506a600681a88483001483841a7801a069a11bc00d1e6908be00289b6844700146524221801a43e210cc0050969085e0028240842b00348e14081801a0202108c00d0f150576006815c841b00143ea420b800a28b20fec00515c107e60028ac483df003449641e7801a11f20a5c00d0295074e0028c708397003490741c9801a465a0e1c005159106fe0028988837700147f941b5800a29c20d1c005094d06860028be8833700146674187800a260a0bec00519a105de002885a82d7001442e40f1801a03c20b4c0050b8902a600680a8814b00340524167801a2daa0b2c00d1681024e006809282b300345874139801a2e32094c00d177d04960068bb8823f00345d34113801a2f1a081c00d16f903fe00683d281fb001441b40fb800a20e207ac00d1651036e0068b5681a31db418840cf86fe03d48a4407f82420e0c0d0831701c60dd410e4067800a1bac40c89fd18de28141b8815913fe11a433c89c71942030450488c700fe019c1f18ae1030e0df203fc0050dd619e40b1815901ee01fc1d289391a463292060c0050eda20e413286a681570014375881913fa31bc502837113fe02ac1cd8612815700146508c5b0dd619e40b18469078a0a0c75c40a7913a417c3fa87f70aa2001a04cc005103227f4637805d043e0e943094097800a2b9202dc00d13e100ee00287670bf236ea016c89d2452039a015c03b00b5001e163801280030034015800700c201ec05680010296013c016800d000a0cc40528089013e17d403080650cf21d844c4883702e228544e488c101ca04c41fb8cc706f200e4045848510cd00b6056800d000a0294044809f0bea019433c876100f6262441b8461142a285c50d89c91b52379466581c30182008405f815508923d1c16e84e101b606dc0be8103027d008668f8038800300e40168331005600840008115033500860168007012e008444481ba8043008404bc007026201ea010c0070056025c0108331028602641768c25041a0d4204bc00d000e018403d8089005602b42328097142a26544e480a50ec2158c2fa8043014e02340b88ef906061632021c04300f5025e00680aa805b1f1c0158097001a001c2328061014a00ac0568761011201ec06180d112c6279c510802d017e055419b830f142a070c0e589c9132a033c00286c101d203ea067c2b5019e182406b81c10b1a0b742308270819f088406740e9800a100a067c225064a119c067858c805b0034003806100f6022401580ad01fe28540528761005a03a408f402d801a00142b1802d014a01ec3b080fd1286272445b8112805b0034052876100f60ea406b903b02ee00b40724113801a02943b0807b02260394016811f82ee035403c411383923da432882c281ff003423280ab814a1d8484f80aa81fb0e9c0e5891481f7001412e847719a2379a074c00d014a00b407d80e5071640ea055c00d000a02943b09237015620e2068c00d000a001c2328061014a00ac0568761011201ec65080031072427c055c0ab0925015e002856300ad02ae1c580fa800f00e400680050056001c5998b85171a2e243588b5d0156347c04040ab800e2e140158b8904f603a40068005171a2ccc3588b5d0ec2294c32a8333179e27fc50289fd138e32844c68003196a31bc32c883916920ea45eb827f163611e45c78f411c120a1c1408225043e201c404867b061632cc12e897702ce132c055862f0b95001e0038fe8816f1a044a481f8800f00ac05b865501fa013c068809f000e08b440c89ff194206242fa888106662d9a068c005001a013c0da822d103227fc50289fd19be271c1b88c6f19d6034407f86b103262db207fc005194219645b38bc1176a11a433c816306d103460068005009e06d4116881913fe271c67589fd18de28141b8861f17e22efc5e38bb901a207bc8b1885d0cf21ad40b183e306ca04e40928213022503f601580b701fa03fc08f86fd04f9047e002800d045a20642d389ff1942047c358833316b643e4091411f96ce2334440812281ff00340d1864a81fb02dc116800d168200ac59e83330bea2a1207dc4c506a2396412a84971f8902de68f802b016e03ea03ec00500fa3eb420d40fb801a16ac28040f7800a0bc2068c00d000a013c40c89ff138e33ac4fe8c6f140a0dc44a08bf1177e2f1c5dc885d1f7a216c281815902ca14741e18f7b078d02de0d1818480770d3c01d405b8096047a01dc21103a500ae01c81850056016c03d81310056016c03d803b0087) (q (ReplayFast.packedGroup 6 0x11bc6b540d5869a0eac18c8441089d02ee007808908ca001405680650f2e01ec05281430926000c510817702d60d3c31283d900f20de466380d5011602ec2f485f501e70d741f940e187b221b205dc2d9072e085a007c0bb007209fc00740bb817602ca063c3e703a102ee06380bb001e01d400040c78592003c00080cf00ea001407085ab171e479458d83eb0e16031a070c07515ee2c4438580e115f60fac063c0c70309033e0028f7e818f3ed406387950c4a074a063c48d0e2a35e414f8200814732cc01d83f8801f003c0594055819e1652007c00f00aa2cec19e8b08801f003c1644097819e0e7a007c055012e109c02a83eb066200e40578d6b198e18ec007409780aa00e404b833d1a3e2c4204bc09700aa0cf419d842702ca0cc43cb86f115f6000c4e98a2102ee3ac429284c90c4a18bc1ec8cc70116165423f80a2812f025c02a40a38da61b340d284f6812f109c01c839f019e061202ac055059101f6176811906320e045d480f280ab1cfc02a80390002347c1af869702ca195420686f117a627fc65081b5012e028c14b803b09a62f4c4fe8c6f140a0dc465a8de513fe25043788797050a13240e9862f078e07dc14881d7101219fc62b821f12ae01f40638af681470154051800082330eac1a683dd0232037422084470489028e1a68dec814306d410c81f90449025e1f582ed069e35ac15d80af198e039c007c48f001d0156000805502ca2cec01c80a116861a1c002825f1f36074c40c8a051bca290c59682f5050a0f941f38655069a0d9428680a30ebe4a141ae923280ab059401c8055031e27fc50289fd194225040018de5196a0dc463781b518b22d4458a817b052e1bc401d822512b21954206819700fb1bc43cb828503a618bc1f4809703ea01f421e849f0da505ee000800507560d340bd418f95022f4c591417b813e1a1c40a817b203501560c7816500721cfc3788bd3007627fc6508003052e01540cbcd1f16b101565e989ff1282316465081b5044a24cc4fe8c6f140a0dc46f280030de2084c0008697081a1e5c142805503a60f643ef8afb1ad60b1421b81f7018d063e39f803907560d3404f800102ca00145e989ff00062d6414283d90d0e35ac0bdc35d07e6087418c83871ff6289c50f40298052111c0094165800a09f2063c229044e244c0e780c704cd04d6158811e807b0a140944033a3b600cc03d4005800a00e401e807b026201ec002833100f20ce40728197000100f60028039045a02ec00081850ab227cc067803d0d760712087c1ff06b5033e242848912a235aa002c041000900966508fb7004902d62f78b82806f12147454025856a2cca002c001000a1c4401c80250c7e00dc0c2409d87fe004201bc559091a00dc16a402580021c4422886850f6a004c5488d4f1f6a308c7cc829d00021c4434280250f0e11d4797402580021c443fc82491bb1001604e803900020014343877317b2039c05a802517b2417c009845d0eaa113457484d9191502d634387730e4e3f5c69a8dfd08de022c22683fb183100d617686d101de0ffc82b808a800b00e432a800500f61194032849302ca04d2002c10f016646440b2809d0072000434b87cb248600145218b3b165e0f7c01a8b310dee20646f889ff141207f42fc8ca1118e12dc2a9403587be00042ac8727166617d47db924b14361e544638773191e104a002d19102ca033c0ab809d00720014012c08f0c7e1b4407782a2800b490c32a87cb093202d401280031442258c0028b64804b000c51082d90a4a132411c899f0b6a17d47db8217142a2864012803482cb033c01c81850247063c44e8559189d033e0678123092504d60c480888247000401c807b030a019423286550e4e02240538188819f061405981230bd20b240009191088a06f40fd403580062884292803504ad02d62d580ce806b267447a839705b200d42da80b5051e1a0410d4123830a00e40008559013a04d40bd8b4302ca2cb45998b2f248617d41ef906b024609ea0bdc001007204d404e810f0002464416c817b2486000c39f89ff1032033c2fa85ab051e2bf4364924a819f000c4b182d916ba294c58083df019d05ee16c87270ab204940b381cb02720e342b1819b1a8e1054155817b0cda1dcc82f837a833725944b08cdf030e31bc40c86c91bbd04d62ac889d1e7619ac0c880e7081e0b1c10241238c4a34ba04ec039013a048c0c2409d813a00e4000877302421a1c1d5834d07ba08741c3831906ba11ac1268a5520be0ffc1c4409d821e00e432a809d00f601940448493026a06220cbc89d0e520b3c0cb413580021dcc343807b055222740528003144204d40b587950b061d5c3aa8a0d23921b0a09ac89d026a039439482cf069e065e08d80a683171d7c2f482a6831302940018a2112c60e5c16c80c3017e07041bb83df1bbe03a420a819b0f46062a04ec0b3013a092c059809d00020b0c0cb800313fe20640afc2bd137902ce0c48138813b0b2405992430f96057c40c809d0362000c4b18a21057a2d940748004857b1be40cc41b1968a2d4404a8b14813b000401c834d0ab21c9c3b991150d0e06c4368905f0139057e01c89ff19420ad40af91e8855322741d58fe105520e1c20740b3807200043b982a90582059459d8b310dee20644ff8ca101660af2153c34d0756111c1f98ae906ba) (ReplayFast.packedGroup 6 0xc61ef81fc803310d40004005800a02ca007c03303c206b2002d0dd000a00e432a800f17762e3c5398b5916da1bac00c8df10ebe1d842f485f5178206b4153400f8e7e001401c86eb08c620644ff89c719d6464413e80ab00621954375881913fe11a4007875f00660a9c2f48df10d6500ce1a686d1073e04b482f8489090a48ac07640318cf21bac40c8a0506e227f4637816313fe271c65080c11412231c234846316ba2c041c883df00ce03a41564005a1ba1cfc00284d2803319e4375881913fe271c3b882870bea003a005c75f20be1fea002c6eb103227fc4e38ceb007219542318469000a0064055800f001609f2012c001069a1b44928839e801700041a4889d001610d40b74019800219e41a4828b16922c54031901d009203bc0de8c3b1f5e2d1c22d92511fa90016375881913fe11a44e38ceb0072195400280ab012e003c00580810b4e08da007c6eb103227fc4e38679194203044fe828701f643641cd813d08c2087c2bf81808017000444e83490ebe10d41534005800219e44ff89c706920a2c5a4889d019a0b3c08d811120be357c5a3400385ee0006007800300f602fc0848003000211943e380188003000442b8005000602b4052800f017e01ec00580e502860ae401289631f120f64007832700310096176800f000602fc03d80a519420cb404480330bfe0322005c00300f6029400c8ed5007e01543ca83d9092603ac0b540038592000c002812900320004342802500161f1c08940258e161c2407a90b10205002e0018139000a04a40078167045a000400c86c7103228144fe8cb518de0984005805501ea0ae40128cb3063608fc12b88cb122e3c8c2d385ab008d00960078003003208b4000881913fa31bc00582ed02e9002e00781670032001406d82150966377a001c00300620e84007822d0002006400280cf009a01cc385802500aa002c8a78b2a804b033c007822d00620e84001804d00e61c2438580190f8e0092039c019044617d43e38b8e809b033c00180010032215c026870b0e1200940cc80559daa26946d2803e809b00c41d0800f045a206411189ff13fa28242fd8ca1128231bc46381b5093603a413080a28007027c00c80010d0a0d3400181650e161c246fe802580320004342802500aa013459540558032000434290b10ab50136002839c804b006400291e521622dba001c34d0032003c11680010d0a20644ff80031bfa051200cc025014a003c05f8019047a027c0008089110228544ca894300aa027c05285f50ac61b9c026807880ab006402a863d001e0094052823d017e027c0448881142a36a4032807509260bb488b879500e501d60078025014a006411e80bf013e02244408a151286055416c811c804b02cc39f80cf003208f401883a1001e08b404f86f121aa00ec11189ff140a28242f785f5194200941b888c71706294c0da81a108020bb431e802710ea01ce1e68d2501de07c4369847f085d015600c8005001e010e04986428033006403d800f02620064232800500ca052c007807b0072195407880890312124c1768089000a02b43cb80a5001e055405f807b006628545078a1b132a250c6d48c6f118e05dc0b580e90c4a0f6402186f30862023403c8035010a45440de854d002606bc8ab859503da12147f780ec8087001400780ad0f2e05dc05f8261014a055403d80c300a2010c2fa85630992097412b8055044a3b9406b8809010610e42c6405584ae25c43b3807303760f3c22c40438caa0d9403c81631012233a019c089014a003c05f807b065a22042f483ab069a03cc0194019807200140078019022609dc5a18bbb17822db400086f121aa0e844ff82231942000c2f481a116b21d7c1768687171e17d4225847b06ba00ce34383ab01aa0374104909b03b63b32013c26d02b604dc11240198166003c1168019000a003c521825f16762cbc59e8f9b16662064028828507c227fc50289fd194237941b88c6f0432070c1ac822702fa058c1178917016d006601c800f02ca00cc0c789ff140a27f45048cdf1942379463788c7036a00645318b65170e2c8c13183a101d2086405082b90e160d6423b817d0fbd00664ff8ca1036a282446389fd18de28141b88de5128219543cb86f1050a00c41d0832d0342126c279801906b2070c0be81631292009a019c165000a00cc40c8bd30a9609ca019c16500721cfc4ff8ca1036a282446389fd18de28141b8894104261954378828500620e8419681a1093613cc00c83590386058c013c027121d00c600783ee80330e8407482610f2e1bc404c801905020ae40f9401981320a0409d880905b6075c0b184f6801f00c400c800f000201d402140318062347c00780bb00ca001405684650f2e006401980e5030a0064007846500620cc403d80a5015e025c24980890bea0e5c0d3891b0c4a0f6402a8cc7011502ee0078031000a347c0a5407d875e39f200cc0191a3e00c6007803080e71d9c2a1820c8033003c23280390032000403e80bb030a1a140528715091a340c04480731c961b8c3ca85f508e6022c17990ef03661d7c07040bb80020064002800f017501f6000801900720014007807d017701d40a14019800a003c05d814b007201f4007800502961a1c1f58dfd011634f472c8dd3144e0ec400c407d81aa01f41758410815f1cbc05783eb055e))) (q (ReplayFast.packedGroup 6 0x2018c1df000100ae1aa800080530d2c00040158632005200bc56b0bea08842fc8a5316362e1400b8b8713be09e404c401580020b9c090801506a2049c014835308e100861d584a8802b000409082551afe1a5480687770905001e000834d075a0b9c03f4005800200141988021052a0b9400381e310fa3c940f7814f01fe09d4087801519c1001e000800300aa001401082950426001c04f80a900563dfc37e8761007a00e40c283ef02f2285450b8a0f0caa12641a180a7139236a46f28a3b15f62c0433c87711996380c270856308c2090c150803080ab00840558004806324344c281cd0a923852010c021000d00ae0208007800a00ac0038294802f02b45ae4007800200ac002833105ca001c43e8f250392053c808801708ea23ca00bc001000e1a1c04d4007800200140158007002e44ac370805500c5005e00b81930686096a015c00102f2000401c80050662019c000802b000e00140518179006219341a281ea805700040bc800100e6078c172802b000a0cc415d8db11c7e039c2cc4073800e00ee12d85ab010100ae0158055047500ae11d800100563c9439785268057001c10885b104b5001e0158007000a0a54000803b22561b84031c07315ba2d3a015c007000a0cc401c800105ca00ac057808f0f66125431d83cb1af6022c6428062815f00041728104806303d41a28158800f001c0028031052902b61a08b1a8063001c00280310157059c1a181588063000401c82e5000e001419880ab0e5200c479281e310fa2784127868903da07240f7814f04060de42c8806f090e2b7422984af1dfd02ae0028007014e02ac00280070072029c0568005002e084c19883ef068628ec57d8b0716020f7c1c886790bea246c929828f20d61e8c3d08a1505c20b7c312862f1b520a4c12e847f04e216742ca843701de115c1bc40ad801e0612055c6eb01532c1c1a18b62802f005c5b640a796120d0c5b240a1a0be36143fd4025800201ac172889d058e0b34012831900de19bc137842500260dbc6de8232804b0edc2684007814200e40028331004a001c006c1850002012409192511faa029c0068505077e0a340ce8346814f0004091925100923f5444e8fe10b72039c4a88e71017a11b427440a396560d1458840a180020b3c01c889d000a0cc4172809782360aec03d8095830a024600080c51a5902161a6809106e60dd410e812b03ce051c6c281b881071c9c729407b80022ab40a640758a9e1eb43fc407380020d2c10386e1048e012c0b980ec807b00f407e406380020d24172832b1926167c1fa820e80af17d405a405580020d2c08a4005800205e4002404780020d440ea8e3e807b08842fa907e80770004103834b056d001600280b2804f041c2fb838f1f910016000800500ae014c01c80050c7a015404f8199007a063c4ff8a05141232846f288c7004e17d42d5815c804f015401e8005013e1c2c01d803916ba2e1c5298b4914160e4415c8df11e3a009c20c85e91bd6252201ec055007a001404f8bb517121be42fa804680af00f4002809f009e015440c89ff1942082c2fa822116922e145a68b8880ab00840024051997a0002023cb531be22d9a01ec041000900c68ae8000800b011c01881250226072c01e8031008e036c00281130272059c092805b01ea025409a89fd18de377c3ca8259031a00ce000868705ca1c9c2ac8fd702021afc3fc846f03ba0b4414c80ed033d00c60238055006200cc5dd8b5916da2f043788c7b1be100ce39f803100aa011c019805107be0a1413e4051948e2d4c3788285007601441f0809880672d145258b6705ea2f4a018c055008e00140188bbb16b22db45c785f51be21b9c37c8033165500c6018873e8067000417281e306963c9443e82a50072053c808880f049e36c40c283790da24442018c0010f96015402380050d2e336c02b8063006202540cc403187be0e444ff8a09006232844638fb7141632dc529803280c701540238a47169206c458a85f50ac627fc4fe8cdf0df2088c143899318de0e8c1d284c9063609ac04c8239046213c448081c70219015e5a28a4b16ba2c5c11085630df2088c143881907320e6c4ff89fd19be04cc63782310992031c292810b06c6015c12b405b99b6000202ac06d0009011e000800500c60494089804700aa099409486f10922047c1a489e1006e016a036c34d0d0e00fa031c06309a50096012818480d7000444e834900d606441c380bd04562542031c00500c61b9c02a8f3f00da00041a48f07006d01b603180550fe501a6378827c80c7001440c89fd18de011c02a806300020d24033c9e1030a00de000868701160d2404d86d1009213a4928846f006e165425c82b309aa199433189512525018e054806307b20004172834900ce07940368a33192603bc6d8819503c61aba031ceb1192a3d5a02ac005009b00e4003c00102a20d2406689e100c6407404584e901de1dcc053905f0d72462c1598006808f00140238001069a0d244f0804d07823c940a9404d8002009402681e4808f001402380a900a9013661e804c80ab00041a489e100aa019e000834905ca01a41e081491e4a0b4a02ac1e500da1a1c61e8353217d0136000806d069a1a1c1a99235217e038c00e8f911a920fca023c00500020d341a4815113c2054a01fcdff000100ce64b84f30265) (q (ReplayFast.packedGroup 6 0x22c03880bc8007000c007800d0d0e0014045803e800b001c01e80bd0282006a001c009001600142328065000602fc0448797001a124c0089074801f002c0048005001e000c05f8015013e02242fa801301fa285c6f2800d00ca1a1c04d80e515aa1e5476b807f19c218f400f825110ea0c846964013800a00343af8013002e124a009c00b001200140078655000602fc00686870136039415c8065086201fc00a8ce10ece1da43af809f011217d42b18b4b142e283c50d8de512d6231c00c80050016004c00487df017e0e4404f8499003e0cc403c893107b6104c112841b058a143c0b440198012002c00985f50ac61e543cc879b0eaa130c7a7816902c2008a007c007001e00560028009001a000c05f806508ca1e5c04480150032039456a89e71942002c84f806d0019006600280290d0e02ba00ac0050012022403284650f2e00340018011801600143af806d002e17d40d4400d800e0014027806500c219e40a5809f001a0014005800900c202240b885f5037d003e0018042801b001c002800b00120034072805f0296027c03280610cf21d840278003017e012404485f501fa06fc50b845b1bca191c260400d800e00140a5800d001e00a403f802d08120042007c4070155003600380050006024c321814a8007000c040800d0d0e007c01f400d8012001c002800b0006027c68f80c90bde0fdc047806500c2013c33c81bf08b6003402f800501de01e402483cd10ea164c2d784bd01190036004800b000e001402780610006027c68f80c90bde019433c81bf08b6023c1fb808100fe363c66380ed00f6022c1594003830a001c00280030296020405480368007001c004800b000a0194232879702961034064800d0c4e17bc67881770ebe1da43b38a2314421a1c6d4898d00a203942188dbf1c4a022400480130f2e158c0d1812f00060d8418983630cfe0902006c007000a01b40a5400984fa001e05b80410012001c3b98016801300140058009000e02242fa800d03521e543b9805b007200cc0c2400d809a001a004c06d000f0014007835f000e02fc032806108ca01e400a801901ca0224009800b0cf21bbc2b185f5003a076419f827913be00840068225043e089c12e88fb12ee01743178a231442061c4c681a3008a02c404c800909950086009800b13be19e41f1835904ba095c50a8a1b044a25c46d48187074a060c069813f0b5202c40658098803b13243d08a23144236a44c6829b0d99006601c800f00320612006c00b074a003200cc067005200d4423802c802b00e400a800f800a002c009807900c211940328007017e006407289df0dde124c1ef83910cf202240ec800f0bea3edc0d4906b14361e8431788c70559003e002800b00ca001c05f8493007200640728079067e018423282790dde19541ef83910cf2003c0b880210ebe0a9c2f481a9003a41aa010c00b24ea282a00ec27b0f4205fc1b24019800a00a40328061000e084c03c8019008e00e432a8465001e012c06d801d004217a418c81a90ef200c416587950f421e8c11a848106ca080c1bc81570815008600783ab00420a9c1ee835d022e361200ec005001600e40328061000e084c03c8019017e124c007846520da062c83540198016004c002808908ca02fc24983df072219e414785f50ac63edc17082df035241ac50a8a1b0f421e8c3178995118e009c12b825d036e24440688461005e163403980f91f5100360c1827a800f006400380390102003200cc039059e00ac44e807f012d001e0038081019a01ac44e801904de00940504007800e00ec040807f003a01ec4a880c51ce202d201dc07f057601ec00ec7ad0109004e00280c280170294002c0b7000a002c034873e800b007401d800b00a6057c00586e7000a1a1c06387731a6a020c5ec86bf05a2029c037803d00ea021c00983ff1851014e02d803a803b007401dc00b21ba1bac39f402d8122004a00ec00500aa020405180cf015206ac661400b80160014033801719c21df404580a7015202b418f8e58802f1a1c0368dfd0116113400e80dd00b2306200ac01500c6019c09080770029002e05980b7002e002c04f8095005a0a5483089ff140a271c6508de506e233ac01d82891cbe17d41108b8916022e145c38b1b09c216cc141403b84fa1d8486e402d800a019c02a80c107e202e403e8e5901b1005e020800b8076002c0168095052a005c111828904d241844ff89c719d627f46378a0506e20fbc1d290dd0e7e02742694017802e31ea016c005024200e406a8063049a02ea005c005000e025401c800b20c20cc4006400b800a015404a8039005a227402b805300ce27fc65080fd030a048c2ac905f0026002c33980df1a5a10a405a4057800a001c2f485f500ae2c0444e816f0885027618d80f6812b0014014884700ce027400980950071014e1f6825301ad0006029800081bb3e4400040db82e6000206cc1e900010336066800081af13fc00040cf81b2000204dc09b0001031e0808000818b053400040c19932000205eceeb000102ee8118000816f05e400040b5990a0002057c16d000102b687280008007000c1b640aba23a0002054c9e10001029e806800081473b24000409980062392047cd13000102061a4800080ff0b94000407380060732033c2e70001018e1da800080ab0eb4000403d83ba) (ReplayFast.packedGroup 0 0x16e003403f8ce1000e000c007800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466980 : (runProg 6 (evenMask 217) (s2466980,get4 s2466980 0) p2466980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h59 h64 h76 h91 h106 h107 h117 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466980 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2923 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,Z3860,Z928,Z928⟩,(R u91 Z1573 91),Z2342⟩,⟨⟨(R u71 Z301 71),Z3296,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,(R Z3944 u76 76),Z1110,Z1110⟩,Z1752,(R u57 Z2503 57)⟩,⟨⟨Z583,Z3446,Z583,Z583⟩,⟨Z1280,(R (R Z4021 u76 76) u106 106),Z1280,Z1280⟩,(R u70 Z1946 70),Z2660⟩,⟨⟨Z749,Z3680,Z749,Z749⟩,⟨(R Z1476 u125 125),(R Z4114 u106 106),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2124,(R u117 Z2787 117)⟩⟩,⟨⟨⟨Z35,(R (R (R Z3101 u108 108) u122 122) u123 123),Z35,Z35⟩,⟨Z972,Z3882,Z972,Z972⟩,Z1624,(R Z2380 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3312,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),Z3964,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u44 Z1810 44),Z2557⟩,⟨⟨Z625,Z3510,Z625,Z625⟩,⟨(R u91 Z1354 91),Z4041,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u7 Z1978 7),Z2682⟩,⟨⟨(R u1 Z804 1),Z3730,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1494,Z4141,Z1494,Z1494⟩,(R u44 Z2234 44),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,Z3906,Z1009,Z1009⟩,(R u1 Z1655 1),Z2416⟩,⟨⟨(R u65 Z412 65),Z3333,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1189,Z3982,Z1189,Z1189⟩,(R Z1851 u108 108),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3564,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1393,Z4061,Z1393,Z1393⟩,Z2019,Z2698⟩,⟨⟨Z849,Z3773,Z849,Z849⟩,⟨Z1519,Z4164,Z1519,Z1519⟩,Z2283,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3235 u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),Z3926,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,Z2464⟩,⟨⟨(R (R Z473 u76 76) u106 106),Z3384,(R (R Z473 u76 76) u106 106),(R (R Z473 u76 76) u106 106)⟩,⟨(R u57 Z1235 57),Z4002,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1905,Z2643⟩,⟨⟨(R u7 Z701 7),Z3614,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1431,Z4094,Z1431,Z1431⟩,Z2064,Z2764⟩,⟨⟨Z884,Z3823,Z884,Z884⟩,Z1543,(R Z2325 u125 125),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2927 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z935 91),Z3864,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1579 91),Z2348⟩,⟨⟨(R u71 Z309 71),Z3300,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z3948,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 Z1777 107),(R u121 Z2522 121)⟩,⟨⟨Z596,Z3472,Z596,Z596⟩,⟨(R Z1293 u58 58),(R Z4026 u76 76),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1951 70),Z2664⟩,⟨⟨Z760,Z3691,Z760,Z760⟩,⟨(R Z1480 u125 125),(R Z4119 u106 106),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u44 Z2132 44),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3106 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z3886,Z976,Z976⟩,Z1630,Z2390⟩,⟨⟨(R u1 Z370 1),Z3316,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1156 71),Z3968,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1822,(R Z2565 u58 58)⟩,⟨⟨Z633,Z3519,Z633,Z633⟩,⟨(R (R u91 Z1371 91) u123 123),Z4046,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u71 Z1993 71),Z2686⟩,⟨⟨(R u65 Z821 65),Z3737,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1500,Z4146,Z1500,Z1500⟩,(R u44 Z2238 44),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3204,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1035,Z3912,Z1035,Z1035⟩,(R u65 Z1673 65),(R u107 Z2421 107)⟩,⟨⟨Z425,Z3341,Z425,Z425⟩,⟨Z1200,Z3988,Z1200,Z1200⟩,Z1863,Z2595⟩,⟨⟨(R u70 Z670 70),Z3570,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1402 91),(R Z4079 u106 106),(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z2033,(R u117 Z2733 117)⟩,⟨⟨Z860,Z3778,Z860,Z860⟩,Z1525,Z2301,Z2857⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3246,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z3932,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,Z2476⟩,⟨⟨(R u91 Z512 91),Z3390,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 Z1251 121),Z4008,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1918 6),Z2648⟩,⟨⟨(R u71 Z717 71),Z3619,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1451,Z4099,Z1451,Z1451⟩,(R u57 Z2081 57),Z2768⟩,⟨⟨Z894,Z3828,Z894,Z894⟩,(R Z1555 u27 27),Z2329,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2943 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,Z3874,Z947,Z947⟩,Z1608,Z2359⟩,⟨⟨(R u71 Z313 71),Z3304,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z3954,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,(R u121 Z2529 121)⟩,⟨⟨Z609,Z3491,Z609,Z609⟩,⟨Z1312,(R Z4031 u76 76),Z1312,Z1312⟩,(R u7 Z1965 7),Z2674⟩,⟨⟨Z781,Z3707,Z781,Z781⟩,⟨Z1485,Z4132,Z1485,Z1485⟩,(R u107 Z2211 107),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z992,Z3898,Z992,Z992⟩,Z1637,(R Z2404 u43 43)⟩,⟨⟨(R u1 Z385 1),Z3320,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1172,Z3974,Z1172,Z1172⟩,Z1831,Z2570⟩,⟨⟨(R u6 Z642 6),Z3545,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4051,Z1375,Z1375⟩,(R u71 Z2000 71),Z2690⟩,⟨⟨(R u65 Z830 65),Z3760,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1510,Z4151,Z1510,Z1510⟩,(R u44 Z2242 44),Z2837⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3208 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u117 Z1043 117),Z3916,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1681 65),(R u107 Z2427 107)⟩,⟨⟨Z433,Z3357,Z433,Z433⟩,⟨Z1210,Z3992,Z1210,Z1210⟩,(R u117 Z1881 117),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3593,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1408 91),Z4084,(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2045,(R u117 Z2742 117)⟩,⟨⟨Z870,Z3784,Z870,Z870⟩,Z1530,Z2306,Z2865⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3259 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1093 70),Z3936,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2485⟩,⟨⟨(R u44 Z534 44),Z3417,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4012,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u6 Z1924 6),Z2652⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1457,Z4104,Z1457,Z1457⟩,(R u121 (R u107 Z2104 107) 121),(R Z2777 u53 53)⟩,⟨⟨Z898,Z3833,Z898,Z898⟩,Z1564,Z2333,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z3878,Z956,Z956⟩,(R Z1613 u64 64),Z2371⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3308,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),(R Z3958 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2542⟩,⟨⟨Z616,Z3505,Z616,Z616⟩,⟨(R Z1320 u122 122),Z4036,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1973 7),Z2678⟩,⟨⟨Z792,Z3713,Z792,Z792⟩,⟨Z1490,Z4137,Z1490,Z1490⟩,(R (R (R u107 Z2219 107) u108 108) u123 123),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3180 u58 58) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z3902,Z1001,Z1001⟩,(R u1 Z1644 1),Z2412⟩,⟨⟨(R u65 Z399 65),Z3325,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1181,Z3978,Z1181,Z1181⟩,(R Z1847 u108 108),Z2583⟩,⟨⟨(R u6 Z650 6),Z3550,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4056,Z1389,Z1389⟩,Z2005,Z2694⟩,⟨⟨(R u65 Z837 65),Z3764,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1514,Z4156,Z1514,Z1514⟩,(R u44 (R Z2248 u43 43) 44),Z2841⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3231,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1057,Z3922,Z1057,Z1057⟩,Z1687,Z2437⟩,⟨⟨Z443,Z3376,Z443,Z443⟩,⟨(R u57 Z1223 57),Z3998,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u117 Z1890 117),Z2627⟩,⟨⟨(R u7 Z688 7),Z3608,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1416,Z4089,Z1416,Z1416⟩,Z2054,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z876,Z3792,Z876,Z876⟩,Z1534,Z2317,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3292,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1100 70),Z3940,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1743 u106 106),(R u57 Z2490 57)⟩,⟨⟨(R u44 Z543 44),Z3437,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1271,(R Z4016 u76 76),Z1271,Z1271⟩,(R u70 Z1938 70),Z2656⟩,⟨⟨Z735,Z3663,Z735,Z735⟩,⟨Z1465,Z4109,Z1465,Z1465⟩,(R u44 Z2118 44),(R u117 Z2783 117)⟩,⟨⟨(R Z919 u27 27),Z3841,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1569,Z2337,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2924 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z929 91),Z3861,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1575,Z2343⟩,⟨⟨(R u71 Z302 71),Z3297,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1113 7),Z3945,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1768 u43 43),(R Z2511 u53 53)⟩,⟨⟨Z584,Z3454,Z584,Z584⟩,⟨Z1283,(R Z4023 u76 76),Z1283,Z1283⟩,(R u70 Z1947 70),Z2661⟩,⟨⟨Z751,Z3684,Z751,Z751⟩,⟨(R Z1477 u125 125),(R Z4115 u106 106),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2126,(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z3883,Z973,Z973⟩,Z1626,(R Z2381 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3313,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),Z3965,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1812,Z2560⟩,⟨⟨(R Z627 u69 69),Z3512,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1360 91),Z4042,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z1979,Z2683⟩,⟨⟨(R u1 Z806 1),Z3732,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1496,Z4143,Z1496,Z1496⟩,(R u44 Z2235 44),Z2824⟩⟩,⟨⟨⟨Z141,Z3198,Z141,Z141⟩,⟨(R (R Z1027 u5 5) u53 53),Z3907,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1656 1),Z2418⟩,⟨⟨Z417,Z3335,Z417,Z417⟩,⟨Z1191,Z3983,Z1191,Z1191⟩,Z1852,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3566,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1394,Z4062,Z1394,Z1394⟩,Z2023,Z2699⟩,⟨⟨Z854,Z3774,Z854,Z854⟩,⟨Z1520,Z4165,Z1520,Z1520⟩,Z2289,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3236 u59 59) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1073 6),Z3927,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2469⟩,⟨⟨Z474,Z3385,Z474,Z474⟩,⟨(R Z1237 u27 27),Z4003,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1909 6),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3615,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1434,Z4095,Z1434,Z1434⟩,(R u57 Z2070 57),Z2765⟩,⟨⟨Z886,Z3824,Z886,Z886⟩,Z1544,(R Z2326 u125 125),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2928 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z3866,Z937,Z937⟩,Z1584,Z2351⟩,⟨⟨(R u71 Z310 71),Z3301,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1122 7),Z3951,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1778,(R u121 Z2523 121)⟩,⟨⟨Z599,Z3473,Z599,Z599⟩,⟨(R Z1294 u58 58),(R Z4028 u76 76),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1952,Z2665⟩,⟨⟨Z761,Z3696,Z761,Z761⟩,⟨Z1481,(R Z4120 u106 106),Z1481,Z1481⟩,Z2135,Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3111 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z3895,Z977,Z977⟩,Z1634,Z2392⟩,⟨⟨(R u1 Z373 1),Z3317,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1163,Z3971,Z1163,Z1163⟩,Z1826,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3521,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4047,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u71 Z1994 71),Z2687⟩,⟨⟨(R u65 Z824 65),Z3746,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1502,Z4147,Z1502,Z1502⟩,(R u44 Z2239 44),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3205 u122 122) u125 125),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u117 Z1037 117),Z3913,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1675 65),Z2422⟩,⟨⟨Z427,Z3351,Z427,Z427⟩,⟨Z1202,Z3989,Z1202,Z1202⟩,(R (R Z1875 u5 5) u53 53),Z2607⟩,⟨⟨(R u70 Z673 70),Z3581,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1403 91),Z4081,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2034,(R u117 Z2736 117)⟩,⟨⟨Z863,Z3780,Z863,Z863⟩,Z1526,Z2302,Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3247,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),Z3933,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,(R Z2482 u108 108)⟩,⟨⟨(R u107 Z513 107),Z3408,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u121 Z1252 121),Z4009,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1920 6),Z2649⟩,⟨⟨(R u71 Z720 71),Z3620,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1452,Z4100,Z1452,Z1452⟩,(R u57 Z2083 57),Z2770⟩,⟨⟨Z895,Z3829,Z895,Z895⟩,(R u91 Z1561 91),Z2330,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2944 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z3875,Z951,Z951⟩,(R Z1609 u64 64),Z2363⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3305,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z3955,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1786 107),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z610,Z3495,Z610,Z610⟩,⟨(R Z1317 u122 122),Z4032,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),Z2675⟩,⟨⟨(R Z786 u76 76),Z3708,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1486,Z4133,Z1486,Z1486⟩,(R u107 Z2214 107),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z993,Z3899,Z993,Z993⟩,Z1638,(R u107 Z2409 107)⟩,⟨⟨(R u1 Z386 1),Z3321,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1174,Z3975,Z1174,Z1174⟩,Z1835,Z2571⟩,⟨⟨(R u6 Z644 6),Z3546,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1386,(R Z4052 u106 106),Z1386,Z1386⟩,(R u71 Z2002 71),Z2691⟩,⟨⟨(R u65 Z832 65),Z3761,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1511,Z4152,Z1511,Z1511⟩,(R u44 Z2243 44),Z2838⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3209 u122 122) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u117 Z1045 117),(R Z3917 u106 106),(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u65 Z1682 65),Z2432⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨Z1212,(R Z3993 u106 106),Z1212,Z1212⟩,Z1883,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3596,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1410 91),Z4086,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2048,(R u117 Z2745 117)⟩,⟨⟨Z872,Z3786,Z872,Z872⟩,Z1531,Z2307,Z2871⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3260 u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),Z3937,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,(R Z2486 u108 108)⟩,⟨⟨(R u44 Z537 44),Z3418,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u121 Z1260 121),Z4013,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1925 6),Z2653⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1459,Z4105,Z1459,Z1459⟩,(R u121 (R u107 Z2106 107) 121),(R u117 Z2780 117)⟩,⟨⟨Z902,Z3835,Z902,Z902⟩,(R u91 Z1565 91),Z2334,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z3879,Z962,Z962⟩,Z1615,(R Z2376 u106 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3309,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),Z3961,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2548⟩,⟨⟨Z618,Z3506,Z618,Z618⟩,⟨(R Z1321 u122 122),(R Z4037 u106 106),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),Z2679⟩,⟨⟨(R u1 Z795 1),Z3725,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1491,Z4138,Z1491,Z1491⟩,(R (R (R u107 Z2220 107) u108 108) u123 123),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3181 u58 58) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,(R Z3903 u76 76),Z1002,Z1002⟩,(R u1 Z1647 1),(R u107 Z2413 107)⟩,⟨⟨(R u65 Z403 65),Z3327,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1184,(R Z3979 u76 76),Z1184,Z1184⟩,Z1848,Z2586⟩,⟨⟨(R u6 Z651 6),Z3553,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1390,Z4057,Z1390,Z1390⟩,Z2011,Z2695⟩,⟨⟨Z840,Z3765,Z840,Z840⟩,⟨Z1516,Z4157,Z1516,Z1516⟩,(R u44 Z2249 44),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3232 u59 59) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z3923,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,(R u44 Z2440 44)⟩,⟨⟨Z453,Z3378,Z453,Z453⟩,⟨(R u57 Z1225 57),Z3999,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u117 Z1892 117),Z2639⟩,⟨⟨(R u7 Z694 7),Z3610,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1419,Z4090,Z1419,Z1419⟩,Z2059,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z878,Z3810,Z878,Z878⟩,Z1536,Z2320,Z2882⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3293,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z3941,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u106 106),(R u57 Z2496 57)⟩,⟨⟨(R u44 Z545 44),Z3441,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨Z1274,(R Z4018 u76 76),Z1274,Z1274⟩,(R u70 Z1940 70),Z2657⟩,⟨⟨Z739,Z3665,Z739,Z739⟩,⟨Z1466,Z4110,Z1466,Z1466⟩,(R u44 Z2119 44),(R u117 Z2784 117)⟩,⟨⟨(R Z924 u27 27),Z3854,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1570,Z2339,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2925 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z3862,Z931,Z931⟩,Z1576,Z2345⟩,⟨⟨(R u71 Z303 71),Z3298,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z3946,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u107 Z1774 107),(R u121 Z2516 121)⟩,⟨⟨Z586,Z3458,Z586,Z586⟩,⟨(R Z1291 u58 58),(R Z4024 u76 76),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1949 70),Z2662⟩,⟨⟨Z755,Z3689,Z755,Z755⟩,⟨(R Z1478 u125 125),(R Z4116 u106 106),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u44 Z2128 44),Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3103 u108 108) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z974,Z3884,Z974,Z974⟩,Z1627,Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3314,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),Z3966,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1817 44),(R Z2562 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3515,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1365 91),Z4044,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u71 Z1988 71),Z2684⟩,⟨⟨(R u1 Z808 1),Z3733,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1497,Z4144,Z1497,Z1497⟩,(R u44 Z2236 44),(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z161,Z3199,Z161,Z161⟩,⟨Z1032,Z3908,Z1032,Z1032⟩,(R u1 Z1659 1),(R u107 Z2419 107)⟩,⟨⟨Z421,Z3337,Z421,Z421⟩,⟨Z1196,Z3984,Z1196,Z1196⟩,Z1853,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3568,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1395,Z4077,Z1395,Z1395⟩,Z2025,(R u117 Z2729 117)⟩,⟨⟨Z856,Z3775,Z856,Z856⟩,⟨Z1522,Z4166,Z1522,Z1522⟩,Z2297,Z2849⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3237 u59 59),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1074 6),Z3928,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2470⟩,⟨⟨(R Z496 u43 43),Z3386,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4004,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1912 6),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3616,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1440,Z4096,Z1440,Z1440⟩,(R u57 Z2072 57),Z2766⟩,⟨⟨Z889,Z3826,Z889,Z889⟩,Z1549,(R Z2327 u125 125),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z939 91),Z3868,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1587,Z2357⟩,⟨⟨(R u71 Z311 71),Z3302,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z3952,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u107 Z1780 107),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R Z601 u5 5),Z3488,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),(R Z4029 u76 76),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1958,Z2666⟩,⟨⟨Z768,Z3701,Z768,Z768⟩,⟨Z1482,(R Z4121 u106 106),Z1482,Z1482⟩,(R Z2142 u58 58),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z979,Z3896,Z979,Z979⟩,Z1635,Z2396⟩,⟨⟨(R u1 Z376 1),Z3318,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1168,Z3972,Z1168,Z1168⟩,Z1828,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3522,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4049,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z1997 71),Z2688⟩,⟨⟨(R u65 Z826 65),Z3756,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1508,Z4149,Z1508,Z1508⟩,(R u44 Z2240 44),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3206 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u117 Z1039 117),Z3914,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1676 65),Z2424⟩,⟨⟨Z428,Z3352,Z428,Z428⟩,⟨Z1204,Z3990,Z1204,Z1204⟩,Z1879,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3589,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1405 91),Z4082,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2042,(R u117 Z2738 117)⟩,⟨⟨Z866,Z3782,Z866,Z866⟩,Z1528,Z2303,Z2860⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3257,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),Z3934,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,(R Z2483 u108 108)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3413,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4010,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u6 Z1921 6),Z2650⟩,⟨⟨(R u71 Z723 71),Z3633,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1453,Z4101,Z1453,Z1453⟩,(R Z2086 u43 43),Z2771⟩,⟨⟨Z896,Z3830,Z896,Z896⟩,Z1562,Z2331,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z3876,Z952,Z952⟩,(R Z1610 u64 64),Z2365⟩,⟨⟨Z315,Z3306,Z315,Z315⟩,⟨(R u7 Z1130 7),Z3956,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1789 107),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z612,Z3500,Z612,Z612⟩,⟨(R Z1318 u122 122),Z4034,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),Z2676⟩,⟨⟨(R Z787 u76 76),Z3710,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1487,Z4134,Z1487,Z1487⟩,(R (R (R u107 Z2217 107) u108 108) u123 123),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3158,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,Z3900,Z998,Z998⟩,Z1639,Z2410⟩,⟨⟨Z391,Z3322,Z391,Z391⟩,⟨Z1176,Z3976,Z1176,Z1176⟩,Z1837,Z2579⟩,⟨⟨(R u6 Z647 6),Z3547,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1387,Z4054,Z1387,Z1387⟩,(R u71 Z2003 71),Z2692⟩,⟨⟨(R u65 Z834 65),Z3762,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1512,Z4154,Z1512,Z1512⟩,(R u44 (R Z2245 u43 43) 44),Z2839⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3210 u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 Z1048 117),(R Z3918 u106 106),(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u65 Z1684 65),Z2435⟩,⟨⟨Z437,Z3373,Z437,Z437⟩,⟨Z1213,(R Z3994 u106 106),Z1213,Z1213⟩,(R u117 Z1884 117),Z2623⟩,⟨⟨Z682,Z3602,Z682,Z682⟩,⟨Z1412,Z4087,Z1412,Z1412⟩,Z2049,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z873,Z3787,Z873,Z873⟩,Z1532,Z2311,Z2875⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3263 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1097 70),Z3938,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1741 u106 106),(R Z2487 u108 108)⟩,⟨⟨(R u44 Z540 44),Z3425,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1261 121),Z4014,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1926,Z2654⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1460,Z4106,Z1460,Z1460⟩,(R u121 Z2107 121),(R u117 Z2781 117)⟩,⟨⟨Z905,Z3837,Z905,Z905⟩,(R u91 Z1566 91),Z2335,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z3880,Z964,Z964⟩,Z1616,(R Z2377 u106 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3310,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),Z3962,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1804 44),Z2553⟩,⟨⟨Z619,Z3508,Z619,Z619⟩,⟨(R u91 Z1351 91),Z4039,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u7 Z1976 7),Z2680⟩,⟨⟨(R u1 Z798 1),Z3727,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1492,Z4139,Z1492,Z1492⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3182 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z3904 u76 76),Z1003,Z1003⟩,(R u1 Z1650 1),(R u107 Z2414 107)⟩,⟨⟨(R u65 Z405 65),Z3328,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1186,(R Z3980 u76 76),Z1186,Z1186⟩,(R Z1849 u108 108),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3557,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1391,Z4059,Z1391,Z1391⟩,Z2013,Z2696⟩,⟨⟨Z845,Z3767,Z845,Z845⟩,⟨Z1517,Z4162,Z1517,Z1517⟩,Z2276,(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3233 u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),Z3924,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,(R u44 Z2448 44)⟩,⟨⟨(R (R Z469 u76 76) u106 106),Z3380,(R (R Z469 u76 76) u106 106),(R (R Z469 u76 76) u106 106)⟩,⟨(R u57 Z1226 57),Z4000,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1895 117),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3611,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1427 u76 76),(R Z4091 u106 106),(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2060,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z880,Z3816,Z880,Z880⟩,Z1537,(R Z2323 u125 125),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3294,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1103 70),Z3942,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1745 u106 106),(R u57 Z2497 57)⟩,⟨⟨Z548,Z3443,Z548,Z548⟩,⟨Z1275,(R Z4019 u76 76),Z1275,Z1275⟩,(R u70 Z1941 70),Z2658⟩,⟨⟨Z742,Z3670,Z742,Z742⟩,⟨Z1468,Z4111,Z1468,Z1468⟩,(R u44 Z2121 44),(R u117 Z2785 117)⟩,⟨⟨Z925,Z3858,Z925,Z925⟩,(R u91 Z1571 91),Z2340,Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2926 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z933 91),Z3863,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1578 91),Z2346⟩,⟨⟨(R u71 Z308 71),Z3299,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1118 7),Z3947,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z590,Z3470,Z590,Z590⟩,⟨(R Z1292 u58 58),(R Z4025 u76 76),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1950 70),Z2663⟩,⟨⟨Z758,Z3690,Z758,Z758⟩,⟨(R Z1479 u125 125),(R Z4117 u106 106),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u44 Z2130 44),Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3104 u108 108) u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z3885,Z975,Z975⟩,Z1629,Z2385⟩,⟨⟨Z368,Z3315,Z368,Z368⟩,⟨(R u71 Z1155 71),Z3967,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1819 44),(R Z2563 u58 58)⟩,⟨⟨(R Z632 u69 69),Z3517,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4045,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u71 Z1991 71),Z2685⟩,⟨⟨(R u1 Z811 1),Z3735,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1499,Z4145,Z1499,Z1499⟩,(R u44 Z2237 44),(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z163,Z3200,Z163,Z163⟩,⟨(R u117 Z1034 117),Z3911,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1670 65),(R u107 Z2420 107)⟩,⟨⟨Z424,Z3339,Z424,Z424⟩,⟨Z1198,Z3987,Z1198,Z1198⟩,Z1857,Z2594⟩,⟨⟨(R u70 Z668 70),Z3569,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1400 u27 27),Z4078,(R Z1400 u27 27),(R Z1400 u27 27)⟩,Z2028,(R u117 Z2730 117)⟩,⟨⟨Z858,Z3776,Z858,Z858⟩,⟨Z1523,Z4167,Z1523,Z1523⟩,Z2299,Z2850⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3245,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1076 6),Z3931,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2471⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3388,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R u121 Z1249 121),Z4007,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1915 6),Z2647⟩,⟨⟨(R u71 Z714 71),Z3617,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1450,Z4098,Z1450,Z1450⟩,(R u57 Z2074 57),Z2767⟩,⟨⟨Z892,Z3827,Z892,Z892⟩,Z1550,(R Z2328 u125 125),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2942 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z942 91),Z3873,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1589,Z2358⟩,⟨⟨(R u71 Z312 71),Z3303,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z3953,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1783 107),(R u121 Z2528 121)⟩,⟨⟨(R Z602 u5 5),Z3489,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1296,(R Z4030 u76 76),Z1296,Z1296⟩,(R u7 Z1962 7),Z2667⟩,⟨⟨Z775,Z3703,Z775,Z775⟩,⟨Z1484,(R Z4122 u106 106),Z1484,Z1484⟩,(R u107 Z2209 107),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z981,Z3897,Z981,Z981⟩,Z1636,Z2398⟩,⟨⟨(R u1 Z377 1),Z3319,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1170,Z3973,Z1170,Z1170⟩,Z1829,Z2568⟩,⟨⟨(R u6 Z641 6),Z3524,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4050,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u71 Z1999 71),Z2689⟩,⟨⟨(R u65 Z828 65),Z3757,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1509,Z4150,Z1509,Z1509⟩,(R u44 Z2241 44),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3207 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,Z3915,Z1041,Z1041⟩,(R u65 Z1679 65),(R u107 Z2425 107)⟩,⟨⟨Z431,Z3353,Z431,Z431⟩,⟨Z1207,Z3991,Z1207,Z1207⟩,Z1880,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3591,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1406 91),Z4083,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2043,(R u117 Z2739 117)⟩,⟨⟨Z868,Z3783,Z868,Z868⟩,Z1529,Z2304,Z2863⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1091 70),Z3935,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1722,(R Z2484 u108 108)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3415,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4011,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u6 Z1923 6),Z2651⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1456,(R Z4102 u106 106),Z1456,Z1456⟩,(R u121 (R u107 Z2102 107) 121),(R Z2776 u53 53)⟩,⟨⟨Z897,Z3832,Z897,Z897⟩,Z1563,Z2332,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,Z3877,Z953,Z953⟩,(R Z1612 u64 64),Z2369⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3307,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),(R Z3957 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1795,Z2541⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,⟨(R Z1319 u122 122),Z4035,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1971 7),Z2677⟩,⟨⟨(R Z790 u76 76),Z3712,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1488,Z4136,Z1488,Z1488⟩,(R (R u107 Z2218 107) u108 108),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3179 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,Z3901,Z999,Z999⟩,Z1640,Z2411⟩,⟨⟨(R u65 Z396 65),Z3324,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1178,Z3977,Z1178,Z1178⟩,(R Z1846 u108 108),Z2580⟩,⟨⟨(R u6 Z648 6),Z3548,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1388,Z4055,Z1388,Z1388⟩,(R u71 Z2004 71),Z2693⟩,⟨⟨(R u65 Z835 65),Z3763,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1513,Z4155,Z1513,Z1513⟩,(R u44 (R Z2247 u43 43) 44),Z2840⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3211,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),Z3921,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1685 65),(R u44 Z2436 44)⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨Z1216,Z3997,Z1216,Z1216⟩,(R u117 Z1886 117),Z2626⟩,⟨⟨Z686,Z3606,Z686,Z686⟩,⟨Z1414,Z4088,Z1414,Z1414⟩,Z2051,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z875,Z3789,Z875,Z875⟩,Z1533,Z2313,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3291,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1099 70),Z3939,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1742,Z2488⟩,⟨⟨(R u44 Z542 44),Z3434,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1269,(R Z4015 u76 76),Z1269,Z1269⟩,(R u70 Z1935 70),Z2655⟩,⟨⟨(R u71 Z732 71),Z3661,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1462,Z4107,Z1462,Z1462⟩,(R u121 Z2109 121),(R u117 Z2782 117)⟩,⟨⟨Z911,Z3839,Z911,Z911⟩,(R u91 Z1567 91),Z2336,Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3100 u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z966,Z3881,Z966,Z966⟩,Z1617,(R Z2378 u106 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3311,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),Z3963,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1806,Z2554⟩,⟨⟨Z622,Z3509,Z622,Z622⟩,⟨(R u91 Z1353 91),Z4040,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1977 7),Z2681⟩,⟨⟨(R u1 Z802 1),Z3729,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1493,Z4140,Z1493,Z1493⟩,(R (R u107 Z2222 107) u123 123),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3183 u58 58),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z3905,Z1004,Z1004⟩,(R u1 Z1653 1),(R u107 Z2415 107)⟩,⟨⟨(R u65 Z408 65),Z3331,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1187,Z3981,Z1187,Z1187⟩,(R Z1850 u108 108),(R Z2589 u122 122)⟩,⟨⟨Z656,Z3563,Z656,Z656⟩,⟨Z1392,Z4060,Z1392,Z1392⟩,Z2017,Z2697⟩,⟨⟨Z847,Z3769,Z847,Z847⟩,⟨Z1518,Z4163,Z1518,Z1518⟩,Z2280,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3234 u59 59) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z3925,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1699,(R Z2459 u64 64)⟩,⟨⟨(R (R Z471 u76 76) u106 106),Z3382,(R (R Z471 u76 76) u106 106),(R (R Z471 u76 76) u106 106)⟩,⟨(R u57 Z1234 57),Z4001,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1900 u69 69),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3613,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1428,Z4093,Z1428,Z1428⟩,Z2061,Z2753⟩,⟨⟨Z882,Z3817,Z882,Z882⟩,Z1538,Z2324,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3295,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,(R Z3943 u76 76),Z1105,Z1105⟩,Z1746,(R u57 Z2502 57)⟩,⟨⟨Z580,Z3445,Z580,Z580⟩,⟨Z1277,(R Z4020 u76 76),Z1277,Z1277⟩,(R u70 Z1944 70),Z2659⟩,⟨⟨Z745,Z3672,Z745,Z745⟩,⟨Z1471,Z4112,Z1471,Z1471⟩,Z2122,(R u117 Z2786 117)⟩,⟨⟨(R u91 Z926 91),Z3859,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1572 91),Z2341,Z2911⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466980 ok2466980)
