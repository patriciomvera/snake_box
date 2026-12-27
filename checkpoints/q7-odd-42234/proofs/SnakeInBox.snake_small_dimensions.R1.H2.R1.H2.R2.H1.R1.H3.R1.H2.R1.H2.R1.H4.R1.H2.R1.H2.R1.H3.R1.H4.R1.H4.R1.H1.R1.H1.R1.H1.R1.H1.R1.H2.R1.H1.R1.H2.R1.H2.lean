import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1071986469458493610) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 3473729) (lf 11208532131) (lf 11208532131)) (node (lf 136902151184565) (lf 100067638165556) (lf 136902151184565) (lf 136902151184565)) (lf 123709085573325)) (node (node (lf 385041) (lf 131407411994799) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 3539301) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9298023808194401697948) (lf 126458065109076) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 52233044189259)) (node (node (lf 47830433718291) (lf 16980484285) (lf 47830433718291) (lf 47830433718291)) (node (lf 8707709976289488486564) (lf 12482723845) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933327044768) (lf 6376054863)) (node (node (lf 6241624093) (lf 3277079) (lf 6241624093) (lf 6241624093)) (node (lf 11363464596172608667668) (lf 10201735192) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979607107) (lf 13208364209366475784230))) (node (node (node (lf 1597587) (lf 68726792429645) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 3424585) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064487979) (lf 12214403126) (lf 33539064487979) (lf 33539064487979)) (lf 1744981)) (node (node (lf 1695919) (lf 13577312605488242360368) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 3342703) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4228341807) (lf 128657491050586) (lf 4228341807) (lf 4228341807)) (lf 14967070875)) (node (node (lf 18143619768341) (lf 141304224555201) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 15435874309) (lf 11745452199) (lf 11745452199)) (lf 1613893) (lf 141302345490593)) (node (node (lf 6375612447) (lf 3326245) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579666835947558) (lf 1187926) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6241755211) (lf 62129454243913))) (node (node (node (lf 581639) (lf 139104396091565) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 3391829) (lf 56627600613411) (lf 56627600613411)) (node (lf 33539064504349) (lf 123157785346106) (lf 33539064504349) (lf 33539064504349)) (lf 6376054855)) (node (node (lf 5570224147) (lf 8892402629997261095088) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 3449251) (lf 102815948431523) (lf 102815948431523)) (node (lf 860289795624386718) (lf 131956831289446) (lf 860289795624386718) (lf 860289795624386718)) (lf 68725987057693)) (node (node (lf 828750302635278484) (lf 3326211) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 91882494582086001678942224) (lf 11275395112) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1026937276495052932) (lf 6913024035)) (node (node (lf 14966841503) (lf 3522861) (lf 14966841503) (lf 14966841503)) (node (lf 31339772813353) (lf 16912621692) (lf 31339772813353) (lf 31339772813353)) (lf 15906611405) (lf 136904835916005))) (node (node (node (lf 630789) (lf 7584211023) (lf 630789) (lf 630789)) (node (lf 127005338427555) (lf 3178845) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (lf 6510256201)) (node (node (lf 83417800140907063963435012) (lf 2072811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 3441023) (lf 4094042157) (lf 4094042157)) (lf 141300197744825) (lf 139103322218653)) (node (node (lf 120409073885339) (lf 3162383) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187603) (lf 14630838362) (lf 3557187603) (lf 3557187603)) (lf 126457663250566) (lf 130307497435301)) (node (node (lf 123705863938201) (lf 3178809) (lf 123705863938201) (lf 123705863938201)) (node (lf 66524816023593) (lf 138548666662936) (lf 66524816023593) (lf 66524816023593)) (lf 16040730831) (lf 61030211084363)))) (node (node (node (node (lf 548871) (lf 62129722712141) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 3457347) (lf 1351717) (lf 1351717)) (node (lf 106115288604825) (lf 116560312827956) (lf 106115288604825) (lf 106115288604825)) (lf 1080978823360118928)) (node (node (lf 385055) (lf 1076488969238724782) (lf 385055) (lf 385055)) (node (lf 89464347826477860678582280) (lf 3457383) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (lf 51133398212635)) (node (node (lf 47832446984211) (lf 7449862207) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228259887) (lf 589829) (lf 4228259887) (lf 4228259887)) (lf 5033730115) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3244315) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 12080783412) (lf 103915996881045) (lf 103915996881045)) (lf 113813212455107) (lf 131407143297191))) (node (node (node (lf 73733) (lf 132507057873125) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 3195211) (lf 125906229436579) (lf 125906229436579)) (node (lf 11584834534455804051498) (lf 123157516910646) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 51132995624981)) (node (node (lf 401425) (lf 132507192074449) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 3457393) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96111964126363120197550110) (lf 125359358771296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332555817045)) (node (node (lf 18143619751945) (lf 141303419248833) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 16107044869) (lf 16040452263) (lf 16040452263)) (lf 55530505183301) (lf 1153045214564942032)) (node (node (lf 4228112407) (lf 3309863) (lf 4228112407) (lf 4228112407)) (node (lf 11437260579116744491030) (lf 15033573472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315529805) (lf 57731273269289))) (node (node (node (lf 1630343) (lf 9298240007368016167084) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 3424599) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738221977645) (lf 131953878499386) (lf 35738221977645) (lf 35738221977645)) (lf 52232641470487)) (node (node (lf 10134659219) (lf 811091) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 3187075) (lf 129205167022243) (lf 129205167022243)) (node (lf 35738221944865) (lf 136355146301546) (lf 35738221944865) (lf 35738221944865)) (lf 105181121531399715324264476)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 12214919222) (lf 132503030849705) (lf 132503030849705)) (lf 43435608825923) (lf 1876069)) (node (node (lf 35736342749209) (lf 3326257) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953558553) (lf 102264782405656) (lf 35737953558553) (lf 35737953558553)) (lf 5436465223) (lf 136904835915945))) (node (node (node (lf 9887797121271134814212) (lf 61030076833839) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 3318163) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139100906021045) (lf 14630469704) (lf 139100906021045) (lf 139100906021045)) (lf 5704851481)) (node (node (lf 99516339626131) (lf 1925307) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 1105925) (lf 7315365933) (lf 7315365933)) (lf 106115557171361) (lf 9298167940976811278492)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840803) (lf 15301927012) (lf 3959840803) (lf 3959840803)) (lf 5436416071) (lf 129757741613220)) (node (node (lf 8264866511433774596240) (lf 3391803) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288719541) (lf 105564391079976) (lf 106115288719541) (lf 106115288719541)) (lf 14966972615) (lf 59930564976683)))) (node (node (node (node (lf 9518817198302440767492) (lf 59930565189677) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3293509) (lf 55528894275619) (lf 55528894275619)) (node (lf 7084382990303170461848) (lf 125356405981236) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5704933443)) (node (node (lf 1302673) (lf 62129856946225) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 3391851) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356211759) (lf 15435874390) (lf 35738356211759) (lf 35738356211759)) (lf 12765570287955625001034)) (node (node (lf 87421443301523) (lf 210014103650366) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 704517) (lf 7449468971) (lf 7449468971)) (lf 6644359235) (lf 6510338141)) (node (node (lf 12684861589) (lf 3211553) (lf 12684861589) (lf 12684861589)) (node (lf 103366241058964) (lf 12483436602) (lf 103366241058964) (lf 103366241058964)) (lf 129206375243971) (lf 127558852591782))) (node (node (node (lf 1122437) (lf 130307900350669) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 3457357) (lf 125906229502117) (lf 125906229502117)) (node (lf 11584834533905444192282) (lf 131953610063926) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12544200348022960848916)) (node (node (lf 1450129) (lf 132507057856721) (lf 1450129) (lf 1450129)) (node (lf 58827831894059) (lf 3391859) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691372719) (lf 136354475212896) (lf 106115691372719) (lf 106115691372719)) (lf 68725718605909)) (node (node (lf 84626873552489231146975240) (lf 1157563658807279808) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737416622121) (lf 16912449541) (lf 35737416622121) (lf 35737416622121)) (lf 97926681079912863791333380) (lf 1153045214564843680)) (node (node (lf 10805829783) (lf 3457321) (lf 10805829783) (lf 10805829783)) (node (lf 105015642742935) (lf 15436226662) (lf 105015642742935) (lf 105015642742935)) (lf 100344827939109294114947140) (lf 66527500738633))) (node (node (node (lf 6198790635083801870468) (lf 9298240007367613317292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 3211609) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723839311901) (lf 116561118134336) (lf 68723839311901) (lf 68723839311901)) (lf 8120885333)) (node (node (lf 1220629) (lf 2039929) (lf 1220629) (lf 1220629)) (node (lf 1053944578930204834) (lf 3416479) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 11806208975238511067168) (lf 138555109113976) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 123709890977949)) (node (node (lf 50031738740763) (lf 3211529) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607913) (lf 12886007872) (lf 132504104607913) (lf 132504104607913)) (lf 56630687899719) (lf 13134568226422340206660)) (node (node (lf 53330676293657) (lf 3473717) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279136281) (lf 10201251864) (lf 66524279136281) (lf 66524279136281)) (lf 6375989323) (lf 136905372803241))) (node (node (node (lf 1286277) (lf 7449927727) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 3162467) (lf 1384489) (lf 1384489)) (node (lf 106115557138589) (lf 15704342600) (lf 106115557138589) (lf 106115557138589)) (lf 8120967193)) (node (node (lf 117108525703317) (lf 68726792364093) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 10200743941) (lf 12684992683) (lf 12684992683)) (lf 141300197728417) (lf 6510338139)) (node (node (lf 1946378261) (lf 3490067) (lf 1946378261) (lf 1946378261)) (node (lf 29140480991253) (lf 15704580202) (lf 29140480991253) (lf 29140480991253)) (lf 4899512329) (lf 61029942616103)) (node (node (lf 2885984291) (lf 3277117) (lf 2885984291) (lf 2885984291)) (node (lf 106115288719529) (lf 119858042454056) (lf 106115288719529) (lf 106115288719529)) (lf 1712209) (lf 13355938164705535475786)))) (node (node (node (node (lf 1204359) (lf 62129722662989) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 3227975) (lf 55528894341157) (lf 55528894341157)) (node (lf 9150449853405299277976) (lf 136351522422836) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 5839151123)) (node (node (lf 1433735) (lf 13577312605488510992464) (lf 1433735) (lf 1433735)) (node (lf 128104984289445) (lf 3309933) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362592287) (lf 16912449622) (lf 4362592287) (lf 4362592287)) (lf 12765570287405265141786)) (node (node (lf 711652314142883974) (lf 141304224751841) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702699) (lf 15033171973) (lf 11879702699) (lf 11879702699)) (lf 13356277955) (lf 6510321745)) (node (node (lf 1302559) (lf 3178789) (lf 1302559) (lf 1302559)) (node (lf 34638441930775) (lf 1187912) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173398221003) (lf 66527500755045))) (node (node (node (lf 1105927) (lf 139104396091621) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 3211601) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548349) (lf 12482838586) (lf 1548349) (lf 1548349)) (lf 14295793812)) (node (node (lf 1812111379) (lf 141303419314353) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 3252619) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 864796144299327662) (lf 131956697071716) (lf 864796144299327662) (lf 864796144299327662)) (lf 53332555767885)) (node (node (lf 88520954912905) (lf 3219847) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695672361) (lf 1105937) (lf 62125695672361) (lf 62125695672361)) (lf 125908377182403) (lf 6778806339)) (node (node (lf 12819095707) (lf 3195179) (lf 12819095707) (lf 12819095707)) (node (lf 855785096552431766) (lf 16107315312) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832771277) (lf 66528037642281))) (node (node (node (lf 368657) (lf 62129856929839) (lf 368657) (lf 368657)) (node (lf 100617059377319) (lf 3359067) (lf 100617059377319) (lf 100617059377319)) (node (lf 95509714830349899919622172) (lf 125357211287616) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6510272537)) (node (node (lf 46732801122323) (lf 140754200363192) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 3539325) (lf 3020251173) (lf 3020251173)) (lf 106115691421857) (lf 123709890928845)) (node (node (lf 87421711769747) (lf 3244301) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855301943827497287824) (lf 14228185172) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 98531217785703672605851654) (lf 13134568226422339960868)) (node (node (lf 106113677910169) (lf 3408183) (lf 106113677910169) (lf 106113677910169)) (node (lf 31339638497305) (lf 126454038577176) (lf 31339638497305) (lf 31339638497305)) (lf 100949364644900102929465414) (lf 1117024664621465768))) (node (node (node (lf 1679517) (lf 132507192090799) (lf 1679517) (lf 1679517)) (node (lf 31339370061861) (lf 3375461) (lf 31339370061861) (lf 31339370061861)) (node (lf 139100905971885) (lf 14227783764) (lf 139100905971885) (lf 139100905971885)) (lf 12691900401952093700120)) (node (node (lf 7822122132367603810436) (lf 1711436585126035516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906250925) (lf 12080021509) (lf 15906250925) (lf 15906250925)) (lf 7121298999747529801888) (lf 6510338079)) (node (node (lf 4093911069) (lf 3277077) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782372) (lf 16644104312) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829040083011) (lf 13208364209916567371846)) (node (node (lf 6644097059) (lf 3350935) (lf 6644097059) (lf 6644097059)) (node (lf 136901614297257) (lf 128654135607336) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192781) (lf 13355938164155175485482))))) (node (node (node (node (node (lf 548869) (lf 1941613) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 3522881) (lf 11476967587) (lf 11476967587)) (node (lf 101716973658265) (lf 102266661453876) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353743)) (node (node (lf 647185) (lf 1080995317913796814) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 3359079) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9298023808194401632412) (lf 128657088397396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52233044189211)) (node (node (lf 30238650343447) (lf 16980353213) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 12483338298) (lf 1433647) (lf 1433647)) (lf 9445602263833815416992) (lf 6376054815)) (node (node (lf 85837127663781805736280084) (lf 3424537) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916265447589) (lf 11274616849) (lf 103916265447589) (lf 103916265447589)) (lf 12175256455500821782594) (lf 131407277777095))) (node (node (node (lf 1597603) (lf 68726792429613) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 3457353) (lf 125905424130211) (lf 125905424130211)) (node (lf 34638576115755) (lf 116560447045686) (lf 34638576115755) (lf 34638576115755)) (lf 6241820755)) (node (node (lf 927837191354318982) (lf 13577312604388730732592) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 3375473) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4228341791) (lf 131956025983066) (lf 4228341791) (lf 4228341791)) (lf 14698504347)) (node (node (lf 1677910037) (lf 141303956250849) (lf 1677910037) (lf 1677910037)) (node (lf 12819226795) (lf 15436128358) (lf 12819226795) (lf 12819226795)) (lf 55530236715075) (lf 141302345474257)) (node (node (lf 2080595991) (lf 3162407) (lf 2080595991) (lf 2080595991)) (node (lf 11437260579666835947542) (lf 14630469649) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315497035) (lf 62129454243881))) (node (node (node (lf 1122439) (lf 139104127590605) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 3424597) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570860085) (lf 125356808634426) (lf 68723570860085) (lf 68723570860085)) (lf 6376054807)) (node (node (lf 3422773267) (lf 9445818464107209818288) (lf 3422773267) (lf 3422773267)) (node (lf 129204227498147) (lf 3473785) (lf 129204227498147) (lf 129204227498147)) (node (lf 1581121) (lf 136354877866086) (lf 1581121) (lf 1581121)) (lf 68725718556749)) (node (node (lf 828746454143238280) (lf 3350935) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 91882494649641645491191824) (lf 12080021511) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8412670172895966150788) (lf 7181459523)) (node (node (lf 8191210140627843104918) (lf 3178801) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772813337) (lf 92369177608216) (lf 31339772813337) (lf 31339772813337)) (lf 8707854109071898132676) (lf 128108608659625))) (node (node (node (lf 368669) (lf 7584210991) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 3277149) (lf 127005875298467) (lf 127005875298467)) (node (lf 139101174472891) (lf 138551351017536) (lf 139101174472891) (lf 139101174472891)) (lf 8120967253)) (node (node (lf 83418980732527781374738436) (lf 2072795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315267629) (lf 3473791) (lf 7315267629) (lf 7315267629)) (lf 106115691323553) (lf 139103053717709)) (node (node (lf 102815008776339) (lf 3211535) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959873587) (lf 15033171975) (lf 3959873587) (lf 3959873587)) (lf 44535120453701) (lf 129757943210180)) (node (node (lf 123708011454621) (lf 3211577) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524816023577) (lf 98967321215016) (lf 66524816023577) (lf 66524816023577)) (lf 13893198023) (lf 61030211084331)))) (node (node (node (node (lf 286739) (lf 62129722712109) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3178821) (lf 29139809902627) (lf 29139809902627)) (node (lf 136902151184553) (lf 12080300084) (lf 136902151184553) (lf 136902151184553)) (lf 1080987069898653840)) (node (node (lf 647199) (lf 1974385) (lf 647199) (lf 647199)) (node (lf 89464347826477860678565896) (lf 3506535) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356244535) (lf 14630469718) (lf 35738356244535) (lf 35738356244535)) (lf 52232909905995)) (node (node (lf 47832447049751) (lf 25636487262) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449485359) (lf 1089608) (lf 7449485359) (lf 7449485359)) (lf 5570601027) (lf 123160269275294)) (node (node (lf 10805813397) (lf 3277083) (lf 10805813397) (lf 10805813397)) (node (lf 103366442524836) (lf 12214255633) (lf 103366442524836) (lf 103366442524836)) (lf 120410416455883) (lf 130857454854342))) (node (node (node (lf 172037) (lf 132507057873101) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 3244363) (lf 99517413531813) (lf 99517413531813)) (node (lf 11584834534455804051482) (lf 125356540198966) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 46734814781461)) (node (node (lf 663569) (lf 141303419363505) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (node (lf 106115691405495) (lf 126458870415456) (lf 106115691405495) (lf 106115691405495)) (lf 68725987057755)) (node (node (lf 2214797333) (lf 1157563659344281824) (lf 2214797333) (lf 2214797333)) (node (lf 16040583343) (lf 16107217008) (lf 16040583343) (lf 16040583343)) (lf 55531042054213) (lf 1013431976714698912)) (node (node (lf 6375596055) (lf 3375401) (lf 6375596055) (lf 6375596055)) (node (lf 105015777091751) (lf 15301640209) (lf 105015777091751) (lf 105015777091751)) (lf 6241755205) (lf 66528037642341))) (node (node (node (lf 40134926082057) (lf 8855504637150434525356) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 3473751) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738221977629) (lf 136351925076026) (lf 35738221977629) (lf 35738221977629)) (lf 12617996332616565440534)) (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 3219847) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 11806208975238779568176) (lf 138554169589866) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 123709890978005)) (node (node (lf 32437673631771) (lf 3514795) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607919) (lf 12482723847) (lf 132504104607919) (lf 132504104607919)) (lf 56629748359235) (lf 59930430972003)) (node (node (lf 53330676293663) (lf 3375413) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524816023607) (lf 105563317338136) (lf 66524816023607) (lf 66524816023607)) (lf 6376005711) (lf 136905372803301))) (node (node (node (lf 1286289) (lf 7449960527) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 3342687) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139100906021037) (lf 15033172040) (lf 139100906021037) (lf 139100906021037)) (lf 8120868889)) (node (node (lf 117108525670547) (lf 1794235) (lf 117108525670547) (lf 117108525670547)) (node (lf 90673421238059478307651620) (lf 1089543) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197728441) (lf 9298154428528259072156)) (node (node (lf 981886983952629915) (lf 3326223) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3959840787) (lf 15435874311) (lf 3959840787) (lf 3959840787)) (lf 44535120453641) (lf 1062977070777794724)) (node (node (lf 8265006124671624773776) (lf 3440955) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 101717107974313) (lf 11274879016) (lf 101717107974313) (lf 101717107974313)) (lf 16040714439) (lf 61030076801099)))) (node (node (node (node (lf 1204357) (lf 68726792478797) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3342661) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150449853405433594024) (lf 126455917625396) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 5704933395)) (node (node (lf 1433745) (lf 62129856913489) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 3441003) (lf 101716705222823) (lf 101716705222823)) (node (lf 35738356211743) (lf 15704342614) (lf 35738356211743) (lf 35738356211743)) (lf 12765570287955625000986)) (node (node (lf 100615582834835) (lf 210014103650366) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 1089622) (lf 4228243495) (lf 4228243495)) (lf 5570650179) (lf 53332690051153)) (node (node (lf 14832345237) (lf 3277089) (lf 14832345237) (lf 14832345237)) (node (lf 846777897163456660) (lf 12885426193) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314784459) (lf 130857387475110))) (node (node (node (lf 1220741) (lf 130307900350637) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 3359055) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819341499) (lf 136351656640566) (lf 12819341499) (lf 12819341499)) (lf 121510330671253)) (node (node (lf 1712273) (lf 141303419347153) (lf 1712273) (lf 1712273)) (node (lf 58827831861283) (lf 3424627) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691372703) (lf 138553498501216) (lf 106115691372703) (lf 106115691372703)) (lf 51133398294557)) (node (node (lf 88520954929301) (lf 3162371) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688745) (lf 16912523388) (lf 62125695688745) (lf 62125695688745)) (lf 97926681115943859833552900) (lf 1153045214430625952)) (node (node (lf 12819112095) (lf 3506473) (lf 12819112095) (lf 12819112095)) (node (lf 104465954168998) (lf 15704342545) (lf 104465954168998) (lf 104465954168998)) (lf 13758980293) (lf 66527500738601))) (node (node (node (lf 684626317392527492) (lf 1957999) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 3277145) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570810925) (lf 12885606464) (lf 68723570810925) (lf 68723570810925)) (lf 5839167513)) (node (node (lf 29138736029715) (lf 206716307046456) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064422562) (lf 3441021) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208974138999439392) (lf 121510733455565)) (node (node (lf 50031738707987) (lf 3227913) (lf 50031738707987) (lf 50031738707987)) (node (lf 7084346957107568115856) (lf 589831) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687883331) (lf 13134568226422340206628)) (node (node (lf 87045020344130017658339344) (lf 3506485) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35737953542185) (lf 119856968712216) (lf 35737953542185) (lf 35737953542185)) (lf 7449731147) (lf 1117024664621465828))) (node (node (node (lf 1417349) (lf 110620845065368920025317422) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 3195235) (lf 26940786663461) (lf 26940786663461)) (node (lf 139101174472885) (lf 16107044936) (lf 139101174472885) (lf 139101174472885)) (lf 8120770585)) (node (node (lf 117110136316053) (lf 208915598770268) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 10201636888) (lf 15906218155) (lf 15906218155)) (lf 106115288670369) (lf 53332690034719)) (node (node (lf 4093878299) (lf 3178773) (lf 4093878299) (lf 4093878299)) (node (lf 33538930286629) (lf 16107044871) (lf 33538930286629) (lf 33538930286629)) (lf 5436416009) (lf 61029808365607)) (node (node (lf 6644080675) (lf 3309885) (lf 6644080675) (lf 6644080675)) (node (lf 106115288719513) (lf 123156577386536) (lf 106115288719513) (lf 106115288719513)) (lf 62127843434569) (lf 13355938164705535475754)))) (node (node (node (node (lf 1335431) (lf 62129722662957) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 3342663) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1531963) (lf 138550545711156) (lf 1531963) (lf 1531963)) (lf 6107586627)) (node (node (lf 1695879) (lf 13577312605488510992432) (lf 1695879) (lf 1695879)) (node (lf 128105521225897) (lf 3342701) (lf 128105521225897) (lf 128105521225897)) (node (lf 34638576148527) (lf 123159932829786) (lf 34638576148527) (lf 34638576148527)) (lf 14967087323)) (node (node (lf 819742003801809030) (lf 141304224751809) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879702695) (lf 15033475168) (lf 11879702695) (lf 11879702695)) (lf 13624713411) (lf 6510321697)) (node (node (lf 2214846491) (lf 3195173) (lf 2214846491) (lf 2214846491)) (node (lf 31339772698647) (lf 14227767313) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 57731273498697))) (node (node (node (lf 73735) (lf 132507057823949) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 3342673) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738222026805) (lf 116560715481146) (lf 35738222026805) (lf 35738222026805)) (lf 120960574849172)) (node (node (lf 3422724115) (lf 132506789224625) (lf 3422724115) (lf 3422724115)) (node (lf 10994736881380318601250) (lf 3375481) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 864796144299327646) (lf 136354743648356) (lf 864796144299327646) (lf 864796144299327646)) (lf 68725987057749)) (node (node (lf 101715631349909) (lf 3227907) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446957) (lf 10200743943) (lf 62126769446957) (lf 62126769446957)) (lf 125908377247941) (lf 6778806307)) (node (node (lf 14966579355) (lf 3244331) (lf 14966579355) (lf 14966579355)) (node (lf 104465886920854) (lf 16643981329) (lf 104465886920854) (lf 104465886920854)) (lf 15906513101) (lf 62129453998121))) (node (node (node (lf 630801) (lf 7584211047) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 3391835) (lf 127005338443943) (lf 127005338443943)) (node (lf 95509714816837451367415836) (lf 126456722931776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8120885321)) (node (node (lf 29139004497941) (lf 17181909176) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 3359103) (lf 4094009387) (lf 4094009387)) (lf 141300197744829) (lf 139103322218709)) (node (node (lf 120407194837147) (lf 3260685) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421747) (lf 704519) (lf 3691421747) (lf 3691421747)) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 123705863954585) (lf 3424567) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524279119913) (lf 128653061865496) (lf 66524279119913) (lf 66524279119913)) (lf 14027448523) (lf 1117024664621449384))) (node (node (node (lf 1679533) (lf 132507192058063) (lf 1679533) (lf 1679533)) (node (lf 57727649128485) (lf 3391845) (lf 57727649128485) (lf 57727649128485)) (node (lf 139100905971869) (lf 119860995244116) (lf 139100905971869) (lf 139100905971869)) (lf 12691900407449786056728)) (node (node (lf 7822230220957683957892) (lf 1711436585126035516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 12080685108) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595545776) (lf 6376087639)) (node (node (lf 6241394717) (lf 3293461) (lf 6241394717) (lf 6241394717)) (node (lf 11363464596172608782356) (lf 16912449543) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979623499) (lf 13208364209916567371814)) (node (node (lf 3422904355) (lf 3375425) (lf 3422904355) (lf 3422904355)) (node (lf 136901614297241) (lf 131952670539816) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192777) (lf 16040960235))))) (node (node (node (node (node (lf 155655) (lf 62129722712165) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 3547567) (lf 11476983971) (lf 11476983971)) (node (lf 136901614280873) (lf 105565196386356) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353741)) (node (node (lf 253959) (lf 1080995317913796782) (lf 253959) (lf 253959)) (node (lf 89464347790445215167578120) (lf 3408231) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9298010295745849426076) (lf 131955623329876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 51133398278219)) (node (node (lf 47832447000599) (lf 141304224522429) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719403) (lf 12885426181) (lf 3288719403) (lf 3288719403)) (lf 1597507) (lf 105784551419033653416149022)) (node (node (lf 10805813403) (lf 3162395) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447573) (lf 11275477032) (lf 103916265447573) (lf 103916265447573)) (lf 12175328513094859710530) (lf 131407277777063))) (node (node (node (lf 873787397950718084) (lf 110016382146554406048989228) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 3490121) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576115739) (lf 12214517814) (lf 34638576115739) (lf 34638576115739)) (lf 5704933397)) (node (node (lf 139273) (lf 141303419363565) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 3408241) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4228309039) (lf 136354072559706) (lf 4228309039) (lf 4228309039)) (lf 999920078253801626)) (node (node (lf 18143619768329) (lf 141303956250817) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452267) (lf 15704342533) (lf 16040452267) (lf 16040452267)) (lf 55530505150531) (lf 123709890896033)) (node (node (lf 4228112411) (lf 3211559) (lf 4228112411) (lf 4228112411)) (node (lf 11437233557518980268054) (lf 14630920282) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436448837) (lf 66527500755017))) (node (node (node (lf 1237127) (lf 139104127590573) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 3359063) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570860077) (lf 126456320278586) (lf 68723570860077) (lf 68723570860077)) (lf 5839052823)) (node (node (lf 5570256915) (lf 9445818464106941382832) (lf 5570256915) (lf 5570256915)) (node (lf 129205167038635) (lf 3506553) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356228145) (lf 138553901154406) (lf 35738356228145) (lf 35738356228145)) (lf 68725718556701)) (node (node (lf 828750302635278472) (lf 3416479) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 91882494649641645356941328) (lf 12080701492) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1026937276964839556) (lf 7181459491)) (node (node (lf 1318945) (lf 3211569) (lf 1318945) (lf 1318945)) (node (lf 66524279136309) (lf 98966247473176) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 136905372803303))) (node (node (node (lf 630813) (lf 7449960551) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 3342685) (lf 127005875364007) (lf 127005875364007)) (node (lf 103916399665325) (lf 14227767368) (lf 103916399665325) (lf 103916399665325)) (lf 6510256153)) (node (node (lf 99516071190675) (lf 2072763) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 3539327) (lf 4094009381) (lf 4094009381)) (lf 141300197744817) (lf 139103053717661)) (node (node (lf 120407194820755) (lf 3244303) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691405347) (lf 15033491552) (lf 3691405347) (lf 3691405347)) (lf 4899528773) (lf 129757943210148)) (node (node (lf 123708011454617) (lf 3277113) (lf 123708011454617) (lf 123708011454617)) (node (lf 66524279021593) (lf 100066832859176) (lf 66524279021593) (lf 66524279021593)) (lf 14966972619) (lf 59930565173323)))) (node (node (node (node (lf 548883) (lf 68726792478821) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3195205) (lf 55528088969251) (lf 55528088969251)) (node (lf 136902151184537) (lf 119858847760436) (lf 136902151184537) (lf 136902151184537)) (lf 5839167571)) (node (node (lf 647215) (lf 62129856946281) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 3539303) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356244511) (lf 15033172054) (lf 35738356244511) (lf 35738356244511)) (lf 52232909905947)) (node (node (lf 84022336846697872777953286) (lf 25636487230) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3154468903) (lf 14227767301) (lf 3154468903) (lf 3154468903)) (lf 6644342851) (lf 122610177917086)) (node (node (lf 12684894365) (lf 3490077) (lf 12684894365) (lf 12684894365)) (node (lf 103366442524820) (lf 12215001142) (lf 103366442524820) (lf 103366442524820)) (lf 129206509478091) (lf 130857454854310))) (node (node (node (lf 303109) (lf 132507057873069) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 3293515) (lf 125905692598437) (lf 125905692598437)) (node (lf 11584834534455803985946) (lf 126456051843126) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6241820741)) (node (node (lf 1187977) (lf 132507191877809) (lf 1187977) (lf 1187977)) (node (lf 32438613270563) (lf 3539313) (lf 32438613270563) (lf 32438613270563)) (node (lf 106115691405487) (lf 128657893703776) (lf 106115691405487) (lf 106115691405487)) (lf 53332555816989)) (node (node (lf 1677893641) (lf 1157563659344281792) (lf 1677893641) (lf 1677893641)) (node (lf 8781505959783715651750) (lf 16643981317) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55531042086981) (lf 1153045214564941984)) (node (node (lf 6375858207) (lf 3408169) (lf 6375858207) (lf 6375858207)) (node (lf 105015777091735) (lf 15302008932) (lf 105015777091735) (lf 105015777091735)) (lf 7315497029) (lf 62129454227529))) (node (node (node (lf 79790579942186610048679940) (lf 9298240007368015970476) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 3490135) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311925) (lf 138550948364346) (lf 68723839311925) (lf 68723839311925)) (lf 6510272597)) (node (node (lf 10403111059) (lf 679987) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 3375485) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 11806208975238779568160) (lf 136355548954736) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 123709890977997)) (node (node (lf 50029725442067) (lf 3547567) (lf 50029725442067) (lf 50029725442067)) (node (lf 106114751766697) (lf 12483354682) (lf 106114751766697) (lf 106114751766697)) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 35736342732825) (lf 3391797) (lf 35736342732825) (lf 35736342732825)) (node (lf 31339772715033) (lf 10201137176) (lf 31339772715033) (lf 31339772715033)) (lf 7449747535) (lf 132506789388457))) (node (node (node (lf 1417361) (lf 7449960495) (lf 1417361) (lf 1417361)) (node (lf 8486322024707362447494) (lf 3490145) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139100906021021) (lf 15301640264) (lf 139100906021021) (lf 139100906021021)) (lf 8120967241)) (node (node (lf 117110136283283) (lf 138554170359994) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 1187845) (lf 11879686315) (lf 11879686315)) (lf 106115557105825) (lf 9298167940976408625308)) (node (node (lf 1286173) (lf 3424531) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 15436144742) (lf 1482805) (lf 1482805)) (lf 5436416069) (lf 1892455)) (node (node (lf 1335331) (lf 3506491) (lf 1335331) (lf 1335331)) (node (lf 101717107974297) (lf 116559507521576) (lf 101717107974297) (lf 101717107974297)) (lf 16040845519) (lf 61030076801067)))) (node (node (node (node (lf 1335429) (lf 68726792478765) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 3162439) (lf 55528357437477) (lf 55528357437477)) (node (lf 9150418326558640242840) (lf 128654940913716) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 6107619411)) (node (node (lf 1695889) (lf 62129722695761) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 3457387) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362592311) (lf 16107044950) (lf 4362592311) (lf 4362592311)) (lf 12765570287955624935450)) (node (node (lf 100615985504407) (lf 210014103650366) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468967) (lf 14630469637) (lf 7449468967) (lf 7449468967)) (lf 6644392003) (lf 53332690051105)) (node (node (lf 14832607389) (lf 3359011) (lf 14832607389) (lf 14832607389)) (node (lf 1499191) (lf 12886089792) (lf 1499191) (lf 1499191)) (lf 981897982156300482) (lf 1908841))) (node (node (node (lf 1351813) (lf 139104127639757) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 3457359) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685107371) (lf 138550679928886) (lf 12685107371) (lf 12685107371)) (lf 14765695172)) (node (node (lf 1204243) (lf 132507057660081) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 3473779) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 105015911309487) (lf 126459138850916) (lf 105015911309487) (lf 105015911309487)) (lf 68725718605901)) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446959) (lf 139271) (lf 62126769446959) (lf 62126769446959)) (lf 117111747289283) (lf 6913040483)) (node (node (lf 14966595743) (lf 3522857) (lf 14966595743) (lf 14966595743)) (node (lf 104465954168982) (lf 15704662122) (lf 104465954168982) (lf 104465954168982)) (lf 14832738507) (lf 57731139051561))) (node (node (node (lf 756683911430455428) (lf 62129856929895) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100616656707747) (lf 3293529) (lf 100616656707747) (lf 100616656707747)) (node (lf 68723570810909) (lf 119859653066816) (lf 68723570810909) (lf 68723570810909)) (lf 6510272585)) (node (node (lf 29139004465171) (lf 141303956185273) (lf 29139004465171) (lf 29139004465171)) (node (lf 1417261) (lf 3473789) (lf 1417261) (lf 1417261)) (lf 106115691421881) (lf 139103053766869)) (node (node (lf 10404224882845128286226) (lf 3178765) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855234388183685070992) (lf 1105992) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630687948871) (lf 13134550210374361710628)) (node (node (lf 87046200935750735069642768) (lf 3522869) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35737953542169) (lf 123155503644696) (lf 35737953542169) (lf 35737953542169)) (lf 6375989319) (lf 1080992019110461608))) (node (node (node (lf 1679493) (lf 132507192090855) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 3228003) (lf 31338833174565) (lf 31338833174565)) (node (lf 139101174472877) (lf 16643981384) (lf 139101174472877) (lf 139101174472877)) (lf 12691900407449786155080)) (node (node (lf 117110136348821) (lf 208915598770236) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 11274616837) (lf 11879686309) (lf 11879686309)) (lf 141300197695649) (lf 6510338135)) (node (node (lf 6241361947) (lf 3195157) (lf 6241361947) (lf 6241361947)) (node (lf 33538930286613) (lf 16107233392) (lf 33538930286613) (lf 33538930286613)) (lf 99135754491495030974873608) (lf 56631493189671)) (node (node (lf 2886000675) (lf 3211583) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184567) (lf 125355600674856) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192783) (lf 13355938164705535279146)))) (node (node (node (node (lf 1597575) (lf 68727060930637) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3375433) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638710399019) (lf 102266795671606) (lf 34638710399019) (lf 34638710399019)) (lf 6107586579)) (node (node (lf 1433759) (lf 111225344864161882050265136) (lf 1433759) (lf 1433759)) (node (lf 128104984289417) (lf 3285391) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638576148511) (lf 125358956118106) (lf 34638576148511) (lf 34638576148511)) (lf 14832853195)) (node (node (lf 819742003734659206) (lf 141304224686305) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819243183) (lf 15301640197) (lf 12819243183) (lf 12819243183)) (lf 13624729795) (lf 12986944728738600452128)) (node (node (lf 2214846487) (lf 3227941) (lf 2214846487) (lf 2214846487)) (node (lf 30239992635415) (lf 14228267092) (lf 30239992635415) (lf 30239992635415)) (lf 5436448843) (lf 57731273498665))) (node (node (node (lf 188423) (lf 132507057823917) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3227987) (lf 1368103) (lf 1368103)) (node (lf 68723839311931) (lf 12482953274) (lf 68723839311931) (lf 68723839311931)) (lf 120960574849172)) (node (node (lf 5570207763) (lf 9445818464107210014928) (lf 5570207763) (lf 5570207763)) (node (lf 96218878664867) (lf 3408249) (lf 96218878664867) (lf 96218878664867)) (node (lf 864796144299262110) (lf 138553766936676) (lf 864796144299262110) (lf 864796144299262110)) (lf 53332555767837)) (node (node (lf 6789122479188201341064) (lf 3260675) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446953) (lf 10201653272) (lf 62126769446953) (lf 62126769446953)) (lf 954875284410613892) (lf 7181492323)) (node (node (lf 12819095703) (lf 3260715) (lf 12819095703) (lf 12819095703)) (node (lf 1515577) (lf 16644186232) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 66527500509225))) (node (node (node (lf 237573) (lf 62129856897103) (lf 237573) (lf 237573)) (node (lf 127005875314855) (lf 3440987) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557187765) (lf 128655746220096) (lf 106115557187765) (lf 106115557187765)) (lf 5839069209)) (node (node (lf 46732801155093) (lf 16712007864) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 3383707) (lf 7315234859) (lf 7315234859)) (lf 106115691389105) (lf 123709890928797)) (node (node (lf 102814874558611) (lf 3293453) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959857203) (lf 1106006) (lf 3959857203) (lf 3959857203)) (lf 113263053914246) (lf 130307766132901)) (node (node (lf 123708011454623) (lf 3473719) (lf 123708011454623) (lf 123708011454623)) (node (lf 66524279119897) (lf 131951596797976) (lf 66524279119897) (lf 66524279119897)) (lf 14027448519) (lf 1925227))) (node (node (node (lf 918828892453732484) (lf 132507192058031) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57728185999397) (lf 3424613) (lf 57728185999397) (lf 57728185999397)) (node (lf 7084401006900703232156) (lf 123159530176596) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12691900407449651839000)) (node (node (lf 1237015) (lf 17249050845) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 12214255621) (lf 15906218149) (lf 15906218149)) (lf 9445602264933595545760) (lf 6376087631)) (node (node (lf 4093878293) (lf 3211543) (lf 4093878293) (lf 4093878293)) (node (lf 11363446580124630417428) (lf 16912539772) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 50033081278531) (lf 13208337187768711561254)) (node (node (lf 6644129827) (lf 3408193) (lf 6644129827) (lf 6644129827)) (node (lf 106115288703145) (lf 136350717116456) (lf 106115288703145) (lf 106115288703145)) (lf 101553310987325458780586000) (lf 15906726059))))) (node (node (node (node (node (lf 286727) (lf 68727060930667) (lf 286727) (lf 286727)) (node (lf 93469629776035) (lf 3391811) (lf 93469629776035) (lf 93469629776035)) (node (lf 136901614280857) (lf 12080185396) (lf 136901614280857) (lf 136901614280857)) (lf 1008921229322190992)) (node (node (lf 647175) (lf 1080995317913600174) (lf 647175) (lf 647175)) (node (lf 89464347826474012186542088) (lf 3424615) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9298023808193998979228) (lf 136353669906516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 51133398278171)) (node (node (lf 30238650327059) (lf 1153060608667254972) (lf 30238650327059) (lf 30238650327059)) (node (lf 3288719399) (lf 12885991488) (lf 3288719399) (lf 3288719399)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 10537361557) (lf 3195163) (lf 10537361557) (lf 10537361557)) (node (lf 101716973625493) (lf 12080021521) (lf 101716973625493) (lf 101716973625493)) (lf 12175328519692063703115) (lf 128108608413863))) (node (node (node (lf 1089541) (lf 110016824881924623630434348) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 3162443) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638576050203) (lf 119858981978166) (lf 34638576050203) (lf 34638576050203)) (lf 51132995625029)) (node (node (lf 270353) (lf 132507192107217) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 3441009) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4228309023) (lf 138553095848026) (lf 4228309023) (lf 4228309023)) (lf 1810525)) (node (node (lf 2214797335) (lf 141303956119745) (lf 2214797335) (lf 2214797335)) (node (lf 12819226791) (lf 15704563818) (lf 12819226791) (lf 12819226791)) (lf 55531042021443) (lf 141302345474209)) (node (node (lf 6375596059) (lf 3227943) (lf 6375596059) (lf 6375596059)) (node (lf 11437260579666835849238) (lf 15033171985) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241787981) (lf 66527500754985))) (node (node (node (lf 1368199) (lf 9298240007368016167116) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 3408215) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570860061) (lf 128655343566906) (lf 68723570860061) (lf 68723570860061)) (lf 52232641470535)) (node (node (lf 82814444134824463330082835) (lf 9445818463007429755056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167055019) (lf 3539321) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738222010417) (lf 131957099724906) (lf 35738222010417) (lf 35738222010417)) (lf 105180088500219139439820828)) (node (node (lf 828750302635262088) (lf 3449251) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751783081) (lf 12214255623) (lf 106114751783081) (lf 106114751783081)) (lf 1630279) (lf 106993846205060452603936802)) (node (node (lf 35736342749213) (lf 3309873) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737953558569) (lf 100065759117336) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 132506789404841))) (node (node (node (lf 630829) (lf 61030076833871) (lf 630829) (lf 630829)) (node (lf 6715398561535624495238) (lf 3211615) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 103916399665309) (lf 704584) (lf 103916399665309) (lf 103916399665309)) (lf 8120868937)) (node (node (lf 117108257235091) (lf 1925339) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 57349) (lf 7315234853) (lf 7315234853)) (lf 141300197744801) (lf 8265136760400524181660)) (node (node (lf 837756402579759250) (lf 3260687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691405331) (lf 15301640199) (lf 3691405331) (lf 3691405331)) (lf 40136939708425) (lf 127558718357668)) (node (node (lf 7084274890716363292816) (lf 3359035) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 94300641436780481776779288) (lf 102265856147496) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 16040714443) (lf 59930565173291)))) (node (node (node (node (lf 548899) (lf 59930565189709) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 3227973) (lf 29140078338083) (lf 29140078338083)) (node (lf 136901614182553) (lf 123157382692916) (lf 136901614182553) (lf 136901614182553)) (lf 6107603027)) (node (node (lf 9961593105864873607174) (lf 62129856946257) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 3359083) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592315) (lf 15301640278) (lf 4362592315) (lf 4362592315)) (lf 50033349713947)) (node (node (lf 84023517438318590189256710) (lf 25636356158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243499) (lf 14228168788) (lf 4228243499) (lf 4228243499)) (lf 5033746499) (lf 1843297)) (node (node (lf 14832378013) (lf 3178785) (lf 14832378013) (lf 14832378013)) (node (lf 101167217803412) (lf 12482723857) (lf 101167217803412) (lf 101167217803412)) (lf 120410282221763) (lf 1071984270166769830))) (node (node (node (lf 565253) (lf 139104127639781) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 3342667) (lf 125906229469349) (lf 125906229469349)) (node (lf 11584825526706189451290) (lf 128655075131446) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6241820693)) (node (node (lf 1319057) (lf 141303419347177) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 3359091) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115691405471) (lf 131956428636256) (lf 106115691405471) (lf 106115691405471)) (lf 51133398294605)) (node (node (lf 3825410069) (lf 1157563659344150720) (lf 3825410069) (lf 3825410069)) (node (lf 1450033) (lf 16644087928) (lf 1450033) (lf 1450033)) (lf 97926090784102505085681668) (lf 9445746397716005126304)) (node (node (lf 10805829787) (lf 3424553) (lf 10805829787) (lf 10805829787)) (node (lf 101717107859607) (lf 15435874321) (lf 101717107859607) (lf 101717107859607)) (lf 7315628109) (lf 62129454227497))) (node (node (node (lf 79791760533807327459983364) (lf 9298226494919463764140) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 3178841) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723839311917) (lf 12885491776) (lf 68723839311917) (lf 68723839311917)) (lf 5839167561)) (node (node (lf 84672462880915) (lf 203416228479026) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064430763) (lf 3391869) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 11806208975238779502624) (lf 138554572243056) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 139103322218715)) (node (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607917) (lf 12885426183) (lf 132504104607917) (lf 132504104607917)) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 53330676293661) (lf 3424565) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524279136297) (lf 116558433779736) (lf 66524279136297) (lf 66524279136297)) (lf 5302214727) (lf 136904835899561))) (node (node (node (lf 1679505) (lf 7449927759) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 3514795) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557138605) (lf 15435874376) (lf 106115557138605) (lf 106115557138605)) (lf 6510157849)) (node (node (lf 99516339658901) (lf 2072701) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 1089553) (lf 11611234469) (lf 11611234469)) (lf 141300197728433) (lf 1826911)) (node (node (lf 2214830107) (lf 3473683) (lf 2214830107) (lf 2214830107)) (node (lf 33538661834789) (lf 15704342535) (lf 33538661834789) (lf 33538661834789)) (lf 44535120437257) (lf 61029942616163)) (node (node (lf 2617548835) (lf 3522875) (lf 2617548835) (lf 2617548835)) (node (lf 136901614297269) (lf 11274993704) (lf 136901614297269) (lf 136901614297269)) (lf 8781650092566125297862) (lf 58830516477995)))) (node (node (node (node (lf 1597573) (lf 68727060930661) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3211591) (lf 55528894308389) (lf 55528894308389)) (node (lf 9150449853405433495704) (lf 131953475846196) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 5839151171)) (node (node (lf 1302663) (lf 62129722499121) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 3195245) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592303) (lf 16643981398) (lf 4362592303) (lf 4362592303)) (lf 12765561280206010400794)) (node (node (lf 100615985488019) (lf 141304224751857) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 14630821978) (lf 7449600047) (lf 7449600047)) (lf 97322144410151951708749891) (lf 6510338129)) (node (node (lf 8117414157133615939732) (lf 3457315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638441930791) (lf 589841) (lf 34638441930791) (lf 34638441930791)) (lf 1053955576194228418) (lf 62129454243941))) (node (node (node (lf 1613957) (lf 139104127639725) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 3178833) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 855787295844155546) (lf 105565599039546) (lf 855787295844155546) (lf 855787295844155546)) (lf 14765695124)) (node (node (lf 1543675923) (lf 141303419314385) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 3539315) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 105015911309471) (lf 128658162139236) (lf 105015911309471) (lf 105015911309471)) (lf 68725718605853)) (node (node (lf 101715094462613) (lf 3195139) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737416605737) (lf 1187847) (lf 35737416605737) (lf 35737416605737)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 10671579287) (lf 3162411) (lf 10671579287) (lf 10671579287)) (node (lf 101167352037526) (lf 16107044881) (lf 101167352037526) (lf 101167352037526)) (lf 14027432133) (lf 66528037642313))) (node (node (node (lf 237585) (lf 7584211051) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 3342681) (lf 127004935774371) (lf 127004935774371)) (node (lf 95507501207548606221221916) (lf 123158187999296) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8120967255)) (node (node (lf 46731190509587) (lf 17181909224) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703019) (lf 3506557) (lf 3288703019) (lf 3288703019)) (lf 106115691421873) (lf 121510733455517)) (node (node (lf 10404368998033204142098) (lf 3195149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855301943827497320592) (lf 14227767303) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 98530627489893313900199942) (lf 13134568224772871192612)) (node (node (lf 123705863954589) (lf 3359031) (lf 123705863954589) (lf 123705863954589)) (node (lf 66524816023605) (lf 125354526933016) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 1117020816129425576))) (node (node (node (lf 1417373) (lf 132507192090831) (lf 1417373) (lf 1417373)) (node (lf 31339370061863) (lf 3260771) (lf 31339370061863) (lf 31339370061863)) (node (lf 139101174472861) (lf 16912449608) (lf 139101174472861) (lf 139101174472861)) (lf 12691792315561036808216)) (node (node (lf 6641530511650192507012) (lf 208915598639164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685025453) (lf 11275378728) (lf 12685025453) (lf 12685025453)) (lf 141300197630113) (lf 6510338127)) (node (node (lf 2214830101) (lf 3227925) (lf 2214830101) (lf 2214830101)) (node (lf 33538661720085) (lf 16643981319) (lf 33538661720085) (lf 33538661720085)) (lf 50032947060803) (lf 61029808136231)) (node (node (lf 3422871587) (lf 3277119) (lf 3422871587) (lf 3422871587)) (node (lf 101717107875993) (lf 126455112319016) (lf 101717107875993) (lf 101717107875993)) (lf 62127843418185) (lf 13355929156955920744490)))) (node (node (node (node (lf 1335443) (lf 68727060930605) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 3408201) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638710399003) (lf 105565330604086) (lf 34638710399003) (lf 34638710399003)) (lf 102157552558725185994768402)) (node (node (lf 1695903) (lf 13577312605488510795824) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 3309935) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4228341815) (lf 126458467762266) (lf 4228341815) (lf 4228341815)) (lf 14967070923)) (node (node (lf 1253401) (lf 141304224686273) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 15301910628) (lf 16040468655) (lf 16040468655)) (lf 111063963566275) (lf 123710025113761)) (node (node (lf 4228128799) (lf 3309861) (lf 4228128799) (lf 4228128799)) (node (lf 34638307581975) (lf 704529) (lf 34638307581975) (lf 34638307581975)) (lf 5167996997) (lf 66528037642343))) (node (node (node (lf 319495) (lf 139104396091597) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 3375445) (lf 30239321546787) (lf 30239321546787)) (node (lf 33539064504365) (lf 119859250413626) (lf 33539064504365) (lf 33539064504365)) (lf 6376054867)) (node (node (lf 1812127763) (lf 9445818464107210014896) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 3424633) (lf 102816082665643) (lf 102816082665643)) (node (lf 864796144030826654) (lf 128658296356966) (lf 864796144030826654) (lf 864796144030826654)) (lf 68725987057741)) (node (node (lf 720660063086346376) (lf 3293443) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 91880723694654925561987088) (lf 11274616839) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1026932878448541828) (lf 6913024067)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (node (lf 35737953558581) (lf 16912449553) (lf 35737953558581) (lf 35737953558581)) (lf 15906480325) (lf 132506789404901))) (node (node (node (lf 368645) (lf 62129856897071) (lf 368645) (lf 368645)) (node (lf 100617059360931) (lf 3490139) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (lf 8120885273)) (node (node (lf 46732801187861) (lf 140754200363192) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 3408255) (lf 3288703013) (lf 3288703013)) (lf 106115691389089) (lf 139103322218701)) (node (node (lf 120407060603027) (lf 3326221) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557187619) (lf 14630469639) (lf 3557187619) (lf 3557187619)) (lf 126457193447558) (lf 128108474179749)) (node (node (lf 106113677893785) (lf 3522871) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737953443865) (lf 136349643374616) (lf 35737953443865) (lf 35737953443865)) (lf 14966989007) (lf 61030211084387))) (node (node (node (lf 253969) (lf 131407411994831) (lf 253969) (lf 253969)) (node (lf 57728186064937) (lf 3457381) (lf 57728186064937) (lf 57728186064937)) (node (lf 9298023808194401697964) (lf 125358553464916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1794139)) (node (node (lf 30238247673875) (lf 17249050813) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906349229) (lf 12214902838) (lf 15906349229) (lf 15906349229)) (lf 9445602264933595480224) (lf 6376087583)) (node (node (lf 6241361941) (lf 3227927) (lf 6241361941) (lf 6241361941)) (node (lf 11363464594523139899412) (lf 10200743953) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979639883) (lf 13208364209916567142438)) (node (node (lf 87650737709102135901454371) (lf 3440961) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115288703129) (lf 138549740404776) (lf 106115288703129) (lf 106115288703129)) (lf 101553901283135817486237712) (lf 16040943819))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x15446bf8e450ef936ce42d8d669a6b2cb46d98e0b15e234d457c88db005a00ac1fd840d081e2bf45828af506b60df44e68945135a235c01680290f2a37926d9cb2d1a6a2be407e8b111b66393c58c89271232248c5828b311652376c2448495076a2bf272ecad1135936ce69a8af91c162bc4016802b07f6103420788d515fa2c1457a835b06fa272c4a78adb092a36cc486823d048e214c3c68b209cb71bd472b4e5986b62bf272bc495121d39560168029048e1ea41434a499582292269bcd37050d34d67058af11a6a3932522cadd148934d65888d351ca72c144938e509a6b382c5788d351c9b101c46d4d35962203f47268afd1a6a394658c8e4f8caa2c22726cb110c8600b40148495121e2b6c4a789ab14f239343ca8e4316520e7c57a8de59bca0a1a726ce0b15e2392e20388dc9c932c34723c64f161136be19e828a873f1e543e787c912922c74590839f0e6a216c6d78d7e9c8b355c53c4e438f2a1f143e58a7f9c862c824a4c7950f9e1f2458e8b211afe216c53f890d12922b8a721cd7f163927de04784a912ce2a744fb4e41847a1dfa71fc22f0f9a1d9271ec5510ef138ee11787cd10521d92700c5cb1c01369e1fe8da69c7325345634e37868e13e271ac45d071538ce1fe835109f125ae5358943811e250c4b54e31888610aa70ace25121534d64918b2912322cc4017802d005237546b083ef11ba122411e87951b6e2bd41438d35135a2c844a287c114f63852717c35b06f938b61f788dc9c17382c5884e2b907601f24dac94d136938a6437890a935f2b044d74e27921e38966c58a789c47387447b4d7f805e00b46bf4e21907e21040c5807c9c3f20ec4634df9907e37e270ecd03139d386e42d8e198e6a1de270bc7350ef9385658e88170eb1384e39a885b0f2e1dea708c4ab0769383e12e878c9c1b1bd44874e0b8cba2c22704c3270145381e3e288d69c0b0fbc46d4e039bfa27f2700c5cd121537fe20088da9bfb2b444e64def9bde242a6fdcad114f537e6420807c9bef340442d8d689beb35c4486478190ca1e026f9c9d715ba27ea6f8c947157d37be6c68d009bdb270c4c2cac9130937ae0e084be9bd3243c2eb890c9bcf023c0ab8963130f2b2c4c34de58f2a00b4014824705162c8419e87c51651378e6b289ca9bc321844854ddf88e60fa427e4ddd86a214026edc02d005611341c089cb139a376c4e749b19362132c4a48a009b6f1e5412e87cf16422c745848db70aa21cd45718a890ef9376e4a78945128e2b6c4fe8ad3121a132c44888f49bb32b0c544877a9baf14ec03e4dd587de0ed26e9c43d11ed37464a489b09b9f233c4e58add155d3736422807c9b971f246e4c40b11b1371e4e5894f15b6242a6e2c2030599370e377890a9b8323dc6dfcabd1b7b2b445674dbb924e235a6dccd8b139534d6016802907de237446d87951b6e0a1c69a8ada9b6f248c486885b165136d620088d89b6700b4015835b06fa0e846d8cd11139536be53d877b1b5b25145424dab8de2243a6d4c3e9076935f66be89b09b4f0d442814da590a61e326d1c8531219368621d84289b3f25344ea4d9d8dde24526cdc47500f9366655e8ad1139a0df26cbc3eb076d365648d88da94832b445204d93880a23726c8cd2913a1363e39e88650ef1363655d8d8b95ba2b6a6c4c8171639361e6ab8aba9b0b2afc5608aa69b071aac47b4d818a9e1de26bfc7350ea935f65558ac29af7123c26549a79572269a6bcc91b1aef0fd446c4d758852279e4a789e69ae700b4015837c93670fd446d494b929626ca512c7c111ad252e4a58a249ae32b045704d6f8802249446c4a19957228626b6c73d119d35ae6b28aba9ad32aec6b3c94f15b62432698cd31139935964a78adb121d358e3078b0c9ac30fbc1db4d5f9246235a6aec98b137b2a744de4d5b86ba110c1bc4d5986b60f04123837d0efa272c6abcadd1505355629587549aa71cd43a94d5188de01f26a7c60f119d35361ad8adb15c2253c4a389cb13f6276c1bd84cd02420e8a6a5c305056935263b387650b7e20f403e4d478ece1d942df853c9a7317ac69c4d458e6e20143f94d4390f6028a6a0c737101a1fc269fc737101a342c3f88d3d959a34ee56e8a8e9a730cac0514d37950634d656e89aa9a6729ec698cad1157934be1d0877b1a5b2774544caab151134ae125824d1a1334240084d29929229fa693c1050745349612383a09a4725144e6837a927324e406c8937002134864b18d1f80d2347649c89569a3721543bd4d199266004268bc01100d224cc56489549a2b0e84689cabb1a232b744eb4835906e20d403e4d0f893e2432686c8171a17113447a4d09811e24dc56589629a0f258c0474d0591e6340e4a38ad29a031e7c4694cff84ba1e4267ec7ab11a533ee076863899f308841c74cf781e618e267acc130f3e305a670cce119bd33b61eb8c1e99c33384676822f19e7307c678c3e117c933be640879f190933b667083cf079608bc5f44ceb81ea03cc03e8b81171a0f245ca4ce999ca3234673c66d18cd339632b865b18d5338e610865b184933861de838b19bf337460f83d7180133761e283cb1809336e66d8cbb19861e5c6664cdb99b632d43cf8cb899b71e643d58cc099af323c32b8ca899a7334c66b8cd998f2195c63e4cd78cc633563288c8c99a7321c64b864d1961) (ReplayFast.packedGroup 6 0x2606047810d12ce2a744c04f8986ba0de27c3ca8715822b847674f85901a23ca7c1c33d11453e063cb87509eff2e645d08f7f00d5290e5608a429eff1b2c3278b9c8dcf22643738aa49efb2b0453e49839582260a77bcef715c53dee24a8f749ef324947034f77924a37fa7bac35b1d120efc7af4f738f9623727b5c8171c363cc44794a21958228827b3c73d10ca3c1a7afcad31dfe0e8a4efca0513bd3bde5448778974b08bc14f46eb893e0e8a373cad11ecd01ae77580b3015e01ac0378ba5173a1b9c3758f5f1dee2ef27abc21706f93d566c6890a9e5b3d544874eed8bf63cb26b8c8cf121635c45594ba597422e9436d8f5717512e967768ba51dd602cc057806b00de1a9c37487311e6a2ef47b58ba09ee31bec3254f6b97822eb4491892717722e5440b86fb1ed623ca7b7c48907653db63e0878c9ddb2e945d08eeb016602bc035806f1dda1ba439886fb1e6a2ef4491892717722e547b68f6b959a2b7456d890f1dba123c7b54f6d9dd602cc057806b00de3bb437487311e6a2ef44938b9512462ee45e086a71ba63d0c7b5cf6917213cd679a8ba09ed323a45da4f67959e23ca776ceed17313d764868f559b1a234a776ceed177a3d545d486db0cce2e727aac66d17793bd642b8f2b1db93bb65d28eeb016602bc7aa8bb911c22ed47ae87950f821f3c5cc8bb1170a1cf442a8f5f175217ec7b388db17722e642fd87cf170a1f045d887950de2242c5708ae315822aac5438aa91dea22845c6833d1dd93d9e48d8b950de2242c19e8f6595c63d8e4508f6195562aa27afc9190e613d7646b89191eb72ea45cc865517413d663d08e3c9deb1e543e78ef50ef53d5e32a8b989eab20e405980b1122e1f2c4634f53845e1f0c3b34f51891e24327a7c8051e9b1cdc3a94f4b8f861d8a7a4c8cb074125964b2808e9e8f1efc3b14f45893e0d8c4878f01074529b65378a6c9e87201c4794f4193fa133279fcd3d0fe53cf629c87838ec61e0c28f4f3b815e02b42038f249cbb39745674f3990061d9279bc44311ed3cd632d8b989dd73bac04a80910e161b2c3864d0599fa205c6824f339dfa1dfa798cd5715993cbe56c8d9f06f13cb64858f2b91323ca656d8f2795ba2a8a792c0f3028d3c8e6db88f69e4323cc78fcdb712153c7668288d29e37215478cc73d0ef13c5e1ad83789e2303447884f1581da0e42789c41301e6105a788c5210c713c3e10b8d529e1b216c4854947950e251c570890a9e17200c3a84f0981ba0df2783c2470ef53c161ad8dad848e233c3bd8dad15613c0e24a8e5707423c065708eff9582276a77ecae11df72b045434ef9842e0de46c88d548ae715cc4514ef78cce2e6277ac24717093bce21c88f69de3085c1c04eef867a0a22776c3f517293bae5ce8ee99742193c5cc4ee7948a2aea772c33d11353b8e6d883a29dc302c40568edf87f239e276ec8571215385639b880510ae38543a94edb880a236276ccd330ea53b5e13187929dab098c3c84ed3891e36aa501cae5099a25364a68a029da3215c767c6f512153b366818eac9d970d6c764c49507413b1e1b183a29d8b09cc44d4d039a0629f2761c3ef07153b062fd88989d7f17ec4514ebd8a521d4275dc61712693ae640688fa9d6f041475ac48b07453ace35d88f29d6324744834eaf8f8a245c46c4ead901a23d2755c49507453aa624a8ea787423a966fa89da9d471cdc40287ab0ea124de56589369d4317ec42b88989d3f07442694d219a42023a74ec10507493a6e1ad83a29d33072c24984d09d2f036c1bd4e9590ca1dea749c43b09993a461eb835d08760de24aac95500d13a3e42b8bb89d1b12244864d059a0a2afa745c7b11a3314ac3a84935926a3462744c44d11ed3a1e06e837a9d0b14ac741c7511d03341453e4e7f811e21cc4b48a69153d39f615782b30d261a440a781530b0215ec68b4a279b221d4a488c48f1221150e5648a268903146c2d9854288ff120403b847e929f23dc566894f15b6343a73dc37d06fe0ef421c85029c3f181470f4e7984ba0a9a6cdc4771b3539de2dd85b70ec539d643e82610f1939ce1f883b29ce3078c370872c9cdf16f429e4e6d8f521e746364e6b8b7a150a731ce631cd339a45f587af18d939a63dd87ad17e9399e43e88c49cc7398c65c4e658f2a00d401b8b0b0f6a1d9c58f4e6398e61ed45fd4e619cbe31bc3da8bf69cbf1e6c3ce8bea9cb323ec5668a8f929e2a3c55787f10d16233a729c40903ca0512728c4730719393e72c837c9a8721f46a14e479586234a71cc853121527564ea8e3911a5288e5558a229c1712244874d35893e383250fc4951219273611e878c9293101c46c439b965a34d41cd8945877a236a1cfc23d076d0e6e69a8b2d07360ef407e802f005a00ac0148ddb0f2a252458289271236249458c8b3116520e7c57e8e1116020d74221837f139a251450f8b090bf615d43228b10873f0f041cf8af492931e541e98af50f9e1f243e88b1d16422c245948d7f14f629f44a28947154a2b4c6868b3112322c6442d85fb114213144a44de59b6e23ca6edc3bd11b936de6c58acc95db2c347238b1087372be469a8b2d1622394c1de88dd1c162bc407e8aed15d2009c1cd8afd1baa35842448db7161201540a180f30c9e2c326dbc23d1b6e39421cdc79507360f1c57a87cf0f922c745908b090e6a)) (q (ReplayFast.packedGroup 6 0x4410e893315922662567c8cb06ca086c3a94abf83a20f542664ab180f6121a543c9251fe12a0e63c8a7b8caa31924b1c9631fe5275e0f2873292c7275c4b18dca94233ca448649db95a22ac46b649d7942232044b18a830956308c5ac8b9d095a12bc05185c509122a1c63e8603159e321c7ed8adb08120ff45e78c0906b6275c6fa89db0746041463c49d786b60d446408b9b161a2d5c4298cd9118a230c4698c650f9a200c55e8abf157631fc5688ac115ba1cd453d8ae113ae1d4448783a10746148c0d580ff1a552b6e7ed8b59173a2a0c25684af0146180c1a8848915b640047ae8b9d161e1e543cc8a7d109231fa7edca830956308c7ed83d118122f3c22e81e51b4d40065ce8b0f10a62194461882d19052b6e23081e30a052b3e2058ff0950f2b3c2058409150e321a567d03d1422258c7f84aa98bda177c4624a7d917e17844634a1199022a0c642885b12c612245548c87142231f453e83bd1ad2340253eccef1902321453e8a8310b612ac6118489121a2b6c5708ac1157e34047ed83d1203a30245e78c7f08ba079440b8503065e226a508cc81190a2aa46438a1108122a1e3388bce942332046428aa9190e33bc5088a7d91ca3222508ca8310b612ac6118489098609c45cd8b0d121a2b6c5708adf15822b4453e8a87157e2b3c6808a11203a31fa554cc6512c6102c7f78c7f20021cd43cb8a8310b612244868ae115c62b045558a7d150e2aa43a88e1b0ac7158c44c500191ca40024b1cff312c62a0c270901b8f9223724b1ca830956308c2449025190e406c63f901d12c632046428cef10b63d7280dd025190e258c6408735204a321c3cc8a8309c212ac6118489190a216c632866d18fa24846448817121a2b6c570901b113140966408a8309c212ac6118489098609c45cd8b0d124a246c4938c85191231f442d890d15c22b7c5718ac115a22aac53e8a87159e2aa45088c7f1faf1f3c46e4d438786349a508c85b0f2e3f5c39a88171aa6386c12688990ea223d417285fb14212a0e541879518ca350c1a88c850f6e41146434d4398ca411c6439025209a319482c8c811506411c64387b7190a2e745ac8d43205214040ee8cd2a0b71e5446e505995061e843d2879b190a321c63f9057881624947f74a9595562a5282ac6ef0e55414e252890ca0a31c44485504f845a0aa2826ca830f2a2e74587902918ca41346408dcb190e1edc3d88c8518fe0d4445f884908c213fc0f18cd2a09b2a0c3ca8b9d161e1e843d2879b190a321c63f8351117e102c424846109f540a65419047190e31943db9028a03b0ef41e2901ca0970de44e7cac1139d412637d8c7aa06b08b43b24a9195a22a4266cc8530f2a320467788650f3222fc641882918fd258e4948cd892af40e4435808f12c62b2c4ab9035102a204c034504795061e54822c40b11b9410e30a8c78a0831814397482d905620b403e503f82fe23da81ecc870cda31924b0c961011d40ee17982cc9e33154478c5029990a24a481450398d8240de22a88f6a06b23d4479845508a61afc0345033862e0c541d05031894e40be37c890ea04b1024812502d81b611541bd4a8395063fca815c17f06f52b6e5538aa315822b745438abf15b6234c48683c5072e30247eb8ff918fd40a63368c7c92bb01a4534895ca04f37c446950258ce62f3a811c80711e940863558c7aa03f22fc2dd88c4a03b3fe46044a838816407454188de9fef17ec7958ece9507102c80e88e5191231e463287cf0f921f4463f8c81190a154470d8a8515062b4456e8acf15463fda80ecc7918ca249c32a8c7ca0372b0453e8a870ea2158c70d4fdf9fbe226280ccedd1b6e3d0a80bc1e309fd28462838a10926f24dc0084a119136226419f85a5138e14bc5348a10a02b0cfc68ec0691a3a2712507cab9141d404e18483070741404642d8ecea01f03441bd4a0d95962832806c8051905402e71c878ca0133ca444d50078d5623ca802cdb711e9400e5688acf11e9400640b8c889fff092c3a0877a9ffb1bc47fdc86512153fe61178e349fef216c40b889b11ea0cbc21c84fa9feb0f146044ff39fce321a7f8c7d111b13fbe3e788d89fdb10e447a4feb902e3f827f4c8991e4f3c9c5414fe798f23f9632d8c649fc7185463d4fe191363f7e47a8fdd9b7a2a92715c8031145212641e8e2a908f211c03d88489fb70f5c1e28c510956308a50acac914293f663a987590e7214ba7ebc73510b61dea7eac25d07653f4e5608a870ef53f463d78ee49f9f0d8c24f842a9f9b343c4868fcb891e307a25dc263077512e625d809d09713f262538fc78e06243a7e2cf2b1a1d3f0e4658ef712193f063bf8fbf9bea2a1a6bdcbf3195e310419e8d7a9f7b15742ee85eb11813eee25b8d389f7334c41bc4fb78dca1b8c03e4fb58dbe1b8403e4fb380f201ec23e4fb1838212f27d7c5fb10aa1e8440388989f5b0e3c1c5819101f13eae259811507693ea6623843d18b9351e6a380370ecd3e9e1e38fa586c6122c1d04fa38fa23b6a7d0cab1119d34be39e8d2e9f3f088c3b24e09808e38227cec033006e18e27cdcc3b1f3330e43308c408ed71f2c3b54f9785ee11f27cac35d06b630726a7c52b1a9e1d446948ab49f23085c7c88f0e9f271cd439b8cbe92c32b244b04f919b220de27c7c51b0b2d3e363bc8e450ea13e2e01980370c75) (ReplayFast.packedGroup 6 0x42741e783db180142765f183c517c92ce621d8b38a137426464d86fb1919426637886f51915425e1b183a0a12b32c43558ca4a1272fa43d78c5ea123234c66b87b3211117d62fc85f51a41423e07a8471071942368468be507ca2f1a846c3d1079e2f0a845cc2f101a30aa844cbf3210f19b45f5508587ca012c14550839842416461c5081909201f429d8768a0ff0c941948206a0fb09843c9407180ea01c43748f8aa0f72f745ec8faf179941e65e49059178d41de6468bd520eb1974635507383a21c7274ac73d1d2941c665686ab194141967e59064a0df123c24f8c1e9f97243c82c8fcaa0db41646188edd185d41ae42a87f0a0d33e4c833c80d0ea1419661b8e571839418e39b8750a0034004663880d19714186614905f978e41763378c20a0b3127c487504d988230e43378bc8a08f31146168363093e10a2822c03500660e3a5bcc1bf02312dc65bc8b70a05302b402a502580aa051a80ed01d17ca0f245e1501d87be0f1c5e35001900e205c65b4ff9965e2ef403e4ff397fa312c60c8b6919753f6e65486ab19393ef66158b4d18013e865e98105184d2df664586ab19192de65bc8c8d0cbe2f52565cacb16fa23ca7c8ce1b0dd218d270dc639032618d25bec8f50886303c3558c0c96f3195c3388bd096eb195c55a4b41803e2d025b8ccb1192e19645ef4b6d981e302c32b8c1896d3110c40b8b4d16cb387447a4b6180f2059a5aec049008e1e4a56ec20315b92d663dc88d296ab2f145a8c3fb18012d3610b8d5a96931e5c5fb4b4598560fec5eb4b4181da2cf61c7838d05f608d2565cacb11e52ce61ae83d3162f085c1bc4ae989160f1c2654add85de08ca568c36309160f1c12383a1159f37cc2654acb98821aac61f4ac9842a354a560c35b159d2ae63ce8f90956f1e5c70d40259656009255acb13156d2ace5878ab4955f2c1c5594aab95fe2aba54ecb3315552a5e58d8a9c94ef2cbc54b4a75964e29da539cb0b14e929c657d8a7294df2bcc5384a69964629ba52fcb1f14d1296e57b8a5e94b32c0c52d4a55962e29624fccaef14a9010e018804280732bac01c40a3804e27e202ac03100a90146018805080a700c40294029814a00a2026c0a5009900a601d8028809b00ec026401d803a028a00dc01b0145006600c80a2804b2dd40124ab796ba009255acb5900492ace5a88024955f2d240124aab96fa009254ecb6500492a5e5bc802494ef2dc40124a7596aa0092539cb45004929c659e802494df2db40124a6996d2009252fcb410049296e5a6802494b32d840124a559672009204cc0990049025e04b8024809301240124047808e0092021c043004900e601c802493f32ba4012409b81360092022c045004901a64fc8068802327e400849c993f227224d0c9f91341023e534808e927f29a449f4a4d94d22952516ca69145925ee534897a931b2a744c6495b953a256a4a0ca9d128124f654e893c92e32ae44b8461f9572187a49dcab91275267655c899c92ff2ae44bf4977957225da4a9cab912a51d1e5658746947b2b2c54b4a29959628a24dccacb1371266e565899a92eb2b2c4ba4995959226524dbcac9136d268e56489a2940f2b0450340c79582031a51acad11f4125b6568896c94672b4452d49e995a227a24e0cadd138125be56e896e92d32b744b44a0595ba2962175ca0505d527be50289ee830729bc0c1496794de259a518ca6f14bd28265378a4c8bb32aac2ec45b1955616c228bcaab0a2d07fe55581fe919f2adc4674a079566233a4e0caaf119d265e55a88ce8e8f29cc3a3499594e21d1a4c6ca770e8d25c653a87468c3f28f430f45d9946a17624b7ca330bb116c651885b08a2f282428b496d940e145a175c9c105d507fe4cb81fe92d326540ff4183931a060a063c96d018d259e4b880c692bf25bc063408f92d2023a4adc967011d01a64af806892b32564034494192b601a2008c941002124fe49f8010927b24f4008493b927600427ddc79f0f4a31ca7b5c7971ed5353e39b8d4e9a9b0f0c6a64ef98f6a3be27c6c7351f1934ae01f8d2a9f1f01247de4ceb806633aa499c02d12651e0639e87809ebb01247dd4f0f8f9e3722770c3f31f5539c63ce8f0e8bfb2484738410f807a043a1a1c0a906850d060548340868b02a41a241d3814e074a0eac0a703a9038e01580e2867f02a419f421f805a087a10dc02d04350876016821c821b00f40864251807e0942127c03f049d094e01f82528aaf01042ab455980821562298c02f0a6114be017852e8a6700bc299404f815617f2014c029009d0136014804c8bff02ac2ff40e180560382737c4011c6939ae1fe8ff89beb00dc7374d6d8f923b826a5c0371cd51576024855c8abf01242af4561809215822a0c0370a81015602180548c1702cc30546078166181a304c0b30c1103de01980f681f300cc07c40fb806603ea1aac0b106a90d4e058835286b302c41ac41e7815e079a028c04300a1014e02180529a730b5c6a541e9815e07a266cc0491a71046602281188237011408d426d808e09b2133c04704cd0476022811c8a7b00dc29e435781620d5a11dc035047507ae05781ea84d7011c135426f808e09ba134c04704d114fe01b853e8a8b00dc2a24239806a08e211ac035046908de01a8236846700d41194adb8b663e3a240c037090124ce39a873f0e82))) (q (q (ReplayFast.packedGroup 6 0x1cdc4368e14a31b074c38e49d5842e1ecc4ea8f88a317085c3ac518995c2461e4e7918586f6460e0688636a3032d148bfc8e3218945f6667885b1989436e572894d15be27a457089cf06ba123c21d90daa2f71bd463c51798622379a86cc0b921b1335666a8cb0a2ef367c563912899ab335463e517590ea1e2a8b9c8571a1d45c64f78ae4a2df1f043e586bd9956216c65746b98d7a1ae468f516d87b6445e1ae9116a2d70df4315c8c90c561d528b4c85b1a1d14c62868530a2cf36441be51658c22184c49a51638f6a35528b0c8d711b6431c8af840d17ae2f1c3e090f517b1457e8ae90f5183d457662c87c118b5456e3da8c64a2b31984627515781ba2f0a8aad133146a454e30e893aa2a3123c1f08f2ca29f1d5468385ad1a3d45366fe837d01a228cc31b913b0d4e2324349514b91c231728a4c82700d22a6a8a3cc77228b19bc5f04ef5900a17ec77a51438946243a8a0cbaf16d6348289fc217227544f63de8c6ca27737ec6fe87551e220df289cc0d10c7144de652866d18d144d655e81ff158544ce3a191318c3628d20ffca8906ba1cf451a861d0c3644bc3bd886912ca24ec159820b03fd44be12282411a1144b63de88d29eab3d54469512b9be244a646987bd18d5449e46987bd18ed44963368c06a2471e9c3d28beaa2433a4413d84caa23f1d9c3b1911d85fa08ca88dce770c0d446619e84caa22f10fc88ac21306f1444e145828903de094a888c61d0c360544684510f989e0fd4610510d998e17ec638510b8a862552884c7c10f9643942fd8cc0968b2d148805107991232cc882c64d193144065b68c7922023232881c48f18a544063308c66a1ff41bc84b50fd804608046a34b6d96da31f43278c6a96db193453d4b45968a33945b690fb996643168628c98a1f3383455f90f7929a2b9287ad059093e0f04879c24721c12db65b690f1981e43b685f8c0aa1c33c0484b4b6da136106c5b68bf321c2315c247843b07a6243c5708ae5139e25347c48d7b041220e4873c7cb0ec94386857907696db426c8738bef16da2b845728efb129a43b4629848f08760f4c265833d21c143b626188e1192643b446b50ef893e3492876c7950f8232446338e950cde091c875d0c71849439e32a8c6906ba185487350e9867a0f4c26550e7a19e35c446b90e58f8231ba871c40d11bd438664a90df8f96235a86ec3c11a49436e1bd842b157e13340b780b9033643660ab80e312ee262286bc3bf06f535c639e88651ae1435656f890aa1a317ac2ae50cf91c231c2865c7c10f153396672909199d2325a5b6c90b10a623846498edd10ca32545b68c9099cb3e6c6728cb09f37195c8674d1d8a72147a5b6c8390f7e1d8c45e878b0a7617743034b45a1362db465e8bf519523044647835d19ae32ec68e8ae115ca273c77f894d1f36316424783d308762afc7c484cb04e60e845a288da9f3742bc32c8bd69a3b243c82c890b091e30ac62c83f511c2236465b8edd10ca32e43e28cb496db106c7cd8d1d16da32cc668865719312db684d8b6d192e2fbc5888b9f16b6302c1ed87b32122085c1ae8abd157637ec6fe8d8b11c20de4487890b1926110421f84a309421cdc4358e158ea6341c4078d1e96db2db484d835d1c2a432c8688b1516be2e8c5f88ca5042e0f6c3d99091157a2aec4708dfb1bfa362c650875306f2243c485886b101e204422090d38946128469050d1a1a2195c5fe50d186ba18544e08abb2122433e32a8c74a1230f6c84850cb9c2a1cdc32b907991c2332270ac35d17e6326c658861507b642444708abd195a1cdc51a4d1d8c42426c70a8c9917de2c445ad8c8b1816378c10b835d18a62384649873720f22b847be89af139e3bfc503861d0c363474612849f07820e841d18f8906fa08fc220893512e6048c0714d1d8e6e314c10b8b9f16220fd485788d917a21e541ec8d1d18cd41e682c890b1dba30944328c9507ea43246484e158c4241e458a8b5f17e230346538de3042e0d7462a88e119421cdc8658ae11efa26bc4e78eff140e185c30c8e15184e127c1e083a107463e241be823f020a1104866c0e3127a25e270ac73718aa085c5d18b1507ea42bc46c8bd318d21e541ec8d1d809638543a98f89050e0a2c407881108820c1c68e8342a19741644858edd184e219465183f5193e43263e288d8a0f341e465990c58caa31da83cd079181e42fe32a8c06a17b0d8c85550798c2a0d7486286550cb242f485f8a3515be243c83c848f218d42f61ae8de3218e41e45708a07217a313a83cc41b20ca42bc83c50c791b60fd41fd8bcaa18b0d744708cad0e6e28d456f890b1dba21946578e071955430e1fd88daa17b1cdc85790bca183054c68b50bf8e6e23845fc50bd91c22f6a85dc97712b142e605f869895a30cf456850b793be0e82858c35d14693e6e66990b11f3542968528154a16342c46048c0f0c9a302a858d09b216231fc5f68c7d18f2378c6288659215e2f3a858d0b11952193464750b58e8215624c0c4a1130125fe4bf8964a16342c45f990b38c9a2fba858d09b216232346f1866518a642bc5e850b18ca619345ea8de318ae42be20688daa15b4164855ca3515bd42a63268c8aa14f1cd451a50a38e72428a6f1c48f1bc62ce2852c9871a0d428e39d8d08a14328a42c2509fa13e0f841eb8be2a13f2fa41ed8c04a13b) (ReplayFast.packedGroup 6 0x467a913c7111e6d25c681e922707820f4c1ec8970a44f0d742219227184648ac8cfd03915a62b344e789e7233d48ae5cd8b0d0cfe0d74221917b121e2b8456f89cf1dfe36f44f483a31e6e10ac0d186bf2375489e33f92272453383463c5227a1b626cc6285225a072387481652238dee1be41ae844324462b4c56689cf13ce362c1bd842b085224340699178a4471bdc37c835d08863cdc47a86bf1aea347c4ae8d071532488c4868ae115be273c4f491bb0855488e1ae844310da0c444318429104a27ac4e78b4c9aeb0d746ba50bba176038a3b7c49f091e1dbc910cbe517d242244d98bfca42b1bd45f7476f891e127c8948b450ede0f6490a921fa18e487661286551841486e68188f4a4331f2c6bb5215968a44a490a876ea42f205c7ec521587b64832905c95b241625e400580e2a41f2194661508384260dfa7cdc6f5192d1dbe247849f1f361dbc5c989b317151dbe7cd848f093e1dbc84190918cde483a841c48f093e19fc20d92112122255c5668d8b218e43ac32a908292e3431c61149578886273c7c4820b169a0d741bd91171ae612842518f37207223d435f91bb128225644aa8979136e2584071800d017a281c909842f13de2b944858e2912ae25c2848c49f091e1bd4875476f8cfe27ac5698ae121223cdc4e889cb0e2237443b7866f091e127c907d10f11b51dbe247920f093e123c908890b0cfe1dbc7148861218e30c47038c2c8af31284251835d08861bdc48489651a0e24ec68f919d0af2204c3a187f0a4271f9c15b476f8942128c4ad8d0713161dba908cb4f215e2cea907caf1215e2c123b7cf370d7e110c47a90390942128c1ae8d1f12ae084c16e882305c610bc0ab80c5001600344e087470ede1dcc141509195a63cdc35f844311ea40e457089eb0942128c1ae8d731f12445c84891bb0416255421789b7056e2d6c3f18ecea41b31d432a8c96a417256c6838979233a038c05e80b9140e1fb421752098c6e321a902c66d172d2dc608f8b70a1232b844f58f370d7e40e425084a306ba110c7c491172376082c68f895d085e341c4df86f7056e255c4854f9b9f364242901cf89222e47ee1058d16a3b314e431a51bb86ba445c1bd89410172262c0ab512986ba2d1422191bb23b22c645d39129011232343068703240a243a894d12917e619fc1ae8443240647ec1de8c8d0c1a48244868ae115be281c6de89e911ea10a43f391f6a413218c4388caf219232aa8fdcba716320d74221920723f62432903c35d0886218c4388311195e32ac21487c513d627bc4e78ad91f122d3447a82091e7232a2901d12917e62e9c58c867f06ba110c646860d240648165708adf140e36f44f48f3711ea10a436186c50fce07f416e895d137e0ada901cb6316322e9c8fe83d318ae0f046148443121a37a44ad808f12c2262c4df92011e6e23d436186c512aa208c654916f1aed48061ae8ad3159a273c50389e7085610a40fe87ed056e018c109815723ff03641bf51fd86ba110c8fc8de923f72b8456f89cf1b7a27a48d391171e6e10ac36191ef130a25528fcc35d0886256c4b0898b23f23cdc47a86c30d8a25546bad11705ba35d44e551f986ba2b4c56689cf13ce47bc215512997e60d742218cb107b644a455e8abb1b7a27a46c588f5085224343f191f791ce32b2894ccb122522fca8ecc35d08861aec79b8acd13ce362c2158429121a243c70686f923b219843328beb15a619fc22191f707820f4c87551f78622273c1ae8f89222e0dec8f7820b0c4a262c50389bd23eb1fb415b51f381be0dfa8f7c35d234e0dec06c8156a3772d1424f848f23b246ec8f78c28a3e32a244cb51ef9366315a8ddc48f093e47bc8dd8be4a3df47c41ec848f093e47ba8f8c6bb1e6e2b4c4e7848f093e0d74221837b01ba47be32690eaa3db431c5e351eb87b60d742218abd157636f46fe89e91e6e23d48b68f89234e0dec2d7820b01b218a44aa8959127627044c289b70e86055c8f4c2b7085d479e39b8c14a3cb305c42d8c12a3c7305442b8c16a3c329f430351818e761ce449b4b45968a46044718cb2a3bf32ac4328caca3bb0f4c21d848f06ba272c6fe89e71b1627f42158429121a243c26681a70622175c0b789611286263c53581d50ca61c128edccaf10ae32b28ecc62119a5475e3088613126d438642d824721c224328eac205059526062518980a3a70df439b8dcea3a3270453c875292ff0294054828a862b0c2c18a8282821f0e8c819897f021d473e4c4898b127626f48e6d1b1056d472e2958758a393216c62d4d5d82ae357415b51c798b245743e5885b18bd2c9e58f882f10722c9c42b8b2aa38b32e442b8cb6a387317442b8c5ea3831cdc64951bf881a0fd45e351bd847a3a528ddc665218d46e68638c1ea36f226413d889ea36b198458551b38f9623628d8c611235f1d0c50351ad9c060dea8d5c43b039613328d4c1051785469e1ae8441234b037c1bd51a3836a13fa8d0c01d0032011a8cfc37b02e210aa3fcc7f30b461fe288ec7670ec6080488e519d930e26e415b842f233702e40ab51999372341a8cac82923252cce4298b331dba21948ca8ccf198a03ac3df878d0ece098c29c8046a32f20cc3b4519597822ccc76e8865199e331442491938f7e1d928c8c8190bf222628c7c737101e1fca8a7c2170e6a39c4438914e9c2b)) (q (ReplayFast.packedGroup 6 0x198c672891b248e2b944a6926124d9491e1ec8917123649c41ae890f121a37a437886f916be2e8c62a8ca308764984923886313fe256c4e7898b1d2e0dec0698156a4e3246c937c48f24db19bc627508386ba10fc841526b90521d8a934cdbf1e6d499e2a88c74a4af1efc41c87648d5b1ab492b52659a3e2554683893510c215f42ec526399921cdc65d4f5781a23d5a930c48f157f10ec55f497b92f6271a890c43b2241497e1e990daa4bb127c693525b9b3e1ef456388d2901317dc4048898a4b3492431b5257829e1a4a92ac6930b421a622acc0e3001a02dc2ac864aa4a70d746fe8a3306fe038c006815324a3161434c4e1590d63852599c0d106fa082410b8b33197946362fa918c83a7074c927c95b132549361328792a497097c1d95249830e032c07b524786ba10ec55f842b248b27a44fe52438f4e091c4698d13212d40ae1ae902a9c2b085c3d98e14a0571104815522f8b5e347a915cd07244326e415b521f84160df274bc35d08823a5a331c66321e144de22288f505ba10a2892c4a30942341a85ac82315911bae1b186eaa147123c6735089885210b41b58156a04344946074d158f4e091c68a88d2884b2b4c5668a050d261a440a984250ba6428c5034ce7887a07442664b459712006400e801b14e1260660786f518151dbe2bb86908cc7198c1de876f211248ba3b7c6630ede2d141e083db07b22604810923719ce32924c0c66307b20f6c1e08981204330a465890c317a9260633183d907a60f0490f898099cf309c50cd0c317a5260633183d307820f6c1ec8b450ede48ac25084a306ba329484a8b2d16ee2eec79b8ad3159a29245028d8b1216325c30a8655140e1a4434985d30a2a054c6838965130224dc50c90b50c95335635d90208cc71dbc5a2866317e62fc491b849f091e4882331c76f06ba2d1422186631936339c66a89cb1b3e279c6c58ad90856243c3418f3699ab339c66a84431f12445c5a68209041632a489b924199362e9c58c8b6306ba110c20d8acb1e6e200c2d786b712b2426c646890f0c2a2b8456f8a0713d210ac3b281530f8224ec39f8caaa26f2b346c59087a136243a66acc9b06ba110c6588cd5210e3cdc91f89cb13ce44da91fc44306ba48f61bd80d124773cdc91cc6a70c6d45de55e8abb13d244de6c5842b0d06243a673c49f091e30a462b89b3196245dc658908708863e24105820906ba0dec88b8cb113aa32a464d84a109462e9c58c8b6308362b2c79b88030b5e1adc68f895d1a0e26fc54c86fd19ce2dc49019133104a1ee44308f5499cf2af446987950ec92dc64f48de68cc71dbc5a28b7119ce198a848c90f15be36f48c44ce7a46e46245668d8b1c1a322a5b8c49f091e2dc48488d9f15b23cdc3558ce6a1232dc4247849f226e1bc48488b4d22c144de247849f19cf309c4d98c5496e3123c24f866306ba110c47791370d563cdc56989cf06f603446738b7118c230cc5ef83f30c6e18e42de86e92052063c0a34ce78cae339a331c35d0886198c91b8b1516be2e8c63d86bb1e6e2b344f38d8b085224344878de906221be48fc52378d561bc479b903d9b6e243a331c49f091e198c81e8c7b1846314435586f11e6e2b4c56689cf1b162d344858c7f1aee1f043e58c8110b6321281ec48f0942128c1ae84430d763cdc5698acd15ae273c5028d8b14da35cc7c491a7222e0dec5a6820b01b2037481e86f10c1e242c3488a070ba61fac28a9237002316145178069166a004291bc05b0b3a1c7433081d3131e2d4c4b0503d81ba036435d8f37159a279c56a8a95091e2d7c5d1857922c1198e81e84a109460d7422186bb1e6e198c5698acd194a2cb45bb8bbb139e28146c586f10c1e3e241bd890b0d22281c10580d90ba614546845231834602fc0ab51798e6a1e743aa5129834a46ea6f3c0b9017a10bc51a830f24251dbe894867f168a1dbc5f99179131a0f6c1e983d9196248c462b498d974e2c645b1835d08862634658923515a62b344e789e71b160dec215890d121e37a40b880b9240e069c6f3523586ba110c79b88f50b5e35d4895817502fe10ac1bd9233939e27aa4c6cc7d174e2c641ae8443131a48cc56689e71b1610ac0d3890ea4670d742218f3711ea1a9c2d78d75230e44ac4f58175085545e62478c5722f20f6c1ec8cb1246342bc5ea5179891e315c24f8c29094626344d98cb0a2571b1c4a08a62931b2634843d12b15a5263663e844313aa2e9c58c835d1e6e23d4353918713d625c40bf917706f525c62d7835d08861b1c5308a6514c62614034911705ba20544e58d9f085e2b1c0ab88d30016003406287a7131a27023b7d1290cfe2d143b7897122f20ef4843922f91b62ff2906c01b14b545e657a8b8306ba110c8cf9179121e2b8456f89cf1b7a27a47c4837b1e6e10ac21482d903e202e435f895912ba25044ce89bf131608740ab8ead01120ada8bcd19f167e2e0c1ae84430df21bdc9138ad3159a273c4f38d8b06f610ac214890d017245e24b8c971077a0f6c46d920ca45b006c53b522b8dea43ac7cd497192e219fc1ae8443233e46245698acd139e279c6c58d731f12445c1bd842b08523834486890f041602e418886f902ae26244c58977137a038c15b87ed140e187c0048b9f244546261ae84431e6e1a9c9139189121d3b8e1cd8d731dc62bf28cfc35d0886) (q (ReplayFast.packedGroup 6 0x2c345cd8b57190a201c40f90d312ba21844df890b15c22b7c4e789e90a67356c894928080bb357422188ef19ca0d74331862100ba24c429986f10df21bd48818f112122467c8c48ad3159a273c4f3837b21b210aa848c3d318a53c461ec918906ba0f6491286f108862b4c56c89cf129a2df46738b93169e488a299c62108860d742998f11246e243c5708adf24be273c6de8f370d4e462431b83bd01a20dfc10b88dd0f963162788c44306ba128c250848f20de2c145c98b4f17960fec46e87950f961f1462c8c5b189e085c39a89bd12c2473c5698f7d139e1d5477bcf1106fd26f6437854f1dee38a2299c3d924de424202ecce51aba198c02e909b124a26f429992170dea1bdc37c86f108860d745cf8b5b0e223cdc5698acd139e279c6c5842b085224344318857011e256c4df898b24f2055c0318171056e082c1bf5279801602e484182b6a48f09e4450523d903e205c91e8d1ea42f1bd464a45338dea127c48491bf192a2d6c2998f3715aa3d8490b8807244f239c64952178dea416c44c85fb18cd441619c881f11352df6015802d06fd2cd63dd88988a671bd458887130d821afc5cf89090dee44948698533248d26f637c86f1124a110c1ae83d9244a42cc59a922715a62b344e789e706f6356c88b842b0852034c1058157131626f46c5890d10c6215c15b4b3587b20d7491284430e223cdc5698ad5159a273c54a89e71ae60dec6ad911701a6082c59a866f16a52cd637a86f1173e15e2299c339103e27447b0889e80bb357402e853315be36f45be8f3694a7195463445339aba01742998041007a2d7c3558b5b1e6e185456986799492192a299cb351216218448784a109463b746728d5d00ba198c29984c30c42110c468835d220a2b4c5668ad7139e279c5028a6d16fa45fc8d585f992b6449452989b9145217e494181d28bf31c742fd85f90cf2185450386910a2a16128d5c0ab014e1c728bfcc69221319546454b7d8d5631a432a8b7ca20b106c79b903915961afc355881f162a2e8c8694b358cc6339449291ee8a6724941ec90b30a662cd456f8dbd1e6e19645be4b3587b22da4485885b220914ce261844306ba46ac82c866f221d01766728663124a18846ae844322fe485c5708adf15c63df44e78a2114923bec6de89e91ec23cdc81c88f50d4e1afc93c881f102e49ec02e804115ce2cd4004803b12b2283c5a985330bf61eec2ba405d888623d440b881f100e3cdc35f86a720720d7402e9189085218dc068837f04fa09e4884885b0e322282884c6a70c6e03441bf820b005a2374942910911414a1643182b7137e257491cc8e71765017622188f5103e3cdc353903906ba128c250805d162218dc2fa80d106f60dfc13e82791142218442d923880bb1284251844306ba18dc068837b06fe00b413c85f504fa2284430885b00b917d605585f4a4f70ef48df849f231149e61ae8b29176e2f74206863701a2420c1bd837f12ba09f413a8217153232e44128e9511ba1f046605217a42e2d4c32a8b5aa42f41648df890f0942128c4858925098623448f78edd10c2216c90b923915a62b3456b89cf13ce29b45cf84a109461884221912512c226e4527927b0d8249e4941c06306ba05dc0b7837f250310bc10582b6a4f72584527862103a6491c93cc71d0bf619e2923c6a70d7e18dc58880d12106347a884c5fb221231b291cc8dd08863cdc81c88f50d7e207c40b8b1122821f046475217a0b246fc49291ef121e242c430885b247229244e78f7d00bb188446e879524e644949238a0d00ba019432a90e518da085c90b52738caa2e5a923c8dd0f2a1284251862108860d74892894312ea286c32a90e518da085c40b837f0ea623242ac52399216216c430890f0942128c2218ad31e6e40e447a86bf103e205c46e9239247b2c743e08b20a47345043e0865518d947be64a865518e5473e2218f37207223d435f882312a945fe6ae844306ba0f648bf91ab95c22b7c4e78dbd247946360689238a2ff33946ae8663124a196482c8c25121642cc42d83d916d20fd4882c66f11ba439463650b38cde31ca843d0b317d935766ae8beb0caa2fba6aecce50cc6421c6ae9105191139f62fd885b113135761ae891b122e357473e9159091e10ec1e9833d099627fc4fe89fb139e27a46c5837b1f12445c215890f121a37a40b8820b034e1bc4431885716be2e8c8ce8d069cfb0d746428ca316e62ca45db8c5f24e61bc430786a9091e10ec56f89e9146610a473e90c591c2331a6aec67f1aba2b8456f8ae513d22534862927f22b11ae6683895b0d72264c8c650c5939e0d746428b731652317c247843b07a646ac265837b1f1210ac2149117066202e410591cf23dd357633f835d218a45fc37c9159091e10ec1e9833d121a132c431885713fe27f44e789e9222e0dec7c4842b085202e40b8820b1ab945fe487848f22b3456462850c598be123c7068c94a10f45fc84390c49d2f0f6474b91171a3d421e3108ce50cc6246c48b9247210e2b8456f8ae5139e253493d927924ff123c874c43b21d149f632a8c52a4f727a41ae8ca316e62ca462f848f08760f4c26684cb06f63e242158429222e073c19880b90416038c4b989b7126a44cc15b5087a4f6123c843527b8cc6339493cc91b24ef314c93ac655189d49ce6518ed318bd49c6247890ea48f) (ReplayFast.packedGroup 6 0x123c310898d0c420f4c2478ba71632243c6f18ae115be32a44e78dbd1ab6445c91a8209041619fc92046898052198c67286b91966110c5f98ba716c60d74657868916da31f486d890f1bd224348ac8acd13ce10ac0d390d90e2d456642b8cad1e6e1ac44738c9aa253110c1ae83d90ab2272c6cf89e715b210ac79b81a70d6247e286dcc7d08862b7c6de8f3711ea1ac440391f719353c460fe921296db110c5d38b1916c60d745b690db077a3c4446e905b21363234381912915a62b347be89cf13ce362c2158429121a218c42b916f1a0e32a44dc8217102e49e48c08752a253110c6aecd5d11e9436e5b68621131b263486cc67f213542864e7837a96db18842218ba716322d8c1ae890f15c22b7c4e78dbd13d23cdc47a9137085610a4401881d100e205c0ba912b12b225740348ca912aa054c3438977137e28bc50381fd056e24d4046873f19561f043b282091ab60f6492946898d122db2843c4a30942258451b86c30d8a434c882881f06721eec027889e9e231c046464b6d80522db277bc21723fe46026bdc6c30d8a434c317908296db2db4646453392ba26fc221835d0a652a0e22189cb1b3e362c56c890b1e6e23d443086c30d8a207c86946898cc6339401486b91262127c61483f5094232bc659844317e62e9c5b1835d0d1224246bd8f3715a62b545668f7d139e3bec7b089e720b6237484d8c8d220a19fc38091251dee3c446548217102e2a0a788c9b916322d8c1ae87c118d632ac2a887790efe1cfc3a0873d04ea24dc15b837f017210ba77bd1050946110c5d38b1916c60d745b4837b1ab632a410587c118d632ac77b85510ef21dfc06a873f225d3bde25084a3224a434c404919c9af72424221835d0d4e416c31b909b01a2357447a8fe115a6273c1bd827906fd357640391f68d13339433180290d7224c424f8c2907ea12846578cb308862fcc5d38b1916c60d746ae8adf15c636f44f48f3711ea207440f8807102e32b46548c6b0f7623748b787c11956239c64d86b7191a434c4aa854d0be626f44db85d90e821a248f445498942128c221835d07b23a5c8168d5b06f6449489589590416034c2f9893b0a9249926aec44317e60d744858c6b0f7623748b78ca9042e205c47a8ad31efa273c541cef723151ae65f98ba716c60d7420d891b122e315c657848f08760f4c6bd89ff13fa27ec4e789e91b16445c7c4842b0852243c312cde9121a082c0d383111a0e215c91040298052421c0148d5d19ca198c31292370d722fec541892517d22fc4310844315be436c6de83bd11ba1f2c5fa8ead00b91ae691b86b9150738345f749579b7a276235ccbf108861ae2312cce500522cfc5c18d5d0886234433184a3093e12842478be517d20fd44928bfb12ae485446e86250f2a3cdc5698ad5159a273c7b08d8b1216218442d896117ee270c4f087c107ce2fac5fa8d5b0bf6205c10c833f1145255e01488938cde2faa312cbfb0d562fc431286b995be36f447a880700b918965fd8edd00bb239c5fc40299aba110c672835d0cc6017401492370c4a249435c86bb1e6e2b344f38d8b0856243c7068de9121a069c44946b9a46e31441e990db2451189691b84430c4a1be437b86f50d721aec79b8acd1b162434449cb5b173e1c5e1ae8acd13ce10a4188842b15a6273c5be808f12b6341c4df898b2402184c8eb8157041647ca35cd17b0c4b110c4878adf1b7a3cdc47a86bb19aa321440388e7190517e629e87688af3387479b4029891e00a48ac455987b23a1a014c92500521bd42988c79173e2d6c37a8c9506ba110c79b8ad3139e2b344f38ad5152a3d8448485590bf215e440f83390e2e227a2bcc35d1e6e2b344f384430946037c37b9125130e1bc406c8157085e2b4c4e78b7d15aa2a542bc81fd0c4a281a2fcc37f04fa09e438b8661114231ca2acc35d08862df43788d5b06f6445c8d3820b01b215e2298c6bb18f10ab670e837a8053127c2218f11237e255c56b8a6d231200a4355919f159a362c485835d15a6273c5be8ad714da28144f3848f0942128c46882ad0c1e19843568a070d221ae489485150fd6019c8509124855b242c4e7848f0942128c1ae8c851dba21842fc4029a33e255c56b8a6d23122b346c5890b13ce2b4c52489cf135e123c250849f0946110c1ae853100c6019c10990831506156406c8661225244944a1896503a6261c51d8953134e1c740ab80290bfe10bc42d833911260ab412982848ab3123c25084a3190a218442d91251286074c4ba8a1b0e3a038c2fd8c790c321562541c4a109461aec642886110b644944a189751436038c63c86190caa1562298c95715ae29b48c48acd1b16242c1ae844315a6273c5be90d9150646ac03280df06fe082c10b86610a6244a48924531948628348eb8a070a6218c28d5c90b06ba110c4e78b7d091e128425186610d7344a435c8c72a1b31b0486c519f96ae19845a9518997361aec8d5512990c231ca86cc6bf0d76434c4308c8492af128425184431e6e40e447a86bf0d761aac5868b9b16ae321440f88170bea434c63f886112162b845718efb12ae3d8482d88dd11421f0463282771902153c3bf4f11893e110c1ae83d91e222b4c56689cf1b162d341bd890b01ba308c6428c7f07ea216c64090918f822372788c35d07b2489425084431e6e23d435f86bb0d56))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0437d8c5516be2e8c247843b07a648844ff89fd13f6273c4f48d8b1f120dec88b842b2572243410581711a0e215c8ce46b98d72333c5478c98a54b146429f52899a0e44948c44a8f8df6329c3808703124e2a3c65e8b31177e2dec377835d136630d424f83c12512272c6888d8b07464ae496852898f5e085c5988bbf16f60d741be80d121c2322430680dd25122f849648d06a1c31b2c31b4a8f9366289461a8cc5093e0f0487046b9a4de249c1ae89b30d722a3c1e0892713661ae446892d5254a2b847be92bb191e4b663d78f4ea54b0d7449389b311a21ae454792d51a1e215c95d496b92d61c12547cc2b254a23843d78c2f10ae1cdc4028f4f151e29e296ac35d0e061c0437d92a5093e3b8c96a8ae11dfe0e8c84b803d0c920424121823f140e4a6439b87431756342296ac6fb1a1e215c94c52d19a0e1924084918113811ae649389b309861ae41ec83c121d61bec95246b9924e28944d9835d25a22b844e78eff1ae61ae4969849f212e091c64852d3924e26cc61246b99dfe1c0c38086fb25264a64952849f0746425c01e86490212090c11f89650d72281a968c8e1124e26cc96886fb1926215c6878c24a5a34a6442b8d0f254b238c613526f91c6452e651910f8df632520ffc7ef21e207fc8878ccf249e318a887d26f249e443c62c87af254a2b847be8f4f22954a9676e914aa2bf1cb439985df0c11443e92789190e92443c8af524f87a6493a8afd15f11ad443e48c839511b60ef492790c7221e4a3632e8c52a4df246462f848f08760f4c6f1890f19722b8457289cf1df625347c484cb04f609cc46b87c119823a5486241ff8fde43c493781ff124e0d744d98c35093e0f0482c8ae11dfe0e8c46d840d17c2041464c41ff83fe398c470928d15c23df477f88e1124e4a946498f4f191d4a964d984c306ba4a947a78c2b093e0f041d1810522c13d3e10b8f4ea54b26cc1ae8c2f093e0f041d188db020a10345ed528d924e4b420ffc92711c24b544718ae11df62b945718adf11c2249c96b92a51ec227a41ae89b325a6215c9468c9121ea1e8c6b8873d1d2a43645a38c2115fa2e2c61389bd22aa091440481ff12b24444251844108554a965708adf15c64b5c77d8eff11c2249c46889b306ba4b4c42b92d9093e0f0487a83a3212e3b8c6378baf16d6327c084810b25494b666108c2d0f763c6296bc92714494a96121823f22664a9468452d5a0da4b3c3e08d76a5a732fc87a8c2ea59f242c76e885b197d49be6678c95124e2384663835d24de4b3c65c8737146a2b7c968c9b320d94b3e493926f11c2331c6b88a2519811fbe3f792cd97de2ff432d8beaa57f19445f652af9d4648967128edc8c4b189491047efa53a489487887ef255e4afc64b52cb883a2432964d18903ca17c43985289842e0d7488b91a706fa347c06c928923024b1e6948996a57f1bec4718ca4a55f4abc95f52c5842e0a1a960c21723060df295fc3db16b22aec6c58abd1bfa45b45618f610f724aec42b890d257e4b0463352c3815602a445052c18cce31e295fc6db10ae0d746b988e3173e2d6c6338c8b10121bf4869844123094af6638866719054aee4708c92a573128495bc863121937364218dcca55f196c95752b592fe085c5d552b3979e4ac60f283f309f94abe37d88e318d14ab632d8c68a53323844718ca08fdf4a643f78c96a55719a45ef52a983161cca3f7d2990fde31d2953cf7d0ea51fbe3dd8bbb16ee2cb41ae88e111c633246528edd10ae18545708adf15c62b9450389e9146644cc7b0928d0e8a202495292a721a6255449a81530fde10c2953c35d0882053c21787ef8fde1a62952c5f30a9a15fc2ec5299a53223841ed8b591576362c76e8c92a54719cc5ed529987b62d6455d8d8b1dba4a627f2c6511fc94a6632d90ce9dd73bac94c52a1806600dc58786db0c793bae05780b31dd61cca94fc65b18e14a7664a929b98e6196c6665121a446317c2479151121e2b8457289cf22414a6605780b30e614a5e36d8636a52b215c486529391c62e8a948c04f00d228ea947c6990d22054c0a786af1a2d4a3621f821306720abc40582eaa51717c439951f386ba11048f952898a5a20648c552878e6e4a064028750a4f7238465b526f8c2a497e4718ca2a4a7313c32d8c52a49f123c91090f7121d490664c92298cb631da912cc9918ee196c668522387b60f4c630462593fe27f44fd89cf13d2362c88b8f890856189421452218876446290acc5524272ce464e5121929a4482903c1f5056d4486666912118bd48063e288dc8e371c6c26651ff87be428a8c4c863066646228fbc6c123bb111c47b51cf888a46fe40f88f49d8b384c40b8ec51aa546ae1a182e3088a23d28cfc81511e943c601490f0a3133d94486517b8caa302a8b7c7c10ec945661ef81d109a144a61239096a1b31d04120877a96db146c2d9853e931b283468f82151fb11ae63a1893a8d13034431d466386120a22014c35d0cc633940148b6316322e9c5f986b91966110c344892518ae123c1e9898d18fa2db44878de9121a481c89490d915a62b3456c89cf13ce25348d3842b099a069c86dd24f03a943665d383d308862d8c79b88f50d62200c8ee8b391ab632a410490e696db0f4c221835d15c22b7c57289cf1b7a27a44a691a71e6e10ac26686b10d86066c8dd498d87a6) (ReplayFast.packedGroup 6 0x2af45618abb1b7a37f44f48f611b163cdc47a91cf16fa0de495c902b103a201c1058ff3085210ac4869177034e46ec9428ba29fe740ac1ae844316fa242496189550a6626dc34191e89dcf10a43f1890c9d0f2af46de8f37088623d42d78dfd07b640ac4f489d50946128486986fd23d625c24bec97d199935ee1ae84430c5e0dea4bec3db1d0e25f44f6cc850ca232524bec3db06ba110c1bd80d121c2452a3a3c67318e5043602a810d244625f49278ee718c22e4c5ac8abb1b16243c3a3890a92fb4484666410d80aa110c1ae90f10e1e4a74086897d121e2b8456f89af139e37c46de89e91e6e23d48e784290856200c40e880713da05d41ae844316fa106c6ad837b16b208241058bbb1fe6347c4aa8941147226dc4bc8765056e1e54044808d0666462418691bb009e0a24358804b24dd25f64be89ed87b6325a4bec97d15c237c45ac8c9692fb3b9c4858b9f192e1d1e430885b222e0d746b984a1093e110c3dc8b59157a2b0c6de8dd11e6e23d4815881d112225648698549934e00ec889410da1e2015494e844306ba15241ed83d907822cb45bb8bbb17be07943a3890f15c22b7c6de89e91e6e23d48e784290856207440381751a3e2554664897d13da292430a815102a6281c08681fd0c96144449a47478a920f6c5dd8b77165a1d1c4e58d9f1b162b644858edd1e6e473c4308cc924ca27b23a3c4a10a920f6c1ec8bdf17762ddc5de8b2d077a110c1ae8d7b190e18343a38ae115be2b8c5248dbd13d23d8479b88f5239e420c36286c3100e21844a0895d131626fc31786b106fe0d7413e820b04f20adc450842f0b9248c432547478c1a242c76e885b10c24aec3a350839e6e473c6f34747a24a110c1ae908306fe082c10b8de71e6e2b4c5218a070c6214343a34de78d8a1b0c8694d7b8a920f6c1ec8bdf17762ddc5de8b2d077a110c1ae86211af632949348adf15c636f44f48f611e6e23d48e786b50d6e49944aa894110c226dc4bc92c906fe038c0058de6a59309f413c88a10be631d2934c61512163b7442d886124d24aee0689024a4d34494221835d21060dfc105821724ca3cdc5698acd140e28143a385150d21499635a86b721a535ee1ed8d7b15be36f48ccc8f5100e28c26bdcedd1463239c664454988860d74773837b0a9228c44878ae115be37c46de8b591e6e18bc6434a31a33228c430a92651af62b8456f8df11b7a2d6479b86b1190d49965dd8b9b16b21ac49344d7b921621846ad820b222e0d74221837b1ae62da48928d7b16b2321c8d380d90d62434c49b8f370aee48ee5668a050d2135ee4858861224a26e442d8edd0942128c1ae844306f635cc55e8ac31b7a28d479b88f50e8e144481586b5111e2dc49324a318942445c1ae8d73088628c45708adf1be236f44f48b591e6e23d45dd8c870d8a1b0c40385329463128424f84a32332242c76e8d7b10b628c28cccb770ca22d5a518cd5b0416445c5dd8a3116b2094c55e9199134935ee48588611dba12842518d5b0416445c1ae844306f635cc8929199157a2d6464391a71af6467479b922193de2b628ccc35d08860dec6de89e91e6e40ac8ce4ee78886272c6cf8d8b15b22b1c487890b1dba3cdc47a91cf16b22184664881d165a2ddc5dd90d30d6e27b64738ca48a93110c1ae870f06f603448708549121e2b7c6de923a8a930d74221837b1ab6082c88b8d730c4227b45708adf15c637c46de8b591e6e23d45bb8bbb194a40ac35a8955128226dc4bc8c7516e2152407149ed8942127c6ad820b222e0d74221837b0c422da44858edd10b6218491091990c2a27b44d2825314624494020803d16ee192c7738b58946302940548bbb0f722d646be828893db25d44dc82b724de10bc4f589ed140e28c43a385150d3149be0a9814f01c546666ad820b222e0d74221837b194a46645ac902b24d1488648588611dba12842518d5b0416445c1ae844306f635cc81680d32332185491f8ad3159a37c45028b5916ee2eec4b290d312761ad43b7494b929615d290ac09f0231466625084a3194a2d7c5d18b59224a2af44f4919c83ff07fc64a4e879b3e2b1c46987ef8f7a31ca0ffc65b18e5015687887ef03fe2ffc02a88e317e236ce37d8bee951f079439646b987aa3a1a02ac919128a2fbc5fd805517d210ec247835d121e2b7c4f4842b08522b944a68ae1139e246459f870f06f63e2426684cb01a205c405c81f105b207140cd83350d722fb430680dd140e2f0c0ea89332186263c5f289a304a23c0a35cc9190db618f4399872d0bbe18962db860880ab24641ae89b317ca127c5f7891913662f944708bf91dba2b8477f8055128a0e8a02ac91913662f945c280fd020a2f0c0f2840d00aa05120ffc7ef06ba43c40ff86b9151e2dec5df8ccf18c6123c21d83d30c492a3e937891911c62a3c7b18db31bfa27f462990f3891e48827b1c3d307b20f048754db3951e24646d98f6318a62ce46474f638dfe1bf488b89190dde0d745128f63242a183c879848f087648847c489ff13fa27ec1058a0713d2362c21492b9121a1fb442d82b716d62ebc8cc50f3944a316c42d8c4f0cd2431c8378c1f21e63f3290acc511902123c910885b1ace27ea7b1c919144a1b6c39485f118a63244247833d24421e8c42d8f63140136ce62a9215091e488451289fb1b66327a547c35d0e06)) (q (ReplayFast.packedGroup 6 0x356c1bd820b01a243846ba8ee70dfa1bec8928961149e15dc74b881d0a1915de629892721d5143606989370aee186c50386750a1a17dc2d84ee798aa379e4be8c269aeb445c6ad8909205615f440e85a7236d2dc624f848f0a2244848a584a108860d743878f3711ea473c40e88070afa1adc81581751396279c21788970e0244944dc82b703fa18fc4e04a83924e42ba526cbcb124e47b2518cc5112fa308a44bd227191515f689586fd21a509f60968ff3176e2ca45b9827d1462110c1ae857d15a62b344e789e71b16356c1bd9117085210ac4868de9041603640d3831112ca023c49d89bf239915f6221835d1e6e23d436186c51aea257468f8a990afa20945a689cb13ce362c214842b121a37a40d383111a0d15f61ae8549139e46c41bd80d9240515264f58ae11dcd09f6518827c884b249c861427d990a2edc5948b7308860d74387827d15a62b344e789e71b16356c1bd9117085210ac4868de90416034405c81a706222594047893b21c226fc65182b70d1a46ba13ecbb71652443c91a412d88860d743879113249e04b44878ae115be2b8c4e78efb1b7a27a47b08b7d1e6e23d48e784290856200c40e8817100e05d42be894112ba347c4aa8425131626fc51c83c1224209f43588549112a0adc8b2808910c60c345038157001a26543d1877f251215a40274895939e082c0fe837f0c52281a2a4c08b011a49e40ab427da49e0f0489081750afa255477d835d0e1e152489587a310b6436413e457d80fe02040418b930a222eac49390f5144a4502212c9cf06ba110c1bd8d5b041608240ba8b7d135e1c3c4a0895d1a3e25e44df8a39056e0224046886306660c348dd86b124de10943ca88a10512012c02744258eca235c4938c58825b444c927849f0a2204b213ac817114504b6889849f249e448413a8425159a362c485886106ba110c56989cf16fa3df425084a31a0e04b410b87af102e3bdc3a9412d84ea2b346c5890b10b604b49278548884b2b346c5890b10c2216c76e8ad51ec204b41ec84a1093e128c92784430a921ebc40b876f084a02ac05488a2884b2b4c7be87af042e1d4c39c88c92316273c1ae837f16fa2b3450289e715aa3d84683857d12ea28a4212926f0b5649423b7cb4f124e48422becf7d0f5e085c3a987390e76462c4e7835d06fe2df44d78d0712ca28348c089a701aa094c9058067067214bc451856f050909d609683bd0942127c927844306ba3cdc47a91cf103a205c40391212296144413a86b724ca25744aa8861137e242c82d854915c22b7c77d89e921b20adc217827d82a61a1c49a873f140d09d6927849f088623d440b851122964484403881d239e3cdc09684a1094609f43628de7150625044ae898b137e21844858ae31ec22b7c4f48ae11df60ef4927835d20b6152486c82b7085e055c06c837f04ea09e43bf85c9114109f69278511229644841de835d0e1e44ac0bf817520b6152442d890b15c22b7c4e78efb13d20dfc86c842f04fa48aa2a4c3d9077a15248b0427d84f2082c13e83d911a20d74387886112162b7c57189e91ec210bc45082b70be626fc526867c8a932374493915c825b128424f84a3249e110c1ae9121229614440968ad3159a273c4f38a051b16356c1bd911712163b7410588611a0e26e415b842f02e202e468f919d126e1ad4888876e8a232e4c4be8b8a825b110c47a8807103a3cdc8e7924f093e452c89084a106ba1524869894112b225744308979134e26fc4858ae115be2b8c4d789cf13d2356c1bd853304162dc4358893b01c6186c2be8a070a221cfc2ec8253112a225c0968288a2972bf44be8b04a2432d3c4be8b468a93128424f84a306ba40ac0ba89d1139637444f38d8b085e242c42d88611122223489082b7137e26ec2a4808ea243082c0fa8282a227110c1ae870f16e62ca45db8ff3121e2b8456f8dbd13d23cdc47a9137085210ac8898a3187a60f04518511382ea16bc4ae8a9912b2273c221835d169a356c1bd8825041602e43f3893b22aa46c48954ff3893e123c518cc3118be25f649389b292730bdc1aa410d80aa43c4086897d1fe624e48a5897d1fe632948898acd1b16243442b8a30a2273294221919893df1bfc37e844306ba3cdc8e786830d6a1adc2158d1f13de341c57292b8966b110c1ae89e71b1610ac95c8de9034e47e249cc97d1fe6444c8908ad3139e325c37d897d1fe60f645ef9121159a279c56a8f6115a6123c63081e512122eec5bb8b2d0dde110c1ae8ca5192e1c048f48b350c1a270449c827f103a207c7fcd0d323e609f492349398c1a2ddc5dd9125194a290c25084a3165a0d7438785f10e561b443668ff905aa4a142d291eb0c6246c43a28938a50b1284251896124d328dc327804ea3d7261c1ae80650b4a18c406c919d02ae07f4217427f913209fc44f4b35990e1b2c59a51e98d4e2cd639585f11669462640b8898966b239c6648c75100e2cd2890cbbb16ee2cb42219120a22725f47f98bbb16ee2cb422191131b3e2b64890cf3711ea473c4038a31194a1bf493251139fe6110c6ad820b22262b34890914b8df6325a890c9e706ba0dec06891170942128c5dd8b77165a32948708c87234e036464b87010c1a44944e0919d0e8624da889d11717762ddc59684431e6e23d4815881d21a61c0464b4ff388860d741ed87b916b2) (ReplayFast.packedGroup 6 0xf6c5988b0d1ae6247436d8d9f120e2b1c41c88d30f662c720f9caeb166e2dec5ab8b4f123a1b6c4838df90c6e060e0c584ff116a1cca02ecae11216297420f843f088210e41ed848f0942127c25184890e1e07cc33a805d11a61ef43d985730a22434c4a1925514ae185433b405d8912127c247843903e619d4570890b14ba107c21f844107b60d7455e8dfd00ba060c89290d312ea495430e861b01c6487c49b418387b621ac2e986990d2a185435392c119322474483883924f5017655e8dfd1bf6122424f848f087207cc33a8ae1121610fc22083db09460d7402e850d0aee38540c181fd166630d233acc89179e308c628891d2561143621f84a308822af46fd8ae1121610e402e86751c2a196c2864675a53248a22bbd299193107ce570890b1526297420e841f087e110421c83db0942128c44581f311a6197c33987a70f6619d428890d31286495455088c90aed144643585108ceb31e42b9c05d0a1907ce570890b1526297420e841f087e110425084a311160d7455d81f30ae64494869894315424954464861d0c3624dc1058969225e15de439857b0fee16bc34a457395c2242c43586730a23433c63b41f38cbe31e40f98c7900ba2af46fe843907b60d741be82170ce6143663b81fd923a241c4718839193907ce06881838c6e017636d86cb194d0156878805501162fec0c18b3f1706110c1ae81f300ba243c95c890d1bd2215c5fc81fd15a62b344e789e7085210ac0d3850c80bb110c56f8dbd1e6e23d4358880700ba2fc2286cd07130e26e413e837f23e603646d98156884b34c41bd41f3967e2bd45c1844306ba1c3c0868bfd03e6143456f92b9121a37a442b8bf903fa2b4c56689cf13ce10a421581a712b6023c4bc89bf04fa356c1bf83bd017205c407188db07aa249c5f4427d83e20b6415b41fd967e2bd45c189ef11ce2fc20f9caf51706110c1ae890f15c22b7c4e78dbd13d23cdc47a91cf085210ac0ba881d102e44ac4a0895d0d0e25e44cf8a0703fa08746ad837f025e49ba0c1c49f091e2f945f4897d259904b60f9821c821b2fac32d8bee81170154878810d025a09f40c1808a84f3359c566408b81160f4c1e0914b0a22022c1de83d307b20f0413c844306ba109410b87af102e23d45698acd1efa273c4f38d8b0eb21d4c21592b91bd214ac0d38b530a673bdc683442581160ef41e983d9078209e4468844306ba1c3c890842515a62b5456689af1ec2279c6c5842908564ae44868de9034e215c42d87171a0e25844b286fb0c1e26e452789a7140e07f415b82530426207c19c867b0f7615cc142442581160f4c1e09121077a0f6413c844306ba1c3c79b88f5239e27bc36186c5100e25040348d1f12aa262c51d85770e061c043068d0710c60ccc95c8ae115be2b8c77d8a0713d23d84214842b112a0c340ab800d132a1e8c450877f0aa2013a13cc42504f22e4c5418b7e884b2c14578842515f909e63b7844306ba1c3c2868adf257224346f48279042e1ebc40b88f515a62b347be89cf13ce1d4c1bf8429085607f439c81a70172342213cc27914991436221835d1b7a27a479b88f5239e27bc215881d04ff05d489542799506471c46e408b84fe09e4299844306ba022c28682790a6629ac4e5867494d73cdc36291cf0d8625744df844311ea201c358835d13ce362c59a84292572001c15b467584f235ec79b408b8116021c04686fd23f909e6299827f04f114ce468835d1dc635cc1ca8dfd229627f4879427f96d2110c5d5827f175e28943e08927172643cc4ff89fd139e36f46ad88f504123ce213fc7a310b62844961427988860d74387827904fe14365698acd15b2273c77f89e71b1625346ad9117085210ac95c890d21e6082c0d38857056e26fc047803d0746448213fd2350df62d6c4f742798dfa37a46db9234830704b413e850d06ba110c33a8ad3139e2df45668d8b13ce2b547b08ad70a660f6424784a1093e234438791210a22293413c881d103e201c13f8a6b0dfa449486989b901be4a0c0a7818294d71c3c46885330cea2b4c56a8f61159a279c6c5848f093e44842888279103e20741ae8443139e2df41ec890916e21c045358ff896e3127c247857684ff123c24f851122422424377870f0d4e421c3808b71220509e61ae8443139e2df41ec89090942128c13f8e01224a258451b8a4f14d61bec6ba804f0f763f84882827923e6347a6bac5f70cf529ae25184a1128629ac4b2835d0886273c5be8909210e449452187050c1a281c94285a51aea18c48d8874501b224ea6bac06723d514ce484848f0942127c468844306ba1c3c8a591210a2219d45698ad5159a273c7b089e71b1615648d38d5b06f6445c10580d91aea46dc40e880721a61bf42994d758942128c700912512c2434c49b8a4f0bee46c433d86fb233919d6247849f0a2244848a590830e024b4c881450d891e127c13e812d0a1a0f6433a8b9316fe10945c54675891e127c1ec876f077a2424377844306ba2934518905b1aea2b4c56a89cf1ec215dc37d8ee721c21b2c068837f04f23f8445088070be219d449387289aeb127c247914b0dde110c3878f3711ea473c353881d100e15f435b8ee70cea2dc64938a8e8ceb123c2d8c8e718b91436096848f0942127c251827d11a2110c1ae870f229644842888a3116e22b4c56a89cf1ec2))) (q (q (ReplayFast.packedGroup 6 0x1d425b8c551173e216c3cb881716e215a444c4b718082216c3cb8735102e2a9c5528aa31efa36f46c58d530ea235fc47988f5121a0b942948181166e2cd668f8b34966f216c3cb881706260c247098f2711352cd62ea8b33835a341a550c3a306260e92535c25d07f20a9252ec0d306c20dea518c44d07aa273c7be838106f2036c06988cb06be1d4c3aa88211046148c68b49ef924a48624dec6370c7206546eb4995a11e354233ac73d1a3515de3ae875f0b8514463d988d2884f006c00e804480bb0154878841b00ba23bc288847f1252110c24f84891dd6109c33a89710aee30ca33ac42700aa43c420d805d11de144423f89291dd6110c24f8489185615de2bb8675137915de52e842780aa43c420d805d11de144423f89291dd6127c24484270aee30cc33a8bde8aef109c02a90f108360174477851108fe24a424f84890aee40a43338c2113de2f322bbc3db084e0154878841b00ba23bc288847f1252110c24f848906ba40a4518899515a6273c6f8837b225a034461085771799293e0f28146946311fc6118bcf13df0fcc0f28501028e0bdc5184995888623d440183db083623bc23f849f13de367c563912d18422f344ca83f303ca464c0a382fb1463064424249ef9e6e110c35383db06ba46124eac6fd1c511446288848f093e122402a90f113aa27bc6308929149d27be247849f091201548788667189e24a451849d58a2219ac3348c74937b2f7c5eb897187b627522bec8750f19144602e8443091e128c02a888b21e21c3c4f7922317262d3c6308b0513aa3164627912d0f7a2af455d8dbd1bfa27a46c58f3711ea356c88b902b12e24994401857d04123a1c4de851094bb015402e848f0942222c52e83d908860d744e889cb1b3e37444f38ad9158e3cdc47a85af14d62cb45dd8c751976012c10b8ead0f6a208c143828b2356270c4e289b71a3e05d4903842e94d7110c4ea912d18d929761ec8b4d197629363398c6c93df0154878892900ba127c244842713de28c45268a4f225a2af452bcdbd1bfa48fa527cc3325622f7a526c3bd07b613f40f28bde946330849588bcc93df4acc611457d8b5e25742be8a9912161f7c4124427884e1c5e3398716932b31d463788958f4e234a38bc65d192d109e63a806b8cbe319a02ec05521e201740358923093e30d424789b318c501ae2138717091e01ac21c8923093e4a847038a31112a41bc62d90c711ae0f643e58c59042e3e244e88d2922f2240e2908634912b248c7758d9b0c0a1ccc27488da8e2f123c24f8717084f248c247835d1c0e109c8378c5b218e235c1ec80dd0f96316462782170a561dbe1be86af9b2245e2213c9231c0e123c24f835d13662d1c57e8b8b185a238c4708ee7185e183c39e88651ae2270450386fd0df6272c52e8a93224a3d8c88b91a71a3e1abc2bd87f9084e1a5a38bc9231dd64a8451892970db6241c6fc88d7031622c4399467b8a763d1a33bc6fd121501ae36d86df0d9e01ac5878d9b18a113b6290868880bb123c24f848900aa0d74878805d083e2cbc5de8cd118c2247433b84391b361b7c302883f0e521ccc37784ed03ca230c5ef88531b8e156233bcc33123a4ac45ef80dd07b2238c4708ca51992183c33b8cbb042e474a33bcbbd165e24746198839120e3ed463a834f09f60fcc955467583ca0fcc28082f7090a064481245fd8c0a1cca2bbc1e507e6051a288d19318b5107e333865118cd07f664e86fb191d060e307869280bb123c24f848900aa43c402e8b2f177a33446438c3318c2247436d86370306366c23b86050e6613a40f283b5019203da0c1c91d120e060c6fc405d891e015487883db00ba1bbc0fe8c89173a2c3c628891d0bfa37e428889d518fe107c4818d9b0c0a1ca2288cc8907b610e4220843f083a107c63f87b311a62af45488b0d16ae2e6c48488e311c231ec64186fd231e434a20fc91d091e31445878b9d161a2d5c5cd83db0946122447088e3190631ec48386fd1f6a0d3c27f8725118e1e543df88d3226a32020fec6ef07b6123c1ae841f03fa144489383db06ba2af46fe837b01a243842b9cca70df63262288c3db123a1b6c9508eeb0e52181431b8d9b01a2313c92d837a83fb1bbc247849f091207f220fc48f093e122421c86ef03fb107c0fe8572883f247436d92a1252e3bac3968e21120d01761ed805506ba43c402e8bbf1736247436d88e31746107c4ea8bab0a2220e4483441f87b60d7421c841f120e20e45d582170f664534286cabd11a501761ed848f093e122402a90f100ba27542868c89173a2c3c6118c5118fe247441c88e10aee11d46cd8fb50c0a1ccc39484e909da0ecc70f88c30f0a0ca42f688888aef24744838fb5069e13fc39288c3118e214c3ca8f548a1b0f6c247849f091201541ae90f1083614342888c3518c624a40fe8be103ca0fcc28082f7090a1b7407887330e5a43840a08603022a1c32288c91d0db64a847758901230e18dc57080d10322242c1bd88531b3e2b1c4698795117e22f417b860500f914361ed89d5091e127c244850d0ae61b6c2884573986a318c5f08929256114361ed89d50ce614320fec67318ed07ce1a788c280bb0f6c247848906ba10e40f981fd00ba37c446987bd0f6614346324511923a4a847758907107237e431b80f117ad143663b891d0db6241c41c8c6c83fb) (ReplayFast.packedGroup 6 0x2bfc00b801500260ae452d874f163e23944a98a9ca3d321ac4b04953878a0d6c5778aeb006e005c00a8027002600d491a88d3157a2b0c55d8dbd1ec2362c688924725062c8c3b387bf0ed22c2c012880316ea23cc47a86a708aa254c43090331a0e347c36191e8a5070f1491a88d3157634446c58ac315122af46de835b15de00dc00b8015004e004c01a824707423a542528a750ed2200c41488f311ea009422a845310b63614485877f0b4e2cd291ac037006a1e543b3474f802e0054009874f246949ee2e98698a48f129c1d181ab121d4846410918b23d716ac479474f8f661d3c8f551ed817205528f5c3c511a62af46de88f3002e0054009880d11d229d23a7c3c5042e0d6c3d988d3157a37f4942837c8573491c15c83771616005c00a80130e9e19cc5374b7588a646fa550c4a712d3040c1d149538f6e2bbc57580271216243444c81ad094a17cc2fb8d208e9f10249414377a3d62c6a15cd2470346106c57f8017002a004c1bb83510e9e2c6c49482b914e51d3e00b801500262dd21bbc3c5006e005c00a8013006a00946828b1f16161edc4698abd1b7a23cc4018768857300dc01a82b9163e1f343b342b984e20f141ad8aef002e005401380130f62234c55e8ac3157637ec6de8dfd14462a246c58d1111ee23cc50d845510062084406895512b2347c53a895323da230c45f85f10f8e29a439a8a3505720df4108874f06ee15d4339804c86ef2bbc57580270a9e152c49a80c107462a8490842b98e6a26dc688835b15d6009c05e83770eaa148c49a824b12d20e8418782b8a48f068c0098015002e48d64728a9ca2ab11644f8c94113e1068e0d19155002e00540098a77153a005c00a8013248e29ca8aac013002a005c0d18a9d22aa2c6c91a8659156948d657980330062004c20681470286076408e51cd94de19a45395155a54200540098017160645545374b03881a4a0a0d1cb0315fe49ec0d18afb239a48d459751cd95fe068c8e68afaa4071b0c47951cd8066005c00a8013006a0e3c7ce83ff239a2c3a0d1c49f06c62bbc57580270886480c0d1837b1396273c6c58d1113ce2b4c48690591bd20e8c819842b226e3cdc47a81ab12c216bc0ba89548347110c24f836315de2bac9428f37129e2b4c5668eff1b16279c1d190591bd210ac05b81230346190c0875285802e005400986a70c5e47a2941c0330062293a901c03300620ef41e19202a4f72c0c57f849f002e00540098b1b24f629c48f58f37159a362c7068ab4a4f700cc00b8015002600d491a838f14ee0ffc3388a6ea4f30e3c26a8390a4b714242c1525593be0e9222bc94113e2115a6d9c7af1b6548d601980352469494646989c11575376612383cf1bb22d62923c6670cda4a8458d523fa08a2bea91ac401071d48ae44c85690ef148a642a873d1b5940be251902ea43f21843808912824f049c266417989a205e42655219866a40cc44d5211894e341a905c25b068e0cb2903c25909620ee287ac037006a43d2901ca4f15e547f610c844906f147e62529033121947b65778017002a009c009885310ea24344858a69094a2cd43cc8e18a3d7005c00a80130d4e1aec8f4cf8b1565049e0e280fd006600c4093813f15e5474e0f28500a39b19ac53751c794ee199c53951bb8f66085c76cced911a546de3c591af8f2221f413351ab8e721cec49a51a79ec2226a8cec40f11b546661238282a31f1e5400b80150026249c4918b07004a158c40b8d0b16462b4c3e48e8714b5461e226833d230b216c7f04b6596ca0dea8b0c33d15d145563298b12a29b249c6ff514b8aa23c6a89ac6fb1cad449e2038af2a243051c0a181b103d5445e00b801500261e543e087c50f922c7c0128db314b5444e2ae8792a223158c012510f902e0092881c0df0a5a149c68b50f59006205c3b48b1ea1e727045664f4d84323d32875c833106201f2843c407210703cc1c6502580f201dc4274ff98aa61554684447b88f211ec03e4ff395a623d27b5ca3513b13d8e42988be9ebf2a143bd4f4f8746348e69189d89def10f45684d85913236144694ee7835e1caa771c30d03ea0ad2762c22f0ec93a5e19e87b911413a1e22683d3042e35d2710c49506b63d7c6854e158f5e1cdc42b87511baf3f446e3cdfb154936ce39b92c71e9d2636027898d1471364622881cd09a535ee47a88f308a2113c2d392909aeb3df44e78d678ea635464658378836b06d40f34d318b3e14ba5d4d2c70ea12df6117883310620e2c1c7819100f92a5e5d4801b00322a5a5b8c90d047a3dba50dc453142f208c47a4a0d8e760d7c51a4563902e1cd43cb885b16e2242c2b187791f1a3dac5428efb005e16ac6fd8dbd154e354c47a92c31132060417280691c021c4c51d856d009d158e42d8b7112161e5c39a88170ac6175450d8aa7154a3df46de875111e6141c5068a170c82155a506c5ab141a18b42974b3787de0eca59ac0411669286e42d8b71121617542b18041121a2cdc0d687970e6a205c961889912c2250c51b8a1b16fa1d446948ad511e6346e2d38713009d2df62ea85070b4a155c37a804e96e3216c3cb8735102e2b8456f8ae31efa3bec6de8f611aa61d446bf8e131d8a23cc47a92c311360b940f785ab060e060468f895d138a267c19f8d0b0435158e42d87970e6a205c5b8890b15c22b8c7be8f610ac6)) (q (ReplayFast.packedGroup 6 0x3f52013c21106be0df200bc3f1077100561fc8ff08027009c00b8015002600cc57d8b0307de0fb45798a76960748fc019c017002a004c58191c7160646d458d91cd00662c7c00b80150026237446d8919231e2a728e6cb03004e005c00a801307f6473291ec7d11abd15e62bc8d5a9607004c00b8015160548d637d9150a34b208c22788f4a24f06dc08c50f58df63b72453c8a70e5d41163e38e0e9f170d4c7c74e6d889208641c04b2f8dfe243a06dc45501b60e02595c7011c512c4e432890c961f148c39c875496170cbc265439f81fa0e7a57fc603117929c624c8d2094d71bec48744918f9229aa039c19f0342243a01bc32704d100d61fa8d9480670054009801709222cbc0198a71006e00d45858aff0f9e296c0458a5900e61da2585c491247a2cba583c33d089a3f82019c027006600d41f7838e95ff00dc01a876695ef132c577c8f500eb36f44fe407380e601d447488e510992bae1f981e509f1254e11e83ba8923005c00a8013162611a632d8a7286ef077439541f79b7a342a0d1c313034507460fb81ef06f1068e18384ca824f0d9c3098a34806302dc68b40278026005400b803115f62bfc093836314b211a454e8b2b03462c1c0198035092a009c58d838f07220ddc21c88f715a62b646f8894d234a133459781d1224d009e0098015002e00c457d8aff024e0d8c52c8469153a00cc01a838f072210e40138025092243d447a449183462c1c57f8495165600c457d8ad315b237c44a691a509962cbc19e840515ed009e0188afb006600d41c88439071e068c5838aff092a004c00a8017024e0d8c52c8469153a0d941b388cb16562bbc575802712a623dc5698acd15b23bec6f88d8b129a46946f4890d121e13342658b2f0616068420289231c0e48f42488d0714b629a449b8e6d0efa152c585495380622bec0198035072210e41c78b0f165e101c00b8013002a254a587c013002a005c0188afb15fe049c1b18a5908d22a743538f8b161e1b0c36281a3160e12545958aef15d6009c8d28abd15762b1c6de8d8b129a23d44868de9121e1334265830b03420b8c6904469806600d423483909ccb04141d3412783462c1c57f8495024e2cae0188afb077a4112093c03115f6068c5838033002e00540098035024e277477f89df151227fc56391a5165e0e3c1c88405080e10e452d8a6f099a132c19e81d116562c6c24889231cca381c534923d163e1cd491a877ca47b00dc01a87cb0ecd48d600b8013002a381c5348b130aa229ca8d2c033006a00c457d838f002e005400988d3246a2bdc2018af394de197c55a412795fe005c00a80130746049c4ff8df1247a29dc0188afb0066005c00a8013006a0e3c8d28af30806296c46992358f6648d458f51a595fe005c00a8013234948f657f83a300622bec0198017002a004c01a838f080e29bc8d2c10515692c8e35888f6824f2bfc1d1803115f6068c5838033006a0e4421c8126892300c457d81a3160e2bfc0198017002a004c01a838f0722101421c8a5b0996091c19e8b23165601c64918e068063068c5838aff006600c400b801500260efc1ad928315e612445898495234a0e8c07e813f038a48f4572894d1d2601c452c51a59626124458d81a3160e469457f523d8346124457f8b13160e396c58d51a59dfe44565708e5a80e3005c00a801311ca23ac54e807114aa3d7c58750b7867a3e762fd88a09d57112488a42df88920de416f84ca964f1aec79b4a9f933a0872439c5d50ef11f7e4fe8dbd1d1114ce4678247216d12460098017002a2ad42488017002a004c9418af3253a4a642078a5b1f3a2c3c3068aff06b6068c58383bf092a2c9c54e92b3121a37a47e4853310e60e82299caef15d6341c51e844d004e276477f8dbd1bfa28d44ff8d0b11ee0de43ef85332556224417386c3104921ce00b801500264a0c5799299081e296c57f8247164608fc11e8aef15d6068c5838495256637a47e4808f153e341c4868853089a0d6c1df80330062009c1d18eab021204fc49b81c5099a27fc4fe89cf236236f48d288731a161e3440e923ca567113424a835b077e2b845729117939e3bfc4a68379074209cc9554f5f8d621bec81e8e88964f068c5838aff092a005c00a801325062bcc94e9299081e296c7ce8b0f0c1a0d6c1df8075006a24644718a550df63d7c53482470742276477f8a3515c21cd448a8b1f164e17e27afc017002a004c46b911711c229d2248c017002a004c9418af3253a4a642078a5b15fe0d6c0d18b07077e1244198824307423bfc4ff8f5f09954ac637d8f02a557113426552a186b60efc249810b074547ee10991faa34b112c8d2529d9f3a2c3c00b80150026194453b4e93877e122c7494eab95fe0d6c0d18b07077e03f47555299806600c40098143028e4a460d8811ca513243c6f4896aa507004c00b8015156a4a0c32c8b1aa5072c4c941865325414a0e0d18b070026005400b8a9d15fe2c4c08292830d4e3dea942c7d108214a0e0d18b07089a2bfc589810506b60efc01b80330c7a2c3c06e837b139634447554f5f802e0054009844d08762a744728a5883470054009801703462c0e7ce8ab292a729bc589865d1615068e0d18b2f002e004c00a8a730cc219a458d8b0315e50ae61238f5e8347068c019803505722bec22e83908e9f099c3c942b98346) (q (ReplayFast.packedGroup 6 0x38828ddc3db2375074e05381d2a2832c848a053098e6e4c22755c3d31d5519ee41d867a95931e7456450858f7a421285ac79d21694e4e3d0914aa6531cdc9944b3381562cca903c3f1240d34c62848d309e230b7478851d5864247528e6c20323994e46036801b003200745344aaf80da006c00c801d155d449e0669126a71f01b400c801d00362d729c6cbfd04ba330a704c06d1c11468600d91a0a71708cc3b45389893e425a9c3c01f04523eb278bc3bf1e2d4e161bc838106c2038a048d2b701214e0e02583df05154e062ae87909fd317ec3d088551fd2452a9bfc01f01ed4df67d6933b003e4c129bdc7cb1add3a863dd8ea0a6f3110c5b2537781ba0f0c1bd5375887a45829b9c44d26e312546a68e569c171bbc70546f78dee38a29b7c0f326db100c1c7536b8d4e18d29a5c44311e94d261fe838aa65b12549664da5847a369292ad25515194cae49290e29d0b1cd474249f1840608d222dc9f108b5435e079863a9eff04241d24f6981e60e427adc44d1d0e3fca723cd291c8d3cee12a83b29d8f122c7634d679bf637f46b34f35899a134c18483409dd70d6c1d24ee98e7607bc3a94d6d90e224341898b98942f111450b4d4386b6350a675d0af1bfe03da5e0c02101ed2ef677e891297733c8c4864bb582324c125d8c9a504a52eb617182e909a52e861708340973b12644874b998e6a1dea5cac6f112152e461f79200971b203439b8ead0ea62e2621c820907152e1610082348a230f842884b8190362552059c4950e6a1e741238fbf0ef502be42b8a111fa102b61238fd2812b1aac6f280938de2395a048c863114101b67ad8b9900da4d22037c17b099901b65d08bb517222e54775848f015e3dfc0598ee9173a1cac377892317724d2c5e0843d121e2b944a6806d00de2e1419e90e909962e240568f3b170101be7758923177235b41fc8bb11fae2eb2036cbb517222e5424780af1efe02cc7748b9d0e561bbc9a58bc1121e2b8477f89cf012a024438690e101a210f40498b8d06c601b486b8b4480db2e34261806d00de3cec6759345170102b605683c917192ed679a8bbd176a2e549968f68975b4cac5d64f69815e3dfc059872b0dde242c9a58bc1012a024c0488ee9173a2e0479d8b451dd6248c5dc8adf1b7a342c4038f689d1f11341ad837a976b3bac4748bb51e6a2ef44918e8e972b3bac5ca8927177a196c5d053698d6e1ad468f536788a24d9636288f6a6c70fec46e499587960e9a19ac33513294d8640f833b11354d7e3e088d89b4712246d1535d921e205c80240b187920374226835b1a464d12056c0b1015a0ef41ef83d5170a2e246b68bb10ac62eb411787cf05514d6e4319052a6b303741c05357903e23d4170889aa6ab0fc47ea535384520e429a8c49710e224329a7c7bb1b5f012c1ef8daea69b10f447a45cb8b96175c44c534b9dd624649a4cf3517794d1e42b8f50a68b12546935343891e35aa67fc7c319fd4d0619e84d29c73362c71c533f931e075299ec7b91dc94cee1c780c91f594ce617184ca852f0eec14b83b4a66f20343a95335904223ca999c6b511e540fe6fe8dbd08aa40fc1c053318d221f844854e83902e3a0a997c6b111e54cb632e8ba080eb01d4266532b9232158c5e053298f5a3462993cfaf0d762a946de8f42a64b17ec29588991b8e1d42742c6bb1d094c8e1b191f0a64328d498fc9d91a4d4c7630a90ab14d54c6e252886312254c666c58de0a62f051c0a280c902394c560798636a6271d54465837c9b8b12ac1f480772622061c0c5843709f223a418c8dc507154c461f4838ca61f10f460e530d86a222fa985c4771069289e3da8217144e2ce2984c8050fe14c1e60e8f67188d4c161db803707694c0e0c98df5248b008407c4ae989160d8c574924508514bee1c7838b03224bea980c38b25ff1194233807ca5fb0e3c1c587650ece06442df92fb85fe01f297cccc125ef1edc63752b786124ada97ac7c91b254bce47988f7103a111c4aa52f1880a101c02852ef8656130404f88869a33201468c52ed8b82065403e51538c36454a975c6a511d606bc0c28166a14b1a6434881a502ea4292974c9070c761d841c852e79efa273c6a88754a5cb096c3c64ebd90423af2971c925069e13ea970cb8d0036006400e8aaaa5bf0d4446352dd921a37a4039830b1a0d4b6e017802d0eb14b560348a9b10494b4e3a68d509a6733f46998ea2a5a303b407a816894df2e0400d801d003229ba966c35b077e0e82964d2c707420e8c123810517b14b1e64891291879265619d8d208027004c4ca447b802611ea213c013084d37360098dcca1d7004c8754b7d80262df24dec0131379468600991a0a103004c84040998026026204bc013012d011600980448137004c04d40478026011a024c01300912d760098b5c9f6f004c7db4849802621227dac0131f6920b6009882c9f5b004c7d64df9802637e26cdc0131b3535260098d4880fb004c03e4835802620d2960c5bf0a7d4aee29f863aa53b1bec48552998b661652941c18902cd48fe1698300a39b0bbc16551c788e6137c0c5838ca36b062c27f518f91ca13027dcc3c506b63ee44694ba587fa2e92599c5cb166511a62348ab49fe30e341c8840504692c7e2fd8fc4963707d41284b038e0612644894afb90e21dea579c215041a345a019c3f10956) (ReplayFast.packedGroup 6 0x1cf49ce54bf89621402a5ec3510f8e0a9aa31c07d28ba518aa5dc7cd284552e61b589c0a6d714849b5549984ae5262a5bc22b072517d62fa84d0a96b1f0c3c650c1829e4302a59c3e1223152c60898418a95f201c5834dd7a5b220146eb54ad88864d2ca55d221085552a61f983b8a94f110c81154a58c72386c07b54a3822a0ee2a50c66b0cce2f32a4fc44d099952761fb9029027d526e20c83b6a9331f0c3c8549584ba0fc43e39494a92f18243995495a72e4d52a48c31d118552261318ed50f2617b4a4884bb037e4e84a44907f04521f6aa49cdd70ea552462f681c10656006aa47c34d059d52362598e0907d212c49d083b6a917220443f93a0a91321ec43e93a0a90f26744ac548590922302a41c3eb1fa9520619e8fe0a8ff007400c801b156951861f59460a34f201c8d34357854e0a9417a8356a8fb01f4a3dc53b0c6951e6304872aa8ef31b463b8ead18e151d617a83548bbb17742ae5473a82618daa38c229071d51be6df8dd2a8db40a40a2546b84624bec3b449a383de0c3416c89a2a8d310240f28140a8cf0c6c1aa51e990da47a2a32c3f31c21518e077838ca8c309741db545f8d621a5a45cc8b9115e0c02a2ec47108de01f2a2dc0f100f909ce22681a309960de416f8273134709444d1821c806312543b9873f006148be22689ff15a62b8495584cd1a163a2417192dd02f648baa2cc4cb1c060de2a2bc3f911b95156a2a8bcb07962f1aa2ac3e307a2307a0dac733036a1ca2a29c255008d00c622683bf06b624345708adf15ca273c77f8dbd129a0e841d18e891a160b7c1bd81d102fe16bc018545185e20b3aa27cebf1fba4d32a26c865128e3a52a25c33d22b10886110838a9b9f2ce439a8dcea6d3249c46d442195c22b7c5488a0708421fca932cabd157636f46c592b926d249944308676a4cb128c8e7926512c24bca9b4cabb1b164ae455e8dbd239e243c6f486ff12c2341c9b492f2a227028483f9112a893098c12a87d8a88f1cac45bc8b70e5951164328c90a887118422f807c88db11b4235807ca88315ec6904f1387163c4c1c84f3f8e6e3ab44068f3ea1a31e348688790a87f12ac1d9543d97de0f84629543b8aa21bec6344e7f921a37a473f533985d24ce2a1cc3c706ca08fc7645437a86e2fd43d38cb4a86f1e643d98bf6a61732f43d98bfe80db01b498552ed80da4bb2978c06d25e14bee03692faa60301b498052fd80da4bf2009c06d002511ee036847a884f01b42134dcd80da3732875c06d21d52df60368b7c937b01b44de508180da420200dc06d003500660368018803b01b400e4fb780da3eda424c06d10913d760368f5c9f6b01b47da482d80da20b26fcc06d1bf1366e0368d9a9a9301b46a4405180da0142029c06d00a533660368cd880fb01b403e483580da20d2a1ac7350f321d42a19c06d0dae1b4c03e5431831a420aa17c3d71a01052e4ac814b12c94cde39b9336a85b0bec11c542b80da014c14f542987aa2972916c06d003a48b2a13c5e90bda3b5aa12c9371a3e0d7c755542380da08bc76287670b7e4beaa10c49518bd16e639687310b72182297fc06d25fd507e17d81950905507617f82fd0725506e07783ff071950664ba8990914f2294453520d80da0074906539780da0edc3c893970f19505e117838ea82b0ca4133541380da1b6436e807ca82312544894ed98f563b6252cc06d0036006400e8a58a81f102c80d8c131816301c5438c170aa2216c3d0940f0ef2102c5438c1710b62a24571941111b540465448ae3202150464938ecf181d503e205873518221f3c46f8927281b1954607540b848e1ea43be4a8788162a1aa04c5e30a3a1652a03c7c90f19501604e80a10aba500e0108118a74b06dc9d248b38e5a22cc39554018316079a9ffc80718294ff63df878c9c17362c70553fba55e30529fcc673180d4fde60c93f59816196c60353f387a230029dfc1c1277d4fc6494930c9347268c4cc53ef848e092c10d53ed889e0cec26553eb83ca1cc29f4c9b712a947b634b8691034e47b29f3c34f0a054f960e0872ea7c72b7c68753e1893e0d8c1d441118222025a9efc1dd0e594f768788c02a7b723cc6db8e56a7b3158c60b53d780da1c7c0f1882d11854f5612c8e728beb072c2fa53d398064f467a88db726994f3e132878ca79b127c9e5ca3515be24529e4cf1f1f094f1e4328c14a78b07ec15b41a98e06243c0d4864aa78715449e0c8651f194efe3838b44a77b4d349ddcdb724e14ee643280b2a76f362c502890f12161a4418b85d31cfd4ed613283f50765419e39b9066a76714ac9d8c5510f363e329d7cc0306c6300275ac3bf1d694eb687988f2a757310c10b8be69f7b3ef45f253a9877e0f4c5f253a79892205c62153a5819a059a9d1c3c90916339a9d0c06d0032109a9cfc735273d3e0639a8f80a73f1de43ce879717f5335666a8c7d0d62326a9ced1f11e354e6e12c83b29a47348c693539980da006c00e801915394e5e0de8cd8a72b0ca48d0c06d234101761b6805ca4531e8c914408b84e2022a742c79b1d0938564028e1480530db4014534587924d12834c7dd20d13d364088f4c910b01b40c3807c9107220c0508884931b02ac4c6528f8c1e4a3a02ec27100b94c963d6932495e700b45794dd98f4e37627fcc0411ff101561b68054a25f00fc8974e21877e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x389e00e8019245a29d452f92af004934661238674890323ac2404ced99da30cc1df8c6099db337467644dd9c4e243c5708df111a65492240c8e3090206e45b044d7a742222426e83b68903346424086a5038212f426083b12b1e0fd43779589091214843ca85410a8a007403d87070bda135ca7b9281121e1f245708adf046a3df46de954b2b0210e41c593dca9ef32f4665873729ed135e1fa84890f2a24943e887c5118608d426b838b2a9d563e0e094f3003a1502ac5c91f11851386104829e89bf138426f44e38196138aa9cc3630c1a48a268cd58b1a31137e26f8732a50353d44878ae115be3df46de9281200254e2940ccbd19964a046675581a00223d268cc7950a42238cac0832706561e4ca7a809d090212245b086a50dde389c4878ae11df654bc3a89001199632246678d1918ed562eac5832b063a027405095890902230c5b089230e161a92ac6ccc30ac63332ac5d581064e0cac3c9809d09121e5429088e32a3a12045b086a50dde389c4878ae11df654bc95e90691912194464c4b618a8215140108b60ab1316dc2a25587863a0caca2e84db0b6e230aac2d2eb0e55560e03c807b0905560628c8540876323ac1d8557daafa32f46658ccf121e2014a73557f9efa1d42abed001121e2b8456f8f7d1b7a1d4447a957b98b211346085579844a0c02aa9cae11be2549a1d8c3b12aea006c1918e092aa61d7c10355778cb63262abac1c103721a944738adaaaa7239caa95571867a3162ab7c93111b5554eab783b115b60274011801f0a4214fc03c81670d4a55c4aa95573a1ee47fa8a2cc77228a32caab8c2090dde12243ca9534aadf0ec419580230aba41f2ab4d0012ad232f258fc857163d55b6800875911ea310c2218c10aad73df499b5569999620146675567a8aa234aab2cbf5196a32dc6158b131dfa3d9aab1c90f121a541442d9506aac3243c5708df12abf549caaecbfd1896022c60c555b9252230aaacc8072779554eaa99557838206e4352555380363824191820689c7061c0b343b1813e23ac05084c1097a0ec4aa9875f0a76550c16784e30e0e239c67294278f2a1f2c3e7955689c7239c04f80a109820b3c25e801f0f2a138ca1387cf12fa555e8788c39187a31146238c41189215448088d8eaaab304c6058c0f182e4044a7754278fb25124a1383f1076e014c09a863689c7028404f84bd0f96339430189290e5e4bac27185e71185523e8788c4ca84f1f64a2483f1040e523c14f42cf8142027c00f88e704c6081ca1382cf00ee059c35285e30bce3b5aaa9c09f11d6028426084bd0046007c24485210f2a14fc03c85b30b6e059c35288e711c61bbc38385ed284e54a4a8884dd2aa3249446d554fa1e2300c9d59534aa531e54a94554d86ba38c2aa5d00126962f9c8c58c42a9df304c6058c152726301a1d8c02329de0ec2273c72909ce1caaa9ec855100e3f82a9dc73d0ef5538e642860d19291366641873d19010ec6a71875f11d6028404f8023098212f4a9d85f907ea01eca9e870711ce0b3c10383b111c601e43e79029003e13641c580fb028643c4aa4cc392a8f30f4aa2c65d1791550ea2e954187d20e2aa9fcc3d0c1a30eaa9ec09f0046007c352816700f214f2a9dc8eb004614f404f801f00f2059ca7986a489b3532426c8145270d54e63a888f329bb537463f5535aa6a53d47be8efb0eaa54baa9bd5332a6b2b8448755339efa3beca979531a9ea54aaa97ccb7191e32d4636952d8aa2363aa95c75520d2305410b8bf8aa5333a4a8e5527a13a234aa92ccc91976419c66844dd89c21374461552380f614faa90c3ff2105547e6658b13198954766648cbb198633445898e2520d1546ea8c890ca41f483c6645519996e219465a551786a624bc4615515848e5132a89c7952a23543ca814221880a0882a81cc772a06333aa87d4f520024f049678ae11efa3bec3a88cb7191e32d49c98c6caa1b10141c553c1a00233046638cb9192a53e49e0550b99321bd46595509aa0e158ca6fd4df191d541e65586f51921541664a86f5195d512e62d8cab19222fdc65f8bd91da243dca2555039932332c6598cc520224e4aa80ccc1289a331aa7fcc77193253f632e8be0a9f741ec5ed54f99982154463954f7999e32646658cbd196620143a88e251da153d67c98cb70e7a32d2a79c70719a553c664c8c890ca62f82a77c58b0a7953b664b86f5196153ae6638cb90e6e53a648794e79c4a1d42a72c8571fed538e0118540a9c3158c65554df8dea32a2a6ec6bb1951536e6678cd119964abc65e54d998fe320c64292af190d3a8e64b8c8f192a3a8c64946658cca53645e7865918f95366326865317a919966468c790cca2f42746cc21186230bc6168faf18512ad62db853c94ab011402383bb0912026404d8097168a5364a6d8abb1b163a34429938f27222c4c53a88e7156a29ac52a54db91a6536c52d87bd14e5536e04b80490136026467f93910f4a29caa6cc3bd078a0edc97054d785c244aaa6ac5a72255534ea00872aa223444452f54d1836e033408e54cf8c121cac2cb92eaa99b201439b8ba8a99733143588c9ea99301e403d8484a98f051c7eb9028850f085c1e98286a7d724a49f5449d8f322e646c388d28937126c24e8d06a98b08bc1fe8392a9870914434c8690ef517f649485fca98316dc2de8732a73b) (ReplayFast.packedGroup 6 0x1e543e19560a9e71bbc3ca87cd0f7e526c796d553121d2e961d88481026a135c7f2953509820284193832b2b263cb418e83270ebe1f641fe8ba50716014ca2e85370132039493c4f2daa6a135c260813509021d7c24487952b0e3cb41c5537d98ea325c32e8bde9fcb54d426080a115b61d7c24487950d4a138c93c8fe49c6356a4a938abd15862aec4f48a891b1624349e38f9514b238c4a8f4a59988a4c1c5f344d7826a12c4a9a84810ebe135c3e587c10f9e572ca79937d14b2509a9bec3f507164df426d90c2a9e71f041fa875f0d4a138c1c7938f92fa509a26bc135096254d41d884890f2a573426b938f2b52334c383801d003251fc3288ab294b31c1c9df805514b14e3ea798ab5910e4e3a26bc481026a57341d884b10f9a1efc134953509623394383801d156a135aae6c1352a6a12043af84890f2a57147f2cfe52b52572620f8fe69fcb1efc3e195cb0d4a0524ad795c91fca56f2ae5c5b30a3614f2ae4cc4b1992333460c835d100e52b2ae3cc4510b63122ae2d54307d216cc1c784e30d494b1e61292c717dd570e6578cab195a30a468c8bf2ab8351741c8413591c604d2191cc4b18320d742154135aa6a12f41d8831d064612043af81350a7214ec04c95bf8c6e56ee07680eb08fe0c0403e4167883e314209ac1670dde54d425e8327097212043af84890f2a04d43e587c10f9e56ecaac95af989a015460d5559aab256bc48795bd15c2193c3228efb18de363c63855af921e2b845728a49129a56f4306864f2b5e313c61c8c0721d22faaadecc3d00aa302aaddcd6107de03f41c584390c4656e664495b7993256d63278c768c4755644878ae115be29246de88f711ea188cad788072b6731c4ad8c64f192556be64a94f90c9555666418c3b18a2556464255ad900e324a09ac1670dde54d425e8327065602842448795026a56443c9949b121e2b846f888d327ee4cee20f83d718a104d60b39535097a0c74193832b014212e4240875f09121e54ac8879326760fb41c783b7026a0a7cad491518dde107c61d8c5122a22fb299dd535097a0cac19380a12b221e4c25c875f09121e5499d8f2d877a3cb2ad5c0e9019d3cb63778f2d2b514cee99d83b682cf54d425e80a115b61a9447184e30c6e059aad4ccc918ea325c6618b130aa2569677e8d8eab43551461c559b98f2566663295758cba2f3aab6cc53189e316c9c98c5eaa6b027c56d955682cf12e4240875f0762122425e80a106560c9c56d86a50292138c0b38021019a0edcac887932a6a17e46b0942711aa16dc3945535877a1d7c3ca95130722560c29e5513a936234c55e8abb1be227a46c5890d1c4e4f1c9938b0116962e3c9178c4ca64f0d7421d842a82cf12f40508adb0d4a138c193832b0ebe026497581670a3214dc0c4879307224c9c3e59479284d4c9e25e80a10912526c993892d0c121cbc674532789c612f419384b90f9a40a41d69326a937321c6258cc9192e330c60c835d0c1a42ae39e90ab16250eb609f83ad028d4c9eac7949a9cf7523c73d80551876311c61c8c4518924c9c6204e7b982e304c6038c0f182a4c9c6044e2798ba2c4c62d448191d61202270c8651229120647184812aea0ec424484e11cf6389c26092ef01420c9c18e95992a265644a9889270f26236c20587d4aa631e5429086ef2ad253ac3ed959b2a624feea6d890f15be36f45708f7d09ba55b4ac0837318324fec6085531a62a18dc02980ed01ea0a7c04c822b0a6a01f2a89d5752b4a389eaba852109625684377951312fa389aa88c7c92a21544ead086ef0a4233941fa89b309b6544cab484890f2a1f244878ae115c63df47b0952904120e2c87893aba756300aa94c75918da32dc5fa8ca91d4232e2273d5752b2a2b6c2ed84e6a9d32b847be8efb0ea254ba73dc4e1090255d424485210f2a54a449494e9098202841958327063a566446186ef0e3e564ca9a87d10c6e0344857914d11b60ef4ad4953315c22454a8c95311502367c9e38f951cf60dec22193aaa78f4f1c6095535aaea53a426080a106560c9cacc9529063a138449488c32b261c7c37787952a694f0e40693c2ab53332c61a8c1b193233145f088651a863c0448a5535863a1224290951d09ba0ef4281958719c60f149fb54e9aa521384aba83b1091214843ca84b12a6a1bbc383801d00324e6452f8a750e6e2034a745535890254a4aba8b6d2a6a1a92ad3c3e9167954a6aba952909825664aba95a5ab3e1302a94c4e109121484ad295a32a5156963e28ce4ab4724944d955a1aaea18dc2718b6d0d4913862409575091214843ca84bd0972028419583272b321bbc27095912b421e4ca7a957d0c6e358498a80ed0231568605095910f261f4aacfc0a10e1556761fc88daab370ef426e44e1aaea12f4acc86ef014212e424485210f2a1c2c27087d10f8a248c7029537189a32f46318c1b1bc62ffa270c4812aea12f4195831d2b32122425c86ef064e1382a9ac4e321c1138605085210f2a564c26e83bd0c6e14843ca83b70192046409a87d709c254d2ab9cc4318b22fd46548bd72ae649c2abac09f2ae9566624080a1013a565e56d95958d4a138c31b55938f26564628c855cab1f033408c554f9996552e4328cc4aa4b31b4a7bcc8f0cba2f5a9eec5b70c0d389e3838e26a55f08dc180474f8f921d3a940c0190049)) (q (ReplayFast.packedGroup 6 0x547400f88d305a22aec71c832cab27564c213c019084e46841dd559390fa0994ac94cdd99ba33b4600560f893e30cab06d0f1189630e43368c40a523313424f8c34a0cf582424f90669683051c5a092910285582e6268cc5199630d44328d0ea0cf419c6215609ac1230aa833d067188d5826617908b20c5581e6728d4b16da14fc2a085b72c0558166218c4727561cdc3aa56038d4a1cac0d79594ac03310c2478c58abff53d43a8908b2bea41a44788fcf188d57f6626848f18c554766258c61091e5472afdcc47091e3172afccc4b1866127ca8e55f7842e306a6a5c6cb1a95490e6268cd117fe30d463183cf0916490aafad12911ee3e147d4403791d600daaf9cc73192a19745ee55f1abda243477e95f0abdb57b442d8857197d57c64868ae31ec22284af7ccc118e6325478c8cc6abdb33044328cc6abd71c1c2f755e98f9614faa50c6cf19c93f9ea508fe6abcf30ac1e28c10abcb1f3429f55e399261bd465651c1a382323aaf0ccc918ea330c6668c9719a23d0c7989392abbf30bc4038c30abbb201caedc855160d00de4738036abb343c4acecc4124f330e432a8c3c9f3331047678c3c9de7312c79b8c189b1b0f3c68a44e5a1e23e6226acdd318a512e663b866d196504d6644860d193100de01b875f026a16f4290879509aa008429c88e309ca3bcc3e087cf2ba61a9c2448fdd24f212e41f78d8d071e10e40689445a88a23dc6658c8918ee32646628ccf10ca15443068fc3273951165698acd1486362ca9a86310c1a2434a228c92aa6b54d46414ef391c61d7c2de86a709121e5477995d52b525674ae795b92baf3cdc60b8f43182957563e195d3ab9e56f402a8c09247f193c6034ef38d4e3f74779927909713bce2448d8d1e5a3bcc5668d8b2ba24af420f890d10ae32126c6c39107160fb407c44e589aa04d401088e3006e14e43af85bd0d4e12243ca87cd0f7e1f2c6c686d1247e12e493c84e4aba3321c64b864f18e91396ad4909d2b3a573c27292431e6e2b8460093c71a1d49e693c945d2a3f03e41ff838aa47f12246c686d100fa0084353951f00461224ad4959d2b9e56e447b8439254a0d3c258923eab9f30ecae6cc390c9e30f2a8fc4892b52547c07c83ed0716567477995b8ab5b193c64c559d959a362c95e841f2a6b2c4c640551f871e0e441de88d3157a2aec6de8d8b1de6547a6c6c6ed1b1a3f760c981950721135601b875f026a16f435395350d9618cc36a8fdd176a1f0426a84b924f2509a26ac75f09aa3ebe3e787c121e2311c6268c41188a312461c8faf1e85135600984d4aac3027cab04fdd826a54d401b87cb176936368788c47188a312c5f38c03187221941ed890d1b1a44b27d7cfdd1f5d565e61e810517915636a778c16ab17332c63b8c99198a4e4c66755359bea04d2a57cc3b00aa3022a48cbfd199a3064a578c60a55f0fb41c7403791ce00da952c443087a3012921cc4d186a3314668924317fd44a66218dd318b1139677f8df111a6312c5fe8cc3225230ca1c9d45d0725136e195949089ab12e41d6c9311c0900deac583ad026a16f495295350daa50cc31986cb0d4e122429087950a7e008c01b84d52b1a0b4c3e484db25de1d3a26dc9b32b4e139426d92ae89ab12f425c8931013e236c44383ab07f21e4c3ea403785a61e543e887c5006e565c1a7892511b637fc26a92aeab2f122425e84b9037a35846b5d0f1188e310c626880d1ad5562e09a9535176b1b2c67243ad826a16f495295350dae1b54a1986330d961a9c24485210f2a028404e832b064e0c749ee958b0042008c3c98ce5075a2ed4ac6d5691ad6540a5dac92503e50eb625c81eb075a1f54498959c875b1f44461902911aa0eb45da558b826a561e2de853eaac302842605535826a16f42a2551b869e562a6b5d4f51ad53cb66448c990ca233426b5c8f315a62b347be8d8b0ea2546a09ac8e702692aae97f839094d330c45fd8c5f2566305a273c3cb11a5137e65d958d19a104d6475813489af2aac53a802514b629a468c84819dfa2c4a1d8c1d104e504d647181352a6a12043af84d70a760ec43e584e70982028456d86092b2a1c2c49384df11b5139e3e08013271d0ec624084d70a7614e409a95350ebe0ec424487951e5a139c2608327063a026478a95610dde35acaaf890f15be36f4a5388d3077a18dc14f80e700a5529e6258cc919a23334a538c1889cf14e4a9a84890f2a12c427386ef2b0e3394487870715c200649c8947f1df6009453a914b14e5561e2588ab5277f1c1c6724f2d8902135c29d8539026a54d43af83b109121e543e693bf09820264ac386ef1e2a18dc0738f2d26f93c56a2e8f14ab0f54d426080a12b2d4efe24087bf0f9a135c29d8539026a54d43af83b109121e5425895610dde004c4878ae11be21224ad488d319ca1c1c9df801907b6296a009c3e900260e2aab0c4d7026a139e2738ce4974b2c4c622835d088615249a544d7826a12043af84d7174a1f2c3e087cf1fea10041c584db1bfd554ea71860d2b5954e66658c35198a3d9c5ff54f391ee1aec64194ada04632127fad4ad1fea302aa56cf9500aa311ca9f8c1d188a2f9c9148c489feb305c6018c01182a30245f1953918253f961ae94ac974b135c09a848109121e547f286ef174a53ccaa995a9121e2b846f888d319c6107c7fa55538dde) (ReplayFast.packedGroup 6 0x1d7c29e85b72b961a9427184e92ba5109e3ca84270f861a8c29d8ce52c1e57b449686370d421bbc7aa945501e63372351d60f2bda24b429e8cd30b6e560c39486ef19c23d52213c4270a761e143518ce48f0b312c6648bfd19a233346308c3310ae3d4487b93748d471a8c377906515c237c4aaf93152acd1a8e49686a18e521a8c30444278a7a16dc350842719a51a866258cc919a23334630906f100e215c13c934c884f24b48a88728802f5004396401384da239c83e875f006e004c3e18017084e514c31b460b988e3a546224427abda1e544969673052e0b3c67287072b2a176cb3142cf95b64e8421382590d4a0ecc377965c802f157c44195cb0a7a16dc1678297002e57ac672401787e2481c9d0924b002d0b3e03c95ed0f2a560cb3093f72ce60b3c37786a5274a0a5a167d33b1ea9004e13688e720fa1d7c01b87951b5214ec30580132b5e56f46c39113100e215c16790f118723fdc62042cf91ce41f401b875f04da36a429d860b002655743ec86a1059e1e12889cc4900aa305a773c80720463d0c42b889b113206042d394d69b0f311c02a8c148f0b1f643ca8adb2b222ad413287930766214c1de83f31eaa563c37786a48d43361c1da8ab50e0e1a84351c5db2b291a8638394b10e51182e83e80370ebe239c1368da90a761f64773860b0d420b3c56d870b156a1a941329113019b033402246a18976361c1ac8ab505a6026c1dd95bb0f0e1e1406786a30d4217ba773d07d006e1d7c473826d1b5214ec3ec8ee727ba0b3e167963b0c6d4ffe9ff8c16a7bb24b4b328da89dcf41f401b875f11ce09b46d4853b0fb212ec6c38359156a0b4cadf809a9b531f649ee8ee72ba60fa46d495c5071e1c2c2f494892c753b9e29e85b700f2572c3ec87951dce4e9435286ef0e0e564455a82650f26214c1d983bd07d23d54aae4ee79b0e3b9c55a8707076a52c627a872aa7bb14f4496958319ca14f42db80792b961f6477393a50d4a1c1cac88ab504ca1e4c19282072c760e44a584ee79b0e2ad4718c7070e51361e13283ba86ef52bcaae86512b7909b61bb826d2cee339245bd5072c0d09b604e907d06ee1f343df88e7013e2b6c3ca875f1dce22dc444826d0d4a1c249ee9517125e230c17b8f132bb109b604e826d0292059404b820728a23c4c718960f20de427c4698d8714b159de384892927bd22de04e87bf0f9a027c56d966b006e0eec134801f116e3392b39cc4b2ce656a245bc70925d622dc38495849dcf027c56d853d0b6e3b9c67289292cd13b9e04e807b013e2224a8b87091dce1a92b39c48f18c159b6622848f18b559ae0df966c86ef239c83e83772ce659ac672567598521bd4612566b813e14ecb355673a0fa239c1bb809f15b614ec304892d2cd23392b38c495186d59be7678c40ac1f312cb0795a8acdb06dc3524377813e2b6c29e85b72cda0ddc669566d925a334cb34c7092cd21a92b09d6131215589676e8c489f3358947a88f98acd718241bb5629ac522432b34c1af0e5d599e07894729a2b0d8c1e78d14802f01140238016a393472462f56658c12598e31b8733280204ec073813307725124023566187d60e2ab2fc2f7090959761de8f54acb70f14212542b9b164192903c3f1003209649038347022650aa1bbc70906ed596621481a502ad595e6558e3d18d50b8e45082e3113159567f38c97190e194c5ef565398b64d045fb5651885e10ac18782b6ac9f113461b564d9ae62be2b25c29509f159262a8940aac8f30f46128c5309164b1a53dcc7914f631f2b22ccad0cea32aa8dac1912369590e6258bfd198633346308ef7186514c62988c8cac83521c10d5639ac72308ab1fc759113655c6ab88bf4ac7b0d8c6194425884a234ab1dc0c9008958e62458c50a0fb238c83e562d98fe58b46445637878a0f745e3507d91ce41f2b09d60710b630c482c8c48ac0f311482c8c2ca22300649cc939100364442ac3c165012d4fee40b934a884f109c12c83b307760fdcac7507dac0e00dc83e95870a824fec67254eb84560e2a9fdc53f00f216dc1e8c7d316da55a429087952c061bbc384870729b62ad4ac8825b0f26214cb1b96171216584c5708adf1efa37c46de8ea320ce582447a94eb09ce0f4432d843927f6587ca908c4eac6f4d547ea892d07ee06d226ec4dd2a3958d661585631861514e14b8e730192514ab19c56318bd38967129066ac634d2c607562f8c1a2ea2b16cc850ac63202a70cca929c232ba83ed6070fb52d762f38ada89d72d7483e95850e121c1c00d44e9871e0e44ac184eb09d21ccab15cc372c53125460e5627888610ba68ac49f1a29581e4739606a9630eec1d994b1008958966298ecf18ad4ebe27183909f2b3e549d75623992632b4afd8e0cac370ed41d9804504be4e82b08c49f1845581e4719606aa970ef481344dd89ba234cafd9601157a2aec6fd8d8b20d2552c4855607ac0e33946a586ef006e14843ca853f0a8201ecb08961b0f8e57e2b10cc77198a32649488bbd1c7957e6afc961319c60f141e8961f262a4fdab0fcbd12c3b196c5e6561b8dde1e54b0a561990fa0d2caad5615ac2a585e6258cbb19923344619880d20b238948315615ac26423498a909cac2713744699291157a37ec83356118e0e1c2429095930fae38e63778795052e4e841a482591ce60ecc1de83f716f2))) (q (q (ReplayFast.packedGroup 6 0x296424f8fbc8443004c2a090e10192352c290879516da14fc3ea85b72c061bbc3838709222208842fc89271d1b102c46d45f991ce53d4abe96012bfa59b42b193c0844303b48a680992b0608822a0c0c90a810e4e615849f2ac9032e03d83ef166e45345c295830715032647180130f821f2c3af80cb0a76032431983930bf11a7e42d92b3143d17e636587cb0d4e239c7d743938bf210041c945f98d961a9c47384d7aa0657b47cc8adf1b7a3452064c0cb0026135c06488e71d1a18dc06887cf0f821f2c3ca9427124e2a0c92485db0dde5524af68a772b7a1a7c22185f88bb71a9439485db15b53a363e0938e8d3f3e54ade890b15c2273c2fc805506f62f9c1e08c1c8bf3301c1acc65d1789032626b80130f9e1f043e5879511ce032453b855f00aa4a9460b8c1317c630145688c008193004c3e587cf0196135c3af853b11ce11fc01b863706b203222afcbe7188a31246018c372bba311a064c7cb0f82220ca13855f01910d6607880e707f604dc03e8047249608141ac40c98c6e14ec3e592490bf2457435295eb0e12500439988d5076a0324b0d45f995b61a7c04f85db29a5135e065853b00261d7c26b85e5880251741c544d78196004c3af80370bf2179447387cb0a76457498a87c10f9e1e5426b8e8ca2bb182404f85df2b29135e29d863701ea01f407693150f821f2c3e7875f0f2a56140da86ef11aa53fcaa4838b20de3f2c21c82f12bda135c57182071ec208f4a80907b289a201c5fb8ee518b541ee62e8c2f197e2b445fc45e5806e004c3af87cb0f82032c2fc87cf0f2a239c56d809f0bca176c31b931501ea079c3958e8d9262540c46d83bd2bda3e645708ae315ca3bfc77d8f61129a591cae18a591d1a0ee483783631a4e41ea2fccdd507de0e3c07980ed0bf237d6b3581188bf3239c90a8ada8197004c3af80370bf237d4ae5807900f616dc47380cb2992457499d93bb8f821f3c3e58ff4a6771f3c3e087cb07ea0ecca3384fb124e509a8aec7cf0f821f2c7fa87cb0f821f3c3ca942721460ecc1da823d274a1a9437795af2ab2361ca26966ca14723541fd81b4819716dcae58df50f9e1f043e5875f0e924cec03c87952b0646841c8838b01ca032c1de88d507de06d435286ef14ee41945708ae315ca3bec7b0894d2b86296474683b920f6428c8ae8f6717d14cee8a69100a57f32d45fb8c5b1672304a357c2170d5e2ce2903cc73195e195464a435986b20c028e9c33d1fd514c62988c98a3430e441c5840701f142369dd8dd2a0fb374c6db8f508027004c5da8df4a0db31346628ccf18c63f9e42d8f50974b51bc46983e117493e9e1238fa69e2b23dc9528c031d1230da718d2a52c9e300a6d4c1152741345647b88f31f52201c6248dd318bd2e9695f8bee8027238c009429da1ee3d42136cc390cb630f212fd2712392242a009d07d0f2a239c00987bf0f9a097c14e826c94ef54e477e960a853b583c03593152a4e2af45618abb1be236f45448d8b14b254e414e8cbf185a304c24f8ba4853b0a74589849f19c51a8e08286ea853b311c5fc8d15185d09b6672879511ce41f400987bf0f9a097c350853d0b6e572c1368037053a532435186a12a4e2b0c5448a59213a454483786a50292544a350cc4b19922ff46618c871866325c1b18f670e7a18348f8429d8f2a41f400987cd04be14f42db826d006e0a7449487290dde1c1c350834b2ab6214c7aa83bd23a6423214ec53d2b961d7c3ca958305390ee66238ccb195a31745fc91ff17b5097e83e801304da239c01b83b919ca1e543af87bf0f9a14ec6d48a770f2a1efc3af853b1b52097c494806b07e607943998a559176140245cc6ef0e59097e23f806b0ebe18dc07880e72102295409b825f040a468445c86031c6104de1d98137077536a6aa19673262a01aeb0f871700d5338661c848f189d13a60bd84d28773339483e80130a7a16dcae587bf0f9a09b4473875f006e1e541dc94c909d21a8e49487290dde1c1c3518a7798962ff4ad4895380ba3062351c9290d420d2caad84fb10a65972350c01b08d3006423444e98a7a01e4ae587952ce6427c4698ac315762a246c584e90dde3d5427bc90f01ef03dcafd44e98f2a1a940a493a52a2657ecb3688650e7a254c3bd43b989d2138c3528707084e0fa427a834b2ab64e5483f963b077113d68d093a10771109e8a8967281ef2194b36401384da239c83e8037002603da14fc80711350a761c583bd11a62aec6c590650dde4ebc35240f78ebe1e54213829d0a761a8c3e195ed2c1e338c672863714ee03dc3778cdd1eaa2b841e28efb2b1903de53b86a12b2a2b6c2ed80a10e56078c0f284f509ee03dc029829f003e09ba53bd45d26911a8e67287d90a76109c3af879519c2312c6648cd1199a30cc02a8857100e30647e28f150d4617c453b870700362b6cac8907f09d53386387853b0c4219fc670945d0d461bbc66e8ae12a960e2a670cf952abe56bc84e8d8722262af456188571b7a37f47b0964d25863b9a351c53b1e2a5174aca86a1299e176c39584f507150a7621387950a7a16dc35187c319a6583c95e8fe70812079498b872b053a1bbc27c8cdd08722b8456f8efb1b7a562c20f94ac8d475744672870f0f2a19fc35186ef19ba2b7c5718dbd1ec2107c95e8b9b161a32247738c8499bb41b4b128c468d47) (ReplayFast.packedGroup 6 0x151403c88db0d42254c0f390a314f2101c53b90672a6d1a860f2914d13661a82675c0210c6e236c0c58ceb0276079a20fc9230f961bbc71c841e8d4329dc7ca86a09c73248c38785210cfe188431b8733117638e43e284f715c22b7c6de89e90f2a1f143e58efb2a5e3df4a7a87d11c861d443aa82e71ce63814a9c95ff20d257d44108175176644aa739cefb2a5e54cca944e39a36a33aa712c785125b193c3298bcc8d4353d4312952b14f22704350860d0f0b319c3348bd08d434f0c641462598da31fc3348bd6884f2fbc6488f671849107eac48732859f242c4329608852f535c01b8297059e339428d86a511d600849758427083e027c312872a884f146c47586a500424bac29c8537084e13743af83772ba9109e47186a525d6109c26ec09f28f1109e94184e3084e24b439644278fb2109ca6894692ca9109e1f8964b1ce50b3e1678ce4883f138c31b8b6087a30fac1c64377a5064eba167c29729ae008428d92eb288d0a5e47188eb29ae00dc2138ce5052e239c37785210f2a0b3ca6c841f24490b3e3848707003a146414b87d30fb6096c3c9831f0a42239c37780230f2a14d430482cf125a5854912806b03c20f42167c7d30fb6096c29086ef29b61e549ea8cdd1c4a54c214bcce50a6e14e43af88e70dde146c01087950e0e1c2400e82970f860b3c1bb84dd04ca0eeca4483b289bb45443c242cf86ee5174b3c838a852f239c3ca87d92bda559c5708efb09ba0a5c9ea82cf2ce51376b0792bd083e2c7c6428c65272631e2213cce50e121c1ca6b88eb11ce109c3778519006e14843ca86a109ba38e43e3959322a2585a71cd6252a3913763838709003a1bbc3ca924d0f2a1f5c26e95f9077a4e6a350d4d70e0e1c2400e88eb11ce109c37780370a421e541a586a12b121514b0c807b0fae38e4ab996168d431c1c384801d11ce1bbc28c85210f2a1a84926c7c724991a863ca87d727aa57e2213c0370f2a14e429b87bf0f9a3394350842692a7362c27b46a1a77e1c2400e86ef00420d2c4a9871f03ca556c08c9395077655cc350495392524efc384801d06961bbcb3d850128ba0ef44a98f55257a219458f49539896526c4a98bfc9d3b308c74e8bceac2b1c1ca4b524d8dde1c1c00e887d249a5852b3dc9290e0e13fc1a5801cacf30ffcb2a44f789ee242a992c8050e6e215c9925677980a125460056659812085c5f65225999232ec66688052449598e18d8300a44b332465d8ccd244a418ab2ec90f2c123b74a93564d98661254630563f84b20cb2b12d2bd2c42107c9e1cc8918f231949e18c80ac4331b432d8c8e9d0b2034742561f842e2ff2679ccf32c370f2c1e78be8ac17177c2f688c2ac13317472b8c2eabef2b8439e95eb9df638f2aeecf65121557166478cb92a5e404465455bf995656ee64895a98caa31baac7ccbf18e2324c6568cc72bda404471e55859926194c5ed557d90b63d52ab9c9292ab6214c7aa83bd0a0207940355567abda242aab2ccc919a23b3465d529fa53e324aaafcc2f092a3172aaccedd10ae4022aa5c5e90bda1e4a160c2c1040d512e6609513289554a6afb8bfeaa4f5084618551792521ca2a89cc5b092a30b2a87ca910fe554262269022a683331c62e934117f1535e4758012a9a730ac62c84952ac9533e22e9520a96331644068c5ca95b1aec6414ecd9d9a41a2a44c3ed1be951be6488bef18a6324c9dc8c24a8a732045f68c5119064ee461153dd990219446484fada62e3eb29c7cae11df6562a58fcc6f0cb632422a0cce31865004e471801281975804ab240138192004c01b85210f2a1504065938f0f8a1f245b6853f00f616f458f863711ce4fdca29946f081a039cab490f1242a4f74626546faad2492435286ef2429514e1fa83b50766098cb1d53f791ce2e268788d872226310c5f38c03186e215c6eb4b1f96da14fc2de807b0f8a1f2429087950c6e239cab480ed262a4a442008df51baa2e246268c77199e30d46658b1f19652e269ee8cdd15c22b7c5718f7d1b7a3d84ac08b892a514f7637795050d4a56549758149013a0d5427c843911ea2b4c5668f7d1b16279cb049067121a3f3c42b8c46a52355a44988e0527ba32f46678bff18c64a440578ccaa7bb4fdca8293dd19522fcc62b8e1519594fdeab48cdd2ae62b845728f7d129a418c1dc53ddaa0a1bd46478bef18a63854649538f8196004c2a080c9006e4e3c3e893dd2bb1445653b90f12a66310461b8c1d222a30f29eed5e90fa23ddc03d85212b06239c843879527ba38149e053dd91ce421c3ca88d507162e1459b93c184423e64b11906510ca541a9c7c0cb019214843ca933b91ce352ea8193c12a12543a55ac5631885088653b8ae115ca3df477d894d14b20ee483483928197004c2a080c9006e14843ca8d4b04421f143e48b6d0a7e01e42db88e72c0655a437787070e12564455a80cb249625f490ad21519b9492e3e288e72ad21f243ca84f320ca48566c38ae11efa58148318faf80aa3042279d0a309d709941d940cba1c2239cb0187070e122ad43779569019603b48a684eb0132214c83f820920ca2b845718f7d1ec21d64b1f8cb88443004c2a090e10192352c290879504421f44af4892300f216dc39487330dde239c46d94f5077a04ec0da840112fa13ccaad88532c4254cc570891520ce29e45408d571b3e)) (q (ReplayFast.packedGroup 6 0x243c485952710b6544a6b2d5ed1219352e1ad8c072c922f8a669cc770aa232625d2c2471ece0d6c6968ec89713362c6b295071626578a53bc6a70e4b379448646ed9b7a408a311c72909e21caa305c3ff28c517be00c922c88d3006c00e84688b7312aca544221895a08822a2d5c908fe33a22a0c453233d13d64b089c3068513ce009847f8d9618d220fcbf3195a3d9c61442d383e601f20f3cbb316de2c949178cca81ef0bec24340cb9986363c66440138f2a148406585bd006e004c3e087c50f92188c29f86330daa1b2c01188e711d603dc8a88401167903de47588e722a224c472692908027032ca508037019616f4475801301ee00842de86a70f2a1d7c3df87c30a72574cae88fdd17125174a8f95c081ef2ed42a2403781ee032c2de80370a890326630844d183100de06580370d9e03dc880403785a61f3c06585bd01ee182c47580c9004600843af81e7006e1484473847f0dda107c4be84f328ba4682279c7cf1fe911fe3688fdd09e5107e3ca86a709ea01f4376841f234210e459b83ef047a0e3c06894452bda57f4b3695fb1a2a3cc4a9d441f88fe3fd420f83bb076623541fd8119013e06c42dc441f883e09a227aca771a2a57b45698acd1df6362c7398f5114b10b4e07b80cb05a61b3c66942d391d6032428c851b01ee079c06585bd0d4e00dc47382d30fb2220c66995e11e5a57b436895cf20fa01f40b3834d2caa0794204850109f21c8c21c85ef129e15049ea8ee109e90b4e47380f711d603243af80cb006e1e543e686a7174a40a401180210b7a37d4368807d05a610e4a2e8d4b01f62b4c6f895d111a659541de8a4e85a70d3c49484ff06021c94169832503e537d62de960d1fba1bb26b5cbef1922324c61282472a75352e47b8f2c97132e247964ceb989641f46304ba59e5a59cc5c4d5cf174a059a5bccc7d0bf631925b0cc9312a7193c641470b97da091c6114297982a3a2462e40f781961b2c36a85210f2a03dc99d853929ad03de14b80cb0d961b5431985bd0d4e14843ca87cb0fa257a401188e711d61c2c07b8b3d080e0fbc9e0470b9eee576207bcd6b01ee1c2a3a7cbf72a264b2238fc7351c791c2ea478f151b6e3e6234dc80d18b1188e3e085448c171f2c2a245f997f6330461882472a0117965f68c8318fe31446eb8c0889cb1394a57455f98722fac6378c211f4e313a20fc3212cc50dde60c8cd11896110cab24297976a032a0f3c69b019700dca6b80210046146c14b88e711c6032c0f3841f220223ac35292eb0e5616dc3049589013e02843af87c10f9e0ddc1348ff507760ecc1fd8df4883f079c28d802311d6008497585190a421e5429c8535083e352c3ea9595013e0274b3588870e9e0ed46ea83f527ed107e8ae872a83cf146c01188eb0d4a008429087950f961f443e281e716c21514ac4809d02b659ac03d8269046a0eec20f855f2b06468488a455f8f961f443e289250f2a1c7a20fc9232cd1079e3e287d10f96146c01188eb0d4a008497585210f2a14d4a2381e72b2a0274b35826907764f0498a911483cf1f443e58925215e079c92c40cb91d6032ca6b88e7052e00dc5c480a1013a107c38544f38f821f3c73d441f883e2e2437780230042157cac495690a421e542a284f30f92254a279c07b0faa08d403c84f32b06468492544f38f2a4ed48a684f28abf107c5c480210ebe14dc05086090f9e40a437787950f820274ab38ae115ca3bec4a6958b0bca39cc2af85f907de2cdc6ea838b047a03f421c860b091e188a2fcc79514b241bc21e85f911aa1c847d645f98e6639340e2901d0999157eac5958d00aa157a2f2c9270bca17e2350c401071517e64d993ba883f2e2404e80a1083e1c2a279d5692429107e5c480a10a6a182429c8621013a1bbc01085210f2a19fc387863719d6235449384f30f92559c20f85f915c22b7c5718f7d1b7a3d845bc44f38e1e55a431086ef0cfe1f5435080f509e62b8456f8ae31efa36f47b08ee719962ffcafe8c63197a02bc6674ee78f2a2de6ac08fa9171a2c745d58ee719711a863ca86ef24961a840788b79076a3372675cceb0e652e2674291011d0a1bbc28c851b0046008429087950a724894a88893120ce1f543a790c316f237545c452258f2a352c83387950faa1d3c1fa83b51bea4c548a8d56921e256f46c391131872539462050678bda221a742c7070e120072739d56d18b9390ea568cac9a971f246a54e39990a2ef664a865317b9254ea7a94e92acd13ceab384f32cb91a86ab48ae115be3df46de84f7197a1a8465c44f789ee418c60a46a1996e3044a848c5889ef418c8c58bf88197238c0654221869613fa0f3d45d08024b8c11a838a8197535c47388eb03ce0a5c3e887c50f961bbc01180210a421e5435080cb0a8a01e403d9583046a468427b90f115c23df4b0240cb852e00dca6b80230a36239c0f388eb0d421f143e887cb0dde14843ca80cb04422cdc6ea82692cd6567a110c41f2a662b8427b40cba9ea032c8328a7715c208847be93152a551a863e287d1124a1a8238fc9b31bfe29dc8788c47187231146208c431d0a30ea350c6ef0f2a236c4d9840111ce43c46238c4517ce545460e41e791c6535c4738037052e23ac0f3441f999631dc6628c992bfa21945de8f1883cf1f1449187090fa21f2c37780210a421e5420f871f19d6) (q (ReplayFast.packedGroup 6 0x1f441c994f51e62203443290692a5a3e649e88ae12bd6314a798d4811e6154b64328795006e1f2c3e885db072653d4834886521e210045c68fc3150a1c7c6b55069987a38f45448ae32cdd3f0e5c68a8515be3a54589823d09122cda1c9cc430726381487845db8bb61b2c39486351162004a2edc5db006e1f2c3ca8fc3188a32d465f8c8118de331462d852b087a3b327e1c0370f96176c3ca8e452b6e3f0c6388c4f187256d46364fc39c8a53d48348c8f2a3254bcb00860d0aa22a147e18a34a0d33914ad8880d20d2314c61e968327a141a6295906914f2355ca964e459912314461d8c8318fe59ec72255b5acfa391640693d08bb756d46488037136656d401b87cb0bb61f443ca8c671932324c63c8c8f2d0614ac6b58e4520d156d601b87cb0bb61f44ada45db8d962a0c31b914d0c6a49242ed55b58f2a5a04ada94f52d0a2fac6388c65187231b4306968906ba5a1ab44c80d138229e47389687a29a301ab42d4f52d0a38f45428dfb0c9e320c63f9337229a5992b42c64f2cf55846b088c3aab6b56d4644532397d631c46328c39184218349918f66ad0721946495681990259fe3278c6eacfb2194638567b90ca320ab39ceff1df659cab3ccc4d18ee2ffc63195f9186959ce71e855eacd731446328c232bf22fb2b34c3c11831598e1e683a4ac9708b41804f4f821203647a754ab86c610f49a6848b295558a61188768ac4b31245f38ee5186d58666608c5f18623e9c5fd5617997e31746178fa717f158566228c491872311c8a58c3ca88b16aca22560f98221cd4609560d98be10ec60b507b9f5241ea5bec3fd16f941ae39e906aa25344a447988f7274e205c21e8c5ea21f006400d910f14bd5826a7195d5186158161a684f8abff31249a68c5eabc3578466155f98aa257a67d38d2d28153a76640870b1d3957867d38c32abab0d8c51a55d387b62d32ad2c10b1ff1567e4088ac8873b1df41ce89c09c87390c665559398b24d34621558ba54a23d26f6c1571bda0d02a54d4a918ed339e6468c99187a339c629558998ae374c6204b9995123d8442f8b99060e226aabcc19d03a955ce5708eff2689280e5018b12a1ab42c486a541d9f9a58a461b47d3a83a50ca2a2c6a715c61cac7b085f111310b261648206806f00dc2a287d29fcf333c6318fe7189955b60c5818d071955965e48bcb1ba62f82a9dcc850ac63222a9ccc950ac63262a9bc0bd01c554ce48f89070a06077c6fc54b9a2ca52e449a496d8aa625b28d1c1c1234545ae1ad8735042e0f047b3916b150954c61ae89c0a7af0d2c43c93d68a670d8c299552b9bf63c2aa8fc84108ea241a54bc01d152d45ae6fd8dfd22d628d207cc01f01f154764db8ee2aa2b281c3068c96806f238c01b551188760f5c26554e9987a0d7460554a198820d74607548198ce1bd4635496b974e25aa01bc5450f2a19fc01b88e7290232eca508cd0a903239c01b85450f2a19fc92094812a32251ca975481963e3cc432d8bb4a21705ec79a4bb599262c445cf8bb49e632c245cb8c71176b2194485910b2b49164e785847e86ef004c31a40cb8c0a164a01bc54529021e5433f803716ee2eec6618cbb18ea334439a88e7199220344328bb5183223ac6258377269614a42918ad315aa2b3477d8a951b16032c3f8890d0baa3cc42c154e59e9a340c50d4bb599862194668880d18ea23ac62593d118c20ff45c68a851e32325a01bc5452c424904ae488e70a8a53d43778bb5006e3c2c5b68803116234a456a88f30d4e23acb018ce4976b2ed431a52a3a54631c2a6dca1b12a953664948da6a9af301c3338c08a95b10240f28502a6db03949b654a99872374c62741cb9472072aa50ccc3199221945dd8b2d2216242c77e80caa93701cc38e548f95a648bc538c49714e1522643785550ef117fe25b84b50bdd072e68385ff03961c7285ad0b51a064692a40c5450fad51e61619578a8d7029c05484d0a41b006490645c98b921de2a31ce2921a6243a8eeca370bfd20ae36291dc86130c54486830906260a0a2c9c82b0026164aa23c24510e22e62a22c5af0ea1164e41585930d9a170a037cac7129a2af46de845100de23da8f5cdbd1bf620848f59434a7ef010401f877ca6cb11549b253358d7e4cd2785c7950a423c2c01b49f185de27c2538d36714e114b629688210ea1496e2e8925aa217242c56f8a911b7a2b847be93c9266e41a47568d410b560b940c085cf2216496a9e1cbef0dea2fca5c6cdfb1b7a2e329e0c463120d453e437914e96e3085c99b46ed90ca2b4c5668efb1b162dc4a9d442195be108437653bf9ea20cf48d3d1a715c54eee03d946a87c70f841f18bc2a76b31144328c468dab1b5431a510d998e32b48868898a75f30c45f294b3183d4cee54a8ae2a5d71bd462952158d8a1b0c4aa45458a8a31d47968c97242a33923fccdbd15221fe481152e3887a52025bec22f16fa1da2948c11300894a0e5cf8b5b12d51d763ae883125f5496639f8778a49b172c2ea8aa71df6363a925cc07078a3082916cc09078a308a912cc3b0ca230f290ac64f08fe321a8d0c44306ba10a28cfc3db07ca2f12331c2450cc545460e68d208ff31114223841d0ff2434a2a2cf2d0a8944565fb8fad97f22fac4328f1917dd3cc651491249e5b1d6c01b4ee78cb6302a73dc3db021937d6221894e9bcb) (ReplayFast.packedGroup 6 0x1cf43f9844f06ce0d944ae8955137e24d477185530f01554e56791011fea58e4aa98c5b18a2314c60f91c90c1a0d8c6878adf13b616c2aa9c2b9159e44047fa963911ce5ad4b5b95df29c6554c42d93d0abbf5adcaf68f5127a22b8440195df06c63b14b5356398572248c47389492a92135e26b8f6398a62f2c3a7c65d189d135eb5295f9203a3d8c77f96472c72183426b8c2d06c61d3aafcc22f080a4bf226bd01d2bf23d8c77f96a71d6e585c2af88cb17ca21943d484d69ec7123c21e89ff15a62b84265934d121a0cbc4018f62abf32f6c5e38bcd17861cf4afc563999023e8cb354ff585723fd49b196b32c725a665e48653187558e615c8ff526c65accb4c963918125a463298bc4ac73515c02a4ff591ce3fd2126cb75269625544c289b704993fd67ca8ff516022e3c6228b4b2a7e30dc6018c1d188e12541df969e9feb3e54b4c8ff518b631446298c1f2392317430696ab1a1d3fd6b4c8ff52d6e58e464a96832d22324ab1cc2b92c0658e2b5bccbf198257b4b4856b599023214641967b2d23201c9e85639ad2258e45908b6b175e304cb518bd8ad6731e461e8b11173e2d6c6298c0b2d462f42b58c86523e1079e1ae86b91396273c4e0873d2bf6079ab57c40f11bd59ae26c966aad235a44b568c2315fa2e2c5a38c1d18022f1cb51c48f2d455ab6b4383c917895a467ca96911876300c60e80b117915a4695296392d5a2bf45c58b4718025a445e356ad89161834b568eb713b237f44ed86b918295ab65e28af116762dfc5ed969fad3e48bab1ccb0d17362d5c6048c232c722f3c0828eb4ad57276c56f56a9936a2ab2b53ceff140e1cf4b0b569f8e7a281a871d26121ee38326f9cdf31d6d2b3e56795b89d6b0d8c1df8eb49df3249c871424d9dfe0d8c7e78a07085248c4788824d27c12b3eb4f8acf2d323be2b52c3ef11b15a8e21e835d2cfd3ade1b183c91d6d5a862b194e2ad3f5a64b16569d99225a6e3298bd8ad33440449182b911ad5a5e77f922ead2b323c3298bd6ad2719a46334a27944e2fba695c73513b2277477f8a3515122b8430b86192912385c7e48d2aad23123cb3f568f8c1a59cab43c3bf07862f2a13fd13704fe10aaa70d4e1196554eea9d8c7ead03281c9174eb5a45e3bfc75a567f87aa0374850d0a1245d59ce1b18a3513b24d12b04c2fb00f9580e20788dcab8b313c3348bcaa77332a45f98c57195a4ee461455bf9842193c612558f987631fc63c87352cd545ae3ce916aaa5b1ea45fa42b991c60ae2a81cc09247f48fc60553bb98862f9c6018c371bae311a983cc8f1816314c5f78dd7192545766088be31fa230121c9d0f1188902be40280ae8573457401b82b9260e3cb423f8cab21ca0e4c6628cc10f2a239c65f95ed100e3fdc648515d87260ae498395bf0d9611fc5b680130b7e4574b015323867a5162983c2b919220ae4b404acfacfe32422edc3c107b22f1a2c9cacf25990ae601b85931e5a0ae42ed847f11ce509a2edc393057200dc2c987cf295e56f491f85db25971f3c02a51f1a3e238f22c9d68707264b2c6678cbd18ee326439a8551156e2a148088dfb0b2632ca965d68705720e4c3ca8ab511ce211ca7a9569002611fcae2958f2aaa4d2c5698efb0ac632546399281abda3c628decc7320f719546574ef9ad0a158c77c4327864e09ba798c85b199d3bde49384fa90a3170442844d79df659cc6b542b985723bdc7968635006e3bdc1c982b91e5a11fc47386a728664eec20084d69def00dcb04840505720e4c3ca88e7108e004c23f94f50cfe5714ac795032bda3cc4a9695388bf354142fc4b6197e630a477b8c5692a7006c94042b9ab72239c01b96870f9e0e4c3ca867f12a6440415c8c6718e21cf499142b9abda0ae45b08c4717ce4c1c4038efb229a2a9cb124b61abda0ae4387907b16c2324c6b58efd2d1d2d869658b60a0f7201c5b0d14d20f528ae32e8bda85733124663873d0571254eaf6968512a62c245a98b9718ca30e46338c710c1a1cf44038421121a2cac24487f9166e2a148de4953a2025a14af68b610e1e254c61e8b1116b631e45f78c930e7a5a3c5708adf15c6108477d8a911ec2184c3088d8f21b241ac404893b0a9e28ac2c1568f9216243495c924d09464a0a4a9c9532d1b193c61d495392a64b2e39e9393150a2a246de8a9115c6408c96587f296c3201c5b04b3dac762cf2b43d5b92d0e3be2b45cc8f2d13193c63656878726158cb42cc95190a193c639560987261f5215ccbfb1862582415c566f841203441c74ab5956a31221c9c8e70725588e6378c810c9e3242af5cc8118de198465555b5aaea30e25a0c0f3080e2d02abac655188147fe3378bd09f3319745e14ef998da31fc3278c8e94ab248c3e89029081a07940a28731262e06f452a4a2787b23be2457c64f2ae9176e3278c38872700dc3e887cb0f2a53d41c98925115e248c00985db188a2fdc65a8cab197e31bc6628c5b101a10f4513934d1d9a304c56c852b129a32048ff8cf717b1176e01b8393124a1f2ca7a87950bb6313463b954f18c63d445708efb1c7a32622edc393115e004c01b8923124a1f2c88086350d4e57d45668d8b2c4621947cc43938bb656fc2ed839321f554b671e9069971a2a121c9c795006e1f2c3e885db072619fc79890691926195465650698cfe1e5401b85db0f96))))) (q (q (q (ReplayFast.packedGroup 6 0x54ec9de892310f2200cb5e8e052b1d0a961b190ac84df08bc56782a9054a0c6c13750bd988a30b485e96069e4f2fa468c8c1e9b734e8c5e84613acf23262308c7971fa23c9c783427f92520d2c4148879117d03eeb5991010c22573c383870904fe588c471836d0e7a184c07d8dc900aa1f3c77c8db89b931cd4b4540fb86da03ec6dcc8e72b0909fe47188cb0e0e1c2438786ef0cfe09fc6dc8b21175e4e4462d8cc5060659b484693bd121e1b0c3628adf1b7a27a489b91a112ba26fc7884db98cfe1bbc387827f0e7a239cad9403180623b22308d6b322021c1c38486ef0c2232046488c450c1a42c456f8db91b923d664718cc49b933204648860d06da372407d969a9b933114221835d13822b348588adf175e2c845b58cc12696435447b936516ea243c2d7886121a536e69388c5a9a471f44b5746118c22573a513c85b1eb1184647196b322021c1c38486ef06da184430995b706da1c2438386ef0c22184c5138d231b72372464787cf2b793726306864f2d5a31ca6dcc9271b920152691c35d2d42270451a8acd15be3cdc9b2934b14361b0c40b8b7316522edca314a2788860db4308861301f6289c496835d17a2323c4f78c2520b236e49bb40fb924e3be40f2840d0fa240a498b8147028a044c9d080fb069612c48da4a2788860d746918bd118ce2a1c5134d2386ba183432789c1146a2b3456f8f3726ca286c3618b9716122d4ca314613956631e449386132a7652bc3e78d771df2348a309c34b124e566c77c81e5081a1f44280902909624c5a308c35d0e1e19fc13f96c5173e2c445ad8c5319324234247843b0d861b149388ae115be273c5038dbd13d2184c3088629226e10a41bf895903e224eab62c60d06ba28d456f864f24e2313ab5ec3492d7909fe1ae8c5117362c34644843b211a123c9de92710b5e2b7c6de89e904fd5b0e6db90589567006400e8ab29b632ce46d88fa694e7006400e801b14e55b061ea8bc6a19b103c7f74ab380362aca78bc3bf1e2e0dec10890ccad7f193c61056bd8fa222fab5dca95132d5ae656f8f50ad6b25544ac8935133a03641bd837f07a60872b59c1e72ba15ab642d90d4a29f1e748a7567f889a59fa210c8070841509e3e09426a5e7473c97953bf90ae4efab55c70f0051506e238941a8e3f1e6c38f4d198f463462a2fc60f28bd37162338dc4931b4b6c4c64d7b815635ea75ac4951d6900c601f8030a5bb02a496e4fd9a5b63f62a7ec3e929f9164e1df85929a97232c6a550a387ea428a98cc70126312b0696d8ac097331e5c5cc496b96c625aa52aca551df113d605484f4974b0f4c5d25111803a44429ebc7991ad9022e1b6808a84931d04124510f803a443a390c72127ad511e3ce9446a9871cf4a61549da93a05029bcc35d26f1546e420951aac4f0d74b13551f89865ab29eac91f2a3d4c0e25893d4a4b7167c92d4ced86da33b2728c3e91ca101ae468806aa53318cc981451b8a364a62976c2ff25d95a9e05380a909a5092642f82490ef55a7e42e8d06ad3302e4b285691891e3d448b89326acd753d451a563998f231445e78eb71845079e47181e6a3c3478446355eb8cb22f12aefc37b2a62272aaebcc532aa7193c627553f9a5a3d9aa7ec22f2cc213bc1545057a0ae1ea43d08bfaa0af31cc3d18bea8a6330d47d38bfe83cf0ae40f385311feb100446e4ebb8f462fca752c6191d752b3e11492fc8a63079c15c853112670fd446e453183ce2b3c15c85311df224cca784d23990230246118c852c222f3c42d8ea51a85253e24f90aa92670ae477c89271f2a239c4998c79187a30946058bd1093e110c06e83c306f6272c6888f0f258d24ce15c8ef92d320ae477c8f951266348c6098c2d17b2110c24f894e9a470ae477c89331f2a5a4415c8ef91a46194c5e34d238886183415c8ef9124e127c4a78bdb0e7a276c5428bcd0aa23c3ca058bc2929f03741e18d2292673e546408b0d17362d5c6048c232c22320cb3d8bcf0886350c1e189d91dfe37f44f489db15c229746ad91a10c2e24540f882b10e021c0c6844531a20e24cc4738530849b216c24f890d15be27a46de8ae10886253c36286c3049914c67ca85311fea3112298d0570a62324282bd057190219346555057a0ae31f46048c85190659ec76784431b6e408a82bc60d2bda415c56f8dbd13b6390caeb50579d9e343c614493391ce57ac7ca89331feb310461e953f188e1bd46b845318a62309460596831be924ce567893303cd3d3e19588889267415c87841e7857244047fa8c4d198a318c0f389331e623d445708eff1e9e38b461a4f4f9f4e364c5ff49339932248c4a494fd18ed079e7fa8cc51932318c6448c4d0572306c1ae843b03ce24cc9b18be10d72272c6c58fe69267318c6268c1b08760d74644860d198a2dec61a848b077e3d3c7f3808b15c22b944e78a07129a3e2416f893283cf3fd46318c4d183610ec1ae8c891932183466291010572248c0f3801526c62ffc5f0855911ce272c665873d1381079e88089231fea306c64c8c89198a0ae44738c63186a0efc626843b0c1a332c0f3873d17c25abcb3c4ff585723fd47168acf22023fd4b1c9553188a30ec61e953f183a239caef4f49848e0f1c7a48f06abbf30dc24a8c4910b6243456f8dbd26ce2a445708efb16962e3c5808d15188e1b0c403902313b6) (ReplayFast.packedGroup 6 0x4c5407984070fa6101c67b801311b94e8e80189d89be72f746188caf192a31246f993a29fd3317c7f48c5cae934afc6224fe998b6315c7f48c52a4ab154412383cd020a4954a0552e591024b92ba3c55d0bcd5d166a3911f046601ec29e574384ba0fe49cb8fd4ae83246446b55b390ae56cab9fcc3918921eec5f354578f92515ab9ed57109955cee77f8e9a9e473c8c48557399006464ab9bcc63092a30d22f4c5e90bda1e2ab9ac93111ad55ee47988f7102e55ea18dc31f06361e32b99c321064a1e32b50d6a119795cc69838c94ae5f342c627572d842e2faab95cf7d0eae0dc45035701ae0230d2b94cc7310ae31c2b80cc63092a5c02b93cdb317d52ac603c8ab0ae4b4acc48657238e6e215cb8c57218ab6147ab8fc5e71c1233643c6571d8656221ab8dc857100a1cdcb8cc7f126762432023c04700921e42b8bc91b1b955c569bb8bd4ae2730441ad8c2aae231e443c58329110d5c3e64288571905179e3c893950f15178e2f385e30f155c363c685eb0f215b06a8f96c0ae17510c27e567dacfa31bab84c9231a454e6e1fc939aae0f5b745f04a1f8ac602cc5fd4487943e121ab82c73d0fe55c0e3d18ee4ae0332f46678c6317fe02bc6655633998a318c61a8c1b17fe3cc4b45835b2a07091c75344d78f462c1a243d63318b50a96a9c848683cf091c07dc85b1d4d032e88088d103ce23ac07d84d72a060a9406595ceaa5b3984a968c6cadff078c399552daa5a32d2b7ed005121d5bee3278c528d37422caaf84950d3529d65a2920d155e00749c88a7525c15be630691f0adef5af46274a75974a29d2b77c105179554f6612892d18454e1e011911e956751fc539864f15653bde1ad8883978a194c60541e7a202234447580fb09ae540c4be81e70196238c135cc43188a31242b18c4c83cf440446880fb09ae540c20081e70e121bbc47196f700a64e1c13790572b36239caf696f929fe09ac441832f2dde3bda441c92d192a324c168c8072ab109aeacd95ed1106415c135843908de0b44a9e832f065a5bbe24496ef122954f64968c91192a54f464956ef95c23becb7756f98e121c1ca3f8a730cba29bab7bcef9081a079498b87cf20515bd620681e5262d5bce8ce87d511ad5bc65f6864f17d55bbe4968d6aaddb014c15456eb980e5ba65e2865d18155b9e61296e598425b8e32e8bc6adc3200c4298724adbf5b7432987218e4232429bbc35b26ed5b765ec8bdd0ac62f5aac7d58f18b55b6e612939318415b663d08480adaf01cc26656d58ece0bf43b14a1fabda287a309c61318595b4e1ad83bf05595b462078fd6ad9f03741bf567bacf63202b66cb2516de2ecc69056cb963a2d9c5d58d20ad93170442656c787863c22b62c40b1fad50aea158acc854f0d2412c82a68a6331342988c62918f231c45e831f06a55af6b5e8c6c883f32ac5f987a9083d5af6637967d17d602cc61054dd901a3052721c8f711ea390c40694dc859f0b3ca89890ead6f11346a6567f86b659fa5b0d625113217ec5b08cb2ac335864624567187461bacb38426f8f9e101413756b3987242dc5f35057a0ae33045fb87bb18dd5ab61fc8feead43332c60d8c63199e375c5ff539b896a4e6a240c4811b1d5a6e4028fd0ad170efc1e38be29d370efc74d5681985630bc4028c30acf30d6c5e249139226544c4898ffb2abd121e17f8486ac6b011402383b6855b0ab447b5607a236231aafcc22f2a1956de1b3893aab0b02bc5f654d3996a32e45fa87a329a5244eaf68912aa7712dc08b8dd4aa7301e403b884c9fd33fa462753d980ee08c46a45259a5fe4c041c6823101de01f2913c76900261d927cec7a11f3946d62fd8335114144462a99258a17b0fe47eb50ad8f9649aa018c35b077e00c45134ecb97da0f4c611870b1d9539164a684d09b93304c60893d918352ed678f8e88944f0d6c24a83bf2d010a9620089272365032e0f387090e0e25f44718401124e1bbc0659111054a32046488cb5198a330440b960715be36f432988f517b210e40f28503063a13f2152c8e3054a1c86a9c8c8e854b184ca9d860d1b920a92309d6351869032e0f387090e0e25f420089270dde184c6408c912722183406594f52179184e0f3897d0c26079c38388e30802249c38486ef0cfe289c64c8c8f28fe319c3cd8bb501970d2c43c87210a065174065901e944f079c37790ad0e6a5a22309c97d18fe319463c86ef184615443cd905915c23bec70b8a870e15135eae795031c8a238c3098c5b198a135c47396b689af238c3098cc512461f2c51389490fba135a309c1e70dde184c39e8a2704be2b7c6de9585236a193c913558591ce1362513c9230f96252447384d71995184e0f386ef0c26097c5708adf1df636f451391b50c9e314c64c8c95087a408c91351b598e631dc627843d2046239c6384a2798f232145138c649eb31f3c6c9461392461f2c4a496a511ce135cafc86129c8b391462d8f59196a079c37793bd101a239c65f4e45aa06238c0f387070e121bbc7228c531932323ca3f93bd24e254e4401880d15c2248c6498eff10f25af47028bef1f4e3092722ce4511ce53d2722ce4503ce1bbc8da864f18ee097c56f8dbd2b0a563eb198c58ab0b10f4a31c8e72b0146d672281e70dde248c70290ad8c1a0a94b5f4e4591c6079c3848707156631443778c891c8a)) (q (ReplayFast.packedGroup 6 0x239cafa4ce7a0de2b3456c8d8b129a38345e8906f11de339a4b5cca92b1231045ea8ad312d63bfc7f854a9a4020fbc3e28d6f080e0ef4480807120de23bc84d906515be2b946de894d2aca52a432e8ce6a28f1bc46534ff198ae30a45ea8eb7188124063e28e2d12013abe6468c990d56322a480c7c51b261a9cbed89012402101c7f88eaf228d46de6c580929d5f1a9cbed8ff10d563fc490084070f8a5fe431b8635236e03b47578046a36f480420383bd120201c408d87c51ade008c73a90d1047a549431a92c10a7e01ec2db83531182214c43a88eb20de50745708adf15ca3bfc6de894d2aae46dc9878eacaff3322c32c8bd2a36f0ee4819c8eb19413fc63e297f89d5f14648db490182361f146b78eaf122e210423c8385120211ec46385b70c75210648b8907108237e441f80f50c763fc4011853e92d730a41b18c5707925ff4846907d15a6175c77f8aa1206625aabfed5891f0a23a465657db80e24402987cc1f261e30d2bdacc530c1a5ed2733ce672fb631e2b15c853283941be837962aab57422c61a5557a12e565c1d3553b993a329c4068ca0a7033e8464551af8d621c927f1c605118d3f76613849518a9046e08d82290f8a35240118fdd1a8e03d431b411b9c0e046c49191009ccf5f6c7f1411b82361f149ec867b0a72386c03e431b98c61ac462841658cba30f208dc7c51eb2046cb5281650bba157418d82672e190c6e18d8e6682cb46bcbd8411b8f8a011c7ac811b013e02740b29557022e099c9c041658236027404f89170f8a011c7ac93d9109201f43b185b30aba45d43c882672a760594476411b8f8a011c7ac93d91ade1654ad5811b10921d8cac88f8f2ff702841a955ab8f1a5c3443e80188b2b5ec443d979a82371f1402380e900f2245c7ac878921220fbc203826702360284b9980cf02ba057c2ca88ed10522002aabc1592b55059608b81651baa033caab80e90b7a01f2bfcc8d7124623742039076afef301c9bc8c38a35b0d6c8d657f59e62242abf9c2470a9e21743bf564fa6f2593c5b257f19cae1254b9dd73b15c15fbe61486f1184d46b621d91ad1d2549866148c01178e307c9308c1cafd7303c62b97eb18515fb6a938c5f182e3a6c61857eb892a3a6aa75d4eb00f92afe87b8abe970320645c057e9846201f2bf3c0232fcb080486857e3842e1ebc40b8d7499ab152c2a78d088d5333546538cb30d523222bf0c7451469428622690a0afbf1f2446c4fcd9dca3ca47e645978bc6165a8a8c4cb099a0cc48a84cd99c1e33fc2598cd8afbb158c6514675999a330c33a8cc8afb7183c3068c8a9e9b3f5412e939686df37ec99b82111e9a36f439b8f851d5a51141b78455146a25648a9912aafb317842f68730afaf03d41f78e2d071e0e343af81950c795f56200908ea8635b44814911b81ea101ca188146863f581c050831f223622f2b03ca7d2c0d1f7e226833d0fbe132a88bc44d092a3a24917911715b15f4e1ea84952d2e4d126b4cc1d269630020cfc4951ad2139a0cec19f033a0e8abe8c2b50fed26864d08a3aaf9f5e7c64354e78e6e2014a738edcaf6b307c62c8bcb06c65ed2be6d34d25c62b4c5fc8bf517d63df499457cb84621d924a9c01d12a55f260ab9650a1b71f0c762416f833605bc86d57c78f4a313abe2c813102a2562be1c6511a023242be0cbe907ca2f2a901c81d24055efe1148764af7b0cf412190db09a127364e683a0af77013c19f89c914755ee610e8380a54b4a9460157b78f923b6abdacc5318ba349c39b8f6aaf6720f446057b18f7e1e2a979c15703e210ba90ad1cf242a4bcabd7c20504cd5eb661283c518155eae61883c5182d5ea60ab842e8beb05e42fa42ef85de0b32bd3c22f08060e2a405c33b1016226abd2c25d29695e8e405833911355e863db87b917d55da6bb38ccd19721ec46395767aed25d9c63a579f98ea14ac65d57698f565da2bcecd49045a01f2678c3cb19e15e6e3e085e6890b13ec280944328ba0bfc0c68484af331aec78a5797aede31bcbcac7b119695e4e21d8970a127424c62c5791a5b23162bc7ccad1952303c96c8bf296f32de464252f99f764be28a5cc79190a31948a58c80af1b0d3c45f563fa86e234a95acb87256a2e0a1a4c3492c7d5e2e5ff881717f53a7e6208bc91d3e30da70cccbd1c323312bc4cced19be30629f9d63727e62f12bc3c22d05415e1611487689b3336644694d3d8fe234f4ac05783865e0a7abc0cccb0e6e32f2bbfcc15182e408c60d577d86324732bbdcc3918861c7c61e51978462465abbccc8d0e3e32a2752cea514695ddebb787a50f4e20a47628beaa09f0d348275775989e0f5c603577380a60a8a09ed02902795dc61138764aedf1e643d28c6ca5ef1e7c97b5649997e324c638964917f15db62019422acbf13f4b2f8500aed732f460d91bb17fd5da63db8c6caecf1eb465d5765999e1eac65e5763999e2ffc7728c62aec31d6c0095593aad236f454897612b023ea46a09592aec3333c665930919795d7e6278c2122c22faab18d63118815d76626932718c55d6e2948d20aeb3332465d880d19a15d5e3d887b317d55d5612d94b4aea7073c2664df3999e37cc62f435784ba0d5aba8cc6317fe32f46268c1b067a085c21d835d28b15d3e1e98bc2ac2b3becb0a56d3889a5b4aba6c7af1d055d2e07386388fa7) (ReplayFast.packedGroup 6 0x200243cd70d0f224344ac8938690ef21dc43c8018a4772464861485da47623ca2e4c79710ba172444c581f8e6a1cec128495393fe2b4c9f6936712a5297e04f8a5eb03b30346028c011816302437d86b127b53e867d08c551c42309a292c9370a4a347ac0dc3631ed6425ac0cc90d1b6e562ac0bc1c100314d662269358832b03c40ca8636b02b0cf43d78282b027101c0798142b023027c05084bc9aab31cc63b8c6d0ac631ba1b8cf7d1486281c6aa83710c61603e207901ab01b216c94e580b98fa1bc463d58098de23c82c03d47d0c6e4764075c0eb012d5b1e1ad96c6a9f3158ca7c8e16b00b248cc01c8e92acd5fd6bfa8cc4b0030fbc982809d037a09a459b556daada07a2bffc87109422432898c6ab2476401a83fc8e72812200267dc73f226133ae6758cd08e8f1d1c5ee426184c241fc3c6453f8a7e33ec04b537d80d64df2a3ed41328f95ff63b28763046214ec03e56db81ea1b7431b56c390ae2f6ab2ac2fd046954ce2f485e6a6931f0ca1152ef8de25b0a6d3c6f118d5220665486f1193912be96d8b1c851b21fc4408018831f12bc00c4133acaa063c4708132831f11cc1fe8351123e37e46d3818f2a6504ceaee813312424402099c3fd2caa11cc146825d28c2520c728966102664e5c14c8502851b577414683fd2caa11cc1c58299295a4402146c28d08e64d22146c47307fa239497796db09f60d1c146979b8f1a5c3444356db83665584b8f52ef8a0613f414692ef0f195956aee96550f9236d648d8db4a7cb24840ee93e509f958d642b8cccabeb1f1c1a882a0a91b5234a4155dda9d617062df85c10c6953ae1fe908f28ba53aaab2c8f30df65b0aa52d443095e13faa4bc25d0f8e15f2a3fcc870d62329243ec87d10f60062a2fc56d113150564908d9b09f94e866008c031f2a484c4e0539997a2319c3348c78a72332743d78bf0a66332545ee8659195d4b8661e8363184925a607a807c89370d8c44c889b0be6404c24d89691a0d4aa655d8d8b157a28cc99852139b16344482c86490dd5483601094a4a3e34aa40da51558402099a887c0f3252d42ee30793ac8bab3d9c69685d4804f0844005802706f205f485d50a998ae19b4627500d807a00fc7758b46862f242c18b890e9bbb1f143e480549b9f10246ee4b4582a6594257dc5fb0d561b9a420c61523e11dbe10b86db252e18d406885210edd0e1648c8afb2b7e308c36d929711b60e144204afb92322bec3e5883927b21d9446c8fb50706241a57dc9191bfe30b4618885b11ca50745708efb11c25b6c6174ab38cd22f1a557d29d18492a765fc83f9185d2a5e44884d294eb31549098bf094e74c746054a6f8802365252fc0a1097d026e2958bcc81330fbc1c640978136026404b801894b742a463d49f9902e401a4e9cc6d100a31c24b3d00d18fd254e9018d1e8d3f0df41bc817d05d245522eac3cf048e4e22234c247031738a443785d50efd0406465835f06c224ec8978afb12c902b61eb922e8147214c40040499f6a241a023c247121a3a9c021cae1119602b201cc90d21ee4aaa012c35d0c2a054c08080d314ba259c4e9401d86ba373a00dc35b2fa5006600e801b003211a40248a6f004a0fecb1a4025804a0124537801900360074234947f00865bd4a2f4025a8fe517c9708469031601245378407168a0d6c207920d077a2abc24a8019003600740238953004a27e405180391246381c9c88a75048e0e8477f922f11c22a720c5caaf25c20124537804712a611a45598025003a006c00c8043274248040a2814301e6296c0c58a9d03d65c244708a74809351fc32e8a72808f11a4a3f8a73008e012432a865d152e29bc48c892727322abc34f92e114b72acc00e801b003227e402180a300724e840a180f301a204ec5a2469f803a006c00c9634827712541df835b2141012602388db08d1011e0238a7311162acc00e801b003251fc32a865d152e29bc0248a9d0db64a5c31a813b2982525a024c04708d229cc00c801b003a51fc32e8a6f215e2abc207920d080e2d141de888b004a0124226869f27225e6c52f910f042e25aa34fcb4508d229cca3f865d14de42bc557844d241a0cf486192e1048e12542c9404794e651fc32a865d152e29bc23488d50036007400c80472722249c557891927324d8c203840f25c22d1434f920c8bdf03c40f0813e88d311a42f74025a82a4e4401285ef0f4a29ca012d4152722006c00e801914b600943d08a7294b729cca0a9391003a006c00c87a914b651fc32a865d152e5c24537545f952e195453954158f2a007400c801b008d49b637d885b2bb9404630b874314693fce7f988da956f15448088ab6a0bb103c8ce8ff391ba1f444984dc1a19650543c848678afe219c3f841839b82234a006c00d0172517c0c185d10b092e56616885b17293e1ebb0847e9aeb3e1c71e4d6f8b7a1ba2673c8f31a06462a4b5cd751fe5240690083ef120201c408d87c51ade25ac4758ce718ae32a461497fd159a362c84d8e5699cf1f146b7811b120248041f7896b11d6101c474956520ba2f2c5e98bc719ce2f6a82ed05d2aca49b43378c68a4db57d4049926cabeb2b7c6de8f852b1319bc638556597ae19bc63654a999263fc632c8bda99cf203404a496ba4020fbc20383bd120201c408d87c51ade52a433f896b19ce240408d87c51ade))) (q (q (ReplayFast.packedGroup 6 0x32745f88c9f18aa0074606402593ba2c5c48b816521860e5469b94930f8a1f443ca9841309e3e645908cb516d62fdc5ec8c5b257e304c025821707b227446cf843b06ba37444678025050e4e0c39d918106622ec27ccd84129261f443e28d3713ba2c5cc27891702ca430c32e8bd71786431c00e8bc4962f245c702816493bb059469b94930f8a1f44c2089171c0a61320b2c9dd02ca2c5ca494f6b8df62fc20b2c9dd1ed60594a4987d1308231fc6328bed1846314439a8c790aa257a44728c3a93bb277448b90ae9ed7277448b90af02ca524c3e28c81162f27743e8902930822c5a4eed4930f8a277452ccc6f17b2197464849dd94b22394a4987c50fa21e54c2088e129ea3e647b58c21178e19744ee4f6b94b23e64a4987c511c223943e887951ed6157c5f5953f18e13dae47294930f8a61044708d370fa21e547b54f99922e37fa7b5cf99048e53d4b5883cd1ed6154461e849f30353daea7a940b150a59ac32e92e094b3239469b94930f8a3dac6098a5918593dae7b596e6adc75b8c6124f6ba9261f447b5946d97d63e667cc8bee9ed751b439a8f951a6e091cb7a8c67180e2f3408283c11ed60e92b7ad46d0e6a3e54b7a8bc524aa302ab7acd3714b151b6c20952482cb05947124a55b0ba2faa0b2d8652df60594a4987d120521034b7a8a55037e51b2b7dd85b02c93eae36f8d9a8a673eac00c43858916606a0b2d4930fa205945f58c4f070a2f341ef87c518de610463687351a6e245c4728c3919c26134702853318410e16a4981650f8a34dc3e8984111ca618cc264165b0ce6144a4987c530826184b7d98653096524c3e8901d11ca1f1469b8795070a2384b58984702c9619ec319850b0cb18848805863922e3932c30c9171c09617e3348bd8b0bb19a45e1585191ca524c3e28d370fa26104c284d3791c634dc733585b922e26cac2ccc9f0c1e3202c2bcc690c1e3192c2acbf10c1e2fb2963cbcf0c1e2f4a69bc9171a6e381496358539922513464952c7922e34dc86188e329261f143e8984111b60ef496388cd191e319c5f78c9117a2302c3b78db18cde323269bd4930fa240a4c208d371b622c5e5a08b169b6334dc47288c911c6524c3e287d10f2a36c44eecc53184a2fbc6488c3d1f4e27745448f0711c25a0a69bc8e329261f143e88917215e34dc6d88dff181536c646688c90c2a31a45f88bd3184e495464f4d37922e42bc47088e31a6e309430a8c269a6f238ca4987c50fa21e546d892c718ce2fbc6488c9317a2085c1e0804b048e34dc7b352c78c2a4976634865d17a52966a4987c506b62c5c3e887953082245c47088e529ea59ac4ec8a85215e29641ad96b1093e0f0c92e92c69b636104a4987950f8a32d43e88bf5048e0f046d8509798da19546474db191ca23846218cb7093e425c6968e948acf27745448dd113b237ec39a82472816085c143856722f12c5e47194930f8a1f44c2088e51f2a2c5c6368c6718d231bc2af86150e6a3daa58bc8e529261f143e89841162e2fd46218c8f1856316465a8551309657a258bc8e529261f143e88b17187a302c6298c2517de36c46484b1791ca3e54a4987c511c61f44c208b17193e5d2430a89cb1382612e47094f4962f2394a4988e30fa22c5c60f8c0117ca3074613861500392c5ec2094930fa21f14471984b11ca614c2a887351f2a502c5f88be717d22f8c30a848b2d1610ec4e088cf0caa272c4ef8bf3162e1b6c8c15853950a37f4c298615181a29d461f585395121cd47ca8996b09723944718e6729261f143e8984130966134c28c64f309f323c61e8c0b18a62fbc00e8c90b09b31b46038c3917d6313c00e8c6eb09731fc61d8bed1902302400e8c50a7334e64496959ab09319a46104abfa0de30f46468bd11816314c6128abf1cad611e1b19673146a2764b2356b197922f445ed8bcd17b20d8cb58584598aa123c61f51e793963e22067c0cf012d045e8f38c10808b045c0225843985e317465680931941138624f84e0aaaf324437d8c9e962f3e54ba48b171a4a0dec5f14b17980230ac58b8be4a4c33bfc4a6955724c161063e59493922e235a92dcdd71806496c4758c0ca4b7375c057849709322d0c5c387af100a3b945528a911a8a4c242bf8d071372524c10a820d056928b62e882b5137e28b404786ff24b5524e39b880529254a9e9538aa6b07f07944948502b07b0ed46ef81b12ad9519e6de8a3311ee1a4c21c8149086d13be46084ef11790bb65fc880d17e9044e27c946700ee0bb421b88eb1dc251940898168a8cf519c1d953e7a7ce3ed2a36c1e528d94f9e23a93e6a97f0d2ca5f541b83ca247c1ff84730a06506c1a78df91f6a60e204dc09b179d60ee6248ca3192a456637d92709f6331cc6388ce1252913767d884dd09793ac636d8eb0a1ef123c76990f722b160e623998379242241ac1ac49518095abe48c96aeb0673bf478358318a6e01f276dc7cf1db5581e17a8352863f581c18f8352809308c402440ef81de0fb41c640e981d2025a6e0d11f1b825d142ad9590a16f1eec85b582f8f763b92c16c407212160ae7688f291d4160a648d8f0eb04f14646e05573aae624326d7d7e9071526c63dd83df067a10f424789b11b5d609641490e6b04713f4281831d06a9608631a8adb0d49528e1fb94a2aefb008c8685387917a22fc301851b2efa) (ReplayFast.packedGroup 6 0x103446e45bd98e618d431c86a701a233e42de8cce99f3325436d907a8b7b14fc60b839f186253c4b698c5e8a7f03cc31c839f168214fc079840726de420c67c822b012e14d40ca807c8a7f007c010974b26da4c5411785bd0a7d2d0607984072052446c8de8b410a76420cb04838ea37b604c2038f2503625d2c08e439f873e46f467b8c16a37b3254a788c73218a33042a8836d073e0fec46e87952186317c8de923b08fe328c37d928115c23bec6c78cc72b2a23a43e79112a503317c862980530750e7e1fd88dd073e1d7c9578c17192a1f3c8618c7300aa3124940892720f54abe07992aea503430c9d88931218a0fec46e839f1e5a328c64a86fb19821e54639980515c223a477d9281198d4ec664a8395276231ca1cfcc95072a31cc1cf93b18caa524a1cfccb9218a32542908c7319820e7cab495ed27610e7e86283fb11ba53c462f8ccf19723254474839f0dde1bec9e9439f98e633042a8879b1892123c1cf94f991ce328a1cfc61514d62b845248efb0c960e7ca7c5595a18a333c660847f1946325437d95948cf319e457055958c6a1a9c84688e9156954fe2068d94aa671aacc0454f19506481a89fc35b0e6a0f043ce913e89eb1e7412389ad13b22a1456f8283248e511c0c584f4a58b091c1e0879d258950ce0a88d20a59b5a5c96654278e6a29ac98e8ae106ca0d9c77f8efb074e569470b50fd878e0d6c87e5103a2060e029e9c2b9194543fe6608c312a4e37947808d24a18b32548628a69199e24648de4a69ad0a431447793d31262603c8148a69182e101c393cf250e4e4c52534d80f27a6317c64a836d21fe444c65c88eb0f82328c9b186fb14d14f4e8628c95124e46f287fcc5f301e2fec1e9821706da444c64a844d11d6328c37d90ff14d330c45348e56a1ff1d249b1879512d623a480050c5a18632545db8b73165230c48578c5f2842289465c88db077a103c2038bfb182e0d6c10b8a0b199e31cc73188e518922ce44e889cb1a52362c6888b0f2fda50e487f92a10212190c49d8243122a259443590c4a7431854930c737209543f610b8a0aa0970d6c10b91d09b83370487e88789c47388c1bc4a0ba45e113482546f383825c7a356ca0b142626dc4b0893500d234e4379861d0d5911be06588dd1f0e11bc4759426a41b1954649446f81962374bb086352866238c46d920d0f9624c423782310715486e32387d4a41b032c7c3908b12461f528a2c0f322413c5678a9682a11748f432340b18c8e1f4414980b111c6553c4328b21175e2dac8458cab21c2248c54380d1002a237c62d8c2d080a04ec9e3508b852621946488f1585261954b3e4647852602c447188470c8e1e5400988e308fe53843908e85aad253d4af68d551aea3fdc660464791c602c4ab4829311ba0ef4202840b07f23724309835b1d0a438423f80d10a421c8432388eb2c9d3a1614988e30e42538432a8d548c8f55a4a7a8ccb197a333caa78cc50f2e539c7c68647175135a690d875896bb2f541e18c28922f245c5e38c0107aa307a149c29310a602c43e488d720360fe420583bd25ea603c4718b5d228a24c443d8d690f2248348684d69847a3a143778f1f11d641bc7ca8ea72b5635a2742c23d21161a9c4758e851e29422e31b924930412d7614980b10f924bd4c0790e108fe1b2c9248b5d0d4a17a438495912a653a168378ad324c22b62149c29304b6501a149c0b10f92235c80d83f90816238c97a980f1d0a451449883bd0f1a1e2c149908b013e1574906d5912419422e00c85e90bc6156c7c788eb10064b047ca95950c721a9c0688f152c9e2b3408b93a118153a16870847f0d9649245b686a51d0a17a43849746816302c420796b08473108468740b1a7a62a1c05841359b165072058d66b01961f2447588e300a602c41fc825d092239e4bbe82f5047102c67ca80b118a22c345cd8b57191231e45e7908b181102c60588c0518062f1408b8c0b2d1e3002058d06f1f2a04d40588c51161a2e6c5ab8c79179e422ebe98c2281633e54a7896c12a7e0374058908b2c9d54fe59d8b7f15e22f6c5e68bd717a248bc8508737101a14ac306972a8163113406e86b90162593c4e78c930a9230f2a78cc1f2d0e54fa09acbe12f02313409a8c9918c659cc61a53d3adea238cab4966b11d653c49e997992df65d3c5ee579998a230ecb87848f30315d3eb618bc927a22f2ab7dc0dd0cd2313c1ea97f6a7a730148f193d2adeb102cb58d01b01953cbe685844d2d823cbab35d2f501954c966338c8f191a324c9928c94abd3311c6208c49186e2f9c61c8857252a3ca485b553faf6a30da67cc40519f1547e0c882fb071211f2a49c01d195e48ec618545986b60efc754c85b1d51011e3b68c0517c6479424a804699cf1eec2958ce6a8830d6c88bc3d3222d4e0e1ad849528b14b861e98d0d089a5f8c5694ce7902e339a95fc40b203548de24f9236a54b563c6315285982a301460b80af182148a64fe927ea3a7305c9528be323a630427ccc81f089e461269bcbb117965d3c5e24bb197620f641ea8be8976330141ef8be2962f2f1402a8bc893bb235c94288da936732145f68c83190248a46114917aa3e5a1c602428798c63144bcc8c5682cb15fca20401d922e05944d988e502ca245c4ee801d004b30f48619544803b34dc47194930f8a1f44c208b17004a)) (q (ReplayFast.packedGroup 6 0x23a466488eb194a325c87a8ae31ec22b7c6de8ae11df6292437d861511ca334440388572726330c9be91ad0f2a1eec5fe83f71e9946b644c85690c9603f4a328c611dca342c5fe94611831461e66187950f764e343c8515f99a232ec42b94e726d64f228a8d06b0d0223ca130c8e9199a1e543dd8bfd0446095c130979aa213312c4758ca511d233244728cd1199a51fc7a18acd1b1643d464b5107878e5ef286ec3df22a11fe642b87f8a0db0efc9664f2f86da3cba69ec7dd1a7940161df93828b931cd42e446118e6a18422b3c7b50acd1f7e1e987de9fcf0efc8d64fbb91a20172798c7a32bb539f690d80368bab1e9c2ea486787aa4d620b4c73d10cd03b6bbb8fba812f03b404b415d82ba025a0acc159012d058e0b1809681cf039c04b40e581ca025a05ac0b5012d00860108168803f007c0b44119803e046208ec01f02392c5e5e78bd316462f82417cbf10ebb1ac45f6455f863631520e9cd0111a61e9c5fd40fb91ce20bc414880301f6074c26b855f2b721f3c9cc839f1df24d8cc0e875d10b62c5c6858acd1b16243424a8aaf1fb92c5e62a8c5306361bec790455fad8a157a565c39f2661157e35489312d5a441c4798acd1b16157a527cd8b301922168a397f489af074cb6881d301f6239c8758831105e20a44018885221242f426b488583a642f407d88e7105e20a4401909b29fe23a4b098adf1b7a2b2a26bd4ff09ae302c6128c9518a6125483644d789ae1bec7d08c0c89af379456f8dbd09ae1974b978c0689af2f146858bca83a7074c414882f1006415c47484d7198a3cc47f38f292ec5135e41488e711d2074c07d88032b7a135c37d84e5981a015461f44d79c624014242c90b04be571a0e9c1d301f625f447495d887274a745f74355873e2f720f3cbf103ce327a0e9c1d309ae20bc47380fb106643ac418882910060d541c9910903c6249c2728055090a32046378c452886608c206985e89cb30348f291af181112161c99109090a216c71c4485924e1c943538eec86ab074c41780fb10520d541c9cc1b198a30d45ff8f3128410d56414905703a6239c07d88030632243c5708adf15c63bfc6de8f6106aa303c6558c2917e60d6c86e4355a00e328c64f8e7d18d10c66473909a83a70c640e980fb105223a458b43199052415c81481d30912135c07d883321d620c44178803073e077c206831906aa121427e832f087206445278393230a56ba1aac92709c90c66206944309f20d5418c8437110a531a58bd611162e194cade41d3905220c487584d72212130c07d88e702da20bc40181d2a213249c36e8eed83c6457a0e9d05703a6333c6628ca71e6231dc7768cb283a7415c0e98c17181a47946038c0f1ddb1bc477641d3a0ae44245f98bfb03a62faa884d057240e442464d8b6316322e9c6558c2918d6216c25284a7230e1ad4a188d1f1a0e275477e97f2a8630ce42299184a30f129447986e71e422b542fb8b331ec2441468f510983a631bc634885b2a65074e0e986ab2211074e2fd88f30dce2b3456b885b10c621844848d8b14da2dac616871d206219bc0e944d7905e200c41488e701f6415c8c397372cee549ca898fdd10b6135c5f48c1f189e091c6298f33a53a15447995187ac66461c8e48c5b180a2fa460f942186b60f04a815187a30e2ca45b98bb719820e7c60b8bfb186234dc12392cca30f50846008be5230e30b2a10d68b20da011c609506d9a16113456696fd1b1641b448644d790b6125426b8be4a7a72ca45b98bb7199e0e7c60b8bdd1862508462f967f190904d642d8134a76331543078c50a6db32443d18beea5033b047728c4ea4bf31ac8f7c659179943de078813ea18b1b74c03501da03a2f2c5f483cd183d37cebaf8c3896c308a410349b18df6309424a8c528ebb33146168c5b1902532caab93da8abf426c6f240fb91d243ac07d97d501f6239c875882f10525f5c401906f2db624c476d943120ae1d74ab18df315c22b8c42d8eff1ec22d842af475d9982311464f8bf717b2316c655833d21ed03ee41788e71052200c7ac80fb0eba2372298cca317e22f4c61f8c55136231a207dc3bd08020fbc8378531218a43fc07d86b119462fc43d191ee81f71c2c07d51ef99462fc461f8c5510b63f3287fd4cb19014316479872515a62b648e48eff129a586442d8c45185a4dd45fb506d90b6555a18ec503063a13f271cc39f1c7114c666285311e0241b2853c3bd2121402695c83332011057e0af809681d32b3c074838c81f730ec6429611184632041b180faa0f730646258c33093e110cb7e47ef8fde2fea313c8c911e6189c3a8431d863a51d232bd5dd21b516f61cf8657199914fe8148a4e873f5a148628cc1176e2dcc594839f186214fc60b85bd29e2317c1df90a7194641eca9390ff00263cb465c921b0e6a3c2c41a8f7d245e333a87fc39f18624314660853f182e53c462f90a7194643fca9383bf176e2dcc59491ef199e24c496688df048e103c5fd51efa14e497a87fcbb716e62ca487080d10276238c66750a78a7e305c1cf8c3129e2317c1df835b218a33045db8b731652429c8f78caf192a185437d8de521fe2b845fd8eff2d5e00c466751bd8d563a22853d4f10a7e0e7c8628c5f1862125460b83bf06b6330464a86150df629ac87f8adf17f61f3c8538cb8a0f703c436b863699f3) (q (ReplayFast.packedGroup 6 0x24644938c4d20de30dc7f78c0302760efc068922f21c23bfc61f8c3d1d3629acacb92b3301e2f9a7f7cc3d004a573461d92f51fdd46d601295cd1876235c61c87c9236a2d04aa351b5987a56740128a251886300c46b87c91f2a2f9c0388c49236a31344718c3f0c2a36cc903c8e1188d46d661e80252b3a235c3e48be7144a310c61c807118924b8461b8a832a89428e403982a9bc308041194ab58f5a17ec19a91b51146218c4b08b808c231c046f045718f4604d669288cb1e0d009661c8c3d2d1a04d4012897d2b3900962b88135156a3a7c62480251232313461b8c4510b618445f387a3240e300c583881d067a3e641e98e312146135c3878b01171e30e461e8551243648849138c3f0c2a1becc06865d1e462b8457286b71492253468f864b09a62644abc52218ebe4d8caa2521b987a30e43088be7186e481c60183d3156a009448c8c4d1c6215c485184d7188a3a7c624885b0f4611fc3b48c3f0412603457089cf1df6354471e52078ae22ad409a8e9f189218446228e2d187240a47c38c3f187a154430a86fb301a19745708bc91492604c07e864aa14731142b88ab51d3e3124012885b1232313461b861117ce0cf43d18c47053e58545534025826a009461c4e9f8f96357a55acc37026a15c455a8e9f0f9638b274fc13507de15c474f88e708dd3a7e620861124352ad661b861117ce2ad4624833d18060f4c6228c390f52310409a857110b6428cb598c4d12622ab471890c3129a3a7a55ac5710f9604d446e83fb209904d655a8c490c222f9c9108c37183a0f1c9038c450f46091c61c8b411792012c77781351355481e622861117ce307455a8c491806481c61b9221aa9249e45418c40a40f216c9104ab5956a300c3088c3d1fdf30e45a09544956b007462685710f9631143088be7183a091c55a8c3d2656568255acc1d16022e3c5a58c3720de41b2308cc3d0c222ad42028f951806103c5e4840b186e311460e8fef189241bc42d95729fdf2f2461b8b01171e2d2c00e801b18992ad661e8ab51872481c6208927259a551255acfef0ae1184685e8571956a307461e8611003a31345808b8f169649e462089230ae21f44543970911be30dc5e484050036300a2b8cc4518862f9c3ce95cf156a307461e87351872154432e940b17922a145468b411bf626d460193ab258a15c43aa4ab58c222ad44be8925215e413255acc3d0c22311455a89232b692ad600e8c37189a310c5808b8f16963814861801511ae300c9d58bc91a6e2f9c3ca8f5b216a30e4410880d1462311c5698ae1245e3a245958fc7092e341c68f86b711ce30fa3b7c3f91fe518466228ab5189a18444718c3e8c23311455a8c4d1892216c62187970c223104378890b11c22b8c6238f6126b1184662295cf0ede246446d88e118923114308840f2a911dbe621897d229a300c7ca8d95077a102c3b78be6a6b320147608c388c2330dc6238855188620145f393bb0c220fbc60e53318f9e1d92966cc452e12312442d92cd189a48ecb57941d0f9e2b8477d977aa59b23bcb848c4d2da22ad2933c7d301951dd646587750749428e26188e32436310448c86db2186236c46b8635252e1d6c29d89070322428c00bc609013e177c00b521b987e31146248be70f46216c261921b15c63d84b59522187a60d6c24a9502a4371bc424252078caa30e28d7c1e507e614028d6c5d7061625828c3c907045a3ed2690d1eb27ae34827e3c4991f8d41ee4318f4d892e243274cc3d719fa36fc6864e53a74e23ca68ec9a904a114968c087530ea2084429245f58f5e0cf474c81790bea25845c08f828fff43acbfe478381e237343b1853b0a721ffc03e4323834e06b41914291a82618d2130d34b244246820b5d5d10f2a333463a97690f421eec6618bfd02d6383c9c691871e9a17ac86883f72b2214743c187fb2f365c74a0283ba82d7325c130841b199a30cc1b1849f02d6151c1488cc910ae24345708adf1dfe36f468e88e3294e508cbb683bd0d462f7a68ecc9718ea23b432e8bdf19ca273694b86db01e247646e6947d0fff5dc407342919866325c47088e70ffa334465286150df629ac5708adf1dfe29246de864b01fa4df4672976d0ffe306483d94b5139a200c67687650522394a0b5c261093e0d8c64b841b0f221e2ca4c823d10a63a9c68783bd15c22b7ca118eff1b7a30649f08d4301fa2f7c0b587ff91c2239c3fd87ff19a21d9479e8ef3045a039ca39909482d7098420d9711294e027c2f188e31a3a039c31b80cf0dca05aa3fec22304ae1d943fe8206a21301140ac80ce9a2f0fc47a6426198ea345c62588e9199233344758ca5192e43d45708efb0df644244728cd1100e215c9c99769198609849be8cd11e421a9c8afc63723b2039a68bcc4b11d2332466688eb194a325c87a8ae31ec2215c4728cd1100e226437d9559235a30cc5708a4918ea20242f98d1717fa441419985690df618546688b2d16ee2eec325810b1a0e347c35b8f209a2f312c4748cc9199a23ac6528c9721ea2b8c7b08857235e442447286fb22be31d44048cd1100e22648d68c3315be36f45708a490c2a2cb45bb8bbb0f86481c32e864b17be0424bb68c1906b615047908a0722661adc3a28d16a40f15a463a51af989623a46648ccd11d6329464b90f515c23bec66192671e3546b66258ccd18ea) (ReplayFast.packedGroup 6 0x315c4328d7518a538d61fd88dd0f2a4f1c6078c131aea302a714c3fb11ba1e541768d0b15a63beca978d0b15a63bec1fd88dd0f2a3d6c88a4cf798da2fac6278f5b180d30fe475802485db0bb48904be186be08725cec4992dad0bb647782ed24365d6234dc3ed21050bb61768be080eb01d447b42ed928a33dc72994f511de154496695ab200254ec34d8e3515c23beca0582ed211630fc32c8f15173a1c7c7144e35928a52c472980cb1006396c4878c3f1c6a11fc00988d6a00323bc96695ab19ee154472994f520020bb4a058a8915c64b7a800c655187e4004b849206a5bf251434d8a6a9c6b40044918e34a59b400432a865d187e2e7449190c2928b2f8447789452eb2400449291210cba42bc5ce52078cba2e7281bc35b042e44fc27a4945928a4e5a7a7c6b7206d33de72992de928b25145ce86732241251680089291ca623bc0f29421240e3d3c9d58a8f27d6448403d834f0d4e180c9ac89451b9e52b4826843928ba56ac67b8182928b394c890935911a2400440188ef128a1f5c0c188bf25f610e419584fe9e9f200c8008e53125207947a786ef2842481c46888ef259a25147aa885329261ccc0f99412a92724a430286030fae40a445f834f069601f400c9431837e17ba966c8ef10064004729892903ca3d3c37783511b9e582ca568489209a070448795ab00322b8426d8df10c0a234ca2e8cf7878a33da7a7c795286e4b346e7930d0bc23d3aa10c66722414eaea098a8ea36f46dc5665397a72e30fa729cbe111de44849d58e52a77701c487853aba00244845f0865500e230fa9cbc66d22414e0e0b18436a6d7014ca5e5359aede5e5297dc8bf14fa222296fccb5101a32fa966c79525be50da714c8d125f64b342078e28a5f70fec71452cd85da23bcbac8cb52b564b34123840d080e33dc62c88ef2b562eac58e8b670d3641b23f0c7e10d214b3647797591c5340049008cb529ea236c46e89230f2a4484a8c8e29187d4b16878802495ff24a443e8aff10fa00641a588bea4f30d94bf04c3f987e32a2910c815101a5b2a71ac6f51c69486e32d8be09c6b537c61fc80d1959251671a8be11c6a2514bac865b22412f86649880d191d25164a28c3f17c255a44928e4c928b38d461f956905da33dc1ed9759124a2512903cc83101a31fa890cc71101a31b271acc3f077a55a45ff8e3518360f6caa897589c6b2ffc5f08e352b560f3cbac8b412b71413625884b30031394e32d97589c6b55a45f08c3f1c6a31dcabb97589c6b24948614c3f97c20ef4ab48c3f17fe318c1f083c707a65d64ad58c1b205231dc6c08c89ab5a322261fc3bd2ad20bb461f8c5907c25d64900952d18da236c65a94f52ad2248ca8c8ca91c5335d46474c3f85da2f841de9569101a31741f083c707a65d64ad58cf7205231c461f8c831b0303cc861911b1246448261fc80d2b612f865f082ed173a0f7ca588c3f2b562f845ce82ed07ca5d64ad1956899ef53746084be1987e56acab48bff17c20f641ef83e51836318cbac89251c0930fe61f8bff079a2f8261fc2ed079a2e765ed880d17ad0336494945d09fa13ec0f1834f00f9007e22e8dc507d212ac70883b3003e10dc190820505de38d200fc0cd036e007a066c0cd036e00825b6cc83265e3282439ce2910de21ca5a5d397076523fe6018025189630747ca965a91fb0f141ad924691f321bc6c04787892a02b2374c6ff17391a760f289291b9d028e2268b22804b573caa480a3004a603c34e83fb218648048488c3d18721ba44be95748dd3300c6218c39189230f45f38c370dd22464aba46e9a5c2313234ecc39004a603c5f380a3180630741e08f95187e2c045c78b4b0d3a42bc2068a83124a246c8488c4118925cfc6268c4327564e9c2fd86e71ca6388c430886315a62b3422984551efa3bfc6c5918b248e5d6a34ec025301e2f9c0518c03183a30fc5808b8f169630dc34e944118991a7600e869d186e3074012980f092a2384af4469d986e3074012980f17ce028c601807118921a746268919144a310c83780af240d1a7661f8b01171e2d2ca2040a3804a028caa484f1b01e2d02249cf291dc90e1e1c382310ec2120ea09863c85e31d94bfe823104524312112c04b0f824d3c7778209047a1d94b708f6c83d7124c0e484d0814730fc01283ef240231241128521028607ac07a92f51c0a42445f3973f18862db42788ec3087223fc62693a72e9a23e439b8ad5188e3d84826897d2b06120cb1292fb05e2028a278c02507de4244702920125ea2f9c0a18bc90412413461c8c49187e25f448c8c37189a4d3c4d68dbd1ca507ae012814307de0e3c1c682fb25ea424434e823482870fbcc0790c301e64abc843902902860bec88d8f25022a01f427881eb1232560a112ccf704491a761f78263243508960128e050c6a18e447e869d012e098c826847f282623b411282c3040d1a7601283ef2122381431a8e2d11fa313461f9201274e23cc56989af1c362f2461c92f517ce012cb9f8c49244208f43c3851f0d3a16d4374897d186e0f7c777522187de0ecc6b081bd2805486e1d98d61236b06f408c4c3f987a573461d8c3f18721a9c98a95449fdf1d641048ec2987f30f460195a12b3a30fc4be8c37004a01c4624980f26c648ec5f387c1189a4b846214c3fab3a573461d802516022e3c5a58c1d236a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b9a8e1c22700f946fe07994bca06744fc54241b58c0a06d27bac0e70c6d3c560ee94a4836b1b640da4e5d881a079428084fd29920bdc03e81910a7d392e49390f09bc71ac45b6c6fb1e45252e78a88a0911b01540124047804a01540234335814202743864279892a09e4a8442eb86b635c215dd36d1ad508964938f0e8367246c200847309f6140c0d991c703d10856050959083d7201c8034125a99657b410a885716da332c09288dd301e235c2068bf9044a470c49892e103d64712112c2151c96478a0f5c125042a3be48e1885716da332c5d98b2516de57b4429982d1eda4d8c8f1823d185e557c836412590ae5b0c09294f12e1d049642b8de3195a5b0c5b68ccb17662c945b782151b76470c46e83bd03d604948f1829715b225341128a9d092a04ec7ba828f8242527a112c86110c6215c5b78bb316da332cb6182151bc632b46dd91c311ba0ef409291e303d60a5c56c894d1c8a256c4c5844d15a6273c52e8acd140a0cf43ef927f1b2257ec484815511d6552434986151925049610a95ed10ae378c6568dbb238623742028bf9067a0fbc617955f03d60ef4b618b6d1996214c3c6823d044a55a48e288f30f5e2b4c56c89af1dfe253477783a7024a1342112c857042a57b46f18cad11ba0fbc2028bf91b76557c0f583bd23865b0c5b68ccb05e25ca440187bb044a397447941eb842a215c6f18cad11ba0ef46dd91c30c425b0c5b68ccb10c2218c14783ef080a30bcaaf8bf9067a07ac4fe89fb1b7a362c15d833505d6113c8df433582da114447a958110065ff2175cbb3164a551489542bb903a1ad447a8ca111d63ea20f5d3ed099636440f596cd1f521ad4819428f842a215c6f18cad11ba0ef46dd91c32d862db46658bb3164a2dbc430886323c611341478ad315b2273c4a68a5d111a252caa486b51c8a1adcb668335011e341c9f689bf092a123c54e94250426003c15d82ea9c8b12640e4949e929743840689379187d2236448881d103e2a5c6c881c92d990a3e42b8b6d19961134af6821510a6342cac08803111e2234865838b0a8e3db43b297290a420a3c1048bf9269e012c4a54de3ad86215cac44b6d842a5d045b68e452d852db647195492bda0854ba091db0de2378c8e1886110c6215c42988dd301e0ef41fd840717f230bc8f1955106b647148e98f02842b08545b691c31bc7246c8578de32d860d526f1d7291bc6215ca814de3a98e5ca25b6d7291bc6215c5b64e459c8a5ca26f1d5ed0f922fe410a88e32a921f048e2920d195a246446d8c93077a1bec47280251bc649c48f18ae1080e381477f8bdb0d4630ba906d20d2e5155461e982170e1e0cf45d98b2516de130cc218c2f2abe2b8c57290051ec2253422485f4aa93328c42b8ca0977b0e7c5de49d398e631a46388beb18da319c4e98c212742301a930cc9b17e632b46548c29181e18544029260aa8f60f418e84b32ad9085610a8857192a085442b8d8786aa19746394215abda1f0410a8847198e361c65684f32b665c3aa78c66918e1361e10a95ed0f9231c46638d870cde5b0a6c3c66119061f4c4758d86842b0854a78954717b631c4541920d23b5551e63895038cba324aa78c8572995391633791da842b0854a654b6da98e0d5210ad5ed0f821e543e48857238a55a46638ccb17f2328462e92e1067a21844318c15042a23cc47a91a516da1adc35a84392d9a324c24c90871f8e5b0c57283df0392391210accc718e22b4c56a8acd1efa3d846c58a051f0617dca7887510eb20854a8186b72a8b1ba4b6655038e7223245d98b2516de1ba4b6689431a0e28bc8c08585029a1a5aa78c56d18e1451662a86ab18c5446e203911b2289537627988dc9f870fbc3ce8fc2975f316c5b58baf164230b4a8990fca6ef110c9bb438b8f821d8a198c85726110c76239831d071500e61e98331092e21b401c46778dd225848f48676a9970d5463994c78cba3252a5ec38f046226f41c654b181c6002cb4c549994d61bec83788e92cb9524e43086fd1ea9447e88f87670ec608044528f6c8dcb3edc23c8fb704620e447db82310dca37343198768a8432f9461090b7183d4e2e03d884327154fe69fc8bc49a5b34b4692404798262f8c60b87a3008d4fae11682a2808f30146098c012d16011a9e2c6b712b14eae548868520d53cc64038f3090bf217cb4f53218c2a4c829cbc81726994d660ee8018a5bf56443b352cd86ba210288cc3df2231486e3588dd2a40f5754610514b9902320c63287a12295176e2ed8bc5079a30028e9c23d1ed944c65e980dd18f50e161238384a24319a46044bb1a2260094ad78faf102e43c45d8897d2b152ec6387802522263ebc02a8c0b17c61ebc5c38b43159a2b646c589e7129a4ae44be90011c62474c247833d1f8e218426584cf12c2341c5d8816f277e263c4dc842b085a075403193c4a22b1f24707500180aa3012794cee51e2b3ca494e47eb8d56185489887eb2759394ead18e292dcd38d649188de9c5338a4615811f05da308471a840d081e101c60f8be516aa1ed47ad4e359c5230846158c2f0e6e4804616879b1ca6248c71a4e539c5230ac6109201185a1e6c7298c1f05da348c5a08be51eb63002729c925215d38d66148c251aeb21946ba4e2985da0fec86195a32402237449194f50f2a1f448148d8119ee38d47148c5b18ba) (ReplayFast.packedGroup 6 0x2f3c48883d917d91246143824d019636f424893fb1bfa18ac493835d088623643e287c906aa15645fd4491850e249c12680cb1bfa18ac9af836d09221f143e48fae8923249c9af844306ba3be45eb93772d9e15640298c2b041212445fa462b88860d741de840b081a0fd46ad837b1222082406e8d4717ad0a1e12686b91b7a23bc1b6841b050e032c6de844300e2317c2d8d0230b61093635c8dbd11de09342af8f36849b36f472e824d1bfa110c3158a83105e0ef420583f51ab608244888e351a8f1f043b38d470046609a488c44306ba0dec6ad836d169a455cb32482f9b7a0934315892708864d7c71a93fb219236f42218c85105e2ca45b986b1122138d66de8b2318fd18ae4938dfd1b7a18ac2068ef926be1f1464e93fb194518ae63d844306ba2f4c898855906f62fc41de97de849b1ae429f8dfd1b7a110c1ae862b1c6a31ec64e8c9f18aa3974493824d17a64ddc2ac8c272d5a2fc2126c927162a31ec8618ef9184e1f2c733824d1945397647786a91e6d38d631586b91bfa36f4221835d06da106c71a8c5118fe320472e87cb13de308c91b8c7d1df22f3c73383c313b6356c64182093049397647788f7295e1aa43e78ef92b3538d66de8443164518ae6de844311de18ac5908c8116d6327c87f9859122323ec4068821104614fc4f48dfd08860d748588a0d0e721d34860965123e64fa2315c6b908860d742b18735146a4ec44178c7b194618ac54398548c5737f46fd82170f3a18ac1bf482f9b7a183c6428f37124a183c4f48dfd088623bc1ae836d08361aa4343842b150e1224b32882f1cba3e241ec8bce8d7336f468589110e920bb447386b894eb237431b83bd201d1ae66de8e891a16200c4f4848f23420aac35c89110e920bb471a954d09863a943a48dfd06ba0db420d8a752b125d22752c6b90fa2357c35c87d11b7a3a2426188ef21363abc3b7927115c23bfc4888dbd1d1227a4247954d02ea342c2d791a106ba44dc29f8dfd088623741de8d731ab64b4c806895503e23a9271ac7c510ea45d4400851d8a3a178c2ae49118d72222c6de8e8913d2123caa681751a1616bc401835d226e14fc6fe844311de24446b98d5b06f625741048a99104a1f7417691931c6a188431480cb215643fa71acdbd1a161ae4445835d13d2123c89b8e890b5e14fcaa681751bfa24446b9895d153220946ad91a10fce267c0f8821d04e201a45328e0d9b7a3a244f4848f2a9a05d468585af06ba00a451a870f0d0e1b1a488c6b9077a0f4c4888f7317e9244635c83bd10b31f4446e46b99b7a3a244f4848f2a9a05d468585af23420d7489b853f1bfa110c42c802b017225744ac8955133e26fc4bb89851c1a1ae468689111f120f54071921b0c52055c0448f11146924460f8891104391ae664286b906a924467448175091e0db420d827122265424874827d13f602244318d8b02ae1a0c4884e0d9b7a342c74485af13d2123caa6817506ba44dc29f84431bfa468442c802b12b225dc4ae899f12aa02e431080e307aa356c0f8808b16730874096881716e63a9464a485986f60dfc1e983d5005a07c41aa895d1a1a216229fcdfd1b7a110c1ae80a7015214fc5cd956d177648e45c98d0b091e2ce440184cf176e27ec6868d8b17563834068837b06fe0f4c104933117052ce691c8b930a7e2e6cab68bbb0152029c6fe8dbd088623bc1ae8d0b091e200c26789fb1b162ce45c187d11c1a03441bd8fe7077a2e2c71a876e9c1b2e7c7068a6b174e43845d14b39891e020c040807f00b6029c02b805908862ce41e98bab1ab60824c1291932d9a280c8a05239aada2eec6fe92392b16356c5438b83042e2eac3e5932b172e2e7c32e8b7ea47355b45dd8dbd176e48e45c58bb72ada2eec6fe8dbd2696200c40b8bab2b2e356c10492cb0ec9565e1e083c317065b445bf55958ac63f5c5d55239888625f45d38d83204648e45d1558bab162a1c014558b924a25f45c590af07862dfa813d02713fd562639a8687146955e63e3930caaeb18dc913c0d106fe0824913557392962e7aab6cb972aa3196c5cf453f9b7a3cdc3108dfd0d761ac45d38ba32a922eec065955101a203745bf853f17563a7cb6880548a7f37f46de836d2ada2e0c5a68b39077a14fc5c9556d8f925c2477c8a69102e562aaa8c6210196020c040807f00b6029c02b805908860d741bd837f077a55445bf90912d96085c5c187c928ae3be45c58fe71725554631080cb07b24ddc5c19457171555263288b9e825b1d3409655458b5a16ac47d55038d6e060aa78c3f92845531e21e8182806f1efc01b54bd8f8e00daa23c4412ca150ae3b196d51099435e37290d6a5d3241c97480f51b994fb639d836986d2270242cc99f04391fde39b895d12b226fc49d850926121fdc42c82b49b5313ac6d483b4a6db413457552e785f6064403e4fbfa85644a24d8c90b13622432740d44710e2125c7df452d90423a04296520d8ac6329a8e9c1fd2aae1becbee8ca6a28f1a4c40b88f3159a362c5698a431216243c18b8861034a341c51491470b3e149c2c25147ae9a18c405c91809103538444091d30de2451c2b18c9ea3b7321480c8c82a3a7328c3788cae9b6f36dc9974bb58df62ed28e3c6b10df642324d8c9b11fb941268248c78a207085c1e9844d1d123d6c7118ad310460d841af89cf2206)) (q (ReplayFast.packedGroup 6 0x11400c40bd9bfa0d74221837f1b7a23dc0bf86a7269603447c4824d0a7e27a431480bd0b620b7489b842f034a1a1c0ab898912ee04ba2d8c0bd0c5205fc35385af01a200ac4a08979025f038c1ee920881a737f41ae844306fe36f447b817f00563e240698629017a16c409780e28b6336f422188f7269616bc29f89e906ba25cc4bc898512820b7489b842f09461a1c0ab40d39bfa0d74221837f1b7a23dc0bf934b0b5e00ac7c4824d0a7e28d42d883dd01a62ddc65d91ab29b516c61ae8a351b7a4d2c17687dd1bfa110c1bf88f702fe16bc71a802b1f122a7c126853f13d20db42d88cbb16ce4b541ed95e705ba44dc0869497085e32d405c87410e7e24f449f898b12f226fc7528e439646038a2d8cdbd088623dc0bf934b0b5e00ac29f89e906ba286c506894112ba262c4bc89bf2962594435885b09c6b2a7c64a824d25362a7e29f89e91bfa36f4221835d269623dc8118b750b5e38d43108a9f0d6e390c7c4837f005625044ae8979137e04bca584e43953e27a46de84431116408c5ba88f7269616bc29f86b7005a25744df8e430d0e267c1ae8a35011604b254fce350c4236f422188f7269616bc5ba853f1bfa0db47888f45005a2a7c13883db21e240ac7b9c70f22552a7e7888f451b7a4d2c40b844311ee2dd481189e9153d3c466de824d2696200c40b844311ee1a9c71a86211bfa0d746528cbb244e482271acdbd0a7e09347d78b2d1116321c90a89b7130a4d9471a844311ee4d2c4f48dfd06ba022c7b98f1106fd3ebe71a8dbd11164d2c40b8b750886408c47b89e91e8a022c54fcf7302ea589c72181f1153e26ea7b9c02d1b7a4d2c40b844311ee16bc5ba90230a7e27a41ae894112ba1ae44c5899f137e28d410e8e43018a07c4b2c45b19b7a4d9422188f7269627a41ae862901b228d40ab81a50b613d166de844311ee4d2c2d78b75204614fc4f48dfd06ba3e241bf83dd005605fc4a0895d131625e44df94b11e2318a406c8a350b623a9625084a31e225ea22d8d1a12a9a16c47884e359b7a110c126888b11ee4d2c2d78b75204614fc4f48dfd06ba19fc59186b728fe2c345ab894112ba25644bc89bf011627bc7c4837f07ba52c24f7cdbd088623dc35b934b0b5e14fc4f4835d13de38d272ec27d2341390e221835d0856589c187827c9c6b1ae451a4dcb990a205c63f46f38a7e36f4221934b11ee1adcbe285af0a7e27a4221835d0de627bc51a46f38e8a20543794d7798fe1ac464e4d5d8e6a323a684cb77165a34226a3c7cd2619276e4ed8cc296bb09345968b770a7e27a48d0954d0562053ca194b4d8f9a0d441f882a88de727a489987e70de527be343915303e2589a379d0c1085d1ae6173948702590a1e2f486f2849b0a1c35c8927049a236c20580548d73093435c8dfd1b7a317c9a58817100631644f783bd1fae01524f7c36d1ab608243b287cf2001093614386b913de093474f8c58849b0a1c12680710d7227bc62d89231bfa110c1ae8735146a2d745f48b4d07b20f048dc4b5d92460db4b848015122e314c1bd861501a2438462a49ef850e093403889230a7e27a46fe844306ba0db44be8a87215e12446ad837b0412034487089ef169a3a7c64e8d4716ce3ef47e7849f16ba46826a3ccfb226632d4c128cbe96bb37f44be8a87124642bc248837b017205c410580d1041235cc6de91fb12761ad44dd88fb1006204c13e830d06220e8477f8ae1122a439c87081fc93df37f4221835d09220dec6ad8d730a7e27a46de8be517862cfc5fb8bf11f9e127c0698cfb23420b640f890c1126a1ad44cc88fb10420872248c36d0bb62f941e18bc2850f1ae46fe8443050e124462b892513de32a46a38f891aba2fcc3e8801526562d726aec3d907822f548618c289a8f085c5438bf293df0a1c35c849118ae1f2c995907689230a1c6de934b100627bc3e5849104121d92248cdbd088623dc353824d1bfa0d7424849ef9b7a110c47b86a7269616bc40190391b060a1c445824d0d7214fc4f48dfd06ba0bb43ee89ef18b2327458e892525aa0b9c89b837f093e0344615863b002635da4f7cdbd26960bb43ee844311ee16bc81c8d83050e093435c853f1436244458a8c5512ba250449289bf12f227bc10b8a8717e127be31089e91bfa110c1ae8f8906fe52c41e183d9184e00545f849119b7a4d2c417c8e705d918ae1e18f44850f36f422182870e924fecac08caf1b0653e22d8c08902ad0a1e6de88ef088623dc35c828718ae317c2d89144850f36f422188f70d4e4d2c401824d1bfa0d741438ca900521f3c3b282090923460c1bf4287850e12441268dbd088623dc3538d8322fe0d746fe934b100655d2248c8ef1aaa195439042879b7a110c1438d830922518c64e4491888637f46de934b10061f043b28209214e3e22143cdbd2696200c6fe844319521f043b28cf904122f547c483d907862fcca2b8c28849b37f46de8443049a032c14384910c5620bc59389111aba32ba488c925195227bc9af8c29081a5c52417c24d1b7a1d24248844311de20ba315c491050e09346de844311de31f43158749105f239c721462b9b7a110c9a58803019637f463f87c10eca08247c483bd26be249447394f289230a1c12680cb06da249c248862b18fe372c3e08d771b8118ae2488287049a032c6fe8dbd27f632143e28ef9150e) (ReplayFast.packedGroup 6 0x9c416c83031b062d8c28d430397a619c464d42d9825e09340148dbd2696200c05e8209297a1d94488425b9b7a4d2c22188f70b5e02f4173802d0a7e37f41ae83dd205a19c489540379b7a0934097934b088623dc2d780bd005a082429f835d17be4254658867f006e40e412d8bfd0d720d4451a82d90b6230ca16cc0bd005a36f49a5844311ee16bc173853f1282262c12689e906da106c7e780c502ae48c4191862a84b70db413890f0825f0934181854917be04bc12684431b7a02f41048217197637f41ae855907b20dec0688a5d205a2a7c29f825b05b2329435a8f3911f50b6664386cb2411096e10b8cbb04262ddc387802d041236f48fd825b225623ec64b901125a9096e67d913319864654664412f849a15245ef83030b8a2ff40978c330786096a097c92907e204ba12dc549049a2f7c6fe844306ba0dec06e8a5d205a2ddc18185c50e1e02f4016853f13d236f46198fcf093e46840f882d90a9e23ec12d89592256267449d8687043a1ce451a425b9b7a110c1ae853f049a02f42e283030a9237f45ef902d14ba0dec06e8c8713d230cc7e7849f234207c416c854f11f61a9c0688bfd06a208241b6841b0b361ad431789891376055c0cc808906462a8400c827d1dfe2b842708cc304b65dca317cb77005a267449d821d0a0a1d2495d454f97fa0d445bb89290412200c986805305464e540cc854f10421d9465d454f805a25044ac86b9131624ec51a861b02ad152618185c50e1e37f46de844311ee0a9c2a484a1a05612822a4c929077a58dc097810c89430d7429f80bd005a36f422188f7269616bc35c8a3505ce1c3c6fe837b0c5244ac28d8a5716ad0a9e05e8dbd26960b9c22188f70b5e00b454f853f13d237f41ae95d31f760f6caa6837b20564b543178629054d0c0e38780bd005a2a7c29f8dfd1b7a110c1ae879506064d2c47b85af05ce1284ae98fbb07b640ac46992d51be21522250c24d09422cec5e1851b297a2f4a28dc0bd1b7a4d2c173844311ee16bc016853f13de4f12250c0bd1b7a4d2c173844311ee16bc016853f1bfa0d741ee866b205a12848958959010e27ba181c7950b8a02f4016824d0a7e27a46de8dfb08860d745bb8bdf006e32941818bfd0f9a1f1c65d8c75198608641088cfb0e6a28d475e9153218226ec4ac96510d6e3ae2181c24d017a00dc65287950a7e37f46de844306ba085c1ec8cbb205a29743df882f18ea330caa286b5009623ec2d485a30606153c37e886f12de28742ba4303849a02f401b8dfd06ba110c10b8cbb1b7a329429f83d9205a297441786b511f6200c104881319921da428d8213005a2ddc10587bf198633ec49d89bb13d259440a8893718ea012c3ca8929224a44bc68491a106060c1443882ab00320a2440081dd135622a46c589150dde1cc201bc037297a587c65d482f96ee00b410b91fb19761efc67d8cc28b8b24a430189db0e1e278c1268b770b8a027c05e802d153e14fc6de8443269623dc40185af05ce20bc65286b721a62d7466492d510ee085c461835117f9278e3ca85c5017a00b454f824d0a7e36f4221934b11ee16bc173882f13c618842508b3b17a61bcc35b92d512b2085c4f744a1817a36f49a582e7088623dc2d78795005a093429f8dfd06ba0f7481688d322562b0c8bb8a890946017486984a10d724fdc59f87c72281278e05e8dbd26960b9c22188f70b5e00b429f8dfd11de0d7458b83dd0cd640b44698b5718f6434c8bb482f806e20ba4edc603125236f4221934b11ee200c35388a7917a17b439445b187e25bb2069c1e501a660fa153c687225504be1a8904d0a02077400c8053054d034e3018a7d118a2aa497688a6817b37f41ae844306fe00ac7c48a9f0a7e27a46de934b11ee16bc0bf80d30e9202f4097894125aa262c4bc85b107ba28d43f38429085e069405c8e4302ad16c629f8a9f1b7a110c47b934b0b5e37f41ae837f0056034c3a4817f025e4b5405e824d13d2276c6198a35093e16c24edc35d049a02f429f8a9f1b7a110c47b934b0b5e37f41bf802b01a61d240bf812f25aa276c3b68e351f120ef45a68c6113c62f7c1ec8bfd271a4daa5a6c24d16ee14fc54f8dbd088623dc9a585af1bfa0d741bf802b01a61d240bf812f25aa255405e8e351f1227a424783d3234255348558bfd056602e4661938d0f9a24d428290d093c7047c1ca8dbd088623dc9a585af1bfa0d741bf802b02fe14fc0978d1f13c62a7c069874925aa02f47c483e70c5f36f49a5824d13d20d7451a805d0b631f9c8d0412f9bfa0d74221837f1b7a23dc317812e85bb0f6c08683c5169904be6fe835d08860dfc4f48dbd26960b7421780b9029244dc0d28489102a034c47b817f100638d40688f8911de04bc1ed8e91078a0f7408680e312e626140ab867f1b0616c45a6cc29183e1a74b1b45b18b622f3c62886a906a224f649491ae8b631f3420d87650ec6088c29c80cf252201145ea8bdb179621dc4949386825f37f41ae844306fe27a46de934b05ba10bc05c913711ee05fc7c4824d190e127c247812f01c625d44f1805d07cd04be71a8dbd2696200c069824d102a33241ae89e9226e123c630849f186612846fe844306fe0b7421780b90292069405e80d11f120ef429f811f07b2014c5fe8b4d0f9a525c1118763054e330c29c8a350e821cfc68480cf0b8a))) (q (q (ReplayFast.packedGroup 6 0x2eec11b801d11ca17145db8b8f172615641ef8aad129a51ac288848b0c55171623986a08ab30164041805b0102015c03f96cd1116049405480ab113e4b0c40188050f2a1d945d5454f846e08ec5dd80590106016c040805700fe5b3405480ab080e03cc9008b9717362edc09287bb11422a9c7be932917561f0497e4511887211ccb538b92847708ec1de854f071d08ee2a786c1046e08ec5df8391087211cc5c990272d4d08ee02c808300b6020402b807f2d9a234c55e8dbd072210e475688f520462eac4019193176d08de1388559046e08ec7fa8bbb0b8a2eec5cb90290cce19cc5cd8b7f07fe09d60f28f24847715645c9823b17760f8413a8bab0a222edc4149193041223ec360c7bd172d14fe24a8b8a8a2302a405587b9105e2d641048ac30eca3d84715427584762eec5c988e1177e02a405585110f662b0c7b0853f04ea2eda29fcb9304762eec3d9874c8477187c2ac8071176e376c11d8071176e2e4c4708bbf0fce5a9c21e86c0846f08dc4b78b8684771eec5cb4237846e08ec8ca8baa84772e1c4708bbf047608f43fd89ad0a7e1b023fdc2170152029414287618f6a2e5a11dc5590af908de5c3855904e2020c040807f00b6015c02c820915ba1d84b6582370476080403d82fd0ff62edc43a907f0f1d1fee4708bbf0ab202a405588170f5e24445dd878d10a62274552824d0d8116ce41485b324d51d861388add170e15643b087fb24d62eda3fdcb8704e22b743b082090ab224445dd838b223a1fec3c647618ec215642d9896f84e223a402a8b8e92230f6c41745b390ea239c40085b3281245d2417c7b9105e2d6247dc8d3105f35f44bf47e78ab202a405289ff140226bc7b082891b4a4b0a3a6c3e10ab202a405288d3158637441448731847a15f22acc8e10ab11bce3268b9a8ab3156430fc61f172d17169028ba68ab32efc2de805900b601fc040808300ae1564b6585c5077a1e5405480ab0f8a2edc40b88a3154a36f446d86f3124e2e1c1e98b928de745345c9934d0d8323a45c745c580b2016c03f80810106015c2ac96cb0f2a02a405380ab2ada2eec3e28bb7172e17144708bbf102e187c8a68b9311462a9c5528aad135e36f44a6897f11ea1344104862f88721254315cec317151716138956d17761f145db805900b601fc040808300ae1564b658795256a26bc55385c511c22efa30fcba70caa2e7a2e2c0a9015609d22a7c54f01e62dfc3398b968b7b55b45dd45b18f26522c1db4559972e1f04aa88bba8a9f55245cd454996be4a745ad451ba56e0cfa286d54f1c31128604283db0a190c8e1ff983e86070c0c35b86b512b90c0e47b88f308a220844ae42dd869a01f216cc7630eca14ec111822d218a01f2153ca79159a1d4c47a82090872543212dc40f01e6420c98a87d30c7206546b7412f8f9e508a05ec849107a599a042cdbd010a09c405e9365025d02160428dbd088600dc47b8dfd06da5aac84f8029054e128205ec0851b7a110c01b88f72696200c05e89e91bfa0d7420d8271025e1b040ba902b0d6e10acb1383d718aa07c46288b4f18ae314c12d82d92c0104be6de80372696110c47b85af017a0b9c016853f13d20d744a086b9131628d409784a3091e2d3c28d832300164bca097cdbd088623dc05e89e9234255340f88687064502166de824d006e4d2c22188f70b5e02f4173802d153e14fc4f4835d16ee318424791a12a9a07c40ba895d1282255454c8a63010a28d43439165064609c4706408585ce1d343f38824806f093454f808516ee00dc05e802d0a7e27a46de8443269623dc17385af025e0b748d081f1060609c410b92d50fce02f40168dbd2696110c47b85af05ce14fc4aa835d06da1bcc51a90f122ca3dca181cdbd2696110c47b85af017a0b9c016853f12b209345bb835d0d7227bc1918a3485bb02f40168dbd2696110c47b85af05ce14fc01b8085025e25044f28979049a047c2618dfd06ba127c02e86b907ce0dec51a86292a6d04be1268a9f199a27a46fe844311de0d741b6841b02da1b040ba902b196210ac1de892903ca1224b2f4085806e130c4f48dfd1b7a110c1ae88f7025e0214360817520560a9c215810d09120d4416e893d19d102166de934b088623dc2d780bd05ce00b429f89e906ba25044ac895d131626744df8303005209c435c8a35010a146c191800b03e210a421784a302ad0c8e05e8dbd26960b9c22188f70b5e14fc016895d137e25644ce8941131627a41ae821d1d5a594406281570112069472e4085800a02140038b63043a360c75697c8860702f40168dbd2696110c47b85af05ce14fc4a0898b12aa04bc01b89e906ba1c3c49481e5054e1ae451a810d1b9e12248d0954d03e20314343912b02ae02148b2412f9b7a4d2c22188f70b5e02f40168a9f0a7e0d745b9808b0a3604bc181862126ca1ae4a718a3486072a7c6578ca316e636f49a5844311ee16bc05e82e7100600b429f89e91bfa0d74642912b02ea589c64a81f104b632e416cd22721c1096e173802d13d236f4756874d2ca228d44df86190c2e24fa097ca9f01162dcc28d8dbd2696110c47b85af017a0b9c01b802d0a7e0d74593903912b2255435c899d146a04bc1088b38825f2674173821d0016003c2de861e806f2a7c1268037199a2dcc5ee808b0a3619ac12d40379b7a110c09780370052) (ReplayFast.packedGroup 6 0x29245708549008200fc0558b5f0c2a00f437d864b14962a243c08b6f014a02a43b6885310b62dcc0538b670f362d4a053c92301f642b4c1288e9270d02960558b5f0c2a02a43b6803f007600f45738041014a2ddc0538b7b0df6192c5238a4b1b7a28cc5118a891c2e1df43bf8b670e7a214c5b780fb0ec6148442d8b730b7a2d8c49188bd0be215d45a945bd80ae1aac80388f70d221a4c17485a302e64b52053c0a516ee02ac5af8615007a010400e8b7311c22dbc0538f1a8abf19e4c06455996ee1e945a940ab815602945bb40ab81521db406580ab0d96357c5b98559015200fc98a93631df22d0c5a39459169d156659d865d16a502ae5b1865516a502a63b6803f00821e540558b670e6a385c5428dfb16a6193c5ab80a916be3c2c23f80e48153010401f879501562d9c70b8a8b141200f405440ab96a602ac072c65516c502ae0528b7716a61f2c5b98795007e00f4020885b0efe2a2c504864f16ae3e1c5af80a98c2a3dc2053ca8b14123dc2052c65b16a5020e1b295b681032194240850f2e3101fe651801d194901d668796751215016eabd855f1a1a35da02cc9b111d6507202bcb9700ae19745cf405781562efc03f808100b2020c02b805b0ab24504ab68bbb01ca2e0c5bf840f00ea2e9cb849595176d01d65cf8b7f0de601d4ab68bbb01ca2e0c20780a910b22eda03ad56d177603945c1840f01562efc03f808100b2020c02b805b0ab2450403a88df1a461f3c2de4075aada2eec5cf8075124e49cc5d340758ab255b45dd80e517062e8c9338b8701562e7c5c9807517161dbc9b189230f2a2e5c0528bb680eb02ac5df844d014e0efc24a85c5231a01d22e2c0ab177e11341df96a71c063a3a055d2932ada2eec00e8bb7015301fc04080590106015c02d8559228202a43d08b9681532e7c03f808100b2020c02b805b0ab2450405480ab24d916f6b658563176d15660728b832ada2eec80d80e5170655b45dd80a9014e0ef4202840f08160fe45c38b7f17262e2c24a835b09a227fc77f9345173d144649484ff118a0774288454f9072366c758453f86a220e470f8d9b230e1d92288c603003113be36c85fc87cb1b9431d853b08f60e421e7c6a71ba50a26078947c85031f3470f422b81e64dbc115947281cb03942de413188e65502072c131177e03944718ba300fe020402c808300ae016c8a0801d176e216c3d180a9015655ca100d02922362d0448d8e0482632e7c0988bb700fe020402c808300ae016c07291410f462e5c10080a580fe020402c808300ae016c8a0855101520294055885b2586252c5538ba31442032c23f85210ae9080632a8ba6826304c45c98b97173e249432e90af16fd04c613884c305022e1c09883bd07be0f1c5bf8b8b172e40a46c083e482630a045c380e504e204c4b53946b087210f42448b8f0a7e061e7618099166e37541008269300258ec190843711d6061c0104131850201fc04080590106015c02d80e5228227fc1e789af13062e1c03f808100b2020c02b805b01ca450405480a5014e25fc1448209047a091c5c583ef1ac20e3c07e80d102622dfc0798b9707cb2e6c3278b9e850301fc04080590106015c02d80e5228209c41b683d3089a5a9c4ff89af05025b2c3ce92b485030a045d9844d07a65a9c4ff89af00fe020402c808300ae016c0729141304a08244bf83cf8f522e5a140c44d07a65a9c4ff8a21135e01fc04080590106015c02d80e522820294055854f100648845cb87a912fe08243b585210aea15445cf423b924a432211bc53921ad03962de823700b2016c03f80810106015c07296cb04760824140876100b2020c02d808100ae01fcb6680a9015625fc4d689af1bf62a9c99b8bbf003a2edc092880511390a0602c808300b6020402b807f046e5b3407296cb0e6e08ec10480a90156376c3ca87c5176e049440292a71139039611d8209046e2e5c0728bbb0f820a045db81250f7614446ed897e850303945dd87c11abe03945dd83e50476082408d8b87079e0a021f2c11b170e0ef41e9935f124a2e4a140cba701520294140823d1eda214c08d8b87003a2efc7bc8b93089a5a9c4fe89fb1b7a362c8288e88879f2e9c00e8bbf135a36f41268b8f11d63de45d191bd172503965cb87bd0476082402c808300b6020402b807f046e5b3405480a501ca2edc42b92c3154e2a8c4d78d8b12fe0a1494a83bd079e08f424483b3171503965cb87bd0476082447d87bf04760ef41ed83cf07c20f945c38b8b17262dfc11882291dc2182c43e8e7710761e2c2778763071a14640724511ad524b0a11dc5bd04762efc00e8bb7046e238c5d180590106016c040805700fe5b342ac8aa31b1643d45cf423b84762e1c2e28ba7046e2e7c28887c50c3e2e5a288c237170e0164041805b0102015c03f96cd0a22153c5c985c5174e2e7c67c865916fd187e02c808300b6020402b807f2d9a428c5db45c580b2020c02d808100ae01fc11b96cd0a22153c5c980a9015601c45db8125113e2a9c7be92d925ae2eaa2a7c44d07a62bbcb5345118106020403f805b00ae200c8b79220847708dc11d8bbb0a9e0e3c1c883bd0802101c21c8b9316fe5a9c2888a01177e3d844808559176d153e11d8bbb0a9e2dfc28885c5229a187a2e2c237177e24045db8559155a25345c983df2d4e18bca3545118476)) (q (ReplayFast.packedGroup 6 0xb6c26382770ad25eea040c73d142a1d340d68703090202042ab4baf8e7a216c6c08ae3252a4adc1878baf053d360642d8f611512226c1838e949afb216c5618abb1ec2362c95b889a9adf301c9a58c389abb239c5ddc125177534ae05083f1209a38da690cb2110ca2c9268fcbd90cbe3242526ca4d17ad34260c0882e9a0f332460a83c5185d335678f8bbf85da23ca5ddd63519912ede6688ead19752ece40a88130c3d2ebea878aa4975742745fe966918652e9e32c8ca8974719546594a5394a6326a5cfd17f19352e6e3de8760972f47bc6334b9388965d4a5c7cc0b0c2a30325c5cd5d19211dd613890570ee904d66ab8d110269251e4a38784970f324464a885b0c892e0e390864f1aa92e061df896f1dfe00c25bfc77d0c3d2dee3278c7a96ef1d3430f4b73873e415cb118b6b092a010e42d8b7317de091c1e38ea9008624325b9d6f116df216c12383c71f8250eca088ae11dfe3bec2b84b6b98a6313c3278c5096cf35dc09c40fb81f632d2579c735048e40742a8940b150a37ec6bf865d17962f4c24a8e8115e52d8e5888c990276302a5afc22b16812d7639a931c96b72b844658fd296af2f0c32e8bea96a72fdc2b18bf4954319745ec49478df649723bac64510b657ca322c24712162b8477f8efb0ef63ffc3bf88cb0c8a2c446338bd1079a3a9c5508775094a03fc5564645848e15445e686452cc50c0e8e98720810733142b9917d19a6251c70c4005800a020a02bc05706052d3e02b8d088d73015c35c4b4d80ae4b523fbc057000a1fda3c3c00500ae1e1a5a3c05729a92d0e0028057251119de00280570ced2cfe02b800522052cee002903690bf001402b885e8d5b001402b86ac82cb015c0028164956b001402b8ab48a4b015c00285249673015c00291ac89eb001427a45f580ae00142fa49f7800a015c4fb4b3580ae00146904b3380ae001487e4b27800a015c8364a0b80ae00145054b17800a015ca204af380ae509a516c00500ae28b2577c0571701009e02b802692a7015c4a94ae780ae00148fd4aad800a015c66a449b80ae001424d410180ae001408040ad80ae0014056413b800a015c09d4aa9800a015c8504a9f800a015c86e436f80ae00141b7469f80ae1a7a00dc057000a006a0b7c00500ae05ba54cc0572c812a2e02b8005220d29c602b921494af015cbe24a4b80ae34aa518c00500ae5ad2513c0051e2d288e02b9014943b015c8a44a09800a015c75a49ef80ae00145134031800a015c01849e5800a015cb5149e3800a52e222bc05708ad276e0028057291d072e0028057039526ae002805714e11fe602b80050ff1260e02b80051cfd25fe0028057218125be02b8005245d25a600291aa92cb001402b91e892c3015c00292648297015c002814a92bb001402b93b688b7015c22d495b80ae0014a124959800a015c8524955800a454a4a5c00525b9250e002805715e525060028b32927f001402b8a309277001402b928e926f015c7fc493580ae2cd2488c00523ad23ee002916491bf00148c048c580ae00148a7489d800a015c892485980ae0014869482f80ae44aa087c00500ae043a3fdc005127d1f9e00289368f7b001449d477d800a24d23b5c00500ae341a3b0c00500ae25923a6c057000a2582379c00500ae250a360c00500ae256a047c00500ae023a350c057128119e602b895c80d3015c034462f80ae2562315c0571a3d187e02b89548baf4bac62b45c5849a2b7a2dec6551955156677e871e8a9319548f743b7a43a30a2193c7cb05532124bfe42858f5238f20b9c057000a2c446058bef18a63264a208c2482b3015c0028c0718ee2c245f58c4f2882308209cc057000a30446159713163a31645fa9117197903ee6098bf7175e3312072c90f17d212545f240c1aeae44f45fa40ab876e46d41d940a9a82625a495d40a5ac7a312a043c057000a27a41b18d0f20b2127c37591f9248e175c087808f018202fc4df8a351f9e10c416d91f48083328c3588c84807f00fc5f78b59192900fe32888d317da1ee4642403b80ae0014358860f102e21744798acd1b16281476e9146802303ac0ac8196800b2d4c0028b770cb62d6a002cb5316b600145b5803f0076010404386550cba2d8c59d8a830022603c5a78b3f067a02944d58eef050a0f4c1e3820916864abc5a340a596b6197459d8041000a2dac32a8b6315062d3c01f8d1101521bec5af87d316864cb45a383fb2476537484880a48153362c0438b5b0cba2cec32a8b6315062d3c76e927116de029e4748024814b2d9c020800516d6603c59f808711162dec42392e116862d0447481428023010404387950f5a1eec6dd974116ce2cfc5a78b7b05b2200c008408796b600145b58b7300e20392020cb5b0c9e2d5a01ec4c3126100460028b6b007a515c97a8b471c422d0a002c00516b5002611783fd06a21f3456782a905420024a629661064e014c09c8e3280131f3411784711a91001e70d947c800b02942ac8041007e02ac5af8615007a1bec3258a4b15121e045248ae1148e28cc6de80870012001c0028ae7014e2d8c7868b73003a2dec35586910d2602a480388f7104620840b98010815302ac5af8615007a010437d864b14922b845258a89014e2d8c7868b73003a2dec01f8781148e28cc6de8ae70b79029e02080ab16be185401e86fb0c96) (q (ReplayFast.packedGroup 6 0xf263da8c6883cf012c5f8801b193a21947e180b3184d046e0a18b40820721843b540c788163652025c01b193a012c5e9919d301e580c64f87d11946031c64d89192419031e0258bd32c061f44651980f193e31a400d8c9d156e322a025cc690cde010e08f801b193a326c02189231232249c6518ca718aa205c2b18c9f25ea515c6068c271fba11347d08e211a9a040c83d8b428087006c64e8b1511b6235c634840b07f210143ca87c918aa309c6068c9f06b6322c9a285511495006e021801b18aa249c5cf401b89862c541e48ca700362fc402580c719461f2c0f38531023630344d79363184d087e10f8c68935f4acc593890d0ae308f442993fc8a63327c29880c719461f2c025801b17e20f246538eb526c615c460645318086031c651892314b6326a0f3d3631fb9031e025801b17e2079c2988c9f0f46031c1e98c0d18d23ad410fcb7b1915079e26183c90096329c58a885310b6327c3e0982d0f1a4d8c606823d184e3f7459340c78986012c00d821f1df614c464f81e707f631a464585510efe08f47b783c9194e006c5f8833d0986010c44589310a62327c10f8efb0096079c6348c8b050a3e642a8877f048a08f446588c922224364387811f162a24345718ae51ec225344508ee52556132c26881790b5217cc606843902de187c6b080990efa03f406880c68a63012c00d8bf10792329c26187c1305a4d8c6068c271fba5c9210fc3c900362fc419e8ca7154e2b8414f8ca11ea2029a025c01b17e20f246538043162a2f4c1ef8faf1246328c19e8531193e1e8c42d821f20f62434485804b1ba226bc5008aa71b225c0c4509105103a18ac4a0404b97a6006c5f8804309863ebc2988c690096248c6518c9f10b60f2410f890d09120f7c0f387a3194e4d3c7778209047a2cdc1d98c0d11aa3ce4583421f80860f2400d8bf117a60f7c7d78923194614c464f885b0f460cf46538b1515c22b8c57289af1df63d844a690d92e0622848828d91103a187c33c899f043e391495584970e9a17cc634421f8086248c6518749043e4d3c63441e7993e216c5f887a3184e3f7412381e712932d6c486453197a614c463d866918d114c63e080431f5e248c651801b0792329c261909114321d941788209082214c44a488e9100e328250ccfaf21221f0400d8bf10086248c651833d0792329c261880312923f742088c690f762864b6d87fe9433328c6508125234e4a524a4cfaf2122006c5f880431246328c19e83c9194e0fbc6068d0b15aa2b647b0894d24fe009465188e918d2328409287bb053d16563e5811b23262b742d988ed1ee2046c8c98add04660bec17a8595096e4e0a2cac7cb1f1e16522b8c4c3162a309c7ee8247164d006e85e96d100a60f24653801b181a4bd4137401b97a6309c58a801b19150f2664580431232294a021c8d11f6e315450c8395092a010c5128c9f079201fc7b9885b1db624349c0973b18190f261e490df19450f267db8c55194e289464f8a1900862f4c1e4849510b624345708eff1df615c45f88edb2d6e3032021c043144a327a021cc69219a2fc47db8c55143212541ca8b150f52091c7b98ca7164e30344a48b410f96010c6514f738eda31545f883c711a201fc7b988e5004928666138c691916197450c4d758f5235d27dbd0af17a631a432e8c8a9f5f5fe464d4f7386c6127c0f3413f8ec2269c127411183b6044409f4f71afca1d922d9c7bf0b652df65be853b29d53db603c853b27164dfc31d4f01879a1a8c78091729e8b2ce430f4f1f9b3660da14cc01d07de04c448d81b30532551a78bceff0d451d3e77f93450e9d3c4624f8d189e1f0fbc11893009e1b248c7024f0b980a3ca46054eb5880e46fa696d029223534666968d18920b03cc7db89051d693bf642d8f289d73091c68d4eb5880652da752c0970c6d39fe050809d2e8d39de20888dc9cbb14ec6cd4e43856625fa71bd5eb181538d65ea8c8d18520414bf546e388e604cc48386e329d52d2671a87af169138d65fd879d198138ce5e687ad06a9231e0798403282d181e46391e12ff6181a2cec8532f49072e839859d0b8e19bc31581ca9c575b440298f0f25ea53f41374e1b98ce1eec64a4e199c1a1eec70bd25f18cd38368598bdc9c0719645ec4d819b0231aa6edcc670f5232426e7cc6b17e61eec6574d818f5232aa68dc0931e023b225d7cbe3180e1eec60b42f985f24faa51bc2572ef90ebe1d780ce942b01dcbd982f51a9127263e683eb28451c66bf495428b9f05bc266455781ea58a403e44c78f4e2faa1cbc0f1032d020617e80230469000e3cf82db0e7a216c04083971dba000c5498a911df62a9491543978f3e2b845718efb1ec248aa16dc73d10b649344858ae115be3bec54887790b9e41aa040c79f10b602042ab8edd00062a545488ad5154a23cc68d889880071e7c5d784c7035a1d844d386f3145e1dac42d906b2e0a000c5698ad51df637c47b08e9511a6226c1cb81f504ee093a001c8f511e6060416d85a10d0218ac00185828aaf1e7c56f8ae31b7a2a447b088f320d622642d08719009d0206263879f175e216c51b8a3b01021d344e4890b1eaa5134aac849915be09dc6de8a91067e23d416d9704898f1e7c5d7873d10b6243439284811bee5c645708adf15c616842e78efb1b7a2a447b08e9511ea5c1444d88990e32) (ReplayFast.packedGroup 6 0x30d466282470b2632f460d932d0ace31da0cec19d150643ea0cecc351682306c1ad8bff07821ebc3e28ccf0b2632f4a94811f1662318cb9b833d200a11242258573135a27644fe8aa515be60542688243033a326490f85f5151515ce3e28ccf0f2a164c65e8b311bf637f4519913b06fa232406886370c721a9c290918b10062bbc0098969009615cc05c86928f5f326446e8407186a164c46b8cf9077a1ebc667892321e231345ff8c632e6e306c1ad8cb3115623ac65348ab9d724c7468d8cc50e625e023d7c5932e6e222cba888e92e01164e64c87af18c643ec45587c11d3e333c84883bd29fe60b49b196d1183621e461a973717fe0d6c11e833d2562164c653843b11d63132455d0fb0f5e331445597371272332c74f89329273239c63b8cc521f63a7c66787a10f5e22acb9b8c3518c63264a7f8b6f2da22ffa455d0fb115656e474f90bd2b5e3ad4a7f493399a631dcb6c8cce9157331487d8c9911d6012c74f8ccf301a23a49c747afa1f622ac66287af0ae608945ff89330f9625f45418775186924ce77c94fe91571f046dd90fa8f671f0449947afab7243ec37ccf871b751bb619097ae86330494b504293927213f211cccf3007d00de88083192bc602c401b8401047224947d1823b26f64f0ca9695071ca6537c8348f66847300dc05886ef213608e420088dd0f82286211cc319047100de84d89810632578c058829308162a1ca828807290223ac012803726962b7c8b9967528ae541c3d086ec852743c461f4239a9be426c61f95050ac6541c84d829327861ebcaf18737024a205c05890f10472100437c8b8d065e2a9456f85cb231201d494a889d091228a459b8dd504c62cf43d98b790c1a4c9211cd5050ac6541c84d829327861ebcaf18737024a205c05890f10fee08e421084010df22e34b3a9295065e2a9424481ad0b962cdc6ea86f304c628bc59e91010f671414a8285cb0162100484d867f0fa6500ca4081b1101213e42c184391a7908e6a8295e3024a1cdc11c46f9aa0a02c420095e3024a226c5c68aa48afb26e43b540b18162426a1dcc80715262b4c8a840b58ef64d849f740b18f66175c477893111d6009405a967507721f4437c8901130209344ec8adf265a01d411e88530afa52d405895e28df31ecc477893107721f4405a967511d600942eb96030df2260412689d913fa38d437a8db88df30ee43d988ef12621f44b0180b511d600942eb805304de239caf182ed01624f421dcc8eb004a02d4b3a83630bae123c3d988ef12624f0c1e390f11202032ca8387d3048e3e9c7538eff13fe239c43283b8816b02d447395e2816b22ac9e185d711d60094247843d0dde280415c950726c61cf44328b1315c22b7c77d8dbd010a3ab44c094df07de2b3ca40930530021ea4142940309024364a618b11191a02d437c8aac940322ac47580250f6623bc4988b9100522602455c7b311de24c42eb88eb004a123c21e88e70fa2580c02995e31156541c5898adf1b7a02147568a0091570fe43e88e7911564452500c98129e2537a3fdc7fb1a391ece46b86ef0f66426c37a8a4b242e280440388171926537c3e088e90571280690b86f521361e542eb86ef1402009415c87c917de319c19e944e9497426c37787c5143323ac15c47b38f662806475909a8f67175c3778025087a426c15c848f0f8a1f243e0950517e632a4878820d078e3814b3a4531a5023b045f544e598d65de46554475949a1d1c69992a288d733a406886db11a2139421c81910c6a51f49be847908ea11ac4e687952ec2234c55d8d8b0a62196c6348c4f22b230e2298d4e9084a302a272cce90db62384468863526fa14ec4e687950eb6234c7588f1f157623946c58fb10cb6324c64a8c3d268e314a093c3db024d087e247931c83cf19e44e341278f66085c6cc407f90aa41acb82919111361ab4698404b824e00940258bf1003632744688b15043e01fc65384e518aa61140f38c0d042e0d741e98a0a83cf45fc64d821f194613944918e4d1e1a079a272d17f193613948a68c0c89cb087c651917f193614c4093802511a2087c03f8ca70886012c5f8801b193a130c8bf8c9b0cde379a10fc88b22fe326c272821f229a2802272c12700961392500ca1917a6049c012804b17e2006c64e8c55308a0f7c0578ca111c2280250cc88b024e45fc64d804b17e2006c64e8a8318aa61140578ca111c2329c2b184e50236327a500cca7087a08323fbc863201119be10b835b07820de455c8dfd104613d2298c071193d0f26aad86030c0a3c5400c420d902e0cf457b41e79916309c8bf8c9b00962fc400d8c9d00e20f2464f8af318d1049e474917f193614c46068127229a3152093c531181a006c64e8ca10e6e2394a9d8ca7083645fc64d804b17e22c540f38c9f00e2328c0929391067a38547e88feb154e2a9422784511efa36f45488b8d266e23cc1f7820d288a309c68481270fed14c6472801b2a763284653804b17e232741e48b711a522b542988d0b18a914c600d8c9d11ca329c0258bf122fe326c2988ca307922dc453c8d5700e2327c7b38e95184e08f41fa943e8793012c5f8801b07923272298c01b193a2394653841b00962fc458a939110ae4b64a728a791a5237ec69d8ad5154a35141988f4320460a7c8c485a108aa0ccc2e3861f136e150c15a800f0b05))))) (q (q (q (ReplayFast.packedGroup 6 0x1884012888d049a103c56f901b20ca032c18140dd91de18849e9891707f6032c47580251f2a41bc12689d915be03741d08d0f052e015206ecc2b178e205c06e964e87f7202c025429790a608f4a034225924627720b9cf43052d028ec328e9f07f6028c112804b0d6223bcc3288d711ba249c405840f02e6193c0ac43fb8146089402586b130ca23bc3ca87c10f9e0fec327892d150605621fdc04b0d6223bcc328bef02e6249c8578c25128e2e1a051d23f30ca24e43e087cf0f961e54112804b0c4224cc1aa88af07f625f4aeb80a3159a362c3ef8c67301a43923efc0a315aa3d845698efb0d62193c5f78c910fbe0cf442d848911420ecc2b48e4092734d8c71249338ca65a4a457cbd1115e2f32112c62130ca032c47587c1004a089496b893326c621e4131911d2e8a146486588531106093456f8f512b8924ce31080cb044a24663e08dc0844b619431080cb0f82357c4759865044a38c401288e7024a246456f90bd283924664778dbd049a5dfa455ca3f1486362c4a98de920f61ba43b5480b9106202c5e88bcb178e12547af480b8d62037440596d33091202e3298c528f0b012c35886211c721e1456988f3102e5a523c2c6b10c1e290c4e785e52d2a1e1437d8bd117de309410b96c68f0b00ec52a474f91d6012c358868f0df61ace474849a8d1f302c6478bef25c2314a072c6b10c1e55ec5698a430bca2b346c588ef02e604e437d803b01c91796017802b0c61014602892f1282d16de48588e9278d06966c58a05121e242c18b86910d2606942e989f689eb02e40b881548937049466a415782ae261c3b5442f8b261c72198cc011d12307a07fc735089a114c60f8be906b60f0410b8a3509e9012649291b2808f111c42c40178106007448c8047085e130c3f483310bca012436d86350c6e47c42db80168093009424789190092301c47088e318e2615c07f8c6f0e7a2c4c56f8e05240d03fe48c88e118e2009424797b717d602bc5128c6c8093011c02491211789012648c8e051232236c02380491566308a024c405077a2384471804b003a0494012848f008e23441b18d0f1d4e2b8456f8ae315ca3df477f8f61129a3b1c1cd80491cc6126c07f88ab2266202c404868f2b0a31fa347cf7d0986183c9948a072ae207e40bc8b7e89372f6c5e7932917ad012646883bd004a007447081251a1e2b8477f8ec707362b8c7b08adf146627a424783631d4e1014471804b0986011c3478a0703f2126c5ed8bcf178644cc3dd8fcd2f462024024449b804a007447081251a1e2b8477f840509865d043e09617077a009400e88e1024a343c5708eff1d8e03fc468839b11c6012c56f8363226610143478a070e8a1f9c5718f61146627a426187950f82126c4058809009226ca347c8e30096007435987c12e811796041801d29950cc63f480830662009400e92cb2e810cc621787e9004a10ec1ae848f0106011c48c893306625d0447186db0f2a012c470863511b618dc29083bd01a254941bd89d1139634a46c58a6b250e324a198c0470c4a009400e88e1024a238c02585e529ea0d747a8969115c22b7c5038a910c1e1a3c1988c828bcb238c025835d091e130c0238919003a179498e8a6b00aa022c39b8ae12fbe2f6c3a78a9c8bcb0074092836d09861e142f287c92e811e160238784926710bc3f4802506ba123c04188e1003a32e409288e3198e012c39b8c950c2a1bec9e548ab8cd2320a3f4c8e5010510be04188e5085d1ace3078c8318465844c2a98591a323212217c083004a24cc04d914d008e10bc7ca952511c6012c00e88e1024a011c11292d70d661becaf996e5093e24545708efb0fd21244a7747e9844a011c77f892d1d3a1b6c4558e5d0c691ace6058c93192a30945f78c9109223c42217c083006a24ca04dd14d0e92238c02588e1004a011c48c801d01365d0436d897d0f2a18d446d8f950c6e14841de840b01a2274cb74801d024a10bc30a86fb0d661cdc51546b38e922ea49e5849f2d0110be6498c9517de085c8b392d881371d24471804b003a238409280251232026c6428c09190631944b387ad06ba1cdc4be88db2c22102cb32875314f2362c44289148137238c02588e1008e0074307842f178a2f6c5ee809b1c660d74a66442f91c6012c307801d11c224643348c73180e31c41ae8e8d2e4d0126401802512fe01243f482b112761a5c37f86fd0d662dda024c025123210bc218843920de01247614933808e3d8a455c9192e821b6c483875b0c69011e00e839f008e2464b7988db081a5d048ce8e4d11ca00740128ddd17c622ac4708c14808f246446d840d247600748ce8e4d11ca289402348ab90ae1f749428c11180a123c92d48859a76270434583308f5f1ba418b876a8e4f095416445f5a8ae032a2b9c57303a9020e63b80831911090e43182431d4d164e700874d23b915ce36089928acf14bc3aa4319809e01a451d4083810653fa0cec73520663c1a041d0fb0b2632f40ce980f198a1cd4b0187d122fa1e5463b8c9901061c7c23f952b1509067618c819d21864d8c2c98c9918ee1f544918ba28633159c0ce90c307f64d8c3e2902912621c9c2c98bb111d20c622b3c19d12fa43ea0cecbff0b2632f461a819d198a091c2b38a83215e32cc4928ccf1c262a145448ae3110a1f4c89f8c1a8acf06745a08c6317fe) (ReplayFast.packedGroup 6 0x7f45f78b11042e282a112c303008600c447783930c264ea414786cb04490e4e021830311de1c846aa87d526c61974b6e4303a47a005402188ef11ce0c0c47480250b8a1212112c49511de1c84468804b06061854bf8839b1701005602188ef05da342c5668d8b002a48f40b9d08b0606559a00ac01500860bb46858ad31df63df4a96952f1ce23eb200ac04305da342c5698cb5002a2fdca968e86802b010c1b6817312465c2400a822482e7422c02582ed1a162b346c588ef024a4a743904043889a00c474f817304e25b4485e8fd7067604941c98043198209e4616433b8f9e135c16c404382e642f4b688e9f089a010c5ee8c312a4e0cea021c44d1d3e05cc13896d1217a3f5c1c9873d024a0db448b870f100e542413c93d115a62b545668ad915fa2f1c01289cf152a362c4a694291c8a23ac835891320f6010c2c0857f0d161a043b593ad06be1f9a1c9ca9d2abe2f6c19dcd4d1ac905ce74f844d0e1e0db419d8055004a23ac00d88e9024a1c2c1c98b2517f20f4c19e87a300b2461440e874f15be2b8c5728dbd14663d844a6817311424d0495586b70932125c350862f2d9a262c4c986fd0b8e075457089cf1df643644aa8699285205523a7d29d19250e4ea848f31159a362c1c9470b9d3e532a0e4c1c90932280a312c44d15a62b8474488f501321adc5d9433b9d3e33045fb85f5004a23a419d45f5849a48a219dc125197e201c82b8b06851f11341ad849500b600b4594932315e9016e8c1813a806300ec6288b0d01963204018828f00b60cec611870b099f1254593433b8076314402d8bed06da0cec3e58041295e3cc44748c8286774d8c14bc03b2b35016e01d805b00762c3424a8e6717010a3e01d88ef2c5a48f401d8c7f019631ec01886b50d6e3204628844d161a0db45f696651cc20f4c74090b518ca1a8430f897901322b844e7893f2709026637489d50e9900c601d8c81019631ec628844d161a0db44778e8915a62b347be8efb1b161ba44ea80990e9258b44918c650f3600c400a8bed2cca0f4c71180e5961e0402018ce8915b225345698eff00762c346118ecb00623decb698495077e5c2414792c6813300ec63f8e89159a362c64080cb18f63a7c642980d18f1016e85e8c2280b30cec7cc403b80b661948a6809901ca016c310805907de00ec64a8c53191e319c26788170f5a14ac0258e67265e1ac45698f7d1486472cb378630807703945de805901320a5c01d804b11d6193c670403b81ca23bc37d864f161231b46aa803b28ae2faa14bc099052e5a22267c0590132039431088eb0bea00944738e6305da0494be6429780b2188440b82e9009623ac2fa809901ca398c02c802511ce0a5a174cdb714d50a5e02d83ef01ca049448693d115be2e3462e40598132016c31082971c4a047c20388dd0f2a0ba406588eb2036009483783fb2d7e6194475802520de0fec072805b06da1c3c46884cf18b22fd49ba89fb1b16357402c44cfaaa6205c1b1860d087a4e5c9de93d129562b4c5668ad90e021c0c431816f1efa279c9f6894d0e9a10a49ba84cf1be6266416b821b23950fee6298c8f184a2fbc21e83c704190ba602d840711ba1e5407288ef0c42012c73386b105d21c846298c8f184a319c588901b092a205c2958bef265e1c949ed8e83078e2b4c43188610dfe232c39d873911563bfc3b087bd0c620dc605b83a285d3012c35880e50df6126c4748fbe852f03945de4193ae3e5ccc21b40998132064c02d982d1c49064e02d862101ca3d640658e2516e656fa04cc05b0c420394712982d073e032c02586b12bae026437d908d004a064c56f980283271ac46de8f430c9e061e4748c708133016c712982d01ca0e7c31080cb0096575c3588e671eb2415c6488c6717de216c19e907d004a064c5208dbd164610e404c818701a21224318890d0ada3d920c9c6210196012caeb86b11922216c83e802517de0cf40729057154a0a7c08ac8e9192503ee03d8fe281cb619402d89231c9a389206ec1930e65028e0ed81150289016e31080a301ca189414b80dd00961ac430780fb00b66194491801501ca028c1748ad31486273c52a821706e22f34433897d2b890dc62f287b50cd22cfc86342e980961ac45df8f37014d0a5e072888281bb037407d40ff8a561ed483140fb80b6028c47780fb01fe23ac5d840ff814603ec731805b30ca03fc6398c6d102e25f467b40ff80961ac407d80e5014618843128669178a2f0c673835481f7039402d80a311de515cb6f40e580b6028c47798652186248c072945717050396c32805b2186248c1cf897d014623bc3a78bb080b7619402d8927215e619402d89271d1a0394051888300aa0094475878481cb016c54380e50bb612445f140e581ba012c051862130ca03ec56980e50c1e18845038ef72a7903ee051805b30ca2a1c06e804b0c1e4cbc59182e901f601c4441862126ca5a54a9e835b140e27044cb88cf15c229e454489df248e2954a96969d1afe231478340fbb0ca188405180e580e25a7439a862481bb1884c3280710195016ec32805b12462774c32805b1246222c91f80a311de18840388d23019654b407d8b6700961cd430786b101fe23dc0ac8ad30a560dc202dd23f014623bc31093d301ba0a5c475804b00b60394566840f1b16406c1818de4852f028c91f80dd11de)) (q (ReplayFast.packedGroup 6 0x5de24e8c02b005a0e024d9c0e306fd268633f8125253a049484d956728ae4c1a4cacae31ec22b847be85312f1d23663ca88d907f2398a4c9c7372e4635143a986850b0207c49e58d39000a26ea4c3c025189515ee2c0857b16fd244e1eb91fc8e23085c8dd812706f205f457744c9926e0d84489437181760dc2077c48f129613244c3862b05ae4222043c3ed08f603bc6d7400b9bd20d8c043800b021d1a5624786950e2249c24c0caad1e3525e63dc828a92eb0d843de4953842e0c224a3c3e9076503b63ca80ec927f2ab43bc493ba39a464a49cc77f0e8204fa499c3ed237d10660738097083124b69a188d287631134593835b0761244e30c8a3491ab0fcc6d448c58bfa3c7a457c92920823c7a140c351050122ae1ad91f885bb24846cd941509f6078c16e418f895a063a441c8210c55219e1e481e31059202e474801e8fbf05ec41747d183ca13bc792945d29b240a23d6d2b90e9a29c236ac73510e62cd2330c7530c730dcc47a45a586a260fa025c04b194a4ab4645427b9dd20d941d040b58e6a462405a85a51342013a0abc43b06ba27fc4fe89cf13d20dec21493270622069c05c817102ad066e21d835d07ae2b8456f8ae5139e37c44f4894d1d220dec4698429264e133416f84cb04f605dc182819b017237b2309c9c30681178e3a087bc87fb0ff421b45998bc616621fed73305990ede1fe9422867701545f143038f4a3c6201ecc21007a5b8a0fbc1f70f9200f45e3801700e236ec80d92f51862307c1de8c01060630ac6868ad9129a391400b844d007a2f1c6188c2b1a1a2b4c4e79429159a362c7be881715fa30843d68c25127e41ec10893190ed61f9c46f85230ea10c0e0fb87c9002e00ec6118dbb25ea300401e8bc7183e406c1de82d91006342c56c894d1c8a2b346c58ad3139e11340388c3104e2309451b907b26321dac4cd83030d96504c4d8883302490c0e3a48a75300e18dc1af82d501a25ee20fbc1f71852005c91e88ef0c265b147ac801b180107de82f803d83ee300401e8c1f15060eda0fbc30316820c0c75a8c2b01e60cec0fb88d50f2a1f4480d8c31185a1cd498a86390d4e24142908e83186900f6261833b03ee235401e87cf0fa2406c6158c31184230b400a8c29156e309201ec4c3067607dc46a83030cc21f2c8488c31185a0054614803d10b650845518d8b172a012c79686d48cc32f9419d8c2b0cc230d497087df186107de18181f711b919865f2801d18562384330433b86763082330cc31185e04946eb433b86763934600919d17ca42bc60f88d7002e00543e28a690f824b846154303984600ec61a8661184107de2078be5081a307c2038c0111ae219c61a81f71016248c61885f5187d07de2078be5080e30042068c1f10ce30d41818c3125c230ac2268c27110600542fa80251156476443c8c251cfe099ca4c8f7115be200c0fb48ab91a21a9c47b8acd1b1623a45dd8aae9107103443383032e69219eba083b68f071e0c31b480b901624c2330c8ef002e198461443319d1238744334303803a30d43c28be5184e2bf499588dd11ae307c1de84071246300461497ef0d560cc45698acd139e362c50288670606085c61543038416082400e8c35183e2bf4c128c2f059e464c6a4880302da11349de8f2310d60c0a433c44d1c4615e41c088cd06be1a4c3488f2302e2174c181480b91ae1f7e610892306770cec61447858fa2580a3a7c53b21ad0f8e1f197c08e3b358c4aa471ba24e10da385c3e10f4e091c4698d13132913a622884e88b8f1adc35a980d10b62b8456f8ae31df636f44f48a331ec2444486c91cf0c3e25fc4db85430efa1a641b58d712ca2161447885c711311a56572894d0e351a2e4748cbe802b005400b466f869e52922c9c08f138d15fe6e680f10c71135e1f486050c0641340664485aa363ed21cdc35129590e4e0f286db09de4f54a2d8636851f2aec6888d8b157a4e2411f8086841f029c00d890b06da0a3c87880251a6e012c47491df1d122b644a68ad714da2b4c7be890b10a6243c24c8317089a00ecab392cf1a420e4c3a689c30396018c032816d039e3cd438e84d30be2164c2b6832f041e1f2ca42420faa320bb4a7a82170ead072e3d78975130e3a2456b8a6d159a281456989cf121e126418b844d0606002c1af815506f60de434a80e3041e072a1c9c6f710d632fa181ce89159a28144878499062e11343d78761130e255434984f5055a0d840aa428f803623bc7f9876f077a00dc01d801b014e1134147836d06062b8456f89cf1dfe36f474486a70c6e38d40688e8f24390cee32a8c248607006c0538e5720c10a3e0658bcf1846602c9b840a7803600c693b8c568037005462d80a7006223bc95290bd00aa009447588e918ba317c00d8e73044b2a2477d8ae30772559a053c031002a248c627928d218d00c600a8c5b0062307c1128be90782029c4458e9f18b219bc2298b3a814f005460f822506b623bc9528055004a23ac00d88e9014d089600a8c1f06b600c41b688ef247a317c95296d10676245c62e8807014e006c87088eb01a2593a053cc5d2392317c62d80a70df6314a053c8072ace35c479093ab15bd0056053801511ce012c11280252cda093456f8a6b192108964748014814f00540218303044a248c46d83bd11ce029c025848f049a0d7456f927114d6) (ReplayFast.packedGroup 6 0x1f2480542a591d2020c02582ed04d30fbc0588ad31dfe007c48b803d207a07241ad967684cb012c020980f003e00f43e488e904ca19ec2cc8269047a41dc48b8b971c6e0d6c68d927c84d34ff486888a51e7909964728930841f498464640418082081601d8a1880832864bed801f007a08146288495008223a46418125190a2434403827915c630247b092f51dca2fb2020c20518a223a46418b0d11d6007c01e80411812083c39b8e6713dd083e1078041181223bc1028c5111d6012c00f803d18fe3a7c63e86a9236e3a22107c01f007a0104604820518a223a4641812504f23212020c04125ea2fb2020c0411812240464287bb18c901068ad820518a2007c01e88e919062c344758c7f092a2c5c95989af252a0102105c88514f1081663c896317da23a46418c65040a2394bed8083190a428c8a68c7c840b319400f803d11d6399c4b18bed11d2320c604835b123231fc39b87b51b66412c6428945003a020a0f4c5150f79072676483a52dde314a0d8c5ed0bc21caa0d2cb6318a50536a9994e0803f23ac00f87e881b7039c0a0404997de319c85b8c94807332b46558c8d0e7a595a00fc04b0416036c01c83f5095650fc11e814d009223a47eb9057003e081401b956730a654045708adf0c2a3beca3386ab2c89007e01c83f5003e053406d820b1c2250fc4748fd7095623bc0d28269014202740d892910ac214e48ec851f0b6a3e420d8d127280610dcb1d845f137906961908435059a09a403b96052da206c40f4414d8072007c1ca814d11d2394a0a6c0db041623bc025888129c21aac359403981b6082c4778039029a538449890c32dba1964390414d8072082c06d801f072a23a4714814c82bb36f4803414d85da012c0a68ae115be3bec6de900723be13920a6c0b11216477cb3e80eb8caa47fa01cc8e911de082c06d803912625ab4477804b20ae03ac37895670d5624c486183ad029903ae6578c57195a32ac5f988071dfa323201cc20b01b6012c3e5936301d6477c6568cab0e7a2f546358c57163223bc716876f1a6e303c5f9844d007236040e48625139e3beca1490d9127d03ae02586ab0f964d8c06d8e2d01d6053656f8dbd1c6e3a2405340eb8f9638b402586f10d564d8c06d820f0b6d036e10588ef003e036c3e0974311d21ecc0a68b9110f2098c88e85390b2a2124075815d075e48020a6c8ef009624c409296a515960fe435590711d5e373c5f98c57100e3ca206dc20b0096099406d803307ea08ec4748125063632bcbc78a791b164a7464640db91d2012c105835704ca0fbc5668a051b162b4c4e78f7d003e0a943e2936328ae34dc3108395083602c4485814d181e2c646548bf318ae2f546468cad089a085c52e861514d621ac39b886d06621d5c06d87af12b21ad4284895a829b28146c58d370d56053462986150349053671b86ab089a2744198868f17ea323c65b861502991a3e10b849b91262f0a1f7d00711ea303c2268c5686371aac378849a854b0994477820b1262515c46c835700962b2c4748125132a2682132c20b11de0fbc5c8880b2add082e02588d112fa082c18d945700e2099462c835717ea32e415283ef20b6323c79483ab91d22eea152d45718b20d5c6088d0b15aa3d844748cb917ea316419e8cb7024a398c14f4265803e25f4477807128ae1f0484893631c5a23a4092887904ca098c1d5911d0a720a9431b86a707f2317c60b8bb519290fe651d83f90f76386c3478c70854b492415280eb01ee1d92152d03b054a10da07bcadd01ee10da1fcca3b07f231743478c5287f30fe440393ff176a324a51dcbf917de1a3e37d901887f32c1c785431b92fa012c00d831b217a3a7c82b83f923ca305c5f188e927fe3c2a1fcc01f07de0fe4a09980728e203d4a3e43f980f63c3a18dc01f12fa006c10588ef0096304462c8cb51e1a38b465c879506362fd41ab8efd0e410c6e6088f0d1aaa08ac5eb865d0e41082e00f897d11de012c3a488e905da1a3c00d94f504160fe491e88dd1b921e5418d817284171d24474801f00961a3c4be801b072a082c7868e292dd5082e00f897d11d21a3c00d874911de082a347c97d28ae01c451d8a3f0d1e314a51fc1250e920bb437d929d09362b8456f86a71efa36f431a88f50a4210e47f784f68d1f04943a482ed192a2fbc6498fd10d1e2a941f78b8c94771d24731435791d20bb218dcd8b054d082e6e487d51c59072e94e8adf15c636f47b08d0b22b9010e2b4864a803f23a447580431476072c041803b18f241246418bed00960d5c51f8c09003e082c18d8c85067a319440387bb2ab128fe475804b008628ec041803b2092072c1ab8c7919062fb451f8c85100e43d45708adf1efa3bec6de92d91a1635dc18d92d7229528fe51d80830076082a1abc03b18f2476c105c923218656620e5c083007629ea0a6d0191d1211341e98acd1e46362c502886b03961a4c34883310f5e05342c0820b0fcd010e51d80830076258c021923d0edd010e02180830076258c9cd83f92c5a1f241ab936300a5010e9cd80830076258c02188eb301628fa021c083007631440218f59181128fe041803b12c6314451f87cf11d61aa4791974311d259ea021c7cf2d5a0fe49b189230086014c1ab4a3f807610e422695f9181128ee4778a19802e4402500cb1d0f2e35fa4eecefb0caa))) (q (q (ReplayFast.packedGroup 6 0x23ac63d8b0d1906320463c84d911e623d498e8fff2e321adc22783670af500e647484c3003e00f424a820b031a2b8477d80412a5e130c00f803d092a082c56f88e91b7a342c11d818d15c23bec02080391d3e5634024cefb1dfe007c01e8495008223a475a8f5914b23d247d640398986007c01e849504162b7c4748dbd1a1608ec0c68ae31ec22b8477d88ef0082064c75a80511262443401c8b971db6012478c944a83273bec77f801f007a12540208c13181e3d2471b96d117c50146020801f11d23ad40c9805104de35ac01c865923de072c78c8bd88477010447488d11776546474f91df02ba0cc2105c041003e23a46b2890d059e546474f8036839732dc75a8bda831b2b7c6de803b003e00f424a804111d223cc47a8181089e0634475967b18f62c346418c7909b25c6435a8581263a0014317418d95be36f447a844f11e6060421c86a71a162a445708efb003e00f424a84c3031a072a0f5cddb17dd06363ca88d7031a23720e5c04111d2106c9e38c13182a302c57c873d2e0a5c6460385a10aa2187ca8e8780831b01042029087031a476482b8ea526a6064e07a8326831b0104474801f191e534c5eb8923174d0536323804b11d2049404182ed008205320acc8e9190a259c0928c7d18fe010464088eb009631943cd8afb0fd104e664281eb18f9010600f8041032608ec09c880302b21f041c585391ee221e40c2ce7f04cd056609c88e905da1fa209cc1390f82007c01e88e90326072c472808311d60564092804b2a660a9467c907682b3010409c87c1032608ec00f8f791c0e447c29c804b003a020c81481cb10f239fc11e86ed04ce45547b88d49114a432c2ae809f14be047413490f7030a063421b41398662082c7bc801f0476082c09c87c5032639da09cc8e90476082c00e808305e223cc5668d8b15a63df433f87c50396064c00f803d19f2610c09c831b17d230145b887b502b10c6e24a80931632303c5998bf285e319fc105801d01061f140e5823b0326007c01e8fdb0d562c646078bf306b6085c1e082f119f2315c24a8a0a85e319fc0e5820b003a020c7ed823b0d56303c0c98bf3042e007c01e835b1e5e3de462b420b91d20bc44718125039608ec0c9801f007a426c4858ae31ec2012c73189d304163b0410742f18326398c0e5808311d208ec00f803d11d6012c105831b041d09961bb8cf88417305c6638c9519724e845fd41cb91d6012c00f803d11d20104038812511ca005c11d819303961f0496b9091077a10441cf887913620fe411e8ae10d4e1ad435b89cf1dfe18dc06881a50c2a082c1ad932d1dd635cc1be8a0717d23174084874315cd082e5f18baf1e15072e47588e9008201c409280170e1e08ec0c9801f007a09943ca89d30396082c19a85db17c5072e47481930476005c03888eb009609943ca812515060e7c17881cb2e610cd6248820badd2012c1ad833512164a740fe91c119262fbc64a820b25b10cd61ad862115c22b7c7be89cf1b7a12bc47986a729ee13dc1b7852117f23d5c31e42f191d6007c474804100e2049400b870f047618844d88c05160a317462c836f15bd0996475804b003e23a40388125002e08ec0c988dd1b7610444d89731073e2b840e58f7d180a2fa4bc88c5c8477010447488e5010608ec178826506610bc640182ed0f820bc2132c67f003e00f411d819300822d048a6901d11ca01c4474812501060db420d82652cba2b8456f8ae315ca3bfc6de8f61129a3c8435386b50d6e0cd41ab83af0f8242448ec82f121a20e1c11e87670a76213447a82d5074e2c1422b43a7892a0e9c082835517860cf41d643af91d208ec8a68071003e0994b2e8ae31ec20d5c6c3801f007a08ec20d88e903260db44728083008201c48a6812504ca597456f8dbd15c63d8479086b50d6e0ebc24a8ae11efa398c257867f0d4e0cd4572894d15222d0480e83ad1dca55c44c98bf8875f317462c83af1d590cd647488e504764534038801f2cba2b7c6de80831fda007c11d8041229a01c419a8deb11d2419c1fe81bb25a218da1fec0410326007c21b86ed0c6a1e4caa59590875f2fa45828c5f2126441422b43ad913e13442f881c50e55099633f86fb04ca2b8c7b083578476453403888e9024a064c6298bef192a386c7724265803e08ec8a6807111d204944d8423b91ca020c00f819300822d0447482652faa100411d812511d6012c1ab953320ed0d5e40189450f825ff2132c8e50106007c0c988e9007a240409282a504ca0cc6475804a854b32b46578c5717e6373c403849514223b92132c04111ca020c00f890103262d0447481251c1a099440394a884cb38340ae8aa5093638642984193a5ea4afc0c941c985f221320c9c7c90326235a0d8cc0b18a64dcc5e8419391ca0104c07801f122e1f24474803d04ca01c409288eb13622b8477f819305b2014ca9c947d05f208f40e4835b18162f14c1a8e648327007c13288e9008201c409288eb13622b7c6de88e501060bb447a8439177e1a9c5708a491dfe012cc0789170f9200f431b863501a249240d286150df60a94a0081930a321e2c0d885e6854b027c04e97112f36151c11e864b03920414b3c41938f920a940508192854b01c43e488e9003e5e6c25f82572a460ff2132c8eb04ca603c472808311d2012c17683ef054a08f45668d8b0162) (ReplayFast.packedGroup 6 0x46e800811b0299041600b88ef003e0094468848f087a04145f78bf52f165bf49e88d5d1ed5041600f8025002e10f424783bd11ba1f5473188ef11a20f1c1ef833d007a2ec40a18bd717a2205c7f596fd17761bec063c8e70095029e1aa83df17f5016e2d78a9e80930fec02d804917862fd43518957272d016e5e58c590d46205c9d14049841a4dd45eb8f1713fd01065f18c051822123c1064039802e23bc00d8dc8803f007c01e88e90082016c06388e5010600dc01c8c9117de091c6ed9852807300e40538925018e01248578b56809304e402095a9027200e4053892511d242bc0248bdb179a1cf46ba4049803e00f41238049078204e41ad804111d2041432e83a51dfe2b84b3e8ece827300e40538925018e016c00f803d00920d6c02088e9191a32ac6568bf30e7a42bc635925517a9029e02d88e5010600dc0638041003e23a4092956715c23beca6582bb014e32ac75d95c2814f016c4728083007223a402080372ace2b7c6de804920722b8c7b080a70d4e1afc355804b02721964a7d840d08dd04e6472808311d2010402d8039006e559c56f8dbd00922dd409c8ae11dfe273c063801f007a0d6ca7a884716a6281c13283c10c32185cb838d73020a18bc1d2823f0f79029e02d88e5010623a401b8655203231c201cc0c700b6007c0248039008223a46298c5d18b6029c62b8083003a317c7938a8915c63b42063c159010623a4471804b0072031c62986150082316c62e805b0bae007c01e82eb0091056602d80490072010447488ef014e102cb628a8711ba538439087951d09016e0248041002e006c4938e8d11d6010400b8049003636ec3ca801f11d200f4025817319222fdc30a805b29ea0bb48258cb480b701040b99557002e012400d8dbb02b223a400f803d0f96049402d41738096010400b8049003605cc6dd879511d2007c01e818d0c2a324c5f79683033a3d9c64787cb044a32520c6c041002e012400d8dbb0f2a007c01e835b11d20634a7a8997151259247b38fac831b012c02080170092006c6dd879502b2007c01e835b11d21f2c092946d0eea36b437d873d192505ce0ac8297002d0566024801700822a0c00d40498072007c0248017007605646028c5116be00e47b1815980920104474801f007a45346058c15182636eca07879517c6091ca2680b58df60cc2024c049016a24947bb90af2dd5053632e8bca816b00e4018404980720104474804918be31744728083100e3fa2024c8e511d2012473780b5045e053205ac08311d2010401b956715be36f405a8139807623a44758c83027231ea05ac083006e533c47481250082007c01e805ba8da296482b864480a3080c1774049808223a4aaa4039807201241024039809231e401c88ef003a005c0288c7c8073012402080390e9258b44748039010601240208c8300b623acb3d9049279248f4354405b809223a402080390986007ca29803b0fd1014602480390e9219340ac40498072130c02088e9003e02d4a378173016a01443c2805b003a020c01b88e900721d24176804900823e4c261801f007a1e6c24a81b117120a9a05ac05b11d200e40288049003e00f405a8785031a1e6c2a8849509023fc4656418d816a05ce028878500b6385a05ac8e900721d24020801f2d7a01242a880390f36016c47480411f261d24261801f007a4ee424a8e5b09022b8477d964880b7014400e8083009200e43a484c3008223a400f803d0036248c91e8e5f2dee1254a378551090230547268a2a80a3012401c8749008223a4092805100b623940b987210ab2355202dc05b007223a4092804915961e5c05a8c8d18ce3b04551801f00721d2447480510c8e04942618d8b136102d601c80490e9223a4028864715961e5c02d804b024a18840208f93003e00f44728083016a0a9c6ab84e504b6152205ac6150f2e1d2426183ef15a62b545668f7d1df627745038f61152a2e645028d7f1aa63e048888fff06b64d842e480b500fe305204ac57d0569016e01c874911d20252028c8e9024a012401c801f007a016c028409591ca55a202dca1f002d01460208039169223a400f85f9009200e447285630105012602080511956541c01c88e9197e01246608805024a324400f803d092a559c32c80af15c62f645fb8f612c0631bc3ca8ec080a300e44748041197e012466088051f261d24261801f007a005c472801b090e372424a8d8b015e2fdc15387951b2501260208c9100721d2426188e9003e007404180490036248c91e8c131c9a2a84b5e404991d2010465f8039003a020c4068c91003e00f4a838cab092a0254b7e8659009611345ec87d3182500e63f4801f007a1254261820b15c22b7c4e78eff1df636f401c818d009201441ad8e89077e35cc353805a80a323a4176801f007a12540208c1318164ffc74f8c0f1c6e5b445f1968b1a963492024c4c3003e00f424a820b15c200e40c688e905da3ad4020805304de014409290570091014600f88e900720bb4020818d1d6a014c1378e9f1c2e130c00f803d092a082c5708efb008200e40c688e905da3a7c20f8eb500a2380c64840519df6010474f801f11d2107c75a81930caa5a0c02841939df61ea424d841e831b23a4176803b1906201c6428e9f14f500e6261801f007a12541058adf1b7a2b8477d803b008223a40c6823b0072)) (q (ReplayFast.packedGroup 6 0xf42a4953f215e020c492849f121e2b7c0428c0700b62d044638d54802b0054629927500710056075803d0272007c012843b007200544ff8ad315c23a4c76992710e2a23dc090804a802b005403880b10106238c84d4071824a03ac01e8139077e01c400f8f951dfe009437580fd0876273c1bd80d1014e005482c8abf15ca103c4a68e93038a0502092c139024a03ac01e83bf003e009421d89cf09163bfc0388f9506f60dc44e88039002a050c69a8adf15ca25345c9814d0cca188451386170e7242c20a6c0eb007a04e41df801f004a00e421d8d3515ca253474981c5139e3bfc0388f950dd603f41bd80d1014e103c0a04125824a425c01c412581d600f400f8025024a416457080eb007a04e41df8071003e3e5477f8ec9047a273c0ac80250876122c053801520b22afc572814d129a2c2a0acc0eb007a00e409c83bf003e009421d848b014e01c47ca86f51a6a2b845728f03139e253411e84cb065e15240a6c7cf003e009420782a104123e2209cc071181642fc01c40eb80e200e4876813900e200e400f802501d6317c1aa960d192a050e24790f881d7007c012835d0286029ca2b813900720054075919d2c065b443ca893111c6012c84c825f15c22b8c7be8efb1ec228040a6865519c22d74636414d90b6314c6338b8b191e5a4447c919102a2053c55a40eb807203ac00f802500722f346278c6719c2438a0a1c0a728ae01c460980a70286515c00f80250072316c6488bd92cda438a0a1c039301e56ea09cc01d0106029c3c2813900e200e400a801f004a00dc71b80411f9504e600a876e814f005400d807180e204e400a911b2052029c12d4139823600e2092c039002a02c484c812191c6020a08dc0eb172d041639a8c6c814f4674482931480e30054880405b828613c2020c08515bd00e600a8c8d20ea00545ea8039301e00540208bd50072007462b801f004a123c35e956315c23becb6884e4809327fc570817909a237a43748572807300548808041002a2f541008038808300545ea8083007631f402480410035012600a905d17a9010600a8d2c8073005400dc01f2589005600b803b003600e400a8c0925ea005c01d88ef247a3d64b1640158072005c01d801b161a314400a8041301e2f3a020c017003e009412689fd13b21f2421e848f023e0f5426584cd065e01040fb80531dbd01061ea86eb024204ea01cc0170076006c00f802518a22fb401c8c09049a27f493f8c8500e2005201cc01b002e00ec5f68b0d18a2007c0128c7900720f1c1ef803d179e4d8c8618795124632149df8c830082032c640804b2092399c09c4041802e00ec00d90c31246321400f802518a210f4247982d11ce31fc824935c8073005c01d801b18f22fb46288039007a566400b803b18f2007c012843d091e4d8c861879512463214106833d277e31fc2658c83305a239c4fd8c81149e012a01cc01b002e00ec00f802518a210f424780391c9a248c642820d15a231fcc168c8080730d8c1ca8c7918a210f42478b0d2c722f3c4ec8eff1b7a27a44ff8ae1269a374c89b8de91f8e016a00dc01f004a005c01c80711d3e248c91e88d711b61e541de801b1e1a101c837804113b23bfc6fd8dbd13fe2b847e58de90dde0ae402581fd2aae1bec37f8a170e6a2fbc6298b1118ce2f4475e843d153d010600f8025007a0d8c96486eb2352591a00dc0391246236c00b8071003648f400f802517c6304c6028041269a2b4c77f8fa716a25baa020c01f004a005c01c8071003630146098923180e3a7cb07923d17c6236c1de88d7100613cc6058b8f070a19745aa4039803e010402480a7007242f4b68803d20de245c082403980820124053801f0072515c80d980f007a41bc1de8105802e007c71888ef004a314c5888c0b17a206941268a0902423d02053c01711de4bd47ac87208093005c477804100923d6497a8d550cba08acb8340498082005c00f8025009200e4a2b901b301e00f48378f95077a029c473908a8093010400b801f004a42f4b68803d20de3e5448b8049014f012c5358ae115be3bfc1268d271789012685e803d2da21f3c00b88ef08fe14ec02988e7024a3a9c11e81c905b1010600b801f004a010402480a700aa0414889833b175e4efc60a88e7067a2be400f8025002e10f4247804b171e1bec5358ae5129a132c1de909123ca046c6094105814e0124020814d020a361a0a6ceb516ad041675a801f004a005c21e848f067a041471687950f823e1c02586fb0c2a29ac572894d09960f7c5788bd90273216c08dc5c720f9041600f8025002e10f42478749007a45844ff89fb1dfe362c75b917314d6031c0e540a7814e007c8898bef003e009400b80490bea302a053c01f004a005c024843d091e010475a80a71c5a2fbc64a8bd10f820cf41ef8c910996216c14e40a7992a2fbc00f8025007a5b6c0208017009210f4468916115a227ec6488d8b0f823d443ff8bba8093313c0208c53003e00948008eb50299010600b801f004a01046298c4f0236563a020d4cb014e007c0128017091e10f4020804b00922fbc1068c8e809310f424786fb14d64ef45728817129a5cf2020c01f004a005c05394cb087a123c47790e101a2239c176884726f213cca6e80411c5a101c024803c814f04140538c5e820b0ef446e87d5003e00940828c53189e) (q (ReplayFast.packedGroup 6 0x2d2a28ec89b0b52228228dc2230e4d11be182846e868b146c1a2400186be0002089c4ab0225000e40380028a2b19fc38644f38cfe23b2010c67f0041012eac3804a82bf057c02544f18da6012a272c6d70095056e0ad804a82c3058402544df8b1e012a26cc709009512fe383804a896b1b44025449b8d9e012a248c6cd0095122e365804a890f162c025447f91c6012a237c2d70d59009e24a8b8080030004013439d9aae0e72222c3c51155090e25282428047008c7b84435a5b61492089c3f302250036358800c808f111402340d39252034a0dac0790369107e03c8eec88330fcc2994417aed6056220ad3af0325104e3e6979c882324849f3440f805a2a62206d04d11a9102e1ff87d0880f00b435c44058f861ff2173c7c319b104b6173812c880320ccbe543fdaf5a050a1fdd76502b10fe6925814c87eb579c08243efa45a04e21efcb1f02350f069858158877f338c0c943af99de04e21d6ccf5025d0e9e08681f6873f21f4822438ba0420f5c85443878d4a012a1c2c66d181d0dde60d815907ae318a1acd5ed031a046c0d881051ff64cec6a24357831a072c08d8f9d02990d563cf877a8083010482c40138026483a1a4c01308310cee0098d06866b004cbc4432780262eaa18dc01329d90bc60098bb6814b004c05242ef80262d3a175c01324c505ae009816a85b3004c67542c780265da215dc01326f90ae60098674856b004cbe742a780265e7a152c0132ecd0a7600997588533004c2ff429780265782149c0132a2909be009964c8193004c0644269802633b2133c01309bd099600994a684bf004c921425b80263bca126c0132c8508ee0098f12844b004caae420f80263a8a106c0132891082e009938c840b004c911405d80260172101c0131f350806009907883fb004c20b41f780262ff20e5c013196107260098b2c8367004c63041b1802633220d2c0130825067600984148327004c619418d802633320b9c0131255059e009892e82b3004c668414d802631d20a1c013192d04e60098c86825f004c60c412580262f7a090c0130fb1046e0098cc2820b004c65d40eb80261f6a065c0130fad02c60098cda814f0a8c20480528137004c6724083802633446268cbd2f262ffa038c51d0f15016e17683ee807b004c6688cc919760324766403ba9ea58fc55e8a910fe62fe465b91bb182900e60098cd119923cfc65d403780265244664401f847a0b2200ec2c7096a0d2200dc013165a312c6648153029e15ea00bc01318b6317c60f8c61254a37dca2a8cdf2c36231c0b340158e2e004e0098017003e006c02d811b002a004c00b914d191a007c00d805b00722f5200dc01b002a00746488013229a16f200dc01d002a004c8a680371b62006a01bc01d0cba006a012c4730dca4ba200dc01d002a004c8a6801b17aa19545e8401b804a09c43b6801b002e004c00a8cf91d6a1f52012c76d002a004c0128a6f006d00963b68025003600540098017229a007401d891b0caa2f5475a94e0807700546ff8012804b1db401c811f004a00de00d8013002a2fbc39087cf1c55009600d80150026453400e801f004a23846da81b3006e1e54197803d192a323424f85fb2be100e632e801c806f0054009914d053236d200dc0151eee004a00bd101002a4534009c013002a005c3e494572e2e36ec01e80370105005e009801f004a4eec00f9113002a005c1de9369003500d61498500802f007c00b888d17c5005e00b8e63002a007c01c803b11c62384a9f809b006a046c107403b8072007c012808316d24b14605801d0076005201cc0171822007c44640178026005496b80171236020c01b87b3007900de01b801d003e009482c8adf010a50346054017944a004e00a801f004a00e454380131d3e43c2009c039002a249446b8015002e00e40658a87003e009400986cb21e1004e00b80cb002a00e449290af11c618dc31a80132582239c8128bc08073005c47380170072032c00a86f91cfa36ea01cc0170072238c041801f004a303c01b824d15be559a01cc01711c6020c00f80250e1e00e4ab385c52aa900e600b88e301061c3c01b4017802e012c00e801f004a00e401e8071010648dc8bd4071802e0054a9f811a8073005c00e8015006a568c32a8015003e1c84b6295bc802f012c00e801500e2005c025803900e3005400f80251236249c4928083181e32ac6468caf010a2b7cc064017802e302c01dca8306b1005e00f8025002e02144ec835d002a42bc4be88db007a0ef4205849f259251b201cc01d002a3234857865d17a9007600a801f004a00e4632803b0106005c00e88e318e6012cc2b8da700e2301c0538c6f10b643c486a98290209029e00f802500e200e4632803b002e020c00a971721e101c600a803918ca00ec53780828073319c00a801f004a00e4635801712fa249c541914d007a236c5e68f95180e127c1de8085263d00e600a803907ea1bd4387801f004a01c4471953f219e35e402582990c2a301c1ae80a71ae231ba053c01f004a301c1ae801511c6012c30a801d18e6246cb8b935f17d636cc6364071807201c4a2b80710a92005400f8025215e016c7254071802a007c01280710a9242bc49280551aaa3ad4603407198de020c00a803907ea007c0128a8718e635540978c0710b6021456f8ece80731bd400a801f004a) (ReplayFast.packedGroup 6 0xa6433a812f0b7a10e42288bb3130a19fc56f8a3328ce1a4c34887e5146a030c0aa81990ca60064092832107da04dc1c6467f862e19da2dec6fb16da16f447b46758df611347448b6d0b7b16f456646338e4622fa312c6a7083204440c2880309161b6c14e81590286189415d893301922db2312c8530026120e7a395912f6110660c2819102721064a09834f022218cc0c88139030a106436d829d029a044436e86d90e3204bc0d881591026504c1a782d5091624a40e48803091212ac82689870c4a29f4241808508860d7408d87950f9a2a140f7873d0b1e07dc3bc90d92986281c37f861d155910660c2841912522a3c15d4665892212d403e464780a6413c03e4625830a180c494880310f6121445e87bf053917b620582ba8a8f008cac882fb19fe08ca20cc1850222200c20c829d05d6189409288e5130e11fc0828929028618542f6904d0a8e14540fb81dd037e377c1da812f077a0d74a98821713960de478484391d6204e22f6c12511ca261c49486032c1617b41a8848503ee60e4483812f087254c410b83d923cd18960f283f308222312258c64f0271106620c87cd205218940c281110962191a312c14d030a24a408888030286193c09c86250032180c2f681f3282619664eb82ba8c4b0aec1f980a28833044440181851252189482684190032191e1a58633927a0aea312c6030bda22f220cc09f013a106415d428192520a02194c34b0652230a192c34b064a230a311c18f09f917fe49485e789b24f7a2eec603097e1cba27fc139032306440a64483885a061449482ed03620724401885300261efc57f88bf117a06641a7860512ca01f40b68bb288cb1f34494835103ba387ca52432b89121a7215fc64f029908ee1e1812483df27ac570842b085205440a787e30562187c48a86fd0e9904460a68111034304e40c8c64f028504460c288030bce06840c881110f7e464c2e393d90452025ca3941118322068408885e7030a200c0f780a5047608c4114941323b23a9211dce3f04761194233908083df064440185e70222068408d81b3029a064c71f81f7078e1ea4123811b032606c413780131a5d06460d88803030a064c2f38111034206440ac81b3025e032419a819306b620543a481c910061254267813b141625bc10481ef1dfe464c08d8a031a4a05dc10e899d14ad06460d986db1d62239431a92970a76547c0c8847b0826495c6a4812f03ee046c3ca8ba4834304440d98193030a06c4216818d02b21b6c137929515c23bfc0d088e5262a261c0928eb7028506862f38111085a05640c281b1031a09bc94a8ae1139e064c0d98eff15ca253456f8a3313d23bec3a4814d039204bc19a835b265a3a6c94b80d111ca11fc0b5898708764c9c93f842903460e040d080bf056626044d141118bce06144018111085a0564151c6db28f63c7a088c5e7030a044403c807b28f9044640185e702220614151876905f64b9c24142a39e8e06c408d873d125205340c982a3024a102c1cd87690ec604bc0fb82090f2a050c2a891391ab10a8e0a1819d8cba0532088c5e7030a200c2ff853b0222046c494814d032606c4009832b054607dc3d482471ece2a3454489df15c61d942ee862500fa0c0415f86332b8204bc193835b1a4a122427f84fb03ca067215fc9290c4607740f28125079a4e244c382bf079200644548645ac161ca2312c1e30dba188e27f872d091236722eec929069e22eca0996ff21010a8e494839b0f9a0d446a3805325f60ca4151432b8a7624a43af85dd06a2351c20992fb0656405a2eec75f0412046c29d85391252064c0d881f70f52091c7b38a8d136a177445f92fb065613fc27d81e303ca5ff40ce45dd865e0d3c141807d077a03a419341118a7614e449487bf23262bfc0ee85dd0dba504c31984132ffa0d3cbb890290a0604440ce45dd95fe077404e89290e5a1ccc8d188ad06a217748aa878e8bff06142f38193100617fc29d854f02b251740979443130e021456f89290362122c31b92e72326046c27086ef0c462a3c301924915b60e1a2ffc53b0a9e0564a2e812f2886261c0428adf032641642fcc6fb0285179e0c9818510060a74175848d1d62239423f8987014a127c2f3839308e6049409783c30beb4c840a145e788fe3ac447286db123a18dc06885e701e606d60da847a8bcf261c21c812f066a158429245e1871a0e4411781fc8bb70974bcd40a786a2029cafa45d78f9a3e7a2e4c2850299025618780948b8f14e43b143e58f8640d211bcffd039506160e5814d0caa050a043c8c701e61d3c11b90d707ca021c114875f030a43422e2c3e9211e51ec38c45bd940a1f822dbd16b032516d648f93c08b5329e48b1814c8b330f6409245958f3605322c7c91527962b7c30d89e90856390c214458b814a4f322bec11b00261c7c0a645618c2a050a134c12f04d2081482281f68abb0aec49995c88ab35e843f7448d836206344028104885b06c4403818c838f0bb49a641a1891a0544216842b0996133416b82b3119a0dac0e381a10af61a622a4c73d034621a2237cf1b1f1a2a1477d8dfb14662a4455387530fe235140b491911136160469881f108dd151e1f8835126064d6428045338c1e43cc59143c799e2064c1e381f68a63050c0c9898705d61854c0d41418812140c0c881408a4b0d74aef451f84c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e1c12c815b047a1bbca26434981a643ac5dd833b1b9a056419a83bf025e0f0c09281e506b606344018327077a1f0c1a9807b069a5e1c12c823d04ae24343928ae115be1a9c77f8dbd0752408c22a915f077e04bc0e483ef0d860d240a14353a1d60cec6e6815901a60cd41df812f078604940f2818d00fa5b2430085bf0c6a0fbc16e872a869318341ad8109073224345708adf236236f493c877d16ea187a16ec6ef097e1ac480c428783960cd41df812f01a60c9c1de807900ee0a1c426829902b10a6e37d86150aa2157a14cc8e9018e261c24f808515be0a565358142850f028404f918f05b9089e2a8814282c323a44c3415b83ca046c0a687a110b624342a2872481a7200c1df8327066a0ef41a887cd1072212441d882902b6058409781cb0786034c0924161864e0cd41a883bf077a4fcc1e280d3181d056e19d8327066a0d441df815b077a04bc0ac835b078604940ef822702c20966244849f09f2510c4c341618e1e0c6c0a1890f2dfa2b7c21c84431b7a19344c388f3027205843538396844f1bc4a9987eb028507be40e862a83af117c230947c83771a241bf41b99252366c23b84631bf23eac302956109b6605c45741b78ada46220dac3f90cb60ff20adc66d07f104664908fb50e6504463d1879f03ed030e0a183dd17a101460ac8cc5199e0ddc6f74045900606140888045091a10b40ac819100a204e2043d29d0f4257da028c6db031a239423f89870186050c37d815b013e028402881f70c6a4a5c8ec853b1e3e06ccc08924f025e021c04b81190975056e0ad81f70db6063431a929723b214ecac88f1f0366493c097809704c63b5c44380972db62d8415e947c818723944c3847f177606c436d811b0e7a18d429d8f1f0366123c061415b99fe1f0cac8876280a31f0c2ed4045808a06c40c284190b7a014407b811b0366004c0da81f7036e261c0a1873d029a056c14241b78286046c39e8f5115c23bec2e441b5900605640d981b5130e1f340a181591f3e38fc06481b70b8e04e46f18330836f050c1988de302c604e20dac7cd1ea22b7c0428ec5025d058e7ba82ba82b72a2457180fba53a0cc207bc1b102361cf4009847f09fe06cc4728987091e046c061c14d02861bec48a8ae11df638f415d8795139901464018185022210642de8045053a0144061812f0c06004c48e8907087206c40828811101e046c39e81b30392239423f8987091e0d742c786ef0e51030e48e890711ca11ecc0880c3019603ea061c60307d60ecc3228603052a229a028c8030b7a0a740c2891d120e0444022841900a2006444480c308f611e430288c3117a0d4c14d82951b2e06f41d940c3820a011408d829d029a1e6c00981b10e7a04bc472898708fe4b340a14051808a04440c2829d0026200c2de891d120e041408d84190362014415a80c301ee096448e847b07d6181426d83b281ef05342ca88e5025e04e439e898706ba5be40a140c3923a041408d81b303ee032c07d846d08f6261c357812e80a3061414e8419036623944c3848f100611fc2de891d120e10e40a1861503de053498a804b8cba0492022c1b5053a14f40288227045a1efc9ec80771006061408884190a8e027c0ac85bd1e8e2b6c0228139009611f426c404b9006061408884190b7a06d414e87bf0a7a151c028807727b208b411381b302b2027c7a38adb008a07dc0978205041206c4061898709e6123c6ad8387139605244f39326808b027c2e3804501ee012c0678387069213cc14c83b48097012c0b184f281ef13640dd828701ee13ca028c53d100606140888419036a0a743df8547013a01441c185bd09063d1c0ad867b00fa06dc0eb8ed50c49056e4018185022210640da829d0f7e14f42a3809f036605641c1809d00a2120c7a38adb0b7a06c40db8ed5018613cc26c838702b660c402540c38272027c19886b10186050a0dbc09f15b61e240dc84b7036e10da0dcc4f309b20e1c0ad93a503720eea312c5c70021120e3df8547013e120a2a3c87d208a4f3c00c86032c0e230229ec1b52e720a720dbc1b7077514de04296b888fb11f40a14383836a0a744019193100606140888419036a0a742de838288fb1ac431243839e8e0bec3df847d013e2b6c1c185370a3201f467f87910312378497f84f309b20e1a1c1c2fb1e8e11f417b87bf013e5f9c29e80452b062ac414c8383076911f63df887d208a5ec49e795910ab63e2a17bc7bf0cf6171c8c982fb25ce01f4bf390d11cfe442412e8353003221f430188c0836b16f420c8185100624744838191027211f40da8185100611fc08884190b7a247448382f711ca050c30a81b3130e123c21c81ef0f7e495c2a38f4683df04bc1ae81b103920414175880f102207ba23ec1851006064409c847f083216f448e890711ca050c30a81b3130e123c0d8843903924a5c07980f12a3e04bc23e925706ba0b5408282eb101e07be50381ee85ef0284301887b118622f417b87c706a516f60c285bd0d1f1b6c27f467591ca261a2dec1850b7a180c20c811110060a7433a80a110f61efcbd288c1142a0d4a33ac1850222106414e80130ce919fe1f692588ceb056427f86a70366122c0a1929d15be36f474482bb126604ba312c1b1027210640d98111018605621b4c36913c516f631284fe86430afc09c40c38c1a072437d908d130e) (ReplayFast.packedGroup 6 0x6c2150c2a1036a17e2150c1b5077e04bc0ac8df505330cc44c3425984b2056213ec22304ae0b22132c8e9008909666fa816084770d3422f82c52c95077e0468704830b06d40c2410390c6040a0ecd35b2062040c48541c18caa05320ddc921295a241c1a68fb4836f3f7c56685f1023b362c6e1872a81ab18d4a608f1e81431d443ac873b05ca103a021c09b066a0c9c0698043077a02841a8983f25da24a416e869d03ca17f4459873300fa070430188b102823824150811d2859034e1df93f3047604ba036cdfb00d903165708adf1efa01b66de86390eb1010e19a81b509860c9c13883bf01420fd4097814300860b1c0a6818d10060ef406a81a7018a3f245718f61036e2eec41a806d03be034c451832f0a06248404d41b7866a0c9c1df80a107ea06d40c682c7098609c409780431006034c44c41a78be62184795861081ab200c431935b15be2b8c5488f611d82226c0e5832f060a24846a294ad00da06c2062c335036a130c1938271077e02841fa812f0286010c163835b031a072408f88030e9a1dac4b989c301a6031406a860d0c2e18643f382110ea629e45408dfb1b16367c55288a3068a0b84031953706fd03564cb8a071a523d845708753114608641a240c585d620d441b81df018a026a069c335036a05340c683270bf6034c0e54043858e05341ad818d0392200c0ac88470ac605b40d38d8b1a2229147e4861126b61d343b0876b1386269c06a83730422086447a8251068a2b4c56a8fe11ec2228c0218a070c2e186417740439192237c08483a91212010a06ac18d0c221d344e1876b02b20b1c0a681c9100603546b4875908a611546fd83450c562a942fb88a281ab1d345308159058e05344018521056a0a9c294852301aa018c0db86550d8d03563a681c90c3e115447a8ad31efa273c3a9837f0e7607243a682ef01aa187a0dbc80302b223cc56989cf05aa114c42881ba834f29e45668aa3143623cc47a837308aa1d648e585291a1218ac7fb8ebf138a05ce431833e82db05640c681c902da1ad435b817314f22b345518a1b11ea0dcc3ac81b710c6288c2b688a282e71bec30a8d8b148a29ac7e4861126360e643a6864b0c3e159422982191ad105b60ac956502c104660f28119108d056e6fd8dbd0cc1046649082dd109616ec08c40d383ca248416e80c59f6a248408c841f0b7601f2050c3f901a60fbc1df80c5078a4fcc050815b1091036e272863681430c9c1df80c5078a05b419d80d307de4fcc0508335077a5eac1c281e501b6211442186090231036e0f28c1b2a72000c60987c328fa0d3417f97872daa13e412b85391c1206f406d416d81a60fbc1df80c5078a4fcc87583f902b719b40ad8c0e81a7034c062c0a10e920efc1938335077a04bc1ad83c3024a05cc1a88839109220ec414815903be096419d816d024a0724401827103b2063c4c3808508864d2c7f2826115be5bf456981a7055e0acc158890d1bd2273c3a6876b0fda25cc4cc8a07043a244406289b283b3077c1a8880309f21a7421c818986365bf20b9c3bf025e0f0c09280a110060c9c19a83bd031a0d240c4817304fa07640ef801921d60d1c19d8265159a362c14c426582b223d41328439031e13ea13ec349031205cc0ac812f0142200c19a83bd04fa2b7c6de808511ea261c21c862284fb0d240c48173039605640c683bf025e0d6c0508335077a40c413e84fd0386127c4c3846121d60cec14cc31b1db909f64018489031e4a54487890d1bd2261c0d886f110c61b043b5844326963f9413090eb131626e4569827d02da273c8cd837e83870c6c4874189869205640c683bf025e0f0c09280a110060c9c19a83bd03ca062400c834705322b7c1c184f90912070a1c1c3bd066a200c097834902b20efc1e1812503ca02840c48019064e0d1c14c8adf031a0e0c4c3849f03850e0e1a4880302b24bb41de8335025e0efc1e1812503ca02840c48019064e0d1c14c8adf031a1184a2190eb0b760ecc19d42999b7a021447a8987087212b427c41c3921a214c42d9755023506261df812f0786049419a81e5069205640c6835b0142200c193827103320e0c14c843911ea2b4c5668eff1b160ed441890eb288606244c3849f04c2243c95c91691bd21bbc3b081c3134e03f458d83a8876b0d244018159053210e447a8acd1b160bfc97683bf025e0f0c092833503ca063419d884d1dba16ec82a4299866a0c9c1df80a1025e0f0c092818d069205641c181e510060ef4b02829921d601f419d96c90b7616fc1d98adf1b7a0994198932f0c6a04e21d9d0551db90a661df812f0692056414c9538870706641ad88030912063c4c3808508864d2c7f2826115be5bf456992951bd24ae44e781b10d821dac875898b137205b413e814306fe1bec8cd4349877e04bc1e1812501420c9c19a83bd1b9a210c23b809b12421b84a568347003218249f242dd869a0bfca5640a181420a1e387809a81430efc05083c51dce0fe20adc0772ccd034e33383f88143034c1df8327066a0ef40c6812f03960f0c09281e5050e3734875815906762eec1a4815b07de0b74050807d2d92180439540a18142027c401807b069a0bfc12c84f90e4a13041a9c6b10661056e08d90eb177637340ac81e5031a200c0a687a128fa17041a6815b0eb6096453b863482b7046c0f2807b069a)) (q (ReplayFast.packedGroup 6 0x3c43af853b041a51f410382bd026e12f40ed84dc838b1b6c15086350a42239423f88e1038a2b8419741c5858e3df46f8820f11a6196cbba4117868e29ac6fb8c9082130f5c929401b8576047c15080430db6006c470891d11ca11fc7ca906f022e07240d98193029a04bc0d88987028610ec3878a6b0df62b8456f8ae315ca5fc477f89e9129a04247649327085213340d1814f02de0acc15781c50af621ac2a6928b0bb1045e00d88e520de0aec15088e51f2a238402186db022e20e48ec8eb10c6a10e47d992970f0603443ca95e50f7e109447f8be3182630542ea8c00822f0a844728f9508fe238436d81170c6e23941508f95123a010c06880f11bf23ac421c8f97084a0dec3ca89cb117e362cb154117822e29ca00dc2a106e606cc1378043032604bc470835b031a07240d8804517764a547538ae115be2b944e78a91129a0b7c472847f130e44cc21d9691011607440d1801b02a641ac3fd437391c20aec36d83750542010c3c1879506e50dd61508043058e0dce4698abb1b160c1423f434d812a35121a4c48f18810d1e5358c94860f391c3ac4305860e0c14629433b919a1a5a197c32f06750cfe34d82ba8677317462990f518bd0cbe1978c93192a4d1c61e432f8df629ac93895fb21ea3122193d31505750c1e37d965c860b324c6128c95092a4a5217cd0f502850b761638ef4858b1ed40a641c18382072a12ac25501550a8604d8289a21e0aea143c3c719e606ca12cc0130e3e046a0f6c1e509dd07a613180aa83731bc47aa41b78326162c4c340ff81fe05320dac76925320e4206ec11b036a037436d939881bb24749ea81b7037237e441f847703c607a409788e5014a135c1f480dc83d30d7433a41b9b07216d4097835d130d06de0a688650e7a06e441c847f1e3e0a040fb87a9036d06e60a681050f36219439e847f036f21040a141b5829a247439e81b51b360e6c0fb83930272079443287a9036e241c3998839116a180c082941b26da16dc09741b7872604e40f2849b0822183c1f983ff03263c1409741b583ca1b7c2fe4191858e234a0c2c65b187105b63508a6282d703d486d87c31ea614ec29c807d012e095c17c40dd80fa03741c640d393d244cc35a861d0d0e18bc3de82b30861013635890ba8087026c0b581b502860534021848b0c9e0fba021c1b5066a01341de832701a616940f2816b0d3a06e40ac812f02da510c4c38085150a010c0a6892902860614abc8d4702360fd438f818f818e004a0c2c1b5066a01341de832701a616940f2816b0d3a06e40ac812f02da510c4c3808515be12244948853117224520b6c929092253242ee818e82d70c9c19a804d036a034c1de816b02b2026c0f281510b4905ae0da816b130e0cd419380d3009a0ef40a1814d0136193c0f285a5027213bca21416b836a050c1df812f02b71bec020415183721a7208ed7d90791031604293e2809b06d40c6804301a60c9c19a804d018a0a1c0e581e5124206ec7d58d9b08fe05b41f788e10676011408e94c11e95031602681b5031a0cd40628921039619d40da814d0bf6046c42d87a102b60efa062c1b5023601340a683bf025e0d6c069833502a210e46cd8463130e03140f28fab02d604e40b6d4c10c6905ae0c6811b029a1e840a185510c1a4e7410040c58b36063442d87a10392072c2fd916915c22b7c5718efb13d23d847e782e3018a11fa0a8c1b5031a046c42d814d0f42013402180d3077e0c9c19a81bb039617ec0a8898702b73f14470804482a32394026411d836a05341df812f06b60fd41528d4e818b1e840a8814f02a618ac317885f1ffe1ef439f854b0ef101360da818d077e04bc02180d3064e0cd40c2804d10a62eec42d811b02d603141fa8271029a05640c688170986050c0b680c6818b1f0c062880111d210141f292e5059503163b195cb00da0f94a09404d830a06d40a6818d04b21a9c02687a1058e046c19380d3008601b41f781b5032101b631b83e50511013612c86a701a60cd40c281e5036a05640a6818d025e01b4026845316ea207c0db404d836a0564097804d15be2b8c0428f61130e03141328898818b06d40ac812f009a2b7c042898715c63d845488ae11dfe1a9c069833503ca0efc19385f10be617dc062811d0d6204e48ec872b04ca1bbc0e486a1131618bc0428a3306b609c4261889b1446022425283070752050c07e861502124c74a34815501ce1a640f681e8823b06d40e48069145e1c3c0ac83bf025e0d6c1938271066a130c474882f067601148d8829f0b06288c18287f4818b09c4261845504ca0a82026c6a701a60cd40f281b502b204bc1df832726b6242c4868d0f0dde129c4c3804d0be21caa026c11d0e1e072408f827109860314026411d8d6a0cc2062c45504ca3f7a026ca23126a18ac45089510ed62a9c02686fd144215d4316882e80db09640698335030a079438781b502b205340c683bf025e0d6c0e4832704e2130c1fa8817018a3f7c44c837506e6114c22a8aa7154a2a8c7b08f7d00da056c6c591cb161e14a4464873b12162434684862f0d060e644af87bc818b056440b86a7029a07242f885f30bee047415084550c560a9c2b680c4854f4d6c485894112190a8647a8fe1159a362c9ad890d068a129c2c9411d82b22dd408e8acc84b306d40c68159077e04bc150901904b2) (ReplayFast.packedGroup 6 0x60c0bf842481f3006c0c98159039209bc59981b281bb09741cf90451b46528a054c44512a62f92040cc530f0e309203fc02503ed00d61768d0a804b24a41a883f108220e7a00dc07f0152006c04d8081124200d401282a28153006c01a84730136020441c98391f6a0d3c1188323036900d600d809b010200d4054854f023102a604d8081006a071436d807f1ed900d6054803509fd02a604d801b0102238403f95c901ba1a3c92b87bf27aa5f9c11940818036026c03f813308e6238423f815103ee0bac040952111ca04944c380a90326029424f83cd0be902a600d84730db660e4a90807f02620fa417e80a88103020404d813300fe0a8a040c09b026611fc470815103620bac022810500fe07dc472808101f204e4052860f138229e407f4151813604cc01a808102a103e607c801b30724f54a0d807f02620fa4054d655170a02aa040c01b08e601fc36d8eb127aa37e441f80f5015202041c84151813604cc01a801b28364e6207cc6e10036506c03f81511ca20fa426b904d01f2491459e848510f64c12099c07f036e2384472813303ee04bc082820105d6261c1ae8237031a11fc2b08db2846f006c04d86db11ca261c03f81f7042e2384022839308fe04941ec856106ba233ca988d9f14f20df42768756826706dc099803483eb2f2432f8c3c8267006c099809a836f2384ae4810505d611fc09c812f0c1e01fc0fb8675042e54c42d4415180360fa40988473123e01fc4a384fb069e2e1206ac651187502c639d875280ff01fc058841f013502c605895c9003601fc06a813387260aea06acce90163006c03f891f028602c409c80d52202194c09281e502a20e6a06ac0b1027201fc00d810501aa525408d40d58036050c03f88e1036210644328132816301fc00d88e105d6050c48f88e508fe261c30a86fb01aa064c24f80b102361f1c3718043036e369429840b18eda02c206ac01b00fe5254058c07f11c2037404d407f806a13fc03f809b038a0aea03fc03511c20ad43108429072a041406a811b0e6a02c40a1827108fe185437d807f11ca261c0fa8289025d07d60d88045031a046c42d835d21624e741fc93cb150a155415982b109460ae203fc6fb036201140c6811b10b6041439a80b10392072c11b8ab7289a0d6423794e705b6556456f8ae303ea0c3416b855314662a447b0807e857304fc15c4429806a035408d88e1036204140a18035031a215439a8428856b00d40a188e1008a04140c680d5023606c442a813902674ecc0a640d5813600d4099812f11ca261c1ae8143058e0aec470804505d603540828139056a58ba214c47f0c2a1bec47281b6883f006c48f87cd0a7d037600d80dd036110460ee84b30a010b76082818d05ba05321fec53902bd0cfe6378c2122d230e218ed04d1b5100d601a8ce88377310c61d8e8b187100d601a95c90233006c49086db0c6a107c29d83fc806b2384ae481bb0036248436d847f067e04640f283f3151e1ccc2ef904d0a2a027401a4119863a1b6c08c919f074d0cfe06a82ba8233240c23a40d58db6006c49081e50232035218ec01b08e60cfa0ddc8e12b9211fc4728289037607fa151c01b12424e641ff81e5063906ee02181bb15c237c40c841338036248423986e302664e620ddccdd0df6324c1518c3c826704cc0dd440f8c1e410a202c6fb18cd0ff66e68f1e854745cc42b8aae838b006c15181c513990096012801a87f35aec3f943f599f6178c51a43ef87d64d22017c02f005600b49898af887af1e840a643c984de24321e3cc450f4a30e21e2c3e111290f0e60593c725390eee25f88888497362c68883b5283a37a437493512ce20e843b0824b0eee1dcc3b8871d07390ed66c58d110dd20ece8fc89828753362c688941d0ae20e821ccc3bd0086508c143438d8b020bba1c2c1d517590e0e2688ba109990c6628e8318840f33f455e8dfd1bf61d34388813f1dd2081c0e8437587963e921b9c4d900310c6618c88a0869b1c3c5a14349b05e07da00dc01b068f572427f42f79dba4a5442b85cb035a0d32161cc83190a43d463c42af8f8628da150c35f12e9087e1ae895512fe26eca23862e841b068c3fd420788962bba09bc95910d61fc2018c38b026e08347ca906f20ca2b8456f8ae5139e3bfc6f889e9129a00c433888d32b3a19b415280c1180e31b46108271122610ec993951106f649bc809897b068104de1c586f11632528462b8ca91882303c09b82070876234c55e8abb158e27a46c5894d0856544426681530d1a252c46f90b0841b315c620892d040f32a43d88c6a826f0d2462b40f787ee3cea00dc01b01350346163814d031a04140d881cb06363bd200dc13711ca238400d82a10576034441c8eb11f66065417b9297082603dc84f846a81a30a8447088e508fe081c09b82bb252e03c46fc8eb10872034447282a127ea042410694e9191e319c3d88424841b04dc15d847f0c2a0a8447288e127ea4a5c0788df91d6210e4068865b18e231b461c87370a49081e0d9812f0286261c175835d043d04de1508137025e06cc00d86db11ca261c1ae843b091e0abc15d91d9252e1e0c31a80e701e208343af947d040e0aac161842908fe45c419742af8366261c24782a1025e0d740a1847f263a238417541c58eb615fa09bc1c500361b6c47282bb23b24a5c3c1863501ce))) (q (q (ReplayFast.packedGroup 6 0x55e6238033185d04ae15a800111160b1c9fa8347025658820aac81d0d6a3c72095c8d3157a36f45ba8f4f1bf6524c3878621102e341401792db0d6a0dbc30f865b17de019e2a188d3157a37ec96d8abb1b162b0c6e88a33042e46ec1848b0f1192232c4b481b70e99013e00d9576806b1bec55e8abb1b7a362c7a78b7511ea18440f787ae805f1eac4698abd1b7a2dd47a78ac31ec237eca498e99102e341496d86b50cf218ac31789c71472283c0278fd92312228c10b81728003588401a8001005e33a41988066821f0efc15d835b023e494c2268d0b1c422d945698acd016e3bfc077cd8b092a395c4868de90356190c08740678e1e4fd471880c705da23d45698acd15b237c46c5894d11a61ec461c8c4f19c231c49bc8fe51ea2527c6f4886d025605ba017d3f5000200d401782710662006c6318b31189a57f41ae843b03363d449388de902ae54445ce84cd06162ce44e1834100c6019c16f923301dd049e24a83b0806b00bc00093f5006a33a2086c01b097100d601a82b503222af40428331189100d615a83470176122c49482bb006a1a745478e0b159900be00093f5005e006c5fa8cbd01821284071c33118850206b968fd8805f00bc674405ba66a48445f9402f80024fd41a3870f0c4203044698abd1bf636f46fe802f056a286c01888f311ea3424908810c8063031c1764001ac4200c446982c700b600c446987b1056a00049fa8c671612313c15d86150df6113404096fd091212541df83f71fa90206176874b292e27bc1df405b80620ad40008ce911a61ec416380bb006a2b346c58c6705760cac5354035925223d421c839b057500c615a800127ea0d1c3108abd1be236f40718081006a016ca4b88e9006102065948c5f12de1224a938fd507ee1d1a01ac01b1b7a00d43d88b09189e049c226949728ed00d63878dfd1b7a37ec1a38621005e0dbc0409497006a3172040c1270cb60202093cc4f0f0e3082071c2b5000233a455e8dbd03fe0d4449480bb11ea10e4a5682ba81771f1c40182ed10ea4fc205ccabb0c2a1bec954895c80030004b10406580c6084c19b8eab0702134c1b081d52832038a007c8f123d900069fa8347001e0194060800081071ba40b640018eda18840868f1d0d6e234c55e8dfb25b61ad46de8a1b0c5e283c33c89c71352187c3158d0b157634446c58ac31ba228cc6fe82172376000418488c912d223f4717876b01721bf493d8f5480cb006c00793f5068e188459883c117fe54a420b88d3060e232cbc087370e761ce455e81271bf637f46b3817d0176019463189130c5e283cabb8fd880cb006c1e088d31576362c55e89e917fe130c04180648177006c2948c768107006c21f88e91899019600d817d166219e430f89bf13e61df422c80b91f7610c44868311056d003e9fa83470c42003c03280c11042208c3b688d3157a2aec5638df11bf636f46fe8a33010a362c4a68f4f005e19e4315861f138e26444c28083089a25bc74486e9092e1aac3b586fd1eaa174c05d8f3503aa29740aa86990c2a2fba05dc2171de20de427a88cd0d31020e411882111a62af46de8f4f0c5e283c33c89c713522aec6888d8b158637446fe8dfb17d20004222823e80cb006c00793f5068e188459883c117fe54a463188d301062af455d8ac5083637ec6fe8a331b1629b437480650176094c05481cf04f61bc4156406580ca16b42d785a30eaa4c4c464873b0e7247b434b898901721ef205dc01b102223a466540a98036234c55d8d8b0dd22b1c4a68abd146637f46fd8b310152094c22592d31de20de43aa80bb02e205dc466835f067613343498509092e1bf45cd425380361ba45988a1d0c3e05b64b28f4d0ced02a600d8b3104f605b2007d3f50eda0d1c31084c30182234c0078abd15862aec6fd8dfd1ba2362c688802f056a02a4086823f9046234c55e8dbd1e9e208433c89c7068618bc50789a90c56203455d8d111b162b0c6e88dfd1bf6085c00082831f7223f411f88f10ed6255437e895c801f0e5426193f50eda0d1c31088d3157a2b0c55d8dfb1b7a37f46e88d8b005e0ad47a78823104219e431789a9138e283c0868001842e0c241a1828304a6003c000873b210a159a15ac01b248109ee0bf8181070105b60b686c884a3341440b8cfd157a36f447a81811576362c9ad8ac31ec21eaca4986b504f618ac12886e9038909ee68286b519fa2aec6c5935b1a222b0c7b08abd146637ec40b87ab05ca0b8499b8ed9113623244658739248e07143b08a2911be269c2c2981f07420e9448490b8800b1fcc3f88ee30b020014764425191a62aec6888d8b157a37ec3158457134a0d8c24f938923f209ec12842b1893e491c1d942ad862e19b421742a39a0a205c67e8abd1b7a23d40c08abb1b161eaca49896113f21ad415184570c3e41ec374874c854733f45618dd11ec22af46fd87ab05ca0ce43ac88a312f215bc4c6428983021d4ca2282e5105d093e1a58018846f41ec5ce81c484030d6c923935b038b1dac0818e01231106de093858501721bfc34c418b935618ac4398e01031626943a08e97049d06d600d95b8811b023495b831882a31b0c29640df88aa1b1406f82ac8267114c10c896a8263363c74a8b13062624da08cca0d27ae36f450d91eb010a28cc37d8f4f14d6187c59a89590efa143c0d440ff88aa) (ReplayFast.packedGroup 6 0x7244c3825b06ba15e45698acd0422281c4f3861b043d0c463ca8e0e861b28b47fd4309820a165408d42e582b2099417242fd825e056402090f105e352540c942e5a00e0cc2162c2c503ed0b7e4b290530e990b6604289d9018a1dc49c440519efa3af43a987510c5e084429189550542281a00dc01b00a10ae600d84f2855b006c1bb426b803609aa01ec01b007900e600d8038802f006c00b42a780360bc2152c01b28550a7600d941e8517006c8be428980365cda13dc01b05b1099e00d930e84bf006cbae425380365d8a120c01b07f508fe00d829c8427006cac94207803654e2100c01b2a1507be00d954e83cf006c13341d9803655a20eac01b04bd073e00d95fc8373006cad741b7803653220d5c01b1099066e00d8b308323006c66541678036059a0bec01b1869056600d815882ef006c63141738036306a0b8c01b199d055e00d8cc48203006c42740e3803632f2054c01b17fd01ce00d8c4c80c73feca268adf1dc6543a01dc823110500be6de8e891a1616bc55d8ac71b1625345958fc726a21dac3a68a3d131e20940318bad0cbe075200ed62119d2000400e801b0e42196c6aa401d856a00bc000801d00761e644698abd1bf629fc3cc88d3157a222c13880a900e630140428331186d01ce3cc88d31576362c5618a891ada2af48f587351bf636f40958ac7129a038c039849900de079c1c140e38f321cd44398d6d0daa023c22889c72216060a054c79911a62aec6c58ac315121cd44398d6d157a47ac6fd8dbd025629140458c050152314a01dc01d056a000407180011826316c2268dbd010a3ab43458c44803b00ec3cc8101005e0ad4000834711a62af46fd8a7f018e1e6439a88d3157a37ec6de812b1576362c5618a8910e62914688812902ae3d3c0548b3503321bfc47e8877121e12241a88929187a30941f8801d10ce14020abc129180604649fc412b904623d4172875282531e644698abb1b162b0c5448abd0252111ca8141299b7a285c3cc873510e647ac59a8859165d00ee01d8abd056a0004609802f068e02146228d1f023324a41cd81ed2885040615a82ed000253d438783470c4204043cc8f1d11a62af45618abb1bf636f45448d8b148a29fc6a9944511ea0b94684879910e60f0c054836f1925040615a8001068e18845908c13197e00ec0808abc8077000401d41018e1e5e5c1b740e3957a00eebcb88d2805f00bc01d93f50002038a072c92910ee22f445f8603049d038eb1f8abd286e2b0c55d8d8b07be1cd45448873010a038c4748c3c81c72af46fd943714fe2aec5228d8b15862a2406380a98e6a185451a83610231022e4698abb1b16026430f84512a050196bc6807c807700bc000870f068e1884032803a8103187c2bd89b72fa1019617694f5286e58fc8dd8abd15ea0dbc5fc403b85da0004a1b8c13182a2f8c9e388d3093a3d5401d8abd157609141208dfb1b7a2a446c59435159223d46a0890d083a28b2017c01b0002331439a952917fe306c59894370e1e0d1c310963f082e2af45618abb158e37ec6fe8dd11512362c522894d22f235b44398081005e333c045917d273e37dc7098dd91eaa141c0d68101040e27da017c01b0fba33145ff952922f216b439a88731ada306c3878621111600bc63180651f8e3262032c6f31536209c2248337175a39b40328129051500be00d8c1b17fe3314a9491790b5a1f74445802f1662130c34f801b119a331439a887317fe2cc464c8cd318ee06a4072402f80362cc4017916d1439020600d8cc51bf645e42d6873510e635b4598954f0a1a332c7aa890d1e0e4364acf8805035a3eec4fb84c901524a0a02dc35d1b4100be2208970800300049fa802f056a016c15280e280b70d1c9fa8001005e0ad402d808104e2188474c87ab102e341467e8abd15862aec6fd8dbd010a3d846c58d11095e2dd447a845502564cd433686790c5630e462789c700660d1461088a30e260762095cb75102e1eac74c82712c62315c5a380332312228c614886310c20d1447e859281c7234c55e808501c5020601780c70e1e016c15a802f0002222c9fa83470c42020458e91c5054a006c445956911a63c746c28abd0b4e36f45ba8d092b01020600d888b2ad209c474c87ab1a0a33f455e8ac3157637ec6de80851ec2362c68884af16ea56041448d0906de232c2d38c5d2312228c0ab886310c20d14923859280b704ac66b812b27ea000415a8e6911a62af46de8b751bf600bc1a38621102e341402d92db11ea342422a862f141e19b4040412b856a00bc00093f50e1e031c00d8e6911a62af46de8b751bf6222c1a386212ad256045df84af08aa34245a385ab1b0a13dc8e2410d80363262033c01b18ed00be00093f5068e1884095810d005e335c74c87ab102e341467e81550d561adc55e8ac315762c6462b8dbd1ec2362c6888b752c6218ac0198201185100be73488d32926055455e8dfb1b7a3d3c5ba8171102e4b6c4fc802f06de187c0338bf282e3234c5628a6d1576362c55e8155163a32a431586ab0de206e40ae8103111e526a017c9f9005d0436086812b825658820b7c2a7114104ae09582710002222c16382b502aa4fd44698abd1b7a2dd47a78085157634446c58ac31ec237ec38783470c423a6440b802f25b6196c31589c5068a226c08188fd18a605b661e80331849)) (q (ReplayFast.packedGroup 6 0x25340ca934c80e30cc40f5809b029a01c424581a080e303e40f58159025e261c042809b00e200ec04f8adf06ba07243df85ff0366123c7a88a0b10a6082496f878a80e307ac0ac812f130e021456f89fd08860d740e4803b01f21efc04d870f00e21a9c24584b50272212457f81b304f6037c2478b9d255649c44f2949f16724cfa038c0f910fa07ac0ac812f010a276401d87bf013606a4092820d03264f3c0388018841b1a8c0a1407182b204bc04289d900761efc30184bf02861a8c0c9878d2f4a01c43c58263070e156c0af8a15046635220d4c1eb029a03e401d809b035206820f5c09b01f200ec15d95c9035319ec24580bd0c6e464c8af80f1238505ee042826c82631efc2d9882904fe24ea047c44d157a2b0c55d8ac71b7a37f45448d8b129a342c744854116564d447e385af011e20bc4e3817f02f60dec79a835f06c21e9c09841a3805e2af207cc0f909fe03e4ae44195a6722c4c5a64133986e31141e28be681f3026c07c813302b204bc08d814d036603240ca88e9028606c402280130aa21cf447a8ad3159a2b644e78efb1b1625343c08285173a243459581a303a2125409f419582b206cc09781c90916261c1ae848f23062aa2099c33101f2026c01d870f0e92222c0ca814b27ea0ad409987dd157a021461b8c45005e30f20cac48b0076058e15d8101817a175c8af40f9813600ec1988101130e0564097811b029a050c042855113b22a1456f80f903ee1ea46c780c7036103e6494848b01f2031c0c981b109c21a8c3778a8f0249040615a810106624fd40a580c70265052e469813783d60f7c32d84c68203026c245803b0f9a0aec08091d928fa02f4bb8816282672af456180851512311461c8c3d276a0c0c623410192520aec0ca839a81f30d443e6828109160fc407c81e503c6191a07cc9290bba413428040dd9052039205dcbb32666187a056cc152abe02b462e405d8f4a019a01ec4e509e201f201dc03b00721e5400e812f020a056401e80c90176017416240bb839205640d9819304de0d6c06e896f008a0bac5038e212dfa19240a1405d803a07240ac8105025e00f40d9888b019202ec4c39497066201140a18d0b0df62b346c5890b10a60c4201ec09b003a04141a382c5007a096c4c3403d803a52540c9809b125201740a1403b803a0c2401cc03b007200740ac812f036606340828817026603244b582111a1a2b346c58ad9129a2b547b08237137200f44c38a9505ee23a40d8403da0f6123c1309295056d00e601d801d02b203240d9809b0e1e04bc08281c9068e188401c876d007a064c13780f906b6133c09d896f03ee282c7be8eff0f8e08441b880dd008a06c4175875106de27bc4fe850b041903760e481590e62133a01ec01d03920564082812f007606cc064888b0176261c01e81f704ca3d6a01ec01d068e026c01d81c902b2041409781b30192222c05d89870072050c3878621292e01140d882eb1a1625ac1b78ad315aa2b3410889fd15be273c54a8a05173a0374092942906621bec30a8a6b253a0c5c435838d026d00e600e8105007604bc0ac81b30392032444580bb130e23a400e811b02b203240d9809b0e1e04bc08281c9068e188402281b1002600f4099896b06de34fc01c821113fa2a1456f8549061902ee1ae8085091e27f456f890f255624345058b9d16720c2c10b82190c25029ea0981e503da510c03e85ef29a20e5a03fc4ab03ca07b41f9970a80bb0074097809b068e0d6c3e3835102b2021424f89d907420e8c693823d01fa049405381ed295a4b9ca34403b8986007404d870f025e04140ac81c9068e18840a1803b008a06c4099836f154a2b7c02e818d177643d476e861111361c0c95b874d13860d141388331044901761a38621003a04bc0e4809b0e1e04140ac81b106de2b7c4ec804502660bac03f86fb0c2a29ac94e831710a6004c435805d130e02ec0fb821716e225ac8e88a7908aa0d7c1b08a050af6256203fc09b068e188400e812f03921c3c082815903620dbc542804505d615f403f82988177026c494801d025e0d1c08c83510f8e5254abc8125203e064c0808d4328860bcc244920b0a2101fe097815906ba110c9a5896b15a62b3410b8a0703ee484c178403b91d200740ac8105025e00ec0c6881702661f740a181c9130e0d749fd808508862b4c5668adf12d6279c3088211018e18545358a07113a237c4dc8b44807700740a1809b025e052c06386fb0076058402ec12f02b2110c02096fd0326017403f403b820a05640e480bb03ee00ec0b0414b8fba00740a1812f020a056408d8735043e052c4c383310df618540d486b511e62174569859f2afd06a600e8143020a04bc3ee811b043e052c4c383310c2a056409987350986072418a81f7042e39c4825896b14f211546c58d57148a27043178a6b165635b415089f70aa606a218ac01d0286041409787dd0236087c0a58315130d052e0ac81330e6a07241ae808508864d2c5428adf12d62b4c56694891ada08447be8a0713ce1d4430b8619029a14a43de89bb0296594210fc01d020a046c3ee814302b2208c41080c711d2087a18ac09b068e096e08c82ba843f185437d8735025e05640e48987043e0d7486a86b7263a21bc42c403b842e02142bc805d135a2b7c35b890f121a37a401d86ff062a1daa10fc12f02b2) (q (ReplayFast.packedGroup 6 0xa940db8d2a80db457c31a806d04ae088c160853b0355030e1ad88d301fe2af455d8dbd1bfa362c6888b7500564d6c47e802c81231ac430788d329262af455d8a411b7a362c68885e501964d6c47e876a811b0f74b0e80c2805b524c0aa8b76801f0ad41ef93f5001e0264001802d0cb6061a016c0030229003e016800f07b602643cf8043072a130c42d817b150a2a9456f890b301a275437f8c3d2ffe319c3a689c3012215a4046409185c60d14450402d8662003c1ed80990f3e010c1ca800310b6225c07287030e0219040488a8515be1dfc3bc890d062600b2072c85b12162b7c048c085030902363bf8779005b07e409f400fa7ea0f7c048841b003a1d2404c8ce90e1e130c00780e4805700ac0168e4e801f340455e8dbd1e9e1e7c0aa8b751576362c5618a891ba23d845198dfd0006216c6fb980d2926242c0d68b110c56187c33c862f13ea1dac4c28543133e4d6c6be8249062602344aa8355043a232c39f837906fa161400740e58662024205ec8e9253d01fe6fb879f10b63d540d68d01157a36f45ba8abb1b162b0c5448f611bfa480c9b280bd06b612946b9928308d201fa05ecafd017a032e5ba920326ca18aa05ec1ad13ea299c0ef84a881234fd404c83df1a0205ec55e408d8f3e216c6fb8f550dfe12a40488245011a198c2b5877e814f2d646808bf680ff1e7c42d935b00fd028e97b88d2813b1c0c8a14099804607fa03fc62b144605ba014c157004b37dc0b840238046010c03f876d004a0ab404e812f036609a410283d510a621d443e81f70416049402294a3096e4f444c34025805201fc0118043004a0e9c04c919f0b3204ba04cc023008601fc014802512520ef40f28347297e07b48148147014603c443e801900fa180c1a781f30e664bb4c1f402980fe1db4011804300520e2c15681b3019209a409783d307aa21d443e81f70416049402294a309120622014cce9004601fc0219495074e04bc1ec8125077a02643df8029130e1034a32851f10f64a442ad97b0805333a4011807f00865254014812e813333a4011807f008652541d3812f07b204940e58159077a0414101821705fa261c206943f28ca21ec13192910ab623a43c581b10f2a4cdc68182e480ff0aec04e8143025e056404d802300fe08140d980c903ee02640a684b1014e04642458100814f1f3441485c70bae1d94073822d28e5026604e812f0286046c0e4815901361c3c1a381050c4205343cd8099036209641b78a848133027408d8143025e01fc08281b302c21cd4247835d263a031a03fc09d0286008c1de8043013601fc04c9029064224a40f294bf03da028c0a3801901e2180cbec884905a501fe04d81e5013224a404e8143025e05640118043077a0d1c082807f130e0214542814d2052032c12c80a3028e0394078882c813b4fd404d80231cf60424035809992520d4401180430d3a0e6c0f2904d0c065f6439992ed2ab501c66de91f7205e1b52011c023068d016e7078cff07ee3d747ea403b839e29ac0864023804601c401d805b0136027481481a50576029c0ed8098814f19ec3df887d262e07844248d4900fa5dc417a8a150c66457a04ec03b00b619ec04d84130dba058a011c03b00b6026c03882bb0f7e02f42e3919300464a442a380e703b65272038c03b013601c402d809d057501964248064813f2abc94e8d0f1879027604f81310571026604e87bf205202648aa887881331efc6a494310f7e464c0f588b280b701c402d809902b204bc05381b3019223a408cc11b039205640d8804500261cf46858ad5159a2a546c5970502d21fc43748ffb16260c3c2c086810ec20a8472c40a78132050c053832081f336dc48540a780b6026c01d82bb013f046404f9029014d037e39e8abd157636f45488d8b11e61fc43408ffa813301c404d803b01be0ad49fa95c907be494c38782bb023e03e404c814a81f3040436c86dd082502662268abd15762b1c6de8dfd1b1625347a78e891a162744374935101321ad44c783850c3d037e02d809b01be572401d846520520aec053c1dd125201fc0f6866f014d037eae4805b013600ec15d809f925201fc08c81e503da40a4a2180a7044220f41a7811d0031016e038805b02b204bc4c3808515be083402d898702b204bc0428a4713b20d7408d80f900e2026c01d892903ba05340a186fb0c2a1544327864b02720aec07e84ef028a0d440a0841280b7027c07c819900e209b406f819b02e6055c0bb81cf06ba019c3d288d3157a2aec6fe89e919f6362c748805b04be5ffc4ea81f102a62e6a06fc26d013e01c401d87491116065457c80df18250656136809f00e2021455e8adf11a606541ef409fa7ea03e404d826d056a027c0428abd11a6052c1ef82bb0d3a1e9416c904d184103e603881a902b204bc4c3808515be03e4106c1b3091e0a5207cc14d034200ec04d8071025e05340ac8085148e27641ae811b02861bec30a85510c9603e415d80fd0dba079442481450f9a175ca3485c701cd05160fb9029028a0fcc877819283530ad49fa81a90d4e026c01d826d088615e4ae4818304121b743ca8d4883d71b746a441a980e2026c9fa82b504da02141ef8abd15be234c07c8195a4a649c43d2840481f30aec49486590c06145454740df980e30143d2848f11a6531c55e8abb158e01bc35a8dbd1b16) (ReplayFast.packedGroup 6 0x1c3c0118dbd1a1610b40078f4f018d003e0ac8023031a00040d9812f1b7a342c40e8e891bfa016442d80c9039220bc315862f0c2a60345288ae11df64444150837b07ea50a405b829b0cf9000e000801b066a026c38780150052000c007802f18a2194401a402f801e000c00d8001066a00a400a801d0e92026c387802f16423204616951306b61e1c09d866b139e3bfc06c81271d3603bc4fd402f889a000419a885b0f3e50bc02c8df7005e3d540c18abd1586125424b86c30d8a36f46fe8f6115122bf4317862b126a342c4ce89410ef23a5c0968d50806b000419a802318b6307c8e48c510f3e0314048807e8007003c310801b00020cd4014801501361c3c001802f164230b43c38df1014500be2268001066a1e7ca1780591bee060c55e8ac315762b1c24a8dbd1512362c4a68afd011a2074685400f8036000419a8029002a008c594800f1be2005e97c88d28007006c0008335005200540118c5b18be307c00b80030f3e557c06180c68037006c0da801b000200bc08494d6805f006c1ca8023026200bc46997c3075d00be01a813101361c3c9ee8abd1b7a2dd4563894d1576362c5618a891ec237f46f8885b0f3e37dc4858041089a3a24685935113a216bc04693670196276c4a0802e808300045b540358046000457c83ad1826301460b91e51812234c02c8df7092e2af45618abb1b7a3d845448d8b24064d9c0c5402f90e63a5c2038d508037008c000802f055a055c0b8828b1bee006c0e780b5021900be9fa8621072a026c3878001021200bc01f844d0082029c55e8ac315762b1c6de8dfd1512362c4a68b751d12342c4e885af011a3244b2980350fbd02362268b9d20f6216c3cf808b016220bc19e84e880830004084801d0e92008c6608b29192a2fec0e981a30f4e21947aa86fb011d00be0008109003a1d24310839501361c3c011827125f2234c55e8ac315762b1c6f88dbd1bfa2a246c5894d007e11347448d0b173a274435385af12de122424b8041005e2dd404680b119224c643b59141133603fc5f0903e8163022c41780ff11960d7c1aa8873027d023642d8103152e2f640e6862a805f2af45618a89198232540178c7310ca0c0a020c0f722bd00fe0009252805300040118289005100560008023182659dc6fb8c16801f0004011952712de317a000c2bb011a00040a18023001e026c00a804303ca0394112803f0081023615d834700460054021800f01360ef4000811f03ca02341128113081a50fc708944304c64a4429a85892e41023600081590046063408288170286003c00a8043072a04bc261827100660f9c4c3814d058e278404281a715be4ae404e874c80db26dcb2840158002050c00a80418272000415f4015811a00040a186fb002a07dc02080390136008c0c6812f039205640a687bb00da4a745708adf1dfe36f45ba8f4f11d210b40d881a72ab202ec199874d057600fc0c9835b0216129c1d1406d8002010401183aa802b01040468039001e026c0118001031a05640a1814d01624a7456f8dbd002a0494327813900da04643538f43036102c60a6814300462eec15d8119096101060468039001e008c000812f02b208944c3808515be050c37d929d0082214cbd28192811b000400780390046031c5dd8331004600040978159044a261c0628101032500e601182c70071003e000800f09fd007e2b68630801f000404d814300a2003c00f8055833a049200fc0230002063408d811103ee050c198814d301a2b8477d885b0aa20a6c3bf80fd047a091c2dc8192801f00040a180510046079c0c6812f029a012c08d87a10286216c02a819306b6003c0d8873d10820cc2007c5510f42216c198800f301a0a6ca098ae101fa476477d946901ce1dfc111801e80ab1e8442d8159095623a40d8939303ae3bec5758aa72f050146011818d0236216c0978159044a261c1388085018a05345428adf0f42154471e809d2572184449c400f906608ea000c2b527ea0004021802319d2003c73d8033011a079407281ff00a2015406386fb0cb600cc6368c39102e110cb7e848926a9015632d802303b231b461c8d6f18e202141ae8acd0e6e2b7c4e0863f1db90146011800f006607fc1638347072a33a4588816d29d2319c64780850886205c9fd8aa515be2b4c56692b91efa273c4f380550fba031c07881c513720454028814f2ca20844058411585aa0864a09837f09da1d62028c9b91efa110c02884350e762d12078c4a3165d0156649820f10ae517a000c2bb01e2008c08e800115f2305c6058be30df62d643dc8f5512c2478c4748c02807f07940a04001823a03c404c80010046156408a4001804603c402a811d19d20794000803f157a2aec6de8d8b028a044c21c8b2311d20b0a0a2c02300aa09b2000cce903ca003c000802304da05060eb8112823b04749fa4131804627b208ec02301e20154198826c81e303c415d41018f86345a078d3f5001e000467481e501ca026407881012b92003c0008ce90812079401181d7023201b4353941307ca581440184891e3a1c943db972880db01b408cc27d22be504c41983e4822b030c1df4101822a1edc0618afd020104566108c6702b630e2080c8d30186258460e40f1801e000467495c909160abc8af40e58f86008c019825d2f4a0b9c67f94a321a25c3428c828d0032))))) (q (q (q (ReplayFast.packedGroup 6 0x10e6c58d11283a2c4c7138771276a0dd4617403b800233a424583268037123c01440118076055c00d8011051605c43cf8f550df60432020c00107d2423c00c8718807709b4008801b0076005c55d80351b16127c08b403f95da25844f640198a7620c400c401b84da0044674803b0e1e031c97c95ed11a62b0c55d8a891b16006caf78d0f067e30b41818c2e8077001c01bc55d0001006600097fd0ed208bc0904011803233a4ae48001000e00240a58abb1b1600dc04f88530076078c23880f50dba4d4c31d85390056004406e82b8807700044948849007614eca2e806500fa00ac1a79479057100ee00088492f0a1da4118941300fa18ec30280970b86164415c4037800224a41f484d7211e212438c853b0db25e1431d85c3012e16243b4904d071213f427d81dd049d00660008007001204dc00380372b920004494848b018e00ec424803f2f0a08a429d908128ba0d3c18082bd0082180c2f38018808324a40f983bb0e5100fe01d8039109200fc015c0010a7614e43af802a807f000424587690c76155c04b860509be15da01dc0010916078c23880f5032e18ec9a983fc80730aa40004037806e234c55d8d8b04da01d445b8865018e4a7a01bc00111a62aec6c5800719d224a426b803710921c6424895170dde12fc26c890b209a0064429834b06520c941964037800224a41f4807903c612d406685dd209900be00083e9005d00d657e8961186100c65be8000805f423c38c84f10b8900ae04b95c0802b00041ff91be800f001c00a815700e6038c0bb879911a62aec6c58f510076031c0f74015800e005465a8c5918862c74b009797005337dc46994c7157a2aec56380271b7a362c4a6934d1626008e99c801d8b5e2d3200ac007003a2c846228c5b2cda3244bcb843d11a6531c00a8abd1576009c34a8dbd1b16285c9a68a6b104220ba00ec0070e6a1e644698abd15862aec5638dfb1b7a2a246c5894d14fe04ac9eb801d244a04a40388023013a1b54415802718a1007600080070f32234c55d8d8b0e6a2b0c54493d7157a37ec6de812b14fe2b1c4a6801d025201c4011809d0daa111c0c186a7262a009c32f8bca804f123c037402398a6323421e848f173a0d3200ec001000e1e644698abb1b161cd45618a89157a37ec6de812b14fe30f461b8fc70daa11440c186a7262a0072003c0070569006e00d8c24800f588458f80230f32234c55e8dfb14fe04a48f58abb1b161cd46de812b15862a240388031000d008e1358c3d19d20354000840b003b197c5e4401b893e0d8c6c58d1120b247e46f492472505005621e88d3298e2af455d8ac700de1b0c6de8d8b129a285c9388f51173a3d1426540078f32234c55e8dfb0e6a36f40958abb1e3a23d4a1a84471a12149c30f862706d1000e1b6800180460004001800702b204bc0d980c9031a00541de8043040a07dc0a18fd50912009c08288171a1a5bf456686fb1b1624340638bba802b008c003818d0072006c013801d0029006e01c8749000e050c011818d000206cc09781c902b2000c3b6819304de04ec4b789cf1dfe0ec495089fd13f636f46c58d0b1d122dd4308907b003500560038039004e005401188e90449009e00380030f86383c4298027130e016c15d40278002001c0d9812f0a6e056200ec1f70f76053200dc81d02fe2dda00ac00702b200040118bbb006d001e9fa8023000e05c4000810900ce1edc4698abb1b160054086817d004605c40008177092a4a5453580c70321005600081090046001c0b8801d00ce1edc4698abb1b1604340118171002a0cc487a88e90321005600081770006008c03981b90b3a3d42003c00102120074003803f002a006c3ca87b718422c241ad8495141608243b28803021d006e00a8007007e000408488d300362af46f88dbd1bfa542401580c701590056003803f089a0004084801d0e92000c3b680231652549c618896f06b604ec26789cf1dfe07441398e9b06e227ec09180ee800f57240008109003a000c00a80230132001c00dc03f089a000408488d303062af455d8ac70d6e36f46fe8d8b129a2dd44e88b9d20f600b200ad5c900060004084801d00460054003c5590f2a5e9467f85eb2b225b54003809a802b00040848331007e113401188d3157a37c46fe808520062744624880712de031cafd400f8d6a1adc30f897f00d9000e0118001000605640e4812f036603240c6811b03ce216c0078335032609bc1ad80270276133c13c80c5121a2ee45058629047a06c44c38d4d0d4e082409c81250592457a007c0030046063408d83d70006050c00d8139001e008c0c6811b10b600040d9809b0e1e005456a8acd1ec2362c83d8b03121a1844262874d0a3a49a4450401b800604bc00081b3001e0f54092820503ee008c0c6811b10b6079c0ac8143029a014407d87a115c22b7c77d8dbd1e323a240d886a70a36457a007c0030046063408d800f02720f5c00181430046063408d885b02b2000406481b3025e072400a8ad3159a273c77d8d8b222241ec58186110ec20a84149837b0e8203643de40158006056400081b30236008c0c680590286216c2b180c9025e07249b39203019618bc00a8ae1139e3bec88882a105261d045184015a0f62c0c308876a801f000c011818d0236216c04d814300a203ec56f83d70c4200040d9812f02b2) (ReplayFast.packedGroup 6 0xbeca39405f91d22efa029c001000e533cae44007800e01f4029805f00d9023662f83e117f5017e000800700fa014c1f1805f19e5022e00092af0d360a7431a4085ab9200041158ce88107124425f8487070d01fe27193a5027901de000871900ee182a03ed5c900d6001c1de8053205233a403ac275000101ce115800080e305dc1e5817c80db50f4328806796d60f845f640618002017e34d92af053a008a029d5c919d200de01b800080a3000426b892903ca52fc028872f09221994a2e834f0645014625f8372807b0004079838f046200f431b404f8002436caee8052800f001c0338007009d00ee00080290f7e009c33d807d01ea139431d853900be098c9a98e7528a22d8200bc0610001001e00395c88017059c18f40078076005c003805100e2002c029855911a62aec6c5832e80a700041f790db1ea6231c10385bf00a601f40b582ff0bc10186079935322bd002e01d87dd001601c400b805d0ab2234c55e8dbd24a64d34136405d80da0002016c6e90059002e0008071002e001c40190db0ab2234c563894d157634446c58df1157a014401d82bb023e46fc1f6906f00c20174535941d20ca36ac9ad88910dfe01240058c3680e3014400b800700520ae2032c1670c0d0146000801700ca01445698df111a61564036c8c70575014606380650076014468a40658002001c00b87bf004e19ec03e80f501b5017e0af80cf0b2e0e1c2f481bf2e8d010e00087c3076d00ee01d95c8807f00048cb82908077005c01ac015057500a63df802710ea16cc8ca926b23aa473410a878e802f00a41768035058e005c4698f1d03022af45618abb1bf636f47b08d8b095e00fc7d4803b2bfe3ec442b8edd0c42084c9ab8ec111321a045a3403fab92000401a82c7005201b400b4035806a572201dc2ed1bf636f447a8fa9007610f46278c5918a21cdc745403b98861cdc0dd4035800200d40608ce9006f08ac15d4035807601c401482ed11a63c7455e8abb0d6e37ec6de8d8b095e23d47d48035269a494a01acc370106113c05d4029807e010c06382c711a62af46de91290d6237ec0ff807512c200a40398be6805300040038043058e234c55e8dbd1bf6031c01f91290d4e1ac401b81ff00ea00a447a843904e200d412e948307d6518401180ab037a500cb1d83d0806f2c3401b4043ab9200fc06380430182222c003876d04da01444698abb1b1603c455e8dbd1e3a02e426a40518d4e008c15d40438002222c3ee8007292e41bc0218acd24a60aec13683cf2629010e003876d1b163444535805f187900fe0288071058e234c55e8dbd018e00fc021405180e20b1c4698abb1a22362c06387dd00ca018400082c711a62af46de8dfb00ea00a447a84392a42014203acd89095d01ce0018b010546310a032c00100e20194075800707d2147cad380f30575019603882c711a62af46de8dfb018e09c4039803f00c901ce003801b04e201c416388d3157634446c580c70fba018401ac2c711a62aec6c58073006a258424f8a6b162101ce00180070eda2c0462182511839006e00095dd291a4c0ca75887f00f6163440091cd05964abc00d4061800e1db40308c4880e3572400085ed19d1017e02f8c2480cb4e9c032406d8872548415d4065800623cc47a8181058e312461c8c3b1886480c29580a080c330c402fc363056101761338414806f00dc61d40599cc63c72028c96103e9010e61d93a7265d00de4b08c84805325849d34027a7b20002011d3150001006e00083eb04a9005e4698dbf2b010046a5d8000800f004400b8157039e00940008017002205dc0ab8007006e05f40ea8e3b03de01740cf40178046014400d8b21188a33044b080168037008c0288011000e1d240138029091e37dc59492f9003500a65808c490f3e37dc0aa8059092e022a013cc37160a317c4b08d008047222c0288011000e017c8378023188a316c616843d06c6009c64086b1164614cc83e8acd13ce0ed43f69046804f0004637865b0ce62f644638bf7051e44b2011c01100be41bc028800700520184032843d0046009c4698043159a27ec591934d1ba62c346118c832a6a4ce435b836315be034c85540238002018421e888b0e921f7471d8023078a2f945f683631646092c5664061800230dc60f8c5106c6183c6c690ab17d238ec62e40298002004402f906f00a2001c03080650052009c469879500862b349a68dd310061a9c2e397bf1d4900a600087491c7604dc469802915862bf45848af51ba23952032c06100be307403293b5078e067a032c00100be30745808061002241bc02880071c7604cc5f3813718722aec6c6870b026a362c46588cd06ca0d9c1ce88710dd22ab2030c0010022017c8378007186e307c1b18d8d17d238ec7138ae11be25f1c469405f80a20044003805f188a000462d89c917ee04dc91a8c9080bf000402f8051000e27240328061004e448c4694027891e2af455d8ac7004e36f46c5894d269a374c4ea8b1301e25ffc99c85af2d990186028801116024ed4623813317ce2b0c06f87a71512205440994c30115008e247843d157a2b1c0138dbd129a2c8c9a68dd3161a008a02fc001000e1f7444580510e9203b44698abd157636f46c589d500ca1ba49a886f3153609b400d934d00be018441240658022494a02dc00112660aea028c03b2b91)) (q (ReplayFast.packedGroup 6 0x44dc2158175003900f6003818e8013001c0a180090272183408d80c70362004c022898700b2072c01e8193014a253a01ec0070286030c02880548013001c063801300a600240fb8987023600bc0c980a5093e091c7538007077a0f3401e812480b3001c01c80250e7a04e435d8eb30e4a2b545668a951b161fcc37b82b30846227448893ac80a7001c27f8007004a00e40a1807d0df61854037841b00a606cc08d81050e6a188447481b1008a004c02c8ffb1ae21adc35a8ae115be3df477d8dbd152209648d280570fe61fc4034899f137e07ec2c08a1300c614bc3ce80b90ead021601280390d861b14315407d866201ba038cae115be1adc3428a071b7a49e41b391a50af501be15d8007004a01bc0fb809b0e1e261c02981b3020a047c038814300c204e48e380250072001c0a1860d02361e7439a815103663a044c3806b0fba01f413d908d1ba621bc3818ad315aa2b34379829327da28bc1b5893705de161c293851680fb001c012803902361e7439a815102863a0485a86c50c5601f438187010ed501f601c8025000e046c3ce873502a242d4362861f0a86050c306806b0fba49c45708adf0c5a3df477d829322f252241b589430b0e25b2038c025000e06cc08d81f71d02123c21e8193050e0a5c05989d91dfe21bc4f489ff0b9e3f3a037c00709fe01b601b809a80d7001c012804500264f42033d8331215016600380250362004c9e44053800e13fc024c09b02020aea01cc0070391009600381588047030401c401981aa02c400c4021808602b406184ab01a603fc07b80231c2213ac05394752c760b3427c8437035e0082011c07b0156032a00bc9f10e35001e003806a80231bfc253890e800f004400b8171000e090408e87b9021202a2003c09f000e005c029807d00e200440b88177023e234c55d8df11b16008c08480a9067a0122011c07d002e055c00b8053051201c40088024800f005c03e805300e200440b88177023e234c5618abb158e3d846c5894d004602a419e800704a63e0c2e6810d02fa05dc144907b1f8e396c0bc857309a101260be8177051241ec0498048800f005c01180a900a6004403e807111a62b1c4a680e302e2206440d828900a6005c0bb801102e20cf40cd8007083652cc0bc80d88047014c00b807d00e2234c55d8d8b02fa05dc72b820100e606d200bc0530022027c00b8795004602f403e809101ce08e455e8dbd13da23cc3dc875c8047005c674801100e6156200bcce90e1e014c00b807d0046046402c86511c92314461184e7157a2b0c6de8f6111ea10e40338c7f02162fb499e8f830b9a196c6bd4067813e014c00b802300b21944628807d18460f2c78e86b71c9204640aa84e7157a36f447a844f0c5e269c4ce861f15863d846fd840f19d21c3c033933d1f06173432d898c80cf139c55e8dbd11ea113c55d8d1115863d846fd83cb1582494490c8969303e3dfa011c07d002e33a4029807319e63c74353802280b301f400b809f00a6314c6128c7907961ac478e402d817651cc03d80ab01bd005e0368067103e200c04f801700a60044046806f010a392437d811301d633cc11c8f55157a01644318dbd26ce00b2089c085011a00443288dca810b0234037806d00ce205c401809f002e33a43878053023e323c61280eb2c36139c55d8df11b160212046c06d013e33a40298011000e01cc67988d31576362c4748304810b314c5f78c2520f60cf424a804880db01b40038067100e23a495e406f80a62daa033c09f19d2014c0088c5f192a0464039808d11a62aec6c5806d226a30c202cc81f103a2bb455d8d8b18a231e4611849520f618447e3806f16ed005e08e8085002e027c033809f010a047405e80530d621944a1e8f1c802f021408e80bd00a6001c05d8059020633cc78e86a7002e18f429d80d480b302ec042811d017a014c008806d00b233cc353963f0c7a2af456185211b7a374447a8439022608241838cb9196a55c4615919917e9047600892f880cf0464029806718f2320437d957c823300444f640bd800e046440380bc823300440ff406d80da33a2016c8d31576362c01641098132042202cc053002233cc02c40b581e610cc06d400d801a02d2000c3ef0001045e33f8000822b548400041139ed20002087ce3b0001042ebd3800082134d24000410392660002080c40b000103fe988800081f7195c00040e981d20002004c009000103deaa0800081eb100400040f38d360002078c7ff0001025e04b800081df2d8400040eda55e0002075d0db0001039ebb680008007000c22b40e5971a0002070d4cf0001037e555800081bb518400040dba906000206cc00308b5035697f800081a7371400040cda1060002065d301000103268478000818b39ac00040c387d20002060c0f5000102ee07980008173000c10d40b78722000205ac00301c102c62338000815b117400040ab84620002053c2290001028e117800081430fac000409988060002008c0990022028405181368143026405080a399d2572400087bf27b203cca3940a1813e001c04c801100a601f467988d315862aec5448d8b11d24a7c16786fb084d027e674808f2b91004600084030021026615a8091ab92014c04280c100fa33cc4698abd1b7a001c01186a700bd023e000848b262901f667495c900db000407992af0d36) (ReplayFast.packedGroup 6 0x3da011c331001f003415c800e803b04e49978acd1b160be200dc139265e2b4c7be93290299003e0068013004a001c00289871776006c002800d0016004c0038009130e003c00e800103ee2eec0a1814d0f763fdc0e593990016030c00080771dc20c740f2807900fe020a00ec005001a002c0038009004a004c00081f7177605343dd802f25c606ca007c00d000e261c175800f0272001400680070012009401c801900262eec0a1860d0842184404e92950f5a2b4c56a8a07152a108c3f9400f802600940038005001a261c5dd800f00374f440d9400f801a001c004803900160094002801900260bac0828bbb0186050c0a682c701a2069c072848b011e2a9456f81e910124a54244889d008e036c5148d3d001e14142c14019801a001c0d84013801a00940028007085900364748009004a00e40038987002600340fb80190326029424f801b03660a1c21e833d26ea090c57489ff13fa27ec1558eff1b7a27a46c594391d8e3b247e78de9248e03f411e8149017e1eb407782ef0272141404b80ce8037001c27f8035002500660128007130e008c0d9848f018e006409c801b243500660128007130e008c0d9848f087a031c00681f70026040c092801d003227ea011c007001a026c814814d0342002c061801300ea009c0f4802b007d004e474800709fe00940048007130e041406380130366123c9cb801b959a00666c58294802700240128007018e00348148987020a205c0a186fb0026064c24f96fd0872045415d40138136030c03a82ba801b0094003800b00260004021826f001a031c0368018802723a4009401982720ba40a14013868e001c4c380c7020a004c0c98019006e072a00cc009004a4bbc4fc40138016037406d825d014206f42d88013302212f4ac8808b2809004e00d800a801b0024012800b000e200c40b80eb0209002e0188029005a001c0048039004a004c40180a30ed2148440e881f100e046c0a687a1003204e40118193001606cc137885b121a2b8456f8a431df636f45198fff26ce187c317854311f625dc01d86b10cd20034318403b800a001c01280c7085900c60028009004a001c08d81b110aa10b400c81390046002c0d9826f00d61c941a98986805b001c004811b0046064c0fb824700160a1c08881b304de216c4a48ea8805300240128007001606cc08d885b27a2058200cc009000e046c00c81b1029a1e84011800b04de089c2404019804a001400380090026008c0c9800b0366046c00c802903ee09340888287067a091c0a6812101e203d403c80c101be51cc10481cb05065aa475f4019800e009400280130046002c4018029049a00c40168019024207f407885c701d100c60048005000e002c0d981f7067a008c143811b0222064c137885b026a2a8c1ab402980ba004a011c007029a068402d8012803b001c00491190365004e002800703cd002e00280070012009408d81e710b605343d08023003a064c009842d03621cf401480c5001607da014c0070012009439e819310b6261c052849f21561c943429718802700140048007003a064c011811b029a1e8442d81e7002607dc1238f330285004e0038012803b001c0048023029a046c42d801d0362021c0a14027818603240784023800e031c0a6811b02860a640028007004a002401c842d0f4206c416d873d0aa24e4cb6c87f915090076002800703ce05340a180410961004e01881a080173d9c0338efb0771002600280070319001600384ff000a00243df80270016008ca39400b800e009402481cb0366001400487bf004e004c0c9801d01262b7c0ae880301d6002a00ec007004a0124009826f032606cc00480050f7e0e6400e80450662261c05283a9159a4d3200ec009000a23a401440138092001400487bf004e19ec00080651052004c15c81170575004e0048005066200ea002c0050575003e04b8007020a18ec95d852100f6418c11a8d29016e2b5421c82a6800b001c0128039002606cc082804b03ee0074047800f083600f40c9826f050e050c89a8ae115be3bfc6de8a912872469402b89bf00a206c402282eb177e4c7435b86b506ce18bc30f8081000a02244b2405191d2003a01ec007004a02ec07980ed029a10e406a82090f6a1b64474863d008a14846b4400f800e009401c801d011e004c0d98105130e10f4247803d032602940a186fb263a44d484693bd0e6e1ce439d8adf104627a4007403d8026018200ec025000e004c0d981cb003a014435586f100a6064c01e93da80a7001c01281cb00a21aac00e804b03ee04140768209029a017c47487b515a655ac0d8405186620072025c073004a001c04c80130012007405a80cd04de10e418d96fd007b23a411f401d800e009400981cb0366261c21e801d15be36f40e38d83018d007600381b3130e123c0e140138202026a004c00709fe001c0048053029a050c009865d005a0492009c0070381002600381430642001c4c380530236002401e81b3091e3d445708adf1df636f44f4806b003a050a004c007130e00240298013021e07dc01e81b3091e050c5358ae105763bfc0818296807b001c0298143000e053400a804a80130cc40038987001206cc247814300a6046c01e8f5115c22b7c77d8dbd13d201ac00ec007004a00e421e874911161f7408781f7029a0a144658dd3269a))) (q (q (ReplayFast.packedGroup 4 0x371c0954017800a001c0068013004a006400482eb020a003c0008193177645cc24f84210e4a1a14b8d400f800e050c190800d001600140038013001200045dd801707922b8c7b081b3001e05340278348802f0cc4002800d000e00940048013003200e4007800103262eec4c380a522e6127c5708adf15c61c9477f8dbd1ec2473c8118447002e04e404291b10d8629c43178543003607dc0a687bb1f8a1fdc14f85f30b061dacb8c87450f7a041c9f082770dd5006e021800a802f001400680250016001c00c80390012004c5dd80010326127c8b98adf1b7a408c22391cf15c63d84392800f0c4203ec0a681f71d421eec5a38fc4801f001c14c800d004a00e40098009000e006400282eb020a00040c98bbb22e6127c56f84210e4a5c6c6de8a910a261684ac08a171a8a111c034861f056628bc53288fb0b061b1c2e882dc800300340058007000a004c004800f0366008c00b800103ee2eec0a687bb1e52050a007c00d000a002c01180170042003a00bc013004a002400c8007020a008c00d800b000e005c0d98023003a003c05a82ba803b00340038005004a00e400c8009020a2eec0fb8e63067a5a6c0578feb154a125c24c844f08a22a440b29308802f004c01280090032001c0078023003a002c0618e11095602b401980e1002e) (ReplayFast.packedGroup 3 0x5456f8dbd000500560048019000e0be400740038016001400680390032009400480070022003c00a80170836130c0a6804f03ee1eec8118f4303021ad400182e10bf20b4200bc005001a0064004800b000e0494008804f03ee00040c989871e02050a008c005001a001c0098009004a00e400c800f0002064c5dd810505d600440d9826f07921c94038971a802300340038005004a00640048017020a003c00081931776130c0a682c700362b4c56a8acd1efa3d8454a8d8b266e462414f8d45002224340f885f305ae025200dc0070032003400280390012009400b82eb020a003c5dd8f852b021adc35a800326ae)) (q (ReplayFast.packedGroup 2 0x1b9c404861f00161d0c3a287e701ae007a005c00d000a001c00480250032004c001800103262eec00781390d621c9424f898704de00440a680c503ee1eec9978ad51ec2441454a80f90dfe1bf402687f306ca0252001c00d001600140038013001200045dd8011029a013c0fb87bb000606cc24983c88007) (q (ReplayFast.packedGroup 1 0x945dd80010326003c00181390c1e1ac499780f90e4a2b4c56a8acd0dfa1bfc252849f04de290c7b08d8b05be1dac4c38011018a05340fb87bb220a) (ReplayFast.packedGroup 0 0x68005000e002400c80390026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h44 h58 h59 h61 h63 h64 h100 h107 h122 h125 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2749 u113 113),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3617,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1414,Z4048,Z1414,Z1414⟩,Z2039⟩,⟨⟨(R u7 Z286 7),Z2845,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3783,Z972,Z972⟩,⟨Z1530,Z4117,Z1530,Z1530⟩,Z2278⟩,⟨⟨Z478,(R u125 Z3193 125),Z478,Z478⟩,⟨Z1105,Z3911,Z1105,Z1105⟩,Z1638,(R u63 Z2399 63)⟩,⟨⟨(R u6 Z653 6),Z3427,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1295 u58 58),Z3980,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1869,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2770,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3654,Z873,Z873⟩,⟨Z1433,(R Z4065 u100 100),Z1433,Z1433⟩,Z2117⟩,⟨⟨(R u71 Z313 71),(R Z2884 u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3825,Z999,Z999⟩,⟨(R u63 Z1549 63),Z4135,(R u63 Z1549 63),(R u63 Z1549 63)⟩,(R u125 Z2318 125)⟩,⟨⟨Z528,Z3306,Z528,Z528⟩,⟨(R u71 Z1148 71),Z3927,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1693,Z2471⟩,⟨⟨(R u7 Z695 7),Z3496,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1344 u59 59),(R Z3996 u107 107),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1914 6),Z2653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2794,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3708,Z902,Z902⟩,⟨Z1487,Z4082,Z1487,Z1487⟩,(R u44 Z2175 44)⟩,⟨⟨(R u1 Z383 1),Z2908,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,Z3861,Z1035,Z1035⟩,⟨(R Z1586 u127 127),Z4154,(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2345⟩,⟨⟨(R Z576 u108 108),Z3327,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1186,Z3946,Z1186,Z1186⟩,(R Z1743 u100 100),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z732 71),Z3534,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1377,Z4012,Z1377,Z1377⟩,(R u70 Z1951 70),Z2675⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u63 Z2814 63),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z937,Z3742,Z937,Z937⟩,⟨Z1510,Z4099,Z1510,Z1510⟩,(R u44 Z2234 44)⟩,⟨⟨Z442,(R u125 (R u121 Z3136 121) 125),Z442,Z442⟩,⟨(R u6 Z1071 6),Z3883,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1620,Z2371⟩,⟨⟨Z616,Z3382,Z616,Z616⟩,⟨(R u57 Z1226 57),Z3962,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1797 u100 100) u107 107),Z2586⟩,⟨⟨Z778,Z3581,Z778,Z778⟩,⟨Z1393,Z4030,Z1393,Z1393⟩,(R u71 Z1994 71),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3627,Z845,Z845⟩,⟨Z1418,Z4052,Z1418,Z1418⟩,(R Z2060 u100 100)⟩,⟨⟨(R u7 Z295 7),(R Z2858 u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z976,Z3789,Z976,Z976⟩,⟨Z1534,Z4121,Z1534,Z1534⟩,Z2285⟩,⟨⟨Z490,(R u63 Z3231 63),Z490,Z490⟩,⟨(R u7 Z1118 7),(R Z3915 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1647 1),Z2412⟩,⟨⟨(R u70 Z667 70),Z3445,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z3984,Z1312,Z1312⟩,Z1879,Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2780,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3663,Z880,Z880⟩,⟨(R Z1450 u61 61),Z4069,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2124⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2891,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3829,Z1003,Z1003⟩,⟨Z1555,Z4140,Z1555,Z1555⟩,Z2330⟩,⟨⟨Z538,Z3310,Z538,Z538⟩,⟨(R u71 Z1155 71),Z3931,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1705,(R Z2482 u108 108)⟩,⟨⟨(R u7 Z703 7),Z3505,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1348 u59 59),Z4000,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1921 6),Z2657⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z3719,Z911,Z911⟩,⟨Z1492,Z4086,Z1492,Z1492⟩,Z2183⟩,⟨⟨(R u65 Z396 65),(R u57 Z2926 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3866,Z1048,Z1048⟩,⟨Z1601,Z4159,Z1601,Z1601⟩,Z2355⟩,⟨⟨Z580,Z3335,Z580,Z580⟩,⟨Z1196,Z3950,Z1196,Z1196⟩,Z1747,Z2541⟩,⟨⟨Z745,Z3551,Z745,Z745⟩,⟨Z1381,Z4018,Z1381,Z1381⟩,(R u7 Z1965 7),Z2682⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2819,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z3756,Z947,Z947⟩,⟨Z1514,(R Z4104 u100 100),Z1514,Z1514⟩,(R u44 Z2238 44)⟩,⟨⟨Z453,(R u125 (R u121 Z3149 121) 125),Z453,Z453⟩,⟨(R u6 Z1077 6),Z3896,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1625,Z2379⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1234 57),Z3966,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u44 Z1804 44),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z787,Z3591,Z787,Z787⟩,⟨Z1402,Z4035,Z1402,Z1402⟩,(R u71 Z2002 71),Z2710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3639,Z854,Z854⟩,⟨Z1422,Z4056,Z1422,Z1422⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z301 71),Z2863,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z980,Z3803,Z980,Z980⟩,⟨Z1539,(R Z4126 u107 107),Z1539,Z1539⟩,(R Z2297 u61 61)⟩,⟨⟨Z501,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z501,Z501⟩,⟨(R u7 Z1126 7),(R Z3919 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1656 1),(R u44 Z2436 44)⟩,⟨⟨(R u70 Z676 70),Z3470,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3988,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1884,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2785,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3675,Z889,Z889⟩,⟨(R Z1454 u61 61),Z4073,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1019,Z3835,Z1019,Z1019⟩,⟨Z1565,Z4144,Z1565,Z1565⟩,Z2335⟩,⟨⟨Z548,(R Z3314 u127 127),Z548,Z548⟩,⟨Z1168,Z3935,Z1168,Z1168⟩,Z1716,(R Z2486 u108 108)⟩,⟨⟨(R u71 Z717 71),Z3512,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1365,Z4004,Z1365,Z1365⟩,Z1926,Z2661⟩⟩,⟨⟨⟨Z188,Z2805,Z188,Z188⟩,⟨Z921,Z3726,Z921,Z921⟩,⟨Z1497,Z4091,Z1497,Z1497⟩,(R u44 Z2226 44)⟩,⟨⟨Z421,Z3052,Z421,Z421⟩,⟨(R Z1055 u69 69),Z3875,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R Z1612 u64 64),Z4165,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2359⟩,⟨⟨Z596,Z3352,Z596,Z596⟩,⟨Z1207,Z3954,Z1207,Z1207⟩,Z1754,(R Z2562 u58 58)⟩,⟨⟨Z758,Z3568,Z758,Z758⟩,⟨Z1385,(R Z4022 u107 107),Z1385,Z1385⟩,(R u7 Z1973 7),Z2691⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u63 Z2824 63),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3765,Z951,Z951⟩,⟨Z1519,(R Z4108 u100 100),Z1519,Z1519⟩,(R u44 Z2242 44)⟩,⟨⟨Z460,Z3178,Z460,Z460⟩,⟨(R u70 Z1091 70),Z3903,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1629,(R u63 Z2385 63)⟩,⟨⟨(R u6 Z638 6),Z3408,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1277,Z3970,Z1277,Z1277⟩,(R u44 Z1814 44),Z2601⟩,⟨⟨(R u1 Z798 1),Z3602,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1406,Z4039,Z1406,Z1406⟩,Z2011,(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3645,Z863,Z863⟩,⟨Z1427,Z4060,Z1427,Z1427⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z309 71),(R Z2880 u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z990,Z3816,Z990,Z990⟩,⟨(R u63 Z1544 63),(R Z4130 u107 107),(R u63 Z1544 63),(R u63 Z1544 63)⟩,(R Z2302 u61 61)⟩,⟨⟨(R Z522 u107 107),Z3302,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1139 71),Z3923,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1670 65),(R u44 Z2446 44)⟩,⟨⟨Z686,Z3488,Z686,Z686⟩,⟨Z1328,(R Z3992 u100 100),Z1328,Z1328⟩,(R Z1902 u69 69),Z2649⟩⟩,⟨⟨⟨Z88,Z2790,Z88,Z88⟩,⟨Z896,Z3690,Z896,Z896⟩,⟨Z1481,(R Z4078 u100 100),Z1481,Z1481⟩,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨(R u1 Z373 1),Z2903,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z3854,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨(R Z1582 u127 127),Z4149,(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2340⟩,⟨⟨Z564,Z3320,Z564,Z564⟩,⟨Z1176,Z3941,Z1176,Z1176⟩,Z1727,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z726 71),Z3519,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1373 u123 123),Z4008,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1946 70),Z2665⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2810,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z929,Z3733,Z929,Z929⟩,⟨Z1505,Z4095,Z1505,Z1505⟩,(R u44 Z2230 44)⟩,⟨⟨Z431,(R (R Z3100 u122 122) u123 123),Z431,Z431⟩,⟨(R u6 Z1063 6),Z3879,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1616,Z2366⟩,⟨⟨Z607,Z3375,Z607,Z607⟩,⟨Z1214,Z3958,Z1214,Z1214⟩,Z1769,(R Z2567 u58 58)⟩,⟨⟨Z771,Z3574,Z771,Z771⟩,⟨Z1389,Z4026,Z1389,Z1389⟩,Z1979,(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2836,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z962,Z3775,Z962,Z962⟩,⟨Z1525,(R Z4113 u107 107),Z1525,Z1525⟩,(R u44 Z2247 44)⟩,⟨⟨Z469,(R (R Z3182 u61 61) u64 64),Z469,Z469⟩,⟨(R u70 Z1099 70),Z3907,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1634,(R u63 Z2392 63)⟩,⟨⟨(R u6 Z647 6),Z3417,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1291 u58 58),Z3974,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1858,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z808 1),Z3613,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1410,Z4043,Z1410,Z1410⟩,Z2025,(R Z2726 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3619,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1415,Z4049,Z1415,Z1415⟩,Z2045⟩,⟨⟨(R u7 Z287 7),(R Z2853 u127 127),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3784,Z973,Z973⟩,⟨Z1531,Z4118,Z1531,Z1531⟩,Z2280⟩,⟨⟨Z480,(R u125 Z3194 125),Z480,Z480⟩,⟨Z1110,Z3912,Z1110,Z1110⟩,Z1639,(R u63 Z2401 63)⟩,⟨⟨Z656,Z3434,Z656,Z656⟩,⟨Z1306,Z3981,Z1306,Z1306⟩,(R Z1874 u5 5),Z2626⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3656,Z875,Z875⟩,⟨Z1439,Z4066,Z1439,Z1439⟩,(R u44 Z2118 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2885 u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3826,Z1000,Z1000⟩,⟨(R u63 Z1550 63),Z4136,(R u63 Z1550 63),(R u63 Z1550 63)⟩,(R u125 Z2322 125)⟩,⟨⟨(R u44 Z531 44),Z3307,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u71 Z1150 71),Z3928,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1696,Z2475⟩,⟨⟨(R u7 Z697 7),Z3498,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1345 u59 59),Z3997,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1915 6),Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2796,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3710,Z903,Z903⟩,⟨Z1488,Z4083,Z1488,Z1488⟩,(R u44 Z2177 44)⟩,⟨⟨(R u1 Z385 1),Z2909,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1037,Z3862,Z1037,Z1037⟩,⟨Z1587,Z4155,Z1587,Z1587⟩,Z2346⟩,⟨⟨(R Z577 u108 108),Z3328,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1187,Z3947,Z1187,Z1187⟩,Z1744,(R u57 Z2505 57)⟩,⟨⟨Z735,Z3545,Z735,Z735⟩,⟨Z1378,Z4015,Z1378,Z1378⟩,Z1952,Z2677⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u63 Z2815 63),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z3746,Z939,Z939⟩,⟨Z1511,Z4100,Z1511,Z1511⟩,(R u44 Z2235 44)⟩,⟨⟨Z443,(R u125 (R u121 Z3137 121) 125),Z443,Z443⟩,⟨(R u6 Z1073 6),Z3884,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1621,Z2372⟩,⟨⟨Z618,Z3384,Z618,Z618⟩,⟨(R u57 Z1229 57),Z3963,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1800,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z781,Z3582,Z781,Z781⟩,⟨Z1394,Z4032,Z1394,Z1394⟩,(R u71 Z1997 71),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3632,Z847,Z847⟩,⟨Z1419,(R Z4053 u107 107),Z1419,Z1419⟩,(R Z2063 u100 100)⟩,⟨⟨(R u7 Z296 7),Z2859,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z977,Z3791,Z977,Z977⟩,⟨Z1535,(R Z4123 u107 107),Z1535,Z1535⟩,Z2287⟩,⟨⟨Z493,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z493,Z493⟩,⟨(R u7 Z1120 7),(R Z3916 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1649 1),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u70 Z670 70),Z3446,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3985,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1880,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2782,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3665,Z882,Z882⟩,⟨(R Z1451 u61 61),Z4070,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2126⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2894,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3830,Z1004,Z1004⟩,⟨Z1561,Z4141,Z1561,Z1561⟩,Z2332⟩,⟨⟨(R u44 Z540 44),(R Z3311 u127 127),(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u71 Z1156 71),Z3932,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1707,(R Z2483 u108 108)⟩,⟨⟨(R u7 Z704 7),Z3508,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1353,Z4001,Z1353,Z1353⟩,(R u6 Z1923 6),Z2658⟩⟩,⟨⟨⟨Z161,Z2802,Z161,Z161⟩,⟨Z913,Z3721,Z913,Z913⟩,⟨Z1493,Z4087,Z1493,Z1493⟩,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3868,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R Z1609 u64 64),Z4160,(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2356⟩,⟨⟨Z583,Z3337,Z583,Z583⟩,⟨Z1198,Z3951,Z1198,Z1198⟩,Z1749,Z2542⟩,⟨⟨Z749,Z3563,Z749,Z749⟩,⟨Z1382,Z4019,Z1382,Z1382⟩,(R u7 Z1967 7),Z2684⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u63 Z2820 63),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z3757,Z948,Z948⟩,⟨Z1516,(R Z4105 u100 100),Z1516,Z1516⟩,(R u44 Z2239 44)⟩,⟨⟨Z454,(R u125 (R u121 Z3150 121) 125),Z454,Z454⟩,⟨Z1079,Z3897,Z1079,Z1079⟩,Z1626,Z2380⟩,⟨⟨(R Z630 u69 69),Z3390,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u57 Z1235 57),Z3967,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1806,(R Z2593 u122 122)⟩,⟨⟨Z789,Z3593,Z789,Z789⟩,⟨Z1403,(R Z4036 u100 100),Z1403,Z1403⟩,(R u71 Z2003 71),Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3641,Z856,Z856⟩,⟨Z1423,Z4057,Z1423,Z1423⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z302 71),Z2865,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z3805,Z982,Z982⟩,⟨Z1540,(R Z4127 u107 107),Z1540,Z1540⟩,(R Z2299 u61 61)⟩,⟨⟨Z503,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z503,Z503⟩,⟨(R u7 Z1127 7),(R Z3920 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1658 1),Z2437⟩,⟨⟨(R u70 Z677 70),Z3472,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1321 u122 122),Z3989,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1886,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2786,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3680,Z892,Z892⟩,⟨(R u125 Z1458 125),Z4074,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2899,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1022,Z3837,Z1022,Z1022⟩,⟨Z1566,Z4145,Z1566,Z1566⟩,Z2336⟩,⟨⟨Z554,Z3317,Z554,Z554⟩,⟨Z1170,Z3936,Z1170,Z1170⟩,Z1718,(R Z2487 u108 108)⟩,⟨⟨(R u71 Z720 71),Z3514,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4005,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2662⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2806,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z924,Z3729,Z924,Z924⟩,⟨Z1499,(R Z4092 u107 107),Z1499,Z1499⟩,(R u44 Z2227 44)⟩,⟨⟨Z424,(R (R (R Z3074 u58 58) u59 59) u64 64),Z424,Z424⟩,⟨(R Z1056 u69 69),Z3876,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1613 u64 64),Z2360⟩,⟨⟨Z599,Z3353,Z599,Z599⟩,⟨Z1210,(R Z3955 u100 100),Z1210,Z1210⟩,Z1760,(R Z2563 u58 58)⟩,⟨⟨Z760,Z3569,Z760,Z760⟩,⟨Z1386,Z4023,Z1386,Z1386⟩,(R u7 Z1974 7),(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2829,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z3767,Z952,Z952⟩,⟨Z1520,(R Z4109 u100 100),Z1520,Z1520⟩,(R u44 Z2243 44)⟩,⟨⟨Z463,(R (R (R Z3179 u58 58) u61 61) u64 64),Z463,Z463⟩,⟨(R u70 Z1093 70),Z3904,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1630,Z2386⟩,⟨⟨(R u6 Z641 6),Z3412,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1280,Z3971,Z1280,Z1280⟩,(R u44 Z1817 44),Z2607⟩,⟨⟨(R u1 Z802 1),Z3603,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1407,Z4040,Z1407,Z1407⟩,Z2017,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2766,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3651,Z866,Z866⟩,⟨Z1428,Z4061,Z1428,Z1428⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z310 71),(R Z2881 u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z995,Z3817,Z995,Z995⟩,⟨Z1545,Z4132,Z1545,Z1545⟩,(R u125 Z2305 125)⟩,⟨⟨(R Z525 u107 107),Z3303,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u71 Z1142 71),Z3924,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1673 65),(R u44 Z2448 44)⟩,⟨⟨(R u7 Z688 7),Z3489,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1330,Z3993,Z1330,Z1330⟩,Z1905,Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3696,Z897,Z897⟩,⟨Z1482,Z4079,Z1482,Z1482⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z376 1),Z2904,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1030 u5 5),Z3858,(R Z1030 u5 5),(R Z1030 u5 5)⟩,⟨(R Z1583 u127 127),Z4150,(R Z1583 u127 127),(R Z1583 u127 127)⟩,Z2341⟩,⟨⟨Z565,Z3321,Z565,Z565⟩,⟨Z1178,Z3943,Z1178,Z1178⟩,Z1736,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z727 71),Z3521,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4009,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2666⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u63 Z2811 63),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3735,Z931,Z931⟩,⟨Z1506,Z4096,Z1506,Z1506⟩,(R u44 Z2231 44)⟩,⟨⟨Z433,(R (R (R Z3101 u108 108) u122 122) u123 123),Z433,Z433⟩,⟨(R u6 Z1065 6),Z3880,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1617,Z2367⟩,⟨⟨Z610,Z3376,Z610,Z610⟩,⟨(R u57 Z1220 57),(R Z3959 u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1784,Z2579⟩,⟨⟨Z772,Z3575,Z772,Z772⟩,⟨Z1390,Z4027,Z1390,Z1390⟩,(R u71 Z1988 71),(R Z2699 u100 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2838,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z964,Z3776,Z964,Z964⟩,⟨Z1526,Z4114,Z1526,Z1526⟩,(R u44 Z2248 44)⟩,⟨⟨Z472,(R (R Z3183 u58 58) u61 61),Z472,Z472⟩,⟨(R u70 Z1100 70),Z3908,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1635,(R u63 Z2394 63)⟩,⟨⟨(R u6 Z648 6),Z3418,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1292 u58 58),Z3975,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1860,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z809 1),Z3614,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1411,Z4044,Z1411,Z1411⟩,Z2028,(R u125 Z2728 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3620,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1416,Z4050,Z1416,Z1416⟩,Z2051⟩,⟨⟨(R u7 Z292 7),(R Z2854 u127 127),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z974,Z3786,Z974,Z974⟩,⟨Z1532,Z4119,Z1532,Z1532⟩,Z2281⟩,⟨⟨Z484,Z3200,Z484,Z484⟩,⟨(R u7 Z1113 7),Z3913,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1640,Z2404⟩,⟨⟨(R u70 Z661 70),Z3441,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1307,Z3982,Z1307,Z1307⟩,(R Z1875 u5 5),Z2627⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3658,Z876,Z876⟩,⟨Z1440,(R Z4067 u107 107),Z1440,Z1440⟩,(R u44 Z2121 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2887,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3827,Z1001,Z1001⟩,⟨(R u63 Z1552 63),Z4137,(R u63 Z1552 63),(R u63 Z1552 63)⟩,(R Z2324 u105 105)⟩,⟨⟨Z532,Z3308,Z532,Z532⟩,⟨(R u71 Z1152 71),Z3929,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1699,Z2476⟩,⟨⟨(R u7 Z700 7),Z3500,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1346 u59 59),Z3998,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1918 6),Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3716,Z905,Z905⟩,⟨Z1490,Z4084,Z1490,Z1490⟩,(R u44 Z2179 44)⟩,⟨⟨(R u1 Z386 1),Z2910,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1039,Z3863,Z1039,Z1039⟩,⟨Z1592,Z4156,Z1592,Z1592⟩,Z2348⟩,⟨⟨(R Z578 u108 108),Z3331,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1189,Z3948,Z1189,Z1189⟩,(R Z1745 u100 100),(R u57 Z2506 57)⟩,⟨⟨Z739,Z3546,Z739,Z739⟩,⟨Z1379,Z4016,Z1379,Z1379⟩,Z1958,Z2678⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u63 Z2817 63),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,Z3749,Z942,Z942⟩,⟨Z1512,(R Z4102 u100 100),Z1512,Z1512⟩,(R u44 Z2236 44)⟩,⟨⟨Z450,(R u125 (R u121 Z3138 121) 125),Z450,Z450⟩,⟨(R u6 Z1074 6),Z3886,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1622,Z2374⟩,⟨⟨Z619,Z3385,Z619,Z619⟩,⟨(R u57 Z1231 57),Z3964,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u44 Z1801 44),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z784,Z3585,Z784,Z784⟩,⟨Z1395,Z4033,Z1395,Z1395⟩,(R u71 Z1999 71),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3633,Z849,Z849⟩,⟨Z1420,Z4054,Z1420,Z1420⟩,(R u57 Z2067 57)⟩,⟨⟨(R u7 Z297 7),Z2860,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z3792,Z978,Z978⟩,⟨Z1537,(R Z4124 u107 107),Z1537,Z1537⟩,Z2289⟩,⟨⟨Z495,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z495,Z495⟩,⟨(R u7 Z1122 7),Z3917,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1650 1),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u70 Z673 70),Z3456,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3986,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1881,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2783,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3668,Z884,Z884⟩,⟨(R Z1452 u61 61),Z4071,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u44 Z2128 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2895,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1009,Z3832,Z1009,Z1009⟩,⟨Z1562,Z4142,Z1562,Z1562⟩,Z2333⟩,⟨⟨(R u44 Z542 44),(R Z3312 u127 127),(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1158,Z3933,Z1158,Z1158⟩,Z1710,(R Z2484 u108 108)⟩,⟨⟨(R u7 Z706 7),Z3509,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1354,Z4002,Z1354,Z1354⟩,(R u6 Z1924 6),Z2659⟩⟩,⟨⟨⟨Z162,Z2803,Z162,Z162⟩,⟨Z916,Z3722,Z916,Z916⟩,⟨Z1494,Z4088,Z1494,Z1494⟩,(R u44 Z2224 44)⟩,⟨⟨(R u65 Z405 65),(R u57 Z2928 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z3873,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R Z1610 u64 64),Z4162,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2357⟩,⟨⟨Z587,Z3339,Z587,Z587⟩,⟨Z1200,Z3952,Z1200,Z1200⟩,Z1751,Z2548⟩,⟨⟨Z751,Z3564,Z751,Z751⟩,⟨Z1383,(R Z4020 u100 100),Z1383,Z1383⟩,(R u7 Z1968 7),Z2686⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u63 Z2821 63),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z949,Z3762,Z949,Z949⟩,⟨Z1517,(R Z4106 u100 100),Z1517,Z1517⟩,(R u44 Z2240 44)⟩,⟨⟨Z457,(R (R u125 Z3155 125) u127 127),Z457,Z457⟩,⟨(R u70 Z1086 70),Z3900,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1627,Z2381⟩,⟨⟨Z633,Z3405,Z633,Z633⟩,⟨Z1269,Z3968,Z1269,Z1269⟩,(R u44 Z1810 44),Z2594⟩,⟨⟨Z792,Z3595,Z792,Z792⟩,⟨Z1404,Z4037,Z1404,Z1404⟩,(R u71 Z2004 71),Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3642,Z858,Z858⟩,⟨Z1425,Z4058,Z1425,Z1425⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z303 71),Z2871,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z3806,Z984,Z984⟩,⟨(R u63 Z1541 63),(R Z4128 u107 107),(R u63 Z1541 63),(R u63 Z1541 63)⟩,(R Z2300 u61 61)⟩,⟨⟨Z506,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z506,Z506⟩,⟨(R u7 Z1129 7),Z3921,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1659 1),Z2439⟩,⟨⟨(R u70 Z679 70),Z3477,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1322,Z3990,Z1322,Z1322⟩,(R Z1900 u69 69),Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2787,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3684,Z894,Z894⟩,⟨(R u125 Z1463 125),Z4075,(R u125 Z1463 125),(R u125 Z1463 125)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨Z368,Z2901,Z368,Z368⟩,⟨(R Z1025 u5 5),Z3839,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1571,Z4147,Z1571,Z1571⟩,Z2337⟩,⟨⟨Z555,Z3318,Z555,Z555⟩,⟨Z1172,Z3939,Z1172,Z1172⟩,Z1724,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z721 71),Z3515,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4006,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1940 70),Z2663⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2807,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z926,Z3730,Z926,Z926⟩,⟨Z1500,Z4093,Z1500,Z1500⟩,(R u44 Z2228 44)⟩,⟨⟨Z427,Z3096,Z427,Z427⟩,⟨Z1057,Z3877,Z1057,Z1057⟩,Z1614,Z2361⟩,⟨⟨(R Z601 u5 5),Z3372,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1212,(R Z3956 u100 100),Z1212,Z1212⟩,Z1763,(R Z2565 u58 58)⟩,⟨⟨Z761,Z3570,Z761,Z761⟩,⟨Z1387,Z4024,Z1387,Z1387⟩,(R u7 Z1976 7),(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2833,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,Z3769,Z953,Z953⟩,⟨Z1522,(R Z4110 u100 100),Z1522,Z1522⟩,(R u44 Z2244 44)⟩,⟨⟨Z466,(R (R (R Z3180 u58 58) u61 61) u64 64),Z466,Z466⟩,⟨(R u70 Z1095 70),Z3905,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1632,(R u63 Z2388 63)⟩,⟨⟨(R u6 Z642 6),Z3413,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1281,Z3972,Z1281,Z1281⟩,Z1822,Z2610⟩,⟨⟨(R u1 Z804 1),Z3608,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1408,Z4041,Z1408,Z1408⟩,Z2019,(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3652,Z868,Z868⟩,⟨Z1430,Z4063,Z1430,Z1430⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z311 71),Z2882,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z996,Z3823,Z996,Z996⟩,⟨Z1546,Z4133,Z1546,Z1546⟩,(R u125 Z2310 125)⟩,⟨⟨(R Z526 u107 107),Z3304,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u71 Z1144 71),Z3925,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1679 65),(R Z2459 u64 64)⟩,⟨⟨(R u7 Z691 7),Z3491,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1336,Z3994,Z1336,Z1336⟩,(R u6 Z1909 6),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3701,Z898,Z898⟩,⟨Z1485,(R Z4080 u107 107),Z1485,Z1485⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u1 Z377 1),Z2906,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1031,Z3859,Z1031,Z1031⟩,⟨(R Z1584 u127 127),Z4151,(R Z1584 u127 127),(R Z1584 u127 127)⟩,Z2342⟩,⟨⟨Z574,Z3323,Z574,Z574⟩,⟨Z1181,Z3944,Z1181,Z1181⟩,(R Z1741 u100 100),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z729 71),Z3522,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1375,Z4010,Z1375,Z1375⟩,(R u70 Z1949 70),Z2667⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2812,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z933,Z3737,Z933,Z933⟩,⟨Z1508,Z4097,Z1508,Z1508⟩,(R u44 Z2232 44)⟩,⟨⟨Z437,(R (R (R Z3102 u108 108) u122 122) u123 123),Z437,Z437⟩,⟨(R u6 Z1067 6),Z3881,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1618,Z2368⟩,⟨⟨Z612,Z3378,Z612,Z612⟩,⟨(R u57 Z1223 57),(R Z3960 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1794 u100 100) u107 107),Z2580⟩,⟨⟨Z775,Z3577,Z775,Z775⟩,⟨Z1391,Z4028,Z1391,Z1391⟩,(R u71 Z1991 71),Z2700⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2839,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z966,Z3778,Z966,Z966⟩,⟨Z1528,Z4115,Z1528,Z1528⟩,(R u44 Z2249 44)⟩,⟨⟨Z474,(R u125 Z3187 125),Z474,Z474⟩,⟨(R u70 Z1102 70),Z3909,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1636,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z650 6),Z3424,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1293 u58 58),Z3976,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1863,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z811 1),Z3615,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1412,Z4045,Z1412,Z1412⟩,Z2033,(R u125 Z2735 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2755,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3623,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1417,(R Z4051 u100 100),Z1417,Z1417⟩,(R Z2059 u100 100)⟩,⟨⟨(R u7 Z294 7),(R Z2856 u127 127),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z975,Z3787,Z975,Z975⟩,⟨Z1533,Z4120,Z1533,Z1533⟩,Z2283⟩,⟨⟨Z486,(R Z3210 u122 122),Z486,Z486⟩,⟨(R u7 Z1116 7),Z3914,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨(R u70 Z664 70),Z3443,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1309,Z3983,Z1309,Z1309⟩,(R Z1876 u5 5),Z2630⟩⟩,⟨⟨⟨Z35,Z2777,Z35,Z35⟩,⟨Z878,Z3661,Z878,Z878⟩,⟨Z1442,Z4068,Z1442,Z1442⟩,Z2122⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2888,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3828,Z1002,Z1002⟩,⟨(R u63 Z1553 63),Z4138,(R u63 Z1553 63),(R u63 Z1553 63)⟩,Z2329⟩,⟨⟨(R u44 Z534 44),Z3309,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u71 Z1153 71),Z3930,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1701,Z2477⟩,⟨⟨(R u7 Z701 7),Z3501,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1347 u59 59),Z3999,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1920 6),Z2656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2800,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z3718,Z907,Z907⟩,⟨Z1491,Z4085,Z1491,Z1491⟩,Z2181⟩,⟨⟨Z391,Z2911,Z391,Z391⟩,⟨Z1045,Z3864,Z1045,Z1045⟩,⟨Z1598,Z4158,Z1598,Z1598⟩,Z2351⟩,⟨⟨(R Z579 u108 108),Z3333,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1194,Z3949,Z1194,Z1194⟩,Z1746,Z2511⟩,⟨⟨Z742,Z3550,Z742,Z742⟩,⟨Z1380,Z4017,Z1380,Z1380⟩,(R u7 Z1962 7),Z2680⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2818,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z945,Z3752,Z945,Z945⟩,⟨Z1513,(R (R Z4103 u100 100) u107 107),Z1513,Z1513⟩,(R u44 Z2237 44)⟩,⟨⟨Z451,(R u125 (R u121 Z3148 121) 125),Z451,Z451⟩,⟨(R u6 Z1076 6),Z3895,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1623,Z2377⟩,⟨⟨(R Z627 u69 69),Z3386,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1232 57),Z3965,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1803,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z786,Z3589,Z786,Z786⟩,⟨Z1400,Z4034,Z1400,Z1400⟩,(R u71 Z2000 71),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,Z3635,Z850,Z850⟩,⟨Z1421,Z4055,Z1421,Z1421⟩,(R u57 Z2070 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2862,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z3801,Z979,Z979⟩,⟨(R u63 Z1538 63),(R Z4125 u107 107),(R u63 Z1538 63),(R u63 Z1538 63)⟩,Z2294⟩,⟨⟨Z496,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z496,Z496⟩,⟨(R u7 Z1124 7),Z3918,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1653 1),Z2435⟩,⟨⟨(R u70 Z674 70),Z3469,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3987,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1883,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2784,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3670,Z886,Z886⟩,⟨(R Z1453 u61 61),Z4072,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2130 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z3833,Z1013,Z1013⟩,⟨Z1563,Z4143,Z1563,Z1563⟩,Z2334⟩,⟨⟨(R u44 Z543 44),(R Z3313 u127 127),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1163,Z3934,Z1163,Z1163⟩,Z1715,Z2485⟩,⟨⟨(R u71 Z714 71),Z3510,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1356,Z4003,Z1356,Z1356⟩,(R u6 Z1925 6),Z2660⟩⟩,⟨⟨⟨Z163,Z2804,Z163,Z163⟩,⟨Z919,Z3725,Z919,Z919⟩,⟨Z1496,(R Z4090 u100 100),Z1496,Z1496⟩,(R u44 Z2225 44)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1054 u69 69),Z3874,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R Z1611 u64 64),Z4163,(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2358⟩,⟨⟨Z590,Z3341,Z590,Z590⟩,⟨Z1204,Z3953,Z1204,Z1204⟩,Z1752,Z2560⟩,⟨⟨Z755,Z3566,Z755,Z755⟩,⟨Z1384,Z4021,Z1384,Z1384⟩,(R u7 Z1971 7),Z2688⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u63 Z2823 63),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z3763,Z950,Z950⟩,⟨Z1518,(R Z4107 u100 100),Z1518,Z1518⟩,(R u44 Z2241 44)⟩,⟨⟨Z459,Z3158,Z459,Z459⟩,⟨(R u70 Z1089 70),Z3901,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1628,Z2382⟩,⟨⟨(R u6 Z635 6),Z3407,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1274,Z3969,Z1274,Z1274⟩,Z1812,Z2595⟩,⟨⟨(R u1 Z795 1),Z3596,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1405,(R Z4038 u107 107),Z1405,Z1405⟩,Z2005,Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3644,Z860,Z860⟩,⟨Z1426,Z4059,Z1426,Z1426⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z308 71),Z2875,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3811,Z986,Z986⟩,⟨(R u63 Z1543 63),(R Z4129 u107 107),(R u63 Z1543 63),(R u63 Z1543 63)⟩,(R Z2301 u61 61)⟩,⟨⟨Z512,Z3301,Z512,Z512⟩,⟨(R u7 Z1130 7),Z3922,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1661,(R u44 Z2440 44)⟩,⟨⟨Z682,Z3483,Z682,Z682⟩,⟨Z1327,(R Z3991 u100 100),Z1327,Z1327⟩,(R Z1901 u69 69),Z2648⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2788,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3689,Z895,Z895⟩,⟨(R Z1475 u89 89),Z4077,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨(R u1 Z370 1),Z2902,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3841,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1572,Z4148,Z1572,Z1572⟩,Z2339⟩,⟨⟨Z556,Z3319,Z556,Z556⟩,⟨Z1174,Z3940,Z1174,Z1174⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z723 71),Z3517,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4007,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2664⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u63 Z2808 63),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z3732,Z928,Z928⟩,⟨Z1502,Z4094,Z1502,Z1502⟩,(R u44 Z2229 44)⟩,⟨⟨Z428,(R (R (R Z3099 u108 108) u122 122) u123 123),Z428,Z428⟩,⟨(R u6 Z1060 6),Z3878,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1615,Z2362⟩,⟨⟨(R Z602 u5 5),Z3373,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1213,Z3957,Z1213,Z1213⟩,Z1768,(R Z2566 u58 58)⟩,⟨⟨Z769,Z3572,Z769,Z769⟩,⟨Z1388,Z4025,Z1388,Z1388⟩,(R u7 Z1978 7),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2835,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z956,Z3771,Z956,Z956⟩,⟨Z1523,(R Z4111 u100 100),Z1523,Z1523⟩,(R u44 Z2245 44)⟩,⟨⟨Z468,(R (R (R Z3181 u58 58) u61 61) u64 64),Z468,Z468⟩,⟨(R u70 Z1097 70),Z3906,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1633,(R u63 Z2390 63)⟩,⟨⟨(R u6 Z644 6),Z3415,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1286,Z3973,Z1286,Z1286⟩,Z1857,Z2613⟩,⟨⟨(R u1 Z806 1),Z3610,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1409,Z4042,Z1409,Z1409⟩,Z2023,(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2768,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z3653,Z870,Z870⟩,⟨Z1431,Z4064,Z1431,Z1431⟩,Z2086⟩,⟨⟨(R u71 Z312 71),(R Z2883 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3824,Z998,Z998⟩,⟨(R u63 Z1547 63),Z4134,(R u63 Z1547 63),(R u63 Z1547 63)⟩,(R u125 Z2316 125)⟩,⟨⟨Z527,Z3305,Z527,Z527⟩,⟨(R u71 Z1146 71),Z3926,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1687 u105 105) u113 113),Z2470⟩,⟨⟨(R u7 Z694 7),Z3495,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1339,(R Z3995 u107 107),Z1339,Z1339⟩,(R u6 Z1912 6),Z2652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3707,Z900,Z900⟩,⟨Z1486,Z4081,Z1486,Z1486⟩,(R u44 Z2171 44)⟩,⟨⟨(R u1 Z379 1),Z2907,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z3860,Z1032,Z1032⟩,⟨(R Z1585 u127 127),Z4153,(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2343⟩,⟨⟨(R Z575 u108 108),Z3325,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1184,Z3945,Z1184,Z1184⟩,(R Z1742 u100 100),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1376,Z4011,Z1376,Z1376⟩,(R u70 Z1950 70),Z2674⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2813,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z935,Z3739,Z935,Z935⟩,⟨Z1509,Z4098,Z1509,Z1509⟩,(R u44 Z2233 44)⟩,⟨⟨Z440,(R (R Z3104 u108 108) u122 122),Z440,Z440⟩,⟨(R u6 Z1069 6),Z3882,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1619,Z2369⟩,⟨⟨Z613,Z3380,Z613,Z613⟩,⟨(R u57 Z1225 57),Z3961,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1796 u100 100) u107 107),Z2583⟩,⟨⟨Z777,Z3579,Z777,Z777⟩,⟨Z1392,Z4029,Z1392,Z1392⟩,(R u71 Z1993 71),Z2701⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2844,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z969,Z3780,Z969,Z969⟩,⟨Z1529,Z4116,Z1529,Z1529⟩,Z2276⟩,⟨⟨Z477,(R u125 Z3188 125),Z477,Z477⟩,⟨(R u70 Z1103 70),Z3910,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1637,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z651 6),Z3425,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1294 u58 58),Z3979,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1866,(R Z2619 u59 59)⟩,⟨⟨Z814,Z3616,Z814,Z814⟩,⟨Z1413,Z4046,Z1413,Z1413⟩,Z2034,(R u125 Z2740 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
