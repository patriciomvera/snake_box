import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3211529) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 117660629778496) (lf 7449468971) (lf 7449468971)) (lf 12101532530700077023240) (lf 140202833862863)) (node (node (lf 10330428900450345598996) (lf 3359035) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366442524820) (lf 7449731147) (lf 8121098345)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (lf 95507501207548606221221916) (lf 120960574849172) (lf 13577312605488510992464)) (node (node (lf 31338833174565) (lf 3506559) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744829) (lf 68725987057755) (lf 1153060608667254972))) (node (node (node (lf 1679517) (lf 3227925) (lf 1679517) (lf 1679517)) (node (lf 35737416622121) (lf 119860995244116) (lf 35737416622121) (lf 35737416622121)) (lf 128106595131529) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3522881) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703145) (lf 53331750412365) (lf 131957033337000)) (node (node (lf 35736342732825) (lf 3408231) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 123709622509781) (lf 9445818464107210014928)) (node (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545776) (lf 105181121517887267174711324) (lf 140203773386943))) (node (node (node (lf 29139004497941) (lf 3211553) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 139652607492186) (lf 132504104607919) (lf 132504104607919)) (lf 14698520779) (lf 141302345474257)) (node (node (lf 1286173) (lf 3490121) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 132505178579145) (lf 8389501005)) (node (node (lf 1008911880453079196) (lf 3482023) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 69823216705567) (lf 136904298930377) (lf 141303956185305)) (node (node (lf 102816082665643) (lf 109963242962996) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 139103053717661) (lf 141304224751857))) (node (node (node (lf 954862087519273109) (lf 3195179) (lf 954862087519273109) (lf 954862087519273109)) (lf 33538661834773) (lf 14832738507) (lf 7449665575)) (node (node (lf 12684894365) (lf 3473749) (lf 12684894365) (lf 12684894365)) (lf 35738222026805) (lf 51132995625029) (lf 69826572574767)) (node (node (lf 3557105701) (lf 3187075) (lf 3557105701) (lf 3557105701)) (lf 1581121) (lf 104576584825608357357961242) (lf 2072701)) (node (node (lf 11611234469) (lf 1966192) (lf 11611234469) (lf 11611234469)) (lf 5839069255) (lf 69825498701855) (lf 3162371)))) (node (node (node (node (lf 145138219417609) (lf 3244301) (lf 145138219417609) (lf 145138219417609)) (node (lf 11879702699) (lf 136352327729216) (lf 11879702699) (lf 11879702699)) (lf 128106595147973) (lf 122610245099679)) (node (node (lf 101715094462613) (lf 3522875) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 14027448523) (lf 8121032745)) (node (node (lf 14966595743) (lf 3440993) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 1540282755446358086) (lf 13577312604388730732592)) (node (node (lf 31338833158153) (lf 1245208) (lf 31338833158153) (lf 31338833158153)) (lf 106115691323553) (lf 51133398294557) (lf 69827243663455))) (node (node (node (lf 647199) (lf 3211543) (lf 647199) (lf 647199)) (node (lf 62125695672361) (lf 138552693194836) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769540) (lf 1585320401457348640)) (node (node (lf 1270046982769180699) (lf 3178821) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 136901614280873) (lf 62127843418185) (lf 1941707)) (node (node (lf 10625612834976808796184) (lf 3178861) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9298023808194401697964) (lf 123709622509769) (lf 9445818464106941382832)) (node (node (lf 101716705222793) (lf 109962437656616) (lf 101716705222793) (lf 101716705222793)) (lf 9445602263833815416992) (lf 123709890977949) (lf 1153061708313116862))) (node (node (node (lf 1243022086335823893) (lf 3309861) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 132504104607913) (lf 139653010145376) (lf 132504104607913) (lf 132504104607913)) (lf 5436448843) (lf 9445746397716005191888)) (node (node (lf 6241361947) (lf 3244363) (lf 6241361947) (lf 6241361947)) (lf 94905178124558541550600218) (lf 1080978823360118984) (lf 16175177933)) (node (node (lf 2885984291) (lf 3473779) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 9150593986187843240136) (lf 140754200363224)) (node (node (lf 102266259734699) (lf 123157382692916) (lf 102266259734699) (lf 102266259734699)) (lf 11953868503918762827842) (lf 9298167940976811278492) (lf 141304224686273))) (node (node (node (lf 152837887868951) (lf 3178801) (lf 152837887868951) (lf 152837887868951)) (lf 31339638464533) (lf 15906513101) (lf 196819561267238)) (node (node (lf 14832607389) (lf 3408215) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 1531274456545771588) (lf 17114734831)) (node (node (lf 11544101029) (lf 3375485) (lf 11544101029) (lf 11544101029)) (lf 35738356228129) (lf 122610379350219) (lf 1711436586065690716)) (node (node (lf 12685025453) (lf 105565599039546) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 69825364451407) (lf 3227907)))) (node (node (node (node (lf 11275534473) (lf 3162383) (lf 11275534473) (lf 11275534473)) (node (lf 11745452199) (lf 117661166649416) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 140202699579551)) (node (node (lf 88520954912905) (lf 3162431) (lf 88520954912905) (lf 88520954912905)) (lf 31339638497305) (lf 13893198023) (lf 62129453998121)) (node (node (lf 12819095703) (lf 3539297) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 12617996332616565440534) (lf 141303419363561)) (node (node (lf 89464347826477860678582280) (lf 116558433779736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557171361) (lf 68725987057749) (lf 1720444884832075870))) (node (node (node (lf 1695903) (lf 3424537) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126824) (lf 131955757547606) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8560262142083443769480) (lf 141302345490653)) (node (node (lf 12550643867) (lf 3162439) (lf 12550643867) (lf 12550643867)) (lf 136902151184537) (lf 12396716465226540220488) (lf 1663147)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808193998979228) (lf 119311441666201) (lf 679987)) (node (node (lf 8560118009301034123428) (lf 123156577386536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 139103053766861) (lf 141304359002337))) (node (node (node (lf 14295441557) (lf 3309863) (lf 14295441557) (lf 14295441557)) (node (lf 1080969475564863656) (lf 138555109113976) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 6241787981) (lf 9445746397715736690848)) (node (node (lf 4093878293) (lf 3178833) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 5839167571) (lf 139104396091597)) (node (node (lf 3422904355) (lf 3375481) (lf 3422904355) (lf 3422904355)) (lf 140200686117023) (lf 9150593986187843141784) (lf 1153058409375531192)) (node (node (lf 7315234859) (lf 139650057355316) (lf 7315234859) (lf 7315234859)) (lf 14228717765) (lf 53332690034775) (lf 141303956119745))) (node (node (node (lf 14429708439) (lf 3162419) (lf 14429708439) (lf 14429708439)) (lf 11363446580124630417428) (lf 8707854109071898132676) (lf 991337)) (node (node (lf 2214846487) (lf 3359067) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 1531274456545656852) (lf 140203907735727)) (node (node (lf 2751782947) (lf 3473789) (lf 2751782947) (lf 2751782947)) (lf 11806208975238779568176) (lf 122060556427466) (lf 1711436585126035516)) (node (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 1646665) (lf 105784551419033653416149022) (lf 3350935)))) (node (node (node (node (lf 630813) (lf 3293455) (lf 630813) (lf 630813)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (lf 128107132035269) (lf 9371954918371161129118)) (node (node (lf 7969714099905612644488) (lf 3375425) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023593) (lf 16040714439) (lf 132506789159081)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 122060287959190) (lf 132507057856689)) (node (node (lf 128104447402149) (lf 131951596797976) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728417) (lf 68725718556749) (lf 1720444884026638398))) (node (node (node (lf 1269909) (lf 3195163) (lf 1269909) (lf 1269909)) (node (lf 106114751783085) (lf 123159932829786) (lf 106114751783085) (lf 106114751783085)) (lf 1486230763086635074) (lf 141302345490593)) (node (node (lf 14698143899) (lf 3375433) (lf 14698143899) (lf 14698143899)) (lf 1116998273120764056) (lf 123709085573321) (lf 7584194637)) (node (node (lf 123708011454621) (lf 3375473) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956091) (lf 123709622493337) (lf 206716307046456)) (node (node (lf 8560118009301034107016) (lf 139649252048936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 123709890928797) (lf 141304358969537))) (node (node (node (lf 99516339658901) (lf 3457321) (lf 99516339658901) (lf 99516339658901)) (lf 1378133375302656034) (lf 7315628109) (lf 195720318353444)) (node (node (lf 10537361557) (lf 3342675) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 5839151171) (lf 8523751535)) (node (node (lf 3020202019) (lf 3473785) (lf 3020202019) (lf 3020202019)) (lf 1144019871287689390) (lf 67626341212251) (lf 8523833435)) (node (node (lf 4094009381) (lf 1736788) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 53332690001999) (lf 9482770506747171569856))) (node (node (node (lf 13745439023113) (lf 3473717) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447573) (lf 6376005711) (lf 7584161865)) (node (node (lf 4228112411) (lf 3277149) (lf 4228112411) (lf 4228112411)) (lf 68723839311917) (lf 120960776315076) (lf 1974385)) (node (node (lf 1376423) (lf 3383707) (lf 1376423) (lf 1376423)) (lf 11806208974138999439392) (lf 122060489179290) (lf 139104127525053)) (node (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 44535120453641) (lf 123710025195679) (lf 3514795))))) (node (node (node (node (node (lf 17314627618) (lf 3227913) (lf 17314627618) (lf 17314627618)) (node (lf 4228243495) (lf 119859653066816) (lf 4228243495) (lf 4228243495)) (lf 12101532530700077006856) (lf 140202833862815)) (node (node (lf 10330428900450345598984) (lf 3391803) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101167217803412) (lf 6375989319) (lf 7584161865)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (lf 95509714830349899919622172) (lf 990910679573102740) (lf 13577312605488510992432)) (node (node (lf 31339370061861) (lf 3539327) (lf 31339370061861) (lf 31339370061861)) (lf 106115691389105) (lf 53332555816989) (lf 139104060407996))) (node (node (node (lf 1679533) (lf 3277077) (lf 1679533) (lf 1679533)) (node (lf 62125695688745) (lf 123159530176596) (lf 62125695688745) (lf 62125695688745)) (lf 128107668971721) (lf 53332689952801)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 53331750412361) (lf 136355079848104)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971885) (lf 119311441764553) (lf 9445818464107210014896)) (node (node (lf 101716168319113) (lf 1376296) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595545760) (lf 123709890978005) (lf 140754603065566))) (node (node (node (lf 46731190542357) (lf 3277089) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 131956428636256) (lf 106114751766697) (lf 106114751766697)) (lf 14698537163) (lf 123709890896033)) (node (node (lf 2214830107) (lf 3539273) (lf 2214830107) (lf 2214830107)) (lf 94902964506261946789871642) (lf 132506252353741) (lf 8389500973)) (node (node (lf 1008911880453079192) (lf 3359091) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 11732417495893935505438) (lf 123709622395033) (lf 141303956185273)) (node (node (lf 11745468587) (lf 116560312827956) (lf 11745468587) (lf 11745468587)) (lf 5167980613) (lf 9298167940976811344076) (lf 141304224751841))) (node (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 15906480331) (lf 196819964198982)) (node (node (lf 14832378013) (lf 3490133) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 51132995624981) (lf 8523735119)) (node (node (lf 3557138469) (lf 3195259) (lf 3557138469) (lf 3557138469)) (lf 35738356260921) (lf 104576584825608357357895706) (lf 68727732019293)) (node (node (lf 12684992683) (lf 2031736) (lf 12684992683) (lf 12684992683)) (lf 5839052867) (lf 52232909938767) (lf 3187075)))) (node (node (node (node (lf 145140366901257) (lf 3260685) (lf 145140366901257) (lf 145140366901257)) (node (lf 11879702695) (lf 138551351017536) (lf 11879702695) (lf 11879702695)) (lf 110514274869385) (lf 140202699612367)) (node (node (lf 119307280507029) (lf 3178813) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542185) (lf 14027448519) (lf 7047028777)) (node (node (lf 10671579287) (lf 3473761) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 1540282755446358038) (lf 132507192107241)) (node (node (lf 89462576903014139050622984) (lf 102264782405656) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744817) (lf 68725718605901) (lf 69827243663423))) (node (node (node (lf 647215) (lf 3227927) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 139652204838996) (lf 62126769446957) (lf 62126769446957)) (lf 7969930299079227113608) (lf 12986944728738600452128)) (node (node (lf 1270064574955225115) (lf 3195205) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 136901614280857) (lf 62128917192781) (lf 1941675)) (node (node (lf 10625756967207516225564) (lf 3195245) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9298023808194401697948) (lf 136904298930391) (lf 9445818463007429755056)) (node (node (lf 128105521225897) (lf 116559507521576) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 121510733455565) (lf 140203706269886))) (node (node (node (lf 1243039678521868309) (lf 3162407) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 864788446912544936) (lf 136355548954736) (lf 864788446912544936) (lf 864788446912544936)) (lf 5167996997) (lf 8302034753247350751392)) (node (node (lf 2214830101) (lf 3260747) (lf 2214830101) (lf 2214830101)) (lf 94905178115550791936065562) (lf 1080987069898670284) (lf 16175177901)) (node (node (lf 3422855203) (lf 3506547) (lf 3422855203) (lf 3422855203)) (lf 106115691405471) (lf 8265118743802991411352) (lf 140754200363192)) (node (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 9298154428528259072156) (lf 141304224555201))) (node (node (node (lf 10671562903) (lf 3211569) (lf 10671562903) (lf 10671562903)) (lf 33538661720085) (lf 14832738501) (lf 1612349146718060582)) (node (node (lf 8117414157133615939732) (lf 3424599) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 1531274456545771540) (lf 16175194319)) (node (node (lf 12080971941) (lf 3391869) (lf 12080971941) (lf 12080971941)) (lf 35738356162593) (lf 122610379350171) (lf 1711436586065690684)) (node (node (lf 15906250925) (lf 109963645616186) (lf 15906250925) (lf 15906250925)) (lf 13826064583) (lf 69825364451359) (lf 3260675)))) (node (node (node (node (lf 13423018121) (lf 3211535) (lf 13423018121) (lf 13423018121)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 9371954918371161194702)) (node (node (lf 119307817394325) (lf 3277119) (lf 119307817394325) (lf 119307817394325)) (lf 66524279119913) (lf 14966972619) (lf 66527500509225)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 122609976533143) (lf 132507192074449)) (node (node (lf 89464347826477860678565896) (lf 117657945423896) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728441) (lf 53332555767837) (lf 1720444884832075838))) (node (node (node (lf 1695919) (lf 3490073) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678124) (lf 136353804124246) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 8560262142083443753096) (lf 123710025179345)) (node (node (lf 14698127515) (lf 3211591) (lf 14698127515) (lf 14698127515)) (lf 136901614182553) (lf 12396716473473078771788) (lf 130857723052202)) (node (node (lf 123708011454623) (lf 3162479) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 136903762043033) (lf 203417839091762)) (node (node (lf 8560081976655523119240) (lf 131952670539816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 139103053766813) (lf 141304359002305))) (node (node (node (lf 12147990677) (lf 3375401) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 139654620758136) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 9445746396616225063072)) (node (node (lf 6241361941) (lf 3211601) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 6107603027) (lf 139104396091565)) (node (node (lf 1351717) (lf 3408249) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 9150593986187708924056) (lf 8523849851)) (node (node (lf 3288703013) (lf 1523770) (lf 3288703013) (lf 3288703013)) (lf 14228750533) (lf 53332690034767) (lf 141303419248833))) (node (node (node (lf 117658348617879) (lf 3375413) (lf 117658348617879) (lf 117658348617879)) (lf 11363464594523139899412) (lf 1695823) (lf 860233)) (node (node (lf 4228128799) (lf 3391835) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 121510599237829) (lf 17114718415)) (node (node (lf 3154452519) (lf 3506557) (lf 3154452519) (lf 3154452519)) (lf 11806208975238779568160) (lf 122060556427418) (lf 141304224653533)) (node (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 123710025195735) (lf 3416479)))) (node (node (node (node (lf 630829) (lf 3326223) (lf 630829) (lf 630829)) (node (lf 16040583343) (lf 138551887888456) (lf 16040583343) (lf 16040583343)) (lf 114912455598217) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576596) (lf 3408193) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023577) (lf 16040845519) (lf 136904835670185)) (node (node (lf 35736342749209) (lf 3506533) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138589) (lf 118761685827734) (lf 141303419347153)) (node (node (lf 128105521160359) (lf 136349643374616) (lf 128105521160359) (lf 128105521160359)) (lf 106115288670369) (lf 68725718556701) (lf 14093884496544365527102))) (node (node (node (lf 1269911) (lf 3244315) (lf 1269911) (lf 1269911)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (lf 1486237360290627659) (lf 123709890961617)) (node (node (lf 120409073901723) (lf 3408201) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120665752) (lf 132505178595529) (lf 7584194605)) (node (node (lf 123708011454617) (lf 3408241) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956079) (lf 136903762026697) (lf 25233924152)) (node (node (lf 1400875) (lf 1474612) (lf 1400875) (lf 1400875)) (lf 4899512387) (lf 139103322218701) (lf 141304358904033))) (node (node (node (lf 117108525703317) (lf 3506473) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 100344827939109294114947140) (lf 195720049623076)) (node (node (lf 12684861595) (lf 3375445) (lf 12684861595) (lf 12684861595)) (lf 103366643761306) (lf 6107586627) (lf 7584211023)) (node (node (lf 3557072931) (lf 3506553) (lf 3557072931) (lf 3557072931)) (lf 1144019871287689374) (lf 51133398278171) (lf 8523833403)) (node (node (lf 7315234853) (lf 1753174) (lf 7315234853) (lf 7315234853)) (lf 4899528771) (lf 69825498701911) (lf 9482770506746634698944))) (node (node (node (lf 18143619768329) (lf 3506485) (lf 18143619768329) (lf 18143619768329)) (lf 101716973625493) (lf 7449747535) (lf 7584161833)) (node (node (lf 6375596059) (lf 3342685) (lf 6375596059) (lf 6375596059)) (lf 68723839311901) (lf 990910679573102740) (lf 62129856946257)) (node (node (lf 1425575) (lf 3408255) (lf 1425575) (lf 1425575)) (lf 106115691421881) (lf 1810525) (lf 140754468831452)) (node (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 123710025162959) (lf 3547567))))) (node (node (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 123158187999296) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 122610245099727)) (node (node (lf 10330428900450345582600) (lf 3440955) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103366241058964) (lf 7449731143) (lf 7584161833)) (node (node (lf 10805829783) (lf 3375457) (lf 10805829783) (lf 10805829783)) (lf 95509714816837451367415836) (lf 1761367) (lf 13577312605488510795824)) (node (node (lf 26940786647049) (lf 92369177608216) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389089) (lf 51133398294605) (lf 1153060608667254972))) (node (node (node (lf 13691617436) (lf 3326229) (lf 13691617436) (lf 13691617436)) (node (lf 62126769446959) (lf 131955623329876) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013001) (lf 53332555735073)) (node (node (lf 50031738724379) (lf 3391811) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 62128917192783) (lf 16040960203)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971869) (lf 136903762043093) (lf 8892402629997261095088)) (node (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 123709890977997) (lf 140754603065534))) (node (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 136354475212896) (lf 132503030833321) (lf 132503030833321)) (lf 119860593524939) (lf 141302345474209)) (node (node (lf 1946378261) (lf 3162443) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665770) (lf 132506252353737) (lf 13429788193594314162220)) (node (node (lf 1008911880453062808) (lf 3391859) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 11732696719620923834398) (lf 136904298930329) (lf 141303956054201)) (node (node (lf 12550774955) (lf 117659824472116) (lf 12550774955) (lf 12550774955)) (lf 5704851525) (lf 8265136760400524181660) (lf 141304224751809))) (node (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (lf 33538930286629) (lf 14027432133) (lf 196819964198950)) (node (node (lf 12684861589) (lf 3539285) (lf 12684861589) (lf 12684861589)) (lf 35738222026781) (lf 46734814781461) (lf 8523735087)) (node (node (lf 10773132750418941878306) (lf 3219847) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356260913) (lf 104576584816600607743361050) (lf 68727732019261)) (node (node (lf 15906218155) (lf 2064508) (lf 15906218155) (lf 15906218155)) (lf 5839118407) (lf 69825364451415) (lf 3195139)))) (node (node (node (node (lf 145140367032329) (lf 3293453) (lf 145140367032329) (lf 145140367032329)) (node (lf 12819243183) (lf 139650862661696) (lf 12819243183) (lf 12819243183)) (lf 119311039013063) (lf 140202699612319)) (node (node (lf 119307817394327) (lf 3277117) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542169) (lf 14966989007) (lf 66528037642313)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 1540278906820018198) (lf 141303419363565)) (node (node (lf 89464347826477860678582308) (lf 105563317338136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744801) (lf 68725718605853) (lf 69827243532351))) (node (node (node (lf 148439304618014) (lf 3277079) (lf 148439304618014) (lf 148439304618014)) (node (lf 62126769446953) (lf 119861129461846) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 1585320401457250336)) (node (node (lf 102815008792731) (lf 3227973) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 62128917192777) (lf 15906463915)) (node (node (lf 106113677910173) (lf 3244397) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401632412) (lf 123709622509721) (lf 1007699)) (node (node (lf 128105521160329) (lf 117659019165736) (lf 128105521160329) (lf 128105521160329)) (lf 5033730115) (lf 139103053766869) (lf 141304359002361))) (node (node (node (lf 1243039680132513813) (lf 3211559) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1080961229026328744) (lf 138554572243056) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 7315497035) (lf 9445746397716005191840)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (lf 94905178124557991190806554) (lf 1080987069898670280) (lf 16980484301)) (node (node (lf 2886000675) (lf 3539315) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 9150593986187843240088) (lf 140754200232120)) (node (node (lf 3020251173) (lf 136351522422836) (lf 3020251173) (lf 3020251173)) (lf 116561924391109) (lf 9298167940976408625308) (lf 141303956250849))) (node (node (node (lf 14429659287) (lf 3260721) (lf 14429659287) (lf 14429659287)) (lf 11363464596172608782372) (lf 15906480325) (lf 1908841)) (node (node (lf 1302559) (lf 3473751) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 1531270608053633044) (lf 16175194287)) (node (node (lf 12081004709) (lf 3416479) (lf 12081004709) (lf 12081004709)) (lf 35738222010417) (lf 121510733373595) (lf 1711436586065559612)) (node (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 14362935495) (lf 69825364418639) (lf 3285391)))) (node (node (node (node (lf 13423149193) (lf 3244303) (lf 13423149193) (lf 13423149193)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (lf 128106595147913) (lf 8265145767599913156766)) (node (node (lf 101715631349897) (lf 3309887) (lf 101715631349897) (lf 101715631349897)) (lf 66524279119897) (lf 16040714443) (lf 136905372803273)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 122060287959238) (lf 141303419347177)) (node (node (lf 97318121824421) (lf 119856968712216) (lf 97318121824421) (lf 97318121824421)) (lf 106115557105825) (lf 68725987057741) (lf 1720444884831944766))) (node (node (node (lf 13825851550) (lf 3522841) (lf 13825851550) (lf 13825851550)) (node (lf 11216124835161333661736) (lf 138552827412566) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1663051) (lf 141302345490649)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (lf 864792845361676440) (lf 114912858317001) (lf 1941613)) (node (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244527) (lf 123709622493385) (lf 2039929)) (node (node (lf 8560118005452542083208) (lf 136350717116456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11880072519325024026691) (lf 123709890928845) (lf 141304358969585))) (node (node (node (lf 14295474325) (lf 3408169) (lf 14295474325) (lf 14295474325)) (node (lf 3557187619) (lf 139654889193596) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 7315431461)) (node (node (lf 6241624093) (lf 3342673) (lf 6241624093) (lf 6241624093)) (lf 104466222637226) (lf 5704933443) (lf 1135039063399170220)) (node (node (lf 29139809902627) (lf 3424633) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 1794139) (lf 8389615707)) (node (node (lf 4094042157) (lf 1572928) (lf 4094042157) (lf 4094042157)) (lf 116561924391109) (lf 69825498701915) (lf 9482770506747171700960))) (node (node (node (lf 1253401) (lf 3391797) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 5436465227) (lf 860201)) (node (node (lf 6375612447) (lf 3440987) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 121510599237781) (lf 17114718383)) (node (node (lf 3154436131) (lf 3539325) (lf 3154436131) (lf 3154436131)) (lf 11806208975238779502624) (lf 999920078253801626) (lf 141304224653501)) (node (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 57729259987013) (lf 123710025195727) (lf 3449251)))) (node (node (node (node (lf 147339658756124) (lf 3178773) (lf 147339658756124) (lf 147339658756124)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 9371950412022486253726)) (node (node (lf 7969822186296669536392) (lf 3440961) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 8781650092566125297862) (lf 136355549880520)) (node (node (lf 53328528793625) (lf 3539301) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472885) (lf 999917878962077846) (lf 141303419314385)) (node (node (lf 101716705222821) (lf 138548666662936) (lf 101716705222821) (lf 101716705222821)) (lf 141300197630113) (lf 105180088500219139439820828) (lf 141304358887647))) (node (node (node (lf 10335994004) (lf 3277083) (lf 10335994004) (lf 10335994004)) (node (lf 106114751783081) (lf 136354072559706) (lf 106114751783081) (lf 106114751783081)) (lf 120410416455883) (lf 141302345474265)) (node (node (lf 14698373275) (lf 3424585) (lf 14698373275) (lf 14698373275)) (lf 1531963) (lf 132506252353743) (lf 68727060930637)) (node (node (lf 864779649745649816) (lf 3441009) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823350956063) (lf 119311307448473) (lf 206716307046456)) (node (node (lf 32438613270563) (lf 102266661453876) (lf 32438613270563) (lf 32438613270563)) (lf 46734412128323) (lf 139103322218653) (lf 141304358904001))) (node (node (node (lf 117110136316053) (lf 3522857) (lf 117110136316053) (lf 117110136316053)) (lf 31339638579237) (lf 14027432139) (lf 1603340847951675428)) (node (node (lf 14832345243) (lf 3391829) (lf 14832345243) (lf 14832345243)) (lf 104466155389082) (lf 12470404365078758056002) (lf 7584210991)) (node (node (lf 29140078370853) (lf 3539321) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287591070) (lf 52232909905947) (lf 8255135803)) (node (node (lf 7315365933) (lf 1785946) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 53332690001951) (lf 9482770504547611443392))) (node (node (node (lf 18143619751945) (lf 3522869) (lf 18143619751945) (lf 18143619751945)) (lf 103915996881045) (lf 5302214727) (lf 8121032777)) (node (node (lf 4228112407) (lf 3162463) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 120960776315028) (lf 62129856716849)) (node (node (lf 1384489) (lf 3441023) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 53332555817045) (lf 140754468831420)) (node (node (lf 7449485359) (lf 109964048269376) (lf 7449485359) (lf 7449485359)) (lf 12101532530700077023300) (lf 140202833862871) (lf 3383707))))) (node (node (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 131954281152576) (lf 7449600047) (lf 7449600047)) (lf 119310502125765) (lf 140202699612375)) (node (node (lf 88520954929301) (lf 3506491) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 7449862223) (lf 8121032777)) (node (node (lf 12819112095) (lf 3408225) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 52232641470535) (lf 13577312605488242360368)) (node (node (lf 57727649128485) (lf 98966247473176) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744825) (lf 68725718605909) (lf 2089087))) (node (node (node (lf 385055) (lf 3162391) (lf 385055) (lf 385055)) (node (lf 35737416605737) (lf 136353669906516) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906121) (lf 1585320401457348688)) (node (node (lf 50031738740763) (lf 3457347) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 53331750395977) (lf 16040960171)) (node (node (lf 53330676293657) (lf 3506535) (lf 53330676293657) (lf 53330676293657)) (lf 7084401006900703232156) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 128104447385737) (lf 105564391079976) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933327044768) (lf 139103322218715) (lf 140754602934462))) (node (node (node (lf 46732801187861) (lf 3227941) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 138553498501216) (lf 132504104607917) (lf 132504104607917)) (lf 1679437) (lf 123709622460577)) (node (node (lf 4093878299) (lf 3195211) (lf 4093878299) (lf 4093878299)) (lf 94905178124558541550665754) (lf 1008921229322191048) (lf 16980517101)) (node (node (lf 2617548835) (lf 3424627) (lf 2617548835) (lf 2617548835)) (lf 11732696719070832476190) (lf 136903761928345) (lf 136904835801273)) (node (node (lf 12550791339) (lf 119858847760436) (lf 12550791339) (lf 12550791339)) (lf 5704884293) (lf 9298167940976811344028) (lf 141304224686305))) (node (node (node (lf 152834129723415) (lf 3309867) (lf 152834129723415) (lf 152834129723415)) (lf 33538930286613) (lf 14832771277) (lf 1612349146718060582)) (node (node (lf 14832345237) (lf 3359063) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 51132995510293) (lf 13503584177088541343790)) (node (node (lf 99517413531813) (lf 3277179) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260897) (lf 104576584825607806998102042) (lf 68726792364093)) (node (node (lf 11879686309) (lf 2080894) (lf 11879686309) (lf 11879686309)) (lf 12027664488512367419458) (lf 52232909938719) (lf 3219847)))) (node (node (node (node (lf 110512261243017) (lf 3326221) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 140202699579599)) (node (node (lf 101715094462601) (lf 3309885) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023605) (lf 16040730831) (lf 66528037642281)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 1540282755446259734) (lf 132507192107217)) (node (node (lf 89464347826474012186542088) (lf 109961363914776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557171377) (lf 53332555767885) (lf 69826438225983))) (node (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681343016) (lf 123159664394326) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8560262138234951729288) (lf 1585320401323032608)) (node (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 12396644407632502292552) (lf 1958091)) (node (node (lf 106113677910169) (lf 3309933) (lf 106113677910169) (lf 106113677910169)) (lf 9298010295745849426076) (lf 136903762043081) (lf 1007667)) (node (node (lf 6789194545579406164104) (lf 119858042454056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570601027) (lf 121510733455517) (lf 141304359002353))) (node (node (node (lf 12147957909) (lf 3227943) (lf 12147957909) (lf 12147957909)) (node (lf 1080969475564880044) (lf 139654083887216) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 5436448837) (lf 9445746397716005126304)) (node (node (lf 6241394717) (lf 3391821) (lf 6241394717) (lf 6241394717)) (lf 105016045559979) (lf 1080987069898653896) (lf 16980484269)) (node (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (lf 140200686117039) (lf 9150562459341049888920) (lf 136904768684216)) (node (node (lf 4094009387) (lf 138550545711156) (lf 4094009387) (lf 4094009387)) (lf 13691846853) (lf 1826911) (lf 141303956250817))) (node (node (node (lf 118208171548823) (lf 3309873) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782356) (lf 15906611405) (lf 925801)) (node (node (lf 2214846491) (lf 3490135) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 12544200348022960848916) (lf 140203907735759)) (node (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (lf 35738222010401) (lf 122610245001371) (lf 14020088513050138345532)) (node (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 14362984647) (lf 69825364418591) (lf 3326211)))) (node (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 12819226791) (lf 131954818023496) (lf 12819226791) (lf 12819226791)) (lf 119311039013061) (lf 9371954918371161194654)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953443865) (lf 14966972615) (lf 136905372803241)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 999917878962077846) (lf 132507057856721)) (node (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728433) (lf 68725987057693) (lf 14093884496544365527102))) (node (node (node (lf 1237141) (lf 3162395) (lf 1237141) (lf 1237141)) (node (lf 97318524526761) (lf 139652339056726) (lf 97318524526761) (lf 97318524526761)) (lf 43435877294147) (lf 123710025113761)) (node (node (lf 12550660251) (lf 3342663) (lf 12550660251) (lf 12550660251)) (lf 1116998273120764072) (lf 132505178595533) (lf 8389533805)) (node (node (lf 123705863938201) (lf 3309935) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244511) (lf 136904298930389) (lf 25233924200)) (node (node (lf 8560118009301034123400) (lf 138549740404776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 139103322218709) (lf 141304358969569))) (node (node (node (lf 14295670933) (lf 3424553) (lf 14295670933) (lf 14295670933)) (lf 3959840803) (lf 7315497029) (lf 195720318353476)) (node (node (lf 10805813403) (lf 3277139) (lf 10805813403) (lf 10805813403)) (lf 104466222637210) (lf 6107619411) (lf 1957999)) (node (node (lf 2751766563) (lf 3449251) (lf 2751766563) (lf 2751766563)) (lf 864796144299262110) (lf 52233044189267) (lf 8389615675)) (node (node (lf 7315267629) (lf 1638472) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 53332690034719) (lf 9482770506747171700928))) (node (node (node (lf 18143619768341) (lf 3424565) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447589) (lf 5436465223) (lf 8121098345)) (node (node (lf 2080595991) (lf 3490139) (lf 2080595991) (lf 2080595991)) (lf 68723839311925) (lf 121510330671253) (lf 1144046262788145326)) (node (node (lf 1324083581899038754) (lf 3359103) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11806208975238511067168) (lf 120960977551514) (lf 141304224522429)) (node (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 57729796874311) (lf 140202833862875) (lf 3482023)))) (node (node (node (node (lf 1417373) (lf 3195157) (lf 1417373) (lf 1417373)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (lf 119310502109321) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3473729) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11511308769138242289688) (lf 1712209) (lf 136355549880488)) (node (node (lf 53330676293663) (lf 3359079) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472877) (lf 122060220711062) (lf 141303419314353)) (node (node (lf 97318121808009) (lf 139648178307096) (lf 97318121808009) (lf 97318121808009)) (lf 7121298999747529801888) (lf 105181121531399715726917660) (lf 141304358756543))) (node (node (node (lf 1220629) (lf 3178785) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 138553095848026) (lf 132503030849705) (lf 132503030849705)) (lf 13893214411) (lf 123709890961569)) (node (node (lf 981886983952629915) (lf 3457353) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638710399003) (lf 123709085556937) (lf 68727060930605)) (node (node (lf 1008894837821505688) (lf 3457393) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823216705583) (lf 136903762026649) (lf 206716307046456)) (node (node (lf 1342097980676988962) (lf 105565196386356) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5704818755) (lf 139103053717709) (lf 141304358772929))) (node (node (node (lf 117110136348821) (lf 3162411) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834789) (lf 13758980293) (lf 7449944135)) (node (node (lf 10805813397) (lf 3424597) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 1744981) (lf 69826572574799)) (node (node (lf 3020234789) (lf 3162491) (lf 3020234789) (lf 3020234789)) (lf 1144019321196232862) (lf 104576584825608357357961290) (lf 13946306041455445753914)) (node (node (lf 11879686315) (lf 1835104) (lf 11879686315) (lf 11879686315)) (lf 5302198343) (lf 69825498701903) (lf 9482761497348356702400))) (node (node (node (lf 10330320810210796666888) (lf 3277113) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103366442524836) (lf 6375989323) (lf 7047028777)) (node (node (lf 6375596055) (lf 3277151) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 118761551593620) (lf 62129722499121)) (node (node (lf 26940786663461) (lf 3473791) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 53332555817037) (lf 140754468700348)) (node (node (lf 4228243499) (lf 116561118134336) (lf 4228243499) (lf 4228243499)) (lf 12101532526851584983048) (lf 123710025162911) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc2804c638d6a1e0a630c59318bf13545464aa385be09fa3f2c9650fc91f9e3f383bf154531760928a93952600b262dc1d903a60de262cc3e1095a1c0449c8a8592f22a1262bc04104dd2db60228b6c98ab05bc3324c53851e314612982e104d9313e402801c989b173c3274a7194e22552625c4d1189301142754c478d0e31161e286568fc72c9c32b47e18fc61f82621c33305be0e92620c3e10a1130fe39b8045187b256c59584ea98770bdc3b64c39808a09ba61bc3c50cae2464274479786721e5a61ac96111890cae22f83d286530cac00f832896cb1f246198b310da22d92619c77f0efa17045dc4b3186422cc2618c1390b7a1932617cac508890f3623583cc985b30b450a852b142130b62978541145d30ae23583d298531a2c50e4c2798461b4c3688a9f004a3096190877e98471dec3be831f153d30860038084983f19cc33a89a8983b1464206851e9837041408883a4953f16cc54f4c198dde12ec3944c178a86194260ac31d0501304e2fd8648971f038c2378b8e982309241d04c0f851e1cea606cabd0e6d302e395820f0e411fce3f989070c5130264a98736980f25f45c38736917f250445f4c058ba218a2601cb1d12a5300647187f98e721fe44ad4bff8efe2ff63be8bfb8b662a0a5fcc2ab0e992fde155874a97eb2c742784bf38ed22fc6588896897df14cc3a74bed8dd22b1a5f5cb1704e92fa617b8b0297cf176c5d78be595e61422475c95711d52f8e3ce850897c325e44734bdf95b6244a449c02d0686205c49a889297ab0c941918bd497bb0f843314bdb8b5a1e0a413c82712c220fa5ccc47917312f6627b828497af0a845b94b4785422d1a5eac6d1004923f64b088fc92070c1c13f481b92061fc601687f110352f4e17682c697a312b43164bcf923e25e445c4bcd89ae17442b04bcb817a15e25d2cba509e12f2646e896d120d2f1e39884ec8feb21dc16387f511092f16189878297870c743bf485d8ff621725e0c6e30f21215e4ab8856977f2edc3b64bbd964e2b625ddc5df0f312ee63688b8e976f29bc43b4bb594de237a5d9c6d90cc52ec636c866f0cc92ebe2ed8794975b1e445d5cb1112092ea623a8438974f085c01a4ba591be18bc5d1c7f512112e86471876d0ff225ca550caa112ed2e7e1eb8662973b21d444d4b9b8bbe18b45ccc47b0f212e5e152874c90eb25b443a4b958cfa1cf25c9c5f30a312e4645d891592da24525c7c6d3004920ce4878832962b29ac36c8b14971b2e0c39c4b8b8d2a1d225c4c3cb09f12e1e3fa8954970b21a441bc961106d2e0e4aa895711392e0634d8b1a96ff04541ae4b7d8f2a121c3c94813805a02ac409883992ca20e25bdc6b70cde19625bccb7510e52dde28484850f212dd63fe89770f292dce12483a696e30c4c16b4b6f8dde12f43934b6d89a213b242cc2e70ed91fde3fb885896d71ccc439897912852da63028b67888615e25b2c5bf0ef52d8e39e8b618eda2d7e4a98b5d92da25aa5adc52b0fa21d225accb1110e52d5e292874e96ab173c3ca4b53854a1d2a5a8c34d14f92d3e2ea8794969b14845a5c5fd0a312d26304851e968f09241d44b45966e09b25a1c9510e752d062d1857290fb1fec43e4b3f8a562b9259ec3170f052cee378803496732cd446e4b3790ea2cd63f98b3392a61cea598c31f00492cbe589873a965b1cf44a9896d10ea09c2595c7f911c52ca63e2874c964f13b448cc91912822382592c2711647238c590c90f10f52c7e45d8b1d92da237258dc2a90e9d2c6632d8b17955a21e258ac79316272544588c97912ed2c3e3318b0d95b62542585cabd0e792c264aa895712792c1e303851e960b1fb40554b038b021db2580c3df0cc52bfe3f1885f037d2bf629b8748909f253c4274afb858a22063fe888095f31ff44a8873c95ef1ecc3bd48c18ff2230257ac3e50a12121c3314af391d6255c4be4af1854a2bbe3e7874a916b253c45a4ae9805a2ba44094aed87c20ffa575c4d70bc60f942844ae98fce21840df4ae78a46146a55dc73d10cb2aec43a47ed907a1fb443281be95cb1f343a44ae38f660c743be4ae1907a2b7e49a886495bb094c176826c95b725e448f4ad9878a196a56bc7b715ab15143a64ad3850a2b4618d8acf86320092562c46115892b36292851895971264564c21b00692b1e3da87a288c7118c2bb4ac588c61dea561c1c105b12b061aa835300692afe37787af0f452af648a8abb92da254a492c94112492ae601f84ea956f0d5430887aa956b03a416b4ab385ae04542b94ab1817a15ca557c49300692ab63fb891895571cb4554c3c509d11e7655088e68d4f1a9c3ce877c954f1834552c60b00692a8e3f2800295431ff446d4a8b8006058c5454a9f8b62009254ec31715052a6e18b831500492a662208024952f1bd454ac6f300692a4e4098a91803a201e3f388068fc31f840014a8f808e2a360018a8b803a1f844b0880495131a0432c4a87902225844684a85923e198a541c6cf0d9a0092540c44314ff182c2b84a7d860e0b5a53dc6b714f30bdc3b54a77878a285253ac003005a1f944b2881294e7204c0164a718ed229be3fa896e94db250c4bc895094d71a0439c4a6980ba13fa533c9e114cb19dc39b4a63851e2752530c9d514bf0a644d14a5d851209fc52dc9d5051e26ea52cc6710cde292a52bc0d90049) (q (ReplayFast.packedGroup 6 0x1fbe405801c80071fbc00147eb8fd6000a3f4c7e9000534863378d20994f1a2c6534c378ce630da622c6791889309e3e48c268f2f1d6c3cb4dad856636b26d3c2b31b4d32e633a8cb898631f2c6184e038ea629e2700c7530f2537fe0f0816c9b5f1f146d74dfd854a240a6fdc127051a0dca6fcc0e90b9a37de01183309beb003c04f4df3888615c22a7c64f0c9204ec2a74df18d8e1df25c7cb8f075137be09a83a89bdb126c24687289bd71c8c247872a9bd30fcc3804de7888612724b5c96b0e75379600780a09bc71ab42bb487792ae21da4aac95712aa1cea4b5c96b12a5378608782d69bbf135c50f4ddd8986193a5c7c77d171e1dfa6edc6c90d9600926ecca830ef9375e0e282d49bab034c3b64811902200b26e9c5fd0f4d37462cb8dcf85fe1db26e6c5e10f29372e02082ff04dd3726069826e9b8f02dc16b480d803a24044064dc58bca135c2844dc38b0228826e0c6470e5536fe39184690e5136f608483a69b772d744744db98a661d326c3cd870e0136de3a9876a8fcb1f940014db5845e201e00e880710d522b64a788ac9b67071c16a4db1807e09ba455c965115536be186877c9b5b1a6c2a387509b571a6c3a54da9801e025a6d3c00f0a8e027a6d2c7550b021da26d1c15302de06c24b5c96d12d61daa6d0c5470e9d367e0f082d49b3b1b5c3d548e791ce1cda543c4b1150e00b2688c5d51a21366e30387aa9b33087c6cbc16f035d36461eb8d909b2b040c06b813e961b2c3439b4d93876e364624f842a9b1f1c0c0a9821f035d362635b876a99af1adc6c4491f99ae247a6c6c69b0e9d362e26b8a2099cf1f4c262872891cf25444bc88e712aa255c4be8ce70f2136263818d878ed636165ae893a9b0700b440887fe9b0308bc6bfc02d102221a2458c961116135f63428c8e9af71e4c6bcc33913a935de2d6877f1aeb15cc2b881f11ae7036c562802486b7044408a8acc86b30d6c01783589ae319f41f087371926143a68fc96f1212165c68f876c9adf17bc3ca4d6d8e5e34743c94b458e5e2d126b5c5c10b7e00926b4c5bb0b7a00920d1c1a5034610ca6b3c5d90c5a359623b85089ac7008401183269ac319c439c8d5f961a19a26aec469098d356e34b8c88928b25143994d5787e6189a5c8cb9107fd35266ab87b50dd21e945608d489ab31bc41a987a49aaf183c55f4d55847e1bc43944d5389a62aa26a8c52f171535263da87a30f4a17f430786111a8e35243a4852f06ae083439187290da2131a6a4c7b50f4a1e8c30786111a8e17f434a8d4906ae083436387269a9f094c4e94d4d851627526a5c52509f9352638b84c708ce1dea6a3c34f0069350e0b08d4319713516088851e902325844084d43962e09b25efc66317be195a6a0c0e51771237639988dd0a1134fe3d587a3069a1f7a499c961126520b60168067102e24d44164d3d84a609b248cc4e91232196a69dc66f078a0ff458f84e89a731eb43d14d3785da25bc3b74d358f6a1d2263dc75318f534ce3a987689a6308b43844d2f8cde195a46fc95711be13a2696c6b7078a1da45da84e89a57255c46f491792ae245a418c9571061347668e897e9a531ee43a64d278f9e2e5a692c6b10af1348e39884ea993719d464d4d218ea61adc5d98cdb0ed122f64ab88bc9a3f03343144d1d924a198a68dc6b105b9311635b8c449a330f142784d1780760b5a68ac4ad1a27049c3174d118eb2333a687c5090cc6343649288ec95f32be448f4d0b96261e424bbc9770f2934263378bb319521e52683c6b70ed225bc682c95712aa2992681c85916be1ce2680c2df16c133fe36b879299fb1754657493f928224fa67dc3e119f312b41fe4b218e6e300c27448e391c62c841374cf786721e4a67ac9530e79205640a802c99e70f842864b0f961e1cda462cb5f0e6d201600e880512c2231421c497795f225da678c6d70e4d33be5d5862899db0a5439d4ceb824e18a45d1873e921b243c4864ce98d6e195a673c72d0a1533963ab82ed0ed921663ab885899c72f844824ce18cda1cda59acb3512d5337e36b86b50e4d337653586b714e1336e56d896899b325dc66bc979127133565f8876c99a729c439c4cd18db219dc667cc070f213336314876d19972d744834cc985be331e35a877c998b0ccc3d24cc3807e32ea660c3330e061b5c3d24cbf80ae0a121b3c3670c5132f615b805d057532ee1db84fe9973058432c4cb78a662fe265ac17f0e0532ce35a865699632b6c46d4caf8d1a32ac5d18736995b14bc3a74cab895a189a654c97d1247255c4914ca782c209b458b8ad8994b0114651cb3909d5328614d873a8ffb0f84256850911ce1ff4482862691bb23a44b689448fe71fcc46e479d89a20f841e285090f3a13a264fc29b024e1cec3148ba39746255264ec2df0ed92f8e5f18c869937058432d4c99845a064264bc8e70ffa24143144c95824e18a2648c29d1921324e5f0895099231a4c39e47f98ff223ba647c22d0e05323626884e899171b5c3d14c8985521d2a643c4d109d53216606865899072af432c4c818ce229b63998a6d0e7931fe2d3877e98fb1ebc3be48a18f5e1dea3fdc7fb114131ee2ed879098f31dbc537ca6f122d31de256870098eb12b43844c738ce21cda638c3e10cd131be1e1865698db0eec1ec83fe98d713643f04c698f8e1dea633c57b18cb) (ReplayFast.packedGroup 6 0x21dc48b87490e9a19b41448edb8cb613941384e8d85622622740c97d1a563a0414482910e9a14cc2978991131e3a16269857d15513a060b0897d10ee25ec1298d3d05be23cc74084d30cda1a2c3a4852f141d3a064be8917198f331c32c4b9b9cce2e6c5238a391392094c4d88a491cf6281419c894105c22de44398881058e15744384b9b973626ea4bbc339053225da5cdc9e70e66399c4d18e8105261a2439c895310ea25045cd85d51d1a28fa5cdc1610526094c344873912a621d44a0895b121a254458889590fee1e541998341067e3b6c51f8a0b1736330a70ac65b14e6115c5484b9b8526094c13682df09be149c291899d1436385410f83a502322e6c316862914e620442538e849db70584149887504da0b7c76bc77d0efe17045414ed38d8a00744984e819cce3b645bc8e810cda1a1476b8ed51da53b662ea89dc9d03399c4f28b791d26058412985250e9a0a24661897b1d013b5e5288ed58a4a1d22769ca0916ca292a768c16119853b3e09380829987245443a865b198609c2766c1290c5d3b2e0b9817114e93b26170826e9d8f149c27c4d0b9a161ce2762c57f1d87129c3134ec1936a3a7c5254ebf845a0dc275ecb310f093aee1748eb982ba09b2742c81f0b062a440ae8e849d6f08b44954eb59ad61dea759cbc909d13ac64868626975b1b645d68caa9d5f03a42e24ead856238c2755cce319553aa60228ea78afa13aa752cbaf1bf63a8e3fd89829d43128c5494e9f845a0a2c1b84e9d85621d4274dc26f058e37ec1b980c301de3a66055804b104220ea74bc97b0f213a06740879495ff012c57f881c9cfb122c2634733857a39f43994e9586820cfc5494e939cf62822748c2930e7539f67158e671cfa28dc51a89ad138a2de473d8a009d1f01dc3144e7d9cce39f452089af138e28fc5bc8e8d9cf6280a73fc7eb104539f67338e7f1cf93a2e3f48863037d39fe4dd84d71cce094c73f89b9136e23cc4bd8e898f2a0ce473d89a69cff094c26b8e671cfe3a2452a8827175d3a2612984d710e223cc439897b12821e547414e738a7e39ca743c82110113a1612985830afe313c17482731a7a0a440254e7f93ca39fc43a89411d023a0e73d8a0c9d0339ec6bc4e7f92f6279c15e8e7b1c6139f65248a47136227245bc8a051cf739942e085bf1cf32a0c598877c8e671ccc4e94e6d91e239b42b04e778a8e1d32465c83d119610e2399c73313b6277c2e889dc8e67393c3994e53935e394c51e4e7590e62502399c9d913b627744ef89bb0e66268a739c2b10e9939c626888269cdf38f40544e6d8a1603dc47980a91cd709543f4883a9cd303c406180a89ccf1d6c3ae8a409ccb1dec3bf8e6386422a0a72ec33f1059209e479897a8e67134c129857d1cba23a4483850b0c4e18a4078873305160a444138561114a23d2413c0f1014a04a441380668e6705842698253114a229c39988f5165621f42b0855f190e250469e80a5089201141748e618252397e3f788429cbb134c72c4e5b800622da72cc25311e5395e2c78e55878e13a2464c4390fd22322729c2531ca30a4c6404e4f8eba2772726c9c70ba22712725ca231c9328842e88a1e9c8f15f46434e45932e38fc4ca4e4391e6254a720c83f025138fe269857d0c4e18a45cc880b108604a406180cb0ac213ac69588f496f30ce45bc89409c7b20e45394e3b89ae142a71cc6291736163c5494e379c6e0a6414789a09c6f269c14989be9c6b25f45c3873b1c67268c14989ba9c6338bc703494185c22502717c75b0eb227c2716c75b1c0d38ae7158e2d147217945174e2d8baa176c5164e2b949228dc2e88a409c53070c3594e27948a160451e4e258c1e184401a4e23891a125c2184e21934e1a145034e1f948a292c4cd86290c4e048c08e8e1d895612945494e1b882e10743924e1980be0c6c1404e1793460a744c44e15853a001c0c94e13821204fa708c68919d5383e08980729c1b12342664e0b824e18aa704c49707dd381e4e98e059af21e526a1c4ad000e10025d9c49b0dee185e017861a8c27185c018861292f31d5c3a989fa92db0f2c215496793460a5c4c44965929626ea4b1c4ff01ce13e24b0c7550eae27c24afc05d0135255e3ab86b70ed1253e17687570d6e252c5db876a929b1a3c39c494b82c22b724a4c057128f0a0c14081ed02d125160788810928711042b483cf09f12506129828b126b0584136492b824e0a5c1bc490f82be1962480c6751a85225e3378bb2803b225c00e4003912e000a412c897104900b6480802c901724d440547ef926a1fba3f5c9350fd5232e49a88ca90db24d443647e9929e1fa2423c94f108d20ae4a7882a9043253c4104803929e200a46bc96511ad23de4b2892a918f2594463486192ca218240fc965103d233e4b088ce84b3258412c489192c2224242fc96110bd212e4b0884a914b255c45248f392da251222dc96d08b5203e4b6880e91e325b4479488392da220a438c97910e1228e4bc88f09113228c4444835914620d2477c90f11ed236648788ee876b25041da475f92ce1d7a46bc9630ebd233e4af875e8e67253439948a792961cca452c9470e6521c64a187329033252439944dd91ae137240bc8d909b9116e467845a876b229c1da480f914a0ed212cc87104b100b640c802c9017205c016401d901e0072404c8090039))) (q (q (ReplayFast.packedGroup 6 0x1f9a799c5db1c7910de4ef843713c93cc67758c491e5f13543f24f0f90f22ab476f4e5d868239726bbcf2318a51cce39d895310ea3aec780895b121a2544588875b02aa3c8c7878341067e1e3c71c44379aee1ccc21b875b13cd10de21b89e69e5b0b847834f2b89a228da78dc8e3190d2ffe05582c6886f2ffc21b8f1b136a39e471b4f1b886e2ffc149828b1cf2282221bce79086d38e678d81291c71062e129873b12a621d413880451d763c044ad890d12a22c444ac87f711061e4c3ca85e10bbe3cac73e881114e61ffc41f8869189e20e47758129015618bc16684a709560534005823303153cae0fe8201040a062c166818d01561a4c41d880300153ca60fe820503193c9e1008a929cfb1cec4a98b1d1cf93c8e39d895116221e542ef85e10f26254c43a8f01110605541298f2309aa23ca791c7eb0fd220f440a80ab04020b323c0cf230f013c4e4088a73189e3bac1e384f09e1f1cec4a988751e0225445888b1d0f221e4c2f085df067e39f6408881514e6313c77583bd0fd110de5ff84371cfa282476dc73b12a621d448a825302c21a2476d8e58877b13541de84e89cfb15545ff84371e1e17842ef83391cfa1e4c7898f2590fa257478ac73b13c53c4e129833905c2155478089e30e76254c4418f149e1f155473e82530f2a0d0419f833914121cec4a9895b10ea24347808ebb1c723c6c09480451e263c3c1374f1b907e21044088eeb1e332e643134f13808a09c40aa8f129cfb25f45c38e7d0e76282273ec97d10ee3aec780825313061fec4bd888306720b844368371058e0b1469e82211cf910de1298555136a269c19c82e1086e1cec3c9879512a617842ef887511063c0478ac2c710260b125ffc9a317fe0a2c73c89d497ff39e44d18bff02c2094c78c85cf0bb61e3c78a8f1b110a2fec3bf8f2385be0b1c78fc0a30ae53c5615e86d70efa1dec16f8d630b6634f4193887503d2078c44d8f1f1e2a3c8636c8a069e2b37ec1b8822d1e293c7e39187270d2a131c24486b29e33268c0b08f191e3625f47024f1d878a197278dc8771a7a3c3e16f8f0e9e330af43be82df1a7a21cc78bcb111c0d3c564cc8f0514613c4e3be877b05be15ec022826f10f62cac4868c4909e218a43138ee30246113c6274bff9e1a2ffc73c8d7a9e23011468c4bff97fe25f2787cbfb0efd3c360b089a29b730ac46dc4f0b8a5e10ca111c7030e02088c70e4f0982aa2c12783c0451bf62e741374f058a663c0e0368518886f260c3fd897d10ee0b8419c85551a7a21b40b184369c7b1344285486d85c2116e08f8372886f25f443b8f0113061fec4bd888304a60ce41708e3d06e20b1c1628d3d00560524055883b107a1fa443687ef077e08c42c784370d7212ac22d4f0184a60bac741c04704dd39f60a48b049c7b260c3fd897b1106094c19c82e1058e0b141b880ab03ee38f26bbc7331aee1d6c4dc8a55145616b4733877f1d06294c16f828b157535de3998e7d1aee279277fc26f018a0b1a77ec83910c23be60df8ef381560b2a777c007080538864a9895d10ea220c3fd8e209aef35dc4dc8a2b14a616b41498e898efe0b7c55d4d779aee3a245134e938d7212ac3804e1582c232e43728e149d1326ac1498eef0b9e17842ef873b1aea254c4ae8a9f10ea220c3fd8e2113fe0c7c367877c9c43094c19c82e11de535de7448d7705260a2c7494d779d1216b43bd8ef91c42173c6bb4e219d120af43ca83391cf6388255dc1610d122aec69e4e218b5a1dfc3bd81f10d6a282419380e50a020edc39d86c712a6388448a8efb82c2197277cc5ad0efe0b7c4be887702c234f2744c5ad0efe1dec4da8e8912fa255471b8ef796622b142368ef58aee3bc601c85009d1316b46ba85cf1d1139f63998e7d13c93a6e4c187fb12f6220c4be887704a60ce41708e9a8b4318a43168451003a23ec2d04e7d9cfa399c5154e7d9cce26ac77785db143e3bc473e48138402204a779c26f058e0dc46fd837301860884025882110293bc614482910e9a14cc4c84e7d9dde173c2ed8a1f1aea2a7c2d985b11de222744be8a830efa0b7c59881e913fe0ce41b88dfb0f2608b44c886d7144a14cc6a887271cfa14526bac77f1aea1dea778c16117ff21dc69e82df17fd3bbe5bc89ff1cf339942d885b31cf1399e2d6877f0ef607c473380e5004a2b14776c0390aed399e2d684fd0a0214ec729c46d079d1cce39989ba998f161472a47338e66277a5cdc8891305237e36c8a428e67279c5cd87331cce268c46f8cc70baa394c5104eeb8b26163c5484ee785263aee1298eba998f268c1498cc70e7625444ad8b11121a3b9c729c2930e76254c43a89150e6a094c0b086891db6394a774c4e50cb53b9e3ca8339067e0d047228e3e998f268c1498a290e76254c48a8875198d3a062bf8a90998f0a4c0b086891a7a0b7c66348df93ca399c7408ed911bd3ab61eb889691bf27744f18e670f2a0ce419f834104a60af44ec84d30afa237a722c57d09a6094c14880451892236c47288a310fa158415f826e91bf058475685330a5e3b94722898f12120f1446f4ee585222c92756c74d05122c947568988964b01145928c489d0325f41298e81144e28f476ec4d311493a067408edd14413b8e26a87e09dc3163c7614edd84a605844be891712f623cc76e852f14263b7e3458ad89dbb) (ReplayFast.packedGroup 6 0x35dc0c5483f85263a444ad890d170e177c2f0875b067e0ce46bc89e50f9220447ab89e1107e12ac766415d8eb61e5419c833f06820a440ae8a29144e27fc6768f590f92254c4ad8a2510ea243462b8f4082bb0a443ad879506720cfc1a0879104a63e745288a090f92292c36f8f951072387c174815d1d763b944398f2f110206f416580170155387e148804500ea387c4848d2b10ee3cc47cfc15504e13e763ad8ced1e6e256c4868f1898af094c1758c569e5b094c7964f23808a0a443ad825319da254c43a8f2304e13cde022829104a633b47ac8953163a21d413881551e6d38e63ad879506720cfc1a08f591f361cce748895b121a38e20c5c2930eb61ccc0c54f9b85261cec4328f009eb30a4c7ac4f999c3a3b327cbc78f1af71d6c6bd41d185de1dac0e882c49f2b0d0419f8a729f27128c1ee84009f231b0c4874f8f8672221207bc0f713753e3602a80ea9eff1e5419f83410eda1da43138f1905de114c5494edd88ba131a442c2e7024e0dca07bc0f713cd10de50e8cab149d03de4d180f7086e221476e89de9e872d746724edd857a25e47c389dc910b277c442829105160a4c14480f7057a10dc4bc8edd1efe27742c08ce512e624344b48b11067e0d041998761057a3d0c6bc4edd867e0d0419982bd12f21d846e18ce512de25a44b98b11121a27742ea8edd1e8627fa76ec2531db9370e2c88dc2910b268c44289de9f130bb455d8a44910b03dc15e843712f23e2477f8f87129621cc43e8b1112ea22143ca4f899f1221f44ba8f8b99ca16044ee4f8986720cfc1a0825305da34f475d826f02aa27742c085d519ca25a44b988a3162224347c48ce512e624344b48b111c833c643148811019639027c4cf791ec3175478c862714e62a443f2844909b6157a59bc0e30141255651e8b35166e25547b04f878b0217546728bf10f293e1636c8a249f0711243134f818b022cd467240f781ee279a7bec1010bb229ca7afc6750cb53c9607c8f5e91f307fc0df40f781ee277a2cec59d0fde23e21decb3704dd03de1de84371e4a03dc4d14f2784a6254c4a8887511062c4469e82c50f26076c79340f784a60bb415e897913b23df4144829305223dfc3ca897d12f621dc4758883058e0b145ae855504a60bb415e897919ca37443b5859503a2278c3a680f71ed53dfe2ed89e31ed61d327beceff16092bee77f8afa9ef7221477fc25305da3bfa582c55504a60bb4582855515f7094c1768ce50ed6165457d88851ef52c164b7896910ee22045888d3d1d760b1c16287930f2a055410085e116093dee3ca897d12f621dc4418d3d058e0b1462781551ebe217c01381be81ef313c3f78809106e208c02580ab04e603dc0aa850f0a160ecc3f44eff9ba225bc4b4887711023bfa7bccdd1176e372a7b1c5df0bc2094c176888512d2220458882c7058a204c3c948858bbe178412982ed19ca1dac2ca8afb152229cc442879312fa25ec43b88831ebe0b1a442c25305da08041628f6311092bee1298afa9d0f3a1c0254f778e76094c176895312a22d7443a8883162233946e882c70f2a16542f08f5e9e4b3c944d14f7592e624343144ec38b2a3b0a0e6c149039a06fa7a2c33f0682094c176873b12a62d7443a888319ca37443b58d3d0b2a076c3f78c4f107a217c05582cb02b606fa792c3bd057a10dc4bc8f251e8a27641488d791ce626227b9ca911ed229ca7a2c437057a25e47a28f249ee305741394f6f894618b2792cf631e493db60aa81be9ed7149429f89929ed3177c78c8b990b2a3986730862c9e4b22144b7897d19ca1654176876b1ba215547798bc1067e0d047928a729de70cfc1a082530bbe202c539883d152207447794f2599ca1654176876b1ba21b0c5484f159e4a25bc5c38f149ecf0cfc1a0825305da177c7b2cefd14e53c967928f6390ee252a7aacf5f1ea93c962aa8f251ec3221467285951ba20cfc1a0825305da34f475d8f5f02aa3d564068f5505953d5e19c833f06821cec4a988751d762a4453985df1ead3d7e75d8f5d8fde3d6e41e80aa9eaf25f448488411eae29ca7accb371dcd3d5e5cc81290c590ef61de89e69e9b03cc31443bd886e0af44bc83bd1e9a277a7aac867037d3d4e1298f51914a25ba57dcebb03a22bec4394f4f85262aea7a6c59119ca25a458887950bbe17843c982ed04a622041628201058e25bc43b8d2b0aaa202c539883d0156011c13984eb02923cba7a5c04704e51fb67a581550fd93d2e78080aa9df309cc27581551e5d0ef615e843712f23be41de89de9e93249440c4b778bda2dda7a3c4850a1139762f68be517810ef64d18d79077a0a442c88ce5131225a45888973121a3c644b788eb1e8e176c2688e5d0a153d1e6dc89da9df3268c19f83410aaa3d1c52282930e760a4c12982ed12a62d7443a888319ca1dac7738d3d1e0211640aa8c4f106e217c77c4f47877a3d1614989e29e8718a43c88627023211ec1d183a7102207a441f832f018204a21dec59119ca25cc4868969162225bc43b8d2b067e0d041768d3d1e023aec0aa83bd1e33177c78c43bd90220ef45394437886e26ea77bc5ad0ef63bdc3bf4f419c3a189a79fc3c715253cf6363877a9e771b644e54f39808602123f3ca731dd63cbc3f384e89e6f20445398eeb1e6e3cbc6514f3780860ef662783bd0fc93cd6438865b04ae)) (q (ReplayFast.packedGroup 6 0x27fc50184d3104e17543ad82530f2a0d0419f8e450e653c263ad8a3b140e17545bc47ed8aaa3c244be897b1306220c3fd87ed1f0227523f6c8770eb6094c5128a0706720b84145886d06e234f416382c51d7608843f64f098aaa1d6c12989e11eee17844ea833905c20a2c116879306e21b8444e889b10ee220c75d826f1a7a0b1c16280c51e113dde3ad8e049e4f1dcc2b841cf9e4e073c4f24f719146241257fc29118ae3aec54841cf89be057407b87c50f82073c7b8897d12f6260c43b87fb15fe3ddc7c0c3391d3f0b8474f4f778f8a275257fc8830eb6094c503833905c20a2c1b9837104de34f41628ebb024a088457f4f718eb63dc419c8ed90f293dc607b815d0f8a1d6c15e8a030baa381a7acc3390f29073e07b815d0f8a073c4c187fb1e8227520e7c2910f821f146bc875b0f2a1e4c5be85d50bc2280c51d8f41039e1b8444e880b10ee20f462b80aa9e4f279479380f702ba1f142aa84df0eb63d647b88e9b9d3627527b8c5ad0f2a2ebc2e78f6b0ae63db601c84fc9eb303dc0ae87c513aa16b42aa84df0eb63a6c0e787951eaf028c2e785729e8b094c1748f709e4f03dc0ae89e50f8a35e278acd4b160b00e42b94223844615c20aec15d13c525563f28f9482bb05744aa89b105263e224aace33165e05744aa8b051f0226ba582c75b0aaa3d143ca8b7d0bc21cec3ad8eff05da254c5ae8ce50ed61654793495582ba1d6c7ab85d5160a25547bb4b058eb63c5477f875b1e2a2c127abc75b0f2a3c547c089549c6b164c0238c8682bb057471a89e295ff055457f4ef38b063bca72fc6290c4e03c409484ab1cbd3d0619c8f3785c237ea74dc75b05163a6a791c4ad1956033c316415d82ba277a631c2df18c53bce052856082bb05744f24e91800e0ffa71fc10f0079088e087857682bb057411180f69c4304a440588429b9318b422886288447088c652c75b0db21e42111c75b1b921e520aec15d13c5073e12982e11bf60b1c441889a82bb279465282950e76254c43a8c5712b224fc44185db0bbe17842ea85cf02ba1d6c12980f7044626bc4d685ad1c7e15cc29180a3135238843c982cd058e073c10082df05c229cc0168783134e2a4443786b50f92129c11789b30d1a1c22710c5df0bc20cfc19c878f005a269c43787c9136612b434687010e0e075c1174223994a0a5439d89530bbe17842ea815d09be1d6c07b82230f263a447108a030f923b3636c8a3a9d23220c2e7875b04a616b42b980a3058e0b7c3c185cf0b5a15cc0598a8284473d6414a873b12a621d44ac88bf127e175407b89dd052a315c2e782531c7e16b43c783390bb6177c1118a011f2a1f245488a31088e12ac3478b3118c61c02111c78f067e177c2f085231b921a3c7ca8e1d04462a4422b8eef13ad3a064ea87c913c138fe2d684fd0ae600fc06c826f05be38e65418782994b05744f28ca50baa03dc4ee89a305263a444a988751aee256449f88831eb2173c2bd8573014618842ef85e109be1d6c1298e390f260b341008a73103e21840df8155009609c271ccdc90d1e3b326e4c9e10f9235e26bbc2531b9132962ea80f713ba27942e785ad0ae6028c4d182931d22254c43a895b121a220c7ac85df0bc2137c3ad82531c4232943c982c7059a0b7c17582010f06202c4218f990d8e2782652c5df0bc21d6c19f8f951016210c4ea886104a61f244f08f9905d634f4409cf6d059505760ae89de8feb094c16382c501f6204a0c5c4d111e505763ad825301ee05740c5879506820cfc19c87f5135e26d44d584d30afa1ccc14a8ca48feb1d6c3ca8339067e0d043c887f5052235dc5148a27144227fc67687c91eb2254c4ad8a2510ea243436f8c571f2a2a4470e857f0c4d35de3ad87951c8a3bcc51e47f58eb61e5419c87910fea28a45138a2113fe0a4c3e48a250d1e1b7c39c8f9512a6256c43a890d1dce35dc2c18e809aef1d6c3ca833f06821e4436f880b10860ce41298ee51c820bac13747f58eb61e5419c833f0682094c71c8a3d0e67134c71f88a51211062e2ea85e10bbe26bc51f8a21147a35dc7ac8e911f36062c4ad833f06723e54486880b14063bac42187c9025228ec70e862e82bb03dc0ae87f513461d6c3ca8339067e0d043c8873305223c8c5148a2713fe33b47ac87c912a6289448a88750d1e1b7c62b8a731522116422a8efa9e471d6c3ca83390f223bcc5288a090f921b645254ef3808a0a441298ced12a621d40b082708e671d6c3ca8339067e0d043c882530e6628a451389ff05261f24512868f0dbe1ce4405895312b6210c43a890d1dce3b946e4c2eb1b913b960948e1d0c591cce2c989e30eb61e5419c833f06823d6439947f58fea268a41fceeb14e51fd631085df0bc21d6c41f82910fea28a45138f591d22254c4ac8e2110ea24fc4ff8c570f9228943478b151d9b1e3c7ca87011c3f116454847f58522177c2f085cf0af615543ad82531aee29442b980a31c3e1e4c7968a090f92292c3708a731dd60ba43fa8eba9c3f35dc2c78593052218842ef875b0f1e3e547cb8eeb0f920ba475d8a4b10f221cc114893f11023bcc382483f93b215544f185df1eb23bac7ca818a82bb155407b883f13c6268c4ec815d1c7120fe4d1883f13b215544f18d778bbe178479b833f1e4520fe4ec855513c63e6c41f818b85263a444a988750eb6) (ReplayFast.packedGroup 6 0x394450f852918623762728c5b70efd062e1498253129a254c2e7875b0bca062c7284e89852625344a8875b1f0139461498e511442169c7444e518a6a16dc32484bf16621dfa47fc75b1496293414988ff146239444a98fa58d121ce2728c29306c20fc4129891510ea3b9c7288a2502c21a241388739008a3ba44ac89511e6a1fdc400886b0016063e0c9818f03f208ca728c5b704020edc64d48ff8eb6094c47f8e509f473dec4f089e51e2f3c5c4f14f9d895e3e6e00e88d49f330f1c35c8efa9e2f1d6c12982930d1e25344a98951122a21d458887950f221b7c73d89d902c209c4774875b1e6a3e5247fc4d109ae289477b8a3a82bb3c5c0ae88ff14120ce47cc48ff929a25743fd8d791f351a4e4058a7311fe17c42698a9107821614274415d9f0e1d6c1298a4b140e285c19c82e10d261ce44a9895110ea220c5888ebb02ba314a78bcf870eb60af47ce8fa11412253478b89509f431d6c19c8ebf1d461e527cec75b1496281c50b869312ed3dee07b8f7b1d833b047c3c29305162822760cf871af21d6c36c8ec09f373afc4ea4ec18f2625f44c18b870ff625347604f999d820b847c5c89d1136226443b888316223aec69e815d858e05741624ebf85c23afa7c4c94114053e1e5258293140e0b8455d4f8184a613444384ec194120b847604f7b8f9627927bcc2971f1d3dce7b18f6b189e165435e87689ed7165c7b4c2f10ed93d9e4848d1f1d86313a7b1c2ef1ec31afc3b54cb597621adc65a86589d1f34ac475890d190e3a3c71e4f5383fa08140c84f4b852e049c1bb4f458d761c0a792c1710cc93bfe22f83ce9dfb3bc42b940f781ee26ea77cc3e107f93b9640188089d373e041fe4e418c4e03d43174ca58956115c3804bb789a613a21ecc3d90e092bfe09280d30c512b7e01f85008403148c27c41cf8a4e13f207bc0f713cd06f62d684fc830721dc13740f781ee277a0aecb7d0f26055407d820115d103de4d181cf05da05743ad825301ee060c0de8f8713b21644672896911022c44163879516fa1e4c07d825312d222041628201058e25bc43b880b14e620f47a98f2f015605547a54843976e33920dec1bd1af1204e1488c38837b1f3c4098adf1d3227642ea89e104a60bb4672896f10ee25a44408d2b0bbe0d043ad8f9510723be402380ab0596210c0de8f2f1149210e6728341008e177c19f880b108625cc48683391f312bee5db826e95bf1d6c12982911ef2175456f8ce512de25a443b888115ba3aec6524adf8eb6094c1488f790f1e177c2ca85910c422bfc512481390262b7c4b9890d0eb625a4588896f10ee0ce419f834115f63d147208e998b22276257dcadf12e624343ad896916221e4412982ed12de21dc57d89d91d32011c7c44e998eb60ce419f83411ed23536710862895f7165c2ca85911d2a1b7c5124adf86720cfc1a082ed0eb633946e8876b0b2a164451286bf1d2a1fbc36f88430f2226044868ee490270cfc1a082ed0eb6094c1488f79102625bc4b4897310ee22044518b11121a2b741378ebb0f2205540228a250dbe3e5474a8efd0b163d82409c75b04a60a447bc833f05da33943b585950b22160451286bf1d2a203436f88670f2225f44bd887711062b7479288128307073c176875b04a6137c0c18adf0baa17846bc8e9b1a9a3bfc57d896f12d221dc440826f1d320b1a74dc75b04a60a447bc85d51ec52b7e26f875b1af23e1c74d8794910f1b8c1ef8d1d17811c1626c8508830705740e780f7110e1f3c56f870513c2177c2f085d506c20bb43ad8253030633944b7896910ee220458882c7058a1e4c370802d1016219c41e80ab002e03140df815504e5060e2ed8f6b0cf6177c2f082ed0eb6094c2bd85950b2e188427e803f1ece1e4c4be897f10ee24fc137827303061c1a7b3c2ed0eb61b845398f670ed625bc4b4897310ee2c444868f451ee53d9e35f8a908e0b176c7b589e10e0a3394784c96f122e1adc65c422984521afc38147058c42165c2ca878f0bbe3e5474a87051e112b7e2f085d50f9e0bb43ad825305223de44f08f671ef625bc4b4887711022b7475d82c7058a0554055883d15be2c443c986e1037d3d9e148875b04a63de47c58ce512de25a443b888115ba3aec0aa85d50eb63d9a7c5c78f0eb6094c1488f790bbe16543108aff9f2a3a5457f870584521afc43c893f0e0932960aa8f66910f073c4438ca512f62d747c54ca5994a03dc0ae87cf13c13e5e6728ccb0c4d3d562c08ce4910f057407b87cf039e0bb44438f5512fa25ec43b8b5d19ca15ec7cb875b05da36227cbc253133214fc27e803f1f1305841394f8197c222e27aac75b0f221f3c796c6d913c13c262bd859509fa00fc7a28a90910f15540e782ed0eb6094c1488f79110e25f44bd887716ba220c56e8ebb19ca2bec0aa859506820cfc7aa488782ba073c07b87cf0aaa1d6c3c8879513c21b7c44388771e11221e1488add02aa3aec1768253067e0d043ad8f791f2a387457f8efd0b2a3ac44434f09867e0d043ad825305223de4176896f19ca1dac40885950d7e313a399c28d1e59073e4d1815d01ee073c39989e49c8b05bc5d847ed89a21422399c75b04a61f143e087ed1e121ccc19c82e1051608b41b8889d1136226443b8883162209bc69e8ebb058e1e543c98b7d018a055407d85d50dc23d92399c75b04a6)))) (q (q (ReplayFast.packedGroup 6 0x3732817c2951ef52eee36f8bbaa05b0ddc0668370a0571ec43d15029889e11446465027a04a0dcc06780cb190d409606a80d1190d408e2988518a0431b7c2ef8790a03f056c797501d8bee1e9a80dc5d119554066462876aa02f058c179826ca02b1d647034cf78eb633da809c1230c5d40463a98c3aa01f04ec1d34c838d1205846418738a01b045408782d8a017180455f4ca1824e0dcc44e8b87194140263e88b96908b3b8c42281649e1f0584787827091c7238c27850078a664016159874ca007193c3a0864aa003028404e810502811ff626887fc9fff049c3f98c4a9ffb32ac484890711d62d74284872d0ed13fee33480651d953fe60b1815b1fef011c7fac3c7077e2a327f9c4930aed3fc608683569fdf04240a04e2d8bb638b27f6c6c305f21dc27f5c52109f93fa602e82809a1b34343344bcf979e10027f3c69508653f961f183e514e93f8e191832500493f8618a83171ad60094236877a9fbf11b40124ea989a63aa27eec0b50aed3f6e26286529fb30b5c0f182dc9faf1c0458487389fab040c3254fd3845a1a3c3834fd182c23cd27dbcfb70cad3f3e6be8fcd922a24ea7e5c76b0ed20bec17c84511f3937a67d085a3007215cc4a1857699b31e5c66c8d7c872316dc3bd877f03e237a401284690c92194c1c88fc9821204f26f4c0e511fd348622583c88d271a4c32b4cb584aa2292545c15b1515247e17e86c30ed5212612a88f287e71d4c35b866f0db221243c987910202247c1f9866317be3484490892308aa24545ae893d0cb21dac38080d503b2313c5cc881087e71b643a988490f26247c3c8866f0d6e0fcc49e893b122e2d7432c86570ed21dac22a80d503b23f1a1f9c7530db221243c8848307e61e4c48f81010cde1adc38088110fe2234445b8cb50cae2ab44b8876908a218842574cb589060eac22783e70bb612ba424c6d90cde1d4c35b897d12f625fc48b892316ba24fc32c8657176232d43b4876b0e0607640a3845503f20354548880d10d621241178e0302c90fce36c866f0ea61adc1f9879112fa25fc48b893f1bd2195a1f9c3f30db219bc3a986b7127a24ec49c891716ba2c4432c86570ed21dac3c981d90786035448f8fc795223f0a7e2c52109f10fce36c866f0ea61adc380870309520fcc32b8913155a2c444b887930ed21dac48f8fc301aa0754548491f8db219bc35b820303f62ec448f870296470bb42c3826f164613aa481c2a312053f0e241810114e53f0617b828d10ee245c13a826d0082095432c865b0d821b0c1dd8a8c959f38645674fbf879608027a7c5430a6a2642175c2eb05da3d3a7dec5e917813d3e7a789e29f77091c7dcc5b90b6a0092609c4bd1825125e28d849707d52aee120803485d73eac07b8abb05d627927dbc3b709f10bae1758d78962f2c5c7af42eb8f9a0baa76dc5bd1bb12aee19c8fab01ee2aec76d8a5114121f1c1754fb58986194a76dc75b05263b6a774c91510ea3ba2728c4d30ac12aee19c8fab157629445138b6514112aee7d580f7157628a43e3833905d627fa55dc29315760b7c72889e49f67091c3934e518f8e39427d8c7c70efd3eae0aa89a29f1307341624f7b808a33b4432c86504dd3d96346873682ab05544f082ed0eb6058434286b70ed625bc79ac9170cb13c5e064859c9d7f162c2c68e949d7725a4451855e911322244ba4c39814a012a0aac155134530c659588a6913304ec3264813851a30e20aec4d1135505560ae875b04a603dc7bd8f1702aa2934505833905c20a2c61841558b9e094c15e87c313c205542a285370a56150444c8f651402287c4c982e105163afc5ce88129133169c3bd877f1ac607c419380db01c215d43278489099105564f087c30b9e1d6c15e8fab1eca22640aa887910e621d45568b1111363e8c75f8a03140217a42f58a7302c21a1475d89ff09a63cd275fc3391d7d3aee47f8ae9806e2b3244cc2890e9905567c485eb0bd23aec3ad825313aa0ce41708ebf1a7a226c44c815511062c441628fa315d13d963ad82530bde17b42f28a0306720b841458ebf113a226c44c887711062c4469e826f1d760b1c7d18155018a3d927d5c5a70c9a1dec3bf80e103e20c9a7d3c409079d3e862d184fc9037206c2f84f7b9ef627844ea8f8b85163e827bdc15d01ee3c5e4f287d105d505763ad815d136a26cc78b89a71c6e0ce458a4f1782ba26dc07b8ee78f960bae73285bd1f55062e2ff85fb006905760c582eb1f0e1d6c129815c98633e2c75f42eb83163dec4f089e501ee3c5c17589e28d272ab440c42eb98620a4c347894d12b225445888fa3117e254c43a8b1d0eb639ec7d382eb0f260d044ec8ee705261d6c30f8f010d262e642418fad878a0ff2175c293129a254c4a88b111f4624542438fad0bd60a4c347894d12a621d47738915157629cc1758a910d720f0c77d4fad9cf6173c7608faf14413e9e1298875122a3eb45074fa38eb60cfc744c6e10f2530c66188e7b0bca0a4c4a68953122a3a24760c1611dbd3a2673c8a20986317945098ef71d12283a47fc5b709f9062e7608f7b01ee3e8c2e788ff031629447d38c3114653ebe2d38d749f4f179473c8a3c83172794149894d12a621d412989150d1e1d6c07b818b1f4e3eb60b08ee984e23ba44794c318a5230c47d5ce651bb23ea618f8d689f4f0a4c2e78abb05be) (q (ReplayFast.packedGroup 6 0xa8413f4ae995d2352a8e7c7cf1d3947363dc8e72860b223418251cb973e10aa8e4c53d09f9471e01f8286a38b01741424c938e6e324c8475033a06618a20fdc37306f207ec11851c38dd21ef48e0c34d0f4946fe3d98bc2a37b0f148ddc591228546e60a38658a36f00fc16f8280a36b1b9470082030cc940fe22b903ea3670edc32b4d019a021cda8d8c153190946be48a8656a35b32a43cc51ab99aa1e4a8d4c5911a65469e3458007052e049c11684ad0c5a24244858857117a24fc0c98eef0caa31d28d2cccb1a65468e1e38b20a343075c0ee8378a33f1164229862e83ab07541184f6f8bbe3dba8cec8010015466e0a98edea12f0a3484b519985be465e0a9827ea32b0a647d251938d76313a8c8c16d0371463e7758800a31b033c1b9518b840a29ca8c4c4d70bca31028c3c58d0b162a428c2c795230703f428551818dae0ccc700517f89a22c828bec2fb22f7166c3b643c18b320f042744f31844a3cc28bcc6bf04561c0a8bbd0fd06e525ae17c86bf12d545d603285ef0a153d1e2438f4696ef2f845888b76a2e72ed483551718eae0b9c3b5516f88f2121c380516d82a61962660ccc106e145ae34383c522c51bfe37f862c9ef7076c7694bc7852a3dec0228bc69d4f134c7535169823a18a28b3c1d706e145963d8877ea2c71cdc55e865a98d31b1c6345161817a0b6a8afc2ed04dd375643a8b5d05fe09d45a28dd4a2bb0bdc137515b81963e6e7cd84b0a2b3234c25851438d6e450c32b5157981a195a8aac92512fe31ea8a9c6190a3145460938ceea29f19e463b514d817a15da8a5c4ad078a1c047e68656a29332a43c951478b2245161e28c370cae1cb48a1caad12e21da28a0c91511d144fe26b882721213e7e12a8f9ea0a32f8458890510dbe44f63968790a277027c01b80a0a273017427e513787de10c289ac02d226721440bb513185ce274a897c2490e4544b618982d4a24f0a0c13f80e5224d44ae13f9129861e0c44012512783e20092892c1150069448e05d80349d1307ec74451218ed21db435e82f1189d447e56d8be1150a142428786e309b23fea88ec2a90556004288dc011085944661528e8d189626ea4a6c22d129a2c2438151178a4a13e288ac46f01d20092889c4db0fd1444647887590abe39443ca848101f20314103880b102a20f43f480a904ae23ca887c7590baa1cdc4a9895112b6344459088f1162224341e383c51ca21e5478c862701f2081c54345bda21616f46b48bb9221b0c543be4e6f8ace157c07c80c91cdd442e3bf877b062e2ee2884ca83064a1dfa883c9170cb5441626285350c9131be3608c6ea2073b0c3138629094603345494611806a1844880c3510f4d43fe3e482490e5543f63c98b7d210607f453950fb898a1f4c3294ff39fe615ca87cc04721ea2f2464350f78956163c86c50f5824a43ce2c98628879b10741e650f18eba23ca3f1c3c50fc53cc61158a9285fb058c17e470587561c12006c045024e431c85e80851e62200400642d981d2037416c50ef8eb217943c850ed8a7a0262875c7c51cf543a622f844499430a6c65050e7864635aa872c1e10391438e1e28b20a1c3037c1d250df81c604fa86ec281050a0aa40b450db8bde0cf43cc50d98bb6189a86bc7b10ef5435617b8770a1a70f1c1df8a8aa19f43348658f29219d434628684830a15432e32c890f2195433e7658a73031a075c5484f2982e63ca433250cd82be432e0ab8a8ca19313442768161218e0efc13a90250cb21fa40ee8808a18f056c12a8270a17f1a5485f50c5980613b2593c045164d430e34b8750a1831a5c572484390862b7283ac7af0f493b060038eef20ea0ffa17ec91f05fa2d12387c70f0c9d2c9e1e28b271d8142fe2a08748a17b0bcc0b18274a1770f8485cc4d70ba2142285bc6090a3142d603285e71c7942ce32b90b1889a10ea857c67507c20f147485099800e4262856c2e104a62402855c5eb0f2942a637487a4a14f0bfc0208274a14b17b45e050a391d63cca850c5871641427e24f821f0e4942761dd865aa137127c2164081824e020284cc3db07fd425e2c8904f0e62312284ac33b21270cf454950918eb217943ca508f89ae1744285508d8f721d2a845c591191942263e2874aa10f1a2439b50858de6182c3d5508381e603d43ca50818f561c443d3507f96ba226a83ec7570ed541ee2bd8d32a0ef080c83b5079829e051c136507783f20dc283ac477096541ce317847909611bfe37f8378a0e30c4c142506f8af61922836c5870eaa1db2835c4d30b0e13aa834c22d20cf12b43834eb985e63ae2832c2f304da418e0e98370a0c31644672505f8dd21f7a82ec52709fd3b967728008a0b7120c331505984360d7282bc1c706a60b7282ac2f706e13a0e17a8e82a0a71cec5c1cb8306e541462f683dd0a11413e17b80450b2209bc43d8877165625bc275872d1875413634b82b49e1f0114787504b8f9e1a543a84afb95f61daa824cf2f14e53bee3608efb08aa1da27b0c2fd1ec1411e649850ca08b16b428050438baa1d643ca90418ac20ccc05182d6a07f0c0c446c7ef111930463e48c10a07b16643b4437b85060dec1424b2389a62c8a7a6c5dd1e9940ee3f7888d06013dce3ab8f72964701145915039861a0b5281bc30705a940d6107824ca067173c3d5486d866e21b2818c75b0682) (ReplayFast.packedGroup 6 0x14e47dc84fca60b2d7c42c530387d2147293bc5f924ed4c06376823f0e494bfe26888dca5fb11bc3e292fd074a038c01281e505a94bf623781eb004a0b6410486c704994bee15783a10746090c0718024a5f30724359504786a21e921b4c4d1208e1cda1b3c5db0ea616441b4876d25f21cec4a8895b162224341b38baea5f3176c1b1836f19de2eba1b4c5910ea6176c4b7896912e62e1c588890d0e762ebc1b48628a1fb1c7c38a81f29947134c2be8ca29fbf352c88b80e51fbd41562b98571016a2a6270fc2f70ea622744b7897d20aa0dcc7018c3b03ae43f40678e1e97ef2fdc5fc85470d412e761b88b9d04d94bde3e78d50a5eb149428a52f3862a375a8b2c5b722c9374e3d88dd2a5e32624977c29b13a93f263298fc90c912f566198bd521cd4bb629d86951a69439e3be90e70ef53ace2be83c51d6648ba975c2cd0592095c17882ef15194ba62dc8ddaa5cf1b6451852e596ba2c0a971c22d1e95461e3bf8bd50ef52dae5b58940a2431ad463b4ebf8eba254c4a88b5d16223e8c8c38ebf0dbe17a43c84ebf86823d8c3ae8ebf102244828c3c95116223e8c4a98b5d1ec61d743ca8b7d0bd62044539918722414b8624d860325bf1bd401a52dd8b6e435a96dc7b31cf54b6638e864ca5af0c2c1848024a5ab2a6c3c152d18f5e4b4461983151ad54b4e1db8502a5a31ebc8854cbd84fe32f414245bd8f8e16f2967c3e111b9459e0ee9166a0c7076483152cd8f4a1e9c10a849b00694b2e1699286a5931bac3768034960715544b08b02a58f01448e452c5948a15f451e52c383ba40ea640c4d119014b0613682710cb6034422b8808a57f19c40b1865903ba09b295ec6710cad4aee36386b2a57316bc2d58024a56f0a6c39f4acf80ba2b3a95ac1ed02d94ace0f78284a563183401a52af8b9e1e9a289c5131c1d4ab6326865108ce1322955c7cd1aa12b3e7f48283159e4aa60f692a781d20cb2952c1f103de0a1a951c4d109d618a406580770252012440f88408e1f189c57f8f9a8e1b1c3438752a19b0a1c0294fc495253b15e401d8b06a537299c4f1529986a60b5410a87aa9bc304546f04b4b8a562d2a94bc3d3004605b294ac4fd0a0214d41e74ca98f3232a433251ad8db246b45d852938b5615da946d28d14aa1d54520528d8ea61d6451f5285a2124a343bc8a8301ba4a1435582daa52328f43ac8a52a51f1cf44f15285a50a274a946d2850efa0c4c4e94f4584563d12945d2870d654a2637486b30f4a4a1e10981c8a50b1d74941d10913ba4a062d885b31fc63762884d1090ef549fe0738280a4fb1f1473c527b83de009289ec92512fe249c46c86d90bb644f462050c3855e1f3c8614e3f822638fa93cc491088949de22080250b5202bc2b9510f8ce234442be84d30db2443a38dc64d0e36192a93ac08701be04f2939c5e114e549c608a9268a4df161c6994fad8d0e3eb2936c0b505b549ae1f48514a3f31a648fc5269821a15ca933c95d0ff6254c5ae82fb231a1dc2932c4a907860ff2931c13b0ca14986214842d24bf003c2a6525d8aca157c07d80a8a4b7015401e52598dde1e8a92bc6990e5549560dd81f2a4a70d446a35251848e0ea2927c1150c9d49364b78d2b1919492e088803ca4931ad424f8720a48f16442ed879d09a21d4c4be897b130234ac4758b5d121a323464385091a661db486c83c701a20f943618f9aa34b1ca4391849f0d6a46943135245a26e06a60d48010a4870acc6f24d2d89a234b2920c133006948fe2648648a47b03dc4de46378c6e04e46ed8726a47714ac28a415182a206fa288c5ef0f2a03f42885239a2e248de5f88f58a46b13142a0904b0c920ac4157801118563f9a919c3c507c219cc5ef523189a230da917c5d10c4d48b60b089a492cb25944d1522b8516268a914c11106ad489e00f85cca44b1adc4fa5223808a476a565c7a715961e8a67cc683078a33e2910c6730cde285a90fc9cb138631144e0521d9b86288c2c38a38a43722f41fe521989aa056c5475217a42a15e42b880dd08ce173290ac48908ba132a909c32b0af215c406e846b0b99484609387f318910206022828d0101483e0728330a41b183c905c6f30f45482637a87a49d37134433783e1078a12b474d8c40a40f10bc218846507a54816399899ca40708340db4acb82222b2a900c7b70f4547fe0a98b7aa3fb0edc21751fb801e06e28fcc00f036d47de10c8034a3eb413c4c951479b861da2175c25b05d54516339914482ab05f40aa4fab8ce6451a787c2911e1d38b61b08e2c9c231e1c7d545c7853238422e1c5c30042171a736c4d71cd90bae0be82eaa2971a0c8a541558f0e05525bcc75b16f146f634191bc9f57096c7d541d18eae0742591c253164547ce1498c8299d70a6c6754f598eb63d62856c28b2159413e146904e9d730a2c75c4f6b8eae3daa7ccc6851f313d8e3ab8f629de71d74779490f8cea243a8e9c75723a53e4633a8f909f7b1d647de51f18a4223fa690c3ad1a4147be10881c8a3db12441f551eb876e10a28f4cd2d13ad253e145894ea3cf28a452a8f3314694796186877e96732ce427451e3807e0a028f0c3e107fa2a1445c4c5d823e31728efcb1d1919477614782f7168a30ea41fc6dd107d3a3e4b78e8f12e5476e3ab82ed15f547662ef8bc0a3af01748eac2a70505474e176876aa3a3))) (q (q (ReplayFast.packedGroup 6 0x266c4e680450522094c47153ff81ce03a414253df80624f7a9fdc21b0f454fbe77c8a14a7cf27b49ba8b20870b0e141c38650a7c327b45158e1113854e766008c8c971b0a6c5c652638f7e498a9b5c7d726d615a49e6811506be0454552536ba7ce1f5c1db93ed083a108420c8c2b09ee4fbc9ff936b281a0d649fd82b11ce60e3489d536ba81a0d642d185ad0af60ccc336835f042e08349fd869f055a06bc0a9936b271e4e749f053ff8cda1a5434c940b0dda4ffc1af540f81ee274aa05c3590b460e0c4a4940981ee27dca01d3b722c54feea04835ea7df1f5c9f68c2b09ee1064210841d27ce11ac7d393ef28060d441a78a9527f5501e3ab8d06a807501ca0185af0b461e8c3a1940b281b0444086803ca81705041ab80a128134f34039856d0079501e2d685a30fbe50163d19403843650061ab93ff821a1abc2bc53fd85da0b9c4df53fb9bce00d29f8c75722854fbe3eb93ed0832108420e846b0af60edc37483d309ee16b495c93ef0f7a3eca9f7c6e9158e1a6433693f106ae48a40838099057625249fc93ef13c94fe671b896714114fbe947896f27de4fde39c916312a64edc9fac87512c94fc634c86e90cda084c1068727275a2524144928f12de27949f893f38eae274a9f8c76d05be0a140a9865b155a256439c93ef93ee2164504528f970e4a3a9f6c46b079d4f9e3eb846b1f4e4fb430393e6a7db1f5c9f681150ad24f341af53ed8fae11ac7d393e7a7ce107428a53e788d60f5477f84f327cd4fae5688280a62b086c98a53e98f9e3eca9f3c51d27cb00ec2bc53e38e6e254c5ae876d148e282c650899ca7c329448a18a4aa7bf00cc1af53dd8f8a36e29ecca29146a45fc5285387a7962ac279cd12905091f5e938938727b24f2c9ec85cf1e7249c49c38333076e00cc10d834906a6084c9e780bd08823bfc16d841d08121064963912909fa00dc02a8ae7004a186c18a8fc90fae1a549edc9e526d3279c9aac3f313c11f5e33687d70d3227944f1939112a22c449aa9368a7b32ac49c34f39a70e0cac2b88f39279d1bde34a86f6a79f1acc1698576a78349a46f9cdf300694e1e9c3927106be49c49c393a9950200d29d2c5710ae63bfc01c937ea70f4e1c93883b70066084c10693cd1dfe110420e84210812106496384fd0072015c01b80550ae62b9c01285cf279e186c9d2869b02d607cc9d48fc90f864f029d4c7d127514e969d2937706b1060e0c1897ca7af4f4439c895312a221d458887950e5e1d6c9eac26f13794f464fd8a4f13a229ac1298864a74b083410b821b066619b41ac9389274a1a7c0d7815327a14f4e529939fa73e29429e8d10712fa279c9c78794a79f015c10682130cda0d3c3cf877b2782054c0b5869b26a7196c48a9352a70f0cac9c393cd006a15c424d83d300464a2a9e6c21b1c524a2a9e5c035092645329e4cad1197d22261298888a78f00ec28f53c58db227d29e1c9f714a638444e653c180ae015419481f300494c869908a1aa77f094c17082c6a77b03dc4fd53bb80660d5a9dcc7d90e4e1a729dbd22d13792f7e1f08bdea76b18cc31a87269ef33de47ac53b392b225c439b917114114ebe9d787270e821f629d8c2a705014ebe20c8465098d4eb638f86990f7a05ac19481f2a75705ac0f94a6394c6278a9d4c37f0ca54e9e3e48726a74b0e1c1c28652a747146c30d53a194de45c29cfc3f314954e76603938ca7370084011832ca73310241e8539792fa2e1c9b85395827200927bccea31ef14e4e1aa8034a7234bc439c538f92f21d6c4fc538d8f2a1e4c36c9360a71727dc4f6902f13154e263e98726a70f04540868574a70b4e0407b938393f60fcc4fa538181ee27e2638ca3718e228729bfc41d09f92f4e1298bd2a18b431439b537d93ea281c4e58a430e6626629bdc4d113b54de651284d114614dde5988782a6eb27bc26889eca6e710742048514a6e338cc39c4383870e0e0c393536f85463fa29b6ce370e7d4da69b489d0a6d7458c529536994a626e40b09162a6cf092c3ec8726a6cb0aa413f536394aa28d42ed8a46a6c3293c51885db14854d7e75192e2a6bb0f8450b535b9466176c5225359980e1e529abc7830ef60c343ee53558ea61e529a9c95326a31cdc4f1534f8b2228129a6c31700494d2e3048034a4db44a49365349842e0d729a3c3e109a20ff446088a6a68b0084011832ea6871f4c9314af98ce22be43324b95852a2e529a0c11d0c5203fc0414fb58fa63ed299fc6b71909486656c84f1243213a299ec3230da61df299dc501007e0ef299ccc8d09d2134c516533788d62b4260bc4c5182d4cd628a89daa6330edc98c5333807e0282998c0710a3d4cbe293932700ba13f42358d6b1fc64cb60b382869dcb04940938ee4a657200400453298a4e44e21a3c895068d4c9e02e905ca64b0cac21653238f5e2f52990c9b7133a29346a18a4691130bb48e98889058d4c7e41b80a8a0eb1bc483a526b8a4649aa98ec86f03f54c6e0ad87e08c6318d431853198af613e2318c63109f140ae300902aa62f0bdc1b95315841a1c9a79cc49b022a2b22113d063044e064a090c1211e714c4e394872103d6092a988c84710114c3e070813c85cb0b9470e4b8d8d1e2e349714f1f90b20b1c2bd8f1ea61b0b9c44292e51135093e0db81b503ce093a985cb5d1b494c260f3824ca60f) (ReplayFast.packedGroup 6 0x238c3b1940d0cda333c9e985cf076e4b329d1d3a31451333e3b1941b199d509614a8988a81b506c2fb8ccf8ae24e94195476391c60edc3368ccf0b9e1d8c9e992cd8e6e254c96689151e5a50a2966c95312a224545889429271e1e4294bcc2b07a60cac0118577044600ec28d8bb39766186c674c6b3006607223b1d40d11c61a7420e84092832333c20c8de708420f341db866d0ec633a44fb8a511496509435b857b0cae13f4556805712e2474c4e64ce991c6503434e866d079a10742108ccf081210646f394190ec6183467492b923df15a401a8fb78dea38a2674c66d11c6503434e841d081210646f39419199e0f342108763181219b448a89e113ca1adc7db47638c1a0edc61583d30656008c2bb8eed014600d437a86b3037647bc96682090fbe511439b8953163a513c94b9437035e0ab43b18a351452273c5b6899c8ec71cdc4a98883122a33a432b92250ece1d8c165544f85420a0c0a99162a88b29445228a270b225092667c8e3281a51149e9869d24260f2c204841d076e19b49d2857b09ee4ae428a944f27a633a44fc8a4d146a291c52a875b0db2176c667544591c61a7420c8409079a5112674c73712a624545ae8ce8a89f059c142828315a60b7c1539391289b254c5ae89e528971dc43b68757244933a6674944993ea33944e554459bce50fe3d5943b8dea50e63578579017200d2a12c9f714a24fc4525541f8d6e474aa06c8e30d3d502632b940394de474a9fcc16704fd4f261f98a06a75b0a040d28284a7470fcc512539583c60a12471c8e3285a22849ca94250d32117c1e894330aee088c3c18b650b9e028c16f92c90d6606ec4f389d3173735e47bb875b17360b229cac6a308121074471942d11423cf43c187110f8e4e541e58fe3281d4e56a1683d30656008c2b8857704464be401d803327454d4e947897c91c70edc33688e3275a4e542358c2b28365094a0493c902a64d4a9dac13321f54e569ca82231dfe107422094250656238c1db866d017215cc27e85f900ae50229cad3ad11c60edc3369395284a1a64124802308be0f44a1985771dda028c27e92c9276a1acc0dd91ef039200cc30d852700264d4c0a981af0542278ca1b873712a6220c9fc938f13ca274c16582ed13754fe64fd8a5513a225e49d7c2ed05954e5696486a30832102420e93ad11c64ebc1e593a509fa3bb422193f50c361f4c87d8fb327294fd601b851aa75f0f4c19580230ae215dc359803b0392146c01982412712186a9d6c8e3076e19b49d7846b185613dc95c941b079e509420c93f5275a1abc05c8579022600f29d6c7d90e4e079c0f4828501ee27949d689f6a7eb1f64964872703be08eca0653af91c64fd4a1286990046117c1e894331dda088c96486b3039213f4019823f276a4eba9fad3f527f21abc11153f9a7ea1a8c20c841d11c64fe4a0184fca7f300bc1e9832b004615c42fc9366a7eb4b2435188e30812108420e83cd27ea0f2c27e8eed08861ac4a1f803502f2009411d821ca7eb27944bc832b0ae215dc77685cf0076146ca2289e7056e50dc703809d12fa25ec9fc88a527ea4dd2a01c3b70cda2c142fc805701ee27dc4d293b71c6e1ce455e8f5ea7ef015401248e391c611ac7d383cf0832379c3748c2b25724fdc30685691c5200d29fbc3cd2101238e37483cd150250ec20c88e30f7a1ea4393860d15754eb671993f691c70f3484086e90f4a50ec34c841d0832507c4f284210cda50fc7f79449056e44ec47183cb09fa009401c93ad0d6215da471c3b706561acc2bb81bb0146500c5228a270b22238aa01d3f90e76254c44193f3286e50e4a015449a88a511e02b84fca88b0f4c195802328874e6c2bb8169288300e4142543f80420f4c02a84fca8771ba43368eff079e0f44a1986a30d6615dc01185cf0bee181c0dd80a300724a2427e87bd0aa24e6c9d889e30e6e254c4a8888317c250ec396943d0eae27ac62089eea87b28d46208a1aa87750dc4e9943985964ff44f254379a9e26eaa1aca63137550ce77f83cf08d615c2a18c9f90672282aa17c161139d50b62d68c2aa8470904393541f8bee1eec324941b8b4630aa9b5ca1b14a228d41f092f11ac11f5e4fc8a471416273c79b899c8def17d424e43cd8fae11ac1e6941d26d615ec1998fa707a60f3c2d185ad257210640e2941b0dee15a42b692f505b60b7c4f289e70ea633549c646f78d66086c37b849b1795507634a83cea82f084c10681f2954b0d4c552539f893a00d21e6c7d7282e5074235941f284a13dc1e6936b076e19b47d383cf273e4ae41849421838a45829cfc5ad0b464ae42d7942128460ccc017821b1c5205042b6803d00e63794144942d13ce1ce49cf542d92a6254448a8b1128524e34a15c75313c950a65278ce914a9508695c9421043638a42b48514a84b1a641e7541f8d3e1f5ca0b92b909ee4dac23594250612091ca0f93ab838a4eaaa13c03b0a3950963eb846b079e1064a0e94170b5a13dc2d1936b0fb24c54a11c35d022202ec01e542186ba044408a851ca83f3ce40f09160a83b1f5c9b5846b1f4e0f3c20c941b86aa0d4c01a8de78c161bcc6f3540da81a1acaa0cc6070a29505e61587d6879b13cc1e6541593ee33944e6541390b227fa5b0cb610e6d504606e8579281b110c01a540b8b520092471c9f7139a0bb451389f7136a)) (q (ReplayFast.packedGroup 6 0x27329f3cd7913cd4f663b693d8a60b4f649f39305290552e651184ad141d52de0b38282879b28d45ee8a1a8307526c1e68183257202f47ec54b5936629344fa89cb133205841488842a9674ae4306860b23dd308e3e28c22a963047c539510381e6440a7e8cfd112dd52bea5789cea69718149a5542f8bea50baa57ca1b145226dc787899ca95b0b5410483a0a5b34b6432554ab847a0e7c0cd821ca953270c0b089aaa94f25445f0943ca94b134462054a3891a126c39354a18f6a3562a4dc183079a526c8a68d1b8ade346aa4fc60d017a415c9e5549b9562060aa4bc24b0e4d508e37887bd2845525671b8d0aa8870c543c1542f8bf200d2a16c19904395076a1789b68a9f1f4c2a75409a91e28929f8d3d513b5367e8948d9f1e714b7e01d851aa06b1b5c6854b97a36a2a4a58bc0bb0bf215d20c1c183162e2e5ca16877b0f061f0c3e290351ac60f3c34d940ea06b060c5cb942d0ef61d043c18fe308be40d477681bca06b2e5ca1681830f063f8c22f877b0e860f4434d8eed128d2e5e81a8183172e2c5c96f8695283a3bfc011846b273214942b882230c3600cc37592f88c2f00cc30b52dfa06a060c5cb8b1725be3bfc1e7802308d64e642928bb38ae2088c5d953999dda13f296fd035162e060c34d938525be2e5c0c1869b268b0a944a452df83061a6c58b9035270a2c5c81a92df0af627941db866d27e24d144f3939927e3279c9c78e0712f62d748a1947ca7330fcc9b053458b9e4dca96fd345172d40d60c18b970a6e3e84a0d90350d2a4a5a81ac183172e14dc7d0941b206a4a5e77f8eeca06b060c58b869b1632060c5cb853700ae3e825cbd03503060f4434d8695172d40d60c183d10d2a10749cc832b18562c5c81a92970ae146ee52a8a4f145629244bc91baa06b060c1e8869b07a6008c1958c2b288610748044e9f8ff627844d18e9f13a92e5e58b8b199376274c70889e6962f2c5c0c187ad1cce30ac3bd4b17879a060c5cb8b19206a2c5a5f5d2df0f492c6677f83cf286611ac306860b1dda00d427e86f50e821e9258bc3cd03062e5ca4b9495076e19b434d8b17163227e258bc1830d360f345cb9497292a0edc58b857b17d64edc4fa9225137a27a45bd8a6f21a92fae3ab948112de21dc5f589b3140e25044e54beb8cda4fc258bc69b083a525ca4a83b709fa00fc58b89a5276e27d44de89e916f60bdc1458bea962f50244d98a071396058458b8940a81319b44dd86b72811525e3da90810f4a18343058b3aa92b525477f83cf0d4211ac9cd82a91dda0a02a4ac9e50d360edc3369495268a15ec9f889e0a92b19b44d289f5244a27a432b8915127635f436b87a50e8625229a2c41d288d40d63dc8fd4972f0f340c1901d076e19b461583d307a20cac9cc80210046107434a869b283252543dc8b970f4e1e949a2860d206a0e841d282b1027d5256a4b949529364edc4f6949d13dd526ea4d8a2927e22892a4dd49b136e28d44e78161293b134448c549b8eae52044b78d2b191a450c5185497a03a51a4a4a949714522894a4cc9ab13fe253c4e15497a91e525c2c88b19936e282c4e7816116322502a4bca47136227244a78a04a92b4e6c0118eed21b92c7e4f589f913e627b44fa8b1f13dd2c165828a34a9272794a48d3d113b1523e5268591148540763db901ca46f48dc42c548d92f21db2a45c85917e233daa44c3eb0a39521e36c8cf6a90b25e43b693fd13f626f480889e8a60b4c1439b548393fe45fc50054818eda4ff44de8c3b13d151fe51a8a4d148e33ec50d540da7fa50344de547d93ea2164503547ba7e61db2a3cc951162251de6bd89d2a8eb1d6c7ac8f210f2151ce67b89bea8e327ac19c89fca8df14e489c546d819e0de2a35c9f51c22272aa34c9f913e616444f6535ba6b6294a795cf2b1455519e7968790a8cb016c27e4239838608e40f9546393e6176c4f7546183d20cbaa2fc6210e0d51762fc945b817215caa2cc4430bea15c2a2bcbdd1429515600982b9035d514e5338959117e514677c89e0a89f1c1c0eb870091f30b2c47c82c6815f02bc0124b1f895a0f848458b1f07f94ebe3ab93aea88b27bc5828ce4a81b0bdc4f453d78dd21ea277cc9d713be276c2568ef89fab1e9c7ea87a4a7ab31044eb4ef99df2275a9e8c59113bd4c4650f8c41141d438607290e0a59b01148624fd58dea2a9a582ca2f0b22287a57bc3a1074a0ab46ca48e3a71626f2432d31102c91d8e86280d316411066721873683071d8ca1688e30306088c2208eff0f062cc420e84190ef621943ee85f91faa15ca432c763285a060c111832b1dfe10740de860d16091026432873883071d8ca1688e30cda1024a068af70f061dec9d28ee705be18d42e78fa1007e3bb42208eff1fc650dc96689f714a627347bb8a6303054b3696392f1259a4f5c9e88d7927894b369e887391a16254c397875b10ea4f5257bc409281a1d8ca16866d07a20cac20e84210ae215dc776803b0b9e1dec77386390132278c57b895127212bde58889d31eee279a204c763285a238c1db866d0d3a1074210840915ee1e0c1e593a505be4ddc2e789e3258e4b3257bd42d076e0f4c19580210ae215dc776803b0b9e4a5c3c18af705be050404c89e3259b1cdc4ad895d0ff624344a9891525e227844ef89d513124af437fc1270dfd333e15d89468ec7) (ReplayFast.packedGroup 6 0x55aea15866d0e722564492954912a22f8458884c52aa6342c5e087950dae5354505956b2a622802ab5c95116221e541998bc10cda1314aa983f10a0a551470389bf2ad344a4ab3c2d72acb0b5405a9524aac727641b0866d0e72254c48a84c52aa61be4ab18f912abe543aab1c66d0e721314aa986f9285655861b08959124a55244a9895116222f043ca892b2abf54aca8e89ce92572d74960952c84b31a8c12c892b134555763c986e514e620445488869046240b2495c66d2aba24ac39c555d8532309c4ea492b92562762aadcc2713fd55664ad890d12a62454093919f0c5e113c95e55398bc2256449295490bbe29cc47b88ab12a624544ae87fb0d8a2a4495e8659024a0f241d586630cd21e3c0bf8376925719b44ac892512a624543fb953d0d8e0fc437c9539002e006c0af8f5f077e24acaab85df0bc2433a495c953122a243c4ac892512ba1fec3fb8b1d0ec254748b3892b2aab55544e45539aa7a54e2aabcc2714095556199833913e62f149798a9eaaa32044aa88a92aaa71b240c1952084b309644d1554b8d860be46db42598cda1cdc12c954b0d45554646880cd2a9f12c4317554b8df227944a989151f224b043a9866d12b22494aa4895b121a2d741f8954b144655362ef85e114e6204454888d10b2e12c43b680cd0c5d552e4a989151f2254e633683f113be2564492954912a62c742ed85df0bc254a4a9c8814a0f71d4c2ef85e114e62a442cb82fb0ed9096633687370d46254c48a953720f6096c12c89e4aa9305ccaa3c6e50cc954ae199943122520b5416b81c502d2295c142550f92ba1fec4a989152a55543622c865684b31314a9089d912a64b044a88b110cda256449291b5122a3e443a98b5d163a187c2e785552a861e4c5be86d72a1a550484194d504b20a644ea42598b9e53544a98959124a25743fd82592a1e2802a6ac4c50fa653543658fb2a9ab009409c94d4aa4b0714012550f8b9e543c4ea4259922a3e443368b5d07e245f41b98a91189e0b9c45995251dc6096447955218d9211042d28470a31b25743fd895316ba0bec8c6876ca5832d7448a86c1257a1154699507b8cda25644928953122a1fdc2e786f920f6273c514941d05264b04a8e91f31e52196c36b86e31416115c1df950f2a4217bc51a507b8cda27643a989511622155430f8953122a3e44aa187930dae2df4a918959124a46d45ae8b1d0b9e0fc4a869545138a543c71b907aaa8b254c48a95231f2225644928b5d02c245ec32d8a9110120efc45995250fd141ee4a88b1112b224948da875312a62e1c83d89d51c3e26eaaa1c953122a548c4a88b1112b224948da8b5d163a1e3c0808663090655063a9950d103554fe54f9054aa7b169c634553b888211c28bdc2ff22f554e645a9524aa1f1f4c26285292a1e1924365940a91ab007454888d514e612c4841862ca99714d4a6555378cda0edc6598182aa6b2a442588597024a18aa22dca91060a116c539553383c205a2a98ce3d1902134407e8509005a3f9444a8257068554be8d485911a3e3dfc961876ca0f717cc83d552da2fa424aa95d167121d24ae14c85e10bbe1e3c19d8f252a522054487815f03ae077440181931256002aa86c5ef14e6549c548507b8fa6131448a8f9116ba543429486b520f61922a94c5e10fcd549e2cd90250ed95496000817107ce19a2a91c3c70d82195aa8fceeb0a0f049431743b38906141c1d983e6aa3704ec60b4f9f85261b14494892f101a011c7cf87e0a5830584149873912a6245432d83bf12b2249443a91f31e4a546c39792bf258154760b082930e72254c48a865b077e47cc22b8959124a1fdc794895d0ff6254458888752a3a1b8ca90833d22ce547c362872f125e3a0c40655218526204449486c5002e433aa8fd1670d8a24a44978811101a420c17a8372aa3b0584149873912a6245432d83bf12b2249443a91f31e4a546c3978eb925831fa4960551b85261ce44ac89250cc619944a88b111a161e4c24181011d955466081951781ae04f2a8ac4c50a521922a89c5a32209544639c8951162225644928d0b0cc638047e183ab11560f22a86c5550a0a543c36b950caa1f1f4c26285290be63ecca058648aa1b1ce44a88b1112b224944a98b1d1a16198c7928e01090604043f3881a9c2b1b8c70a550b89860092a84c29905362612a83c0570a01541667b89fea8e751cc4de45178be614a428b55038a7a29a240bc003102d540628f84130a31537602f94dca9ff02cc2b954fb8fe22354a7d54fd85da094c16254fb87fe100422784b2a9f3168ca3754f7a5ae53d68a686ad05b553cea159466a9e3016415d54efa57215caa74d4e9143553b662094eb89a227626ddcdbb187553a650785911429539e3059258a9cb0b5c2b59080a9c7286c1f08a34a9c31bbc39354df970e33825f9cbf30f25537695c8500a9b700dc27f54d98af62d82a6bc0bd15623f6416b85792572502c07484610b995356a0594d38c9e108c32654d192a22c444ac89251c020f32a05c5a528154d0e2969342a99f0d2c01a54cda3da147a881c57b25721db431481cb2205532e2d184f8a99313e4280805d0aa1531e3728810a98b3f6495c52278046489aa61cfb3004953060f68330a97f0a944a354bd95a207caa4dc9171211326e4da8c9b1399060ea4d846b03060f4aa5dca0905ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3e7c1b08f4f1c2a1e3c792866313ca3e449608483020200b444a834326ce3f9440d4e1592a624545ae8793275603dc9c089bd13e63e446e885e11c294eae4ac89252a92254c4ad890d2a0e15ec95c81cb13ca2df45ae83f125821db44ef85e12aa13d3e96b8b3d0dae52a43c94b3da5ae173c7a78b3d20aa091c9d54b3da5ae2cf27cfc66d12b22494aa48953122a256c4868b5d0d4609642e785c707e21be47cf8a0b140a3e44960954c9f3f060c35182590b9e171c37c866d1f3e543c19c89d2aa1f0a645c3950f2a3a03dc9c08e1f1379547626f83f12a06541c2bd829912b22494aa489532a3a291c4ce95592a7154765ae92c110b241ec4f95511a25252a619995669f3f0a643368959124a55244a9891516ba1a8c12c85cf0b8e137c1f88f9f06661e3cab3912913ca3e44960951120f63d7c0b089c89f3f09642e787930dae2ac42bd8b3d05be1db44f24f4f8b9e44a45588b3da5720714aab86b28b8f14d42d18b41220a4b6438a87d301ae040c0c1813d00a213ea12cc2590d463d3c36381832ac20fc437c866d2a7a171c4d589b10e6e254c4a8895b122a2c74588890d167a1cb4397875b1cae26947cf89a12952309c4d354a98e6e256c486895310ea24543b086f921ea0a3c95f880d125e1b1495e90d30cb12cf64d8879117821b94aaf857b0b1e164c3f388d501ee072c4d28b3d0049171ea9e86c7030655843b083f10df219b4aaa872f0eb6171c4f68f9f138652a4aad8eb9a3e60a648ca8953122a21d41368eb91ebe0bd48adc4571da53e7e3638fe30fce4a1454f8711038a555c95d45c793be1cbc39686c70df21cdc4a9895912b6245458e8875124a243472b85c71f3e15ec8ad86270dc64d3623b86629f3f1d8437c87e71d7a38dc4df92bf02c247cc7cf9162a2b715ec54f84eb0c52189c0e5915a8b8f1cdc4ac89252a921cb44a98b1d1cae256c48687f70ec20a64a8e90f508b61e2c19e934d0cc615ec2e384770c4d5556aaa89d8aaaf15b416d5555aac20fc4aaa873712a22c443c886e50e6e254c4ad891510ea2434aab555585324654685895312b225444ad86e5163a1fdc588890d2aa955863638441098216c4238555797821b1c37c95572abe15ec2c785930fce2354487815f03ba3d7c27395611d7b1f2475e55619c6e09d44df555f8c52189c841881111a212c41e384530cad55563ca8bc10d8e1d841f886f9067a5474aaa85c7269a55162209531898211c29a6c7e713753da6ab392f326991f9e7f187828b8f20443ff82990af62a7c31485c703960dac00587e702ae064a7a7c9a31e9e096435183f10df219b47b48a2914461d4c39b895312b225444ad8b87122a4b044928b11121a347c7c8954917822352a6acbc11d2a1e529b3cf6b1d293da6a158f689f3f0efc7cf4f698cda1cdca6a829305124d9c7a782590d46254c4a8895b170e24545ae8b11121a54dc7b48023088e1b2422084c108e215ec0b489e52a5e1db455189c89ed30964a6a829326ce3d3c351866d13ca2544588879506662f044ac89252a92254c4ad890d17c22d745c383f1258254bc50289c91ed255942688e3d0a1227cc47980fd04ae3f92a6ad3671e9e096435183f10df219b439c8d0b12a625444ad86e30dca24545888be1121a54dc3ca953129aa5584aaf84470d92110426084710af615acaa28a470c52189c8418a86aa8b254458887950666254c48a895b121a2d745c38f912a8a1db4a9782df05ae558e4f982f11d29557e1f8866d2abd558633686a307e209647a793670e72254c48a95372ac2008c22386c908821304238857b0af205a44f2873912a22f844a98d0b0dca1b8c58887952a62256c4868b5d170e55143b6952f05be51044e455618cda1a8c1f882591e9e4d9ca6a873912a22f8468586e50dc62c443ca95312abf27947b4c95116221e541998953122a256c4868b5d170e4b047c895452a5e2724ab289f31d2a166c7b454d58e7225445f089531a161b943718b110f2a54c44ad890d16ba2e1c5058a0525825514a9753679e9e096435183f10df219b48ca895312b225444ad891516ba2494588890d2a6e55249b38a2914461d4caa592c117821e5419e8a7310222344a9a5367a32a2564492954912a6256c4868b1d05320d841f886f926ce1cb43a989df2a3a273c87a8e5708b60cf43c5952b0cc61b2422084c108e215ec3138477150d116e4a88b111eb225743fd87992a1e1b8c22d536786c21f648ca82990df2342caaf86d700461b2422084c126ce1c9c81ac2090d653d3e12c86a30cda1314aa9903505120a64149829d1e9e53542f985f90bea55b4ab04f4f93fe270c4c88f4f0fa62b4409d90fb0752091ca055561aac2301c3e984c50f221e5436b83332ade04e455d83a6aac31cdc500803512a213445bb81f516222f8471e879501fa20b2a6acce112a22c444f28753098a554c3c886d729aa275281ac6a3098a554c12c83f10cda40d42f985f90bea5584ab6956313b155be6ed94c2aacb2b44ab28a7caadb4e3c3a98a0b006a1f4c96b956b8dda09041a486370749558e39c8959124a55244a88be11622342c5e087950dae0ccca988a01006a1f4c1208637074a28d4aa28ad11389558637c89d90e7250acaafc36112a624544a88b110f2a55847c8955ea06b19b435184c52aa60964ab1956b145227fc3a9903529a9) (q (ReplayFast.packedGroup 6 0x96412280230d32059c2b985710172110c9648df3098e070ca5e93b883371c442e782590cda306c0cd88c50471066e0e5938f0d3205f437c866d143628a44fc916b0e6e254c4a889152a42066c49689cf08b2094c0ad86c510e2504e7718928833754b40cd423998361c4412c866d0e6e543c30f824503964e3c2e786990cda15544a98951122a220caa085730ae25164051803b017200d48f692c90386147ca09943710e24dd411c82df058e550c4ec42398472054c32d84e113b1504e19481f30332504aaa0d485291a0b7c2b9857128b200ec05c91ed006a08e4a1b815310e2147c9ba8ce5138245ac4e1550f8b9e543ca96c16700462b44a9682391be5543e2e7819b82ce09142b99459007202e401a92c903860a0c0cd941386b2087260dc1cb0e224e3c12c869902fa1be4336857b282624b44628c1a925b286c51489cf078a45ac39b8b2102b6254c4ac84d50fd23b8c58e91af117e24b43ff84f10d8a0114a8755398012100a60dc66d0aaa1cdc4a9895912a22494588857b290a091432182450af652143e9948d05be187c2e786990cda0e941d48333034a38045be8239286e0d7c9ef86d701da306c1f593890c7614748da88f326ea206c67284d11385190e099864325924e22a9ac2ad02760ea2a09c66d118a1554336825902fa1a64388938f0396187c12d94132883286c51489f9078a45ac39b917f1642254c4ac8731110624944228147029219943c784870dca0b3407d881aa827059c30f824503964e3c2e78555193a07cc0e194410af2110c01a80ed2a5a504c39b552d8fa604cc5a35413aa5a504c4f6552d92b224944a88b11236a254c58e8d330d825504aa18b7caa5727ac42c89fc8e23173c12c86990cda1c4435a86cb08b61cdc4a9891516ba548435a8d330af64152a90ca1b188e28a2680c0e10c9d1c4612c86990e2234042e7845b27b209140e28023017a535c8b08579061207b422187d9098e4c54925805102f65152891cdd1172d34062e785a315611c462e787111a02448c82a551d86660b72891c5cf2246071ca8e85cd08822f2aa8ec0e7016a15e4221924ba9ae492c01a51238b9e547489185ccaa3b02d407482daa9eb009489480e7050d49fe93f8024a247110435986eb0dda448c2bc526da4da0092680d22715611c460c185cf04b21a64336871129ea5344a7b85cf038a547455881c50af63402a8ed2d722c1340668081cb02fa286c5148a0b139e45ac1e29161051e1cdc0ad8b2105be254c4ac87311dc621d48d788bf1d0640bc3ff8c4f2a1f002422984029a031d4c6809160a9eb060ca7b93d922520094a7a8139168d53de2619520a9eb53dc0d081ab22554f66187824529e91c462e782590d3219b438893d929a3502c55853d98b9e07143598ab123da173c2bd863d0ada14547ec82db06660b7c39b895329a22d743c4876d27b2286c1e28a28a9ef55a489494f5004a502c05a82db042649a41ae54f5838a533e0b381f2a95344a4a7a5495817a535c5b482dd285718249d5c1c700694e5e3a9896f1c3e4e0619d952ca6ff21dc70f4eb98dc60f94331425984b2278a2e3cf910d86171a4bbc349299d235636095230b8f29bc8d442c99f2229bcaa54151922a220c7c8880d1522219c53980fb05920544163445ba572415212cc6a304b2225422d85ad0d8e3cf40c187830fce14043e380e5004a0c54a07445b8d46096444a86f90b8e235436587150e2e376c95c89770d462cf407b92b90d6a19b48ca8eb908b64db455e9536a32b26f48f989a49d7302d4a7b4b3da572537402f937e92ef14d432980df1f412356a15866d0df21a8c12c88950b8e060c59e845b12ee26dc4d888d501ee26949cb879506663ae246ac3f118e6254c4ac895112b62e1c68f92c1124a2c4448691b5178223540e594dd004925de37c86a304b2171c59e89769f3f002c0c94eb9912a4b5cab349778cda0fc439b866d12b22494aa489e513be254c48a8f91258225445888bc112b624345c38d1f11a9116e1f8845b12ee26dc4d889a71f3e2614a81936d1c6e52544d08953170e1b8c3728e1f16ba4b0419e954b1ba22a4a4bbc45b07e225dc9b68e37292a254c4a8895b0dc61b9448a8b5d1622243475c8a05137e282c6e88efb123e235275cc795067a29cc40888d113ca21d45ae891525823e44548953505f627243b6816101a609d24bbc45b07e2540c39b895312a224545ae8b1117821e54199952b2ad24b047c88977140a4d9c4f4497792ee27cc7cf898a88b71cbc3a989df136e282c8ca8959124a552422d89cf283a3ae222dc9b7141646544ae87fb12b6243414c825b2a56540c4ce8c9f024e37241b980d508b53e7e639829b193e254c4a8895b1a16165c2ca8b5d1622243437186e52a96235270ac57b25721db40e282df05a92cf60c194cb0d45171e35182590b8e2256364844109820f2c2d584708b8f09642e7866d0b8e1b2c95c94ef14ae3034a9b85008b8f50ac0c186a304b2173c2e3866d1c2a1cdc4db89b11f3e176c4d685230bc2177c4a9895912a22d749608925162246d4539802d112a2cf44d28f6b1522258c0e58024967b2c441b082bd167a1b5c1a187929f3f269c6398f4f92a625644a88b5d25822494588954b236a41ea70ac66d180e19b439b81830d4609642e785c70df219b42aa895312b224545ae89252a92) (ReplayFast.packedGroup 6 0x24b44ea4fdd83063bfc7ee8dda9257303449550f384b21a644eb492f84921f4c96b83a50c8e04e4ab7492d8ea60bdc98e492ba57255a4936802505a65374a5481828337066c4f14929878a24545ae8ad92a46247c8bd815b189e202461a8ee308761fa41ed880e8337035c12c869902fa1be433690f312524e3c4958a1b1452066c4fc89cf22d6076c129873702b624b44a9845911e6504c362492ba71e24ac443892f13da270c39b91d184a60bb44a9895116ba21d444192c11622339417787951f2a3a5443080d3019209cc0ad88f8925f4e3c44383c522d61cdc4a98951122a2c745ae92c11622311c3ca86c323a254b44de492b93d6283c4e0873712a625445ae92c116220bbc8bd94d492531a640be86f90cda24ac50d8a290336273c1e2916b02c6056c49684590d8a24a44978ee32a1d24ae34c86f90cda1d4c920873712a625644a8895b170e24544928b11121a46d45e0944113b21d4c588879517824b045ae8b1d122a0f148b58c4703b624ac8e8952f13915106a208a0ea4831d4c34c866d298e1cdc4a9895912a2249458891b517821e443ca89d70dae49044ec531d98760cf42ce802d019e4c72920c333122a4b045ae8b1d0ea60f148b58c4703b61ad449591d1137e092496b87d327120b541d284bd038e49028e8d17b02b6313c771887104c613b2879c0d704b21a6437c866d21e64e3c8e88a1b1452066c4fc888722d61cdc0ed895112b62c444868795066650c47ca948311ee291c77086c4a907531ca7f51d1a1e64e3c12d80d70cda520c44391d10e6e254c4ac895112b62e1c5ae92c1124a2c4448691b50f2a544451189ed26cf0bbc9b355118f2a4b045ae8915188e1b0c495952f2a5a27ca8e8d48321e64e3c06b82590cda531c8e880250182301c44387910f2a1b9419994ff2a2227b47ac89feaa231cdc4a989152582311c3618e952a21474660381cb271e221c3c887950dca0ccc8e895111eb227fc39b895316ba4b04a96ce950b360bc4a46551193da27a439b892b12a5474612291d0a90743cc9c7825b01ae096434c866d13d6520ca638c071eb21e544fe833329ff092415087d315a20e82a63c4c32aa5520e507873729d228544a9895112b62e1c91b88d516ba2c44486952ea3a30a8418c87d3074143ce12c86990df219b48e88a1b1452066c1e2916b0e6e076c4a98b1d21e61cb4555876308b23b4a879c66d04b21a648e88a1b14521cdc4ad890d12a22c440cd916b03b6035c37c88870f22531c3728a471dc21b14494892f1022203484190f2a3a3035c12c948323a22762a63c66d0e6e254c4a88915162254dc3ca94f72a2147463368753110e096c8b5873702a6254c4ac895112b62e1c48a8b5d25822494588890d2a6e311c8da87950d860ccc49595692a5e53dc502830723a1520e12c80d70d3219b439b8a0f0ea61be4336895312b225444ad8915124a2c444869537236a2f043ca83332ad253dca20d4e92abe28529ecc5950d8234ca975c3c511aa16447d586c327b22e5c4b78969122e34ac491888125d54f661e2897d12f6245c695892311064bae56c92eb09d1035e06b89e2a5d71d4c42284d5028e0524332878f090e4bac07d8f5aa4330f142ef85e111aa16447d593d90d8625bc48b8d2b24314f663a9891f22f6313c40886e51e9e24844bd91238cca080c3c94f4f878a245458e921898bf13c4274804718bd303636593d8972f1d4c2ef85e11ed64d9c62794c70f252a6618793f885df1b0c1778db68e2341e40bb419b981a548206bc19b0d92376c36587170e2a1ad4388938f0b9e096434c817d0cda035c95c94ef0ae2295e06c83d59dfe140206bc0c10b9e0f5406b873712a624545ae8a572a421da48e9946894af1cdc4a9891512a22c444ac892516ba448c7a78db70ed20bbca748a57188e288a52bc5df0bc216545cb40d7a816193c06b85728337066c0c18711271e173c12c869902fa1be43368a571532286c51489f922d61cdc4a98951122a54840ed912304b6094c0ad892d10e23b8c22c89290d89448e5148a1b22d61cdc4a989152a42076c4ac892511062c741e289f90df215548918a470bbe17847ad8e570ec63b4a7adc731108a051c0a486650f1e1b9416682c51016031c7ad51239452286c8b581db0df2155430f94f72882009422c80c11da5295e95c94ef0ae2110452b8500953319b439b871103364e3c2e7866d12a625644a88b5d124a2c44a7f9483224615ec54c51238eda34cc0ee9122a9ff066c2e794ff153315cc2b880b31531543e3b1880c9e9f254c5ae89eb13da27cca348fab1e9e1db2a7fc2590e224e3c0cd895316ba173c2bd876d05be53fc2208025034b039c0d293fea9ff15e401c93ac834b069414051c782a6471a7a7c6c112a62c744f589ed13e60f147a784f101a24b0aa41c1830b9e53dca0594ff0049516642c94832a560f144ff42398fa62d1a0cdc9e50b9e066c0c182391df9448e891876c8473173c388819b0472072c9c782590cda15eca2c873712a625644a88b5d124a2c44a4691239a661b04a5e85df0bc2448c1788b96a97b27cc67289c8a247448c4de54598af619b40b3873712a62d7464e8cbe8473008c2d18b4100724a520cdc7110b9e066c33682590d321cdc4a89227271e08e42b98571007647b4a1b88710a3e4ee69bd89d8983752443b64239a44e))) (q (q (ReplayFast.packedGroup 6 0x10f621e870b08e12fd612086ed0c6d1c2e385849c8383070416a492f8b5a3cf247bc6d3063e1e1240fcddb0dda38a212cd2d706920e920cdcbf512a503ee1508167035d024e129815b1e9e3184479407d93c603ec049825900fa066a3c0ca9f0ad63d6a03ec66d0d3201f436381830f022d943c1877b0a020b7c38e80e50e6e2544588953b0fce009418a892d1c0e1cbc3ad933b051e27a23c0c7610d321be43368f69103e1cb43ad89eb13da1cdc1e2916b12a61d8c59089150f02311a40fc6991ed219b403e86c7030631a4879873712a22c44363881f13da3d6475e89fe903f1b1c3f3873712a22c443c886d72126185c40f844325f21acc0f18782903f1cdc4a88b110f221b9436b8bc10f2a254c3b086f917fe131c0768a73103e23dc7ee892f28e209249d350938c0a18245ff4c698d3219b403e8c689ed319b403e873712a6254448a8b1d16222f847b4872d21264c443048fc52796071c54d9160a127424c7b489df0e5a19b43b086f91cae275c5558c4715b2164c7bd4f698d8e060c3ca83331ed243ce22084710e3a1dea849c6c70f8e531c7caca9b0f0901f62bd8a9f0b5a15ac39b895312a2256c58e8b11121a01f47adc315059b071416d419b81f6024c12c866d0d32066c7ad87610df254f439b895312b624544868f950e5a1d6c4ef8ab113d627b41e28c4722d63b841664f959eb63e5280fc26321893e5655886c70ae615c422084430fce02e44ec8bff898e1cdc4a88b110f2a1e4437286d71782256c4868953122a1d8437c8bff1f2a207c47b8fdd125e275a7eeca1513922bdc1e28fdc97ff27ac01a8c4722d608fc0ed93a717fd3d6e39b895b121a25445888953163a15ec0fd807d80fa1d6c4f58aab13d901f62d38a9f039615ec3b086f90f221e545e086e5184e51c45ff8f591f2a28144ff881f11ee01f25ffc9f313da27a477090f5212503ee07d89e28fd71d6c3c9897d12f6245c69589231106196c27884e90cca1cc426a8f5b028e1fac1358047107a2ffa7eec91511e6407c32d40fb812603ec12c4e1581464efa603c2e1051e0dc207dc5cf01f6066e3638183101503ee33686990d8e060c0cd866d0e6e25644928953163a24543b086990df254f426e80fb0e5a1e244ef8bdd143e0f148b58c471cae0b363b18f7a81f754f4336869901f60b3257bc9f304a6272226eca110bb62852166c73712a22c444ac89250b9e1b1c3b086f90ae20b344eb84410f26198c3328bdd0fce276410189c5145e45ac7e18163103e23dc26e40fbaa7a1a64336857b01f6275c2ed8a23078a45fa0cdc5cf0336202e2d68efc8337173c39b8953163a24543b086f903f6066c396875b13d627b41e2916b1556311c3b1878188b23dea0cdc5cf0e6e25644928953122a254458885050aaa066c4eb80fb059a1e4c33186650202080c4ec848310360f148b58c47028e076c5398f2f1dd62c82166c5cf0ae2110422184c70d8e1f9c2b980a30e6e275c0fd8953122a220c3b086f90dae1e3c24386e501720b342f0878122d6311c0ed880b0fe229cc7758823126201f23c0c573014627b44e18253277e1e043e489fe925f1cdc4a9891522d6311c0ed84dd9dd601f2166c9f3139200d49df823f274e281207dc73713ae173c0fd8959124a2544588857b01f61e4c33186650202080c24189d9078a45ac5908147209103ee54f82450af61b1c2aa878f090e1b9407d85e1153e072c2bd873712b2254c48a88bf12a21d8437c855510161fc45398823126201f44f682cd1386094c43884dd07760f6c32b83fd094e1b12166ca9f039616c42bd895d0ff62544588817d0df23f8c0b38c2704fe27fc14482a72aba55644c8407d8e6e25644a9891512b6243445f8b1d078a45ac6238b2109e21b147978019094e467c0ad840300fa012207dc73712a6220c4f98a2310360f148b580fb1642054c39882c7059a0b7c92a492b8fe222dc1d941fbaa7e0c54a10419b8b4e1f1c6ba40d7819e07ea049c9e30cda301c4958093271e035c879819b0cda1cdc4a9895b121a24bc4a989152a6e541c4f28bc112a62d743ca92c115ee4d9c4e94af793e647444e4492fa71e1e443ca82071782279495c81cb0af62d7496091032ac65232495c093271e035c0cd866d0e6e27944a98915178254dc49589bb23a2274a496c9bd1eb226fa495c5a32a0d024e3368c0713ca24bc49590f30336035c12c869902fa19b43a987910f2a1b5c199873712a625745c38b5d0ff638547ee924101261d4c3c8879506662d7470a820709be1be42aa8bc12582496c48f892c81271a641248af709f2154415692d7073e024c280492d8ea624b47b38811067a03f46b88a00925b2814147892ca4b70ccc4e280bd229a35c47ec844100c6496c01252418ea61e54199949495ef1b24220929308e21acc168871d15ed24ae0cd8259181a24ac95c8fc588824532497d0f30336035c12c866d298e24ac60386990b463f747e294c70cda490449787370e5a529a7e2c5a31f8924be4e785a30c3e1be43c8879517821b5c372833309f2148429c892f0e6e28d44ce8a0b12a625644a883e11ae20a5419e8875117e2f84a7d881507b201e486387e8a4831a642d18fdd298e19b43a987910f2a1b5c19984f90a721cdc4a9895d0ff624bc5ae87530f221e541038bc1258226ec48f861f09be05f437c8555284a) (ReplayFast.packedGroup 6 0x32144a98959122a24fc49287031d262ec40e991b910c922ae1f8866d0c3e22ac4e1853529963b9c21089bf28824ada455c737190a254c4ac8915127e249495e87030e02225c1e381d30a2f11dc7ce440f830623ec03e869d1156103c28b80230882504c9ab8bb28a2f19b403e869d0d3e05f447d933f083a060c455840f26ee145ca09864a8a2f192ca65873712a625644a88883124a2c443c182df1536496c28b86d9176251cc47189e913de4dd49c590db1d721cbc9b348e384a651e228bcf571395103e455818311f601f434e851726ee1104a9d8577081e108c96f451780fa1a7447d88ab083a145c325c7dd0ef5145e2f9852928ba15cca8b864b081e145a455c41d267e23ec03e869d07e21a7c0be866d0af616b42d88a9f0b4e072c455873712a625644a88b1d124a2c444718b310486398c36c8bb1112e2764a10892b0f221cb43ad89bd1892262a495c875163a120c4959177145e264c4f785e1008a0a547d18f011e2545de62585db132d238e2d3873712b224944ae87fb12a22c444a985ad0af61f746c7917724b61b645d8889711c6472aa3cd02f2a09472e495892c91c7238c51189ff1e8227b2471cb1d1896277c5008f4113dd22ae47d8a9f0396169c2d885ad0af6107499f807d0d3a1a7c336850511c62cc4121873712a6254458e8b111cc61b64a1088ab0f221cb43ad89bd131631244f648ab8e6e25644928bb10db2225c4a9895116222c741f8817d090624ac455815b13b2274c7d1952913bd22ae39b8959124a225c24186d91762254c4a88b11163a0fc464291630d720eac1f388b3116e22ac54883c9008e13ac3f2872d02ea1e4c08087f09257120c4e489bd0bc21d6c7d1892b26cd3a5e4de82951315398e4e58999144a0a546768045187e254c3968731163a21d477484f102a6434c0f98c57038a27d2471c66d00fa4cfc47d85ad0b4e1f746c791770db210743be9391286e0b7c4a888e3162235ea6c7c5b115361df25feca9f0ee6090c1d047f58eb646c474b441d93c651e403e869f0d3a23ec3fa8bfd055a003c99f866d1cc6108c29e841d0a621cdc4ac893f124a2ec40b78d8f0d6a472c59885b12a75472e336873712a225644928bb102de254c4ad890d17c2472c3c14d8f8db2363c64251cb855a0d8403a857b153e072c12181af1bfe276c4ec8b1d2396176c7998c870c52032c72f51cb945e27248b084d1236227ca731c07d0d3e1a7447d87f517fa472c1868b31063e398c2d88441030611c42078bb325be15da8e5d47900fa1a7c34e800f23961ad4a5351cba3961e0c47d51cba8f201f434f869d11f61fd45fe82ad001e4cfc33685b1153e1b3c121873712a6256448a89251762472c0b79215099606bc2478dff0d6551e603e89e0a3631d6c72c4bfd855a003c09d854322751fd64f188fb0fea543c5fe86b5153a01f434e869f0cda46c463986d9001e19b44ac893f124a1c0c5d894791b312ff603e94a90fba2ff43bd88faaa2307b40f481aea8f31b64336828928f21ce2a54d50f295201f434e950f0fea2ff447d866d0306504c54d87370db251e2a87c7f517fa4cfc47d807d0d3a19b450389cb051e1ce44a98951122a220c58895372a1e1f743bd8a83153a03942809176aa1f150c7ab877515062a7409b89f50c9a173ca3a4f57940e0b7ca098a9b13ea1d6c19c825328ea3d5c16347f597fa23ec03e87f50fba1dfa8bbca07139645dc17089f48feb2ff499f88fb00fa1fd43c194a98d6a01f434e85430d3e003ca53c66d28821cdaa43c05b1f41510636c866d12a6256448a893f124a1c0424f91cb8cda1b64a9b91ca8feb1d843368555140e272c147873912a6254448a8b1d11062c4471c80c10f061ad432c92bd02c651044fa875b06720b8467b947516fa1fd2a20c137003e030430f8555016a415407585f3007e016c5188a25078e167c6434bfda67e23ec03e869d0d3e19b42d68a9f28822ff416f831503d2529c144873912a22c44a439476a94f003c0d7917702de2c345d854878db245de50389cb144a27d414787370eb60ce4129895312a2257477488f316221fec0ad8f2f22ee301a5fec07d11f6169c3ee8bfca88301f447d85a70fba2a7c2d981ed1bb14cfe4f188fb267e0c7403e869f054219b4a2087830d6a465c6424de3816a378c936544185420c749fc8a9ea67f23ec03e933f0cda01f434e88fb0b4e510401087e70d6a46c41928053050951062d38a83030651043c154838a860a9c02c81371bc951062d391091fc61dd4a09c4bf2a754f2e3c193b100b22a0a99fc7dd25034a0488445178076145a952c0bd292a2da44bb426b8d6e164439b8d07267e254c3968b1d16ba13ac1358770908f4a9495c416596ba1dac8be88f305f220240a5884702c923ee47d89e6a1272d743b5876903b2166c81d9093189d4cde1f98a42a6234c9c879933726dd23ee98889e48b3f007447d859ea6cf1e4c4798203029e44d298ecb1128cd4c4603e9354a527037c0708280a4b7262c4c69487133149564c5898d10b22672920ca3107e628d28e8c7271dba1aca881c7c90f0a0ea409a8bb8a1e714f489c5093877e138447982570fc13f766278a911022234c08f954e9ed31f1c63f407d80fa279a75ec25702920b141658337015534060e3916098d3024c32d4c618e2e34045dc4bff92ee0b5a385c21305ad)) (q (ReplayFast.packedGroup 6 0x1e8c3d2860d1e2615a44504f13a79a00d277ac07d034e1ba40b583291dea539c3d187a50c1a505c01a4ef580fa3c4c91381a7065205ac87e81c3154e2cf69e09080834f01f40ccc6e9038a1acc2218ac11a36420209fc199027e376c365854d167a394a09fc1990cda060c09f8737034e153600f94dc834f060c03e81a7088216ac77a41a7804a541c60691cb0af6069c16f89e50623254c5ae947a834f059c65f413f8306066403e86e90d462254a6595030622007c0d387bd24d22b441238fb3027e12ec6a383a486232cf401241a78332060c3519503034b0aec4a4419980fa066438a81a50dd23fba0d2c66d00fa472c7ab86e903321c5496f873712a62d7448a86c91bb61ad418886990a9215340d2928f2a424c1416f805325be06843d185cf0c1a35c403181a702864dae05980ea834f0a9c0d3809ca51f286ca74952a834b06946ed4717854e02840d3c1a7050d153605a956920ae4ada188c66d00fa472c7ab86e903321c543648ddb0e2e1ad43518311251e1532982c7710ed61d5ca3452a38c524cfa2a6d2df0e6e4a8c008854d07a610ac54083eea51f472c2bd80e701d24a3c14052df8c0e1e8a951c05912a625445ae8be1016600f42b9806300da173c0d089e50a1638f49ba917113fd4a3e14491278e72254c5ae89e527e61da2188c6c90d96376c1888169224e53c41425289a7160092934c3510c1a1ea20ccc07d0332411e37487bd1fdf539c3de8ca1a08e1c3e6a387a4834328d45828a0110b227ba0ccc70f03423d5c03e86e91502328434c8053016615cc2bb803d0c1a181c3588035047e47443cf821d03323fbc0394ca19942014c6674ca1803e05a4351807d0cda0164869828501b61cdc2b9803d12a2173c0318be113b638f44ec470fa5be06840c1807d0e1e0094220953b0e3a4a22387c66d00fa472c7ab870f0e6e254c5ae92df03421ba49478a810d32059c12283eb0aa6506465090810c1a00d40e1821d03e605bc4e982df26d61d5c60d4ca1866649a401a941705be4a8c51189ff19422642951c73712a62d7458e92a327a22792951d36715564f8a947c6a307e2004403e86e9039619b48e58f570e6e254c96f81a103061be495183331c2e4e4415d928f12b225444ad8947113a1fdc4928be1007215cc30389db260a2762951c07d21021e946cd8e090e3a4b2a934c60d24d11c3e96f81a100fa472c38792a3004a0cb42208eed27614a8e0b38fee8e1f27640c181a10d46551401281cb25be19b403e8f5723961a8c39b895d0ff6256c486895117c2256449287f712a62d7458e891507e2096c37c90d3009e251c14489db09a24c144f2833327a24204643933f1e9a173c57a95231c7a1c3c9515305963a24345ae891513ca4f44982941313aa548c1df865510b2409c86589a4a827134499f89d515ea548c42c90271fba3ca44d252df834201f496f8021016a55a482b8355270d4b7e0d0807d279e303496f53cf83061ba401284412a764f3c38e87a4a5bf06840c186a32a8a00948ead129284106867ab807d23961ba40d092270f7a4754a0980e901c62d1c96f5413a44e4e2c2e651d5869a1ea42b58a7ca3971ebc94041a18af63d5c03e866d034228a44ff91cb0d461cdc4a98b5d10b247544f653939ab21e9495bd4e7272506867ab807d23961a8c0d091d5034a4ada9b3d52b14354ade913866d0e6e254c5ae8b1d0af61ba42e68441251642046cd856b13a6383c01e803f190e516451a51d5a3aa069607481a4a3ab489c37485cd08821acc0e3917706aa44cca7380348343068407380e92761068615392270dd2173422084670d6606847f7c04f23a906860d081a70e4e44cc8408d9b1fde152489d51cb9eae489c34c91cb256e4b7c913807d0b9a4d9c9c5c44125114ade34c922700fa05a495b936700420aeca7a53678e3a1a640089227030601f437485cd08821acc89990811b363824965c54d0855472e34c8f5723964b2a99fca0510b227ca965d22725964b7e0b493fea597489c1968169009e0a128e5c07d1eae1a64913816923964ade9ff92270dd217342608d59292d472e34c8f57244e05a403e86e927fe173422086b3038e44cc8bbd08525624202899c79f259615e2869c60700da54027abc07d1e271ba42fb87bb0f45398e05c82d306ad397e02d91c89cb7249449f86dd0cca07e43814e418d72313c86382711dc619542764bfb9cbe38f25d9c6dd0df6390453949558d72317a03ec07d13cd24ae17481d31a7923ee72d83e691c71cc474148ab950616cc28bca9d0efd107632c90d30cad01f603e89e2881f13443fa407d8cda01f434f869d07e223ec99f841d081e1ad40be8a83018222ac4718c730db2254c4ac8517122a24fc4928659257a1c0c6528bb102b6058c0fc880d2265238e495807d0d3a1a7c0be88fb267e107420786b515060304455866d17f62664676895312b225446428915124a2c445f0815b2a6e4af44718501040200e40729361146215cc7f985770e0a3ae430d86ad201a27d43ad89552719238e35a8c8515060304471492b80fa1a7434f817d11f64cfc20e840f0d6a2a0c06088ab07e219b430f892b18e6145e36c895312b2245449f89250cb24af4380889702c6113c28b492b8cda266414a873912a62454a9b8659257a532c471d0d3144922ae33689cb1e76261c45589c90e6e) (ReplayFast.packedGroup 6 0x424e24c929e870351144e2416593ca01f409f81650f4e1e8c10d866d0de600d41a8810d0ae615ec95b873682cb279403e83810f7e465409f869f02fa19b439b861f12a64fcc5ae89150aaa4a240b289e10d6e2dec95e917123a6115484989fe82cb2d7494489f513d229ec5ae891513ea48945bd876b02ca4af295bc95316ba4fcc944c7690eda489435b82e7140d49a635b89e0a4cf1054a8051ef85424faa8e5c0d1207546561c086418b46069a1c0c07d027e0e04320943e911302e42bc46f7a89219164ab89d28c83494c3ef441580e200d21c0c13f00fa110c1c0841508421b5454086410f7e489a320c07d0de618f601893bb0f55109e3ab8888884311bc2b84415827e0e04221807d0de600cc34e866d0d6643940e481e30f562a042bc83330af6489c320803b00721efc37b863d0c8a5404142841501321cdc4a98915163a2d7492a84272892255c91289bd1d2e1082213ca29146a312c4e7442193da27a4933841c8703110c03e86f300661a7434f8a810af2168c95c80390fbe090c3d58387070205ec140919503de06bc213842109fd46560c186b309fe37fc21381aea2ef1bc41a787a8a2670d54a6b51278eae53f2886ca9f0da6443287ecaa706a6398ca4f507d8f423e0610992bb0ad23cf27abc7af208d3c4e3ab85910eda25bc48b952312d2220469583c515b23eac27484f10d861cc426a82c7058a031477ac149151904fe09f89e282cb11540ec80d52076167427081649cc715aca624d47941e28447c089c098a327bc4f5937518812e1650f8bdd141d2cf601880330dde0d5c3d4471f8c0e4b7ca7390810de200d40ccc607022204340cc85788e2b139c32d470f85c20a3c129933a83335404a66413f80fa1ba40cc87151bb604fc03e92690e3e182c3874aed855a0e9a38fd2690f520d3ca0893a8827f01f40cc8715027e376c05a90570dd22a9c3d1413f8332376c060807d0dd21c5496f86c70d6a04fc336873712a62d743d185cf0e3e1a648ca84fb13c91c7e39b895312a2245443a8be10622282c4fc8a1b139e50f451a8c85257a0a3c12992bf09b2056c1e18a8c8623254c5ae84fb062227aa27dd3fd20f90c464a88be112a62d744de89e913de2cf453c41a7a74a3bf20ccc1a71e2601f437481a70f7a49a40cc8183224e0c445408efd0bee13ec01a9423084613e227dc07d0f7a1ba4351913304921c9a188c07d0f7a449c37492690b4616bc95c956f226612ec8f792691a8e1ea20d3c199062224bc0d3807d027e0664188871f296618342fb860b224e1ba40c18aed0d3200d40b58329170a13ec9444b8586521ba4a0b87a495db1a8c26387270f0308fc01a471f80fa411c188c199030604fc03e86e90f5e1c740d3832906221a8c576860b0c1a1e7ca59953b006a1c7c01280550a011c7e38f8781038650b2576c19903063bf403e87af15da27925b7c0ab170a08c2576c66d00fa04fc0cc87af0f76069c18886a302fa15ec95c8b6f1cc600c40e5873712a62d749b3895d0ff6256445f8915297a52043ab8c6f18a226f44f490d5051e0fac32a908106664c5c9988ee515da27ba731c6e9006a110c35985791cc64212628c7571ead2dbe0cc92b90af619b40d3813f00fa1cdc4a988750f5e0ca43c08153286a2dbc50589f918a2273a5b7cb5d27e65202188c07d0f5e04fc0d383290f7606640c186990622182c306816b296600d444a8781004a13ee059805509f603ac29e81428f03070c87e43118332060c77e807d0f5e04fc0d386990af619b418841a7833201f40d392b9293e41520ccc07d0dd23bd434c81990f021ef41248727224e2dbc899d0470c16131a893c02100464a225b7c6e90f7a17dc5b792530f513e562d38f3c8f0301f4374878103323bd434c8f95208e182c3068035047e1c9c8e884c703864e2a823c6e90f453e5603e86e90f0217dc3d1478183323bd434c813f00fa19b43d787bb0e6e254c4a88b8716ba21d45f0928f0f0242042e7860703420f648238f9528d24ff43ab93050d864f444e189ff14460a3c56e931b1ecd411ea528a289f2b520459ec72d18811e0603e879f0cda04fc77a869903321ebc3dd871f1f2a1c740c1953b0e6e254c5ae928f10ea24541948b3d0066084c1f58573286a02cc01d8025160e07cc0a9878128d23fbc56c8a289fdf2b744dd4f958e6e254c5ae86e90af6489c0b6928b0882110c2b6802501ce00f40888ba728aa01b43c0c9e528b2274a0ccc07d238601f437481990f5e3e543d4878111413e563d78f94833304fc03e86e903324e4a7cac353256d06663dd81991f2a411c9e780b51fde0b72823cdf905aa3fbe0e391769f2b1eec1a983550f3e4e1c6fc8d25817a34948b04ef580fa411c77a4f13a38601f277ac13f00fa3bd47898a9f11413c4e09f866d26da254c5ae8f1300fa1ba47f787a30bee3e527f7c66d00fa04fc78987bb26da254c5ae8f9593ca5244a408757276e3d5e4de91dd13d10c469b6895316ba38dc4f2912729021d941884f13827e3bd4351818300fa3c4c3d79561153e3e52789c13f1dea01f43748f57279e02d4789860b1fde01f4789860d0c161e7c9d582dc9eaf01f4374940b1bf23d5c9c94fef95821e927abc07d0dd23d5c22086b3226653927abc07d004a02d4789879f2acd3c4e03e908116ce2b0277ac07d0dd2069c77a87af29ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd437993a913c21adc66d93bb13de4c6c4f553bb93ae1adc62283c5155a2f7c4b891711401336e35b89ed13fe2e1466d9170a75349dc01a53a193c2493635b83f3145628749268a0ca72f11042d28570a5432e5c0a881650cda1a842a0937f203a1edc80487a30dae1bd41ab810729a619442bd849f13a61d5c4f086b725421da29bfc15126d120fe5238a3509a2293450d83c507c212b474d947f1a7617642ee88bb1172245456d8ad90cae2f740ed883e972f2e5c4f2506f9f56275a5cbcb9702a20594336906f0d364dfc4f689eb078a2c7a9bfc9e70eae0aa473a93451b3242bc4ea86b722e225bc48b8c4513ad4d165188a2f1422287c982c6b71f5549369d08c44a15f285ca0483c5249a4a226ccca23144a283c4ff84ad0d6e0f848b8896f12e2245c45e8923127e2dec200866918ea054c0028d98a0df274c3ab8151172e059433689e71cea27644f086b713aa0b9c8b88cd712de25cc4ba8917121a1fec7b6d52313b6245c32b83bf09a2229412b89a313be432c3f2822d21ea04947be83749ceb1ee43d393050f452e5e0a8935482bb1e1c92093a307e6523c50b93610f3905460b28bed13ce27940b28bed0d2a05447b6871502ba1a5c4e980f71342276c4d1898913aa277c2ed8f7893430aac4a447158a4a4db20aec9d302ca05447b68bed0d2e4d1407b415182ca1a540ae8b9317da4e3c34b866d0e2a26840a889ef134a27b49ba89eb13d226f49db83e1078a0b2414589191cba441c2cc939682a31a5c34a8151135227f46a38e751381054634b8b9727fa1f345f6866d078a2f9c268943702a222949a3854512de127c837948497cf26b450089c50516094c6534b979356270c4ff894105160ce49bf49a193a6059434b815d0d2a2e4c5f6938f0e2a19b44eb89db0f9a2fb49c789d929d624a44d188c387c235e44c490af117622e446189d5122a2c745888adb17c21fec4b382c918de409c28893a8925315145fc471582ca1a545c994c70d2e005433685550e2a27bc4d289ed26ea27ac1f08e5d134226f449488bb11d242bc286898b00c63a3409d8545013d26861528ad115511c560b286951726531c34b866d172e26844d48a0f1a8e2704489896910e6094c176816119ca1c5413949a1a86e2ef44ed81518d2e19b41f089d9078a134472e8be710e2054446d8b6d13412ef634a8697002a0ac45de4f4f8522329a0a8c4d1078a19b485788bb1172245458e8adb17c231bc32b8c8d17ba5524620859b0ece1e3c0a84be7930e2614129816110e2244c56c4b97854a2b444eb8b9713b52ef609d854522752e5ea7589d915530f14140827f007e054c5de492787c22f9a0aec1650d2a3d3c4938bed271e0572493c9ef13da27ac4f994692725057634a89d713be249c9e7869713be19b40ae88e92775057634b89df1ed60bbc3368915155231bc9e0815c924f277c3368921124e249448a8b5d121a25fc6379491172d4f3e4b788eb279e276a9ddc97b27762c149e7c5db29d94eee7b582ef1a661b049dd415d82ba26b29e0d3bb12fa23ac9d485e129da276a9ddd03113464ea6aa493a927570f7c5494aa9963a2764a488aa89e9f05945f686970d2a19b47a7936d0e8e14cc19680f713d651a44f489bd276e262ca428fc112dd0cb69d591ed0af215c406e9227065a05a413f536da6da14627a7c16517da4e3c34b86950cda0d849dd80f7134a27b44f99469137a4edc4f585c78b8e23541e292191e9e2b6448c8887120e24844bd89170e6218a4aa487951a3e3c3c0798e20a7770a949d591ed0af215c4913816900720a0a9d5c51f278e4f942b98037088217340748280a753198c3718a92972f3dac1778b971efd4e960938084a727176c3ce52cb963a4b2c646538b92de36da7b6c5a3168214dc7b652cba59613b25c9c52b17264db628a91ed27c94c6e1e28bdea60b1bcc9294c019802321a96fc5ad1ae94b2e069859ea1a7130c5684e799ff213aa0b2c16513c5335e11286dd19ad33864fa89a5191e27a2603ca43144a281c4e58081133106b614d898682cb04fc34f816500fa06b4570c5a70f6235d20d6c1ad00fa1bcca1d483b95c202aa3afc9d9137631244c441ad82ca01f40d682c38f6639e20dfc4552a1906b603e816525be04fc34e81ad00fa059409f869d19c206fc96f9437286a0b0c4ec8c8113b50b0e86989d2837f01f40b292df027e1a740be81bf035b0b0c0d6857108821aa43f341ada50201f454f85b10ee61ddc0b381830ebe00c426583ef050a09fc02781ad25951d7e0b387ab282e0d5a161d2812a02366c914803b0ae615e43548a9f0eee059ca0b41bf80fa059496f866d12a621d4a1a85550f0e1d843af895d0ff6220c48a87a30f560ccc0df835701da49c42bd8a9f0ee61ddc4ea895310ea4c140a989bb12ba1fec0e5895311061cbc60382e1043e0dcc20481f3019606ec16180ab107620f441087ef0e5a468c5119559009506fe19981f5263615cc05189d5260a26ec831872f180e0b841b984090586032c0a481bf10ce217c406886904621ae432b83c713b14c6e54f87730eee505c0a989d5260b314c4dd50d39b360ccc4ef89d91376275439990d313111d7e43a8b1d122a1cbc39689f313da26f44f4875f051e395c95f8e830fdd4b7e2d681a6a56f07c4142529f80624eea93bc7bf22014656a0592770ae1) (ReplayFast.packedGroup 6 0x28140228cf7154234625efc01317be27ac4e09471131e1ccc4fe4bdf8db21be41e2914b0d6a1df4a88816f176224844928b1d12fe13c4a39804524b52e1636c8cd9170a3f346cb8bdf1e661aec35c83c5095a47844f7875b19ee25f44bd891718d1365e4e28d9713812f7e5ef8b849f9b28549508a2e97bf3ccc1e2914b17be28ba799c9eb142213742074b85941e287c511913d1709338637c920124fa48f407b93bd13de4dd44d293b713e627a436c85db045a343c1f183e51e66425416f87830d6a33847e68cb8a12b08b414585db0db24dcc2c9858f21294dce116828b0bb61b64a4e90f9078e42569b98901173a1aec84a53738e5e09543c887e912fa202435d8f349e670a2c2ed857b153e52747ff90f903960f1c40488031056002c0c9885316222f8486d80671e65480637c93e09ed328c49b0935d25fd3c3e07b923d13da26944f593b713160f14787873112313a7e128815102ca3a7c34a89f5149e272c4d993790eb6094c438891310e632e44a086b51846281a74fc15102ca1a843e08e9f1ed2169c630877a9d3f05940a886a10f82094474f90af8af63cf277cc3c512313a7e9de80f713de27b44f5939313e509460a881650cda094434d8e9f1d173a2c940927d0f8632a64f386d91df227bc4f58ca913e53be636c8d7b12fa248c5c289d7117a0f1477c4e9f82ca0aa434d81511a5a16c454f8fe327f13a2e58f89e09b2f176c74d4d95aa761f9a66cc6d913fa28045028ca9a27a2f7262ac1ef04fd09460b28151163e0944940927d0f8627845cbc9d313be27544d18b9713ce276c36c85db19b12e5e4ed866d0d761ae44f389d90db235e467b85db09a232a4687898102e20f8c48690f515192c7e3e0933d153e461a320ce9f12e90a4614889888c7f3d245ee415182ca18fc58f8525159a0544564937329b505460b2863f172e054462a869b0c824e1262ac1650c7e1c5458fc9e502a22e5c0b28b1f0d3618fc32093850a76278435b943713a61d5c62a89bb09f64ff44b789172a6e32e427f89a7007e48ac57d4c55a86e0594694828913760bb448089a2963f27946ca81650c7e2c7c0a886a1172e31544ed481782b6205a62ac9d30eae50dc35b86410cda315427d896f12e2248c4528e5b09b2365c5ee89d69b2f25bc48b8b7b0cda25a444086d70f461eac3a183331b2e449c0ad81631d153156320866d0f72473415787a70f46004c1a886d7034e437c2bd92b912ae090c4b783a912463154a884d9792de245c5bd815312e224fc49188bd0d6e27244e084ad18ea0f84200821f0cd200146cb4d9582a2278258fc1650c7e05449bf8a4d1436295451a83e1112e248489e8915148e54dc8dd463f972e05440b2863f163e2b2434d95010a5e145456587b70f7227946a3c9bb13a642bc35b84fb12de245c6a34ac99592059258fcb9702a22c7c4f2816513a650dc4f089d90d6e1a6c3ab89db09a221c448989bb1a8f32e44d14b1f8c7e05940a8866d0aaa2c7c5268a29143628d441f861f0f6e322c9504b1f8c7e05945cb81510cda50fc6ca86b71a8e27bc4f689eb078a2c7c9008bde9a8f351c4ec4d95946228949e08d9524031b5c900543f8c7e50f673a816498f331e46224d378eae134491888a51a6e2702a11c75713862e14176892116ba1dbaa09d23313d54f064fa8a3126f2285c4e5875717ba094c7a450af93ea26cca0489cb140e058414588429b332894a4c89ec980f4d146038d950d6e351c4f98fab13d5351e35b84fb0eae25bc4b48917188a351a6cac9f50eae42ba603cd9913d918fe0b293c10d3618fc5cb81510cda15546968c070c3e508ca1b866d13c21a4e4bc83f30d6e28ac50e8f2b078a1a4a696c5730ae247b49e34c079a5a504ca74940912f2057451591bd14912e4ea358a4e8c7f15ec5cb815102ca19b42aa93c10d36301c30f8b931b2a0abc9e08c07281615543368151172e15ec0b2869b0c3e2e4c6ca82430fa21d342a2863f00260ea41d39511042f085c0bd4d959b2a4e84a1dca4d0db229529d0d3a1270536566ca9383290a25a45888d7b249a293a6caca4d1452286c9508a34980f059434d857b172e054433692271a5a50649b687470e8214cc6ca8ce923da147c0318c07285b27e45148a55148e267450589cf28621cca603d383290a25bc418924d180d33a69f2851f07d612646744d95a6da14cc6ca844323da1184998802521be00d4074823d075136569b6853327ca15e428f80dd1b2a0fac19793df0745508e5268a291436295451a86d92541506623786d49a5b34b4a09c83f145134b64bc815d149e28ac50e8d2d146d4f060a88b9713ce51ac1f989e4972f4f045cb81650d3650cc0b282a92a0e015ca5b92b8a8230a9469453c1972e054435093c103060f2c9f5c6d527c707c49e7c1ef197d4f060a881650d4214ec98dc05709fd46ee2d1853709f12f3e5e78662972f27945cb91bb02ca4c6c34d8ac9a6da1d040ccc7a70f4606649068ac8a63705940a886a10a5e540428a8acb0e86499e01b8946a3770594933869b02a22e5c3368b9313c20fcc8dd92cb94560f1450e526782a22e5c128c6a102ca14bc28a83e92a024f949338179006e1abc35894bf06b2087412881e703d20a125cbcb9713c94a8626883c517ba2f7c49086bb0d724b2a5cbcb9702ca054433692a10d364dfc3db87a30dae)) (q (ReplayFast.packedGroup 6 0x1d5c40b4cd793b216444e989d9180f1d5c4ea928913c20b9c4b7897112e625d435b866f122e24343fd8e5b1ed913964ef89d313b23c4c06c875709ca32b440bc9e1237a275a272cf1313b216443ab928912de34ac48b83af09ca1cc4275803f0506054c5bd89e089cb3c4c4ec85910eae4a244b7937b11490ebe78983af102e276414484e513e6290c57b89c9132e1adc91148179e260ebc1598d4689cb0a244dd94370b2213944f4904f13151396a1b93fd0eae33944f0896f0d6e19bc4528afb09ca450a1d7cc0701b23c4c656936d0a660ebc4ef8591102e25bca2493052a55205e2c889171a56487c7889097133231144c743af980e1414789855513da27fc4e18a250eae1adc3378a7b04a625bc48b88a516f6195c1d78816980f277c78980d9180e1cbc3ab89ed244a27a44de8fab209e27ac6d0898a980f3c4c06c8c070b2252044b9890d12de248c4758d2b122e3c3c3988cd713ea26f45bd826309d5335e398859127fa094c12b89cb137e487c4e2874f0cde151c8458cd715ea261c1df81270fca18a42ee8a72980f27b450f89ff138628946cc93fd0cde29ec1298cd7180e25bc4b989751b42245c43b88a5121a1fec4c88b7b09b20a346fd8c57024e058c0ad87e510da38747be862c9e1f1644a40896f114a13444e293451b423c3a789cbed02a138164ea8885131133a62978035021a0444a6685789953291c99b8a4883af295451a9363081d05464f2936902a2075c592cd2d0ae614bc577c03b0a3105460a886f913be279474c8ca8959313447ac883ba36225ea0a8c0d90f9e054441d8289055e0ac44ef943715de1d24564852f295e16445ef4aef959227942c88b249033134440c8aad078a19cc5ee93470cae1b5c924483b81b22bba0ebc1d713bd0946159874e83af274c06c81d70e9e0a2412887cf0af6155467480f71f9a3ccc159883b13a133a684a80d903ae1d3c91382510f9e4a9c88e936d18563f9c23385cd065b039c86e41d7a12a489c12887cf254e15ec3a2852f0a66075c4f689f913d63eac35a832d1ed226f2196c281006e533467441d7a12a14cc29782510f9e15ec2aa81d71ed23c4c07b89c113a2273c4df817d0ce64bac91b41d793ce279412887cf244e4a9c84a87450a5e35e49c781d70af60cb40be8e0505ce21644b789691a56220455c82c7014615e48f6851f006e437255cc73115720a02702c25b0aaa27f433992eb1c0a25f448b919715b10cb612887cf0e8a14bc19641d7a12a14cc29782510e8a1f3c2bd86f9145228ac4ff8991141e0b9c42c92370672522c19681270ce625bc4ba84870bc21b940be89170ff620441ba88690462075c0e98658a3c33f9428450958df209443e7857b195332a44e94fef84a6413a799c2890aaa3f3479989fb13f227a49c7948105ee25bc6958877212e262c1599437245a09b2799cfcd051203dc1598f329f9b27b456482b31e253da67b489ed13f627e44f4898b271e52045dacbb5212d3da67898f6914aa282ca1892049ed3094c4bc948112de34ac788904f131e19cc4cf9219246d3c464fe8f1113193c3ea40896f114a13448fa8a0099631e7450d425181b209442bd86f90e9632c46a887490a6615544e989df05123c3c1548f131e67279c41dd38f1af220ec4ce8a0b0e66273a41dcd79286e52149fe896f12d221dc588888120621e4c16282c713763fbc37281cd1e0220ea789ca29145626444ff89c3290a41fc7a04f0f93b2279c4f28d79183e27541738f1313ad32c64e989df1953279c65489e513b627549238e2c995328a45158a1f13fe176c91b4ca793ce275c9c989da98c311bc630425181b2094412482af194e03a407183a8994f376c2e68c6188ce1caa611c2ed194d2f7e60f8f0e964b50dc56480f726ea26f49db8b2513152b2607b89ec84a30544a0741658072025a0a8caf101b305940a882511cce16b43a084fd0ae613e406c8a8303051a964f78a1f145e2804399899284a305940a882510f5a308c56485a718fe435c0f88bdf064e036c3524ac982a205941288d390f5a1e9c10d86d70ec219b42aa8c610d361a5c5648ca906ae0434352857b196227647e6937b13b634ec4eb4cb19462285c51283c517ba32c46464d3b87c212b469d4e9f9386271491889c098c3308c0a8816504a234e43d687a704360ccc63086a1195250dc1ab810d13c21a942d98dd905be3a7c4dd854713a627544b38d97135626c439989849d3f05440b2825119521eb43d38d3904360d5c0868e9f0d4b1eb469c877b0d4a15d274fc16502a209443d6874d0512308c6308ca90f4e0ccc2d98dd905be26ec4f0943713aa268c6cbc22d02c22e7268cc747085533669be8a24995350f41284c6182a23d5c1284c2384a205440b28bfd8f5a4a025cbca8512721c1a128c16502a209445cb87c30b4e31fc3bd8c6103e22f7c6b1832701b603842ba864f0886534c2644bdf98fe169c5988ac50ae12e5e128815102ca2e5c654869b0d2e34b49b6857b153e1d1c3a0853300262ff45ef89e097fb2a7c2d88c231662090c0f78bfd035e0ea49ef8107174d32a6128940e972f09440a881650cda2e5c34d8697286e31a493e8ca898d327d45278a250eb63da25cbc15102ca3a7c93e8b9697bf2f7c4e88a1d14562834524899f078a12b4022812717492f7e36c89d917be27cc50a89c9132e) (ReplayFast.packedGroup 6 0x2a9274fc1f11fbd23de3e488f69d171ef48bb4ae18bee2b82738c5ad09f137063c3938e9af707c488a4d679522313c53981750fc134b612985910eae3d446724ce9855a47ea670c7070c460dda5d5c337023e414a5c9c11f0c464782592c5dd124f047c31441758dba05d433248178dba41dc33247eb8db629ca0d1c33b0dca1e620c2cc3b16be303a04acf512901023e06c80951b8249f44938817011e4a040d1936d0a661d14696857b0eee2c944ef818513da27a44c589eb024e0f1425687ea830b0254674927d01b23704493808f102e068c9b68d2d153e2c944ef857b1e2e14cc9f38b931a5a15ec0c247eba3c62e920c2c6d91af62604486897f127e25f449188bd122e072c2aa866f1e1e225c1e284ad15b232ac1ef84030e0e17840c287ea9727288c4ff899129721b64093862f175633da592cdc113c1068e29785190e9e4f9488e9215065610ca047c0d9012a3704493881724fa023c9b685331e2e3ccc0d189ed13e627a44c589bd13d612b40938045078a2e942bd8b24908b1b648a586bb095a19bc3ad8793012625fc4c089bf130e24fc48681270e0e18bc3168f6f044a3bac93940938db2452c35c86bb0cde1d6c3c9897d12f6245c0498ad8835351c450a89fd13821ccc4c741a39b82025493e80d9124e33a440b808f26da14cc78b8f331a5a03dc2bd8a9f02fa072ca1b875b0db219bc6bd897d1306245c6958923114a1fec5d889d903460f1456c8657028e1ae462f8844834728544fe89c11e82263a047c92724fa14bc28c874f0e924f9490a832b1e16023c15a803b0352068c2b98a9f0eee1dcc35881f2924f1f0c7d748179b82025493e8ce91e2e205c2aa8761172649f44938c6993ae19e4745492793ea1d6c4934b93970a31a44e5481781b2205c78d809507e23c5c674927d1b822e4c4e98375a7ce27644ed86d91af6260c3fd8981121a25f44bf8ea313aa277c47584d10eb6176c87b85930a120f8c4c4812722ea19bc45282571fca1fa41128e5b101207741ba4b93948627d451293791462281c4cc93610eb6049c7ac897d130234ac47588a5121a395c28482570c5a359c1f187e522b1205e1f88ce9012a370406c88171e262e4c3378ce0902f3c5c674809524fa370440b440f8eb6094c74f8a051402176c2074817a86e274c3ad93e7102e39c49c64f3399b227d278dc2ab1b413c5e67489e69e270acc6d04927948627d49bc8a31140e285c19c89269e230f5c84d4f0f912e0f5c28a852f13ad3a8e6bd8981121a277c2ed86291312049c4ea4b858cde2e12634c9f504a631a269dca2b1a76293a74fc33919ee39c673886a499b3281c19c8cd89d3b28dc4cf89d1141a29241158a4e9a7728dc5248f2b1a7628726e0c09501b210963e08f3d0b4e34e421285470e9110963e08f3d0d8e1df454f8b1f0b4e34e40f487230dda1cac0f68c270e961d2415a842502f606ca69cc5b10b662a7c5dc877d03d234de3958deb098d33a604a87ad1a721e9c10d927d28011a9635289c499b7216483f8f8e98f31e8c3d394e70de233a2320c9d30c8213ea5adcb5b145530b6616867f0cf226ca616ca170cf626a25adca0d13a229544fd8a491fde267a58cc5472485230e2a2889b85661d42115c2e104a613440938045051a1ccc4098f1b066e0cd4439887b10ea2f84486889b1ace0de4539822b1dd520fe159874a902f288c50f89ff1456270c4c883391e823a8c5d744b988620fbc24c863c892b03ac0838142812b02544f2415189a220fa04ac151012a230c24a81510a56206224ac151102e1f4404a80d9092a27b4912938313de1e8c25c86d728251a4e3e885451d3912560a888170fa2025406c8b19244212543a882a5286e2784349901d0f460d3c1c2848f2751125691087570fa2187c06c89e107e61adc4f3901d0f460d3c36b93a9092a15c42bd8b53286e3a7ca118d3705da31e46164b1982a2205c3e8809501b215043a882a5055e2c6425cc7d10a821d4480e9277069e0e1425c8034902f205c04a815101b22d6c912938313de1edc3d186d7246627ac2a08c1727052d6e5ad809502a2336c3db93a099b72d6c40b809513c20fcc33789e70f461b5c9dd4c23a6f20fcc7954c178f6e1d225adc1510a82025440c88c38f6e4da240cc0d90e91205e04a815101b227b451293a313fe1d5c33786b714560b9c3db87a30ed61b5c4b7897119b6245c491893f0a82195c3318701076e0f5c24f8428812b054406c87cd102e0a244ec8095246a0a9415782b116b650dc40c9375137a26944c58b2713d5206640c8a11138a308c4d648198eae335a04ac1510f9a036404a852b0e9102564e98151102e37044ed875713b21f3406c84d111860aaca1b88f3124220643e684c5182e192404a941b1fcd230e26887570f9a036469a88c30f9a1314328864901c6502c09e8031248a1b2c3954dc182a2205c4ec80d913b61f342a087570a8a13445f688c393ce335ca1b82a913ae268c60f88c29b333d3c4d64b6d808a0bb4129875709a221c446d896910e62db48e9865504e5351e12481b9256a05b41d481ef1b81335e26888f31242206640c89d6907f3d2440c481782a203643e6874a875f074478b82c682a3054473a83af13c91396526866f0a66151c41f43af93be3c4c1d784e50552276488e80d919ae484c90b8f0b102e27ac9128faa902f))) (q (q (ReplayFast.packedGroup 6 0x332c655440f93be2784a4887fd13ad025604a93d1180d02564ed875709a202545c0854713aa277ca48898910b2049c7ba4095812a27221e0c08f0b9e0f042078b1f13a227143ad892d09a21322207c5cf13ca27544f39491246d0f06047860b0c1a1ed41e0803520fa103a1e0c08f0c1a182c3da83c113ca277c37487a506ae083410991d10d6a41ba1e0c7b523b61a543a582890dd21e941998357041a1c8c35a89e507821a4e3ab9171269e1da21e0c9750ff638144ef40958b2250dc04a43b982a2278a1d7c6f10f5e3e020ebc697113505468ac81d70bee17d42fc85cf02a227bc9ba89fb006a0ee493e89ed13de096c6e083af13d60f84a1b92fe875f37049ba83af13ea1b643c8897d1a9e22921dcc1f513f627b412d855513d20ee42d387c30ef61dfc0f88327018203841e089eb294a23b449286c713ea1b645de43c18d6a1f0c4fd85410d26194c4fa849f0db219bc380893d1272245c4918b110cae43e475c90db1e7d0ee64f481f513f237043cb89eb07c2529497f8e5d11d223ac12a8b1d12fa0f043ca833d0fe229cc46687e508760ee440747979b82096c3cb89f50f371b643c884c9899225f23cbc9e913f2370412d8c0b0d6a380c4b784c9a86e22920a8d15903ae17dc2fa85cf02a249f43e185a70ef61dfc0f882df04a6096c6b1832701c203945b689d90f36132432985450f2e1fd43ad8a1d1e0e2b223cbc253146e280451889930db2204c5ac87968f371f0c4ec82530a82351c3cd8f2b09a24de450086d90f2e38444be8b1910ee204c4c94d478d6a1d6c50690ad1372308e34d87488f37094c479897b13ce4f9c4f086d90f352ef633c8bdc96db1f0c7ca46938a823f6a0a8d15903ae05444f243af8d261a545b641518bf217d42fb85cf13b205441d747f584a6134446e83e126ba1fd450e43af8eae094c611887111e625a44bd8ce522f6474c48f85990d6e53545274151875e2764349815096db150426290c3002244da349cbbd0d250546176825302a21a5c34a8b6d132626b47a78a1096db1d5c12984d111ba2db41f0898e82a30bb4129825b02a200d44c98d471422004c3528d989a8f150460590c320961ad46ae89ac82a31d5c3e8825309a2054443888f312d225ec672917b23a6247c2bd85990d6a351ca6a8a1c9a8f1f442a084c521f645dc82546a5855e351c86143af84a6187c2aa83af0d4a28dc5008a350eb648dc19c82e10b32166c7ac897d12f621dc4528b5d1106135427181d1058a3bd41394d5d85122402564ca0d1026267a352c4d104a6096c5648757114e21c447988d912d225eca5284fb006a1ad46ae8c0b0d4a279a605c7cd0d2a13146054d5d93fa3d6450e4cd9847e461a1d7c25313fe28ac51482e10eb648dc19c92391eb211644bd8b5d11060eba1c0c7cf055e09246f6861b022a36f2115c7291aba1c8a0ebd1590b9e096c1158cd91d3a075c4f78a3714621d6c36c879112f62d741c0927d1469075e0eb89d2998b4e0c4fc41d793b23a7466c85cf24fa13440eb8cc514861fd452441d7a876075a74ec60d0c161ee401a8da7869e482266cccd913a5365e15885472095336661389d913b6277c4f28cc589a234b25c2c60b0c1a00d4212c34f081f1ed437887a48457274c8ac842513b246f42e7825b0aaa08ac07b840f107633145188b85146d331626886a51492293c74d8a1c9077151c007869b1c46186c08981091b4d1a9641d9474881f096c74e8cd90db2103a115d159084a27648de85cf0c16183411589db13aa27943d689e10d4a094c01a89a323c2365a352cdad13be3a6c4eb422ba2b246f4306860b084a276466287ad04b608ac352803523c30ccc904422b93aa08ac4f05075851a2622115c9890456277a662ca47141628d4526822b133910964e9915913b246f42e7825b198a03dc34b84251593282c51a8ac914a933168ac91bd13b233148ed907497cf28441708be6a0eb173c8de89d90c1618343da9075146a00d450d86f1078a19cca5287a511d20834109891519664742662c7b50c1a182c6629075806a1bc47c0cf8120e93c1e4398be1294933161298a471416267401a82e11e0e1bc4662483f8f821a5c41f51db8d2a151c69a51bd93a627644ed84d11a5a277a8dac4690995465e3168ccb22e1461e34b8722a2ef0e6c39541318a8604c43265159811e278a89fc0470b2613aa3fac6d90fe9445672b90f915223bac888c04709d543e635d81630cb1433e26991109b2f0b846cb50cb8cea432a84dc2bd2619320e1458c82929b0a644a650998eb244fa1c8c7c3072118e631c8daea12f19cc5ee5095854e4cba74fcd7b1d3d41463e3933d1ad2461a827c675219d390635d8e40801b0a340064d978516365a7f7c7532701351e3e98d469bc7378c0124fe7817a492a759c4d11d653c1e1468f069fbf007ca68494d8d0a25327e6c5ed20a10bae3c382ea872314dc1c84e5d87ca397269cc5a71a71396e3378e5a8ef30d24a5646398ef24bf231bc6390c6d3ebe33891b49f1f164c87c4f7d8cfe42620aac25b02a92fd631c8bf49edb1ebc59e4f698cea55226cfc0231b3d2d3e3ac8b4e9ea31a0c9324f498afa48ba799c60725393c6e12991da9c5b0af47164f178a72521a72fc5af1cbd207e00f881e9e27180c93b40fb848603ea787d49f15613a8e12993ae97a71d5c5e94aa5822a) (ReplayFast.packedGroup 6 0x34ac33a8baf17c62b6c55687f7120e347c46a8f4d18570f8c8274bfd8f9e1a5c157874a97434bec31c4ab9801a1cd404a927d1aba2ae40064aa19542321a30bcd2b1895003600689da833f1ed46ad415d9b0a35f2006c735012a0574564800d0e6a025425b861702ba1cd404a800d163e067c5fe92c9096e173c05e835d006a4e1c7ec82d7091a15ec6bd824b05be1c9c39289d90d2a1d0c6588947007e279c643875317412ff625b8de1022a38fc16f8d1b007e3f6a25bc0bd1a4a1b542bc419f801a057439a8095181a02f40cf8617038e15e4220926c833f1cd404a800d02ba2c7c05e82a90d2e2ff4964835d006a4e1cab494d705ae15ec6158d7b096e173c70482df0e4a27640cf8283007e3e520cfc27d033e00f4216806309a238f44748cb1081e1d4c3ce8a1c97fb1cd404a800d02ba2c7c05e82a90d2e1d3c606803117ee34ec5fe854b26ca06d4895803f0982107c16f86c91f9e54ea7edcfcf22992f8e2688be29f9f15ec4ec8f95990e34ac4b789e513ce1d4c3b64d3b817a00c45fb8bfd04fa45846f08f9497fb02f401e8e0f1fcd2fde027806b0079139616f8cd483db2834093899e82bb05740068735012a2ff46ae415d8e6a02540068de319521f6c44d80bd02ba2fdc4f281ed0b22139469d8d2505ae185c6f0835c9a7702f48948279088200f4707857889cb0a0c895803f0882321c2bc88db0b9e2c44a7989e683db54cc0b481ed22c1057644d8ca905521e5c3a6854b09ca16440ae8d3a9bc70c4ca108a9f178a1b346f146d5888244a2231c6d52832118a7cac0bd20aa535c2bc82cf088249fa7c0c67920cd3276305860d19392db663d8b6c9e9f12b47a74d399a72442a7a7cf310e0d3cfe1f186629cf3176c4f34d4387c2350a638cd2b0ebd301e1aa87a696db42146038034801b00344dd4b198cde176c2688d0f07c6245c695892321f23e6489f8f251519003600689d491af164c467c1230c511886484893d0e0e08941b585e10bbe29cca8f8f3086d725f449e890906d618b2006c00d13b50dae3cc836b0e0d00364ef8b1913b239e45b68735012a003431085db0db23e3c74d88cf1779188663883f10c41233e4d1828b045a3cfa310c761057a15544dc828b045a3cfc44e8909127a233c2ec85dd1e9e1b7453988d70c421ae435d86fb1dd6141e2838a908c4308b4145866f09a232e4698891312361884311887116560de41308c869e9f08b4145866f1d3a1c1c35a862306f20b7c3c19421153d233e145822d1e7e24240b084d10cde3e3c46786dd0db63d3c65c8f9921f21bec54894b10c593d3e489891d17c2217428486610319233e7c7828b045a3cfc49e816109a219bc74e8e930e0e343c35d84a507c62a446278801119e3d3c42a88e912423ca40c98e3d14e601940054f4f90921f8279fc16109a219bc48b8d2b10ae21dc7cc90c9222a064c022919c801b276458c8e79001a3d3c79f8c7189a219bc50e8e9b1e8a17642ee88bb1172245458e8adb222a31c48c590969e9f22f44eb8f4587c233e2006c9d9163239e400689e71e7f176c36c8f8f17793c1e48a8b1d222900361f88c0b02fa00344c44b199632278277ac6d91d3a1ae433789171246196c44b8f25075622a61e487e111513a767e78cb89cf32db439a80951b571eb4455c8ab1b1d0036695883110ee00326ccc2250e05363e6c7877a96db2c6439a809516da273c4e583f31aba27425b6cb190e6a025415e8d9916da1fd452a4da198d200d26cccb190e6a02546aec2d31a8f2b046038c9d806a31ee05e905698d318348994c0b8a8e094634d8250980f1834a6b42d38c16421422186f314fe15e4913941905a61aca5dec4d10cde343c1f28909127a25f487b81a321b62e4e4088f45189d2db66548b9327460fcc5b69240972732a45158f2b141a293c2c882f70d6e19bc3b8896f122e34aca148e7916f52c6639a809516322e163e0910d22152db62c8875316da491c5d78f4d01fa428c4844b6d89a21d4c5b68e5d248e2ebc63d820711252c664dd89e513b6276458c89e713be27545b6c5db0b2213443a98c3b12de25a44b988eb196a2c4448681a30c4e2e4c3144b598d2a368258cc735012a2b26a5087b529ce4ac45f64827811e17dc4138ab9a4fa4f6a44dd3a31455209e04785f5054a1f442fc879b806a09043768bf507522b44a638dbe89932b441d443b99bb64e22105c9d31376082c4ed808f0bee0ee43ab875b14a90ee604785f727b6276404785f70bea17e42e793e713ce1e544be89d5006a27944759239294a1ad460589d684171f0c94041b5837206d4105817a87032a7c3bb93f886eb15a454f87731f6d02564f183b9012a0dd493e89e507024da493e89e513b20e04578869513be0f062c88ca686eb023c2e789bd138a270c268837513960e044e8875b0f350e0674e808e86eb2e1407b8697070102564e989db012a0ee404789d90782132441389e106ea0aac41dc04f128d02561dc808f13b20f042648827012a2784634883b06eb0dd44f3482789a2173c4e894370eb6209c49647f5a6aa2792264c0950f5a13223cbc2a91b55132694089ba812b023c1e085cf0129103e58e8b5d11e6327455c41a18b2213443ab885912de25cc69588eb114a24348458c870e0a095c87a86290fc2049c40e8048812b279404a840f145e2c145088a310342)) (q (ReplayFast.packedGroup 6 0x27944ec89d513ae26ec70f83e1078a19cc90d4bdf801a2d6c5da800d16b61a5c2de8bdf048a46525efc00d06661f3439186d713ce1f344ed89e513b2275c3a98cd707c219cc6b64bb58b7a535a5c2c64f2a3215ca5adc00d0e6a1dc4413c1510416209c4dd4b1f81be0ea258bc545200a1a843a44771801a4f6c3e188aa8e3f004c0dc44698ea62fca169c2d327b510de1f98998862f420c1b942d38f86169c63f8d8f23ca0c5c54d8469158a193c3248b170a8a04f20aec9e513aa27844d1949102ba1dc2006c00d086e181c16987b50e3e31e43a44957869a1e9a169c00d086e181c0478dab05a6003421b8607011e36ac6a344e592ae512221bc00d010249f421b92f727b510de040927d001a139404786090c0a10dc3e78bfd1b722c7c1528035128e1bb412080531bb6384c8e88213074d2c7e07b946917bd10de040927d09ca023c2e7889b195227944bc8591086e1da43fa86398d6e293a21bc96912e62c444869467086d1396272927d0101144e0bd81b689cb0034952808088c71f1431c91e48103118c04785cf010200342728b1f0a262e1434a801513ce275c5ad8533055637047038981121a25ec5ae897d1a5627944ef89d90b224a8c1e28119266613c25c2c71713ce2d6e4ec8dc11c0e2604486897b16ba27544f289df0e83164492a81272545144e04084e5163e0034231808f0b9e1a5c58d870b055214bc4f389d900263704703897b16ba4a3c4be8917036a054c69244e5801a118c04785cf01021394289940f0e171a5c0d4451396b650b46e089df1c0e25ec5ae8e99290913960068463011e182430280810f823cf454f8569103e00d2231c08108c61a54006852f0e9e139488e82ab240e0fa425bc0bd096e18242898035007a09e436ac70b05b5139600684630a5e020434a874f0e820ad45c28f030b9e181430489e713ca52443a99495006a0ccc0e3879509ca4582107c72b0e42083c1254463801a118c0408b85096e181430489e513b2275c4ef80351f564b240e386b522c21b54359446388c6279a2e3c5b31771118e3a080810b8e27645c289df08c628a44ce94af139e26dc50d8731164d171e0068bb50c0a14cc1f58cb088c71d4c2c8846313fa269c4df8c1f02c2171a231c7530b22275c4d189bb08c6307c1e28161220e25ba5dacf0500191d064f3800d01021a5c3a0852f163635443e089e50ea634042e786050c12525405e80350666084c16d879505be25ec5ae8c1a91ab164446a474193ce020434b8741001a2ed415481a90026346a692c67315b1346ea4a80bd096e2da43048ba7006a08fc0db4bb581022764006869703521d044ef89e514ab16444ea88d5931226ec5da90108e831f0469c446393ca30ec4dd408193ce02044ef874100220034231808f0c0a173c55c940f12fa25fc4c08917117a24fc48689e10db227644e9875b1af20fcc8d68d0913ca0f5c46a89d70a5e146c3ba8037128e1d0c94048d58cde3a4c2568f8119560f1456c944f080618b40fc859302fe3b946da4775886210bc23284ca8e83279c006853308c6023c2e789e1157225f44918d1b112d1c5e1558bee812716444f2408188c6023c2e7800d012614bc5c0838113c2279c55c897d1062248c4ec889707ae146c031808087031a6c0d4c2b317dd024e23181a9070206a40068463011e173c38b8013113632a43ed94f312fa25ec48b8d2b12462d74947809305521d2c33683c515b2054c13f82832736039401f802509e25444722948e8e2f1f6c0be80750a660acc5fc8751195219b446a838193f6293c9268a548353277c231808f0b9e1c5c3ba80131c1a06a494082a90e820e040da81531a4a28ac5068a4f133e28749108127095a2b64a4d862c9a4b4884422891319f32c4455ccf7713a5211632c865b0d6a0edc6ca477593be118c38b808f1c1a00342e781a91636279c4f0898913aa049c4e9875b1eee0ce4684898107ae243428d8629007615ec2bb86a91a7506a64f389d9012727840d4809313d106a64e981a90672211238bc463011e38342e7800d0a660acc5f790050cda01d43b0817d157234945158a49149e287438b8909117a346c67c4717895a32ac316857b023234ec541877500b21c5a69dc1831b2934964ef89d513b219b469289f5142e3ddc1e2897d1302245c4868ad90cae3b8487a8f7a9a4b274c3ad83391a12346e1eb8cb180da146a55cc9e713be235646a89e913fe281c049c9fd137e35e404948d593b2278436c8ab91eee25f44bf8981117a24fc48688d513820f142568ee10806513c772862c91ab1b6446a89d695731b644f588d5137902064dd89d513be02044c44463801a2ae46f19495017a12dc5b48609006a41640e3916122520c3c22084630d652ae64ec800d15721d84654859113ce32c4680cd251bf22ac2658c0bd16d2173c3048cb1006a0b7c6804cb18ec21d4c66a94f29897083c0db433183e20cc255cc00d13ca22ac05e8ab916d20b6ca158d24986314bc6114ab98eee3f1454d48d5878a12b48a586b90d76188448b8d2b117a2b64201815b0012463c62f400d801a276a1e0cc31189100361e0800d0e6a025455c83071bfa2ff4a10816887832ae439a8095159227644ef8ab9001a309c4f28e7917fa1f3c37c83c10d2a26ec4f3874b051213443a98e5d0b223a3488c89a3248e011446d88e1163a) (ReplayFast.packedGroup 6 0x4c5da80d915ca49a45b681990f561b5c5f5943315f627bc4f5867918b12beea1b875705ce13ec4b78877137641d457d8add007e054c27f874503692fae06c82a917d61eac06c9085006a47dc6254199a4d203641998c2d033204342b9857b183625d43fd89bb05ee37ec4c44199a53e0d5c5d38bdf041a0a240d9815303322612616c0d905522f7c5f5c02f02f6093a5efd29f06ae2e9c9014bb582da1ed43d687b715ca181c5da89e513aa211c29f89df17be09444dd894f93c2274c4a789a294d3014427f48478a7e44e402e82ab108e14fc1558a6903061d3a5efc53f13c2275c4ed83e113ae173c4a186b71ffa15ec9cc4bb582da1edc3da8ae50f5a173c5da89d497b325bc01f8917236613fa5dac9e513c249a45da89d30a76277c4c481270cde45c44b78973122e243432b93190c512ed64ef89d31312049c4eb84ad232d2db64f08c2d0d6e274c8b889df12e2275c49f84ad103334c44d147a1a2e225bc4428917007e13fc1db8d2e8f2f14ec5c0416d903205b23c0cce30c5905b6572816d280a1e9a320d4490d6e306a0ccd43712de21dc5da89ba82db182c3068beb0c822fcc7338641170a279457289d50f422b9430683570332383c94f8ba7042608343cb878116da2e5c93480130f2e50dc3208bd90e9606bc336815302da07bc0c18501007e196448e887d137641d41384bd980261e5c32082890e8e06cc0b68023079e140401f888513092e5e2b58bde96db399c3a6894305121acc35a8e5309f213fc2bd803f13ca2a9655289e91e3626fa552cc1b110b50dc4b7887722ba26ea3cbc6410f2e0aa4644874d01b2182c306888517d522ae1f084ad172d1906320881991562db43528aa50f45190632085370bee2062320cfd515ca2f643c08e671376279419989e10d6e19025ecc1991faa2f6463c911d1cee00420ccced50c0e06625ecc78115ca4a7c63c853b0e92036430687a106ae084ca2392b90b5615a426586b307de10ac6bd81ef17b131e63c08ae50d421d2444287a30dea50cc1ab92291dfa04345efc4f500792216572860d0f420d5c10988852a0e2b2677f8e530d65221695c856909ea1acc0f792b68f03539c97686e917da18342fb88850d2e1e04115488595922fb42fb92ed0dd21e9419994e7125e2b945ef8213041a474435a86cb1bb64ae4729854d09f214fc4ea89e5110a26168b889d2910b25bc4428917130a32e44c34c1b89f643544de4bf38a7e401254cc2a915312f7e56387a50c1a0d5a442c96712ea1fec4e9888513bd2ed617b826c970b14ec6114ae58f722b946d380350c16482a5b3c60b16cd2d6e33d8d4295cb1ee4306910095af1f0c3a44ac3a5260502461c75319aa1e42413d53305b51e6e4ed93b90a111dc60108df68dd700cc018835c811f1f148f2406185562b5a006c00d00c217dc047901d0f6e1e8c352c6f315810b4e3e6869711850186006806105a617cc29592ab26d90b4e00680610be60b4c0474061801a1cd403088268c6737f418382a5087b0a04a99803905b50b7621b899c8417041c3284061801a01842a087710d2a2b920a8c22d13450186006873516b61f340308151011e082c4dd85f50bf20a943cd406180c22d6c00687cd05ba0d2c1a48035285e1bac5ef843d097a17d439482470712502c32742dd85ba2ed221ec4bd0f9a4fa40c1940b0c9e0fb409c843d004907963e686970d4a230c009406196b60184376800d16b61f340f2806105ba08341098ac3298e18ca561cdbf0c6744a48b041e580c207945ad800d0b7a1f3456185cf170a0ccc10989e513ce1d4c3ca897b16ba2fcc319931497e7279c35a8db705be45825c2c06105bb071c05e82dc958701840f28b5b001a16f43e68ac30666279c5c28633893e18ca5c2cbdf262918ce4ea89bb24562fca030cb5b001a16f4a17863300c2306c5c2835d29ad2e1638994d7020e531c5c29002983700345ad81e500c250bc3198c1b098631e41ae956898f344a405d8ab105b60714a054c1b8f9a531c5ef91290e4e50841254061801a2d6c2de942f0c661f345da8c1b0e260d740188107200619442d4854500c23f9a60dcbb5001a2d6ca17863306ba02ec0838c792006306ca0581e903be0b6a63ccb5b001a16f4a1789e7176a0ccc3e6849f156218ec3a6828917e5306e00687cd0e4e2f7e7ef8dda976b2d6c00685bd285e535a319cb5b001a18cc561835d07a249c4a7b8b85a3aa502a561c00d176a2d6a319c1e516b600343e68633056a1d2a3a8c1e905b518ce5ad800d0f9a15143a442158ea646aa0f2cb5b001a1f3434b88c3002607942fa85f9006a08fc10a82a90ea206dc31982190e5108565ad800d0b7a1f3434b88c303ca17d42fc8035047e004c561823f0d2e16f43e687490c660854394433183de05b20f2c00d16b61f3434b88c3002616f40f2802f047e0cc415481b72692535a198cb5b03ca08fc017800d0f9a1a5c46180130b7a0cc4561c33320b24d2439481b7093e306a198cb5b03ca00343e686971186004c2de8331016a376c00687cd0dda3362198c3310ae6502c6bd8ac2866308fc34b87cd19b208560178033042a47dc16e82d5036602d4a6041e5801a2d6c3e68d5b001a2d6c3e68697118616f45ef835d006a12f45c285a9281609146f581e506620b525efc00d16b62f7c365919498370a244f38bf393b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc4a98b5d130a1b5c5428c0f0eae52042bd945a981f1cdc4ac892517ba27ba542c94313c926162288a95128b250c0b687df06221e8a4a1c31107b1227e99d89ba90171144188845b0eca202c3798da090170c4422d876502da34fa3b2c5ad0d9e510a312d17113a9114622883110dea0d3c3d5445182da0c4437a83d90fbe1e8a1ecd43310150c4618885f70c1605b41ec8aa708a2292c09f8c8288a305b41ec8a190bee29142568679154e31ec4fb860714660f840fa831125b629441b085cf0c4a0ff422883b7139a53242bd92b90ad226147fe4625917622e445f8b5d17c22a144858f730a1e1b6c4a2862c88a312b47cb85970cf20f84200941f12de25a44b988eb150a243428786db08a10f66188816d0bee183430583d9027e320c01a43d98c1a182c01a86070bee336439b8959117e0f644a98b5d06220d842e781f518f61d94312889f13d61d5c4a1857b257215a43b489858d6a3eda4a1c60719b205b42fb94c9076e514244fc5cf0c0e17dc0b6831106c207d466c8c7b0eca189437a83d90e6e256445f895316ba227c3ab8d01299215ec95c85690ed2070c35a86b2913f33644f989ef13ea0f842568caf07fa15ec1db94c887b33364306860b006a07d418886070bee32743b283610b9e1cdc4a98b5d0c4a0f6450b89c1283e27aa1ecc5cf0c0e17dc1888361193a1d940fa86250e6e254c5ae83d9113e34e4272c57b09c9227e1db945287b31cdc4ad890d12a22f844ac892512a62d744f989ef13ea26f476183e11ae22a1462083d91e4612b436d872d0c5a3d840788d668c4b1cdc4ad890d12b2249445f8a47143628d45268bdd07c235c479184ad0db61004228c62d01e201ec710431182da182c2fb89430dd204fc1888aa7113e43f44fb8beb14a2346c303845129920edc31282099dfe0f3c35984650411114644f8a1914660f8452284511a49227e3398a1888a30edc4fb89cd14120b9c50c813f0c4a261444f8971282a11441fe88bb122a0edc1e78c9b08ca4c024c2caad117e0ff424f93011935189635a93b3155a195a228ca09093e18943929301043e26d47c383788623182c30686710e6e00d44eb867d13aa05b43038959117e254c5ae894317d634ec1db831113ca1ba409f8c9d130a1ad402b89db0b9e0f846b883fd00c6127c01e87250ade40d2188cd3b076e182c2fb894302da04fc5f586070c1a173c26f8c9d1a8600d42aa81f508a227f450a89c113d6303c14782e10eae254c5c383111756347c5ae887511064d9c629859503b620343f78867107a07340558ea288a31ba42aa89d50cfa1cdc4ac88bf12ba1fec4ad890d12a621d45ae831103ea11447618d5d13de27147b58c53051e076c4368a9114e6128c1ef83fc9abb1ad433e873712ba1fec4a88be112b222fc4a98b5d07c231041fe872d093e520439293010ece189410f8e3706f1114639b8959117e254c43a8b5d145e27cc4e494bd27de314c14784511aee076c2ce4d43948e286c5058a35006a27e44e7867d07c235c40fa8c0f051e0b84129840912b22eac45f83fd07fe128c03c882c9a77182c2fb89430dd205b409f8d1b0c0e349268dc5af257216ac2b48ddb098e2f6635981df0e4908261048724928705b44f185f70b9e250c64e89d70cfa346c2bd8bd90e6e254c5ae933f195e51f268dc5f70c0e05b468d85f71286173c64e89d70cfa1cdc4a98b5d1a7634e42bd8bd9267e32bca244d3b8c0e17dc6804d3982da181c2fb8d259a4a154427c4d2580a214024a1c5ad0bee05b430389431a3753241db8a5928a5250e64e85f70c1a182c30385cf02da346c69285511285349630385f71a4a34061db8d0113ad349602890449a3716b49cc855109be01d468d8a1713fa284450a89c113d600d433b8a65051e0b8412981f512a2256c5d58409121a2bfc025881d10221b6c1f28a849a3716b47769045076e340633e9452913314e444c4cd98cee335e33e8a1699ab1ecc96f4cb1823e3cc255ecc73157a4af2641c6f10f7a09041154c79874651841d347658f663bda27dc73712a625745ae87fb24aa316427d948113761d5c3b2922d1689316652389f914163cdc4e74c4ba5e21cea0cbc243073e065c0f94c2d8f460d3c3ef44a7894e3a8227dc4fb13d2269464189bc97d71ebc4974bd9949a291c6578a1a97971e94a5587de976b015c0f04b6d898e1c925b3c6870d1226a2572d2d705a9253e092837283c33ce418781e105b52216093898a8eeb0fbc3ba4847922e2dea0ccc443179505b60b687ad03321e8663d871598d200d4320c0bd16cd12e61998d9c833306645da80d90a7e1d3c159816d15ca1ed43d68847137627944a789d483332ed406c816d0f6a1eb43db8ae503322b3438a803b27ca15cc2bd89e5242a14943a782890972281c4f487570d6e19bc8a183b709fe10cc01f911d154912e6292874f051212e43cb864112de221448b803f09fe0edc3d089f5244a34ba3d0c9e10d6e1e8225cd21500223c2c1db89e127e619bc8a1419982da1eb44f28bb501b205b43da8ae5033214ec3a7828909722db43cb8a0713d21adc33789bf09f62f6478d4b6d82da1ed44f08bb501b2066429d874f051249a425c87970f42274a25cc53b176a03640b687b50f6e2b9400884b9242a15c42d584cb15f74a7c842419995ca27540b687b713be05b43db87b513c2) (q (ReplayFast.packedGroup 6 0x29144e689f714a228244cd941520fe3cda0cbce0f007902be04d90ed001e0ada02ac0550bee042c5a0853500723e8202ac10b02da01541e58197048a296402b81a70f4203649f583cd07b200c405c80af0ae62fdc01e857b09e601c43ba889f00210f6601a8df30de60f6495c43cd821601541e58197048a13940d3c5ad28b6069a122c197021601541e586070c16183402b80350dea09149638e0f007a15bc059802527c638a2122d2b90ad2202c71441a780ae042c2d692db0fce3f8c963814326d62a0a0cbc6ff021605b40d3819724d6148c28c80710ad5065e1e6816d00aa1bfc1db81a70f42065c52c82450de600d405c85730af61bda122c3cd034e05b402a86ff14b2107c22a8df30af613dc122445582da01541db86ff0f42065c05c85730af61c3a20fc10b02da14f402887ab0f461f7c1a88387071a00d404d844327c90f360b681a70dfe11520d3c6ff021601541db816d0b5a15cc66a8f0f258e069c01c81bd083e0f324a2c68913651bfe02a83b70c16183401a8c7b0dfe05b452c8945032d25264db86b7136525164f091570ecb1adc4f246ff8c16183401a8c7b0b9e0154085816d0b5a4b6c96389e3286e29642d683b714b64e448ab89530d6a21d43c1818305be0f3437f841f04de00fc0de46ff92ba1fec4ad890d139627244c386ff137d0f3652c82b913c6296c8ab86b50f060b7c95a81b513760f344e941979496294435b8196815f02bca77456b88aa00d21e6c73712a621d47868d3c832f292c4e689f714a2500c6974055821605b402a81970af64ae42d585ad0ad6540c02b84ff0a461d9452c880b113e0f3437983d8879b132c1f783cc913f059c65f82df289a4d42405cd7b25651d9663d86411fcd1c560a98f388e1f296437b42458e2a05b4039803d01461eac19986f7149627344fb824514a115ae0b681970af616b42b58a5913c61bde39b895316ba1bdc4f2456b80aa065c2b585ad0e2915ae2d684e582da115637a8237985a1eaa0cbcefd00ab182c3068055032e00d42b492b91f6e35ec9e74197832e05b4272860b00aa16ac26585690ad64ae42bd8c9d0c1a181c08590df154e1bd40e18fb70d6a35ec1f783cd1c1e00f45cb803f08522f2c1a789e5286a2a920cbc10b0a7a29a202ad507154e1bd43038c9d0a023bb470492150882042c27c853d02da0f3402a8e13004a070c35489e3046e50dc22a834f043a065c16f889f0d3f50944dd44fba86e296c4dd89d322be2792272c16d0b5a411464e8eed088213942a68a830fcd139696d84c793c611564e989bb0e1e2752228c2ad1be9113e3f38fe32565109e22a844f0c4d0f3634f911a8623277c4c493a513a9091635b8426821705b44f183110216168c272410b862205b408586e9027e09141e6803128b616bc95c85ab1bb6131c39281e903ce32fa1e6c24502160f34374831109ca16bc95c8ddb0eca0f6601984430d66015c8729394848b042c0b6813f0dd209146cd845107d60f640888b0688a31ba454084430b5e4ae47998ddb09162f621ecc3110dd2366c2288034848b042c37483110f56042c374816d027e0f3433883d900620c447ab833306a2041c08681110ae6091452d857b002a0adc27d8051012d0f661ec831102163d5c1e686710e6e254c4ac8b5d117e1d94540857b07da539c6f387bd093e52049b38757137a27bc4f483e123ba306c32a83fc8ecb042c0b6813f006a1ba418884510f551396a198efc88a30834a198efd0b5e16ac6ed8b6c848b15e4a778edd0d96091439243d98622042c7ab89e4879b0c44374864115821eaa1a2c45b18f619043b28da082170c440b68451068a202c1e683d9150a1394018810b0af613d436b8945142e501c4f5494599b21cdc4ac893f149a250e3ab885f9a0e278227acd9b0f460d443ef44e586220f649b6816d006a483454090850fbe16ac27a838723de25221e6ccd9101611444a283cd006a03b44eb855513c21cdc4ac88bf127e254c5ae84df13a613942568f730d6e1c0472d86db102113967b18757145e0f8435b8d071ea21dac178859c879b05b4188834513ca16b4a1994c8868b1144188880b12860d149b68527079a1b5c379803519b21cdc4a9895916ba21d449f892510be042c2bd84e5138233944f5410b8ae60fac0858b0689cb1b5c1888a4d2866139477e4a4d93e627d425692250e01217e66c80ed139e291c50d8a4d13f2267414a8c570c8b12b4a278f8115f23a4c33181f927550f361a2880b06224db4293801310be250c06c84511b361e8c1a8838b070e336401a87371502110c4a989590af63ccc5ae88bf07ae05ec0db94b50c8a4c821a2c85f06c2202c4a1831108a21e1c4a28b490dae00d40768cd90e6e254c4ac8b5d11060f346078a17142a27044f58f7319ca22442bd857301462f4c75181ff0689303e36b8c0e98d7425c5174c0f99b21cdc4ac8925181e31ac5ee8a3098d71cdc4ac893f095a1adc3804c0fa8ae28ba1e6c92507992d264a2885f0622114401a83510f55261663588f2928b2a042d583ed099e379a42fc943062205b43ef89450de6261442f87a702220fac5a4485f8622202c4a1894519b21b5c2aa873712a625645ae8875110624fc6078a17143627f450a89c113d64d9c7b9917905c2314c7b582530eae15ec41b885f0ae63af405188f8981f0c44405894519b2) (ReplayFast.packedGroup 6 0x256449280d90dae27544ef89e113a600d41ee90970cca03b44eb816f0cc60f5c0d383351cb605cc4d183750512093c978437592ba1fec35d84d112a62c7472b8959124a3cfc4a88be107ba409c6b341a7812613444ef873712a62c7472b80ed13c225743fd8a7310220dd41d78299034d0ebe02a89a3075e22220d3c22d129a0de435d81251521064622a814307de066404980d909a20b0c04a83571fe215e407683331eae015452c873712a625644a8895d163a1fdc45f8be10ff627544ef89e113a60f747a28e5713ae0ebc1978a5f134600140d3822d02e6064222ac0930f55066604984550332351a263c6f30f46110c53f953f0ee607143594455812607ea20fcb5f18e5093e007824e87bb0f941ee44178e061c048148f30828340b40a043dd8bb21fb21ecc3c521890f3611b8cd7149508de34086831431070e53b8a22812b015400689e318e6254c5ae809318f6070c37a82371d1602544ed8d9b02860364106803313a6279434986b5279a1c9476e8c1d007615cc2bd885913a908de04986f5038608da194c2e71e3d070e049832913c20f64049803318f60ca416186f514b20f346cd8333041a050c10987a300aa070c9e6921508820cac1ee8405812603644ef89d5080a296c20b8a5e880b1cdc4ad8833080a14c44c48b8d0e66268c4dd84179fc61f9ca678a9e880b1464219806300da0014767898887bb01541f5936d0aa601b458343d998f6274a1e6c09513b50ebe1959215065e497c21441c38d523c9a04ac0550a0a070c63d80948387024c63d81c302860ebc74589e50ce2277c4ea873712a616445ae885913a50ebe0a18c7b038607d452c873712a62c745ae89e513be1644a2590250b22134439b895117c2256c4868959124a254c5ae89152a462bd41d789e104d7548c2c88b7b1a0e09ac0ec875720750ebe7f68b2515250dd639b8953163a409462781dd03b232120e1c0930652070c16189d486531bc409f8328838727840fa80550a0a050c63d809301b2025452c86f513be070c268873712a62c744ae87fb12b222fc1b0802f06ea17742ec89d31cae3d144eb87ab0666069c144829925e2268c0078bde86eb07d402a85050286025404989df09a21cdc4a88be112a62c744ad890d12b224fc48a80d90a16142487a83d707c60f949ea8e5706ea29cc7988a910d76195c4878709076e268c24f926086eb047c59280650c5a15ec4c4849f108a054c86689a3054e0d1600781b4834f069c53941c38e6e25743fd895117c2277c0e185d90bba13444dd8a730e6e3c1c4a941c389a20d8428481c313a50ca63d78329041a1c8c2e38d74865f485499243298de21ebc3d441a7a04e05067988a9105c60dc2085c22d1f3d024e553809300aa0032049c60713b6050c63d860700aa025408582c3069e1bd42e789df034e1ef4120813f1b7e1c8c3948141093e0a2439d895b121a024c31341a786c207d44f289d30eae4a6c03bc59112a625444ad8b87163a2f844868d1f190e1fb471e86270c5211dc03b410b80aa181c0d385cf18f602544ec89db13aa274c194873b051e042a194c95316ba08ee4f2949110b1069e1d7814314b2275402a860718f6025439b895117c2256c486895d0ff6069c4ed80550b9e181c0fa8c7b012a274c30684d11c7a277c03190f503864a041ba83e527aa278411d828905324bc456189a3009e36a211dc23b023e0cdc5d5806506ee0b7c4c4822d2796268a0e1c3e5038508ee539882d193e049c2c78eeb1e620b8c1bc41c39c7a50dc52d89bb05c240bc436882c834f01542e7860718f6025439b895117c21e6a0b6ca610e75050e02a89d882830e841d392d715a207c4070832e8217277c4f281a113a501de07880771c4102e617c8a9281672f9c4e240af895a0f7463a8cb10c5901ce5118c87145d0156085805500e617dc3dd951280e70154374816d027e02cc2d792b91bb601cc3de83d880e70154374814300e6050405c8057007a04443d5407381660154374857b00e6050c0b6810b17d60d140a089e30f56041c91480af079a312a057c53d00a202ba0a0c16d0216015409f807301661ba495c85af1bb600d425d844317b102ce54080730286516c01a4073828605b40858055027e22543748beb005e31ec74580b30af616bc95c8ddb0282207c0e1823b0ada1c943d58333080a069c02b803d00e6540c56783b713ca0a244f1873b0ce2254c48a8b5d0cb6054c65f82df28f5069e19481f302a6069c0b544058a46145428c840529b5069e0d3853d00a2379414483cd0e7627344fb884314a10f364a98b5d13ca26ec67289d2834f069c0398c4b007a254c01f887509f502ce08583cd00aa050c2b986e90072225427e80b3083d0f3677e814382da015409f8143079a2a9a1ecc2470e450f3602a87bd021622543748241069e0f3439485af21c2140420b84fc82872a9c02a83d90286042c879860700aa2254374950700ae13f420f80b3032d107e6ed80250476386a0a1c055154e050c1ecd2b90ad2207a1e6cddb004a08ec3914143828605b44f141438c1a042c02a92c702862fac87e8329083e0f640858055079a2fac87e8329076e22546ed8025038607cc0a9867122c5107e44a823b004a397c0a183d8879b01541e692b90ad2207c55343d981663e321e6d0fd02da131a15bc6710e71091600790ec834f))) (q (q (ReplayFast.packedGroup 6 0x24341bf43958cda1a6403e89df04321cdc4ad890d06fe28a451a8a3f0afa30121bfd21d0c5227742e887551a0e28c210cc9df1496289c51e8a5114661adc96285d11eea36920cac16f007e08440ca808b055a36a409784fb09e613d4298854306fe0e642638033043210cc6df87a927b5084604582ad1b520a1c1ca8ce882df022c00782ad02de0464027809682df13d4298853d0a86151c156821107ae104c2068421049247e40b784990f7a3554263449989ee126451944f78932289c5288a4526b616445f144998ce2357c39b44218932296402a889b27a61394654873709a2254c4a88b1d17c213ac3f6859126c5084627d84f7042200cc27a85310a7a150c2a3800f084113ee04582ad00b204d46d444f7801e00bc27a85310a7a150c2a384218842131c210821f0492126452c805511364f4c2728ca90e6e13444a98959218a2c7449f83b709d610b4a048591093e50ec38344c7855a003c289421189ea14c429e85430a8e0ab4007804f006a13cc11e821108431a6403e8498842300d421981b723ee084421084c10e4a11b4216442189320cbc21086b28933277c52c84c70e6e254c24c8b1d085e392227ac08b055a003c027809c898f289c51e8a33258a10bc2e887f28933254c4ad8b1d121a10bc314921d145110ce30a80550c350da60b381b482f746d4233878281f7183c28a408b80da022a046c0fb0049022e045808d00ba13fc879846b23dd02360bd869b00fa1a64336808b00c60ab4007913b023204ec0438c1513be023450f8a2719262882046c9df011a28f451992c50ba2325c847408d8e6e254c4a88b5d17c202341b48a35145a1d5435b914686d31cdc4ad890d12a22f844a98b1d06d2423c1eb8a3f243a422c6c9862e80fb015403e442f873a13dc27543efa11e338c7a4439d89a61344516417b81160ab40bd812f006e37920bdc08b00c60ab4007804f1bca10bc09d813517020fbc01a83e91c4612642458433182a06d40bd815302ce06dc0128249073a0e241e587a909f50fbe045842f055a003c11e81b700da0fba046ca3b1486423c518408b855a022c046828088ab29445148a35148e28fc639857d0ba21152046c4c700aa0ab404685310a7a150c2a3806305be0c74183856902a615ac27a82490f7a30648fc8bd706a22e9a27aca5909ea1cdc5258a27147a29445bd8a6f20d915ae02a866d0d3213d49a84569855a022c14144f592a625445ae8be109ea28d4523908f147d13d690e944a898f0ab403185470a86022c29e8531098e0a0c60a815309f5131e046808b055a003c124869909ea2b4418d84c1098e376c964872489f72964272889b19524f4c268873712a6254448a8be10a16479c5bd936089ef48742be8a3e89eb144c019802f047a06dc5d3839e885f0ab40078de5086210bc09a846509e72b44996802487df05ec01983ee89cb490451b44c780d604bc6d4422184420cd47a5445592a625444ad8b1d17c2243464690b90c4e0edc7884405891e126c32843af91c22c7445f890708063b9431743758f861df43bd82c38b763f8a135c2812256017c93d423b9c0e2fc4a4241fb96962b2c91d41418b5a16dc4f885d513e5024e812826e80ab015400689e3012617dc11d920b0476050404985f7208e27820a0c23b012609ac0a081fb1b4e3c4c01a426b8282351a11dc0930f7e08ec01880330c820d5c842423b81261eec4f080930f7e1ec46a381fb93ca27544e98a6512a62d740d3c6b722e106664d3829d1319064635e903c82873f2c698414195c2024a06cc12f15d9024e02a800d0125025646c850c8127278c04980d90282064484987a302861ef46cd809500aa110c540922728324a2a0c8c14101b202f45b44143a1264a7c6cd409582820364049809516d2421426382c31fe1050606c8093012a00d40a083510476366c36b8a59161e0f5c99841418126025406c80350282093c0888b0707ae0fac0c88c4b12b224940a186d70dd22964331414380aa050406c8093012a00d4127810d0ae615e422085cd018231a40888b0707d60644978814318960fc42bd83d709ea1be40d381990ce22c3a0d3c0d90126025401a8141049e044458383eb03224bc4625810d0ae615ec4a98b5d12ba1fec19989df034e21644f241a79c0a282a0ccc95b12a62d7492a890d13e627a44fc87412ab235847f68487040a3f720a0c0d90126025401a819902222c1c1f5819106a2312c4ac89251eae29641eb866301263d5c4f080d90126025401a8199022214640fd8b0707d606441a88c4b24e215ec0768f5725e22a7c3678143021a0ccc1eb89d312b2249452c866913be08142bc86b112ba1fec203840d0b621b6c2028a73043e27544c495590281066604980d91b360254a1c419180de408a06cc9e313b601540cc80d90322024c57d83610de61e8c3de89e514b21cdc4a98b1d0286069c13589de834f069c4f9424f8f56417c3d3419180aa03640cc819124a601540cc80d90322024c11d824f160a28d44a189ee849f015406c80930332064411d8a590e6e254c58e814306c2277c0d3824f04d716444a1424f81b227920d3c9f928d2069c643423b8f7a4f5a0d3cc7312a62d7448a8671289627d4068826a832327544e9841f04750366049819901b21bcc161863c81b3276c16180931eae064452c80950332050c39b895117c2) (ReplayFast.packedGroup 6 0x2fae0ad90c704da03447434be7941a01545014bdf914625a25eec6870e6d2f663c882070f292dce1568b7297973c4c3db8da7176b00d4300920a88c70d342314b9793ce43bc4ed4b8d8cde278243dcb8d1dce1f0c5ba82df072a353c5e5887b165621cc26f8d4f001a2ed45cb4bcb902627525dac3c5008a13b45d5c4d313b92e5e4f58a1309a61d744384b8d8f8615047738c2300ea096c5c5c2b50e992dd676d877e96db280c4a089ae96d31acc39384bd08892d2686b86b30b761112550d29f0f4a126c3d3444f854a2ca2196c46d09f102de189832d0f861f143d687c116d2113c02b8b6d0502437488e87430e8a008c27f8bb5079e02dc3ba803306b9113e5b48333065a378c3d687c50f862d24189844f007e00e401b86d515420d740188de126622dc628c852f07d52dae1e2898e96b71e645ad879495432a845b5444f9bc60cb43e1831321ba008c00f85c5089d2db65b48de3065a1eb43e287c3062632fc292807106b654cc1ae82db006600ec8a94b6b946e28b43ac8a2f1c56287c2be860d16ea24125b4c31316e200e46cf90dc9543277c4f389d913ba15f4550909096b71d647664b4b838a35aa196c3130efe376400f832c96930c4c1558b41809e0a02583c7ad13cd2c160de805f15052bee58888a320852bb635b8da495d317547ac4ae78e5e2d1432c916304e203440ee903e95c31aec3b1859e959f109c2744acb800e53ea55cc2550fd23b2caa388148ff319f43fc8cf2898f444c4794395898e0e52553c28f1c3d2a9678c8d4c953f092434c8ce6950b332413644c7953a131a540c25316d5115629d845494ff134c4384a778b6e3cf252dc4bf12d929663e48df093f727ec3a64a4d87c244f444b49fb8e9e1a5c3ed4987808613aa4bcc759219e1e424a6c6490ca2250e071813c84c32d7458e875509a641b43b484e903ba034422b87ef1046012413088f288ff11fc21c490f8eaa22f2467c5db0ba222f64f3889f80aa277244ac125018e0de2444ceb1130121b64f388458db217543ac8790893312645ad46798f7218466d3920d0c2119861168679095a001c093862f1212242c42b88bd127e326420086611f0120d636c8679104f45545ee480b9e6a4e2a3f9c01f0b911e6e269879a8faf477c47447a18c52049c4c444a7945e28d42c08a2c8243277426981270dee04842ea86291212089e69584e9078a275a090c9b913f630a450e92cb000e13a447088e5163a1fdc45f88350ff6241c77781210442089c9a084a68f37288c0e184e88e831f0488583130efa2ee49ff80dd104d1cce795805507391c3e4ea913113c91bfe16d82d5021a416231ec33305aa1bda1cec63d073a287a37bd3e713a51aa683584ed078a286a320c4c3041d18f61ce8d8a8c37135c4ee460d932628bc64a8a008bef282c2c389fe8bb3277c4ea89e713ca262466d89d28b8f1a5c58d456b80ae0a02289c5fd0c9113d67ec920f05ad08ee11d85cf09ea52142bd8f1509f73b644ef44f58c1a25d211dc7530a4a13d401f84fd0af608ea27ad43709ea227443b89bb13aa3b244e944f59b82381c4be887709ea50c43eb44f5a86e26ec13782f705da27a20d4c4fb0a3501c62928513163606a42b587c50f5a13d4038911709fe35ac01f8039006e4fd456683d70b9e3d6c2e340718a2606a42928b1b0ad613d4038856915ce0fa43d68acd0f860f5c2ec8619021e0d6c1e587c5007a00fc2fb861595360b5a2fbcacd0b9e15a457383d70b8d17662e7856907961f143d68525037a182401f80390bee171e4f38ab912fa248c2ec875b27ce171c68489ca8bb3225c4fa45c78bb22ae44be8877286e4f9c2e38d09140d17de54d95670daa0d72038c52500e200dc0de40718a2606a42928b1b0ad613d403885c1006e352a038c5690796185497a927924d600ec3e287ad004a2ba403880350bee1ddc36a83588bef4bd41eb926b0f5a1f145748071006a1dcc7ec89e71c5e38a436b89e113aa19bc2fb46158f5a1f0c3e285250b9e044c01b861909fa00cc3bb835d1a2e279c55c89830c1b1fec305c9df137626244ea8f4113a515a629285688c0f060c73845f79a3a1e4467b81408a271a6c292851309e517664cf899913164f9c68445138d36144c24b45cda7f200922e3c28d1d9115be4f989eb195627d22b6c1bd0b5a3bb224bc525092d15ae2928b850ad313cc24b85138a4a13ee01b84f789fa16fc1e744f58d2e1f0476a44f389fe00dc24bc4971599139e35c9192898f1dfc3678d68893322e45f090ba88ab1f3c5c544218b06233a0e9c3ab07cd05fe32c87032372074c0bf8864882744243c1831d0fb9103690e8a3f148e15f451443998bf64c0a1cac77d0ef60c546b4437f90ea212413a87e105ea313a10ccd7b21cd08461eb91fc832b289c962839d09d505be0278c148117022c02782ad1829022e27a85470a6214f42a1808b055a05bc01f8da902320e54108824923f20654140421182de00fc156808b09ea151c2a1853d0a62003c6d48119072a08440a98a59043229445148a4708aa1cdc02a895b22c64d8c48684e70c510866156816f007e13d42a38a590a86022c6d481190a7a14c410c805511364f4c654803d0e6e164405e895312b625e45ae890d0ed218a435b936084330ab40b7803f09ea151c52c8543011614f42988da90232277c10c873712b6)) (q (ReplayFast.packedGroup 6 0x279c5d58a2f0f3a31462bd91089757137c2be8d5311b62c445f08ae918a12c7e4ea892f13ba02cc0408569125e1a5c4d189bb13ce13ec3ac85bd1502274a2b4c92f175615a247bc2a5063a2c7c3be45698ad2276230dc023003e171447b456981021a54497861b0ad2276a0d4c51b0352536a619c61b13b52da6363928a8e97078c0f48b68816702cc6a489bb01021a5c34a89d70e96020434b89a302c224bc4ee866d0f82442c352857b13b2134c77c40b393b602cc3528081125e1a5c4ea89bb1346274c4ee84d70eba2a02059c9d901021a544eb87c10166442c2bd80810d2a24bc1ce83c52672236c4e1cbe127e102ce49780810d2a1a5c3e080b313da27bc63089ea81670e744e180b314261d7461949c394421d744e140b398c202cc5004c61a15e1e723a5c74b13a530ce4e089eb13522a044fe49c393da26ac4e18a8113fd24be3e0892f00192c9e4dd89a313b2262459389d696f32a84563c6f1126b1ba439546a58f821a94619474b93aa26ec4d18b7913cd04864c489d513be15f409040818d8e0202395c7a5022a1e8a378c03508661bc4563463b994e277a1c7c1150f49083ea1b8147937624d44d140818f821dec3be80e90e92051c0128b3103d21cac31d8d370a76312402a8080828f1f043a580e9004631842dd85bf08ce0e3c10781471ab60c9a6aec7b923813536956802101c648fa6a3c13b0fa60ea26a2c241069e0e9a6a1c725072e1c825d1cf6517462f4269fcd69063e49425b5c13b0a86194a19ac8f3029e19a2172cb6b13210b8e19a833705c60b9269dc7cb0f0920fe3e2831d1cca20fc6ec4375a2122dd46bd8374911322247ac4d39938a39342ed805513a12cde02c8b3698d317545d64b1f863a2ee438c8b1f050131263bd8eaf0ef930de125872497df35a486b46038c02180a5b8c03905012d6e348906891f7126c219424d87460ea4106824c907f039c15282808c07180c01a4095812a229a3a2c74f0e9a1a543ed404d809a0212319d0bd218e09d417a8ff486ff0a2c0b08675122a21d465c865b217a09c422b83bf0e5e1cc41bf44b799da254c43a8b1d008a0a5434086bb096e43145e3873118d112de0228295218e195413a80d51fe910f675d876886bb19bc36d934d0e0104360868033038e1b5416a821b00760d741428281087a05a46738525004638a40068444887b00cc28d816919ce12dc01184451c510d7601c86d4821b043421e827e821b18cc0869533050a00dc01c82d706ba00d408a8b7119390d76018874506b9043616a82db1a4a043401d80350e8b183c90687450a3109e6894827909fa11ac27f418d845a1a140c646a595361f042df910a8c43033471043af877e0f1c49184d30eb22ec436c8897114a1e440a7897b11e2157c23e88c884bb053c33785850b1205fc4048ff5109e196c432825f04b905fe33790f90d7605fa12ec14f10ca097440b8176858744241618b74870324244838d2b16ba1aa48db906c828f00342e180b71376051c4ef4263922e34ac4528ad904c613ba0a3c9d9001a170c35287ad16b602dc2bd814713ce13ec1c08d3914050e06006857b0b8602dc5ad86a50f8227640a387ad13ce13ec26987590702312469c898c87034c7446d414793b220fc00685c30d4a1eb43e08b5b0af605f4159838117de19b447d8c370baa280c51d8a130db212b41e2914b0d761ae431083af122e051a61bca0d1482293c50e92cb09a6354c2568919186e058c35c83ae91f700344f3866d11f6280c51d8a130db212b41e2914b06d61aec35c89171a56051e4918c5f15b2051c5d848fb8a0a1d64a33897d1a5623ec6a98a1691f7134c3ac897b11e2157c4c0890d12fa248c6558897109211f41d888fa907f00342e180b7107e26ea692c2db05aa04341ae48cb8db243ba41fc9d9001a170c35287ad073a38ac3e08b5b0af60af44ef89e113aa27744ed89e710da1d647c7897d12f6260469588eb11e2243464687051ca2157c87b8475964a189c054847511951a964ef89d9001a15ec2e180b716b61a9469d800d0b8620fc3528b5b001a170c05b857b13b2349480389df1a77275469cc9dd1376262426992109a4b277c4ec86a516b600342e180b70af634946d6898913aa26ec7ff89da9a4b2764352857b13ae276c3fe89e09a3b245420e46a78d4e4032352c5cf1a3a1e8c35287a69a3b279c00684fa96b700344ee89df001a170c3e28daf08de0c3497d834d16b6346e2ea89e696b7276468d800d0af6170c05b87c51b5e11bc18692fb06660d3415785c501c60ea41248d1d12fa2d6c4f34d1d80ea134c6384d1b93122764006857b0b861f146d7846f061a4bec199834d055e171407183a9049236b46dc8e2b1a3625f468e879d16b6287268ecb5b146d346e26988eb27e12e8696b87c51741345e96b82d69a1345cc9374d018dca0cfc3c94ce98b023aec6d24ce783de05a2672ca150baa2872671cebf0e6d335e1a582d499ab2774664c57d13bd327608a8d44993725f45c38a6696a71f145a94c998f9604cc92783a297cb135c5f242378e6e08dc66b45cd8542386456885cc9927161c99c4c838b0e28aa63dc6c909861c821d2d2d706960e92634c0d51c8130b65138587147930a602a8a2c98471eec2fe87a89837358c1e7494392861922607c05d0a7223fa5f2c5e517ca42425fbd2b921e5) (ReplayFast.packedGroup 6 0x528438c8c069d630084261846b1f913abe0c191ba9d4321dc475826d0e62310274ccfaf23b23a642f08e051022165c468954e9d33347c653cf9b0c590b062e8858112a625444ad8b5d17c224343b681dd11e2135c2858ca70c5223cc2b080f1189e0b0498f4e978fa6092426292569b9f16346e74e8f9f663ee2536c4d714d93a3630187a29d17134c1e290a09b77135c2c08dbb0a113a1e3de94e09cf3150c87d4e778bde4612733c7d315a20e8c1d08139048e00925d9c6270c52114c62e45078db61bec2838bb297832f04371905a94ef1f1c53b4e5f878a1a1c8b18c4702c2058c0ad8ee30ffe313c22c845309e2100c02280088257420c0954e4d8e6e2d7c8bd4e498dc62c02722c5eb067a1e52720c91516ba23cc5bd825f0ed52dce09d87d316e538fe17b906c9c53321c7fb84e89c470f5c85c4e218f860b0a677c54515ad32ce2ea8cef1965325e2e88c972175086676b82192211387e1f084d7117623a42868aeb00ca53ea70dc8eb12463fec2874e1392de552c2ed897d1ece35bc40845c78bb625bc4be8dd1214a35bc5ec8a9284771494040870b0b8e2ff434b8b69167e08ea707c5d50afa134c465897d1a560ebc2744df18ba2161c7478aec9b831edc58b4d558a7e1d3a659ce2f0baa365263fcfd114f12fbe0ad8df110912d2634c8d548e972dd402a8bef03c640ac5a445bb80aa1b1c3748f3d1ad216ec3a58b74911b1cb4325c1bf2345024e3978047012515363ad89d288271d6c4fa8e2f1b821cbc20989f30a9a16b43c182df0ef63b9c4f4868118fe3bb44468441051e192a63fc5ad252a23fc31a9396911b00fc77684090882192e3f389bc8a9b3b9c4f485ad0d6a2a0c78b868113160a6c5358953122a195c1db90451ce23bf4072863518fd104e7178dc10b5a1d6c4fa87870ea61cbc39a861f1966104c822803f1dda110401c85730b9e192c35a8a831c260304072854d0d02321476b89bd1d2e1cdc20487dd02c6256c1b0890d0606109c446464b8b5a192a209c5ad13ea1cd41db8e1308261e0c3bd81831c1e26f474b82df0fba2d14598839702a60f2c00981b9276d384e35a868122ad32ce30f8e2f1b8216b44fa87870e5a1cd43418501239213f41db89eb0a4e1a347b284ad13de254c4ac895112b6176c48a88bf17c224345e884030a1604640028063012e32cc707c7830ef60e4c3ee46838b5a016c7768a830882192e9bb864a890f121c3414e0d895a31dc384916f0d0707f4408415f8d061aec0af8f1c8053134c3aa85610abe02a4014843896731cec4a98b5d0b322ce422b8d329bef1b946fb4e05a5823ebc5494dfd9ade2a4a6fdc6bb02c62a226b7c33d1add37e63708df786761e4a094d083025137d62f090830c5137ce2f0916884c32c74130906a9be31cb43988ee896d71efc5b54de78266193a6f1c53509f1191633886449b731d4c7bf417f803605fa194c757065136be3378f06885f137c2174dad87e6491a104c6ed041108de39a82369a031d6c6804dab8cde43e2330c2970cc136864c8899520da26726cfc5f71405251653589450e71249e2be89269b3b28fc52385d11469366e5208a3b1472284c36c914e9b2b1e44a3a93c4980f389460380349b2715ec2814d8f92ce27525dac7b71b160d541a98bb49b171edc3d392e10f4936162f289da9af342444ed4d758b0e27626b6c9b10baa26ba6afc9970baa2652686c3a91a1a0e8a312c62513a5353602a89e69a9313445bb4b3989a22ce21ccc52907312f0e18e8bc30efa039c54144e18e5a1da427086569a8311bc1d183a101c607ac0124c618a0a187c2e88c6126c134de8df846f0ef93436106930880ef254403b8b1117b1329e06680d50c51318602a8a3a986300bc6924bd59fee09d25e4c5610abe03141d68a8c977f00347388bbf07962a6a54eced7062a2a7475a4bbf8a7e16b40de805b1c712eae5df826c974301748004b8f824a18b25c5c5250b8d2da64c489bb051a275258fc9df119e276a583c53300de42da563c7ad23ca36bc1a6846f17412a066058b1692871d645d649358bfa1e8a497cf0914f523de90e917318750a4614889a2914f1f343a0448fa792282a202c405091e250a09ec13d020e4ab216ec2dd133d04f69568d4d02791f061f5848b006225323a0c749209a1d3238cc60f24b11a964b094808c7731c44b7461b979234522b4cb0718610e4629b83910e99118e07b89a48243094c45340b387c23434620408181021f045ea80b313b1020605980810d4a2762040c0b313b215a449780810d2e268c4ee89d313761d745408b6513a902ce0598ee70242020405986950f82186c9ee82b108c61dec2bd863a8c37186c26f856901021a5434b8b268c37020405987c111ed118e368871916622e3a212cd410751048604086970166118c49787c1084a048401a86ef0f4a137c805861b157e124c5b441218f8224d2059c7c1024235240598aa11756414456340b3816604846a484df01021a5434b87c10b7a1d042a58b8a816704846a480810d2e2c7c2de87410166173c8408abf06aa1bc258fc121163e2eaa624c77d1ac631225d5c0b316f3173c5f64b1f824235243e0806116f10486040869513ae048449789dc82432c7c82889d5163e02dc49784df1756020434a869712ce04825d5cb1f016e24bc04086950f8232dc4ea90511c56)))) (q (q (q (ReplayFast.packedGroup 6 0xabc70841d1841207445ae941f140d08260e889d503920b4c3e6853710ea096c8618e73052225920e4c9df16ba0bb415e8b0313ba2d748e9875705da1db42bd86b508c60b4c43a8253057a182c139803f0a02352c27e81830a760f3c77f82092866008c60b849b03922b22305c2d303a2054c0b089d50e3e268a231cb5d283e2782169c00d05a50ca61588ad485a727744ec8b5d05da41b20e8c88316ba1d5c129833920222f4c53d82d303a200347278a2083a3094c5ae90111c06220c19c8a7b05a621d44a08bd3019211640e8878704b60af430585550652167430f846286530ce44418b5d1c06182c129832917a6028c808857b1fe6155453d80c908b2074443a82ed057a1a5c40989850a6e10cc0768f5c930b1d3c27e82891b61182e5ae901111060ce45e983610c1621d43ab82531c9e2db2305ca7b057a1a5c409860b0f9a2bf2409c7870475182e53d869716ba40443c387611c56129c5ae901111060ce45e980c91c061164893825303a221d43ab860b05122b7462781491309182e7ac89830ff60d8412d82bd1aaa182a169c36110ea2d74176825309be4184409906d001a21d45ae82ed0ec22db451c82d31b4129ee5ae875714f6278238fd0c30d2e0abc124853f0a761c7a727c55b11e5364e6c98c3a9c3f16345b14dc18f9639ea6c5c2410fa604ec6a383a71af64c522e5c023003e172a687c73712a62c74590913f1fe9324e5648a68959b4ae47318fd900762b32633c2e716c5096612c803483373f8c13f8285051200fc0cd873a98a312942e986268ecb14f43b24c458a464c6a60bc223086615c2584c73716121c22493c5d7124d2fc61f3847d0906157a4aac25710e1223e58e8955235d145e28b877a86071fbc404883d0fd20eb492e410b901a2024447880302160c0a5f3c0e500792f562d180bb0bf215ca042c0cd01a202125bccb790f212f2e7b486e506764522480c6c11202548a5dac00d25192e7651d85d514852e465f8926e96f336144ee440b88160262423c84715d909e60b0828b05ee30ec63f8bab12de1b0c12a887717aa441a086c27902192dd616f810c908f211c4b7423383f21b043618809101a21bc11982f720f21fa214bcebd11d102266a58089092d020e093829701052d6e29284f283f714940fd851a96ab0f8443c8875124a081470f467f8cfe2e447af4b3d82660e9258bc279197d2bce83689d895671f3485f461d806600bc30e48c180ca29d23ebc7d70fd91a4614b80070d22049c2568833118224340428eef1a2a00fc6334ab18a4a352c557d3ed09fd2a263d6874895030a948464a0b9ade2bcc8ba49af867a046c98b495f85c22e724a4c537201124065378d32894312841998b5515611fae3f586d50ae62abc2bb47eb81762aca3dbc31d0f53343413f47658546257a27ac03909e91d2e2e885db17cd12ce3ac86df0bd2342a250d569088216ac8a6447b8d762a22202c5d30afe128431343859346275c5ad89d4841f312c4f1420b8f461e941a98e2483f700dc1e784fe834f1f0c58b41518f860e5209ec06127b504c62c6880880f31b743f5406180c201e43db8c1702a21e9c10d81310dde1c4c105803482631edc03c874d182e04c40308dc10d420abc09e8031080905469708060826301849708e7500c207ec10d81a700f21edc02a87870e9a3afc144815116f22ed44e98b7506ae0ad416f81310b6e1ccc727943710e221cc1074151976a1edc03c874d05123afc85f815113c907ee3db87a6834f1edc2fe81fa80c31edc49a87b700f20e143a589e500aa277462289db00c226240d389d70e9a0aa44d180071866305c3368c5113a6187c35087a30df20f842e788dd0a12343c12b88e911da245445f8c6f18da10043f2847b11a612ca3a5c7b706ea0e120d3c7b718a201e41c290090e9a0aa485f828902a20dd44f2415193a605441998d8a82a327540a881a713c1054617389750ff627840a88370870b1d2c3db80790e9a305c3b282af0d420e146c547658e961edc03c8c171926314402a87650d2e2a043d485cf0bfa30cc02a89d713ba276c62292ce8f531ea494f813c8ecb1d2c3db80790e9a0a2460b8c9318a20154350876500aa1edc62889dd00f2135c4ed85fd0a2a2cf41f547658d4202044f2896113a621c443989648e971edc03c874d1d7e1d941448c9316ea1d2c16f86b5134624044dd47659d7e01e460b86950f6e1d34144866d1926314402a87a3179617f44f089bb0eca26dc4d789ad1292258426b8ec28ecb2f2c3db8c5113a61d9450582ed1201282e8568a0a9d8721c448989690cb232e4a0e8a7b134d324e3db943718a31e943d183530c050e161a78351006a180c03c84bd070a34a2622c75d176a274a5bcc7b706e901e6295807913b51f8e2c3885880f314ac29b854100aa01e404087e3163a275c4ec89dd13ca0f1464947e38f0e1ccc4748b7927a901e602a852b0a8a150429b87870e662ed44e989e10f6e488476189d913ae27744c483c507c21d742868c45117624841fe83ff212e01e437d87e2988b0f1448a8b1d11e6311499c943718a22792761c5370a8223a44768915117e24944ec89d7078a0f8484b83fd0df6195a75fc5410d36305a2f3c4d70bce01942854ebd8b0e09825d0c2a71741373619e8dcc9d770bec2cb8b62840b19a41028662862f0cf418b4eb58f6a) (ReplayFast.packedGroup 6 0x524402a89e70ea6341a09fc6290c5e11e424f8b5d163a0fc439a86f91d7a277402a813f13ce1d4c2f091a90eda467c0ee84b111a2234c4088a9103ea034401a84f107d247aa1c0d08716750c660f589df05be2b44183831d0632279425f931100ba0f2c5fb8381163e140c4ee81190af63dd458144bf96760c744f2830713a61d5c0f582df29261db44b78b87210d0e0618e89e506320c1c16f81eb13be4c443b28bf713b6018c4ee8add211d07ae0f587d30a860e0450193da83d7150c1c089e51406279c3a982a3027601d457e85cf097e27640f589e1098a43ec5b583a90746091c199940b0f2a277475e897a96d715ec3a982df1af6230c3b686d712de537c6a144bf80ba4dbc18c930683d72cec34786f915fa280c4f382a30a860e044f2813b011607ac5688307097e274c32985a519c627720f5c1eb1a1a09341d19417022a00d424685f50b96194a57ec5430276022c15186512a3612fc56887a894072cec2a1838113ca04ec04582a300aa1efc50189e10d1e2dac931864d097e2b449b78afc96d701544ee87550f7e0a8c09d8603069e0e8c16f8ad1097e53645b54a038f7e04ec501951a969b3af46044b3b8116268a0f5c3a903d6093257ec5cb04991ede3df85fd0c990e0609d808b05461f2c1c087b695e704ec73c4adda5ca23a2346c68d18ed2a8e551906c95ab1ba451fd20d19411de618389570ef23892133c2670ed925864e989610eba28fa54ac3551b8d29ee69c89c894c702044f1439d881a0e743af4985963e1e424b2c8cd087121fe8f489e490cf00345bc48238b32395232ac95312a22d745888db718863802289c5b51f69138e12482ad23f1118e2bd8fea842b15ec2378cf10429116602e91d702ce4c1a1c0cd3f21f50bae2698380845f3a2411742d380960a4c67a429f9e4a05c4334848507cd09ce839862883ff0a8c6a341cd809630220a4c1490b1a162c40641498eda1da417d86c1101904c60128fb9171102ae29a90fa809707fc4f38b5d0eae0bb40e4804b0eda21d40558a631aed012e098865504e6220c5ae875705da1db4231804b224e05245ae91d30eae0bb43b6845904e6076c40482d30399012e1398b5d23a61d5c176876d08b2076c32a813108c61fbc43f8823039201d41b0887504a60bac14f826f11e6138c02544638392144c525888310ea1d5c176876104a6096c15e80c10b2e03246bb8a45058e0a243e9813b066631e2098c361110621d45ae875705da094c3b684630156165c0648d77058e0ccc40940ab96ba474c3ab82ed0eda116413981db1106094c3f7883d026207340a482c505960d0405541cd84e62d748e981db0eae0bb43b68459101a219c3f7883d1106094c47c80ab004e03e40e64655930a259432a813116ba1d5c17687610eda103426f8a7b132919562aa896516ba1d5c17689850eda474c1398b1d152a195456a8591178e265a56aca7b13212a565ae91d30aaa25943ab82ed0eda116413981db10ea094c26f942504de35dc3f78823009629ee5ae91d30eae0bb43b6845904e6076c441887504a60a546e587ef101a167441e886719da056c47c895101562c4481849858392278c43a8b5d0eae0bb43b694251aee1d5c129827316ba0bb43b691d308b223cc0ed861f10ea09bc271859d026309cc5ae91d303b61d5c176876d08b20b4c098470d897a37ac3948ded1af61c32409c25b1c66277c4ea8b73284909ce43a825305da09cc5ae87570eda034c69e81c9130a138c409804b052a278a409cb5d0eae0bb43b691d308b2208c48f87ee8a272d74a0f42d396ba1d5c176876d1106094c16941ff910621d45ae875705da1d8402a85131026474c3b6845912ca29ec56e8d7703b61fbc406883d10ce2a546cf81ff15aa2bcc0554ad5804e0cdc0e6c1cd224d2a565ae875705da144c409876d10ea259453d8d7723a6116456e81db101a219c4418a9503ff1d5c1768253058e3a8c0ff81cc952b1d5c5ae85131026474c43a81d112ca29ec56e81db05da1db46bb825308b2137c30f8e4f0b3929ee8e9828f0d6e281a24dc7bf1b4e126a409c1c913c607442898b5d0eae0bb44098a7b13c1126e3df849b1e262a5253dc05513ba0bb443a875716ba3d843b68d771106094c8e9845910122b74169c2d311e5288635b8a2490271efc12d82891c661db44098603069e08f41d3813b2849204e2bd87bf00aa50944ee889915e5144e40985129407351430145138a2626163ab8e588a272d743ab82ed0eda15ec0e887bb00aa220c3b08253130a367c50184d70ab6280416385fd0a422d3419985130c9a308c25e8105167526165ae875705da1db48e9845903a2187c02a81c9110621d41298985185a0a3c629826f1aee076c2718a20930b2d743ab82ed0eda15ec0e887bb09be26142fe8521169a193408292751fd526160e8861f00aa07244c28b5d0eae0bb43b691d308b2220c43a828f18a635dc0ed8a218b3a0b4c4044985947a135c51949658392278a409c1d10c171eec374849b8f4a0d3c74642d38ab6444c0a48ea283a3126c44f41c983922d748e9860b00c2220c16986b50eae0bb43b6857b0e3e1adc0e8471f80c21ed49768bed0dd21e941998115224e06ec3598ac90926445c378460b80aa07260e489e689373d0c104c58113bd07465218f55147507260e481d10fa20b4c10485370e9a)) (q (ReplayFast.packedGroup 6 0x27ca0aac73712a624544a88b1112b224fc43a825302aa285c52189992062476414a8d01157a4afc40883c3189d05560aa8295132e263c19fc6d90d1905567d18155067e237c50a8fd70e0636ac2548db4867f3e8c8189021102221a419f86d90e050cfe495822e84e338bc51c8a13147a271c4ca89f1095a1b645ca829502aa342c4ac8951162a17842ef893f16220cfc408944f0e0e21a4117407d9cf64b6c8758dc100fa0e5ca074141861a4d5c5ed857b1472284c4ca84ad202501065b28dc11cf631e41e690eb0e6e256449f8a8d12b624344a88b1112a623c443a869d0d06004c96d8a53052a28b41cb8a410182010462b8a831c7215ec6b58243028207140f9815304e21cc482189de828315ec0a0856e872f0c7c1cb83932321328650a8c6b8db23442546c9c913823cec3464a538eb215546af8cd094831d6439b8953122a256449f829509661b645468cd10e0217ac67284a9102236ac6274a2d8e6e254c48a87590aaa334465c8d6c8d070f3496d8dc121d62d9461489e1145a294c5248a1d146e1cdc4ac8951117e2f8467d90bb076e29043419044945b2d9461483cd1b8243ac1b086d9145a286426e8a1118d31cdc66888e712b22544396875b124a2c445f08af517622c363cc820301fa224a516c6d91b8243ac5168c6b161a2912516c6d925b643ac6e08b65149a28cc39b8d1112b22544516893f162216b434686b526ae104c4c2431998f231a41e68ca106310f368758b650799328696d8dc116ca1a7c6148e2b19a131e696d89e686334b6c4f38dc118d21ce44a88b110db20c62634d0eb1b822914630ca1918d228f2621c73716260c62616ca4b148628ec6888a4e9853149c27b8e7b0a4e2d5496d8dc121d630a49ab830d1ad60714028806d05aa0e341c3809a9853149c61489d289ef014427b8a68985330a4156800f00a201b404e4c29a5b6370407b4c27807e4b4a611c2551152196a5d0c65b076e29a258bc293162d016e02d80e31bc92cde00782a7166e2e8260bca35146213945768c28965b20ac40a4b178d120584596494b85ee09d4136803f0cb61cbc1db8d9291033cd444e893d19811de616f865902a62c5c13f4757838a4372347c2a50f7201845a889570ef21a3c6ae471f851605843ab894b108631fc439857b1b861ad4440871e967b4e2425e84c3167a00d25deccdb0bbe17842ca85971525171e17b85db1d42171a58cc6d91f1e2c645de4497892e352a604c2b31aa9258e292911712c61722601c127199908ae106822a97ef12b43c0c78118812f9e71789e697ab00cc017843281cf039c1928280890f121c6274083966234ea034c06901052f4e2e785751c55125e01b849683f711ac7d381fa978f44a486e49d193a210e230cd00d0c310e161c289e0970701746b5877716d52de6307926a96db00cc3778c368fe7008c3f94b6b854e4cb259dcb3b13bd2d563b99465150507ce3c181f31ad52d066308a30967727544f0898913462c7c8d389d68383505c0e04b05886600d49fd87a695fb16fc36883cb2a6119be3378675136527464638a72925b24b44e840eb80b603aa56ec53d0a052a96093829b17061cfa546c6d912b2254449f8b111d121c0a501d1290da925e606a859c92c319c466946af95f2294a111c0bb044615cc2d68bd529de3f641a5805512c21f640e28c3103d235ec2bc86af00fa1c8c9ed49618176088c2b985ad29de01547ec834b038a30c416f8bd5066615ec4f3835b13ca1d4c3b6896916222c7c3ca4223822a044c731822301760b5c7ec844117ce00924a7c6dd1b3124065228a3326b6174402a8a3c919738cc4f1416f921205ba429c2f5129d1d2e2d68b050fcd19fe502874b1401197e4f08b8d0db21d64465897d12fe245c4918cb5127e36ac79f8e93151908ce2f283e1134605841488989000e2d5433f80b3223e429c1e183bb1226214c8658233032510f63a98e5d0bca161c877879517b239143f888cd087a2f8c3f687d711d20efc4bc443d8bca161c3a9865f07c6240421c843d0abe1b0c47789731fdd243e48b8f5e8fab297c63347a98e4e4c5412547659f723faa39ac00d29f246ec29b8eb1079d1a3e08788fa8c434a144b044bf962238c44f343818eb6519a18cce2f09f61e42108c04f00da026a0f5c2a3060e2d020b7cbd91a3e2a9209fc753121d02461b081eb13be024429e853113b212fc4ed8b1f027e277402a89e7070201dc0b789e480ef1d4c03b4091967607ac04582a306c20c649b78091027e27741c0895312b225444ad8b87124a2c444868211184e277c02a89e716ba2c744ec807513ca524c3a991a90eda3c64140803f09e2115c0ee87530df20fc47b48e9921061882108c05505461cd40b787d50f5105be151816e827f4dbc4ec84d303d6277c2be82a300ea0e044a98b1d1d7a13ac4f2803f1829024618c936f13b20a8c1b08135027e279460a803f012227847408bb9184e1e144ee857b09a613ac601838081230a8c59d813f13ca305401f81eb13be0c649b789d90d1e1cdc4a98b1d01223a9c4ee409196760c64347873712b224944a98915054604fc4f2827f02a63054048805513ce1d9444b82111ebd1d9639a807c827f04bc08c81eb13be0c649b789d9054601d4a48838112a6256c58e890d0c522c7c09f89e114061d944ee4a03a3c641aa3b2d36f03d6) (ReplayFast.packedGroup 6 0xa464ed82970522278458f89df0b221e744eb8d9713a90a5e14889e100ea02b402a89dd13be276c18c91db052e270218cc9df163e02b402a89dd0eaa134c2c88c3b05ee0dd46dd896f12d225cc6668d2b1146243408f908b0abe15847a48d57084e11f42588d2d11a220dc2a54297852e42ea148c9bb13122c7c056805513ba1d544ef8591008a3aa446d8d2b15b62f844b78c3b13aa1ee418c82911646274c6ae89570dae23ec07689db17c60f744d183e31d9619d43324319815a01544ee898913be3aa42c887551a5625bc61d89d5055e1ee42698391078227846a78249063235741a68dbd11f51c2e43f89e08d071d843aa84d30b2221fa225c44b08e918f64238a068c77134c4b789731a5624342758c9521ea0122315c5d51622228c3ca8bd923b2158407c88928a97031405440ad815a277c4f3876109be2ed42c880c313ba134c2ea89d7073a451433988db1a56347c44386c10d862c444518a910f2a2f642b080f914e51506695839d9aa6275a061c4df001902b64ef89e70b22137c00689dd0baa152c05680c31eee48dc6d68a008187277c9b486f913ce137c00689dd0baa134c1f88761176a16444e9839d12d225cc58888a3121a1e443ca8bd90abe158424080f914e620e4054801901861a0c315439d815a4da426f800d13ba41b41ce843713760aac5ac439d89be00344ee89df13ce41b416f8761176a02b42ea85410e1626ec3ca83330c7a0b5c0e2803921b902b626f800d13be0e749b4869513ce27742ea8761176a16441b08af10f9e365c07b89d30ede1e443ca86d70666469412382410c7641b416f80ac8c77137c269863a815b34cc35a8721098212ec0128035015a0b5a3b7c5d509a616444be897b0f4e34ac5ae84eb1a6641b49ec92c3008a3af2385c59112f6260448689d50c52049c75e45d9937630ec4ea454b93be0e742a5870b13be0e742a593690a5e349c6c789e709be00344ee85d50ec22ed42c8898913aa17640938b7519991c2e4ef936913ce4bdc52a454ba6d21a5426f8761176a365c38b85911376268c4ea867504f110de17b89d4873b1d842a593db086e277c4f384df001a27742ea876f04b61a6c3b08bb50b2209243e78d97234a1b5c3c8897d1a560e722a5c76f1816150221bc9df13ce137c00689dd0ede1d845da85910a5e152c4be897b1a562d747548c3b086e430c4ea4437981610da2a5c9df13ce137c00689dd0baa1dbc3b094f313ce14bc861870b0a96275243ec00d13b91dbe26f800d18161a6c4ef89dd0ede2ff41578cad10f726244f08df113b51fae57689e08edf26ec4ef89e713ba1a6c58d852f13aa134c4ed8dad0879152e12d88d48a83096c4f38a5513bd0e4635b88db11c234ac4388aad12de2dec12f876e86eb137c47b89dc834f19e42a5414581be05120a8c9e502a238844dd415193ca05440d387c3072227640d3887b1311069e04081a682a327943e1854115ae1a6c1ba8929137601844f380811c2205444e9437593ca3b9c3e185410e9a2b5c34d8375056916161e3858519191e9e4bd88f112fa34ac2c484eb018a1582346ce4517b229ca0fdc5250f9e2d6c0fd87488d072e6454346458a763632319c0451232239443e863284232adc56182108953149424b84a908d613ca254c06100aa0f3c4b142d980aa0d4c0e382d90d6611842e443cd80a22ac21e1cb4114850e4e79883788443001c1108b2d00d10cfe3d387a306aa1bbc58243198f4e1e8c377925281b30d4406c42719f5a1bec623414198e6256c4868abd084e22a2020ce7b008205043b98a8302ab017c72985008283010418e878325b601f45ed8be7079a37048758b6500ae3054144814113ce05549a9946682ab1b645ce414193ce05046218a44828315ec5f38c4318c2292a03ed2db1b8239ec8758b6500fa4d5c6b592f3070e015c60a407d9cf62a0c3668e1900be17341c390712a6644b2020d2db21d60f346e08b6518f201f4186827100824a445228a4b143228f436c85d50f222eb44bf857b127e44849ab40419b82277c5b290eb1b824b6c1e68e7b0d0631e403e830d04e21cdc4a88b1112b62434020857b1ad6072c18c877312b224fc0aa8925067e284c4ca81410db20a546f98644867f33f46504319942e290c4cc8b9d147630b47628df31f7a10843728a9280832d946e083cd18f201f4186873712b224fc0aa895b121a254c48a827125b643ac9ab8e390d6a03046cd8041142e290c5ce8ec5157a19641dd8a8a84e316b471c80b50fd505564e489cb1e7634444e38bdb0d6a2a3203ecc790d0639ec96d90eb079a37045b2807d02aa09c44e48f3b1a22271a138cb6521d639ec6e092db079a1a0c63c807d02aa38bc39b895312a2256c48a8875162224341388a17148626645ce89f514762d3c8ec829508423b1412992bf1d2909c66e08e7b25b643ac1e68c7916ca1a0c03e815506c209c419f80f71c5e004c34e80410d6a0e5c3c1857b06310cfe63589f282ab38bc0098a451496286451e85d5095a1b645d687910af625fc49f8c770e0e1ad410f8783063e0e4c34e9191278501f663c8683002643ac1e68dc116ca0d842d6807d1c721e0c06086b502aa29145258a19139a27dc36c875b18ee24f449c891712462c446d58d2f1c921e4c1e18e9482ab104c39b8959127e0cfc0aa8a8d13950cfe4f589f5067e))) (q (q (ReplayFast.packedGroup 6 0x356c0bc874d167e003403082772a6605a416d801f03ce172c1ac8fc90e2612f410e8414805f04f400180c30f9a24a40ae84df001a27746ad806113ce1d840ac86b503ae1d240cf802f093e07bc393824b003e172c7e441d7800601844f3813d01861f346ad892909be00344ee81590d6a057410881d700661bb41098723088a40d20aec0c31a4e137c001800d13ba161c152876100c22ed4269840f12f61f346ad89e7128e00fc68486b502ba07944b781691545079601182471cce07941998cff271108460018061018614ac26f800d13ba161c3e689291ab604f44f3876102b21ad40eb82130422274c4ea8d85246d084e01186408423134c6ad84df176a279c8948d252a66071479c824b007e1c8c35486d711b62c44433419f8186000c03084df001a27743e689291ab604f43b08bb513ce05640ae819f12fa1b9443341ef8186000c03087cd0e92137c0068929027a1d845da89e70dae1c4c082886702ba25f2082c1ef006217fc3288105291107be01a85fb1299079632384c3099100be09e800301861f3449484df001a018430e81f5005e27746ad89e702b2067c0eb849f1299067e0018061018604f43e68d5b183e137c00689dd0b0e1d845da89e702ba25bc4be906d10ce0774360819f078a4ce447088bf13aa0ff48be8e45090a2a4a0ebc00300c2030c09e87cd1ab6307c26f800d13ba279c3a3815d12de25f483682df09a62aa40cfc4d313fa10f4508415d93ba161c269813d044d05662c384d309be49bc684896f122e34ac27482e5077e0f1c1e28043219626a2078c035097a17ec9a140c3800603c43e88329000601843b093db01e204f400181e50186277426984df164d03c626f800301e21f340ae87410a56056443e415d800603c43e689bb027a1d8426f8061176a15140eb800d183e27742698587086e1db44eb896f078a098a0acc9bb1312161c4ea8e3f12de185c4ed413d8ec2000c0308ab327b503c63b0813d0007067c00189e0815b39fc0244003815a000c4ef80550d062772001c1ef01e202b4297941113aa277c2c880ad00aa2774269875502b21db44b78d2b01e207bc297941100062e040cf84eb007e16443aa876d12de25c449f89170d6e19bc108862302ba0a248b6828282bb16443aa876d12e224fc10886b712ea1fec26f876106f21bf40ae42118d6e19bc40c415981e2000c0f7852f1702277c056805513ba175c2e9819f09a60b7c17d82f915da19bc4b7897112ea34ac49f87fb0d6e16442758823007e313c798828110221c2438182890c46081c1bb400393be02b402a89dd0b22000c0ac8c95120e2d745764003931203c400189df03de02b402a89dd0a660aac0ac821315da1adc4b8893f13ae09441088d7d1345084615585330d1e1b5c10842138b221d841f882eb195505660788003015a1a3c4ea400383de02b433c89d313be067c078825b015a01544ee85910426189c62884ab04421d54269859112d2228c2af896f1a5613a41d68ef3100a1d54269859112d2228c2af896f1a5613a41d689650b221d5426989691146157c4b78d2b09d20eb441280030c76056431e422193a602b402a89dd0fc62752109c755120e2d7494441ef93be02b402a89dd163e07bc4e985910522084c1108a010c1a332c3f142218426277c056805513ba067c11089e084270a5c14889df015a01544ee875501e2067c58f81ef09a6164415585472512276c4b789731a5623ac4868212852f0a444ef80f1033e2c7c0f789e113a6096c4ed85910ffa06844fe42918ec2277c056805513ba1d54078819f13c2134c2c894110522151c43f4291815a277c02a89dd033e21ea110cdf1131107be0f7819f0ec202b402a89dd0eaa134c4ef85910e15084e84784eb0c52018c01f809b8232026a0f7c221033e03c4056868f163e01544ee84d313be164426f821305220a5c27584e9007e0edc14090dd050a447401181c503de1acc90a92791a320cba14bc19f015a01544ee89df1a560a5a110c0ad0dea1bcc01a835500aa03c43478b1f13ba277c10982911bc20b54110875685230af43aa84d30b220b7c894876d088e25bc4b489731a56228c48684eb09d227542af85610c1a2bfc1d684748443051401c8037022d084e07885470556094441d419f81e202b43da819f04261a546a88a8105220cfc110811521510a4607880ad0f6a084c6a8869515022fb437487b515420e3c37842218f6a356419f86950de223ec25d93128427084c05680f1033e1ed45f686e90f4a045437882210d96376c3648ce700a60dec5e3929e84432fb424684930f6a1ba43d2819f0d66528c0ef92870d1e1ea2109c0ad01e2067c3da85051d6a32dc33c8bed0dd2483471287a5041a084c8e886b51b1e274c056805513ba1d544ef85910ec227544d1898913ae1c3c3498127213633344b78975066e174c41887fb044103c64ef80ad00aa27744dd80f10eaa134c2c884df05220c6434d89e1108e0e440a9875f05660d1218cc5910a820a5e4b787ea852302b402a89dd13be2784786884681e326ec07880ad05223ad46a74291815a01544ee875509a6277c2c883c1114a21c44b788db1876354c33c898d23b627f2078c0ad00aa27744ef8b1f0522276c4dd875509a61644576896f12d225cc69588eb11462434275908b211e1584314870501e222946968e6b0a95) (ReplayFast.packedGroup 6 0x245443a8a850cb104164ec800d13ba000c0a88cd5056227544f2808113c20acc4d1822d055626ec14489df00ea279c27d8759059e0584342816b020a0af40a382f305ea07041e38c4f021620dc42a885b11e224347288927015107064ec800313ca020415982ab001a27844d189bb02c21a1432d89dd13b2000c0a889e5010227844ef8913162221b20a3c9bb1346276400189e5010205844f3875913c205444ef814704ea0954436868502c2134c4be897b122e441c79a88f11f321aec5e4410593b2000c0a8800d13ca21cc588810482d727544dd89d30dee50dc4af40c58566268c15889d5055626ec29f874902d62794062805503821f6c175857b04a20a5a0e0c13f0f9a0702062c16b13ca04fc15989a30562275415589bb018a070649789e082d705ac2d682ea82d714fc0408a8913ce278436c853f0e92020415589bb0566268c544831913ba27843428161051205ac16f877703822e5c4be8877220e309c13a41c18a7e1d243bb808113c20acc4d18685055626ec0b08a8913ce33bc88b83b7220e25f4082416b8a7e2a244f38cef09f60aac15889d50566268c3c18d6b02d60a9414889d3038a070469242a58a7e2a244f38cef09f60a9218cc53f16a90bae29f82e580a213f2167c9e70ec2054426f82cf001a3352167c3f1010227843b0815113be32ac485893f0db20e12156c08113c21d840a889df095a1d2429f853313b2276c0068eb313b90a964ed808113c21d840a889df0e921d3c54487c505560acc4f389d51376268c36c8f8b045a19ec45589d313ae0a945df89dc854b276c4f089a30cf608b44f386d9115621b44be816116323bd2148c08113c214cc38b8a8913763e2c4f34105810227844ee884513bd031604089e50006276414889a30a7e277409f91cf1aaa1d2469a89d505120aac3e689e71376277c27d85810bb225bc4b488771622228c0b082f71756210c13a873104aa15842af88c3018a1204082429793ae02044f2800313b214fc8e789d51aaa0aac4dd82f70e921f344ef8d3513ce0a2414889a3027e0584345880b0d861b0414b89dd09f616042ec8bab12de25a4398825510ee441c4518bc904e90a5e04089e50006276429f8d3513ce355414491cf13aa0aac4dd82f70e92275c14889a30d16058440586c10d861f344ef813f0b8e03dc4ed89d3160e4b2464981c7038a4d2c22d42918d2e3022145c9d713aa000c4ec87610df24f6c02a89dd0b022bb44b7897311d6243485d8d1513b60f344c4427780aa277403089df0006276497689e115da25d43fd8973121a25c449f896f1246245c35b853b13aa2624093813f171a253c4238d2f076e098c4d187970d3626ec5b482f7262e056c19982770dae1bd43798d87006a127c25280ed085244d41eb866684ef27544c4806113be049c02a89dd0b0240ca131c05513ba01844ef800313b24bb44f08aed12ea1fec4b789170d6e14ec4ea813f0ec224bc75b89bb0ef21c3a128c00313b214ec4ef813f0ec209444d1826313aa09dc02a92ed13ba27844978aed137625bc155805d122e47fc14142778ec2000c4ec826313aa14ec12889a3027e1d1414482ab1376176417b816112de245c43b8275007e058465d8f5e84c711548e693da84971d4c484896f12fa347c31387690eda36e422992c2847f528c7b6423b86aa0d4c01a86ef0d8e2afc24986b3059e1df2113c8390a95088638c8d59180d066602a86c70dd21cac01a8c2f2799041ea848198811b12f426187d329fe2b445a3810702722e9c046421d85f651b2109c52d02761eda108c4ad11110226044815083fb1bd471241ef869e0d4401a837d1af63a1a0f3c01b080a3a4c35c84ab0afe2c24313862f03fa175c0938d8083cb0ab46f741d792b624344a88b111be90726338916720c632120d9c12519990416808896911461d4c3ca833d17b21a3440a8839222602a42b040dd820a000c4ec80dd02ba2c7c27993ed092d0576082800313aa0bdc4f3875313b2277c4c48127199a15ec2c084fd09f24a5c4ee40dd820a279c4ea80dd163e05744e981b30af640444b9890d0f42277a0d9c75305ee096c3b084fd09ea0ccc4ef89891d4a276a06ec761020a1a6c3a487db13ce096c11d869b0e921f6c06e82170dd60d6c01a92c9047e071c0e4869b256a3a7c0d987250822106c9fa84fe8393458436a861915dd037627a84fd09fe2b3423585c901ba2ad20aec9e70ea60af40e4897b1c0d04164ea808983ae05745598c1f020a14dc3e6874d00c2279c12d88a703ca27740f3813d0af6022209ec2f70ea640444eb89a302c204f20f3c10502ba096c29b88a703ca27740eb8ab3183e01844f382f70ea6268c4eb8c33059231fc5e581610d8204f4808858d189e05644be8917196a42743f041e58a6e1f343a48eaf1e2e376a0ebc105033f14dc860815d80c24da20acce451f7a204209ec28b12de25a448b887712462c4484e826d1782391455c410580062762017c5e515b62f84451911f1ed23ae48ba855f07c62742001c00300c200bc9b440c38dee35e2017c003027a00bc29580c30a3614642fd83ea8187030c00180610f9a00bc295815d09be00344ee8929027a1d845da89e700760564082803307d600dc28a82850b9e0b7c8368969162212fc3ca8179838e5472082c52b0f9a041425e841482b31f3429589290076)) (q (ReplayFast.packedGroup 6 0x54466a89df13ba134c03889a3001626244eb86a1164e19845a989d481bb27744ef80711346002c4c48cd5242232544dd8907122202dc47887fb13a6158497182bf1d6d03164ea89e700e2268c005898913a61bdc9af8f7681131be4038800b21d62cea038c10500e2277c0cf815080e304140448071055e2ff4062864513c2276c4eb80dd02d6279206ec581106a22f2038c089020a002c03880dd0c8a2e1434d87970a760a244dd810b03262792085c9bb0af6276c30f80810f5a279c08589dd1866160c32f410b810214ec58f800b0ada06f4221803f00721dd42b9800508660c441118cf9105d0376005898900e2276c30f8b1f13aa049c4eb80dd010227842568781027a18b43968055120a4c744f340dd80e2276c4eb83e10016004c4c4861f163e275404489e5027e16042ca859713ba01544f3883513c21a5c06e82a90ce6221c41381b50dca054c709891711d6196428786c300ca2a4a06ec9d713ca01544f3813f001626244ea89bb05ee3a9419e833b0ce6221c5398e131522058c7e04071811215ec0828071031a125a044c1050016042c4f281a7030214940c689d7038226ec04480dc8383042c0d38181031a27940828b8b051627820c6c1050a4a06344f24181801626240d389d5024e060408589e5027e187c0828b1f13b618a4484890711d62d749ea87970bb1069e0c0861f020a0abc5fe80c50c8a278458f89db13ae3aac9ea41818216279409f861f020a06041578bfd0c8a27844eb80c5163e30cc5d68d4c818b0abc0828525018a2d5a0c0c10b13ca187c082800b03022c7c29281a701ba27ec15489ba834f042c4f281050c3e060458f8525034e12a2044c9d50216279409f800b131226ec2ec808912e634d44868d1513c1069e082818d8016069a0c0c181031a276a0d3c7971376064e13b80dc831b0414292800b13122754093810b13ca04fc30f8ccd05ee26ec1548797095227ea0c0c00b13122754093810b13ca04fc08285051866333431480550e1e0bdc48289e713762c4454c92b90941042e30f8105001626240408071163e042c3968c3300aa49f44f389d522a2519a085c00b1312041403889db0c3e2c7c04089e102d6275408581270f2e2fdc4eb416ba1d60412085c9bb00162624082807113b6187c58f808113c227545b481270c522424482887711d62c449ea850b0a122e1429d83e507c61eb44f3886d0346277446081bd007e431a082c00b13122764006800313ba27940a884d313be335408589d5020a275c0b589bb242217542b48b1e82d7276400689dd0006054466a810b13aa05ac4ef800b1312049c4f28081191202dc3d68cb313cd04164ec800d13ba000c0a88cd5021627540b589e5010227844ef84d3001626240828d150f5a24246448c7082d7000c4f2808113c205444ef800b13121a6c4eb861b0739042e4ec800b000605444ef89e5055e2ca4844869b034e042a044c69b13ae1a5c4f0800b1312275404489df0516049c25689e50216015409e807113b201141e28cd5174904f64ef8b1f13b630cc3c0410b8d36275c34b89e113ce0414526807113b5031634b82af1a520602005c00b02d626ec09e89d502161f3c8e680c50e8614fc0c0cb2927b505ae00589a10016017408580c50cda14fc34b89e1227213fc2bd8b83076e279409f9142827b0d8408580c50e86002c09e86970c8a27844eb808913be0a2c4f287ad00e2279c52689da827b268c062866d0216002c29f816b13ca04fc63f81810d6a27843da87cd0d2a04f44f340c5801614fc062874e82d70204350810b1346058404089e1045a1eb44f387c313be48ac005853f0db23a7435a816b10da181c4ee416b8db21a144be897f122e215c491893f0cb6064c44b8707076e00146c8410b801614fc7398bf317f21d244ea89a31376042c4eb869513c206044f28a9d02d5060609f892e82d7002c29f8bf913762fcc4d181611ce627543a4866d13a6250443c8aad1741042e005853f17e61d2408589e501020fc4350410b827e0fc408589df001614fc3a4866d17f226ec5f989a31ce62754350816b13ce015438f8bed13ba274c2e7822113b60f846dd416b801614fc3a4866d17f226ec73989d517e6268c09f8c7f0d6a0fc4085813d93be04f44ee818314d104f633685810279042e005853f17f226ec739808913a9002e4ec800313ca054404089df13c2002c085874d0a8e14cc4eb8b1f1d36276a085c9d90006279404089e102a2277c3e287ad13aa279c0068b8d020a1b644ee8cd509f6275c269875910da302c4be897b12fe260c4d1891712460ebc478893f0ff608b4697865b1762225c2b0855f1d261c1c35d818108ee0ec444a8804820b279c4ec800313ca02044f0815113be00344ee8cd509f6250a005c9d90006279408287ad001a0ac44ea808113c20acc4d1822d02a20aac4dd828902c21a1400589d305c2220435a8c488017276400189e5020a1eb415980810016275c35082ac8017276400189e50102278415989a30d0a0aac4dd8161020a1eb400689dd09a6054466a82b113aa08b414489df00ea0fc4085816b0cb6527448d891d122a276c595885d1276082c27781930dae011c00587031d26200435d8a9082d71a140b0822d077e051c42a819300161f843ff4147878e0efc48a837f1b562a3a085c68502c209540b8818d10aa) (ReplayFast.packedGroup 6 0x275497789e1024e345404781e70b06173c2e985d71e623d3c25c8376811f01544ee8bd115da049c04789e4810301944c4852313b62c7c4ef805513ba000c4f18c7312a625644a8895b12ba24544928be1121a1fec85c85e715d610841f1808125b627549778127193e37242bd80b70f06228416f839313c102de00189e30ce21ad4363865913c2316c6b3408fa5b62752032c00313c614d44eb867d1312000c4f1852109364bbc4ed805513ba01944f287b1072a08644e994370eba29b2032c52113b614d44eb83e11312000c4f1800d09364bbc02a8c3313ba04fc9c887f912a625644a88065124a2f8419a8aeb00d319a41029134801b05f402a89dd0006278c344800d13c201a496d89d514c229ac4a9895912a2256c4ae8915127e2f8448687fb011e14f429a852313120aec4ef89db163e3adc09392e30bce108467582df0c5a0b8c2bd8e3913a61e0c01086b504d6323c4dd82071bf63872047c00313c600344f0817d00d24b6c53089d514d625445f0895b00aa27744eb808f0d6a4b744ef90bb13b61a442938988811f000c4f1817d25b629844ea8a6b12b224fc4a98915045a1a2463a8cb913be26ec3d8821880d300344f0800313c61a2402a89dd13ca04fc68386b70e6e16044a9895912a2277c45f8be10a7214d4290898913ae276c619800718da24941f08aeb19e6396c19a88c0801b000c4f1817d00aa2774374800d0a0a149c29185211312385c4eb89df000e32444a9895b16ba20cc486808913ca04fc2c08da50eda4d0436186c1010a2a44414806913aa1ef451f40898dd21ebc54e920d03321e92006c17d00aa277400189e313b6003429e85351c2e3e944a9887501022d9499187af153a27544dd894113a502064a98b5d13be279409f807f9b4a018636082c0801b0154619800313c61a2400689890a722c7c030807193862542030c00326a100364eb89db0df2000c4f1868900aa277403a8c910aa225644a8861f117e24945f085e70016178c1f082051595002e02a8c3327e1000e005898900e2268c0018675001a279c02a806113ba277c03f89e5027e160404085250a76276c58f8c3313ae42ec059800711d223b40b8891511e222fc637855f18da3e4c464408180fe279409f800d13ce01844ef805513ba000c03889a301021ee4a0889bb02c2211c4f092ed15aa275c8e189db163e30cca1b92ce810300344f3805513ba01844ef807f13ca160409f8071134619d4001800b13122754131828b024e275c4f087b5192e1d043a68bed13b604342e7870f199901fe00689e700e2000c00587ad00fe14ec3a680dd04320ad203fc08113c200344f387ad00c2277c02a89dd000601c44d1800b1312275c35084991daa276a006c003001a27940a8808113c201fc292853b011101fe03889a3001a279404089e102a2277c3c3807f13ba21b44be89231ed2260c3fd8981121a13ec001800b1312023c2bd8d6b039603dc4ea80c525c63adc70580b7067a387417a89ba81ef00344f280dda1d6000a047c00d02a227943c3807101ba113c047940e81bb00344f2808113c205444ef878700fe277443689830ff625fc49f86d900e2268c33a800b131227546478c631d6d01fe00689e50102278436c800300e2268c005927d0b5a275403f853b1ce20f2c3a589bb056a3a743a786b5030501fe00689e5010227840a88003092e0222006c00300161d843fa800d0a6e1f3485f80dd114e1cd400687610fea1f3485f800b1312000c06e807f0af6125c4ed813f00e2268c4ea8bcb05922774619858b0b1a39745058a9281bb00343b087f50f9a42fc4eb80030a6e187c1f98071134619d40058949137637a44ee80dd13b630cc11940dd83f6125a03fc00d0ec21fd400580030a6e229c3e690bf0e6a277403f85cf0bca1f0499a407f827e01c44d189d5179600343b087f50016000c29b88a70f9a42fc4eb874d0c3e0fcc33a8989110e48dc4e9810d13b630cc1f08a0b223e22e4565400d80061d843fa813f00e2268c33a800b1312277c00689d70a761a5422a874f13aa363c15a82c91796049c03f89d3021a276c58f80dd0c5233344848907120a0bec4918b5d16223ae49ec8dfc81bb15eca23407f977a3de2006c9df00061d843fa813f0f0e01c44d1800b13120fc400689db0a4a125c0fd857b13aa363c66d89d300fe173c9b684fa80ff002c4c489d5024e01c400184970af6149409f815d199a2dd44dd400d800e19d41f088cf104e447c44386e51226241441788b91f2231b47488e1b076e25f47b38baf102237cc84180fd0af62b7c03f400393b2000c0a889df13ca02044f0800d13ba134c07b89db163e383c4f387ad020a275408580dd016e1882082c9d90006279404089e102a2277c005800d13ba03dc4ed8e0f13ce3354269883f158e26ec3af89d316561d7409040f7820a14bc03889a313b2000c4f2808113c219ec005898902a2277c0068cd513ba134c07b8361024e042c05b89d319661d744f380dd0f5a173c2eb85d3255e1e8c6458333043648a4971851d113a0f5c695892309d2199c1df8eca821701c400589671346276400189e50102278433d898902a2003466a89dd09a626ec3af81610c6503de4ec800313ca00340a88cd513be277426980710016275422786790ebe279c46d875901ee18aa082c9d90006279404089e1001a))))) (q (q (q (ReplayFast.packedGroup 6 0x82417186710faa274a0d6c003032600cc0f486e901be0d84074807100aa0ccc1a9820d279a43a4222939b08c2117498a87250f3e1a8ca80820100da00dc20682bb050206b20c9c0030dd238943d58193050e00d408881df2a021a8a0efc6e91c4a1eac0c98287006a04440f480df06c201540ef92790046117461b41df8dd21eac56081e90d664a2c1f581df183a1c92143c00303d2037c1b086e907d2124424586a30d661c940ef8b6c8327000c3748e250f5601c40c982871582145428f803b00da0c0424e84bb001a154a180c1e901be0d8437484890d621c943a88b6c850f1ba471287ab01be0d8464e835683271ba471287a301d201c406f871d00061a8c3368e250f560d8409f80550a2a32742918035081a12741ab82e313ca2d8416f819283a321d41b081d113f226dc4a089ce83a32d7402a89dd281a2c0c4f981d1139107a600181e90d6a03a403880df13c601544ee828713c90bce27e85010a46394a143c41f050d0aa65c38c72850f45c46d289f2847f03a44f241e985c61b246ed86b501d201c406f805513ba27941b0813f18e6254c48a8b5d0ed2098c206805f0ce21c5432c41e7948e28d450d80652171078e712879f1b65037e00180e901be278a074c6e903ce1ebc3638f3d18fa03a418f8287166103a63d78f3d05521b1c0f386e900aa03a419381e903c608fc61792ba85531b1c3d781e70dd24cf43be91091fc60a1e3d284612515061e34390e281bf037c4ea413785524ca206fc0df030e015403f89dc82133e6c313407f827e31cc4a98b5d13ca01fc4ed40df80e2277a03dc2050dcd01c637480710f761e92038c00313c619c41808ac113a61ba43dd893513b61ba43dd860b06660c0456085bb00e224d402a89dd00f615ec09b80df0a6a27642c389e481bf000c040805513ba135c26287bb0ca619247e48109261e180c06f8b49262a0aec35a813f056e254c179891522da0a1a09bc4c50f76150c3298649026e180c188cddb262901ee262813f13ca27543878b630faa020434c800f0a8644da038c93500aa2774188800300f601d44f189d50e1e30cc4eb89db0ce21cf482983e112ba01c43fc8d6101ea1fec2f1907710590c46001805513ba01ec03a943513ca278c3388a610e6e254c75e845913b101ee03d808180064bc44f1407b80060c4409f89db13c6275438789d31312275c040867120a60f844ac895100e21fe407a807b1ac222fc49289550bc601a46368eca8623000c09f873109ae28cc51a89ef140219c4978873d05ce254c5b188830ab60b1a180c6e90f7618043d142f392a650dc47942b5856a291a175c00300aa277451984d7120204fc5288e270abd0b8e00189e2859f01544ee813f0e7625445f08e3b140227142538184858b01544ee813f1452103472842bf876e46ba15ad08f14690ace3dd864e827f04fc4f242b18536267a157cc9f13390ab627484eb00863fd2155c003041e32f2154d32708d6083c8eb909522524aa20d6c9d313ba0aa4155873b055a06b44df42ad851e33b44c642ab80062914504899b139a2944146909a8553254c4ae8b5d0ff61a9462c9254854b17542be8cab121234ac6a942978eba1d6c45e4291824a32c2145c5df110d09f61d6844a84ef11bc196426b888a43a4230850084cf2a5c82c42639b4a1dac4e482f7140902c635580b105b503166b580c484a30a3c80b423b8e5e0bd4429826f0f1a2bfa0edc6870e5a44fc72b8c47078a45ac55581db259a05847758ed3100212b4a9c40d182c247cc58b826d01a2139a119c6270a1211dc5d942318ce20a3c12a90c702b646e495f8aff22b6458a111c671051e07240b1878f22c61f941d58662841f01749d841fb8f060b7c99d41f78f0607d65a582d483cf1ba43d7823b0f49070670e8e60837b0c343d9834d12ae1e9435388fa834f19c44a9891515b205844ac88bf10ea2c741e281a700120a549668c571cbd069e3388953122a2b640ad8163188e256445f8b1d078a100c1ff845307b6317c54785931cbe13b20cfc3c50ce23d94256916b157a254c4ac816102c6056c45f888f080612dc775932a831b080c44940cd83ba222c468830100320344066818c83330c1c1428281054205a20c9c6b1092612449e382da831b13c41e28272830f1ef456a4183863a29620c0c2ef1c09020e3e98ddd010505be5898a6a82d7092415083a082bb1b04548415184fa13f209ec13b0a72144c568936e82432f04702408b8116047629e8b3721e504361338c86821709246a340ef85c2094c147897d12f6260c43b8b8711061fec629826f0e720b149df837320ca0dc40c380cb03ee03bc5b7410590d208c207bc95117c2256449f8f4722de35947eb40dd8e7625443a98b7716722a4a062c4f909fa0f2c9fb40b792b624340eb8f191125023e5c381d702dd022601683468103000c107400d8006278c00685390a7a149c4eb8b1f0016019646c895b17b9003600689a300aa277400189e3131201944ef808113ae154433e8bdd12a6256c4ae8b8716ba24343fd808913ca04fc2c08aed1b4a1db44f086b50d860b7c04785cf1c4a18a43138f6703ea04742518810811f1ba402a89dd0b0204fc00189e30f461eac3de833313aa4bbc2ec81271a26015c9d6909f06ed022600189e317ba25743fd895b121a256449f895316ba01544ee92db0112) (q (ReplayFast.packedGroup 6 0x153a0c9c00319790616001854882e3000c15d41098006291207dc003141103a600187dc81bf000c15c40b38006292a054c0030fb1026600187de80ff000c50c407b80061542039c003146501c6001855280c3000c4e6405b80061a7202ac0030d45013e6e68bd91021012600186f90f0e01544ee86e900e203a409f80df03d203ec02d840d0e6601240398a4514a228cc4808a2700c21e740d9820d076e013c64640738f0e1ccc02a840d027e277437c89e500e6392c5118171143d01ce0398a2f0ce231cc5b0917f12a625644a882e705f60be41df83c711e224945f08c4f15ea20dc61a843924b901ce03985d3030e19c46398b611642254c4ad82fb05f20f1c130890d1f36344a039c185193e3af448389530c52189c39d836f0eda25bc4b4863b1a56228c40e93390abe30d421383ad1751018600187870e660154206813f13ba1be45228a5114662404513820d03661e7450c8699009e4ce41df80611212241c4758b5d11e22bac7f6880505d501860018627192a127c4cd8ebd001e23a4711842c809f236c58e8d2b17c2241c4b78aeb0c4e3fb47cd404980061e1c3998055081a04fc4ee804f148a29445198901144e26d410681b30f3a19d413c81ad189e20240d08837186a208402488db163a2b6c5f0890715ea0422024c003144e24045228195267201241df8c951ee200a2027c05513ba1e1c338873712a625644a8895b122a2c743fb892517c224340278a47146a367451489b7124e42e4575858521ea0a64615404f8ce2103409f8b6105f20bec16f873712a601845ae88590ed206144788b1d0e661b04627883724ba10d43599533050a00fc0278073085e02a202dc00301f603a403880df0df202cc02d89e3027e01544ee867118e6254c4ad891511e2074448682bd00f601845238a351b3a507431484d70abe158432d812504f901864a98b5d06c2098c61d89c500c2272203dc36118e625445f08959124a254c71b813f00aa2774253809915d601ec0d2405b816601544ee807101d2037c07d84df027e1e1c37c805b00fe31cc4a9895912a22d744928be113ca064c253809915d60a3c03d4193827e30ec054407f80060d8409f8a4514a22404a5d899b1c4e300a02dc2e3016601544ee807101d2037c07d813f0df231cc4a9895912a224945f0805b094e2bac04c828f00f601fc523407b80aa277426b8b5d0f0e16342c582fd0ce221244048c4f0fd224cc03d4099939e16044e4405b816601544ee807101d2037c07d819300a214f4007805513ba13f427f83cb0b92016c07182890132018c15a8361027e061453d82ce832704fc0f38185138a272485d89c0816701544ee807101d2037c07d81e9027e1ba437c80b305c6064c02e808b041e475c33882df02a61cdc4a9891504422d840f3d4e303cd08862bd8501076e196a0c9c05513ba01c407480df01f61be4171825b09be1e1c054820913c902a609f80a9148e367415740a9832628bc4cb867118e6135c14d8b6112a625644a88c6719a60bec17c88f1124a2f843608c4f15ea179c41b8c35126602a403d84390ac9064e0c989930ce231cc14d8127193e2d844ac895b2ab2175c2e982fb05f22494419890d1012313c317882110223e6c026820187f208120c9c4d70ba205c6639820d12a60b0498540b3800601544ee84df027e064c5228a51146624044da8e2709ae08340d681b3189e20dc05983e3217223a44758b5d11e2242442c8561164a02a2059c809115a19d426b90cd0fd205c405983c904023d7c8a08aea83670bec0d9420d8d824c2c67489071f05080686688091f3622b431383c9121e24220d6cfed14de3e420c9c05513ba04fc3c386710e6e254c4ac8951122a2d743fb892517c2064c2538aeb034a16042c6858b13620a647c88149101224dc0d6807b87c601ec79f41ad8fd2413c79280270dcd069639b895117c22bac4ae87fb12b224943fb8953122a291c4db85830afe42e4847829907c6413c86580fd22ce3b4a0c9c6710e6e254c48a895b121a25445f08959124a1fdc478805513ba04fc0c98a47146a36744db862909ae42e457a8b250c4e0a64092855f07c611248274193800619c41b0813f00aa2d8416f81930349067602b82828327017415595330d6609ac0b4843f0fe6140487983ce81f708fc37481e90402088417180e900e203ec02a840d156e04fc56080350f56415c2e780a3035a0b1415488f481f7000c038860f01f612ec24585150a3e01b42a940fb8dd201c40f48201041a064c02a80e90b86183c14380fb0a320fa4248803707a211c40ce42878c1e015403880e90b86064c100820d181a1ba40f48287004a014c0ced1291e720a049d6819d0e490a1e21f8471093a101c1e8423f84021ba40f4820d00ae01c4074823f001a0a0e5579446847f2adc2918b79288e0b6401a420d80060b8c074807101be0d8409f943513ca2ccc02a89dd16ba26ec5f489de840301c411f89df01d2037c1b082e300aa2774639895316ba1c3c58141df97ba275a0d6c05513ba38940f181c720ae0b7c35980a30eda10d45ef85628327000c0f480e900e2037c1b0813f0dd201544ee8193006606b43d585cf03be071c16a86b305be10d4222905700461dc4051803902d209ac141840d0512158c47a88ef170e25cc15b876d14a1077e06f80e900e201544ee813f13ca) (ReplayFast.packedGroup 6 0x3b8c862408782f6132a019c09d00460b8c34f81e701b2011c4ef89e10142279c33b85310a0a003c1f4803308564854246851d010e41744ec910f007615ec1274033813a008c171869f01b2000c9ed8c2905c6011c4ef802313ce03641e983e900661a7c29881e7001e12d44b6842b13b20cac235910f05e6093a06cc2e3008e2c7c4ed80030142046404e89e113be008c4f38361171a29944ac895112b62494588890d0c5a129417186d917620e0458688e681430b8c04e89e1008e008c4f3800306c219dc36c80a113b62c7c63440a185c61a7c0f380030a6201b4228409d8006079c171869f05121a640078249037226ec95a8dff013a138c10b82e30ce2279439b895305aa012c4e9409d8226138a011c2e30d3e079c00780030512008c124869909c61ef406c8c19037247dc198912e80470b8c02389df113e008c4f28581027e217a011c00305c61a7c011811913c2011c4ef8b8d013a4b6c4ec409d913e0b8c2be873712b62434602803a80470b8c4f0804713be227c011803f013a2764269857d09d62c744a98a64813b027496d8002813b011c4ef889f13ca160409f885f05c5008e02389df1376079c1448de51b5214f4298806313b2276c58f857d211e008c474813f13ca2c745ae810c808f0b8c34f81e7001e150c1448003027644ea01dc69f13b614c40f3800f07e226ec144873712a625644ad8915163a24944868dab00760274317849f08f212ac050804704d2347400e91630df622dc1df83e70cc5028627584f109a60edc44f842b1d5a279a04ec73712b624344a88b1112b224944a98b1d0d3e0a2408c80f5014200fc275872d09aa134c44f89e71e3205d444b403b8c520464050803f09d61cb42698cd11179008e171869f13b2079c14484d10076008c336873712a625444ad8b1d17c224342758e3d0fda18a401f80631aae04646d489d6804700ec171869f13b2079c0018289013a127c0118627121223ac5c387ed0e6e0fd44eb84e309822cc4089c2171821027601d83b705c61a7c4ec81e70006026c4f08caf13ae003c21683d70fda23644ad8a6481371f2412490ff0da22ee459881e480770b8c34f89d903ce000c144917f191a1f5c33688db163a2f844838e3d0c52189c0318119093e0fdc4eb8da9171a1f24124842521fd00c605a8358804727640f3869f0c3e000c24f9215004600c409784cb099a119c007803b021e026c4848f4906b1026e34f861f0006008c09781e7006213340078289093e485426584670076044c04b803f021e27646958c870afa0d6201dc9d90d3e026c031803b07de08fa04dc9d90512025c04e803f0072242411f8d2b1c8d008e30f9215093e27644f0869f051214142068023091a05940c289d7099e3d94233895b121a3d2444f823f13ce00e42ed809b17450596011848d13b2127c30f921513c210340f3869f001e02746828908813b27641448f49113e279c2ed90d90c5a15ec08c8165047d008e4ec849f0c3e48544f0840d03ce1a7c00182890a0a132c26680350866008c233800f047a464434084230e6e02744ad8039121a3d2411f440d8a0a187c031803b163e38f447589091e92189c2bd8358880f0c9c1274405817a0d5a200c9550fc10ca618c832900490ffe25e832f0c9d0ff656884c326850fe62e7835687cb0d441f243eb817a0d62125c5d504950f961a2802487bf37345be8a7285e70cfc179803487b71df43bd834516610f662c9898687a3043c05f43cd80720d621cec53d17110e3e8898808823f12b45e8838f171e047c1ce43c194d6256c4868959124a19c42be8b21077e249c0bac3e7116622dc3f281750fe10ebe5bc826b0a462b0454d83ab818a1b3c0fb439d9022139c63a4393895a2f442ab862e87231cdc2c38a70852312b47e987010e0e08941c883df071e175c40a880307260a440938ca52a710e4e317919f0b063cc21c8c4ad0e0e0894a278fd308020ff46528ee517a218bc2eb85d30b062a4a1c7c4ad0c5a3b14148406b80d600d21a7c1e70f7e0d3c11e8289201e1a7a1c2ca5f05c50dfe38184530e0d08d634383d881ff03fc102882c845f0c0427c417f845e08d200bc01702fd0a7e33a829e82931d540a4437d84aa2faa15dc731057506ce2cb81b280ef176c03b437b8eb62612045c45901150a0e3d9828286f315542e443758aaa17121b7c555088902fe2aa80be86b7155430943598aee27721abc57313b902f605e89dc86ab16ac4ee43538b5e27721a8c5b313b902d605a89dc817702ec4ee43478b5a27721a2c5b113b90cfe30489dc866f17e44ee432f8bea2772196c5f313b90ca62d489dc864f169c4ee43198b4a2772180c5a313b90bf622189dc85e718144ee42eb8882277216cc761027e3742167c761027e1db2162c761027e3372014c58700510856233821485831d54160429f80020a7a15dc72f24b90ae63ac868c82b31d640ac428d851a26ba15ac1f118a904c629a8130855f0a7461042ab8ce23212147c28f10250aa666b8c30850f1d6472241e180460782141c31d1a6d09f66bd8d4084f314d452d426b8b7e3efa131c04913cd0986942813e849f15c44ee423f8aea2772110c57913b908363ad879483d3017c1794053804a014c56991ef02d1000e001943483cf000c46541d180061aba0d6c003120106960018cce8343000c12741958006))) (q (q (ReplayFast.packedGroup 6 0x2a0bdc08102ca4254607828902f6022c0d38289010205ec0b28c0f212a03ec084807313a638b4589817e834f1e1c37b8b1f030a077c4a889db13be274c5888e2c830b27f44f486870eb64d620bfc08102ca022c0ef82e282f70c4c7f44165870a298407d41358db62c02080c101230504be094803906b20d5c22f8630825313f4280863508be093a089c5d714e504362eb806881ff0d1c3c18e390d9a02d4018849312ee1852079c34714ae38e2075c77b0efe07c41278d7306ad028617e824e813b04e41c483b881370c641948ad1048e1b2c32183a8812b06bc0d886990025020e05e82da808f134c39b857d187900ce05a835680470bf4197824e800b008c4eb82e313761a7c0018289000a00cc4f080830276011c19983a30f96279435b82e30d0e3d944a9891516ba02741328658808f0b8c34f8003010604ec01989e1008e279c002802313ae1a1c0f38289012a1f2ca9a821f048608f46b487850d6a2c2424f8c990c9e00d42e7832f0eb24d6204ac033008e4f6a041c2e30066278402389e7000a008c4eb868713760a540f3817d00060a244ef8f6512a625644a88b5d127e2c440418095027e27943ca86b727b2247c16c85e11c1a313a041c333010502563b082e30046275c01989e11376277c7b289511622256445f8953163a2454256804713ce001434382950d3e079c0be80031776025458f85e1185227641e281db08061e4c00486e11b0502561718f6512a22c445a7876112b624344ac88bf12a62c7448a8687195e2f449ac820d0af604640ed89d313b203ac71c40839eca256c48689511622256449f84ad0d0e0d840418caf17a2046406780f3073e087c58487070d761ae437081c0810717842ef878d0f1e1c1ca278e891afe05fa023c2e300662784002802313ae000c44f804713ca1ecc04189df1eca254c58e8e851dae2762041c003008e27943d982e300662784002869f03ce0a2409d95350746090c1a68d69286e02544e94047913e0b8c01989e1000a1a7c4dd800305121d8404189df02761efc1d1834d008e0bb44e940838eaa1604683403384c6008c4eb82e30d3e0a24002800303ce09246a389df13760a541b08bdd12a6020c881813f13ca012c4e9808f0142026ca48803301d702d407540a180060d8417189bb052a1a7c144800503ce09246a389df0046275c5ee8083220604fc4f2808f026a00ca047c951162217542c0808e80670b8c01189d70d3e0a24002800303ce09246a389df17ba254c4dd8083220627945ae813f12b624344a88b11052a0b641b093d9123e2a4442081291ede2564492868701fe028401940ff85c6008c4eb869f0512001400181e70492351c4ef8bdd12a626ec041910313ca012c4e9895b121a2544588829516ba0b641b0813f27b2247c548884102523dbc627889112b2249434380a126b22f641a180fd1ae2276c16a81c5038e009417980d985d6093a050c2e30bc23812041c2e30046275c34f8289000a000c0f382491a8e277c5ee895b121a25445888959124a254c5ae8b1d137615ec04d81191ede18a431785d50bc2127c0508c11027e020c4f240a180060b8c34f81350af6079c124802313ae0ccc1c680a117720d1c9d389d90dae2aac3c940a1827e27943c98cdf1a65026e171802313ae1a7c14480050006079c1248d4713be2f744a88b1112b224944a98b5d13760e7c1d483330f9204fc4f28b7d03ae020e48f82d91c09001601189d705c61a1c4dd869f00060b7c002809b13c202844ef828f027603644f38083027e2794a6c82e30fa604ec07f85cf25b2193c44c852d097a4ee44bb9437083103fe01982e281071f4c5988321061a2ee47d484c327be4c54892808281b31a7c001813b069e180c92984bd03de0aca050c00301420c344e9802313ae0b8c0018bdd12a62c7406c89e7113e2d9474289d881b30b8c01189d717ba254458882970d0e26ec001828b2062340440887ff034e036204dc00500461be402d403386664d62002c2df0046275c171800513c200cc01189d713760b8c0018b31061a50dc4e980951f5216fc4ef819f13b1025614b802313ae0b8c34389bb000602544ed809b13be067c06cc04113b1026e00187cb0135025601189d705c626ec14a83e101b223cc31f88dd012a248436d80fe81b31414011800300824ee204dc2e30d3e000c09d852d042619344f385cf0eb63342002c02313ae0b8c343869f00060d840f382890df2092406c8e8101362cc418f849f08ca119c6df91910dae00145e783e113b63b1c4ec83c5080622ec45c891515b62b646d1866481b3079c00182490046275c171868713761a7c4f280a113be0a3c09d87d30e1a25dc0e689d28143279409f82df05c626ec0018c7312a62d74025876d0ed6274c2bd85810d6a4b5c175835901760b4496486b2813b04fc6c489e4808f008c4eb82e300671a1c09f89e50d6e4062011c033013a2784023802313ce000c4ef83f105c64f6c598830d286e274c3ad803b13b209ac043cb1f19a100ee36c867714ca2c3c20c8cd112b2135426884830bc224940ba403385c602744f0869f008e008c4f381e7001e036429886770db24f6c019803b076e2c3c1eb8087085500ee04e802305c61a7c06c800327b600ec61489d880770b8c06c804713be02744f086770a0a26ec01d9163157a164c134815b09ce) (ReplayFast.packedGroup 6 0x254c03989511622220c1a38e070147518c3ad85cf14f619fca31835706723852039c07313cd00f64ad890d024e00f42108ca681171e5419981f680e701cc171407f953a15ec6b587770ac2071405182da80e7002c0018b2f00e6022c01b807f04d62a6c2918b4f06660eaa045c02113bd01fe03980210016000c39d8951162206c43ac81a7040e2f844a989bb13b6135c6e2810100f721247f2407380420d1c54e80e90d8e1e0c0578a9a806f279c1718073006e002c010800300f61d645978e0680f7000c3ac85d515ee28144f989c900a201ec170873912a6220c163855d236101ce17180370dee002c00283470116173c03989fd138227ac3ad8f5902de03ba039c00b006e0d1c04585cf000a1bdca1b8bdd0d0e25449ac8b11082624b43638783183607ea01bc03713cd013e10181d0807b15fcaac403785c6008401e8759006e002c001804f0a4e0184338807280f71a1c50a4073953a1ce44a88b110f2a0b94199877703e901ae0ad9112809f002c0108003153a03a4363803d0eb21cec4a88b1100d61e5419981f71536111c4ef80031376275c4c4873b12ba1fec4ad890d12a22c444ea84210d0e1d640938f6f009e313c0b191a1190901ae010803d00c317544ef403d806e00841a3808b067e0bcc1a38a9d038e03a40bd86c705d64b5201bc9e7007a00dc005806b01f6018403989d304a60ce484c406b807a00dc010800b00061cec4a88b110dee06c2028c0bf140900f61a3803700fe008400586c70f06358c1e7850109f2014403d4037806e279c17183471ad60c54010800b00062cbc0d8833303e900de03f802100161b1c3c18a9b05c602bc1ad89e700061cec4a88b11015e1d640d881a706661b5c01b84fd0a0201ec77f84651592071c16883ed007a1274035403780a201ec0a28039006e13e408b8eff08ca2b240e383ed273d02be17583ea80ff008400589e7021e01fc2bd834702061d640018b2f034e06c43c78d9480ff043c910802101d2279c76b877b0d6a2a0c06080e101ca036c3ac85011dfe2f4c09480fb00fe02cc03989d302120ce47ac84ad17ca25fc4c08889127e24342bf80ae825348844f386f726b1043e01080e91539040e07d807f0166274c08481ad042103ce4e285e51259038607280db0a023bfc1ac402185c616dc01090d70d6a459454180e518ca2af206fc8f301871d744e9406d953a0e745aa92d4804300842db853905c900862db806d0a6a00843e384c51f92194c0708fb080430b8c0368535001616dc01091f1007e031406f897d0186279a06fcb87171a4e42061d437000a51dc5c68f3b1e42102417089d28043279c625895100422c4403685350b6e030c062c0df062a031206fce39003e0312010cb1100da14d42db88ff00720d641ab82fd0b9e0cdc01a802113ce104c703402180421b52036ca7705c616dc03691f10a4200fc009800b01be0014910939112a621d407982df256a016c0da89bb1e1a09d2079c4f91ca61e0a036c00b00da279c002873b12a22c444ed87590bca519a036c00b000a1cec4a88b110b6e01b401089e70826381c2e7808b86ae093c01c83d480db002c002873b12a22c442db877f1c7201b44f384131c0e173c1ab80f3049d01b601880b51dfe18c41ab40218b6e2a6c0978ac51fc23bc41ac400b85c6002c0108fe30b7e01b40b2808b264648849948c0f0e7e25444ef89db17c2227c85d89d6817f292419c89f2811700847f185bf00da0b8c994808b06460c4c00586f7043203a405f86cd0b7e0bac127835917aa043c96492f88117303c036c02100da3f8c2df81f080db00847f1831305c6002c10c806d01d2022c1358afd02060baa045c06d00420c4c171808b13ce1bdc625895116222d3c4ef41038dee02fe0ef873a811701b410c80e900423f8c36683130dee16fc16f82e300160bac1e6824f06b2140427e85cf021e028c232807b02f60bcc0dd81a5260219b439d895d0ff6277c0458185173622141b9406d80420c941918131004201b453b8fe30b7e0c4c171800b244206bc37b873f12a22c446bc89e680db3f8c2df82eb079a01b2045ca0d154a267a036c5bf0a0204a423690e680430b8c04581c100ba14f4142820f02a6008499184ff076e19bc8b140218382022c107805d050a54cc29e821905c6002c0dc80210b6e0d1c6b585c10b7e03a427f81cd0ce20794036803d07a202fc28e8103081507060108d6b00ae0702010c02103e30034a2341ef961619720f6cb2f036106e6199912d0ded069e87787910baa28ba0bfc4d70eb206c42f2904082ab28bc0dc860c81170b8c005815501164c8c91085b70b7e05fc0d3873f12b624341a3857b13ae27844ed901b13bd079e39787310ac905fe02b8155038235aa045c1551ad608642df83470b6e0b8c00580e902fe01740458b67039a069c37b81e58e7e077e4a88b110362279a0e6d2f3038a0aa4375836f02f505fe0aa85b7043203a41a3857b05c6002c0bf86f70e7625444ad8b11121a277c68d8b4f03da18a20e0c28502ce06920dcc5d10baa28da010c78304321b1c0748e3900be008494a41b1969e4244517416580ba05920aac78302aa38e20d7c521288d069e1e7932682ff35ac6068057034905ee96492ba82cb0f2c56e400b80160b8a045c32316d5002e0bd808102ca42546078b1f0116077c4a889e717c2)) (q (ReplayFast.packedGroup 6 0x13e0808089040e013a036c25305c23e24629405189a61624888401985c6279c00c805100da1d64828800b0b7a50dc0398a7f13b101ce0028b4280db1f1c193832d01d5014600c9051000a1cec02889e700321bdc4a88b111af21f1c1938f3c80c702ec19b835680a316f400c40278d0e275a00dd0291f39006617189d500320a64013828913c201b45c6850507e2187c00589e7000a0e144ec80511506018c36c875909a6006ca3b89d312fa25ec4bf8983122e248c45288f1127e1fec44b8bb104ba005c03f80730bd6029c728407f8eb217a423e855e80e7095c89a8175044a0ec404980a503cd006e1898bc500fe09fa00cc9d513ce00644f086f70a9a2c5200cc9e7004e01cc0368b8d13c20fc430f800b0e722544588875912a624546fc84b3050e20444688815109e2564492893f0db227645d884d30036006447940a386ee07541b9401b902201ec00d80b280ff059c6b4402793ce009c17140518102520c1c24027804e01fc051401981a2006402840a3993651da03fc9d5004e2e34973873712a22c440058f850e6e254c4a8854d00fe36542f285ed0db213444fa89550dca29cc4638fe50fca0efc40790b11579024e1bf80de80f729cc4088a9109ce0f1c697406794e6231c40a84d1122a21244798fe500420efc859880e80570cec1128817205a0dfc182402785c60af430f800b0ec2009c4ff8a0714021a04268873712a625644a88915163a21d44928b1117c23c84877807b000626fc6d58af91d7200ac5738093111a056c2cf8e28805713443c98e770319009e05a80f31e5a278403683f10c3e1a04532895312b225444ae891510ea24fc4928b1100ce271400180e10e5e1d64741866315f2009c015835d090611dc27387991fa61c1c42583650e21009e57c89250d02198c3fd80a3004e0cf43cc80f506ee107411684e7109622c40bb800107cd028e57c80a30346396c2f888fd09cd028e34080a281c3245434087931bf22fbc19e8af9178244d40b081471ebd019e5f08b1110ea2c7448a868100da0fc430f90ef21b603ec397888d000601b41f8861f0ec226ec26886811bf63a0c40480e10b3e20ac8688c3f00cd03ee58890db09a22c743408d491bf200b4408885111a203ec00c84af1fa623cc5d880d1829e05da05acf2d19362e5c03d40a394d6254c43a89151022034489a91b9014641e203dc313064e38e405a807b0daa3784197803481cb0efc53a40b391a202ca036c06d05c5018e193806305d61f9a06dd09707c209c2036c9e713aa03944f08f2d00da03cc910823712a625644a88915163a24fc4928b110a0a0cec19e861f0ec2275c1e2810901b61e44724881a80db488419d833d001608dc03680f312a2256449f8953163a002c08189d682131d6426980bf0f221d8c2f48b928207276c9dc83c51f9a1d8c40880fb89ce105a079c00b13b103be19b803480db08dc4a9891524421b7c40889d913ae4ee41e2876300d90396796823712a22c4467b87930f321d644e985cf00f5038620b8f310d76037e7ce870681b7223439683c515562b8462340b389ce02ca05fc4d3198d02ce2578f310e1101fe4e9875b1add01ee193840480e70cb4193806306ae0bac05a8a9b1c7101b62738c4680c70cb42034051895e3f4a01bc04913c1008612a87e8801f4624517400b85c62754007800b286e008400180371376227c26f8049171a1ce44a98875110609444ef80630e5a136c028406381be227a028c9d305c2314c204815b22261f84431881d11f215742ad8c9f1871003e1718037001e0ebc4ea800f00a2149c27b4051806e4b4400580210006003c4eb92210e72254c4ad890d12b2249445f893f113e27844ef800d131206a41488135024e1a4468a83d70dba047c1c98559066a0432007c2e3001e276a01ec15b22c5003e01b92d1171a008401e800f00a201ec4ef89d50016000c39d895117c200dc44f84d70a120f8c4a9872f12b624341f889bb09be01cc0068cc302b605043f084e6807b00dc00580030e76254c03d8051113e135c478889f00fe0034062400f8042002c001873b12a22f8401b889f09ae014428483d7137601ec4ef908f00c6256c486895310ea0fc49688a0700e602cc3978251153a2e34575803d133214f40368b551da2330c2bd8d6b0eee26cc0a98c050c4e07140078119093e07cc04f81ab086102ce968889f09ae142448a83f1057a137c4248b8d07c6106473687e10afe313c0b18c2281470bd4273407b85c6002c01b92d10006488402889db0e7225445f0889f09ae4fc2039c1250b063012028c021163d00de4f382e30016000c597800b004201cc01b90150eb2000c2ea8af7140a27cc4e480510ce21ce44a9888311e615749df4037806e01ec291800b000601cc1a384fd007e028c39784130eb61b1c4de878305be0ef2051c0a30016000c0398b2f0b9e381a051c03700f60d1c29184fd00720d5a03dc00b0042000c039873b12a625445888be101461d6407981b1034e014403d89e91402094c26b88f280f7081c3c787591eb20a1c4f790b909ae01ea051c00b0042000c39d895d0ff6256c486895117c22c444a9888310ea01cc01b84df0ec20d1c051892d01661cb4397841313be1d6c36389ef13d21e0c285823b04a20b7c03185a1168a09bc08c8127245a00fc122898a8167002c01080030e76) (ReplayFast.packedGroup 6 0x10603f803180060c343c18e3900620bf43568977207100fe4ec823712a62c749108041007e26644cb82a5131d01064e489cb054a270201fc4d31d52070c966403380820d1c019803f00320144002873b12a22c4403d8b1f00a2001439d89511622024e209946680f7104c29184fd28ce00e41fc404180820146001831d054215aa020c0190066001439d89511622104c03094668067000c03e8003061a01041a380ff006638e2020c019000a1cec4a88b1100060c3401f804103620ccc0fa81f7016238e2020c759000639ec18680190a4603146b58773011617549798a4306662c5201fc0410005006677380028017134c6ef400385c600fc03d801900161d8402480031376227c4ec89d50e76254c58e80bf00a2134c5c6895b121a2564492887501261cbc4ef82510afa328c493801d09d23fe449883bf190a1b146288d6681271cec4a989151092277c5c689e10afa37ec687407b85c600fc00c80030f62227c3c3800b00922e3439e8959124a01eca1b80c30126374c49a82670dae2e7c64e4093971a1cf43998e42811343c44f6407b8f620e5203cc5d3022500fe171803f00f6096c005808913b2275400c8049113e134c0c389df14ce254c4ac895112b62c74492890d09d213ac49383bf13c22e344e98c510eba255404985050fca05d403c866281272c7c64f90f5015900fe4ea80f300f60064024889f09a602240c38313152a2a5c04985050416078c94c87ab171a00d41998737164211cc4a9895b12ba0f1c58e890d0ff613ac01f90710502054c14489df13c20f0415581c90a0e2c3a049c0f300f60064024889f09a602240498a6712a625644ad8915163a249448680bf09d213ac49383bf007e41c40a98b8d13c22c7c62890f508f6359a049c07b13bd0226079801900f6332444f407b80321ec416140738afa00ae2ea84d30eb2254c4a8895b03ae2c744788b11121a0224274855f17b23ef41d689d080330b8c4f3802b0032002c036c9d9221e277a015c2e313ce0064039802b0dee275400189df0a9a1cec4a88b1112a6220c43a94771b9a2df43728a7313a6218403689ba805700ac4ea40478ce21cec4a88b1112a647645f79049083100ae005801900e6000c39d895b121a254c43a8b1d122a00ac37c876100f61cb439789df01261e2c3c6833b1376276402392bf011219c457c8a911da646e442680b28127006403d89df0e5a00ac03980030e7625743fd895310ea2c7437c876101e626ec3388e570392011c7698d1c80f7002c00c807300061cec4a88b1112a621d458e89df1b9a2764049833b1376476440a8a73008e19c45f78f2f1cfa23cc0b1807b0041024e3ca85cf080a01fe1a88345004a2a6c0e2808280e7275401580930a9a00ac0498c7312a625445888e070032002c01586f90126276437b89df13a61b1c2e785db1bee0f7c03f85df0bc21fc445b881110d223cc0398fe30fce15ec1a8802518e63cbc4ac895d124a1fec05389a302ce297405240a7853e055c8b540a5839605f40b380a303360f1c62e407f8e62095c3f28c730ce20efc03989530ec61f9c58e807e81271b1c05e8313178a0b6c1a883452a4902262c78ace80ff15ec1a8834509d200940e58ff480f70efc8b14073868a0362015c2e3003203a44f3800b0ec22e3401589ff140a281c7908737221e254c4ac89512506245443a89251622000c4df8bb100ce342ca3a87990e5a2b9c1018daf02b60584426817680cf067c39b8953122a36ac4ac892517622544588893f10ea2c742ef85e100ce1cb43ad8ae7227e056c03d8d0f03f2517a033c5e10bbe1e4c01d820304a6224a023c8e3227d00ae3b0800b0032279c023800313be2e3403f806713b21ce44ad890d12a22c444ac893f170e3a4c0528505014e1ce44ac893f1d26254c4ae87fb12b624344a88b1110ea177c2f080730bc2177c39c8959127e3a4c4a88b1119ee254c48a895d0ff6256c486892515f2225c00b802b00f629cc3f88093116e12b40e983b30ec5019e4ef8b8d0e72254c48a895d0ff6256c48689511622256449288bf10ea28944e58af900ce14140448d0b21ea068c118872f111a4afc4068ed310a202ce8f9817681132c3c43a8b1d122a177c044872f111a076c11d92bf15223b4c45981d3257902265878b1d17de1e4c6fb8fc31e5e088c89f8e571f8d019e512873912a22c444ac8925078628c40d18eb900cd01fe4f386d9008e00644f38f3b00163e1400189df171a1ce44a9895d0ff6254458880e9221e01fca3a89f50a2e0d441a28a9b1bb101fe37286e30bc21e243c78bef10a6072473e4067a21e1ce44ad890d12a22f84588895310ea2c7448a83c314624de462090f51cae019c39792bf1f360222033cdcd00cd011e5c6801901d2279c005928300fe011c7c28d10808f44242bd82610e6e25444ad8b11121a3c6402340a78f320dac87a833d067612945c940a5803203a44f386810e6e34445c3928300060294340873712b224fc749895b121a029c3cc90f5067a0cec5c940a78d021cdc4ac893f1d26254c4ae87fb12b6243443a85e11a7201ce039823b0f1a3cc467040a58bbe12941b540478e6e254c478910904c24a0c2bd8dcd15d217540238e51044e0ae2049cc5d1dd618ba044cc5d0c5901fe00c89de80e71a0448a8dfb163a37e46e6902117de29cc73e8f2f227d)))) (q (q (q (ReplayFast.packedGroup 6 0x11e00b8dcf05fe0cb45b180bd00e5002600b86710e6e2564492895116223ebc5e0895316ba247c45f83e1008a1364334873100c2381440894fb1d96011c3ff82950011018600b85ef26b203f46b8403f807e276202dc01710923ebc5ae891f2582012c47885e51b9e42446278e051cde1f841d88510807b136401e4047802e0bfc5b180d3081100f600e8c4f115e1f841e4803c808b005c338873712b224944a88b111f5e2f044a98b5d123e2f8443a88491cee3f94702850d00d220b40b08293214d00fe4dd80050ce200fc00c40418a521314a8a865317ea062a01fc0170e6e254c5f780170e6e254c5ae891f122a3934a918c4f1dc610647fa901f22c500ee3e98e9704922a7c35a8ddb0dae4b2409686548033000c4f24017827e000e00b826300063b9c001801716ca060c01d803f0032005a01dca63002d006600187c907b61b4c5dc83e51849005e1718003002e1ecc00c82c3003200ec00180170f6646fc141889f00820dd4071831d003e09341448ae30d6a19bc4a28953122a45b49ff403b8006005c00c828315c60a8401d82b5004900ee0018017003246fc15080e6803327840208019002e277c0028b8d0e72254c00189bb0f66227c3c383610c221ccc0de943701122c74754857d0076276a020c01725b6000a01dc6810e6e25445f083dd12a624546d58b1d1cae38d44ad890d12b224945908bfb077e17746b34017802e279a018c759034d005e4f08003002e00ec1518091063a1a0401880750082016c0228237008e254c4ac8951122a22fc588902113a627644eb8fa320620f14256881108061ffc00481891dbd016e0208003002e00ec1518091063a1a04018807514d6254c4ac895112b6245458e88bf1622243402280472042274c4ec89d71f4640c41e284ad14e6204420187ff0012057c77591af09e218bc06584e6808f1cb43ad89ed13d645ac8e38234808b000c18e936e808300644ef403b803200c40028a6b12a62544588868110ea277c01d89d3052e26ec4ec8f011f4640c48108bef1cfa0ba40b18d3c807700c400b80030032104c614800514d625445888b1f28cd00c64f080170032000c0188045000a024411b895312a200ec5888040808b00c434082bd002e006400183610ec229ac4a98951122a21d458889df0082268c4dd8161008a016c4ec8ae70db2019c668404594d625445f08b110d02000c1b08759096617545a78bd9112603f484789db185227642be80b68083000c18689032a6640dc1998b4f010500ee4d889150006024403e8903142a466c511403180060c3400b8019008200c4002809100fa08dc4ec93cb12a2134c01d857b030e2852018c019008229ac4a88b1110da277a015c2f3008d005e4f08019005600c44e989df052e01144ec80871c2e29ac4a88b11052e40848188fa3102a22d4539898913462564492893f12a62c7448a866f0a0a1b6458a8bb1014e3a4c00b8f2f07b23a52022c01913be00ac70b8a6b12a22c4401889d3052e40848188fa3102226244ad890d12a62454001866f281e0c740228b1f13b601841a387831c721ad402f91b30a0101865f0842109ae423c273895511821c1432b404580060c7404985d5068e1e0c0f48e388077134c2be8afa8063006401d804500c200c2022c9e1005601c4337873712a62c744ec89bb1312268c0228b171a4612dc8f940738af60d5a038c03b0032018402d403b80e200c401d89e08063000c186928300620d441a28025038a4bcc16d838716e100ee00c803b005619bc39b895b121a254c43a891513be385c4ec89bb1312268c022816111ae431c32d847b1fe901c6015866f003200ec39b895116221d643ca8333007e000c53e92f30072066201fc03f13b100ee01d805b868e00c201dc00300fa00ac337937112a22c441868759011602c454140338bce224a015c9e1003200ac02d8071006629944a88b1112b224941f8817d13be177c2f08b8d13b2274c3ad8fa3102a213c36c866501a200ea038c9e100b601c4532405b8006016c1508019182a00e453e833300821d640308b8d26b1016e019805b13b2278400c800513be2e3400183610ec226ec36c806680b7016c002873b00e32544588854d28cd016e019801913b200fc020404781420d5c05d8034807f001439d807313bd00ae00c823712a22c44023802b13c2274c36c837a805700ac0238003007e0a8418e8019006608dc4a88b1112a62454038801300b601ec1a8834506d2009203dc78300a21ad42e7838113da311c4f5402b800600fc18e8019006608dc4a88b110eb200ac2bd878328ce1ad42ea81c3157900ae4a98b1d00f600ac4ec407b8f36288a023c003007e0a840098c1500722f0c53e838b00b6085c0db403f803200cc11b895b121a25445888953122a00fc020804713c201ec03f857b13a61d6c1bd8fa313be40840eb86fb1022436431789930246139a03fc033046e254c48a801300f61ad402d80031cca0e5c3c1407b80fe2762023c003003200cc01f807b0af60104002823712b624344a88b1124420d843b080a5008e277c3ad878913ea26f403389ec808f50dc002823712a22c444ef85e113a627844ec89bb1f46011a052c3810add01ee00c8033007e010403d407f988e275a03dc23712a22c4403880510b9e277c1c089f5137a27b40cf89ea80a3093c1ab91ed284d) (ReplayFast.packedGroup 6 0x46600b8302822f005ca934113802e050a087c0171781043600b91d88213005c73b4105802e2f2a081c0171b99040600b8df681ff005c5b040fd802e35ba07dc0171bf103e600b8d4881eb000c16e40f38006123a075c017066903a600b8b6281cf000c2fb40e380061c3a070c00309c9037e001949281b3005c0c840d78006068206ac0031135032e0018ca8818b005c8c640c3800653ca05fc00328d102ee00b925c816f005c64040b1802e45f2054c01712d5028e00b88f28133005c3c84093802e157a03fc0170f2901ee00180a880d7000c04c4051802e0b2a025c0170ed1011e00b876a807f1b0c0ae403b9d2e4ba40234009803219c40048051009626ec01f84df00d600ec521406b913e19c439c895316ba1faa028c049009700f4025800913ce000c00b86710e7225445888959124a254c5ae891500a2273c4e489bf016a373475d807080a3006437c8051002e19c439c895310ea2d7416c82ff140a2d8c016816100f50146338873912a62d7448a80b512a22c444ac8925170e01c40288a05067a2a9a028c0170ce21ce44a98b5d122a02d44a88b1112b224940388dcd13a9012e00c89bb13ce005c338873912a6012c48a8b5d016a25445888959124a23c4004803f25822f044ef82d900e200742f088cd0f2a03e402889d300d6005c26d85810872158a035c0170ce21ce44a88b110f2a0ccc0354051802e0024338873912a624545ae80b5009625445888959124a277c16c80710bc20d844798051002e00fc3ca8333286e01ae05e8d1700b70d540574051802e16043154021817a0b5c36a897705e60bf41104009802e00fc26f861f0012227c4dd867100a2024c39c8953122a2d7443a80191b9e00ec48f8a07029229e442886c11012008402d8a310a42252c035807e80430bdc33881611ebe252c136853500420eec50b409380a200fc00489bb0ce2187c26f87bf0032028c2fe895719ea012c04989f4814719c467a80190012014401f89bb113e187c26f80931462135c03f40938ce200ea03fc01713c21adc720405180920026004803c8077005c39c895316ba247c48a86b7058a39045bd876b037e056c06a838f12f1002600c8009007e00ec02889e680b7005c338873912b224944a984d7109223cc01083e31ac208140bb4051802e19c439c89511622254c37c817d00a20c0401689bf009627a403180bd06ae173c197879502f200d2016c0170ce21ce44a88b1112b224940308953258224545ae80b512ba1fec0169083067a463440380a2805b005c3388bc100c201c401682fb10de035c5b140518ce21ce44a88b1112b224940308953258224545ae80b5014e275201dc9e70ce2002412487d30df2006430f803f0e72254c01d805b060201444dd804b012602c44f7405b802e19c439c8953122a2d7405a8951162225644928bc117c209243e980b31376373c02d8e0501da17ac96487950666276c4e9807f27122cf426181c715c902d600b86c30ed6076432c40b3802e19c439c8951162225644928953015a0bc470f40ad802e2d74177867117824b047028e952155024e03180bd25920d5c1ac8637065e0bac12c407f8a42376c2dc8139061601f438d40518a420c04196910500a1011e29a8a9f276a4b22004c00913cd011602a80a4801300644dd8009007b000c9ed4009802e0adc4a98b5d123e19c44ae87fb12a22f845888959124a012c01f807f001200f44d289a7008e0bdc0398070807b14845ae8875122a05844a589d48013005c9608bc100c21be45ae891f0c3e137c0568161012614e46ea80710012280414689928013002401e8044815b005c5ae891f135a269c6b790111c0a2044082821c812721d45ae891502c23d7c4a583b71402016c117407f802e0adc4a98b5d123e19c448a895116222564492861f09be1f4c03f8bc1258202b4964809300aa029435a8ddb19a619646db80c10b3a056c12f84c7101102b600b852116ba247c07681330bfe38143268dcf060102963e992c90e421c8c25e8aba80ff005c37c8671056e254c4a88be116222564492804b0c3e2f0403f89a5135a016c0528009135101fe00b82b712a619c44ac87f712a22c4448a92c1124a2f043e983610df2012c5ae84df02c232e435a80b513de02b402a8a11213a01fc18080b280ff005c0b0891f1b9e313c5488c3510d610e403f818e815b005c48a81611ebe0edc9608b5d123e23c426f83f1015a373c0388c4f101217ac45888ad0f2a0a7c69080f92226159a05ac953122a05847af83b719721ad43e986f912a22f845888959124a012c30f805b060202b402a80b10167018c05e92c906ae1c8c1978aba816300244f540ad8602378a02dc4d700b5029e00b873912a22c440ac8c4f05f6387a052c7d30602018c88280ab065e2fd401a403380664242049c7d30125028600b87311cee3f943f88a731b8a23343f2843b0769022e0208fb90b6a1b2c123808b0c860e94964409380824ba4045c4c51d1e0102044c0170d7a162c669408786a600aa041c007010901fe00b8fa512a624545ae8efb123e373c3f7883d101223c443a82d302c24274003802106fa09b4889876724b901f63e9956b031501ee06980d504e9019e003895b106625445888a91101221044108067009901ce00b831680e3005c0904067802e04aa01fc03f05c5018600b86e52245)) (q (ReplayFast.packedGroup 6 0x24600281eb0025008600283070041005e05087368027004c5c6801913c21adc00b80190512024204acb8d01921cda009c04900250246002806f23323212032c06513fd016602c80f3053603d2046c9ab053a2642037c73716be011a009c013007901460348a228027005c00989e700de02340488c7313a6276c9dc89d912a62564028895081230014040845914c102364f386f7163e19c4098406f802e01bc5308081003201cc29692ef13aa31cc4e989d912a62d7475e8859065a15ec577835680e71164002406f803201bc07180df0ce203fa037c017010200545304065853226aa02cc2b11419005609b8004802700640028017012e01bc00980151c2e279c03a8091027a2d9c39b895117c22d3450f9189141d0056002801300de025c3e980170512385c4f38091027600545b380591a8e0e9c16f8ad1066608542618c4d02610166002813d0482091c01d832900b2434c0ca403b865e03ba009c06f012e004c4f3867100ca3a5c01d86b501590196338810d00c9004e12480970fa6005c144809513ce026c00984c50d3201cc6394013800a025c04a809b0fa619c40098737011a254c5ae804705be027411c409b800a09243e986b51d2e004c046809b066e04ba04ac00500de025c3e980170512024409e8b7302160c6c56883190986065419b831106bd01ce4a9895116ba2c4402382df012901be00280970fa6005c14480731c2e279c048852d0276005404f806f01e209041d483a705be2b4419982151f6902664dc829d133d02563949181074101ce04b8017051201cc4f3809513b20264338810f021b1cdc4a9895912a22d744928b1102b502662c382490fa6131454f81411d2e04bc36b809908d2173c199827d2a29025608682490fa614840b38151042e0252086c0050a5a04ec5b9810b021a04541af8ad10986362c7da4073812e005c144832d021a01cc009809b13ce001404b8013011a19c43e9873712a62d7469980470af60b7c327809d82d604cc1af821b013901ce3e98072821b00141fe810a815b1cdc4a9895912a22d744928b111a6649bc2c680ad13d9025e4e98c7313ce254c4ac8951124a2c444ef8b5d1ed640c4086818080ff0ccc03f89e680b300143e982a303fe04ec120824707fe0e8c01a8111066e025c0ca80592a15043e4f58e8b13d903962c3814881a719bc09040bf93c215ec162400993ce00244ef4017803202fc00b8b8d0e72254c5ae89e10d6e189200bc017093600644ef80bf171a1ce44a98b5d002e227c57680bf13c103465a68a24819f1adc52140cd99b21ce4064c95316ba03244ef895117c2254c5ae90bb0249032650b8aed142902fe0248016816b0f8457585e7028902ce5a689908143254c5ae815e80d305cc0ba4017802e0062028c91501462c445f081230ce2249475c81090c96340407280a0802f279c02880170ce21ce44a9895912a224545ae8925162202d408789d313b6057470280b313b101460c18005017e0c04a3780170ce21ce44a9895912a2256c48a8b5d110624945888833016a3ebc08789d3018a276c0ae8e05102a0bc442782cf01a60324067898913ae0f84157866900d203440a68050818b001429a9446817f05dc4e940b38b360bc41674073800a0a8419695151d2e0ad4194401793ce006400b89d30dee05e433889d900e6275200bc9e7017e05e41f989d313b2278430f86710e72254c96080b3002e0cb44ac88bf07e603140ac80131312026c33889d7078a45ac4d181571efa0334760409b800a1f4c1508249011a026c6f3812e82f705cc83691cb20d50566002832d0fa604ec151852d01361932062c005065a1f4c29484c502820104328812f0736026a05fc36113ce1cec4a88b1112b224944a98b5d122a05e433880b502b202fa039c2e70e72340c4a9895112ba03142cc8b5d16221fec1778f5919ee01cc2438370825f1ad49648726819b1f8446840178ce21ce44a9891516ba02d44a88121008e4af41788979077e313c2708016817f05cc39c895b121a25445888959124a254c5ae8b1d025e27b44f980bf0df23ebc8d4810d01d20334095881082f300644f3817902f6060e05989d282f700142908301288d059e00281671f72511a0a8c005049204f4150852129fe05ac5eb84c30b6a09dc0a8813318264e248fb809482f305e400c41778ce205da0bcc9d30ce2279c0bbc73912a62d74177895116222564492815982b2277a0bac581049505ce12d800482df01ac06b416581f627520b1c3091bad058623f802882bf369402585871445022625980891525018e0e283288047018c011803482bb17bc1a0820c80ef04fc8478e69180900264ec807713b50016002800882b702b4178858d291905665ae8f6b206201c20a4c5811445051e59a82ce81332e4404c41459596001c0b98f530cd5050e2ff81330fa61484289864d1f760e920a0c1330fa613142ff85290ca101964f789eb00ca462209cc0bd04420bf45ff40ab86a60092008c0ab0272376c3e98535220a131405593b515e6382409c92c9002209e4a6140d7a41a082c56081fd01ad002600482e2802f005c200408f802e023a09fc017179904d600b83908007000c1bc4131802e4d62097c003198904b600b81b28257005c0eb402f802e00ba094c01712c104960018c168247005c4aa4121802e334a08fc01717e1) (ReplayFast.packedGroup 6 0x5601e8025002a05f400786f9002e008c040805e802b007c00980150036004c007805d0102015c2318120802b005401e402d82421ce42bd8953057e13e200ac0250df2007c0be800f002600549c8808112a6245409085810af6195c1db84f90a4228140168a48803f1adc01b801e80bb01240b7401f803e278202cc29b0059007e007801f00b20202011c73712b225444928b1117c2017200fc01f02fa1ce44ac8951124a2c445f0802300b2017402fc02d13cd01760078013057a28344c68a0100673ef4030803280b3004c071804f80ae0432011c01f004a004c39c895b121a20cc4ac892501c6137c0be800f13aa00b44cf86c30d82013c07482df05f600fc404882100b2008c524405991a6049c675804d04e618bc1008078809f15ec2c08a490a42043a011c5210eca059c03180230009009600d8012803f05f40078013002e18e400d8059005a281a00dc027003e045200bc013001e02b4071805b017a027c079802505ae017c1a98494802b038c02d80bd013e009436a8086801f006400b89d9001e025403a8134801f227c4f3800f002e024400a816d0112268c5308959127e025404980a91e4208a200bc0170a72017400a809500ea02440358a610af60adc2818953076e2d7402382df0222054c0f74015812a01d400b807300ee227c04e801700e605f404a8075002a187c048800f01c2035439b806f12a6256448a8b1d127e22fc4929025009e02dc50680db06ba0be41b6801b0e1102de048800f012a1cdc4a98b5d01b201d40378b1d204a25445f08b1109a24f2407c810901f602e2027c091001e025444f801501c21cdc4a98b5d01b201d40378b1d204a25743fd895117c224542688013057a03dc05f8a0d009e2dec0e480b7029603c205fc09500ea0244007806f0e6e254c58e902512a22f8458884d12792042407d82f901b9027604a8075002a02440078a4f140e28c439b806f12a625644a882f905f6249458880fd00e102560078b8c812700544a98b1d12a22c445ae8091001e030c4ec89db022e17bc268816501b9022600789e080eb003c934401580ea003c5c680bf002a01de6ba88c5009501d600a80bf001e2e3400780750d6e0342035c091001e298406940178112024c035800f171a1cdc00b895312a2256c0678b5d11e22f8448680768127227c007809113ce022403580d5019603841b393c88113004c048800f00d60224530873b12a202544ad890d17c22564492893f12a623c45ae8b8d019a0fc403b89b1140a290c067835d022501de0078013057a16040928da5027e01dc16785d109ae031c41e81dd012611343f740959622227c04e89e70186278426e80cb106a0382044c05d00d6003c048801301be041404f809500b501ae048800f00d6004c00a80bf01ae03940078b8d012201d44f380cb2792175439b8131025a034407f812b002e0cec1b186bf011102fe007889f00790056048800f00ba00540e78a61017d003e024800e80cf05cc0334005997e001208ac56b0009014e029800482234714002410fa88e0012086c1990009042e81b8004820b04740024103988a001207acb510009015e02b8004809b05cc02640f38b9a0012078c17310c903be933800481c7303400240dfa7620012064c193000902860b992c2813f44a4002408f928e001202fc05f0009017602e800480f729f4002406384fe0012013c3070009008e13d8004803f0a84002400f8032279c03d8091004e008c5b38a610e7225445888959124a254c007801f1aea03a409081dd012201d45a6803113fd007e5b3809114c2004c031801f01d101ee011800f0a7206740024023804e008c03d89e70122298433882b700ca254c4ac895102522494588809114c203a40ee89d500630a1c018407b8122008c0078005002603147dc85b5061e071416a8d250dd60dbc40f40658ce2161c073858b13560194036c2c9020a029a011c005001e004c05e802306320ca489482cc803f0b7c05e801f0045018e009857b0047001405e8022803f018c16d400f804e024403a801f16ce01b40078b4d014228aa007c9e7000a009c00f8055012201b45308b670e6e25445f0807b0026275c007814705be4714a9982d51a4a1bfc375822a801f00142bd85812652003a036c01f0122027a00fc9e7004e032400f80750ce201b2018c2fb00e1007e0488a6100ea004c15b895312a2256c5ae8b1117c2243400f81ed0062081c3c789df13b636942c0808f09ae552c119401f800a01740e793270796000c79c801f02d1032604880af8ce2026a04ec00500ba43cc1a98355004a02f40f040278032009c04e8671000a116403a806d8e6e254c75e89d8804f001404e82a700ea01b40138a49143a160434380ff169a0b7c7f48a2a804f01b4013806d013a02bc0488075169a0282057c005054e3fa416f8027041203fa036c09d13ce0014048811d00d9027600c809d002602b60028c0d017a0ca4011c35900460bac501409d8122027404fc0270137004c05e809b013d0286338873712a625445888959124a2d744ff8a0f1446552c9ec8e4902060184702907b025902764f38699012201ec00980bd013a027e16d86d505ae2dfc3588220813b001400982df2252130400980bd0d920bac0578721044215ec36b85cf1185026e002801305be44a407f857b015d025e58e8b5d02f5))) (q (q (ReplayFast.packedGroup 5 0x41c15b895312b225444928b11000e003409480e903ba00544ff8031145500360328c82800f02bc002cc730026009c000800306c20084006807d0fa6001400b895312b225444ad8b5d124a2c44419804b059e1ad40ee8007028213142948035025e19441cc839b01dd001e000800306c200340078055002a02cc052808d145626ac50780ed1f7a001c0428e04801b1cdc00a8b8700a228aa002c01300420d84007857b0b0e03942c0858b0b1a26440468a2b13561f4c15b804112a6283c48a801a80071be4009800f0002000c08382b712a625644a88b5d0fee22fc4928b1117c200140068023003a187c008857b0b16031400f81012a96029a00fc00f1372267c51b80b5143900760118001001e041c15b895312b624344a88b1112b224944788013003a04a4074815505be05fc52486c10581007648a85810b1a28bc4d88a4901fa3e44038400d80b602f404f800d05b5001600180050a4200442bd810e800b004c00280030002003c08380110b02162c50289b100da2922008c001001e05c408380e905be0452006d5330191001602d80bd013e1b5416d802b038a02aa001c00f0002004c70b8017004e000c00e92c9006a003409486b500ae0014047810d2a66058c359848907050036009801d259200342bd858113be1f4c0088055014a31ec3658052803b009c1a58dc6801b004c013800f017a04e402b81968007000400780131c2e0d8415e8021003a04a407486b5001a1b0405080c1003e148c001810e803f003c70b82b7170e007c00982bd02521b04050895b1066009403489e6804b265c0418a14803f26e403489b0803b004c010800f1c2e0adc4a9891506c2137c2bd85810b16163408785230a4228544d88a49132e006e7c88066801b050c00680448007000c2358102801b1f4c04540018002227c006801589a6161c00982bd0e6e005407f8b2112a60bec17c8b5d11e2012c22b801d0fde233441e80bb075a0582006c00d13b1000601e801b001a007c0be86f9005a026c39b895312b224944788b5d163a004c15e80230016161c83680b105f213a40258457023200743f7800101d6028c466883d0052120c012401f807a141400d800d02fa003c37c801f2722254c4ac8b1d16ba23c4492802d0b0e134c836804b03ba3af400a8bb70162115c1568809030e028c1df814f116a047c334402d801e26444ff80591455009621c82ba803f026c00dc00d13b20d8439b89511622006c00ac73712a62d742c380150095006e0098027017a04e403d85cf00fd005e1a481c702150056269858700260af439b80ff1642254c0ee8457012d003600a8025003e003c040800d0059) (ReplayFast.packedGroup 3 0x34c472d8a911012044c1fd8a731042046c026400b802a2882004c01301ea0d3401c81630219001e000873712a624545ae80070012011c16f916d019100260029268800f004c001834d02c6013a002c049000700f4000800f00060014003800b00221cdc00a800912a625444c889ab143e0d84960800d005d00460078001145626e44cf8099146e161c9ce8c011f4a0f1c1df804312a625644a890cd122a1fdc4928be10cb23ca485a8aeb007e29ca004c00f00260af439b801512b225444c88a2b143e24945888be10065001e0578013001e000c002800106c2009c00b81390076385c00482b6800b000c000800f000a)) (q (ReplayFast.packedGroup 1 0x640028003113e000400780070012041c15b895312b2256c48a8b5d127e2494419800b0252011c6d2858b0b1a161c0738a25132226ac17c835d1a5e) (ReplayFast.packedGroup 0 0x2e30ce2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h53 h58 h59 h64 h91 h113 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have u50 := (R (R (R Z4070 u27 27) u91 91) u114 114)
  have u51 := (R (R (R Z4071 u27 27) u91 91) u115 115)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1126 7),Z4092,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1824 u44 44),Z2416⟩,⟨⟨(R Z550 u44 44),Z3589,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1974 7),(R u50 Z2658 50)⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1502,(R (R Z2168 u105 105) u122 122),(R Z2880 u64 64)⟩,⟨⟨Z953,Z3885,Z953,Z953⟩,Z1617,Z2332,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3415,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1168,Z4114,Z1168,Z1168⟩,Z1841,Z2437⟩,⟨⟨Z579,Z3619,Z579,Z579⟩,Z1412,Z2013,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨Z751,Z3786,Z751,Z751⟩,Z1523,Z2250,Z2906⟩,⟨⟨Z990,Z4032,Z990,Z990⟩,Z1635,Z2354,Z3257⟩⟩,⟨⟨⟨Z433,Z3470,Z433,Z433⟩,⟨Z1198,Z4139,Z1198,Z1198⟩,(R u117 Z1886 117),Z2475⟩,⟨⟨Z633,Z3658,Z633,Z633⟩,Z1434,Z2049,(R u50 Z2770 50)⟩,⟨⟨(R Z789 u72 72),Z3830,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1550,Z2266,Z3095⟩,⟨⟨Z1032,Z4051,Z1032,Z1032⟩,Z1704,Z2374,Z3301⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3519,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1275,(R u70 Z1940 70),(R u51 Z2613 51)⟩,⟨⟨(R u70 Z673 70),Z3712,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1482,Z2122,Z2815⟩,⟨⟨(R u50 Z860 50),Z3866,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1587,Z2299,Z3158⟩,⟨⟨(R u70 Z1089 70),(R (R Z4073 u27 27) u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u51 Z1754 51),Z2392,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3375,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z1139 71),Z4099,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1828,Z2421⟩,⟨⟨Z556,Z3596,Z556,Z556⟩,Z1375,(R u71 Z1988 71),(R u50 Z2662 50)⟩,⟨⟨(R u71 Z721 71),Z3760,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,(R (R Z2191 u44 44) u59 59),(R Z2885 u64 64)⟩,⟨⟨Z965,(R (R Z4017 u27 27) u91 91),Z965,Z965⟩,Z1621,Z2336,Z3225⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3424,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1176,Z4121,Z1176,Z1176⟩,Z1846,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3632,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1416,Z2023,(R u117 (R u113 Z2732 113) 117)⟩,⟨⟨(R Z760 u8 8),Z3810,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1529,Z2254,Z2910⟩,⟨⟨Z994,Z4036,Z994,Z994⟩,Z1639,Z2359,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z3495,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,⟨Z1207,Z4146,Z1207,Z1207⟩,(R u6 Z1909 6),Z2482⟩,⟨⟨(R u6 Z642 6),Z3665,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1452,(R Z2060 u72 72),(R u117 Z2782 117)⟩,⟨⟨(R u1 Z798 1),Z3839,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,Z2270,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z1051 u69 69) u81 81),Z4055,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R Z1715 u2 2),Z2379,Z3305⟩⟩,⟨⟨⟨(R (R (R Z500 u3 3) u9 9) u27 27),Z3545,(R (R (R Z500 u3 3) u9 9) u27 27),(R (R (R Z500 u3 3) u9 9) u27 27)⟩,Z1283,(R u70 Z1947 70),(R (R u51 (R Z2618 u49 49) 51) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3718,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,(R (R Z2138 u44 44) u58 58),(R u117 Z2834 117)⟩,⟨⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z3873,(R (R (R Z894 u66 66) u81 81) u114 114),(R (R (R Z894 u66 66) u81 81) u114 114)⟩,Z1593,Z2304,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z1097 70),Z4077,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,Z2396,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3382,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z1148 71),Z4103,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,Z2427⟩,⟨⟨Z564,Z3606,Z564,Z564⟩,Z1389,(R u71 Z1997 71),Z2666⟩,⟨⟨(R u71 Z729 71),Z3764,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R Z2196 u59 59),Z2890⟩,⟨⟨Z976,Z4021,Z976,Z976⟩,Z1625,Z2341,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3434,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1186 u8 8),Z4128,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1850,Z2464⟩,⟨⟨(R u73 Z612 73),Z3642,(R u73 Z612 73),(R u73 Z612 73)⟩,Z1420,(R Z2034 u8 8),(R u117 (R u113 Z2745 113) 117)⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,Z1533,Z2258,(R u57 Z2928 57)⟩,⟨⟨Z999,Z4040,Z999,Z999⟩,(R u1 Z1653 1),Z2363,Z3293⟩⟩,⟨⟨⟨(R u73 Z451 73),Z3505,(R u73 Z451 73),(R u73 Z451 73)⟩,⟨(R Z1215 u72 72),Z4165,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u6 Z1920 6),Z2486⟩,⟨⟨(R u6 Z650 6),Z3689,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R u57 Z2067 57),Z2793⟩,⟨⟨(R u1 Z809 1),Z3858,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1570,Z2274,(R Z3104 u122 122)⟩,⟨⟨(R u6 Z1067 6),Z4062,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R (R Z1743 u66 66) u97 97) u114 114),Z2383,Z3309⟩⟩,⟨⟨⟨(R u73 Z513 73),Z3553,(R u73 Z513 73),(R u73 Z513 73)⟩,(R Z1293 u58 58),Z1952,(R u51 (R u50 Z2649 50) 51)⟩,⟨⟨(R u7 Z691 7),Z3733,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,(R (R Z2143 u44 44) u58 58),Z2841⟩,⟨⟨(R u51 Z902 51),Z3877,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1609 u64 64),(R (R Z2323 u105 105) u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1799,Z2404,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3388,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1155 71),Z4110,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1837,Z2432⟩,⟨⟨Z575,Z3614,Z575,Z575⟩,Z1393,(R u71 Z2003 71),Z2692⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,Z1518,(R (R Z2219 u105 105) u123 123),Z2898⟩,⟨⟨Z981,Z4028,Z981,Z981⟩,Z1629,Z2346,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),Z3443,(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,⟨Z1191,Z4132,Z1191,Z1191⟩,(R (R Z1875 u5 5) u53 53),Z2471⟩,⟨⟨(R u73 Z619 73),Z3652,(R u73 Z619 73),(R u73 Z619 73)⟩,(R Z1424 u91 91),Z2042,(R u50 Z2765 50)⟩,⟨⟨Z781,Z3826,Z781,Z781⟩,Z1538,Z2262,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z1003,Z4047,Z1003,Z1003⟩,Z1695,Z2368,Z3297⟩⟩,⟨⟨⟨Z459,Z3512,Z459,Z459⟩,(R (R Z1237 u9 9) u27 27),(R u6 Z1925 6),(R (R u50 (R Z2563 u49 49) 50) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3706,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),(R u57 Z2078 57),(R u51 Z2811 51)⟩,⟨⟨(R u50 Z852 50),Z3862,(R u50 Z852 50),(R u50 Z852 50)⟩,(R Z1582 u91 91),Z2279,(R u57 Z3117 57)⟩,⟨⟨(R u6 Z1074 6),(R (R Z4066 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2387,Z3313⟩⟩,⟨⟨⟨Z529,Z3568,Z529,Z529⟩,Z1307,(R u7 Z1967 7),(R u51 Z2653 51)⟩,⟨⟨(R u7 Z700 7),Z3746,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1496,(R (R Z2164 u105 105) u122 122),Z2859⟩,⟨⟨(R (R (R (R Z948 u67 67) u81 81) u91 91) u115 115),Z3881,(R (R (R (R Z948 u67 67) u81 81) u91 91) u115 115),(R (R (R (R Z948 u67 67) u81 81) u91 91) u115 115)⟩,(R Z1613 u64 64),(R (R Z2328 u105 105) u125 125),Z3204⟩,⟨⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1806,Z2412,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3353,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R u7 Z1127 7),Z4093,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1825 u44 44),Z2418⟩,⟨⟨(R Z552 u44 44),Z3591,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1976 7),(R u50 Z2659 50)⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1505,(R Z2169 u122 122),(R Z2881 u64 64)⟩,⟨⟨Z962,Z3886,Z962,Z962⟩,Z1618,Z2333,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3417,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1170,Z4115,Z1170,Z1170⟩,Z1842,Z2444⟩,⟨⟨Z580,Z3620,Z580,Z580⟩,Z1413,Z2016,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,Z1525,Z2251,Z2907⟩,⟨⟨Z991,(R (R Z4033 u27 27) u91 91),Z991,Z991⟩,Z1636,Z2356,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z434,Z3472,Z434,Z434⟩,⟨Z1200,Z4143,Z1200,Z1200⟩,(R u117 Z1892 117),Z2476⟩,⟨⟨(R u6 Z635 6),Z3660,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1449,Z2051,(R u50 Z2771 50)⟩,⟨⟨(R Z790 u72 72),Z3833,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1555 u27 27),Z2267,Z3096⟩,⟨⟨(R u117 Z1034 117),Z4052,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u50 Z1705 50),Z2376,Z3302⟩⟩,⟨⟨⟨Z474,Z3521,Z474,Z474⟩,Z1277,(R u70 Z1941 70),(R (R u51 (R Z2615 u49 49) 51) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3713,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,Z2124,(R u51 Z2823 51)⟩,⟨⟨(R u50 Z863 50),Z3867,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1588,Z2300,Z3166⟩,⟨⟨(R u70 Z1091 70),(R (R Z4074 u27 27) u91 91),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u51 Z1760 51),Z2393,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3376,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z1142 71),Z4100,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1829,Z2422⟩,⟨⟨Z557,Z3598,Z557,Z557⟩,Z1386,(R u71 Z1991 71),(R u50 Z2663 50)⟩,⟨⟨(R u71 Z723 71),Z3761,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,(R (R Z2193 u44 44) u59 59),Z2886⟩,⟨⟨Z972,Z4018,Z972,Z972⟩,Z1622,Z2337,Z3226⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3425,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1178,Z4122,Z1178,Z1178⟩,Z1847,(R Z2459 u64 64)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3633,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1417,Z2025,(R u117 (R u113 Z2733 113) 117)⟩,⟨⟨(R Z763 u8 8),Z3811,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1530,Z2255,Z2911⟩,⟨⟨Z995,Z4037,Z995,Z995⟩,(R u1 Z1644 1),Z2360,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z3498,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,⟨(R Z1210 u72 72),Z4162,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u6 Z1912 6),Z2483⟩,⟨⟨(R u6 Z644 6),Z3666,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1453,(R Z2061 u72 72),(R u117 Z2783 117)⟩,⟨⟨(R u1 Z800 1),Z3840,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1563,Z2271,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z1057,Z4059,Z1057,Z1057⟩,Z1730,Z2380,Z3306⟩⟩,⟨⟨⟨(R u73 Z501 73),Z3546,(R u73 Z501 73),(R u73 Z501 73)⟩,Z1286,(R u70 Z1949 70),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z682,Z3719,Z682,Z682⟩,Z1487,(R (R Z2140 u44 44) u58 58),(R u117 Z2835 117)⟩,⟨⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z3874,(R (R (R Z895 u66 66) u81 81) u114 114),(R (R (R Z895 u66 66) u81 81) u114 114)⟩,Z1595,Z2306,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z1099 70),Z4078,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R (R Z1795 u67 67) u97 97) u115 115),Z2398,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3384,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z1150 71),Z4104,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,Z2429⟩,⟨⟨Z566,Z3610,Z566,Z566⟩,Z1390,(R u71 Z1999 71),Z2667⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2214,Z2891⟩,⟨⟨Z977,Z4022,Z977,Z977⟩,Z1626,Z2342,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3437,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1187 u8 8),Z4129,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1851,Z2466⟩,⟨⟨(R u73 Z613 73),Z3644,(R u73 Z613 73),(R u73 Z613 73)⟩,Z1421,(R Z2035 u8 8),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z775,Z3818,Z775,Z775⟩,Z1534,Z2259,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z1000,Z4044,Z1000,Z1000⟩,(R u1 Z1655 1),Z2365,Z3294⟩⟩,⟨⟨⟨(R u73 Z453 73),Z3508,(R u73 Z453 73),(R u73 Z453 73)⟩,⟨(R u57 Z1223 57),Z4166,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),Z2487⟩,⟨⟨(R u6 Z651 6),Z3690,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,(R u57 Z2070 57),Z2794⟩,⟨⟨Z845,Z3859,Z845,Z845⟩,Z1575,Z2275,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z1069 6),(R (R Z4063 u27 27) u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R (R Z1744 u66 66) u97 97) u114 114),Z2384,Z3310⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),Z3563,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1294 u58 58),Z1958,(R u51 (R u50 Z2650 50) 51)⟩,⟨⟨(R u7 Z694 7),Z3735,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2154,(R u117 Z2846 117)⟩,⟨⟨(R u51 Z905 51),Z3878,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1610 u64 64),(R (R Z2325 u105 105) u125 125),Z3198⟩,⟨⟨Z1105,Z4082,Z1105,Z1105⟩,Z1800,Z2409,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3390,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1156 71),Z4111,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1838,Z2433⟩,⟨⟨Z576,Z3615,Z576,Z576⟩,Z1394,(R u71 Z2004 71),Z2693⟩,⟨⟨Z745,Z3782,Z745,Z745⟩,Z1519,(R (R Z2220 u105 105) u123 123),Z2899⟩,⟨⟨Z986,Z4029,Z986,Z986⟩,Z1630,Z2348,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),Z3445,(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,⟨Z1193,Z4136,Z1193,Z1193⟩,(R (R Z1876 u5 5) u53 53),Z2472⟩,⟨⟨Z622,Z3653,Z622,Z622⟩,(R Z1426 u91 91),Z2043,(R u50 Z2766 50)⟩,⟨⟨Z784,Z3827,Z784,Z784⟩,Z1543,Z2263,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1004,(R (R Z4048 u27 27) u91 91),Z1004,Z1004⟩,(R u50 Z1696 50),Z2369,Z3298⟩⟩,⟨⟨⟨Z460,Z3514,Z460,Z460⟩,Z1269,Z1926,(R (R u50 (R Z2565 u49 49) 50) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3707,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2081 57),(R u51 Z2812 51)⟩,⟨⟨(R u50 Z854 50),Z3863,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1583 u91 91),Z2283,(R u57 Z3118 57)⟩,⟨⟨(R u6 Z1076 6),(R (R Z4067 u27 27) u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u51 Z1749 51),Z2388,Z3314⟩⟩,⟨⟨⟨Z532,Z3569,Z532,Z532⟩,Z1309,(R u7 Z1968 7),(R u51 Z2654 51)⟩,⟨⟨(R u7 Z701 7),Z3749,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1497,(R Z2165 u105 105),Z2862⟩,⟨⟨(R (R (R (R Z950 u67 67) u81 81) u91 91) u115 115),Z3882,(R (R (R (R Z950 u67 67) u81 81) u91 91) u115 115),(R (R (R (R Z950 u67 67) u81 81) u91 91) u115 115)⟩,Z1614,Z2329,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2413,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨(R u7 Z1129 7),Z4094,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,Z2419⟩,⟨⟨(R Z553 u44 44),Z3593,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),(R u50 Z2660 50)⟩,⟨⟨(R u71 Z717 71),Z3758,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1506,Z2170,(R Z2883 u64 64)⟩,⟨⟨Z963,Z4015,Z963,Z963⟩,Z1619,Z2334,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3420,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1172,Z4119,Z1172,Z1172⟩,Z1843,Z2450⟩,⟨⟨Z590,Z3623,Z590,Z590⟩,Z1414,Z2019,(R u117 Z2729 117)⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,Z1526,Z2252,Z2908⟩,⟨⟨Z992,Z4034,Z992,Z992⟩,Z1637,Z2357,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z437,Z3488,Z437,Z437⟩,⟨Z1202,Z4144,Z1202,Z1202⟩,(R (R Z1900 u69 69) u97 97),Z2477⟩,⟨⟨(R u6 Z638 6),Z3661,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1450,Z2054,(R Z2777 u53 53)⟩,⟨⟨(R Z791 u72 72),Z3835,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1559 u27 27),Z2268,Z3097⟩,⟨⟨(R u117 Z1039 117),Z4053,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u50 Z1707 50),Z2377,Z3303⟩⟩,⟨⟨⟨Z481,Z3522,Z481,Z481⟩,Z1280,(R u70 Z1944 70),(R (R u51 (R Z2616 u49 49) 51) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3715,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1484,Z2126,(R u51 Z2824 51)⟩,⟨⟨(R Z866 u2 2),Z3868,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1589,Z2301,Z3167⟩,⟨⟨(R u70 Z1093 70),(R (R Z4075 u27 27) u91 91),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u51 Z1763 51),Z2394,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3378,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z1144 71),Z4101,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1830,Z2424⟩,⟨⟨Z560,Z3602,Z560,Z560⟩,Z1387,(R u71 Z1993 71),Z2664⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,(R (R Z2194 u44 44) u59 59),Z2887⟩,⟨⟨Z973,Z4019,Z973,Z973⟩,Z1623,Z2339,Z3227⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3427,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1181,Z4123,Z1181,Z1181⟩,Z1848,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z609,Z3635,Z609,Z609⟩,Z1418,Z2028,(R u117 Z2736 117)⟩,⟨⟨Z768,Z3813,Z768,Z768⟩,Z1531,Z2256,(R u57 Z2924 57)⟩,⟨⟨Z997,Z4038,Z997,Z997⟩,(R u1 Z1647 1),Z2361,Z3291⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3500,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,⟨(R Z1212 u72 72),Z4163,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u6 Z1915 6),Z2484⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1454,(R Z2062 u72 72),(R u117 Z2787 117)⟩,⟨⟨(R u1 Z804 1),Z3841,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,Z2272,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z1063 6),Z4060,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1741 u66 66) u97 97),Z2381,Z3307⟩⟩,⟨⟨⟨(R u73 Z504 73),Z3548,(R u73 Z504 73),(R u73 Z504 73)⟩,(R Z1291 u58 58),(R u70 Z1950 70),Z2647⟩,⟨⟨Z686,Z3721,Z686,Z686⟩,Z1488,(R (R Z2141 u44 44) u58 58),(R u117 Z2836 117)⟩,⟨⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z3875,(R (R (R Z896 u66 66) u81 81) u114 114),(R (R (R Z896 u66 66) u81 81) u114 114)⟩,Z1598,Z2311,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R (R Z1796 u67 67) u97 97) u115 115),Z2399,Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3385,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z1152 71),Z4105,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1835,Z2430⟩,⟨⟨Z570,Z3611,Z570,Z570⟩,Z1391,(R u71 Z2000 71),Z2690⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R (R Z2217 u105 105) u123 123),Z2896⟩,⟨⟨Z978,Z4023,Z978,Z978⟩,Z1627,Z2343,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3439,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1189 u8 8),Z4130,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1852,Z2467⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,(R Z1422 u91 91),Z2038,Z2753⟩,⟨⟨Z777,Z3823,Z777,Z777⟩,Z1536,Z2260,Z3052⟩,⟨⟨Z1001,Z4045,Z1001,Z1001⟩,(R Z1661 u49 49),Z2366,Z3295⟩⟩,⟨⟨⟨(R u73 Z454 73),Z3509,(R u73 Z454 73),(R u73 Z454 73)⟩,⟨(R u57 Z1225 57),Z4167,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),(R u50 Z2560 50)⟩,⟨⟨(R u6 Z653 6),Z3696,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2072 57),(R Z2805 u114 114)⟩,⟨⟨Z847,Z3860,Z847,Z847⟩,Z1576,Z2276,(R u57 Z3111 57)⟩,⟨⟨(R u6 Z1071 6),(R (R Z4064 u27 27) u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1745 u66 66) u114 114),Z2385,Z3311⟩⟩,⟨⟨⟨Z527,Z3564,Z527,Z527⟩,(R Z1295 u58 58),(R u7 Z1962 7),(R u51 (R u50 Z2651 50) 51)⟩,⟨⟨(R u7 Z695 7),Z3737,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2156,(R u117 Z2847 117)⟩,⟨⟨(R u51 Z911 51),Z3879,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1611 u64 64),(R Z2326 u125 125),Z3199⟩,⟨⟨Z1110,Z4086,Z1110,Z1110⟩,Z1802,Z2410,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3412,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1158,Z4112,Z1158,Z1158⟩,Z1839,Z2434⟩,⟨⟨Z577,Z3616,Z577,Z577⟩,Z1395,Z2005,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨Z746,Z3783,Z746,Z746⟩,Z1520,(R Z2221 u123 123),Z2902⟩,⟨⟨Z988,Z4030,Z988,Z988⟩,Z1633,Z2351,Z3245⟩⟩,⟨⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z3446,(R (R (R u73 Z417 73) u89 89) u105 105),(R (R (R u73 Z417 73) u89 89) u105 105)⟩,⟨Z1194,Z4137,Z1194,Z1194⟩,Z1880,Z2473⟩,⟨⟨(R u73 Z625 73),Z3654,(R u73 Z625 73),(R u73 Z625 73)⟩,Z1428,Z2045,Z2767⟩,⟨⟨(R Z786 u72 72),Z3828,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1544,Z2264,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z1009,Z4049,Z1009,Z1009⟩,Z1698,Z2371,Z3299⟩⟩,⟨⟨⟨Z463,Z3515,Z463,Z463⟩,Z1271,(R u70 Z1935 70),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3708,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1480 u89 89) u125 125),(R Z2086 u9 9),(R u51 Z2813 51)⟩,⟨⟨Z856,Z3864,Z856,Z856⟩,(R Z1585 u91 91),Z2289,(R u57 Z3124 57)⟩,⟨⟨(R u6 Z1077 6),(R (R Z4068 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2389,Z3315⟩⟩,⟨⟨⟨Z538,Z3570,Z538,Z538⟩,Z1312,(R u7 Z1971 7),(R u51 Z2655 51)⟩,⟨⟨(R u7 Z703 7),Z3750,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,(R (R Z2166 u105 105) u122 122),Z2869⟩,⟨⟨Z951,Z3883,Z951,Z951⟩,Z1615,Z2330,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z1120 7),Z4090,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1820 u44 44),Z2414,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨(R u7 Z1130 7),Z4098,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1827,Z2420⟩,⟨⟨Z554,Z3595,Z554,Z554⟩,(R Z1321 u122 122),(R u7 Z1978 7),(R u50 Z2661 50)⟩,⟨⟨(R u71 Z720 71),Z3759,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,Z2181,(R Z2884 u64 64)⟩,⟨⟨Z964,Z4016,Z964,Z964⟩,Z1620,Z2335,Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3422,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1174,Z4120,Z1174,Z1174⟩,Z1845,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z596,Z3627,Z596,Z596⟩,Z1415,Z2022,(R u117 Z2730 117)⟩,⟨⟨Z758,Z3791,Z758,Z758⟩,Z1528,Z2253,Z2909⟩,⟨⟨Z993,Z4035,Z993,Z993⟩,Z1638,Z2358,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z440,Z3491,Z440,Z440⟩,⟨Z1204,Z4145,Z1204,Z1204⟩,Z1905,Z2479⟩,⟨⟨(R u6 Z641 6),Z3663,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1451,(R Z2059 u72 72),(R u117 Z2781 117)⟩,⟨⟨(R u1 Z795 1),Z3837,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1560 u27 27),Z2269,Z3098⟩,⟨⟨(R u117 Z1045 117),Z4054,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u50 Z1710 50),Z2378,Z3304⟩⟩,⟨⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),Z3524,(R (R (R Z495 u3 3) u9 9) u27 27),(R (R (R Z495 u3 3) u9 9) u27 27)⟩,Z1281,(R u70 Z1946 70),(R u51 (R Z2617 u49 49) 51)⟩,⟨⟨(R u70 Z677 70),Z3716,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,Z2135,(R Z2830 u53 53)⟩,⟨⟨Z882,Z3870,Z882,Z882⟩,Z1590,Z2302,Z3178⟩,⟨⟨(R u70 Z1095 70),(R (R Z4076 u27 27) u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1768 u3 3),Z2395,Z3320⟩⟩⟩,⟨⟨⟨⟨Z187,Z3380,Z187,Z187⟩,⟨(R u71 Z1146 71),Z4102,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,Z2425⟩,⟨⟨Z561,Z3603,Z561,Z561⟩,Z1388,(R u71 Z1994 71),Z2665⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,(R (R Z2195 u44 44) u59 59),Z2888⟩,⟨⟨Z975,Z4020,Z975,Z975⟩,Z1624,Z2340,Z3231⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1184 u8 8),Z4124,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1849,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z610,Z3641,Z610,Z610⟩,Z1419,(R Z2033 u8 8),(R u117 (R u113 Z2738 113) 117)⟩,⟨⟨Z771,Z3816,Z771,Z771⟩,Z1532,Z2257,(R u57 Z2925 57)⟩,⟨⟨Z998,Z4039,Z998,Z998⟩,(R u1 Z1649 1),Z2362,Z3292⟩⟩,⟨⟨⟨(R u73 Z450 73),Z3501,(R u73 Z450 73),(R u73 Z450 73)⟩,⟨(R Z1213 u72 72),Z4164,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u6 Z1918 6),Z2485⟩,⟨⟨(R u6 Z648 6),Z3672,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1456,(R Z2063 u72 72),(R u117 Z2788 117)⟩,⟨⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1569,Z2273,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z1065 6),Z4061,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R (R Z1742 u66 66) u97 97) u114 114),Z2382,Z3308⟩⟩,⟨⟨⟨Z507,Z3550,Z507,Z507⟩,(R Z1292 u58 58),(R u70 Z1951 70),(R u51 (R u50 Z2648 50) 51)⟩,⟨⟨(R u7 Z688 7),Z3722,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,(R Z2142 u58 58),Z2840⟩,⟨⟨Z898,Z3876,Z898,Z898⟩,Z1599,Z2317,(R Z3183 u58 58)⟩,⟨⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R (R Z1798 u67 67) u97 97) u115 115),Z2401,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1153 71),Z4109,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1836,Z2431⟩,⟨⟨Z574,Z3613,Z574,Z574⟩,Z1392,(R u71 Z2002 71),Z2691⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,Z1517,(R Z2218 u105 105),Z2897⟩,⟨⟨Z979,Z4024,Z979,Z979⟩,Z1628,Z2345,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z3441,(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,⟨Z1190,Z4131,Z1190,Z1190⟩,Z1853,Z2470⟩,⟨⟨(R u73 Z618 73),Z3651,(R u73 Z618 73),(R u73 Z618 73)⟩,(R Z1423 u91 91),Z2040,(R u50 Z2764 50)⟩,⟨⟨Z778,Z3824,Z778,Z778⟩,Z1537,Z2261,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1002,Z4046,Z1002,Z1002⟩,Z1693,Z2367,Z3296⟩⟩,⟨⟨⟨(R u73 Z457 73),Z3510,(R u73 Z457 73),(R u73 Z457 73)⟩,(R u57 Z1234 57),(R u6 Z1924 6),(R (R u50 (R Z2562 u49 49) 50) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3703,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2076 57),Z2806⟩,⟨⟨(R u50 Z849 50),Z3861,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1581 u91 91),Z2277,(R u57 Z3112 57)⟩,⟨⟨(R u6 Z1073 6),(R (R Z4065 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2386,Z3312⟩⟩,⟨⟨⟨Z528,Z3566,Z528,Z528⟩,Z1306,(R u7 Z1965 7),(R u51 Z2652 51)⟩,⟨⟨(R u7 Z697 7),Z3739,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1494,Z2161,(R Z2857 u115 115)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3880,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1612 u64 64),(R (R Z2327 u105 105) u125 125),Z3200⟩,⟨⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1805,Z2411,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3413,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1163,Z4113,Z1163,Z1163⟩,Z1840,Z2435⟩,⟨⟨Z578,Z3617,Z578,Z578⟩,(R Z1400 u27 27),Z2011,(R (R Z2695 u114 114) u115 115)⟩,⟨⟨Z749,Z3784,Z749,Z749⟩,Z1522,(R (R Z2222 u105 105) u123 123),Z2903⟩,⟨⟨Z989,Z4031,Z989,Z989⟩,Z1634,Z2353,Z3247⟩⟩,⟨⟨⟨Z421,Z3469,Z421,Z421⟩,⟨Z1196,Z4138,Z1196,Z1196⟩,(R u117 Z1881 117),Z2474⟩,⟨⟨(R Z630 u69 69),Z3656,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1431,Z2048,Z2768⟩,⟨⟨(R Z787 u72 72),Z3829,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1549,Z2265,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z1027 u5 5) u53 53),Z4050,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u50 Z1701 50),Z2372,Z3300⟩⟩,⟨⟨⟨Z466,Z3517,Z466,Z466⟩,Z1274,(R u70 Z1938 70),(R u51 Z2600 51)⟩,⟨⟨(R u70 Z670 70),Z3710,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2117,Z2814⟩,⟨⟨(R u50 Z858 50),Z3865,(R u50 Z858 50),(R u50 Z858 50)⟩,(R Z1586 u91 91),Z2297,(R Z3129 u53 53)⟩,⟨⟨(R u70 Z1086 70),(R (R Z4069 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u51 Z1752 51),Z2390,Z3316⟩⟩,⟨⟨⟨(R Z549 u44 44),Z3585,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1973 7),(R u51 Z2657 51)⟩,⟨⟨(R u7 Z704 7),Z3754,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,(R (R Z2167 u105 105) u122 122),Z2875⟩,⟨⟨Z952,Z3884,Z952,Z952⟩,Z1616,Z2331,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z1124 7),Z4091,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1823 u44 44),Z2415,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
