import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2307651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (lf 105015777091735) (lf 48934106488855) (lf 69826438324271)) (node (node (lf 83418980732527781374738436) (lf 3424627) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 69823216705583) (lf 52233044189211) (lf 25233924200)) (node (node (lf 102265185861787) (lf 12214255633) (lf 102265185861787) (lf 102265185861787)) (lf 128106595147913) (lf 123710025195735) (lf 141304358756543)) (node (node (lf 57727649128487) (lf 15033909306) (lf 57727649128487) (lf 57727649128487)) (lf 16040714443) (lf 7584161865) (lf 3375385))) (node (node (node (lf 13422952585) (lf 3391829) (lf 13422952585) (lf 13422952585)) (lf 34638576050203) (lf 8191327264458147414166) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 3416479) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228358177) (lf 120410684874907) (lf 9187586568371679461560)) (node (node (lf 10537361557) (lf 16107044881) (lf 10537361557) (lf 10537361557)) (lf 12175256455500821782594) (lf 8265145767599913156766) (lf 141304224751841)) (node (node (lf 1433647) (lf 119860995244116) (lf 1433647) (lf 1433647)) (lf 132505178579145) (lf 61030211084331) (lf 3326241))) (node (node (node (lf 1433745) (lf 3178845) (lf 1433745) (lf 1433745)) (lf 4094124077) (lf 12691760790363645214744) (lf 9445818464107210014928)) (node (node (lf 10330573015638421454868) (lf 327685) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11953832472922519257092) (lf 123709890978005) (lf 68727731888189)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (lf 6241755205) (lf 9445746397716005191888) (lf 3293443)) (node (node (lf 26941189365801) (lf 131956025983066) (lf 26941189365801) (lf 26941189365801)) (lf 14430150867) (lf 62129722712109) (lf 3178801))) (node (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (lf 12685099164) (lf 119311307448473) (lf 16510779602)) (node (node (lf 7969714099905612644488) (lf 12214255623) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 118211393167559) (lf 9298167940976811344076) (lf 1139544861982818492)) (node (node (lf 8191210140627843104918) (lf 17046683688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436465223) (lf 2007237) (lf 3293453)) (node (node (lf 4094058517) (lf 138555109113976) (lf 4094058517) (lf 4094058517)) (lf 121510330785989) (lf 16980484301) (lf 3440955)))) (node (node (node (node (lf 172037) (lf 3424585) (lf 172037) (lf 172037)) (lf 135252279746710) (lf 52232641372183) (lf 140203907735787)) (node (node (lf 14228357269) (lf 3252619) (lf 14228357269) (lf 14228357269)) (lf 96114251522628260181950494) (lf 104576584825608357357961290) (lf 141303956299993)) (node (node (lf 2214830107) (lf 13422362641) (lf 2214830107) (lf 2214830107)) (lf 8560262142083443769540) (lf 123710025162959) (lf 1153061708850118878)) (node (node (lf 10920940892388331929608) (lf 138550948364346) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8781650092566125297862) (lf 7047028777) (lf 3490073))) (node (node (node (lf 368669) (lf 3359063) (lf 368669) (lf 368669)) (lf 94905178124558541550665770) (lf 9076798001593970114710) (lf 13577312605488510992464)) (node (node (lf 118209782210711) (lf 3539325) (lf 118209782210711) (lf 118209782210711)) (lf 175926021685280) (lf 990912328639266970) (lf 8389615723)) (node (node (lf 12684894365) (lf 16912449553) (lf 12684894365) (lf 12684894365)) (lf 129206509478091) (lf 123710025212121) (lf 1157564759124410592)) (node (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (lf 8855378520966094717072) (lf 109412288176133265261609034) (lf 3375401))) (node (node (node (lf 1695919) (lf 3162463) (lf 1695919) (lf 1695919)) (lf 4094124061) (lf 136903762043093) (lf 9445818464106941382832)) (node (node (lf 88520954929301) (lf 14227767301) (lf 88520954929301) (lf 88520954929301)) (lf 14295834821) (lf 121510733455565) (lf 1711436586065559612)) (node (node (lf 6375858207) (lf 139648178307096) (lf 6375858207) (lf 6375858207)) (lf 13758980293) (lf 9445746397715736690848) (lf 3449251)) (node (node (lf 62125695672361) (lf 15705309290) (lf 62125695672361) (lf 62125695672361)) (lf 1744981) (lf 68727060930605) (lf 3424565))) (node (node (node (lf 3422740499) (lf 3195245) (lf 3422740499) (lf 3422740499)) (lf 4228341815) (lf 136904298930329) (lf 2072821)) (node (node (lf 7969822190145161560200) (lf 14362001415) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1646665) (lf 9298154428528259072156) (lf 69826438225983)) (node (node (lf 10625473221738958618640) (lf 117659958689846) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 6375989323) (lf 7449944103) (lf 3244303)) (node (lf 20669939732) (lf 134704738771141) (lf 69826572574827) (lf 3309887)))) (node (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (lf 16644513974) (lf 12617969311018801217558) (lf 140203907735727)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (lf 140200551866543) (lf 122610379350219) (lf 136905775325369)) (node (node (lf 2214830101) (lf 14362001425) (lf 2214830101) (lf 2214830101)) (lf 8560262142083443769480) (lf 140202833862815) (lf 1148553160883421374)) (node (node (lf 1342104577880981547) (lf 119860189937736) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 12396576851988690042896) (lf 66527500509225) (lf 3244315))) (node (node (node (lf 1679505) (lf 3490135) (lf 1679505) (lf 1679505)) (lf 104466222637210) (lf 48934106603545) (lf 13577312604388730732592)) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (lf 5033746499) (lf 68725718605909) (lf 8523833435)) (node (node (lf 14832607389) (lf 10200875032) (lf 14832607389) (lf 14832607389)) (lf 128656686547147) (lf 141302345490649) (lf 3162371)) (node (node (lf 4228243495) (lf 15034138710) (lf 4228243495) (lf 4228243495)) (lf 6107603027) (lf 130857723322570) (lf 3506473))) (node (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (lf 499757) (lf 123709622509721) (lf 1007667)) (node (node (lf 101715094462601) (lf 15704342533) (lf 101715094462601) (lf 101715094462601)) (lf 47833655337027) (lf 139103053766813) (lf 141304224719037)) (node (node (lf 12819112095) (lf 14227767336) (lf 12819112095) (lf 12819112095)) (lf 14832771277) (lf 7181459523) (lf 3383707)) (node (node (lf 11879694480) (lf 17047486590) (lf 11879694480) (lf 11879694480)) (lf 51133264076821) (lf 139104396091627) (lf 3359031))) (node (node (node (lf 1677893651) (lf 3309935) (lf 1677893651) (lf 1677893651)) (lf 4228309039) (lf 9150593986187843240088) (lf 16712130775)) (node (node (lf 50031738740763) (lf 16107044871) (lf 50031738740763) (lf 50031738740763)) (lf 44535120437257) (lf 69825364451415) (lf 14093884496544365527102)) (node (node (lf 725166411895472272) (lf 131953610063926) (lf 725166411895472272) (lf 725166411895472272)) (lf 7449862223) (lf 7449665575) (lf 3490067)) (node (lf 34638307680279) (lf 9003002018649834406084) (lf 7584211023) (lf 3440961)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 33539064487979) (lf 135804653084887) (lf 1144046262788374702)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (lf 860289795624386718) (lf 121510733373595) (lf 141303956054201)) (node (node (lf 6241361941) (lf 1835025) (lf 6241361941) (lf 6241361941)) (lf 58829979623499) (lf 140202699612367) (lf 141304358969585)) (node (node (lf 4094042157) (lf 136352864600136) (lf 4094042157) (lf 4094042157)) (lf 132505178595533) (lf 136905372803273) (lf 3178785))) (node (node (node (lf 647199) (lf 3277145) (lf 647199) (lf 647199)) (lf 12617998490) (lf 66526426865737) (lf 141303419347177)) (node (node (lf 18143619768329) (lf 57349) (lf 18143619768329) (lf 18143619768329)) (lf 1613893) (lf 68725718556749) (lf 8255135803)) (node (node (lf 2214846487) (lf 116558433779736) (lf 2214846487) (lf 2214846487)) (lf 7315497035) (lf 141302345474265) (lf 3227907)) (node (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 5839151171) (lf 15973834954) (lf 3244331))) (node (node (node (lf 1319057) (lf 3457383) (lf 1319057) (lf 1319057)) (lf 8389107741) (lf 123709622493385) (lf 1666398938913718322)) (node (node (lf 101715094446217) (lf 17046683653) (lf 101715094446217) (lf 101715094446217)) (lf 5839069255) (lf 139103322218701) (lf 1153060609204256988)) (node (node (lf 14966579355) (lf 15704342568) (lf 14966579355) (lf 14966579355)) (lf 15906611405) (lf 2007273) (lf 3178765)) (node (node (lf 417811) (lf 139653681234026) (lf 417811) (lf 417811)) (lf 12544182333624451366932) (lf 139104127639757) (lf 3506487))) (node (node (node (lf 1946361877) (lf 3457393) (lf 1946361877) (lf 1946361877)) (lf 8523341855) (lf 1794139) (lf 16577650871)) (node (node (lf 102815008792731) (lf 10200743953) (lf 102815008792731) (lf 102815008792731)) (lf 99135754527527676485877768) (lf 69825364418639) (lf 141304358953183)) (node (node (lf 3154452519) (lf 109963645616186) (lf 3154452519) (lf 3154452519)) (lf 14966989007) (lf 1612349146718060582) (lf 3162391)) (node (lf 1396149973036711958) (lf 9003002017000365523092) (lf 8523735147) (lf 3391811))))) (node (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (lf 104465954168982) (lf 52232641470535) (lf 8523735119)) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 69823216705567) (lf 51133398212635) (lf 25233924184)) (node (node (lf 119857371906203) (lf 12215001142) (lf 119857371906203) (lf 119857371906203)) (lf 119311039013061) (lf 123710025195727) (lf 140204310388959)) (node (node (lf 1333091880732508168) (lf 128655343566906) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 14966972615) (lf 7584161833) (lf 3408153))) (node (node (node (lf 237573) (lf 3424597) (lf 237573) (lf 237573)) (lf 32439015923739) (lf 9076798002144061571222) (lf 62129856946257)) (node (node (lf 100615985504407) (lf 3441021) (lf 100615985504407) (lf 100615985504407)) (lf 4228259873) (lf 999920078253867210) (lf 9445854497302006923448)) (node (node (lf 12684861595) (lf 16107315312) (lf 12684861595) (lf 12684861595)) (lf 12175328513094859710530) (lf 9371954918371161129118) (lf 141304224686305)) (node (node (lf 3288719403) (lf 15034122324) (lf 3288719403) (lf 3288719403)) (lf 132506252353741) (lf 59930565173323) (lf 3211559))) (node (node (node (lf 1695889) (lf 3195229) (lf 1695889) (lf 1695889)) (lf 4094124061) (lf 12691900403601361141784) (lf 9445818464107210014896)) (node (node (lf 10330573011789929414664) (lf 12214255621) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11953868503918561476612) (lf 123709890977997) (lf 68726792364093)) (node (node (lf 6375596059) (lf 131951596797976) (lf 6375596059) (lf 6375596059)) (lf 7315497029) (lf 8302034753247350751392) (lf 3326211)) (node (node (lf 3288719401) (lf 136354072559706) (lf 3288719401) (lf 3288719401)) (lf 14698586323) (lf 68726792478797) (lf 3309873))) (node (node (node (lf 3422724115) (lf 3441003) (lf 3422724115) (lf 3422724115)) (lf 16912982202) (lf 136903762026649) (lf 16980582645)) (node (node (lf 7969822190145161576596) (lf 12482723847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 13826064583) (lf 8265136760400524181660) (lf 9445872510601273245884)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 6376005711) (lf 134156258181316) (lf 3326221)) (node (node (lf 169328817618964) (lf 139654620758136) (lf 169328817618964) (lf 169328817618964)) (lf 121510330785941) (lf 1135039063399416012) (lf 3522875)))) (node (node (node (node (lf 565253) (lf 3457353) (lf 565253) (lf 565253)) (lf 135252682399894) (lf 12617996333166656897094) (lf 132507192090831)) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (lf 105015911309487) (lf 104576584825608357357961242) (lf 141303956299961)) (node (node (lf 1946378261) (lf 13422960712) (lf 1946378261) (lf 1946378261)) (lf 7969930299079227113608) (lf 140202833862871) (lf 1153061708850118846)) (node (node (lf 1333122667527872520) (lf 139650460008506) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 1712209) (lf 66528037642313) (lf 3522841))) (node (node (node (lf 630813) (lf 3408215) (lf 630813) (lf 630813)) (lf 94905178124558541550665754) (lf 1777753) (lf 13577312605488510992432)) (node (node (lf 100066162573463) (lf 3359103) (lf 100066162573463) (lf 100066162573463)) (lf 175926021586976) (lf 999919527894007962) (lf 8389615707)) (node (node (lf 14832378013) (lf 16912621692) (lf 14832378013) (lf 14832378013)) (lf 129207314784459) (lf 123710025212113) (lf 1157564759124345056)) (node (node (lf 3154468903) (lf 138552693194836) (lf 3154468903) (lf 3154468903)) (lf 8855446076609906966672) (lf 109412288176133265261609002) (lf 3408169))) (node (node (node (lf 113261375897744) (lf 3211615) (lf 113261375897744) (lf 113261375897744)) (lf 8389107771) (lf 119311441764505) (lf 9445818463007429755056)) (node (node (lf 101715094462613) (lf 14362001413) (lf 101715094462613) (lf 101715094462613)) (lf 14295867589) (lf 139103053766869) (lf 14020088513050138345532)) (node (node (lf 86441664369572614550798358) (lf 12214255656) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14832738507) (lf 9445746396616225063072) (lf 3482023)) (node (node (lf 7583703085) (lf 16107962480) (lf 7583703085) (lf 7583703085)) (lf 48933972369429) (lf 13429734148749316948012) (lf 3473717))) (node (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (lf 4228341807) (lf 136903761928345) (lf 16980549845)) (node (node (lf 1269787) (lf 14630469639) (lf 1269787) (lf 1269787)) (lf 44535120453701) (lf 9298167940976408625308) (lf 1720444884832075870)) (node (node (lf 123705863954589) (lf 119858981978166) (lf 123705863954589) (lf 123705863954589)) (lf 7449731147) (lf 7449894983) (lf 3260687)) (node (lf 169328817618964) (lf 119311307415701) (lf 62129856929871) (lf 3350935)))) (node (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (lf 16644513944) (lf 12617996333166656798742) (lf 140203773485263)) (node (node (lf 47830836387863) (lf 3473785) (lf 47830836387863) (lf 47830836387863)) (lf 140200551866527) (lf 122610379350171) (lf 136905641238745)) (node (node (lf 4093911069) (lf 14362484822) (lf 4093911069) (lf 4093911069)) (lf 8560262142083443753096) (lf 122610245099727) (lf 141304359002361)) (node (node (lf 1342130966160048171) (lf 15034024008) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 12396716465226540220432) (lf 16712081641) (lf 3277083))) (node (node (node (lf 1679517) (lf 3539287) (lf 1679517) (lf 1679517)) (lf 12752224443) (lf 66526426882121) (lf 132507192107241)) (node (node (lf 18143619768341) (lf 3473791) (lf 18143619768341) (lf 18143619768341)) (lf 5570617411) (lf 51133398294557) (lf 8523833403)) (node (node (lf 8117414157133615939732) (lf 100065759117336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 128657491853515) (lf 123710025179297) (lf 3187075)) (node (node (lf 7449468967) (lf 128657222615126) (lf 7449468967) (lf 7449468967)) (lf 5704933443) (lf 15973843179) (lf 3522857))) (node (node (node (lf 401425) (lf 3359079) (lf 401425) (lf 401425)) (lf 499741) (lf 136903762043081) (lf 811091)) (node (node (lf 119309428007063) (lf 16107044869) (lf 119309428007063) (lf 119309428007063)) (lf 4899528771) (lf 123709890928845) (lf 141304224653501)) (node (node (lf 14966595743) (lf 14362001448) (lf 14966595743) (lf 14966595743)) (lf 15906513101) (lf 16443613417) (lf 3178761)) (node (node (lf 16107577488) (lf 131957099724906) (lf 16107577488) (lf 16107577488)) (lf 51132995510293) (lf 132507057873101) (lf 3408183))) (node (node (node (lf 46730922074131) (lf 3375473) (lf 46730922074131) (lf 46730922074131)) (lf 4228309023) (lf 9150562459341049888920) (lf 16712130743)) (node (node (lf 50031738707987) (lf 16643981319) (lf 50031738707987) (lf 50031738707987)) (lf 99135754527527676485877828) (lf 52232909938719) (lf 1720444884026638398)) (node (node (lf 1008894837821505680) (lf 136351656640566) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 100949364644900102929465414) (lf 1612349146718289990) (lf 3522835)) (node (lf 30239992635415) (lf 8117540287063797563540) (lf 7584210991) (lf 3473729)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3244369) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33539064422427) (lf 122609976631447) (lf 1080995317913600174)) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1144019321196232862) (lf 122610245066955) (lf 9445854497302812360920)) (node (node (lf 6241624093) (lf 1835153) (lf 6241624093) (lf 6241624093)) (lf 58829174300739) (lf 140202699612319) (lf 141304358969569)) (node (node (lf 7315267629) (lf 138551887888456) (lf 7315267629) (lf 7315267629)) (lf 123709085573321) (lf 136355549880520) (lf 3211553))) (node (node (node (lf 647215) (lf 3359067) (lf 647215) (lf 647215)) (lf 12752216218) (lf 48933972287513) (lf 141303419347153)) (node (node (lf 48930482233367) (lf 139269) (lf 48930482233367) (lf 48930482233367)) (lf 46734143692867) (lf 68725718556701) (lf 2072701)) (node (node (lf 4228128799) (lf 117657945423896) (lf 4228128799) (lf 4228128799)) (lf 5436448837) (lf 141302345474257) (lf 3252619)) (node (node (lf 16040583343) (lf 139652339056726) (lf 16040583343) (lf 16040583343)) (lf 5839151123) (lf 1941613) (lf 3260715))) (node (node (node (lf 1450129) (lf 3506535) (lf 1450129) (lf 1450129)) (lf 8389107757) (lf 136904298930389) (lf 2023669)) (node (node (lf 119309428007061) (lf 1187847) (lf 119309428007061) (lf 119309428007061)) (lf 5839052867) (lf 139103322218653) (lf 1153060609204256956)) (node (node (lf 12819095703) (lf 16107044904) (lf 12819095703) (lf 12819095703)) (lf 8707854109071898132676) (lf 1908933) (lf 3195149)) (node (node (lf 3959873587) (lf 136355548954736) (lf 3959873587) (lf 3959873587)) (lf 12544200348022960848916) (lf 16980517101) (lf 3522871))) (node (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (lf 34638576148527) (lf 52233044189267) (lf 1144050661371592886)) (node (node (lf 120407194837147) (lf 10201735192) (lf 120407194837147) (lf 120407194837147)) (lf 99135754527527676485861384) (lf 69825364418591) (lf 141304358953151)) (node (node (lf 3691323431) (lf 116560715481146) (lf 3691323431) (lf 3691323431)) (lf 16040730831) (lf 1612349146315407398) (lf 3211543)) (node (lf 1396146124410372118) (lf 9003002018649834291348) (lf 7449960527) (lf 3178821))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3375433) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 135252682408119) (lf 52232641470487) (lf 8523735087)) (node (node (lf 10470228117) (lf 3506547) (lf 10470228117) (lf 10470228117)) (lf 69823216672815) (lf 52232909905995) (lf 206716307046488)) (node (node (lf 119859250970779) (lf 12482723857) (lf 119859250970779) (lf 119859250970779)) (lf 128107132035269) (lf 140202833862875) (lf 140204310388927)) (node (node (lf 1333122667527872550) (lf 131953878499386) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 16040714439) (lf 8121032777) (lf 3424537))) (node (node (node (lf 368645) (lf 3473749) (lf 368645) (lf 368645)) (lf 67623924883483) (lf 9076770979996205891734) (lf 62129856946225)) (node (node (lf 118208171548823) (lf 3473789) (lf 118208171548823) (lf 118208171548823)) (lf 4094042145) (lf 999920078253867162) (lf 9445854496202495295672)) (node (node (lf 14832345243) (lf 16643981329) (lf 14832345243) (lf 14832345243)) (lf 12175328519692063703115) (lf 9371954918370892693662) (lf 141303956250849)) (node (node (lf 3288719399) (lf 128657088397396) (lf 3288719399) (lf 3288719399)) (lf 132506252353737) (lf 59930565173291) (lf 3227943))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 8389107771) (lf 123709622509781) (lf 8892402629997261095088)) (node (node (lf 10330573015638421454856) (lf 12482723845) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 117111747322053) (lf 139103322218715) (lf 1711436586065690716)) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (lf 7315628109) (lf 9445746397716005191840) (lf 3350935)) (node (node (lf 7583703087) (lf 138553095848026) (lf 7583703087) (lf 7583703087)) (lf 14698602707) (lf 68726792478765) (lf 3375413))) (node (node (node (lf 5570207763) (lf 3457387) (lf 5570207763) (lf 5570207763)) (lf 16912982172) (lf 136904298930377) (lf 2040053)) (node (node (lf 7969822186296669536392) (lf 13422362631) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 14362935495) (lf 9298167940976811344028) (lf 2089087)) (node (node (lf 2214846489) (lf 109963377180726) (lf 2214846489) (lf 2214846489)) (lf 7449747535) (lf 7449944163) (lf 3162383)) (node (node (lf 20670021682) (lf 139654889193596) (lf 20670021682) (lf 20670021682)) (lf 117112149942421) (lf 1957999) (lf 3162431)))) (node (node (node (node (lf 73735) (lf 3490121) (lf 73735) (lf 73735)) (lf 136901614297241) (lf 103366625961301253300994070) (lf 132507192090799)) (node (node (lf 30238247673875) (lf 3408249) (lf 30238247673875) (lf 30238247673875)) (lf 105015911309471) (lf 104576584816600607743361050) (lf 136905775456473)) (node (node (lf 4093878299) (lf 14227767313) (lf 4093878299) (lf 4093878299)) (lf 8560226109437932765320) (lf 123710025162911) (lf 1153061708849987774)) (node (node (lf 58827831877675) (lf 116561655005256) (lf 58827831877675) (lf 58827831877675)) (lf 62127843434569) (lf 66528037642281) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 3424599) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 94905178115550791936065562) (lf 48934106603593) (lf 13577312605488510795824)) (node (node (lf 117658348617879) (lf 3383707) (lf 117658348617879) (lf 117658348617879)) (lf 175925887369248) (lf 1810525) (lf 8389615675)) (node (node (lf 12684861589) (lf 17046683665) (lf 12684861589) (lf 12684861589)) (lf 129207314800843) (lf 141302345490653) (lf 1157564758855909600)) (node (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (lf 1728595) (lf 109412288176132714901618730) (lf 3424553))) (node (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 68723570860077) (lf 123709622509769) (lf 1007715)) (node (node (lf 119307280507029) (lf 14630469637) (lf 119307280507029) (lf 119307280507029)) (lf 116561924391109) (lf 121510733455517) (lf 14020088513050138345532)) (node (node (lf 10805829787) (lf 12482723880) (lf 10805829787) (lf 10805829787)) (lf 15906480331) (lf 876643) (lf 3514795)) (node (node (lf 7583703081) (lf 16644833400) (lf 7583703081) (lf 7583703081)) (lf 51132995624981) (lf 13429788191944845393964) (lf 3506485))) (node (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228341791) (lf 9150593986187843240136) (lf 2007253)) (node (node (lf 50031738724379) (lf 1835015) (lf 50031738724379) (lf 50031738724379)) (lf 40136939708425) (lf 1826911) (lf 1720444884832075838)) (node (node (lf 123705863954585) (lf 15033876534) (lf 123705863954585) (lf 123705863954585)) (lf 6375989319) (lf 7449894951) (lf 3293455)) (node (lf 20670021652) (lf 121510330671253) (lf 62129856929839) (lf 3375425)))) (node (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (lf 1531963) (lf 12617996332616565440534) (lf 140203773485231)) (node (node (lf 47832447000599) (lf 3506553) (lf 47832447000599) (lf 47832447000599)) (lf 140200551833775) (lf 121510733439179) (lf 141303956185305)) (node (node (lf 6241394717) (lf 14630469649) (lf 6241394717) (lf 6241394717)) (lf 1663051) (lf 140202699612375) (lf 141304359002353)) (node (node (lf 3288703019) (lf 128656283091016) (lf 3288703019) (lf 3288703019)) (lf 114912858317001) (lf 16175145161) (lf 3375389))) (node (node (node (lf 13691486352) (lf 3211609) (lf 13691486352) (lf 13691486352)) (lf 104466222637210) (lf 48934106505241) (lf 141303419363561)) (node (node (lf 13745439023113) (lf 3506559) (lf 13745439023113) (lf 13745439023113)) (lf 6644392003) (lf 68725718605901) (lf 8255266907)) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (lf 128657491869899) (lf 141302345490641) (lf 3195139)) (node (node (lf 7449600047) (lf 131955757547606) (lf 7449600047) (lf 7449600047)) (lf 5704933395) (lf 130857723322570) (lf 3162411))) (node (node (node (lf 663569) (lf 3408231) (lf 663569) (lf 663569)) (lf 1024061) (lf 119311441666201) (lf 811059)) (node (node (lf 88520954912905) (lf 16643981317) (lf 88520954912905) (lf 88520954912905)) (lf 47834058006599) (lf 139103322218709) (lf 141304224522429)) (node (node (lf 10671579287) (lf 14630469672) (lf 10671579287) (lf 10671579287)) (lf 14832738501) (lf 15906709701) (lf 3211529)) (node (node (lf 450611) (lf 136355146301546) (lf 450611) (lf 450611)) (lf 12544200349672429731908) (lf 16980484331) (lf 3424567))) (node (node (node (lf 46731190509587) (lf 3408241) (lf 46731190509587) (lf 46731190509587)) (lf 8523341879) (lf 9150593986187843141784) (lf 17114783959)) (node (node (lf 10404224882845128286226) (lf 16912449543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99135754491495030974873608) (lf 69825364451407) (lf 14093884496544365527102)) (node (node (lf 1008894837821472912) (lf 138550679928886) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14027448523) (lf 1612349146718289958) (lf 3178773)) (node (lf 34638307581975) (lf 9003002018649834406036) (lf 69826572574799) (lf 3522881)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3342673) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 67624059232283) (lf 122609976533143) (lf 1144046262788145326)) (node (node (lf 84023517438318590189256710) (lf 3375485) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1144019320927797406) (lf 122610245066907) (lf 9445854497302812360888)) (node (node (lf 85837127663781805736280084) (lf 15704342545) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 58829979639883) (lf 140202699579599) (lf 141304358904033)) (node (node (lf 7315365933) (lf 139651399532616) (lf 7315365933) (lf 7315365933)) (lf 132506252353743) (lf 1925227) (lf 3244321))) (node (node (node (lf 9961593105864873607174) (lf 3391835) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1548349) (lf 66526426865689) (lf 141303419314385)) (node (node (lf 18143619751945) (lf 1187845) (lf 18143619751945) (lf 18143619751945)) (lf 46734412128323) (lf 12839352759550854397980) (lf 68727732019293)) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (lf 6241787981) (lf 123709890896033) (lf 3260675)) (node (node (lf 130854635831471) (lf 15034171482) (lf 130854635831471) (lf 130854635831471)) (lf 6107586627) (lf 68727060930667) (lf 3309867))) (node (node (node (lf 1712273) (lf 3539303) (lf 1712273) (lf 1712273)) (lf 8389107741) (lf 123709622493337) (lf 2007251)) (node (node (lf 101715631349897) (lf 10200743943) (lf 101715631349897) (lf 101715631349897)) (lf 5839118407) (lf 139103053717709) (lf 1153060609204125884)) (node (node (lf 14966579351) (lf 16643981352) (lf 14966579351) (lf 14966579351)) (lf 1695823) (lf 2007277) (lf 3244301)) (node (node (lf 3691405331) (lf 138554572243056) (lf 3691405331) (lf 3691405331)) (lf 12544200349672429617172) (lf 16175177933) (lf 3359035))) (node (node (node (lf 5704458261) (lf 3359091) (lf 5704458261) (lf 5704458261)) (lf 34638576148511) (lf 52233044189259) (lf 2039929)) (node (node (lf 120409073885339) (lf 327697) (lf 120409073885339) (lf 120409073885339)) (lf 128107132035271) (lf 12913148743045081579550) (lf 141304358887647)) (node (node (lf 3691372583) (lf 117660227125306) (lf 3691372583) (lf 3691372583)) (lf 13893198023) (lf 1908841) (lf 3227927)) (node (lf 1396149973036613654) (lf 1761367) (lf 7449960495) (lf 3195205))))) (node (node (node (node (node (lf 73733) (lf 3408201) (lf 73733) (lf 73733)) (lf 1107989974287310998) (lf 47834326425623) (lf 110621361578709332567638062)) (node (node (lf 14228324501) (lf 3539315) (lf 14228324501) (lf 14228324501)) (lf 69823216672799) (lf 52232909905947) (lf 206716307046488)) (node (node (lf 1286173) (lf 12483436602) (lf 1286173) (lf 1286173)) (lf 128107668971721) (lf 123710025195679) (lf 140203773386943)) (node (node (lf 1333122667058085896) (lf 136351925076026) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 16040845519) (lf 8121032745) (lf 3473689))) (node (node (node (lf 630789) (lf 3490133) (lf 630789) (lf 630789)) (lf 94902964506261946789871642) (lf 9076798002144061472918) (lf 62129722499121)) (node (node (lf 118209782161559) (lf 3506557) (lf 118209782161559) (lf 118209782161559)) (lf 175926021685296) (lf 999920078253801626) (lf 8523849851)) (node (node (lf 10805813397) (lf 16644186232) (lf 10805813397) (lf 10805813397)) (lf 120410416455883) (lf 9371950412022486253726) (lf 1157564759124410608)) (node (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (lf 8265082710607389065360) (lf 61030076801067) (lf 3309863))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (lf 4094124077) (lf 119311441764553) (lf 9445818464107209818288)) (node (node (lf 10330573015638421438472) (lf 13422362629) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 13758963909) (lf 123709890977949) (lf 1711436586065690684)) (node (node (lf 6375596055) (lf 138548666662936) (lf 6375596055) (lf 6375596055)) (lf 14027432139) (lf 9445746397716005126304) (lf 3416479)) (node (node (lf 3288703017) (lf 139652607492186) (lf 3288703017) (lf 3288703017)) (lf 119861130461395) (lf 68727060930637) (lf 3391797))) (node (node (node (lf 1812127763) (lf 3178861) (lf 1812127763) (lf 1812127763)) (lf 1564735) (lf 123709622395033) (lf 16712114389)) (node (node (lf 7969822190145161576584) (lf 14227767303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 14362984647) (lf 9298167940976811278492) (lf 69827243532351)) (node (node (lf 2214830105) (lf 116560447045686) (lf 2214830105) (lf 2214830105)) (lf 5302214727) (lf 7047241799) (lf 3211535)) (node (lf 169328817618964) (lf 134705007239381) (lf 7584211051) (lf 3277119)))) (node (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (lf 12416630936) (lf 12617996333166656897046) (lf 140203907735759)) (node (node (lf 47830433718291) (lf 3424633) (lf 47830433718291) (lf 47830433718291)) (lf 140200551866551) (lf 104576584825607806998102042) (lf 136905775456441)) (node (node (lf 6241361947) (lf 14228267092) (lf 6241361947) (lf 6241361947)) (lf 8560262138234951729288) (lf 140202833862863) (lf 1153061708313116862)) (node (node (lf 58827831894059) (lf 117661166649416) (lf 58827831894059) (lf 58827831894059)) (lf 62127843418185) (lf 62129453998121) (lf 3195163))) (node (node (node (lf 1286289) (lf 3473751) (lf 1286289) (lf 1286289)) (lf 105016045559963) (lf 66526426882133) (lf 13577312605488242360368)) (node (node (lf 117659959279767) (lf 3408255) (lf 117659959279767) (lf 117659959279767)) (lf 4765294659) (lf 51133398294605) (lf 8523833451)) (node (node (lf 14832345237) (lf 17046839422) (lf 14832345237) (lf 14832345237)) (lf 119860593524939) (lf 123710025179345) (lf 1157563659344281824)) (node (node (lf 7449468971) (lf 119861129461846) (lf 7449468971) (lf 7449468971)) (lf 5839167571) (lf 131407546245323) (lf 3457321))) (node (node (node (lf 139273) (lf 3342687) (lf 139273) (lf 139273)) (lf 68723570860061) (lf 136904298930391) (lf 1007699)) (node (node (lf 101715631349911) (lf 1835013) (lf 101715631349911) (lf 101715631349911)) (lf 1630279) (lf 139103053766861) (lf 1711436585126035516)) (node (node (lf 10805829783) (lf 13422362664) (lf 10805829783) (lf 10805829783)) (lf 14027432133) (lf 811075) (lf 3547567)) (node (node (lf 91882494582086001678942224) (lf 16913268860) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 51133264076869) (lf 16175177963) (lf 3522869))) (node (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 8523341883) (lf 8265118743802991411352) (lf 17114800375)) (node (node (lf 32437673615379) (lf 15704342535) (lf 32437673615379) (lf 32437673615379)) (lf 48933703852103) (lf 52232909938767) (lf 1720444884831944766)) (node (node (lf 123705863938201) (lf 128655075131446) (lf 123705863938201) (lf 123705863938201)) (lf 7449731143) (lf 6644359207) (lf 3326223)) (node (lf 1499191) (lf 134704470204565) (lf 8523751535) (lf 3408193)))) (node (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (lf 34638710399003) (lf 122610110882003) (lf 1144046262788374734)) (node (node (lf 47832446984211) (lf 3539321) (lf 47832446984211) (lf 47832446984211)) (lf 140200551833759) (lf 121510733439131) (lf 141303956185273)) (node (node (lf 4093878293) (lf 14630920282) (lf 4093878293) (lf 4093878293)) (lf 50033081294923) (lf 122610245099679) (lf 141304359002337)) (node (node (lf 7315234859) (lf 131954818023496) (lf 7315234859) (lf 7315234859)) (lf 123709085573325) (lf 16712016073) (lf 3408159))) (node (node (node (lf 385055) (lf 3227993) (lf 385055) (lf 385055)) (lf 104466222637210) (lf 66526426882073) (lf 132507192074449)) (node (node (lf 48929945346069) (lf 3539327) (lf 48929945346069) (lf 48929945346069)) (lf 97322144410151951708749891) (lf 68725718605853) (lf 8255266875)) (node (node (lf 2214846491) (lf 109961363914776) (lf 2214846491) (lf 2214846491)) (lf 1679437) (lf 123709890961617) (lf 3219847)) (node (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 6107619411) (lf 15839617226) (lf 3195179))) (node (node (node (lf 1187977) (lf 3424615) (lf 1187977) (lf 1187977)) (lf 8389107757) (lf 136903762043033) (lf 679987)) (node (node (lf 101715631349909) (lf 16912449541) (lf 101715631349909) (lf 101715631349909)) (lf 5302198343) (lf 123709890928797) (lf 139104127525053)) (node (node (lf 12819095707) (lf 1835048) (lf 12819095707) (lf 12819095707)) (lf 15906480325) (lf 1941737) (lf 3227913)) (node (node (lf 483379) (lf 138554169589866) (lf 483379) (lf 483379)) (lf 12544200349672429731860) (lf 15906726093) (lf 3473719))) (node (node (node (lf 5704425491) (lf 3441009) (lf 5704425491) (lf 5704425491)) (lf 8523341871) (lf 9150593986187708924056) (lf 17114783927)) (node (node (lf 10404368998033204142098) (lf 17046683655) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99135754527523827993837576) (lf 69825364451359) (lf 141304358953199)) (node (node (lf 1008894837687255184) (lf 139650191573046) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 14027448519) (lf 1612345847780524070) (lf 3195157)) (node (lf 1396149973036711974) (lf 9002984002601856041108) (lf 69826572574767) (lf 3547567)))) (node (node (node (node (lf 10201727113) (lf 3375445) (lf 10201727113) (lf 10201727113)) (lf 34638576115755) (lf 9076798002144061571270) (lf 1144045712696787118)) (node (node (lf 84023517546408279848181766) (lf 3391869) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 4228358193) (lf 122610245001371) (lf 9445854497302812229816)) (node (node (lf 10805813403) (lf 15704662122) (lf 10805813403) (lf 10805813403)) (lf 58829979607107) (lf 140202699579551) (lf 141304224751857)) (node (node (lf 11068532865974057410602) (lf 117661971955796) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 123709085556937) (lf 61030211084363) (lf 3277089))) (node (node (node (lf 1302673) (lf 3440987) (lf 1302673) (lf 1302673)) (lf 499771) (lf 66526426767385) (lf 141303419314353)) (node (node (lf 48930482233365) (lf 10200743941) (lf 48930482233365) (lf 48930482233365)) (lf 46734412161093) (lf 12839492372788972978204) (lf 68727732019261)) (node (node (lf 2080595991) (lf 15033630744) (lf 2080595991) (lf 2080595991)) (lf 7315529805) (lf 141302345441441) (lf 3285391)) (node (node (lf 1450033) (lf 128657491050586) (lf 1450033) (lf 1450033)) (lf 6107586579) (lf 62129722712141) (lf 3522861))) (node (node (node (lf 1543675923) (lf 3359083) (lf 1543675923) (lf 1543675923)) (lf 139100906021021) (lf 136903762026697) (lf 2023635)) (node (node (lf 6789122479188201341064) (lf 327687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 98530627489893313900199942) (lf 139103053717661) (lf 1153060608667254972)) (node (node (lf 14966841503) (lf 16912449576) (lf 14966841503) (lf 14966841503)) (lf 5436465227) (lf 1941701) (lf 3260685)) (node (node (lf 3959840787) (lf 139654083887216) (lf 3959840787) (lf 3959840787)) (lf 121510599237843) (lf 139104396091597) (lf 3391803))) (node (node (node (lf 5704491029) (lf 3391859) (lf 5704491029) (lf 5704491029)) (lf 69823216705591) (lf 67626341212251) (lf 206716307046488)) (node (node (lf 120409073901723) (lf 1187880) (lf 120409073901723) (lf 120409073901723)) (lf 128107668906183) (lf 12913288357382577569822) (lf 141304358887615)) (node (node (lf 10846928735012546469894) (lf 119859250413626) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 14966972619) (lf 8121098345) (lf 3277079)) (node (lf 11437260579116744491030) (lf 52232775720983) (lf 69826438324303) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p2307651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22e454680951186087446a8673054a062c3d487ab0ea21d1c45587c71516231407a8a850f1e082c1ae873704ce0a3c3b388d9007a06cc376865103d1078e0eb823f03c50a9646180231176000445c81a5054a2a1c01e87670e6e1e3c07a86b901ed0a9646182a3034a008c45d800111722a1c01e87670e6e1e3c07a81d7054a29c4547c22915131d443ee4a878ce60d741528a85118a075c5448a710c9a193c3a8882910a6086a542ca6f0415087605d8007150e2a3404a88c3027e03ac01188bb000222e40d2821d118a03d43c787370ece00f41ae823b14df22f4146828b0095087605d8a850ca208745374a85834a2a3401280b1117a007c05d813f004e008c45d800b0012001c00088b9151e00f43b287670e661cdc40b878f0d0e03dc4468893076e1d1c3a588211016073446788d307260bec1ec88c711920e9422c8a84951f0a8c152868711161d443ee882910a608a432a865704352a36012813f0046001c00088b902f602843bd87370f1e03d407b86b915161f1c3a387ab1512062a545c1d714f92a260eb82a514e21d4415187dd054a08a2543c18b14db29b43d74a858b2a2a0e164831295030bdc53d87b094ff1d1c3e381e894fb00240f44a7b8e9a203253cc80b14db1d2c44986848447175436d422188be1a6a10dc2dd08160dc42b94025804a04fc0d58a6d0436088c110800903c61f1c3a387ef054d200e22d88ce8f7720b444888b08e7f1da4112c8891005009609f81ab14da089410d82230176009401188bb000222e40c0873f01ee05ec3dd88cb076e29c43a8882910fa29dc01e87670e6e1edc0c9854d0cb129de1db84ef05ba102a538c0090f8a078a3ddc8c30356022c01288bb0012000445c83fd0cf202843bd877d0e6e1cec3db8769032600f42a685fb14de23540f187c50f8e1f343a887470e9a214c403882714e21eec4634a7188a629c4167857294e3002c0048a71084a23241d683d894eb0ec41ec4a718782111c2124a6f8012078c3428a5194a21f1a3ddc00b000e29c239fc1810356009445d88b90f1e1e4c39b873f0ece1dec3dd803d14de064a539c7250d3529be00481e30f8a1d44429817b14dd29c617b836105f529be00088b901420b742a685fb0ae529b60128023000203d40c88a698f2621bc3dd4a6383ae092c0f24a61915a214a52fc13109ce0d2c1ac85b694bb19bc38d84690d3d29661a58a60946b0f042248422945f075445588b10ea21d243e287ed0faa079c15480b303f128761c281bb0095284633787190e11283650e89c90d6a26f452e8a2f146a283450e89c90d6a26f451a80fd0d52273c52e8a2f0cba28443704a35847228be51a8a5f14ba28744e486af13a21aa44e786b5137a246c12f8035145e1294253865f064e29643884a2f943a272435489cf146a297c35789d1045e1c44387866f0e2a28bc4e64a35943a272435a89bd146a03f448d8a5d0d52273c531803514d228744e48a630d6a26f451a849d0d5e2744535c6f90cc128d650e89c90d5e274448d86b5137a28d451d4a5f943a272435789d11236297c35489cf14ba1bf4383823304be00d45318a698bc21b62533c18514cb214c45687a894c728744e486a90cd2273a52fca5d143a272435789d10d52273c35a89bd1236297c37f8a590702128c253865d045e1b7252fca5d143a272435789d10d52273c35a89bd123608cc12f803514be196c32f86f7094629861a686d894bf28744e486af13a21aa44e7870d0e2627341198715145f272c11e8a2e94bb28744e486a9139e1ad44de891b14b7133c268803494b30a4c148804a94af19a43304a558c1e1c543844a5390ee18aa528c8a11119293e04c8097148d293603e893e94971f5c524c87b10b1291e0be89fb93f60012522c06f03d1290e04a81f8948305ec0fb4a3f927e11ac4c94a3d946620a251dc51b0a32012a51cc74710420f5a519c751103d28962be869a943b287411c891b144a27445198a230b7216cc50e8a31139e1aac4de832d009628d6148823a946728944e88a1d052608ea518c25f0bb1289650e891b0d4e273c51882390d4e273c12f8a24946316dc2ec825f0471287648d8a330246287407f8a09144627443538a25139e17642db4a098b6628242dc4a1d9466048c48d89bd14621aac50e4a33923628e407f80fd046628cc2d985b90bb20cb44e7804b0d4e28d251cc9bd0d56273c1198a33146f17542d94a3585222742519c157123606ec0258613070227442db86a70d62273c4de80fd0bb128c64de86ab139e1ac44e8823d045e048c08181590b6618244e58a2f139a19bc389870c945f1944516c57f14571a04514c88d144f1d1c3e381e4944b246c35889bd065600d2511c6150c26012a510c89b0f35287e3b3875b805a1cdc3ad4a1d8bb2273a50dc5e70ae91cc6398800494330014016873111321d6250bc1f7142b222c509c8ad0fa1284648d8a0f8bc200d2506c6af13a203f407f891b141a012c28c84a3064e00d2506c6af13a2282e148823294130d3401a4a0781fa00d22ecc5d90069281619685190945280e33586e0940315fc33f49ff84fe1bb24fec2550d8d27ee01e873511361d9a4fcc767007927de36289f58e92228a4f9c0a7084927c62bf868093df15fc4d349ed8856279c1f882c913d726c4219899293d32594219896893cf27344d1842f1361) (q (ReplayFast.packedGroup 6 0x22843e34b4d87b229d41d688cd169714042114b4995321bb253fc0c714fe1e0a5a3c4d309ae00d25a2ca130f512d0e44a8b4190a21e2259fc67114692a764f885ef15392cee46180eb16662cec133826904762312586c6670cc12b3e34d857d0b322c345674b09830e07343d78b0905552cf62cc869a961b001c45587510f522c3259dcac711852ce62fc857a966f1f4445687ec966b14b45924b339616230a598c749111d1e3644c878c965f1c6c4674b2d87822a7a595c88f165322443f84b278bde1bb254fc66b153d2c9616483f096432c8446b825505522b6c3f74b238cea10f44648abf119d2c8638b88ce963f1bbc1b886ec963b09d458dc1d503ed2c6612a82a8962f113c4674b15807a03dc3b38b1191361e3a585c17b11812c0e386850b119d2bee34188d495eb2a6c3774a6f88160dbc3754a238bea1baa013c75111561bba012ca23012a230c01280bb02c603ac04588cf004e29bc57d88d494df2bd45858b0314de236257ac65100122bd446c86a703d2235c3908b109617235c35686a7118a0a3c46c4a6f8d661ac435788c5119a234453784c50a060cb42534afb8ca200245734027804a009c15182a10012001c0f687c70e8e1eac55ac1831181009e01388cf144602544618025017603ac0048ab511aa2bec46b8b0b16222c4e12a81ec962319cc00387c70f9a1d1c3a687ab104e2c1c464866708b61a6c587c57d161b061c4604b0b919e1c9438d88d311b22c16004825503da1f143e38b050f912c263a587f2960f002c0048afc960b1d443a3874911561fbc45186ed054e18943634afb82c6002458188d915f607a40f681d7047a08e44624b038e4219cc45e800b00120a5414b804b0a1e295438488d30c260dec46885490a8e153422d8465095a232446383dd05b2160441385770e9a216a55ac027119e288c04a88c3004a02ec45e8009156a23641478677052a0a5c462804b1606235c1228ade9607143c38b8a550e12234c2f2861311a21a0c2bf854d1603224c5248574880b0b2c01a40279446022c07580bb004a025446188cf15a6236409f8027004622ec005800911722ad446a8b0111ae09540f687c50f8e1f243e687510e8e1d243a688ab0fde228c41386ed0dde0a9c364840509f213c40d483d9007a12f43b2889910812c060458ad311b2002457d81ed047a08fc57fc23511892bee3398afb11812bf61d783d895f71f343a688270f8e1d1c3d587c50ea222ac33187210016002400381870afa1bbc34d840508b62be61ec88c8956b288c05d80eb00160024341888b111a1d443a388ab10421bbc20284f107b2233446483c315692bde12286c895eb1c6c33b88bd000e1c34385850f0a22012c3088a8511a623144608a8b0b062bce3e5818715e31d2c3d74aef8cb21f14456887c95a719dc1054abd847a07b2511cabd15a6009405d8163119e194432788cb027e03ac04580230016002400088b915da236433a8abf144623241ec881f0ea21f440fb88c301420a3c3bd88c50e6e1ae43c780f695db1a9c35888d7119a0f1426285010949288e33a8a230a16233438686ab0e2e235a575c4dd09be00d2574c675157d2b4e5698abd957a232c0b1808b119e2ba417e88d895d304fc0118001117209bc13a80f501421e3c44d877a95cf07a455b87c6957b2af446a4a23917a0f1428a84a5095610a40b0871106960df4511833095cb1b24571c88d15c3228444f4adf8d062b764468adb8e8e1f1c0f64ad995321f12569c8cb157a235401280bb027e022c011800111722b1c050877b0e6e1e3c07a8ad301ed2b5633384490d412b4e4608ad311b22b544674ad788921a7a56ac6710012001c22781d703d21f143e387cd0ea21d1c3a688ab0f56209c568818714ea15f446486670d352b4e0b188cf05fb19c4227871b0a16152421184270cba0ddc34d82fd05c529d6005800914e92b463928acf8dda17bc4694acd87821092565c6710afa160c2c488d3118e1c64564c4530d352b1e00481d503d207dc562ca130f892b0e3a38854957b009405d8abc958313b42114abf878211142858422957b001c460858714db29b40c3421d843a1eba55dc51708512ae60058009111622343a88747115620841ec88c90782111421184ed0a161bbc46c4025804a2302559c3c315652ade3a3888d0d052ad646786ef09da13c44668ab3898212923e7c74f0f9d2ac62ed864a955f29fc4464aad8e9a209a555c827155321443e64aa791422082552c3c1088a108c285850111b21ac44664aa3884a2a8628482e2953f0b2426a83f0953b1bb454dc88b153322b44554a978ae62a56530888a9527223c4488876951b145421447dd85ae15ca152c80b043b21ec4494025817604fc045800b0012009410e857d03020a9404a88c30b0e23543398a8d0fba193c32881e90f9a1d3441383d91192199c467845b0d362a4638d872111b21a9c46b47dd86ba19cc07580231176002400088b90fba231407a878f04161cdc133828f0ece236401e81b30dda22ac3a887c503da2a1e11e82388fbb2a2c0eb87c50ea21f7411f8a8704512a363398a85118a08fc54587c70e8e1fbc1538a878ce629ce133820a94e322ac3a8888b0d051e9644487a4854b0874465858711aa19c42be85830b12234c463866508a629cc467421d804a02ec09f808b004622ec00480070002) (ReplayFast.packedGroup 6 0x1c4c55282a6961709d43774b03800e05ec2c4818695f71eec205482d912220b255cca3d08152a2e4568828909328cc375480d82f6061a150c1cd0315008e0b180e68003008c46a800100120a843288ae68543008c0008849012a0a8455c47898ed621bc3f342a1918619dc46c865b11aa002400386831116223444a87510e8e1d3445587c70f1207b454580c7047a0a8412a88c50dda235c46785ef101a1c8c4694a219442210a55cc849004623540008ab911b20024341888d0e8e1f1c4108b071192233c0f68a8b047a095446288d70cd61c5c4064acf8a9a15fc55fc2d90ae52ae601188d51092000400480070d06222c44688950ea21d1c3a688ab0f8e20843c48b07018e23240f682a104aa1bbc46b84f10cd62334539c3c30cc1212601188d500021a0c424865100122aba424c8cb00462354000808b1092230c33c8a72954b095446b4a738012001c341888d112a1d1c3a687c70f1207b40f480c70542195c55c88ce909300240ea81e90f8e1d1c446800100462bea3d7c36316a51dbe44c88488e97213c3a2c03d0e8a1dba011c0010046025453980bb0ca200240f4874b0f9a1d344138b070f5d2a46125822a94ff214c456880494e7008c04a8001011629cc3a58009119e116c4648b07104e1d343e681ed047a095411f88d7118a198c406c8bd04721b6c36e812510070d6401a47af900623223a5c8c30e960024467880d0cce198c46488d70f5e2c1a406c1630ce6002c00480070d362d642be88c7118229fc0c587ab0f621d1c3a687c7104220340f682fb04aa0e2c46b854b095a13541ee88c894ff07342c988d28f0f2a2c462474b800e002406387870e96202c4618673001629fc46b86630d362d642be88c705b20bda539c8c3119e1c84392871b11ae234c46c867314e62c1253fc255167528d613382068047022c46580230ce202ec467844f004e236435888cd05fb0f145a540bb9522233a011c8cb162e008a012c65707b1008e05d88cb01160bf404580230002232c05d802504ce19c453f4025804a0bf646c88cf004f19c445e850b084e1c343848a1d02a20bf2012c027119219c40048abf118e233c51a86710d3615f4552800b0012001c40f88210ea21d1c41d8783100e031c17b82fb02c60b3c1c58427084a152c2768501075a12b40124abf804e23243388009159e233c51ac663154a235c3d7c82704aa1d343e681ec804f19c40048007078228d421284ed0f5e1d2c3c387cb018e233c55f88d9004e0a840f647af8ce2199c34d857d07821094167800b000e1ebc40582f7118e2d64576cb33161d009e16786670d3615f40058007159e231c01382f6959f2d6446088c302f62b3a05dcb290176099c4658671011629fe13a8a7e95a3180c3754027804e2012565c1d503d102ee4658b171652232c000808b0176232433888cf154a207c3a888ab15a12a960058009169902ee46586710002022c1e08a35084a13b416780bb118e233c39288d30016001c37788ab0ea2201417b858f118102ee33383c1166a233a000c0bb16b610ac058808b1196000456588d5087a2c8c46488cf11b20f045768aa50d661a9c358865b118a235c46684cb01fa02141fa4acb8116232c0008b0b0ce22d74463842b01622b2c5814b0b8ce210ac32e86630846235c35588cf0a022332581c6710d3e2d641074acb965e236433886a70d62235c466866315470f143304a858bba00d253fc20b118522ee2ca86488003000446a808b11962c8c46c88cf087e231c05d8a7f1176161c46048bb8d02222c3a888ab0dda17bc46983a5117529fe465808b04ce09d45ab88c28f671d3c3d948bb8d02222c44787510e9222ac3f886ed055617942fc81bf11a2165439dc5cf0c890006465808b1596230c000873a8f5b22443d6473b8cca233c338842b16b2231c21d88c907822a8c51a40019596230c46580bb0116000445c8a7f028a02843be873b0ed22ca433888bb117209dc137803d118a0d745424a7f801229fc59088d89597232c3388acb1616099c13a8b0311b12b2e46580bb159609d4594cb2f11b12c260f689f50d912b2e53f88d90e32234c4608007159605ec5844a7f919e1c8439288d7160a234a012c48b1199008e012802314fe2ca404a88c3004610ac21b84350862235446788c71192199c5488b5894ff1944004800714fd2c2e5858ac696bb10ec4678aa511912bfe1648562956b177432545df8bb61b6a10bc5df0069008e0128b2916b6085c01149f593ea1f2210bc26701d62cec11e821715fd1e3e4fa8822804704fc0128b29012a230c5ad80228f032c1c46447678cce117c39bc5970d41008e59d802316c22362011c0070012031c3c3874b0f5e1e043a888ab004622ec003800111721bbc5ae86ed09f213c407b878f0e6e1d9c01e81b315692d86075823d16be08fc4624b5f851e08d25aec0231176000445c86ef0dda13e427881a916292d6e04a88c3001210ac21b84350862235446788c71192199c5ac87210e4a235c469825503da1f1c4608747039a1fbc1564b598ce62d4259dc009000e031c0f68b4f0f052ca60458b3b1652099c4658b578cf2082a519ca3311552ca6011813f000222e459d81ef01421dec39b878f01ea00945944b558b261a6a565c66515952ca6545823f0f922ca41544b5386ca1baa587c007161d2d462cb869a969f))) (q (q (ReplayFast.packedGroup 6 0x242a60ac1fb0caa15d25fcc8a90f9e0792291cc1517f2148c27684ad183930864558c1f915a21ca60ec92b120624bc3538b0b183722ac60cc751113a1a4a60bc7810d91305620e866d181e1072609c245120d30463338c0f8cf22dd2606c05900ae029c073c20d01cd148e20e8043007e132c26a85229817289c3f74c098bce301e2a68572980b015c164830a980707540f24c01847a16ec36d4bfd84ce2ff43154bff84ce2ff62f2870a97f7029c5664bf9805e00c4285851509ce10743358bf78cea2dd61e08660883b00c40178b75083a142c28a84e2883b107448d4bf58cf219825d9c6af17652fce2ea85b68e7f0b7c39f803c97e3114c3504bdf80fa07a2424c17b0ae910764978bdf16ea243c27684ad0a5214b42808917083a249c33186710d3e212434d4ac382f619642ba8ac310fd212635883b10b2e164c48588ff124617bc5f88903041a23ec03e843b10920f5a5f8c6b103aa05ec13a8b0b17df07dc5f6c8b10fab22443ea4beb91622fa64488856883b10744974be78b0e23fa55bc3d7156e20825f2c43d16d910765ba8501122e1ac448783b10a5a14a45ef84ed095a017402d841d0ea220ec455848b09121bac37780eb062a1794133826f120e08d436b8647124617a42d8891e883b222c5f0888b103e017402c80570d021a0c2be843912160c44189841d0572038403783da97c710f43414be18d0610f447d4bdf96ea00c401784eb0a0213a25bacb7512352f7610880de97b720c442887d897b320ac450887e97ab05ec47f4bcb881628f41ea4b758a522dd25dfc07d11f52dd648789131796249c5ba84ed095a2efc47d8bd512262f5e217868297ab10bc5e8c88d0e8e20845bd4bbf885e0ebc02e805900ae038403788ff175e207c41087510e8e20a4446840b0d0a0b3c2be8591177d2f2e5ba8913121e13b4256805900ae00bc48d852d17a22f2a5e9c2d915732ae45d74bd1875e10c403e8baf103e1d444148bc1120619cc332869b08162f3e16c859712152f360e68188979723ec5e3c08901c12dd6045890f12260ebc27684ad00ba015c5e38927085e103c4148751103e222c1ea82b90d0a15f41898b74978f00fc056805900ae00bc5e3820d179302240744bc7807e02ba5e2ca8b11152f0e01f802f02052f0604a840e977f0c444854bbd903e02543a88829081d2ed65da81e6977707343154bb98a0a151a5dbc3af07a92ed654587c4976717a43754bb1812a240a5d7c3af07ad2eb626286dc97571c5436d4a8d8cea2a325d4c7150db11fd645b82a90e9f1d3c3fa4ba78bf215ca5d2c1db03f12e8e16c8576974317e42ba4b9f87721cc25cec26903f12e6e50a81f885db0bb40614b9982ce01e4060473591361cd250fca1f00792e5e04a81fa972b07540fc4b938b5a16ac19c832097231abc2fc821c971f01e40f34afd80fa2bf25c6c1d7171708fc0f24b898466241a3acc75900592e1e2768546970b24bc2f489229707099c1194b8184aa1b2455b889e93ef16f44fb888e96ff22345bec747113e1a4a5bdc3af16f301f41eb43d387a607b25bbc44d16eb2dac48547338cda243a398c7330e612dce16c840a96db19fc03e8b6d11292dc6362807d16df229c5b6caad07ad154e2a98b6b8b2223fa2a9c91f0d52154c2158665124e2da63628b67913e2d963a387c7911a19fa2a9c91f00ba016c2dd85bd1246154c325469384aa1b222a9c65b0856247c02e805b0086010434989270aa6191c47f854d0bca187c3868685111622343a8874710a61f1c2ba857302f60b644818913051e114448388fb048a075c5b1c07d03cd2d860c6848b091203b4079831f06322862378c26f0de12d761e184a4956b0e8c55a4b5b86a60d3c2b14b59878a0f042744b5389b600d25a6c35505992d2e02c805d1226246c227854896932d244ad8581129d2d262c48583132d2cee52d86d890bf005c06344858d9a22743a8885f10fa16a42428658966b119c2a44b0f961e1f1a566c44b1599177e33585de96671a143a68b2f885e2c1a594c64b03721902591c8b1166219fa405c87b10152be600481d515cd2bb62dd8562958f039c072812701112a9626a82c907f51d36553888c843b09d437640bb843a062a013c02711aa000445f80bb0e9a19cc33788c311b22a94460474d8ca200243a68ac703d21f1c33287470d3e1eac1068aec8e9b1944327800b001207a43e686650e9a1a6c4138af88177009c05d88d495f310ac2318af896431d44414840a96071994350480d8d8a1e0654c889c830717bc5a4402791aa060c00088bf0012009c465880d1642196c33988c303aa07a43e387cd0e8e1d343d588270f021a942cb88c716062302590c001117e009c465880d0cca1a7c563c469119d2036004820d118623040ea81e90f8e1f343a3874d0f56209c40686650f021a6c3378ac68f0310ac2318780960b18245084027800222fc22b8671004e199434f40278ce2000445f84570116002410688c3118207540f487c50f8e1d443a388ab0f56203434d865d084613b4467802716162362406c0070afa20320c1c8d50116060c46787210e4a1c6c46b88d311b22c141338275118619cc1034b178e8e1f1c5314b0f91421eaa0c1c001117e002410688c3118207540f487c70e8e1eac3f78183158f2364552c27502f62b1a0c1c0070e32234c0e6818303ea) (ReplayFast.packedGroup 6 0x240c641808b0afe0f7c1e280b30932107c642892f0d02222c5ea88ad0bca1f44388826717292f561678bd51205321616789030bde1a045eac89310f621645ea857889333204495857f0c420104021849899073204495857f0c420f7c1e280b30082010c21184998cea187449785ef0d021a9c1ef84ad111a223c4508891113e22c43a886c50d921bb44ff891f0b7608f413389070b62126411a4c8187be31fe262891a98fb19e452b4c7b83f219443764c79881615cc63bca49105d31d602e8057008631ce173831098e32a6c3754c6f98ca1bba5b2c8790fe512465f586ea87bf0f7c5b2802f006213a448b892b0d5612442568c67124e313c5bf8680989f15f42c28c4e98db09d45ca4c67878219b433886608927099c1024491816601741ef8059005e00c45b284e70a9213a4336892b095a1244497871b0e3a124c4938923120e319c635caf7189731a4451449196ca12446254c699122223c3404a838b2e2a0a633c57d0b16313e541890a9897244c48b84f116ca24ac35584ad1836245c49586ab0dde099c1378b8896cb0f7c059805d00b22d94625892296cb2d9436a8c57124e245c627892f0d62317454e4c6595361a02631cab10cfd31865e2868698bb099c62e4c5f8b66247a62ec03f005e09bc483810304692d961ef80b316c92a0e02e805715052d9602e805916c9316e459862f10f321ec43c4c5787be02cc02e805918ae2d9262cc581157d315e390891a98ab162c21c8c538cfe31463a683d4989f0f7c02c805d0166246c38b8548989b19d420f4c4b923631263918548988f176c02e805b0e3e164c3254c458592242a5b2c54912350f9e1e0841e87bf245c059802f0062246c29c83df12262d2c222892709d214e42568445121e1134485845107ce23ea554cb651041209e4138aa903cd0f9e1d883e71246162c5f24c4384de1bb260ac6750e112f4e2f782d917572bec37543df87be249c48d845b08ca242c23488fb121e245c1db842b095a2eac49784f100fa2f4a5d5c91b0a720f7c493845b016619bc386826708d223ec487842b095a2eac483828f1206025403e81d5175e07e4509881e975710ac256807d175e209c42887cd03c50f7e48b891b0a7202cc0178031095a2eac278892f07be243c2748c15120619dc384870d051e10ac020802f008619a4621861b0baa098436d4c4380ba016c61285db121616543254c15922e13c449784f309de0edc2158683111a224c44588a110f622b441088590fa220a45d78c1507a9310647d858b184f119c4854c158e92309c133870f0bca30542048c3f83ea15e260ac42b11b6013445e841105b20b6c485846711f601cc5238c14984f10ac46d804d117a309c20881fd03f20b6c0ee8a46984f236c02688bd0812025447d846712160aec52785770caa07da3a4c7490afe248a5d8c1f9149e07da3b4c76900792da62cd85628e0b001439c888911fe1da40bc803c87cf1d245f243df922e2eac278892f12360edc29c842b016612b41f383df08b2117426a88fb12561aac485805d00b61c1461286490c8e15f42dd8b688e0b242c61389230b1619fc44588ad10521c145d88708987b0b6420847058e0a1982613c70f184a248c2c5867f111622b4386882917630b6433b8bb1082130962f28c2b0b0a307616c8a97952e19fa5dfc58b16cf2d9c3a84bab9236245c1db842b095a1a0c446888b114222b4410882908162eac26a890f175e2efc23382d912152efe5df890e979f073447f4bab922e0edc215888b115a20a4207840b111a228441e889f11b6013445e84ad12561aac36286c90912122c19c810d033a0ac40338a189563163447f49f78bb62eaa3a4c05d00b615f455845238b221a1a249c4ad006200bc4958493122e139c355871b0e3a249c4918b7f13e1124e24986ff0df6148c38d871d0982249c4918749121d1d4635485bd0d891d2649584ad006200bc3308b59092a244c2dc842f123e1a0c35489f68a47124c37d8031005e148a3a3c30b1215148e53984ea892708cc36a8491805e099220ec1d51459103633a8422816730f44818c25184e00fc01782650166241c5af8493020502ce613892b04aa30f44818c250922249c337841d0cce30744918523122613b42568af703ae227444f88a30ea21d1c3a488290fde1f2448d845b098214b434d869f122e08341db81e711f623fc0e68bcf055a02fc059840c987b12b420e8c27125609540ea891b0982245c3558c3997f21b22617c7490f920792248c52312261074248889f0e8e22343418681086615f4617890a8923309c49584ad0d2612b4613892b0d521aac48f8917092230e461dc2550d9d30e62dd85b6983b3074296891a95ef1ab457b4c37886630d62c2867e985f017402b82c9062630b62158682983b12b420e852312263094613892b00ba016c61a8927183a1924618888d0e8e227c12a8c2e983b17943048c2b183a15f4618888b0ea2214c2b982d918593076495891f0d52017402d80570c9616ec362889f0e8e2234341842b0866307261ac66f0cce164c34d845b123530ce32881f6986315f43404c2f80ba016c36486cf0d5216ec48f86090c8d30b62ca890a985718242a6891e98531d1c44f86c4984f148c20e8043007e132c26a8520984b148c20e8043007e1494260852695af19c43338ad6984717bc3754c1d9506)) (q (ReplayFast.packedGroup 6 0x22b43b647bf915a20ea0cfc7f7033d01b63fb806c8f2f1fdc3f1478b8fee1e2a3b1c8510ec51e56428883086e721ec1b94659910e19623b9c8850cb11dc644086588edb21f432c476b910619621b9c81506e50ade3fc82b6833f1efc0cf414b8f2e052a08ec795023901b63b9806c8ec71dc4036403d8eda00f23afc76b007900b63b1802c8ebb1d7401647438ebe00b2002c74300091d063a080048e7b1cf400247398e720012242c6a909092d8635b8b60998b10cc6624a4f801e293a523c011148d27b633e89ec8de31acc3784acf8bce2b3a59cc54d16712cce2178b32813b003c04e41cf80a6073a0b4c05102d10206004808093ff1acc4ff40a1801e028204dc00f0135027e007809e82ff00440bf42df80260b7a160c00b05810e4602a83908037001c00d4019800e00621c9c05507250076003801c9a371a9c4fe4d198d4e1bb2581c597160532be02e8cae981b115c6064c9d8cce32721d3c05d074d0eae02e83aa875301741d441d180b607420e9c05b03a505c602c817082eb01640ba417780b205da0b9c05902e5345e1a483309a2b10dc5e04d1382620992688c32d0b61343e321837b0c95219643d88649a0f341c34147c991221f22686c4f11341218645088609a1719bc3854d098bae16c41a485629a0f227c4464d0582b208d2681c3b7133d174e2e980349a03046436447658eca00f267fc6750a161c32603c2d9180d0b0e17c82fb055e0b0a67ec25d0d9133ee0da81b303ed33e608c81e68ec300b4426876099ef13c467ac3b7081533ce3548cf18b7a1b1a677c1d5012a07ec5ed841299a333443144ced8d4e1b1a3c4c78900791cd639a80048fff22243ff4ceb80de079a3fec89b0ff933a6090808899cf30843154ce5812a24e244fc8a1113e1b1a671c5f90dd5108632f842099c308f40f24b038ce2114c5814cdf8ce22c0a66ec5bd1349336e28a871099b32a5433f4cd599aa15ca60fc38b0615214e60f885299af0edc4d04cd58ca61042669c62b19a31b1c667cae110e933361638562999708ec11981231411215e44888570ae933261e184cb0dba2d74663c4a30246296401a4cc58b0a0b6433f8bc50825330e27d86ee989f025421a84109867194432a8c4f0dd921662bc885710b2224443d88b10fae30cc3764cc192ae272c4e88981039a09bc1534cbf846608e41468102997b194465dca290d052d4e26c8b52997300cc1304cb78ce208340538208996b057c14d4cb38cde1c6434d4cb1848a260a657c353074d32b60ed8cab84d207da43fc87f0cb132a6107869c990305ec6408572994f1844148870a967b19c42298b3c994b176c5d44ca3852e1c32650c2950095327e0eb81d512c532761e0844907e9326e14b851f0e1932661718428992f0cc4253476591321d9264ac12d042d2f6632c8bd90815324e3978708992300f404d876b10de1dfa647c1d703c9320652581f68e77320439d48ab8e2622aa646c1d51485322e2dd8c898d4e1b12410c1cd0c611cee39d8820990b15f42c08c7512151d1e02e8057059e0b643a34b798ce61982414caf7120d208649584990166017402c802f006212b448784eb075e20a42a4842b08d2119447d890b05b22084450882b08220254481867316f224bc386809512060a3c4838af7183301f44538aad175d2de61d7805d00b215242158c84915719bc384482190422de2414c49907fa017402b80430a721c6c39288291216165c6394829925e248c2f786a709320ebc25682d9085a160460c882910a622ac20885790dda022c0fa82671206321e339820a9507117c5414c858d4e017402c854908d223ec5bc882390462244451869298ff1e3c1ea4b719122208a584c3af16e11e16448878489330f7c4898499124e2c241e286710cc61982627cc7f11652dde3388aa2961b0b342b14b09961212644938913005e00c4224844f09d52c261ef8499124e244c33883c5161a2c225a5c1cd05552c2605989130932249c33883df078a108c0458b09120624ac02e8059005e00c425684eb0a921c6c49786a704ea07546438692961324ac4898499124e0f7c05984ad123613042278b4b121e303438d88fb125e1a9c447c25500fa2c22404c8910f9207b22a9c89110111266489802f0062320424c888f0aa619fc5bb8c4f09d52dde059805d00b232145bb8548990b0f7c260890f0cf20f1405985390846029c5f0488f8cf20f7c1e280b30856108c05388fb087a246c260890e8aa724ac2a9892f0d4e12b45bf473b990a0f7a24cc9030aa624bc13a89030aa624bc49586a70932248c02e805b1912228c44e8891115a223c45586810dda2e442be85e50e76247a644c6a7095a1a4a643c8a30faa07e23edc7f70fb531fe52485728aa70f7c63f892b190e19d41ef849912460f14059805d00b212b4260871d121e152460a844d0c12242c2a98660990f00bc0188c8709d5313e2c2890b088e313a643c66d07be19d4551449987be1264642c4c1123512661ef8c7f0931320e35786ec97ab0f1452b4b6d8cf22a8a24cc90f093210ac0178031095a24ac275844d08a2242c47d858b0cfe2234450889f16da193c349449987be02cc2568c8109320f1433c8423014e23ec20f82cf125615fc4f8888d1126228443d889f10b21d4448f8661125619b44878be50c9e194c36285730b761f462f285b28933) (ReplayFast.packedGroup 6 0x22344458ae10fbe2a6436382290dda16ec2d085e50b6627226e7c283139937360eb8d9903ce01dc07b4dcb876a01dc1eb4dc994921daa6e3c59708dd29be27c8a6e86df0dbc2054afb89f22bec5684dc58496370e4468b4f191d370657b8dbf914636f63e48a629b1f1d946c789f89b7701ec0634d8f8eb20af439a419f833e075c4e889cf12361acc6dd89a30786132c3358cc90dba331c4e6823d09da226c6c788b09b7727446dcc9571232233c4768479047e36d46474db78bf2272269bc6731a6d36d611f826f0d66075c3e287cd169e2a2454c8aad0fde08ac11486ed0dde0aa41538143035e0dc408481c70eca27e43a287990eb22c44427816901ee13f403e843107762ebc1a083d89b67272c2f489c895831f4c45781f90dde022c5604b3b8cc6175459d4b5188d62d426d8c3af137536be13489769b5b209c5d74d438ce2115c6a14dab809e014c0c54da981d612926d3c1a9036606126d2c3b500ee2ada15ec3b3057a0f52698c1f919f634c404e4d858cf23612606c90311f630344894a6981ee29a40c94ac98ce22b226d1ca5b0db9368622983129b3f0ecc2a887709b3b0ebc2074d9b875e1dc26ccc1d70492365e03f81e69b2b005c0c44d938b560ce42d64d91802e0bea6c7c7c91662079c341806f08560fd26c5c1af1629331e36e8cc7094935c62ec86da9993198c26586dd0db20f0c66485d50bc200d4091812d09520fe46a6c37f1a2d315e6c5822a83c704b4130419f98ae273c0f189cd033e1f3c44b82839aea1a020cfcd3513a2075c0cf81e9137a13dc27a89a30762246446788ed03ae01dc6a688b11aea1a0444687f7050627246b885e50dda0a046c6c54f13f50a0e27b84f51b060a0a6bac58712ad35364ab8b3116c3161c34042838e6a2d844fc419f83ae07a469a89a3137a255c14189d1033e226a371c0a70405067e4d1807700fe26f41d88919119e23b40eb88b1115e2cc43b887e30d02122c244857d01e2067c6b789c88507255c0e086691232233c47689d103ae085425684af09661d6c371888b112e0a0c54c874f09ea13dc6ba89f913922d8614086010dd91b8e25686690d021a0c2c683d11396079c2ed86e28507246447689d1042a222c44b8a990e9e1bbc3758d7505060a044e485ff13f1078e62b89a3137a0ec44ab89cf03ae353469a82150ce2198c69d893f00fa2d840f187c50f9a2d3c3b68aad0fde0f5c2568d750a9a272269dc67108ae1a6c34f8593041a272c69d896c9b171e5c45b4d758dba1b6411e85d119812d86215843b0d36165c4c945a38bde272a123c2b907b1088e33482228383075c6ba419f856a22bc3f188b716c20c6418e85a30e6a1cc43ac89f9048e07040cf4d7f877e1ce24f9c67913e5352633384490ce21a6a62bcd3518ae35244e888ed139e233c48c891b12ae26f44e68d6309ea13dc6bf89c89b13352c3404d878782112c6c2c0a7084535fe2c38681111a35fc4494d838aa236061de87f69aff29240eb854d0fee0efc1de8d7d0aea17f44fd4d7d82f227ea6a4cd4913a135ee6a58d798b221a02638cc710d012d6e5ad83a69aef25746ad89da9aeb091c0f24c579a9a273c33684490ce21a6c2c9857d1a6a315c27683e7059e274448d89cb1ac617bc4e4854d0ae629244598c429ae705ec4504c5793a2075c69a889b11621f246b98c5715d535ce224866d0ce21a6c1e08c9d07e201bc2aa81e70dc708f43714b219642222a6b8c6690baa16c436c86db14b235b241fc7e1107e2d841144d6f8cd2175436c86db0ac60d546b6c13109c535ae4d1842d132535a63dd86ea9acf1d3c45b4d6597a6266a6b1c66d0baa2bac36c4d6185b231e26afcd530ddd357613f8a409ab707341534d5991621f245c64d578a9a17e43fb8d55915e1baa6a9c8b11aa31f246474d4d9a9a27426a7c6831a97352c4464d4d9a52352669a8d491a972d3c5c64d49915e226a6a3c6731a85351633984631a87083434f4d4181e6286269fc7350ef6026a69ec35d0ec9245e48b804a9a7708fc41bc1cd106d34e60eb87f69a5b34b407a4d37841a1a7269ac6b30d72271a699c2c10e621fea698c77d0ed134be3fb88ae9a5b2c444fc4d2b8d661ac44bf4d2993a226f427889b09a4f076c0fb4d2586f20e0c1884d23930609a41154d21812a104a68fc017031534762e985b297431ab43548982966f0e0c17348ad8d561aa44df48a18a9a2e82448c891113709bc37748998bce16a2448cb0b12c5222613f86ee910f1ab4353898a910b05740564883939a264c21f893e91030b14185486f90de273243fc5e71391008602b802090fb249c01a487b927a02544b5486f936210dc49f483d87ee04bc1f844c9899220f2434c24b0d8d214635586ad12fd2136019810090871fdc2bb840703f520f62668034907709a4153483783b609a40bd81f70fd72cdc153401b809e006a00cc04f00310076027801c8037003400d4019801a006200ec00d003900b63f5802c800b1fac00247a18fd61e8201ec84d00791d0642687408ebf21bc3af474390de1d0a39ec86f0e791ce644487389063222441b477d91121df23abc8890ead205644d8868901f226c42147f99136203a3dbc89b0f6d1dde44d87768fcb22643f247b591321ed23bcc8990ef11dc644887708fef228443f42b791420ada3f1c8a110791f7e45087de8edb)))) (q (q (ReplayFast.packedGroup 6 0x16402e80b30a953a0633584d51ce30f041fa4aa59ca22a944ee8e811ce12a965528d5e9d270ec40eb807701e61d8a748c05900ba1522747c65b0cba107a746c013001e1042745c75300353a262a687f69d0f0e44016881c9d07123c24480f301da12bc50c4d7b9af63a0c718c26f1c613a16053820a9d0739bc740c8970e9e38ba6bdc9db1af6265a73fc6b304de38b46b386ee954b2a9413786b31cfe1bb445888b716621d3c7378d769cff17942f48e7d1cde28dc4ea4e7d912e39ee3a78e2c9cf3029c5ab4e319aee08fc7184b2d889a2cb273bc3c116492a9635981d713b623c4490826f047e2a9473b8681111a222c44b8b4f0fbe2a643a781e7045608a458f86ed055204440a181af1c352a964ed823f0cd2075c73b8681111a2d3c0f38b6300de269c22c8aa49cef161c4ed4e7580fa0f62739c45918fb130463e4d77847e35da738c9e113ba39be2c686809cdb0df41714e6b85b239a62b986530815399e1268e658b921b1a731c1a903660622730c59515fd397e2e286c69cbb316c3764e5b83be08aa72cc4551b09395e0bd8d269cab05540804e5384d609b44fd4ce199c2383a728c06d13a1393e1688e3c9c9b0f0422383f09c97017c04e4e4588960fd26edcdb9094933060d38188962b29141fb419f8cd60f0c26583f480db075c0cf86b300da23b4467891912ae33044e7824b04de2c544d18e4b0dde2c7c3768ddb1c8a3934451889d11521f24544874f1b3208ac15481431c37386c0b44e4d919e24644768af7096236d45314e4b8496075c45888af116e1f2457087df0e9e366457b822b055212c425c81371b992c56137824b0d660f247248b1508f234a46f68dc09c9309bc723c6b317f61bba722c24b03ae2d8c3e287cf151222a41158af7028612c46e84de3896212e425d87430ec21e4c3de81eb00ee0f3407b8771006e378a6f6c1d7095a120464e822b00de37b2660c2150e3e08fc7188cc09a7712b469d49f593ea079a721c46b0e6d39061e083c31a5138fe16483f69c7b0ee42054e3b839217243154e39905a10526afc26f047e1acc6af47378cca1cda71bc3af0815039e053845701cd38d61378e33847e07341538e319aa21fc2011c08b00452e3e5c781c10eb538be1378e2d847e356a715c66708be165c16483130ac60c3c1a98377075538a601080e89c3f19cc10247299c3e128a036c19f00da1aec3944e138b9e158a63ec3c316492fee6de88b0942b1ed40c942498cf22fea036cd5900da273c4ab89cd1c0213b463e893f049234a46c38e2893db28543404249927e255c4e7847913da112c12449ed939e27b40eb84ed139e1a0c44687df0786132c25280eb0d66384a4f6c4cb078619ac4f64d5d871e16fc3144c7d89da273463e8d291aba38a64b68e2784fe2b9a6aec3c10cd62fd263ec0b1139a19ac0eb83c3099612946dc83f507f210ac341888b14260b2423a8c7d1aba25b2712c7e3091d388e00b82f69c4328dc4ac4e1f82b212a270ec5d10b65386e3af879e9c330c542d84e178426081270ac5911a3d384e1378e089c230fe46dcc12101092b9e2c3817b0d022854693424996c213b40eb8215111a222c5a78a13049234a449e8d871aba25aa124c66b0786132c1f883f516ba128c037812102020d240f38047007e08f419885d91405027e0eb824880db1acc4e6889b1346075c036807d087a2b9a036c9a31b7226f427a84f709e21acc1d88919119e23b40eb8d750d02223444588970fee284c13786ed0c0a15b42a789f90ed207dc39a877d01e601dc04f806c9b7336e44d14d8b83ae079c115822900ee050c6c54e0f8cd217543704249849233e2706c3450eb5382e3db81929c1308fc1154e0780be07a2702c07d155d2e3e0eb8249171d006600c82f89c07224c52485789c031acc44d4dff849a1b1c0cb822895ff19b457f4dfd868e0e9a6fdcd7d0ae9067e0cf89d09a772b8457b419f9a76075c0cf824b042a221c4de826f14c61f143e78a89153222a411586ef09022bda6fcc88d11161f7c54c822b09021bba6fbc7810ddd34ee69d89d09a8b199c6a24df5827e019c07b4df3828a04ec0624d3b9a7611e410a819f110e09bc58ac919119e23b40eb824b1bde228c44e87c915122a640f3822b0dda1bbc58f810b00c2376c0a18b149be32c4407b4def83ae092c57b86c7068a2a3c422810f023208ac6f6c1e70f921f82422c4bd0e86211257ccaf911852a3e0eb8a8e9bd71f240f54de98b2625c26f3c05f0776103a6f2c06f1939378e2d2819280030024003800101853786045820a9bbf1d8443585ca9b0f19e46c34ddd8f9a2d040614dd98b7616ca592c66d1649373e1dd8067081d37360eb81c103ce1d0c030879301ed34ee4e8819f042a221c13789571b9e37340eb824b1bb21bbc45888af0f9220b457087df03ce2bdc115807d079a0f4409f893f0cca103c69d89b09bb3075c125814309f608ac4d887e10f92079c03e893f0cca34ea6e6c4791bb2246446781d70496376c6e686ec9bb7075c12581af045235443f04dd99232233c47684791ba9375e03b81ea9bab075c1258dd1163e373645888af0f922b843ef8d9903822bdc11584b91b9a374e3c687589ba3075c125875f0eca1e4c6e88af70d8e12e425d8759151f07040cb8a8f0f8937460eb88a3113a1f245448dcd0455373e0eb824b1b9e) (q (ReplayFast.packedGroup 6 0x10c41d787cb0f8a1f344058a8b155a2d0417c8b7307ae217c1c584ed095a058c77ec5470d2a150a41dc1cd10753bee16c8c08976b0ebc218807d176a2f0277cc14f02e53bde2e885b09deb1db444e4ef386fe12a20bbc17702e214cc0a8870c9ce311147384edb8bae00d2769c17b0a9e07ec04b87389d43104463b857694ff29fc17c478b82f6025416c8589002e313c417883315e21e2c3ed8189018a0a8c0fe4d098b320c4a59dc37705cd1a4616d82dd13f51a3e33989770ce226ec347868b0d22196c49781d51da63b6c4b0817b1de626b41d78d09133a0b1c59d89d90a9a3b9c50785db13be160c75088550fee1ad44e38da30d6e097c4c54ee78db61b646b7c13100692cee59d85d51ade2d4c36c4d09935a0ae417482d90b123b9c2bb85790a9a17944ec8d0905993b9e21683af10aa216c5538a7b0f2a2edc179840b095a0e2c7734ef392ee25840bd81d5125e33244e383b71ac60b244ec899d0a9a1ad416c85890fee3bc642a85769ddb097c7764eef8fb61962776caeb006a0d5c36c4eeb84ce08d276dc9e50ce625dc0ea8eda830b07340c24e75875e10c473a4ee984aa0792773c4ed0a822742772c5cf0b653b8e2e786409dc30ebc218807d104e0f6276fc3a506213b761d2854a9da719cc4bb81d51da6279476dc96102f609540f287c5142607dc133826913163b661198ed784763b5609182649da719cc4bb81d50d1e1a2c32d896102f63b4c4c585631daa1b7449782231b46176c57589d9138e34d44ef89ad0a9a0ec43fb85830bce21542ba4ed582f6075411e81e50f8a284c6554ed38cb61a3c2b1892f1da6097c5074ed38cb61a2c49786dd141e3b4609282389d9f091441b4a938c522a4c3404ecd8cce0fea0d5c1ab03213b2e0e6858d0c5d3b2612c816705593b1e0fc8ea904e61d92762c6c70d8a096412b833d1d0d3b0e32a81e4860b135433386d90dba0c1401a83531d8315042a5815302e10c16094812d06093afe14782329d7b283435c89809d771ab475cca0d13013ade48d804a9d6b004c3ad8eac9d67214c3154eb1849612c4555c1e715560f5a757c15501553ab61b68eab829227e2754c1f9036207ea168c3b905a21042752c07103b2079a202c3f507ee04c42024ea193b2286e2a68a1a8d4b13542a046a38d46196c3524e4989ea2b42723c12d0109382e212838387060b8a6f7c43f086a26da17dc055009e0bec4844ded89ea1baa6f1c4c507be2d4a6eec3b10915375639186dc9757135426089c4813b02742d3895b04de1acc5d58dd50dda17942f489591b7e092c3598dd90d8d375646088fd0496075c45888af0f922b843ef8af70d8e399c1148de30455374621e807d1b9b1a0c528ca5103cd35de2178d9c9757237c46088fd0d66391c6bb88af164d2a962fa82d517552a3e61788b08b4f02742d38aa5151d35de12586b303ae2b843ef8af70d8e399c6e6822b0b8e357e0878844954b38bc6de87f0951f3924137892111a6357c6df824b0d662bdc36384b909762a3c3b0886b154a172a0d7c1af13f12a960eb8d510d661f844588aa49abf36fc4d3892111a6092c3598af71bde13c46f689b49a630024003802714fa377445f4c578a9e1dc22d3c09d1ca2357c2d38d7718ae34c4137892511e6235412581d709e237344db88a308a211143e4894516c626a262bcdbf1a6209bc49288f311aa092c35981d715ee37bc25d84b91ba21f145b18c57128a13ec22889b69aef09bc2d38d31124a23cc46a8d771b7e373627b84f504961acc0eb8af71cce120425a84b704561d6c3cb89f9116e3a626bbc5a71a62249447988d50496075c4e18d77114622743e48dd103ce26a40378db49aef169c698892511e623543598def1ba21fb46bb4c5784961acc0eb8dd51b9a315c74c4dd184961acc0eb8a89153208ac74c8b1f028637426dac66d1d3d34c61258a2983ae28a47374aa58452168437645a79242234c478824b0d66075c1378a630f8a1f3c5448a99115208a411586ed15ee06bc0a184811baa37ba064c797115102767288215154a169c4af895b0e42198c6af84ed013a113c232895309e236d44aa409d89da198c39088df11fa1acc0eb82151d4209bc11f895509ea13dc27889530192254404e87c5169e2a2454c87ef04523a6437682a713f217a40e58e0a813b254c11f826f11be23f435981d703ce366403e80771262350c4a58ea50faa34c40fc86ed013a22dc3bf874f0ebe3a9e0e282a69d4b09bc3f888b105523a6470d43058cc61c8426a83fb07ea152c2a2865f06f20d3c34d830507513a8e1d789508b4f2a947288d5f0b4e38d44ee4db5898a1b7465c8261024604a4253854706ea0ea22d3ce350b4d032639084d51d022cfc6da80c90a8936d639084d51d02151409380848b4f075c47888d3124208fc2d3846908b6113c4a189a7136a2d8c2788db48b4f08fc137892111e2198c39084ed0d66075c10a8ea1138213d427b8b8d0f8a2d3c5448a990fde08a411586ed054e121c0d781c70eda27e42d38e0a9d4313142a286dd0252098274fc3c309820fd227ec74b09f939ae5f4882d086a39aa710c08d14312a963598aa512be256c1378d590dda17942f48e209af7205c1c84aa5954a35ea74ec05500a618ba74dc05900ba12642a34e998d660a0474bc5f70dd93a0e1d88e829d2b0afc1794e919d22) (ReplayFast.packedGroup 6 0x3fe4620867e9713247c357888b15321bb4783826717112b3e48f866900b2401c02e85430dc208f4800888d11262d3c524900911f611442338913159e242a151ca9b190500ae49790071c1e08f42ce805900ba13b42a1842b0d76236c02689f1111a224c44b8aa7169e21e43a78ab1201223ec228891309f613e4807901104ee27e43b288150f3200ac5e782ac80570a8c0b4862b005200ac2e6501191b6013415382a91e2e071470d500f89f213ec46d804d0dd217dc1548f171c35402e3cc8168a00b24bc8038923200a2ecc48f85d51c1e08f44f8888d169e402c806c7d10dd5402e32881e49ffb017402c8ffd0a85402603e81eca00f13141ef500591622cc48008922a00716345dd50019cde23fa7ffc5e5146d3ff62808c7512253fee2c586809ff32f8c343890f0b16116448540259ba201f40124ff783360a9a7fac7170db933662198cd9159d34065a78ae104ba07b465e8d009fe7010401f80430962246c28289169fe310cc6b04fef90ea2b843a84fed889e3a4274dc9130a163a6a7f5c3b71a5e3e1a7f4c2551e75193e5458a991e9617d432786ea9e933d240f64dfb8b7619125b5cb6b0d0131f602e805909da150c48d4c7587fa236c02e8057009a22f47f58fe91fda2234449888b154e292454c8a8b18fa3fbc4858c75121e0ebc6bb840b059e0b6c16e874706220ae42ca83d911fe248c6f385ef0dd61bcc32681451bf53fbe5458a9911b6013445e82d916e6104c734864f0ca60eec1dc86030dde15dc0a2870498eb0ff463a85950592248c3a385ef1cd131f637283fd00ba016401f804318f93fb637283fd00ba016401f80431fda31f62178433121e246c4858c7d0a4e0f7c2a14fed87fa3fac33f4fe987fa3fac02e8059008200fc02184ed09e2245c48d85430982243c217867f1fd2222a7f5c05d00ae010c2be858518e6242a7f4ca611532246c01f8041008613c448b805909da01742a184c1121e0ebc21784c512561a9c25684f909f6236c02688bd0cfe314c44682b9154e2b843a383d719121b2408b8343033a1d6c4fc86050af206c468c47a78f4e05fa7f3c24512c53f9637384fe9fc7258c4c58d7313053f8630a85b29f9b3f6c25184a5065a03fc7e68fdf84663f760dd85b29fb708e424f85b69d2f069c74b424f8d8a1b242e3824f0eb139a65308a8b1cd13f662188b7a9faf10d46b04fd58782199c22483f09adf0d646b74d7f877a35fa5a9cb531fa534b624784890282043c6964fd38dba1b6412f82169fa30ec421c8fb09f9f0e9422c85409f9b240c0254fcb898239c20d4c6ed163e3dec0d489f89957262465589749f933db439c4fc795c21a4c12a8cbc9de70f0c7798b5c9f8b197c7e1c2050412056c0564b3b86262cec1874fc19cae25f271ec71710f9318e0e58a1e97730abc71e487d80ba01645dc40b3879200c4017887d1f82010c01f8041122e0edc059842b07fa017402b847311f601f47e1830d05720f64553888d18c53f0e03e857d0d0a22345a781ed047a19a436e4fc1808600fc0208917076e13b421582cf08161e5444a8c629f7f04c409282369f7b1ac427886ea9f7711840424fb986920cba7dbc12302013ed626a8fb38e461b627d8c7f70f8d3ebe09281029f5b07545154eab86c63aaa7d5c4fb04f21bca7d4c7170db1369e208836d081d2e1e0bc8da70ae903062078b8701813e9e2cc84650d351d363a683d89f4b1c543854fa382aa02b27d0c15502053e7e2788bb29f3b19ac3304f9b8e421194331869a8f131e241444f8f802e3e3a7ccc0a904153e5e27c8ad09f270edc7c94f95837e19127c9c4f1081d3e4632786bd18a53e3e16982f69f1b0a3c3854f8b8cce116c38d869e9f1309e450f4f878d6213c43774f858e2a1c327c1c3af08213e062a787389eff128c1c385b09efb184c28c87109ef704ec09e86ee9ef31c4431a870c9eef029c22882fc9eeb05c42a44f73839a09546694f7195c21fba0d2c1b1034a0a9a7b7cbdb08213db60ee83b50fed3dae02f8a189ed30aec50c4b8782c62e1a7b3c6a91d113d962188bc09ec712c435586c89ec30ec425883d69ebf09440f24f5d8c121cba7adc6ab0d253d661b6857296fb2df43f74f5788721a0a7aac1bb05393d4e12a8f5183aa2a3a6fbc6a7096213c46fb8f049e9f09541534f4d83aa09cc04c81f89b2f094c6cb4b2b8d062cac1544f4b89f20b542054f49847a1b827a3c5e919053d1607280e9029e02ba7a1c6ef163e13f27a0c2551ba13cfe35a854d0ee5209e03e8431104e2dea79ec20f0d3d2ef61d8843116f613c45de4cef82f60b646774f3b93ea1b1a2ffc5ff0ec93ce63d78390850f0a1c0fc81470ddd399612d8e6481230a1c04881f89e6f1a0c79acbc508213cce1e183f89e6312e43624f2f9b162112796cac503cd3cae3ed81fa9d630ec47584f298cbe1c22793c0ff04753c9616c8c4e9d6301f47584f238eda222a580c17b160239ba790ca4b1a4d2b0e2f3854d15853c7e2fa84f90de53c761558113054d3c6e38b870885e30bc41ee4f1986760cf45db4f179e2a0aa408a8111175d3c5608d8117175d3c4e22a84229e23071467d862a954b13e45524f0f8a0a1c32786c24b1a0d3c2e1428cfb0dd93c2613a81f69e0f1acc6214f058d4e1a4a682c15f1a093c0e2878a549e031a9c2f78cd29dff0b6400b857d00fa))) (q (q (ReplayFast.packedGroup 6 0x2dec2f2857902f6291c398838d0ea600625bdc927124613b441489031216162c46d804d117a1c3c38482670cb62da42dd86c5016619445d8487d90fa2dec5e54bd1805624ac02e8059095a3fcc2a34bcb80b601742ab864696f70074748846712163a6c16c887d0afa11a4493842b0bca30ac54b487d9d3600747488469124e119c485842b00ba016c6128648803b23ec5bd8bcb17a224bc00e8fed11f610c4015892b00ba0164020803f00861cec2a3887d1fe6245c3558c190d2520a633b88290e192dee4468aa7003a3fb447d843100ba01645f08547095a2dea414c28f10512f865538bd1125e23ec7f68431005624ac7f98b7a97a300747488fed07fa00ac49583c900ba016c02c86a718be248c5e8854709da2f8437585e50c92164c2ca847297c33fb402e8059003a2f442a384ed1d220ebc47d8431116220b45988be108ca3a1e5b9890a97c323ec2188683124d2f467f6873b095a23ec2188bd117c2249a62fc8fb1fda10c41d7802b1256317c493868311162a2c80c86a714de2a644468ae1154e007446d805d00b2013445e8b7b1cca12b425d84b90eb6151c4fc84ed0bee1baa62fc02b12563fb400e8e9100ba016439d84650a8e23ec21883af0d4e242c2768bd2969701f412a81d51e5a311a00ec02b12560074493871b125e1c944918e870082010c2f7861d11fe160c47f89231ee616ec584c5bd18bd0076743802b12562c2425c84b109763fb41d788fb0862236c02688bd0d0622344458a131516007448180950822369c5a582570eb21d74763865505b63f225e7c5f7050a34625a5c68311162a2c04a8da7178200ac4958d070d06225c3a7888b1532013445e8b4b033600b43ad884f179e13fc0b2827316552f3e46d804d04ea06a41544b4b91b60134153827104ea09cc3aac745018b213c27f401d9fda00ac49588fb08621a0c44b874f11162a2c33e8e87075e00746d38a6f011624bc38e867712462f3c12a82a704ce084c103401d9fda00ac49588fb08621a0c44b874f112a2d044458a8b112621e433e8e87007e01040218b090962245c25c84bb095a0ebc1fe83c900ba016402688bd1fe21c7428289230a8611cc17490150eb61d54802809302ca103c06281491696007280ac2570b92341a802c03f0082010c48b8505005624ac46d804d103227e41c881c5200a3b2c47f50058cee17940da871118270a9c1478c129fe33fb4015892b11f610c4341888b15162a6474383af125e406480283c90cfa3fb41fe892f18ea11cc17488fb08620ebc015892b0d06222c54590190e4e405444b874f1d0e2c2425c84bb11b6017402d804d117a1ff43ad82571a0e3fc40cd82a704ee16543b486450bca2f9c32a88931492223455383af11b622f42b9901b85b60b0439c806307b1406604984fb081d4056015892b1e8223ea1b7c37106dd29be5458a9914dd3f9646d804d04ee09e44fc4e87807e0104021802b12562c242588917097212ec2568fed075e23ec21883fd0792017402c804d117a193432886a70d5a1af449789070e3a141438d89230a86249c2398be305d2224c44588791492284c54590131fca240c33b87110bca15fc10d862b0c52072c7434fe58ca2236c0268fe4961323ec015892b16121944353892f0e363d044934fe5812a2f047548a431b4e05243a5c74b1fc9404e133828f1486240a584cfed075e23ec2188b0912461c947fc8926a00b236c0268f9713f231f613b86051a312c2647d9005161224bc38d8bcb97c6249a584d0051fda23ec2188b0912162f2c2be867f0b2e249a5e5cfed075e23ec218805d00ae1a0c493873b08ca31f4189831105720b3c5e54b09a00a3fb41d788fb086200ac49583c905d22e2449386652026405458450178b1e0a8600b82a0a02b00c42dd8b0ca0271cec34a8c7d17a540167f688fb08622f427f6c02b1256017402c8041007e010c018891309324014493844f1fda150c38d872509da14044978923122e1a9c258861d0bde1bac19788af15c21d44362891f0b7616c2808c8b1115e2dc457083d50d8a403e15c8aeca00f1e3c7b0500591f600ac49590050ca23d02802c8fb005624ac21e8683111a2d3c5708aa704aa00941e986929ff301f455b4ff18b7600ac683892a9c7b1ab44344c5d84ae0a9a059c36306e218a2015c05d00b2401c05987210e461c5c4938923200a24bc2768543085638f44898451088a23ec4878ff9111a222c5a78a9900563fc436985d5123e17a462e8c829fe319a47f886e0a00317a47834ff1847a402271ec0b30e42249c38b8723200a24bc020803f008613c40158916988f09d45214b898b1619fa059cc47124e02cc4978b8900ba0164803854709da3a4421585db0baa248c48f8a7117652ff65fe82a68e93073415640b397123a6c01f80410086401c71e8917076e311c493805d00b2151c2768e910e92176c2ea8923123e15342f38ff11216116423380b3121d311e8038e91089e116c6238e3d0cde0f1c52b4c479d22116c487844f12260ebc23488fb08ca2e2402e8059200e151c276892f1216244c62385d51246247c2f48fd78b0215347eb4c418cc61b625c4d007159f19a436c402ba00e4014276802b121e2b3c2ea8041008618742d94acf8786128c0218031066100ae02c900700ba40142768543085624bc491802b123e17a456786d31712) (ReplayFast.packedGroup 6 0x249c38e89230b162f84219802b125619fc4458a8b142622344308829008200fc02183ad0786245c35589130dfe404c14780310caa240c48f8bc1177e16f423e85a89227006448783c3178608ea399c7330cc10136017892f17c2016c38d89270e660f7c00c890f00ba01642a18c250dfa1be448f80310cc100be02c83df00ba0064487804d124e116c2a184ed00b61c94491802b12561a9c414802f16d6244c37588b1190a39aa5b5c05907be017400c890f009a249c22d854309da00ac49586a71052327403786eb11621f245b588db12052dae00c8c11121d00be02c83df00ba0064487845b0a8613b4015892b0d4e1bac015892b008600fc00c890f04aa00bc132805b0e4a248c02c83df00ba116c2a186e5116222bc3e48ae11a3616ec2de891f16d60ff47ed852696d7006448783df1226303464e81d519d50136015892b0d4e20a41ef8019121e017402c804d122611142a184ed0dd622f445848db84aa07540f3404d80b61b94015867d0e4e188449586a71052006448788db009a31d4219845d11f61a0c446888b112a225c5708a9916821d3c3758d191f5613e4278826704ee3f943b2880f0f822e145b586c9068a12f40148ec90232045442f81ce970b00ac495888b1532346413386a71a0e2dae11e8232917b2cc45b5482980b622f448f8829124e1c6c3928b84905322f448f83df00ba01645f3854309da30944898829125e2dac00c890f078200ac49586a911162a645858903184f19b45fa4c25805624ac354805b18ea10cc497871d124616f42c5867f111a306657089fc97cf00ac49588bd123e1aa402d842b0d0622345708be7125e1c744918c138b7a27f25f3c8bd0bf2247a45ec8bd0bca3b925e4c3b709e22dca45ec019121e17940188923179224bc39988bc97c300644878913088a20a245ec8bd0cc219d44894031808600c41e18bd1865e16e2399c0190e6522f602d871b124e162c219867f11162a2c509889314920f7c00c890f11b6017402c804d117a198433b86f91206150c2f882d908ba23ec04a8d21189e0b443298657077615dc5d88149148d2f262f789228e770b6466a405b9792248c015892b00ba01641ef85470e76141449786a70032243c748845b124e13b4215805b0d0622344458ae115321bac2f28647179716ec68d4bc9805624ac02e805907be151c39d8505125e1a9c00c890f1d22116c49384ed08562f1e341888b1532308a558c0ad04151cee00c890f1d22111402e805907be151c021803f0856244c0208917076e13b422d89270d06222c54584591d0d0f7e00c890f09820f7a382c6ef09330514207401d985220aa00cc02b1256006449786a7003a1264215845108ce244c48583af0e762234570887d154e1d1c382487d84b212ec36447058e76007424c8451122610ac1d78019125e00ac4958705156221f239dc01d0932119c485842b0e7630d44934ab18d4e236c026888b153229bc63e876490fb007424c8451122610ac00c892f0e76249c382802b12561a9c058804d117a1e643ac816904ae2f5c683889703361d3c156474789720afc1ea4499803224bc39d8927005624ac353801d0792017402c8057005e31d448984990a8613b43a38b0b1206029c5e347478e7621f44934705803224bc13c802b12561a9c00e805d00b6010401f804315621cec49387050dde22c4457882d16622b843a38913093211447488ffd0d021c9c48b857d0962322c322473b80b20074234802b12560f2400c892f0e7601742a184ed0d4e2f2410689031ea62c2a5e4c05900ae00bc5e44ab18032007402080431562249c2348e910e4a18725bdc20d0d412ac62f28019125e09e4015892b1a3221f64588b3117ce1a023a3c019125e00741d7842f18ea2dcc6134705803224bc00e8041007e010c27d84f71226126448b84511ff90f4e0e28c62818b17240e5862a8033006443e802b125600745bd871b124e1c7449180590e0a12b402e8ff30a86119c485858b0cfe222c54588931492202c4468aa709620ebc37288db117a0b645b98411028e1d1c2b983d30a9e0f64179805f06c6001406243d385b2162c33f8893149215cc326888b15160ebc208888d112e1d3c43c8b4f097212ec46d804d117a0aec1e98903012e1cc480a87588e8f236c026836f0be61d521e9c58b1fe619dc47f81cd0e8e1c442f2862b0d860f4a3a3c26718251c1600c801d16f60ebc43e871b124e1c744918ab105721c142bf87468e0b00745bd8ab100320ebc43e871b124e1c7449184671216162c33f888d15c21c125bdc91308a220a2558c87d00321c6c493871d12460ebc5588c5290fb006438d8927085610bc414470580321c6c493871d124615fc00e82b90e0a20a421787478e8e19fa414c05d00b2244c24c850b0a851d1e4458a8b111a2a9c02c8057085e1d1c5d7841100de022c070470580321c6c493871d124615fc00e802b1256236c02688bd08561144233867f1226242c446889311160b6415f82bb154e2924545840b08220f5c0a3805f1052086c3828576905315fc33f888d154e236c02688bd0c9a1b2480a87311e2a1d6200cc01d016200ac49588db009a22f47488e9b085611a423383af124e242c5e8887d1246162c62a867f05720aec446889311162a9c5708879101629245098a8b07ae0b645b9841109da051c02f88291206)) (q (ReplayFast.packedGroup 6 0x1d3c4498af1111a2d3c57083c3136a2c9c83589b8a0df08cc11c8293020541ae4d789111196254c2c686ab1cca27f40e682550d26171c0c582a7055a07b425b8743027602f43cf8168964f2c9c1e0906b136141b612f8034a0d7197438b84d520cf1b7436c825f141d2c9e1e089b520be222c54c89bb164e26cc2f49067190541a618c8a1ea0cf099c1e083c30cbe08cc11d81230206055413a820b12d12c9e1e089bb078626bc35889b520be222c54c906704ce2c9a833c2330476332c091810320cb011c022861ca0c70f0432e8b531361418638a8fd296a71c8c5a9505fa0ae1a0282ec23320b708ec82cc1231f41415e1e090558b0e254a829c15504753fde16c84f1132135be0ce8ff6803300646b74b5380322d4a7e9c0191fa53bb600c8eec941f00645074edb80323b6a6b8c0191ae13b9e00c8ee6880b0064202430580320c12663c019198d368e00c8da2999300646644d638032358a68ec0191a392bae00c8aea950b006454245d38032174a64ac0191929085e00c8216943b006450e4035803200d2504c0191411176600c85d89463006451850518472055c7d7504f8cd219944f04f23875e3c8c5eb4a178b0e05ec50b8680a09b27147c389e489930064264504b8782112c1fb5049885e19fa61ec4331879411e0eb90459e4627c2821c3c10cea2ba4285844501521c4420f83851506282c11d90418246040a51dc71d19fd147e00c8a3a8097006428f851d009540fe21c8b88a07b09d44ef503b8caa07ea81cc17b12d940de32f8802a06b15142a483510751043e0878680a06700642858cff182a0a4c50e80ab084d2cf63928b3c8eef1ddc3cd40759032206c3ad80750e7140c6341902f84d2043a816c41f08521154055502b852a2a0a814c2950415409e6678628a04b0e04811c3c5095601642519021824a39525a3c019168d31163288c44a03f09d4379501da026279435589c6a0271a9c35889c4a00b277435389de9ffb09a45d84ff38032176c6668ee6900700641648b250ac620f44014ff182f616242bb4fed85b210d45dc8c7708253f961be832e9fb700641958035098e03ec252463b8a8a18ec2a14fd7824e05c27e3c15f1f8d3f262588c889f8f055c2524f8b81fa08e252dc01914b53dde1228f629e5b15342d44a1584ae072c153410f912e1d3c4458a13111a1f7c57086ad048a076c57b8e3d1786349c1158229068a043c2de8759034a2852795c50f1e2b183c3844ee9875e076c791401f8032007a758c8af13fd3ab61d485409d573c1c3c08e3c9d37113c20f4a0780320cac5034e919c7a3a1e3c08e009d07166423283089d030d2c1984e779dea1b12735c15b0531399e25584a3024a040263ac0190e1a31d43844e49934612c44de4dff86ea0d1c1d54df98d6a360e6e48c08999700646654d7d825a099266ac29519a9355e28e8cd98c261c2266ac6150e1532860dd861a99170b8474740c183aa0ebc04a807d0862290c3e987d9154e2d043ca83d7095a0302642cf2d148531f638d8cff00321974337844f0a16108c3848e8f18eb056c50e4c6380320a5c6504c5f85720c3a62ac0a908452ed635c8e829587160c561478b886a1e2a04ec6e5013918660ea8bb48c2f0064090803489cb185c024861889c3138401984e4988b19547e44025887a00922d3c6e50b4d30ae3598df898531ab47864b018b0e2c02348c0130d2130963568dfe80db1b940364c0d8d5e355a602c0111af92f9e2f38fd697c3161466c4bdf83ae3ac25e1c6ad1ccd2efe35a8d82974f15345d34bb98b023bea5d2c5f919052e162178bae96d701547554b518d6239225a2c0131d592c4e3328b5091131acc4444b098cde3e2a579c6791eed2a362228e808d1f19bc3474a838032012a48dc15d0415006600c891a925f19dc330492b8ce6249e1068e429247076c7b3427f84fe349a48fc57d0ac5245e3e4883a922709d40bd8b1a921f17142e18a1e92173f1c44648bd8cee22f2483c01715e62f7a481cbb91a6523fe3ad8eaa91f71f2477448bd851e081244dc3c70cc120ee0ea8ee8905322345708c3a8e671ab41258f3a8d1b091441d43df915e2b8468d41a79e56217202ec08b00b30f14546405784d22e92026c2a9055a069c0e7404383aa07ea020c1fb168a061a01fcc170dd900c60cd819d055900be34683f08057174436c40198032243c017890b00562a0c493402b80b20f7c02e8019121e00bc48584590a8600fc021802b125e3ff473b8526805700ac495805907be017400c890f005e242c22c854309da015c020803f00862f842828917076e00c4167804d062615f4340888d11162d3c545840b082a10dc04588fb01c201bc589404d8032243c0178c448063017400c890f005e242c22c8c04805f00c4493804d11f610fc341888d169e00ba02dc115055100be015892b005e298c483404d805624ac0178907048a1ab402d83df0032243c02e805908ba150c276804d114622c436385bb113624bc38e86fd1612248a026c031117a249a018c02f120e016c38d892f04de01641ef805d0032243c22d854309da1c94491802b12561ab437788b70e9e38b447f402f80b600644878829005e24bc38e871b17c2248c49384330b1619fc449888b14922a2c026845d11f600c439986771206025439d40318032243c026845d11f6016c017892f0e36) (ReplayFast.packedGroup 6 0x2e844c486b713ad454e4d59049137145464ca84391349453e82489a4a29b266c4eb89b913ba251c8a5897499df256c4cb8971128633bc4da514b812a3fb28a4c99b13ae26e45f089dca28f16f471e51458522445e1498a82a213442488b5143910e1acc4c451418b461bb289fc96113c6285c4bb5117a22e279213ec27d135944f60af8157094d44ee0908100a27339444c0513793d6273289aca9917492e8e4dd8ba313392a460eb8a90a2670f1433c841ea26325744c389d513c21adc0e685e70b7a334a897c74d0cfd44b62a68574a257269c1d789b4a25315344d2512793c227744eb895f12ea44962f391238a9a2c0281cd03912ad448633b8c92a23f0f14626511d92fa0ebc4bd511b8a32129a88cc2d9174d445e35386af13ad44562fc89d4a2271c742a0511193c6279412a8b2aa21f222c54c8a0d0ddd442e88589baa21b0b644cb510b933a277c4ec8be71291442635386a913b1441e272838896472c8c37751058e5a1b62881c9b1134610c449f510183aa285a87fca29164943f619e8844a1f703f40968238a1f3291c0fb505382b6414a87bc155015d09f621789d10a0226ea13dc27b04fa27e287ac86110a943ce0bc90f18bfa15d26c1c54d1b0543be1e18ef31a2e12a2876c45d129137361fc83f100de10ac6e650eb89960f0c3368da3159e17545078123025a3bcc2548d1707f143a6305860d1505439e5db83d5076226ba59ac3a51669439643c880b0c52403c17950e38fd20a226a0c0ed1a8143866ad894aa1bf38b44a550dd839a302a86dc13b1c35436614b85110e21435e2de8f72a1ab082c0538212a1a7255c2c689caa1a3092c71e80c9819208aa867c0ff150543360538451084233fc60a82971439432e14b8a82a193095461c4fa58c223e92863c3f7107a0212066c3f9019a0fc2862c5310a5a0fc2861c50f1e3543065a383f52142021285fc43d087224da85ec2971f312ed615d8bb4a177008407050b985160a3454150b78a9614241d450b5825e0212859c1b70c8d42c61c3815f215f06ec5414dbb82ce36ea856c1d10c9142ae5428644a153073466950a7825205c26d4caf7045612b46d4507d8c2241f2852c6130e21428e01a82cb07e1428601981270752150a5a1c0170d0e2d0c061509f802e29b229fc45d168e0fd2236c2e10841037e01080e501be14fc236509d851e1c427edc5071fb5200e3368802a1370ebc5ec5099825600d22ffc6010bfd3a5678c8e949e6b10bc1d78f352091109e653907d0e1510862108426940f281c252509787862d74503ca0709453dae19580348adb1a9c13a856d0a9e3daa706c2550d4e1fc445188b11e9e0aa468d8693033606a408a8e0ca12b1f543b8854f1761302e60582a6a127083400f50918ce211241f34ff589aa19ac7fa508f8e2e33fa846c6b70d6a25fa845c66b141e155409683faa113117c2cc8cb29ed709540ea86ed116222bc3e487d515c207e434989fd1ebe079c08c83451ed5421e14a8204a0f305b414b80a302c1417e2c68a92985717e424888a096ab1c945aa4b2795c238f2514d05f078241e451489b9078626bc593897d111a2b844dd824b03ae2bdc1378c2aa10b227454c8f06a10316ec71e507f813a25f283ec60f150541e61e08a2913720f0c4d78b2712fa1ae448888e91196091483c907d0e3a26d483f810f13e22234449889715c21f7c43c8a490e9e1b1c3648bc319e2171c25b875d0ec21d0c3ac87a50f7a1e7c840826b04da1d941ae85f105ce254c0e68ecb055a0e2c1c68169131e02c422c82c92107007c1855081854e07140e6862502fe064c2ba86550451043e134810ea0ff0f042c68952a0fb0f044d85079878226c41e08a2913722c9c4be8245078626bc35c90790b761b1c4518b3120bd41ee4f889b4a0f319741e08b2712fa0f0c4d786b9145226e483c83e1048a12b436488a31662247c3405079a0f226cc32f83ad20fa26d483f870d0e1206ec3078a83052e41ec4b48923111941fe28785111506184438581b7052a190c4b4857d03b61a047b3888ca0fb091467888a3166227c283dc151185a151283cc9111196197c2d986150c12184c54189b50afe14443868267052e043c4b4506f89aa3ea2514c3c1164e25f432e8aeb20de2b3c51489b517521c8c7284a2987822c9c4be895315d6197483786e1047a28a2837c5db20dd41de10290758146084a837c953136a16346c450458a9a4112831c54d208d415e50786e0a0a314445414b278cfa0f041e189af122223a4465905f111a222c5708b4f15322c9c82889bb0d62415c11e906f04ce1bb458f86ef20c6179427b89b90d8e1b242dd8345096e16cc4d985c50c02287a837c67d20be22345a7888b15322c9c828905720d619f482f888d169e222c54c83c1164e414482b823d0786197c11d810302aa082c83750738c7a151282bc3c320ae08cc11c907182ae040a82bc3c1078626bc4dd86b10cba08cc13386ef09da39045a98b47137208e40ab811f20ae2a0c145883b12d1415e1e0865f00920e742a1845d015a084c104829ca0a3415c11983c1164e0f0c82b905f111a2d3c32e828f12d241448308c0304aa26e282bc3c120be22345a7823d20ae0a3c837cc0312d1415e82b803520d7048c11d505787820f0c32f803320ae41bc11e8fad12d20a3c1058fa104752c9e1e0905f112e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a044458a99174a471a8d6c4c323594a9e59892a70d020b644cc52a797d22cc434089e3174e2752952c26f1b5d2f760108bdca547254c4d9896902f644b2190c761005a1ef443588130356173419085aca54333fc29c911ea4c736c49314e9b8ce23a6a94fc95102f6259a94ecf0513b14a6e896857905b2265294cc9b9157e266a94bc54d0aed4a1e9439276a52b25844ec8977131645645259232a52725e44a7923312c933c64e4915519e2272a948c9a7136a25c430c8942a51f10b4218893691ff3a5c0cc88fea51b26544ac909f128141ce8398542a437473c4508a4911261a0490d515b93aa26644d489b70a9a17e48ad528b92ce2e5c49c5225a44a1baa8adc2d9085a456a934d26920c14a260458d76a4f749ec4ca52878d5e4a162fc8c70a5071bbc93b8bb324bd4a0613a8972a4ff10e44c9527d932a26944d9927b178a412293dc9a51366454493cc3af16e549de585896ea4eb2fa455f52738cde1c328b8d17522e149c63378719194d49be4b789b30c322502936c6630dc149ae8e686eaa4d3196c7d24ba3933a26ec2198ba2a4cf03f401a526584ea25ba776c66b1dd9339e5d985e919cd498e4b0899d137625dc3c5894895870754561526183aa360a599cb331191497e81e8970a4bb301c92dcb9112c91d264e9874912b1496624e823aa4af03fc28384a6a4ab22c45f491a0a4a727648b485e72151444e2829112a407480c4b95251a4862792927d0df12e145c68b889aca49b17bc2bc524b9ea60872924c27510b133be4cb89b5128610d467752478786475c8778d17008e44ea922c96f106e2562921c98b13be25847678976a4833bfc1258b62a47f296c36c523d8c2a2a0a6b5cd6b13613c3e337871b1e1d3a1e7438af6a10b421457b523b85c6108291cc5ef1e0d48de44386c9048a3c144c54c1d932626c44e4854d183948d657091b0a46705ec656516ba2aa45ac8d0523181462a0a917c3c512f948b60c5801702d148ae1e28501094547a690f8681112e1d3c04e894d12c609d46ad4afd980a15da510d21f0d02225c3a7888b1532224c43c888d154e3c1c4a6897d223a10bc8cd8afd23d207347d58ecb055a3c640b48a21097d47fe4f189d912c226744bb89bb0a9a10cc16c91fe9c4f260c4ac8e2712dd47fe8ff8684a3ab0814065820a9bdf47546f78437131d48a61378978a44f045415652258dde17e48e74d91854a3642911c5bd0c5544964ef89e313b225848928976a42b45b490a52219142260a90fc09d1309487604e8982a26344c44c3824513c136be6d7898a9747278c4ec867f0a9a224c5248ba295770f1455d521b84de261a90cc15d02aa129a6d8cdb11359222644486eaa42f020c29f4f7f865a3dfa90ac09f1089484e19685030945484655f8992a41f26044e589c920c71adc831520d932e250c4b8910d189d482e4ab874913954826317819b0c51481e4d189b115fa24fa8cec22d136e26a42188944845b46744cf84371271064e116822b035a064a902c9530e9226d2901c96512e225bc5f08968a40316f461451ff912629247f851fd92fa25a41348fc0a3f72dcc4b251f98cbe082a8fbca1b139147d64c3895d13b63b3c4b951f39396260448c88cf23e340c44b651ef9a2e476c28c870ea3db09a44b851eb84d2259a8f4d12f0232314a8f3c1db12e5479604b869094a3294434048898bde25c44448984a3c7450c63851e195ee26128efc71123b6128a8eec50107cd476e1c08d16a3b309d44b151d7894612a40ac913aa3ab24ec2198936a3a709bc4c451d18bf23c1a8e7c26f13052b9e4c4897504d22b9a8e6c5ef0bf2274a8e5c503071147264ce89df12ee26ec4ec89610a9a0b642f381d5190146560af9194a38f2564880896ea27f25dc0ea913ea38b3abc21051c38a2a447c50e8c14a38326e44ba8c8d128d447e28a911ea37b46f44f051bf92de16f44b851bd93aa25744ed91bb8d5246e62de91b78bce3dca8dac6fb0cc146ce83f89baa3370ebc8cd51b195ee261a8d7cb63129146b62638034a2d72bdc8b586c4a35726ac1d789b8a35325ec04e89aca34f26945d289aca34b228c44e8b31153219fc8ba8ba522a1468e3a88982a343275c4cd89b9177227728cfc1bb0e11467621e842f1275466e2178c52a333076c5615197847e465a573c98912ea2784573895ea16706ec8595197931225d44ee883712bd465602381571a2e12aa8c9ce0f04be464601a83490b6d463e7a98970a31b2fac5d24eb3839a179c2de8eb2a28f261c4ea89e1228e276a8c5c9d9133a277c5f089baa2e744ac1d79172a313275c4ba8d7312bd461e64f809d130644744b1894d15862612868c1d721a13f8e7f1894ca30b261c71889e2a30710cc217898ca2eb45d44d6518186920b328bfc5ef130945f64c489e50b4e257a7e0c9691f82254a8bdc9cb139225b48ac8956a2f3261c0eb822aa2ef26d48868414a2eb267421689baa2e716f44d9517193b226744ef89bb05b20ebc2a685e718f145be4f189d5133226dc5d282d917d62e9a8b6c001117d45ae4c185bd130945a64ec85bd13bd452e4d2899f12ce263449c914b134d38260eb8e08a2cf458c8b2c09d1301458e728898aa2c326b44c5894913c6075c7a0515f80920a628aec5f913ad456e1d78c78a2b305ec50d5157a2ae1acc3578982a2af262c35b89d8a2ab) (q (ReplayFast.packedGroup 6 0x12b489a89e3131631ac4f25135a26a44fe4f0898913ae09bc6328ba4a26b12b489f89d52362261c44e826f226944fe2568c4b246d41ce2ab82369e2b0e6480286a712ea17bc80f43998dde1bac2f7925e864347343764211a502278a06fc5590732165411b857d06423c5438e826501fa43ec11d82670df61c041478293255619845ae8211075a0f14057913701be4974839867f111a3d9c0ea896c9e2b18f4148822f228a074488d860f06ea191a31ed13f04750c862ad8321046608e431e86fb01fa198401a84a106b50e662ac8398892f146478a4399846e125c1cc51b593360b644dc44979a2608e4119849723694496307870e873308dc6898321847208cc07e8291228a00d40e8860f0732191a11bc2370642296c707825f220b00d4867c32b0b6d0c8694c89e3046e19a44ec90cf13be179c2a6857d0b3625848928b6d0d0226ec4468893169e218443c8a49143615cc16e82db220a236449686690d76085423c84c51ce61b844d6823d04be10bc65e81ed006a073403f83370c56170419052ad862a16b294cd2ad13aa08dc2ad8669219e13942be859b2532441652d9104a533257433484c50dc2097c0e98035221e0e7c94c8972a55b08dc2ad8669219e4734272857d0b36296c88286e1047a097c0e980350d020e7c445889706b62a643a7832704fa099c64189d31ab62562867c2370cd2156c2be90cf13c6296c56786e10c7a18d431f823d04be3eb401a897725330d6c19390b904f9433e11b866916a6433c4e6510f82f635cc0ea8a4b1e11433e2ad82370cd22d4c2ca857d14b62b3c370863d0c6a18fc12f803506b60c9c13e8267045e433c276910f0d01433e5ae91c70d0a222c54c8ba5139109f611d81bd219d08de11b827d0b6e0cac19685b3006a187407e8fdd047509f611b910904fa278c4f289d913be4a64953cae118254a662be928d911a1a02406c80d0dd94a1625686c4a4fb275c60489dca4f712b418a84a2a37b08ec8adc233227f03f4132427d8afa08dc76c827d23790c1e8d68547060e151213ec267251908de13e82370c16183454180ff0476099c146913e846f08dc13e860d0c1616dc24f8a8302be08ea11bc27d0b2a15f411b860b0c1a2a0c07f85b7065600d48ad823b21f6425c829828d02a22f7492e515b806a04c411c4eeb875e30f211bc27d0c1a182c2ca857d046e3baa888d1ad09493bae34085b30bca2bf41338e8f9e4e2a0a57ec88b1532224c52486ed1a32193494c42378b2a08dc215860b0b660b8c210905321d1183630685b2846f08dc30585b30c1a433c93f42378afa19fc4458a131532165457e860b1d1e2db411b85b312be25d4306817b1f5a075454181f7047a03fc7754e8f878a182c32d8b87150603fc2558e6d1d1e10a40528476970f3f745c34237878a182c2d985e50c1a34641338a8301fe12946898236974739b42144b878c1a332a305c32d0c1616c257ec3c5121f16cc2db83810c1a3f6c54144919b7208ea13ec4910b2a26744b089e313b22364496890f09da156c2be827d0cda2bf44dd8ba324f60b64662867f11162a2c7348e4f16e617ec1dd8c0502720514888427d93c613b42be827d0cfe222c5458afd137636c45b94afd8a022742248cb87121e13b488485950afa456c3368afd133227544db85f90922301a57ec55b0afa4424276915b15fa49ee1e1842b13d613041f84afd8cfe224c4458a4915322a2c37586ef15a217e448e88d1132a26cc4ac8e4f05b2331457e8b72a2b749ec8ad4d61885a358293dc68124f6222a72fc25b1cbd49ee54c8a8b0dd617e493d4b87921e13b488485950afa14045c3866d24fa25744ea8c2b02f62db44b9527da50a27225c3c9cd238e19fc4458a991b6e1baa487d27d13a249f42ca890f139a15f489b8b8713912bf60a2865307762bf25c3c5f91839243e93e89cd121e49f42be8b86a50f36e426483f8970f19b45b68681112629245c3527f89922d7293ec90f0cda0f0c2ad84c115660fc41fc845d1b71492e2fc8c78a38f49fc4d14b8792ae27246b9896c921f243c2ca857d238e27445c389cd13ce307437485f924f9471e48785950afa0f1494384a3094a39b407e9109238e10a420f8477014e274495389e113aa25cc2fc924aa54f1a0494688931492499481c88a0a50f243c2be89d1250e099c4e6928d8d02222c5988a9925614a1e6898232a4bb26a44ae899912e625148ffc1d502f6241a8d2ca8323130c9c01a507392b225bc0bd928c921f46b42ca857d255a46942be8b8704ce243a5c3d109170d243e884857d20e6462446a88f3124a26a44cc89e113aa45bc4db83af085a09e413b92a705b2228c57d887d121e27f2839c57d20e647fa8c4c57d231241ce102820b0426034c0679072a3131a044458a9916624ac44498a4923124a1c37492a325362ccc92e8011123a26544b7856d157d469632f84a501fa4424132823304ce2e1e8b78681234a2234449888b16622a9c578880b14922a6454591a7256224b446c88f713b245d44b0899d13ca26ec6d891110a9a086c6808b8716e627f416c8e95027a171450f52b1974a4abe48e88ef11a238344eb52ada35a0f1425280ff01fa16549158e6d0afa471c214841f08a202ac2ac8b6ca38f19e4132823304ce471c955c95f13c244044ba51c7a27e471c4ea897325533d4c5d251c7a27e) (ReplayFast.packedGroup 6 0x15f433f9313911a4c4658b89809863156c33684c9261d2dfe5bf8c30a61f2d7479981572275389e5ae913b1e65174e19685d31c4e2812986c6b7260d4b9e2e88fdc8c171c5430485d125ce1c222e9c5d30c154c2e9198972a5c719dc9715309892e2a0a965c67519b537665708dd91c793cbe35b92ca9dd326944d98f2f13063ba44b7530783b61fda982c6111505210e4458a1311262924446817b03b6210a981c9ab085e26e2980d2b31211109e1478677084d2f3e1478bcea5ff291c2bb52fd8aee07cc3b6509d8cee427297dc3b90776291a97cca550cee4bde02380490c1e0a6438752f5878a145433a92e1092e3de43088ba315054bc633b849725e14bce14a870aa5e319dc3848f7925df18448654bcf8cee3de25d1c51502b6055c2558675179e2e8a976c29119954bae33b8cd4a563223457092b0a5d30f0c38484a50cb644ec1fc52e78cb62ea652d8ba8a5cb19dc38592e3892e318a970c51518294b7e57b8980a5bb04e40b447f58fea2e927c5c5d914623e2a96dc27317614b6621e89a2a5af3f6449f52d59bfe0eac1bd85b09aab1acc6aa8d398d6634e2969c0831d3d2bf6359826f15f94b466cb8a1ea59f277491c8988a59b2d3c60152cb83ae1db2964c1d7104d4b1e40f8fd8a58b04042534c958fa607da2efc4cb0cd6177c01586d9042e325409190ef1e654b0e1d78966a5831ed40d552b587864ad295fc1ab1725338e3578ce2a57b41b436f52bb847e0a9a95cc1d712f94ade0eb8980a56b19ac1f852b380aa013c48882d905f14ac671e8980a533182c94c52a78972377a94cc60d15053f4e7e980fd0cba1292943c66b1c994a0635388a31c1a497613b8f88a443180c16e8572a12f132484b521b8036062a75cc6b31d71016e44b874f111a2b8412c805b0d9147a600980110aed31760e38c5c9f1321f47c451e3811610828b7c7230dbd453e0a69133823e05c285fc3a5089a1502839cf3308c236e2032c5e7114622945f48b3110f2019460442efa17e24e421f898c846f25e421c897a80eb17e44c1406585de19fa005c00b13c6019489989df00ea175411b8e3193160ace6a589f080eb002c89989df12c207344f1859b05d227642a685e711ee236449680650afa27c4449887914923b2c3158c09067e0d842dd85c1046e453c4c5915722c608f482381d71ce60acc528839100ea26b2005d13320e6002c7184a219e0e09bc73d88b6801701948b7913320e615f42cd85d50cd21aec23c914f047a296c567872d1ce6487c8d491e90b6616dc34085e5065a2db44468893111618745108b4f10f2292454c81a100163a74783897d03da3b0c7d580770d2215ca8b7d16f226641cc8c251b19e0e25ea8b7d13320e615f42cd82e9239a455c90e8681243e31c4449888b10f2292454c8e9d06423c1c0a4921b0362238c4a6854d0ae60734765836d0c560cfc3b28d7aa29f19a43708da3098a1cb2870d0e112e144fe0238507192d44d643288b2a267019485485db046e44e2854c5db098a41fe3918ace8f5f228c5988a0080cb019483987ae9b87092c6e1868085df0bbc3144fe3897612e43ac473f848a42a2032c73f00ca41cc718ce31130d3cbe8a789b29a03153c2b94a2b81660db443b8be9174d1cfe839806514563cbc8be809d0afa450c90f85ef23c61a044458a990dda05242ac873e979f10a417f84228e7f487c340888b15322234570890511c62314174873f16da41fc7cb89811ce646a42178bcb15c2399468085b30b6e0cb430e81a113f21d6c2e389fc8e7f487c64f86811126222c5248a99142602744718905129a258c2f78b0102f62f3c14386eb0a9e07ec2bc840906da1cfa797c0650b35389e09284aa987f10cc16c8c3f0e7528ae83980651455381e943927e9457450c8be921d243e27c4953888c80cb41cc03287af93ca262c0eb824b13c615f45154065a0e6450c03285cf0c421ebc70389e0813f1d1440e809e9c0f261c2ce826f15fa1f243e8898703ae092c49288d50dda22bc57087df03d646c46128ced02320d146ef4afd91621f4437647afa0e601942e785950afa450c3d78e070d021f441378afc9c0f2314482898912f225344be87d10d02222c54c8f971516224c524843305b22afc39d8c710af219542a78147180a310e02f8b4384aa29423d7cb4322861ebc3e8868111162a6462147af8fa22534340888b1532224c4058af112f2450c63886ed1302052448288e307fa11e45798935087e005c66084fd0f5e0b5c17c4cc182f233025a1d1430d02222c54c8b430fa2310a5a1cc9f0d0222345a78a7d1116284c4498a4911c624144a6896302f6285c0fd82850fa231c42ba8579168a153c7038734813f0bdc17c833b072501962be90730b2a11e4032892d11b2278c4c589e513b2075c1258a510d0222345708b4f1ece2bdc71e81c1079a027c1a2884480cb44fc89a915500ca27544c3826f1ca2092c8b78ba5078a140445784a50fbe03ac8bc40658d02389c8aa8479111a222c5708b4f0fbe2a640328af71c7a0d1412581d704de07045d28d190dde2c7c53e809f123a23bc797406591162a644498a49111a23144828979129a260c91085f9174a2e9c6388c07059e0db416984ed029225f48998c05078a19e421581d908523d9c04580a700ca2d0c49a4e278d02224c4458a4915323f8c8e88e26a26b))) (q (q (ReplayFast.packedGroup 6 0xc1e18384950cfe296c334932d00664cc499784a68cff002c978865f0e22099c1e180cd060e125499183c513ce15f433f88931116225c43c874f14b64cac2dd933d2676420c99b85e717754cf64c289830bce4ce2995c6690dc208f4995933b1ab6420a99dd12b21a2274a99cc9851776253299bce2d13a5420e4ac854d12a2254c8418958a6630e0419852f1860e4bc4998533592e248cc4ad533392de48cc4ac53318cd21294996932f8246155c370532d8cd2283c13086e0a65726146ad894ca65326cc5218940a64f26144bc89831df625f2992c4cb1c4d4c8e38b84c523724a14991865d0cbe2eb43868fb7264a3282991d1b9098a1c5c99153258702129a991c4a3198e0e0432d931799421c325cdc26917354c562f389b4a2bf011c8af530f85ba302224ac307001619a42ea8495098a3ea224ac307019a1754005855b0cd216dc19585b30c2a34442cd857d1bfe4c3c1e183c5094212541738e0f0db21a04238823d0dfe223401a8b4f150604a40b080a3193e0792987c3070baa16dc19592f1260f383c25292f5824600d2978ca5b060d4ba632e85af1f5146e626287171e363ca432d8cc69ba7374c6fa4a6984d2290a0d1c2a70552068c09b8a68860f03342be83070b360ba48dc89dd11ae23d4494898912be275c2f3854d039a1a04449889710f229243a78ecb0c563024879833f0b820d841c8881710321d943ad826d1e394b964e98ecb12b146e6066830722aa15f46e18985129a46e44c15285808e011430d51a3914638f2839c451015515664c2897912fa2f844c143078ab20c1a66dc79b02d10c1e0058cdb0c2a41cc066859b05fe0c1c32f8fdb15050c1e0058cdb0c2a41cc066859b05fe468c5418661060e48d676d85af098e48d2183c57d0b6e46b419584a1006a05ac18386ff0d02098c4468133169e01bc04391d5193e07a217fc613065a46b417f4d118c2634427edd1ad1fb6128a91ac0fb094d47860b78542a34739cc2cd50d18a9a3cba812c3852049420e1d78f2e88e311c48415073939e15f498986809ffb1cbc3864f798cda29ca778c6910aed3ba6170911e99b7155c2d94c31865a16e25e7c6750cc12d76592907316b922662a6889896ff2bdc8d191e0948b047c96246cb8cee1c340dd90ca8c7f076c7fe46399b4e13fa157c2af0ae518de895930712e10bfe1cd80470712446c96282ff023e150a2e9cae110c21b1c65885a90bce38f44c245a1931226ac4dc8975075e076c3b642038d5a434206fc03306b24b1206dc9ab1fb226e2066c00b019a036c28289cc81b7002c2d0884301b6037c98d820281bf165406689990016168406d92f5136e0b644218bcf12e627844ae860f1e52174c4ea80df0a9a1aa42dd8a851fe203f442a84a515c24a1206dc00b108618e431a85b301b516862ca80cd1332002c2d08515136e0b6428f8611130e257431f931b13aa153497286368c7f1c0431f851f0c2206f22d0c0cd130e16544cc895d0016168438a860b25ea4be44ea89b70d96153416c86368b4303342d089a9130e16544cc895d001615f44f08a4525ea26dc16c83af16fe1b2c4b98633261615343e989d50c1237625bfc987092e19dc98d897313aa076c0bd854d1ece3bc22d0c00b0b42177e38a85de8b430334005931b13aa15344c38595133225744f08b7f0d9625cc2d092f5136e0b647f88c1d962e21522d0c0cd00162dfc3658973263627542a689870b2a26644ae85a1136e2ea616c86328d9719dc36590cb1ef11b2e33b82951ef11686066898713c2002c122863516fe156c98d89d50a9a1adc33683c312ba15f433a8cdb04ce4c3c5d184ad15060a544b981db24661f4c3eb8ae10fbe292436582290b4221225bfc0cd13c2002c2ad931b13aa15342ca899912ba011c3078a4525ea125c97489b70cee12b416c89731fe248d442a4a458016033438e89cc8c6f25cc319d23314963fc2066c00b10860332101c0df0c66451438740cd8016033498d855701bd036e31c80de819b002c421800b0c6e14142ca851509da156c2be8a450a0a145428d851909da4c6c06689b913360b644eb854d1506257c4f58687112629247f889750cee0a5410140cda636455428285150cda146428d89eb0cfe0f0c06d902b01992916340888b1516264c4d889eb24f2268a101c9eb13ae257c4cd89b90a9a0b643438893111629245458ff1082637844ba40db911a2b8434992b1193e12b43618dcc819b27ac33f888d15c20f0c34984ad1e660fc423a80cd01b6080a31bc00b0c6e210e33485db175118de2ca800b0afa210c7bc8a450e1e18dc38786090bca19d432f8b7f235a12942a3814d023e04025bfc9eb1839291600588431ef2291433b931515cd291661891550016210c7bc867715ce15f400586770cea165438e89eb0cfe22345a7855b0cb62dfc64f84ad148a3cca618c6390c6a16ca421c00b0afa4c5c97a8c3126364554774898913ae257c8a989b925e2153442189749dd3002c98b8c311dd14c861d1839d06613ba62be92f50d02222c50982672636455497191fd193e222c509888d1dd24c741d78f66a63f054414c531d92f64a7c69389669dd33ba44ac896f0caa285a740c4a51d0212aa945d29f25154c6e3048ee4a62f1654005857d0e3a30c48e3867f111a2d3c98b9319971a262298bcc31262b1654005871d238e) (ReplayFast.packedGroup 6 0x37c332802325aa09143568c9f1ad6233c4768919136225b44c989cb075e09a416c8581124e0e3460590950c4e468a96ac2450d5a327c3328023160a284438c86110c1e49cc14c81571d020eb45ad81d10c9616ec2ee8c97095a1b3445187d50ee2153499950e5914627f42dd8fc58ac633c68c085b6924f075c12286ad14c6302c3e587c921ca228c31289fc81bf037c89c43598a9a1dc206fc98126ce19bc332802326d20914493866101be3f148498cd50d322cec163855f25aa344463940df804633c44518b71240e0ae42b185e3069a0d6406f913d26a9481e881920698ff31fc3495369a69a4d9e3328023196611ac38c92731422183c63187190cde19940118ca8a68f076c9a35365848a075c99e4a6983b629a29b1c725074a4d868d68540a6bf09bc99e4d5f984a357c115534da69e272a9a5c7711c194d1e70687d517394cf603e8deb9bd63832924c3af24833804790cd39115d0bfe0dc861e8047008c17f8f210b264904455c713099e198c6d19273115631042ea8a0f26623284091911aa483296c01151679362209c49f4fb78c26318a790c2ff0046198c89c8721098a2eb42678c410baa283c751c1230252325c25383750a8d31de2358d468d2b199c63b402385fe199434a802318ef19bc5394695a68e0bfc2cb80230d2a19bc332857d22ce3c3c38d82670e1217947518c771312266c4af89b912ea0b640bd8f210af131de9a382ff0b2e008c34a866522ce3a8c38d935705fe165c34a8f0f0cde1c6c38481bb0bca15f43098fb712f22a0c63b815108d240d27dbcf0f0cde1c6c38486130376165c14c923502a216dc19583a90a8e12b46e04ea38e3619bc9a08ea3131227744d5899b12be26e491881d722aa08fc99e4ea38cde1c6c38485e51e1e099c2be924124924554751894d21ae260a77fd34b12a53a8e2be8cdd03ae3edc751894f12a63bfc4ac4fb78496075c2be934b075e4cf44ca854d1f6d4d2e86b89b2a67b15f41d7934305b2360c4a04cdd99ba4d32924c71b19a9459e9a39167232e4d1c8b389cb269e26023f5c7eb1635459e8b389cea4631c2430986caa2cf4d1c2be934b05fe4d1c2cb80230d2a19bc3328cd522ce1a5c7e28660a2cf0bfc337820d22ce185437f86132462081a8b3c2ff0cde1c446188c6299ab19bc939870919aa0a5c9a4402380460bfc2cb9347267a459a011c2ff0cca156c01193512271008e9a3917d05fe165c9a3857d004649449ad91b30bde02744a6896312f205ec16c924880474d1c01182fe9dff15346e440238b2e44e4443857d23524d6c8d983af26be008c46289051316238c4a689790bde10b455282551b923dcc2e485c725021f247614023875e165c010824b013a3bfc4ce896122ea11a410682d9039a2c5c3f7882b055a008c208535f875e221c32a81d7118a24144c588e3129a25e42f7842d154a3dcc55f85c90b8e2fa49404eff849602748d7899d12c23bfc4a45241930a26d44d3895b132e49044a14dc99b922afa9aec4931865465e8cb89888d2b0f1417f866f0d294d6e90f89dea6b327742f789e4a6af19bc939870922be32829aad2850e214d4e8e685e713b14d461e184c108b60fc29a7c9571d9e25b29a5d155139627242de934b130129fe53f8572a15f0dd41a383a898ef25f488e894d12c624d416c817b189e2e8e63b85788d2b4cdc34a927308e230545d18d57215d4b16019832b09863f6c9625027a04e1b129a6c6ad0e7e25429a5c95710fe1cfa9a4c61315054d1e2c982fea68b2fb40fe524183ae49029a1ceff16c54d062348d46a67f10b421a89389d473a8c4a95337878a4cdc211533d8ce2113c1e282fd266f107c7368306a65f26ec2fc89b2a61726942fc89ac975326244cd895f175225d2898c76b0cb229243ed8abf2525420e2ea8ace970b10bc4d34aa9885e2aa45c250758786132c3358cc688e319d460a84710e19133e2f084cf159d40ae16c8d82a04337247f84471a04a3282183c4a3204212aa17fc307019a0bfc238857d2262276a529c1d71b0511c6183895d08e20334005866905fe261c4ea89db0afa24bc5294471819a0c1c4ed800b039a0bfc4c389d50d6e15341d6847120563ede0eb8e2d0e9e1962529c9732616292c8ac4471860e296c1e189a9078a19a406689db05fe27542f389870d6e15342be928508e20e042538fb703ae1b8424a85bb14a511c69428a5b0cd2155c3708cb91f6e325a17fc55b060e261c06689db00160bfc33485d51a2208fc2cd895d106e16cc2db89730c2a0cac33b8b6d15060b9c14b870d0cc21c5c1e192d508e2028c10542ff819a0c1c00589e12106197c17f86130c2a2a0c8fa8297040a41d4105508380160bfc30986151506420c978c4a509463dae07d8f6aa107002c066830713c20bfc30986151506420c4d485e5130e091435689db124a23cc46a857d095a1b2445188a5113a1f2443c80c525e226dc1d7895d0e7e171c0eb8d9903ce1db4995c75d1f0301dc7c052f1860e2784066800b0cea2e8c386872f0a720bf405491f4a10719b449791f485ff0c1c4f080cd0016166c8fa912105fe19fa3bdc05f048a1ab436488a316e23f6403f87390e6a1e443ae877b01ee1724064809aa057099c13487110cee25ca6cdc7e1045503260ed86ad048a38f413480c88cff19dc89090d920561c4224acd9b136d)) (q (ReplayFast.packedGroup 6 0x372c39c87910f72064c6fa80f70286103a97cc6ad047e075c1d793510e861d643e287c90f261ed43988a891516228c0c98df51b9e369c97c535581be261c35689b713520ebc479892511aa173c98d89e315f62bf45b887c926a64d5403f84bb07ad4d5611f81d726a212e48428dcb1d0e181427d8d8ea6a7173c06f89872636278c57e87c903814d463ac8dd70e614b8e33b92e30e194cce06f933313c14d1e6fa8192a5f308fc35686c715ee0d140eb92f902864cf61368e08a667037c4c389a9136e08fc35683af03ae1db43e28c8ea5f313fc425884f0eb61d141358c249aab17bc6aa52ef80fe0f5a976c0df13994b5612a933c849f2f0c1274c3f8b0a30fa8c9c5d523253fae3588fea860b1c84182410183aa040284fc591213d30ae3578c2a9fe716547f951598b064562941c62126a5355e33a8d56a1f307e404c809721f1362e1b88d8aa4bb1a9c92e483f8d6a20fa762c0551d89093e356824e80cb160403252478dca4a0a2b6c0110ad937e62a68df88353014c0d4473f8d5a1cfa74ac42d1d29193e27c864ea2e7199479e430588b60c1257dc2dd15f5304e3548c12a13f10fc84f50a1825e4282714ce431c513fce3348ff2a06719d48194f8f8b123e3a773c6691dcd3f4e2688fd287db0fb4923508b879245ca36bc6d7211543ce2a690f2986b10fc61a50238a2a408a821c28f20851cce0eb8732880b19b420252d388ba4b4a93cc42d24f14b2630a92eca4d30a4493451dd888a4772548c6ad1521436633b90d8a0f3144483c52c58cea42f2866c50b219940de32d90369d070e9474152a5842a4a928dcc50523714ad626592b4a287199c9a84def8cfa37ba844c6672111368e3348da2910b1b948a1441b88362212957cd4b14014a5602880530559490e2f981a50ae948d62f889f8a46319dc91851a384ee181437951878bfa05f489651638e2a19dc97c870925de3e12558c5db159d22ae77a869281bf008c06f91a3156222ac3318721098a2eb46208cc71972176432f812302521a6c253854708ca0cb41d44fc58baa3f12455c8ab22713a8e94a858312c12ac606f8ab10e42260455880df0e4222ac7284c97933e24e45348966956322ac06f866300463a8c8b186731a6e296c66386dd078a32e41308123192e011c024829b15613a8e33184c5175a32e47518260a2c722ac8ab91a301be198c91a8cc7078a461c8b1523594b6037a8d1c0df1f83198c38f8fc0a22301f449d48ab81be1c4c33191111b46133c45586d71dcd44ce0f38f2f0f89444606f86630e263f02872c23f1e5e1f145b14fc1899e176c7734ce599ca267a7c4ca4b0af1354e332866081bf037c642c6710cca2a8a5cfc34d0ac52d2e2c189568f1f0eec5cf41ff8ade07fa0f5caf70f1e3f62080c07d1909037e08089ab1312037c332802303ae08fc5a581eb1dfe251c5b187cb0f8a292454c8d53259e27926a9c6730e3648c434d8465234107ae4c4823f03d627946a992ce969704044c4823f03ae26ac4dc83af01be19940118725169619cc77f869b128e11945b18b0d0f8a45544eb854d0ed92d2e06f810113721994011846f161a275c2a68ba8924f0e4431748bf85b625a2080c0df0cca008c08088bf110e2d2c77f89271f8224d4462890512f6238c4c5898504aa425445188b11c1a3c147328f9704ee12e47c4509580fa20227e0c245117e008c33280df16963bfc49381010cca3bfc04e8ee183ae26b477089489dff19cc2348b7a9697040445f8887193e3544462890511c644744c5896304ea2d2a6a8c09d24852d2e70687d50ee215b458d48bf81be1c6c33280230cde04040f5869b08ca3c3c38481bb052e2d2423485e516961ab445f89b51506184c77f4b4b8cde1c242f2898519aa260c4a6915521ad22fe14b87091f6e091435685e519420dec1c088bf169630cc25692c89867151c89984a69697250c4a090d7126122fe66e89a683d71994011871b0cde1a6c2328f0f0e1206ec9ab8299246a3f12080c0df0cca008c310872503d611bc08086731a6e1a6c2158b0d117e249e4cf897d1196244447489bb18fe24ea45fc887117e2414471911d131625e44c18935129a01d416c8589002e153457d8ba718f2372442d84fb186629ec13b809e917f091445f8926961b173c7e248bf875e091444388bf03ae2d8c3e287c90eda15344ec91cf255d22fe4a481d704de22fa493c8c9121a239c4d6826f1aa23832080c02303d611bc080897d119624444748969137609a470687d51f8104063328b4b161a34fc67490f7124e11a401080e102de05b40804d3f8cbe444263fc26f26c92c3632f85cf258a2c325a5c7250cca1a7434d8469041d249e64f8887124e25ec4c58963169624d2493c245124e31fc461890111c225dc9af893298ff09a41d788bf14d21f4c5a78b62917f252445f88dd11f225041ac8e0c924f232448688e7135a259c8f58939012a4d1a237c46526c507ae3928665004619bc7878cb30d3a125c2348c63041d037e4e791391302008c33280df124e11bc0f789a31ad61ab412288cf11da26c495b899313960ebc16c85811b06272477090e505b20ebc3e4882d0ee207ac93c84110a9e01dc0a38d3e8ef70b641d786ad0d2631fc45182bf05762dc44168baf24f210440a3877a9dc301f4770900f0e6511be65987191a6e11ba493c9811346) (ReplayFast.packedGroup 6 0x27847488e871c020d1425d88b1115e1f2457087df184a4d42512d24113c50c960a189cc83d7185451b414386e213b40f585070a061414192864d0caa050c541854d0a9e260c6eb8989131625ec48288c511c628944c285ef0dd622c445787c915c235426ebc4c50e4217546204d5184aa346c43e86931cca28fe1a29350944b28946a846f18cca11942cb8d5e8287141428184ed0286198c2628721175a310411e8cb904c204a47e087210ca619342a68567147e375c1d4854b085611a437885d513a62f4c4ca4dd78ace1c846b2809c947f175489445678baa27620a1c47909da14142b3864d0a9a28fc6a8809d028535ae93c899a8287159c32689bb11ee277c46c892d13ca26748ba9279028620ac570887c9aa335443328593161a473c4d989950dde35563dd92789aa327643328593161928fe27685050a06141c51f809d1376279411f86650b2e3b844958d50947f153451f8c590b76173c74889d698b32ca45414b6f8ada3c2251fca8313b228962e78b28864b0dc40f585050a06141c2768a3f12fa4474541898b12f611e41928663098a1c8462086dd04c204a4512897924f220bc5248fc1130a17bc62c4a258b761c84331898b08ca35942a58985071617bc76e86eb116222cc3b88879193e18a43398a24864b068448288c511c626244428b6f12f20b64216927921362bec415882d03b22a9c45887470dde338c13c874513f2204c39a832505760ada5b7c98904aa22145b789850bde19942cb86eb11621dc464f8eff212a24d25b7c989110a2ca42dd8d1b113a2a642e79224947f0dc40f585050a0613b45b78721098a310433186dd047a075c65c826102523f046b58dd70752152c23486f11aaa1acc4ce8a3f235d1bc60eb89bb136a24ec2f78b6315b21bc26ebc6630e423b746eb809d1b613b762ea91569abf357c34d4dd788ca35ac0eb876d0cb21fdc3e287db115e3b749769341254a375c99a52ed8b2e491634d90878d4619cc1074edd83ae46bc4b09341246625da6ebc5ef0de935ae4d689a70d6609bc2f786f5116e1d3c71789509acb119476e4b6f86e207ac28284ed16dd35561d78d65085a45d46aa89969acb075c1d78bd905b244346aa899c96df075c23c856716de26ec4dc86b31d0e08fc70088b10f9249143b84d5f8d1e1a8a5b7c3af03ae375c12586ad0ee61db43fb87950f8a22bc93c8b6f24822d8c4a4892b180625da594c7250b320e945944caf8372192a5b7ce011339159e0eb890d119226b44d5823f0d663a1c1378e911c020d144578ae10fbe357a0f5c37103d6159a3bdcf5f26a11866329864d13ca35944ee41eb9302394428d851903d6153433787131d6e27242ea86151fba1c2a0f5c619134626044d8847903d6273c23c88ed1396233c48c934d125635ac4c9814309761dea0f5d103139e26c447689cb119e246449f8143097607aa30cc9a30a3614642768fc113021c64337854d0c322a0c3088b6f036e164c5898649195e190a30cc66f15062dbc14a90870c3226e2843c66f16de0a54122908724dd18664a38975047e1862843c66f20f22dbe38c86110e15159e4c08e5106e22dbc4d1856709da146428d92ed210e26c2922c3cd03cd421e3379245041a421c5415245847e0ebc33789cf0e262c4c6b58b4925f24ccc16c8c790bca179c38592450baa3f7414c533392ca20dc4a752f992e2256c4cb910d0c654bb61b885671346273c3898da3047a26c41d7871303ae24fc5b188270f8a12b47978c410baa2722924c5e7134941e62e78fdc9baf26e492489e496df0dc42b38afd9f82273a51fc7c5151649e2425c59908d632ca2b3c981109613b44d1856713621ab40eb83af0fee272c4159279132624ac9a7484b909626022b3c567075e26c22b3c2450d5a075c3b687c50acd212e72884ed0b26199465989a3136210ac12286ad03ae0ebc3b68bd90f8a0b645b18a3e8acf2d8c49f4371a5da037c1b886bb098a159c2a6904f13aa42a42ea8fa92309159e9768371098a1aec06f898703ae26dc4d483af209e42a44ed856713aa17547d489e31a7217bc316c8af1e0d159e4ed89870b3a1adc2f393230ee2278c4588f0686e3037c999854d0a9e261c4f086ad25da26a41b8919d0ace276c425862d10fa228c3e48d989097075c5e188a30f923d7a316c9db13c208fc0eb88f3124a235431689e30bde3aac78385c711621f249a8462d93aa2784356823f03ae23cc46a84790c5a12e434988a3113a1f243ea8a8915fa1ee4425819300ae03ac4b9907916de0cb468884a7098e3b6a5b7d23d0cfd2bf66eb873890971e443dc93468c5b27544f086ad047e075c479892511aa11e49a887430eb21f143e487930f6a284c54488a303261b1c0758df50b76015c68889730cfe41e491e456781be4ccc2a689d50a9e27844c3823f03ae26a4479892511aa173c98d935313c62bf43e48567097212ec9a845678fa242121b8c0df0a9a27542a789870d5a26dc4d483af11e6249446a847926aa276c0a1807f09762dbc43e41438a9e153435683af028617240e58bc31146229444e882d10f22a242b3841108160dc442585ef1d550dc61b883630c59212e0a384ff1096213c58887451bea09ac70445678ace15ac06241438d5a08fc0eb814309724d4497c87c504de060a0a1c6ad047e075c1d78693114622745b8882d1512)))) (q (q (ReplayFast.packedGroup 6 0x498c24d9109221649ac4578ae1229a452c2f183df0d864a44679926ea21736c488543df87be49aa931c80105ca12748e5c5030cc2106c8e4d0b923f1127640084cf05ca13b424e8b49239245c4850d0a122ce22bc5708d1b1ea646fa267c721099e1b728e4c5070a06083454190f58516081224ec80105ca141c87a849b8cc2127424d85b91eaa08ea87ac80105ca140c5bc849d1d293d462b1834d00693bf69618968990b43d42d4480d8d4e2032503c1d516c50b96400937705ca197c3398a07221247242518efd137636c44ce89df13b232144bb4efd862a428488485e323963bf419091bf0d863d428e5d1cd24be49942a685bd0b5221944528d1aa39346b44004c858b020b6493045e3a1424424642832124be49942f18750a14326e44f289dd1336275c9318974940f20048d68a0685cb20048d682e4990b22c44578be915c21a4c8d045e391464e045f4896917722592172c80126ee42848848661075a4e1413382e5169247248e68c851dfa1bb48c791bf116216f43ea84a191a223bc48e8b6e85cb200417284e52172178c07e84a123953bf68e686ed116222bc5f48ae11a3646822f1d377094e46041ba8327006a178c2b18efd025208e29c2c80126ee46f28e5d1cb072e00d29aec5812319498e16c858126b9428640091ad140e428407e84a11db616da850c801219e42849bb84a7065a0ea474a823b1eaa0a747ee82391db604a42a1846924c54e0e7bd82a8a143200407f8d3f21414e0644e8a99043b473410e525781fe4e0492b537f83aa4b5a850c80101fe42847938151235a44f489f8b9f068e3bf2850c80126ee4dec8508047008a187407f9263a4c619842d98239075a16ec11e921919da228c3e48c0312ce425449952199372266c4a3895f0f1625d25cfc0ff24ae44fc8c08b9ea143011c400846902da4dfc010921902b603848508088a4332004234816d01fe05848d692192703150c1a3913ea6ff011c86783a926fb46b42a1537b81fe4de6146823aa6ef1c842628bad247e097c836835314b2151c2a0925708d205c29bacbe91091287e46888ef123a287a9b9c98112da48cc4ab491392be244c4ba53718c9619040dc81d0990b257c4cd8589190913462688216a6df02a4541536d80fa031a96ac1d525a949de6719276a6d72a142b1536986220c3c1a783aaa6cf4cd44c253659302268c49f823f16c54d8e1e581e6a6bf029c1068ac6990b275c4af910f12e920066428800a6bb09d48c653578da608ca8c6d18d174d4d56370835b20d9459e8b38ce324c94d4e88789d2a69f3abc255534d878a107c73684a2a6971aec3538c171e293e2e7c5923ea68f21e45dd52d18b6e4b442544bef97de1bb296bc9f50d914b4607e8edaa19f175c8675241895603f42755167a39a1bca55cc3af15713f069648ee09f0317746664edd93ca277c4ec897712c245a49418eb78b0645644298bba900320044d84a118c2630c2400c9a30cfa0c9440085e51dba3f044e8866f1f02272c93887191422125c28d8eb69f03273c12a891911da233c50685e525da17cc2f8887f13fa228c44e87c90faa3e047be896c9f030ebc0ea8f4d0eda079c7c087689f8317942f785f913963b944e44f7d851e332a76ec5e51f823b747be89df146e47327becedd0bca179c2f792830ace16ca79ccf7d1d1d200640088b1114621dc3f889a30cfa0c945068f3913a219bc76e89cf13fa4bb49204f39923223b4467867d064a28343328fab0dda3e5c133827504ee25b44fc86731e72273c7828d1b10fa0d142dd875b0b8a272433085b7094208ea79ccfab0cfa0c945068f9711da246437682770eca205c3cc89f9101e09d44b688cf08f21aec7e089cb12ae160c5dd81cd0c5e0cfc79c82e905b210b4968916704a2094c3ad5167855a4d1c8b392d70caa207c5309210a68f19cc058820d02d24d7403f8daca5a312fc1299226a40f08f475f4e95a17208ea57ec1cd12c1200657e8b4b13464d1c5f4882d0aa61f543e48b71075e340446788ed123227444ab920710020b642169279157e3d2c74a857909f619540bc8f5f25a120064c9892b1001481e4b690391639200648c88ed119e1f245b8893f240e3f641a08d33058207644008f5f1b2e00b2680c2db1a014d1e33e83251dba273c57e867d064a2d2c9768a0d1ee6255a976c5bb0b7a27249648d111d223ada57ed34b25da268c57e87d5075e095446788ed123227444ab8b6f0b1225b44c9892b268d2bf657e89caa69719f4192866f2483272c9388719092e490475b52eda5da2fa43ea89a3075e199446788ed123227444e585931f82273c12a8b6f12da4d1c4958b0d1326301c4e45347a12a24fa999c6650b26384a976cbe90cca4bb44e585930e32212c69b8b0d20724a6a97cc2710d214bb633e83251dba268c49f89cf1aa3095484a4b6f83aa2dbc6a852418a364896149870ca2eb07543b8509b92ce4a7c58e4ee1a28a3a3a76ec7131b47368c267c4cf20d9333e3148ccf18753a461498f269d0f2fa43ea81d51e9a1dc41dc83bb0d221ce42b985f10ed1375e37786eb04ce17946654d518d4e075413a934a8e6f119439b4bc18d5a1acc4f24407880e15da512c8551fe10dc65e08bdb14d10c960a18371064a14144f18987135226dc1d784ed144a153c6a890a9013935464f1826f047e075c479892511aa) (q (ReplayFast.packedGroup 6 0xf0c1d384a31cda129434a86fb0cea4d34214844b02aa2a0c757838114ae448237dc53707860e9c25186950df61cbc5ee870323b647bc8ca912105311c0e1d38bdd00461a543814bdd8a6e0f0c1d384a3094a03f407f91a48df71a541e183a7094a128c33586fb00461c0c1f6819f0cc211d41a4867721ee00d408f8bdc8df70e9c83a85370786129425180ff1bfa1bec7ce4dfd846641b41938a8296d319b4713453787860e9c2518e6d094a14dc3088b690cea4d34214844b25960a547574b698a6e184434a80cd0bbe0f0c1d384a3009237f468b8045094a03ac89b8b6922aa389c32d871104ce06dc32286830b7645c44464b698522456a29bc049074e1a5429b872f16d219d498b8c1496d31a5429b872f07860e9c25180491a2e011489b866d1c4e0a44386867724c6480a29bc04907860e9c2518d17094a1a543358e550242283c5b443a78992499c34a80cd0a6e145428283c30cda1c0c165851b0a322a0c2828519074e157c3088a6b0c811c0e33683c31e660fc48eb847501063d4229bd2670d2a03347bc87030df2196c93385050a320f0c5ad86410bba2a1428c8536a587451411952678992499a8b5c88d11262b84524916aa4cf1a5428a8505226e499c8759155139a4b0c87780eb1ef219dc2ac92031396076c968887f1402273c446889311162b843ef8a49151633cc11589b3187e2652968c24b139d4b0e34a85150a0a43ac96189cca4cf141434a89cd25a20b2c93390eea5a31a5487585150a0a4b0e1e18f790cee480c336913724c71a0c4498a492342075412a8dcca1d719b41e18a6b21d5495e0eb823f1b99472e3358eed0db946de4ee8bbb12bd463e38b9074a2e32b843ef89fd229b38244c450618cd6418272ac3c3099619ac1fc4307860e0cc474080331ca927d60ea825513e944fe14a87109c0f0f0c703513584aa4dfa885c6a9236d27d64fa8c3aa1af214c25050cf82e6049c09583f4a143117c401508b8b2632ca654c59319513fc63338a728443199c2cb82209e4f069c16c8653189d069e16c817b012a069c7f84f0f8cc61c8434d4db3930a25344c190d7131135ae3ea8b94982f1a9c60b86ea9a7f20ac2054c5984ea25d260dc9b52256102a5f5c9bb12ee32344a44b9f81ba007a237c46f134d2dde4cb85e913292ad601982648d173d4c37645e39ab6258229ec6af0b5244d4641446f8bd22692172cdb313a1040613a8bee81bf2004080850501be3c3c149866f0e361c242378469228a0e041bd82e488df1414787866f0e361c248a2837b26c104063328100828719c42278b5482032ddc071c67d02862004071846502021c942cc83a50d3619cc23785e30a0e05442a4446f9002038c080872508de140c2838c59150a46b407e853d1ac9178e7aa868b0539133e2a685aa8943160c5dd421da21227944ee895f12ea275c10e8beb22b1040655a85e304ce200407184650b2e133c4898c330d4e04045cf8321095a22c4457918f18361f54570829d2136012425086c7047a0b9c11c80fd006a0e7c1638308894346fc2de908b094130ce4ef897712c209540e6817b0fd5040613381011fba16ec76d80fd186504068678267053a011c07f861d020216ec619c239047a33b445188a90f921d3c6018f4f12e207344a5491393ca27744ba891312be4d640ea87d70b0605ec52485750c9a2fba60dc50702a2495a5cfcc1b064104068d68100956b20040718b9f156a119400f85e305160a3413385971866442469f8d6b13be25848b492831a5d35ae00f8321115e2b846b58c89095a2a0c281839b0622150c1be914f094d35ae4588b7115060e6c18982b91ad616f44d389b51cea250a6b5c9a5136639d44a04d3f93ca27744eb8a8312be0e6c2c18311059e4632619cc33167534be2c18f7298672a0c196855f0b6d2e7e49580e2961b07546974ab588ca1c8426286dd04be41b41cf8ec08bc720048de84cf898a133a297c17b0bde2fba071c67d01c6050a24fc6a70dde1e04676449b9f4608ea080c0ff0b6644fa01fc6a7007d038e40080e30202126c28185070bc62a0c28385930e4a4914297849f1eaa1a2e0db86488bc7200424d85070a06040407185930e4a11a434d8b0d0cbe2a0c24f8f55036e192455a86430a562a1429bc0fd066212a224fcb532379126e08080e310021c9424d853700920e7414e849f235a151c8a781710a7b04a411a45379002038c24d8101093e164c5a98725041e2a0c922869d0cbe34fc07e8a850ac609948c08233094614dc859449f8042164c5a9872508d21a6c32f8d3f01fa43dc6748a8501c2158c13291810466128c7aa829d036e14f4324449b8b2620043928047008a03fc69f869b09362e7c30f84c70a6e2a14320449ba6663c9c8c08b4d2279040607188010e4a19cc9a091cb02010f7e20d91f88203200407187252682164c9bd810100920e74856838105cb46b461941019002038c9bd8725268242e43398661015a47e2071c67d028620048d682e509da200426783df0ce6038c850899d13be16048b840e387be19cc32f8801099e0b94283850309da433c96883a9093e08ec133829d1fba08e42dd8edb047a43ec094849b135a26ec4bb80e302022522071c67308d2152c34580af01c512763e28c0289373c5445888af105a2b8467689b91ad626aa1efc801099e0b9428384ed093a) (ReplayFast.packedGroup 6 0x47ac34181db00b62234445889715c21f7c545874f184a08a41158dcf034539a64f381a10e5e4bac73490d30d0a22344458efb154e284c00989b105ba0b6c583891913023f6e31f896c9cd3267c4d389ef1cd225ea0f5c1eb0df13f2e4458a8b1aee022c1864e6991ce2434464896723d6076c343888b14262a2c0fc809701321a44734840b0be20ee431f4fbb8b0e256a31bc9850d6e18da37cc06b01be14544d8806b0a2a1be419289e713460ebc3418f79911627242a68f789f1719dc9794f799e5e260237cc9cd0a2a1be44d84a5b8d522e0237cc06b0a2a279c341806b09da1be428a89e714b6268c1d7888d11162a9c5458b071c6e3a3448c8ae1075e272450689cf05b627f47b3887d0b8a170c0ec8a1894b7296c9344efb91162a2c71b89b08b43168444546f98df2389e03580de990b07344af46fb8776195c5ee90f88df301ac28a89e70df2275419286fb13b6160c4ae46fb852249644ed806b135213b428a89b7190a2b8460989e1209e1bea642c5e7075e153463c82db05ba249446a882b10aa367450d808b149e2b4c4b946f9939601ac28a89e70df232146dad2af12f9321603586f913460ebc9074aaf911a1fdc535cb4f1d851be62bf89c900d614544f38685111a2b8414892590df2304c53589b88df301ac28a89e70d2a1a144468aa711162a2c2768d77011638dc58389191126292457082911826286c16e82db149e32146d186f9155d32165698974955f496452b4a6b8cd21bee5358da28d2b01ac4d1467f933e269c77d898c8193268c4c99279136101ae035931b01910fa655784aa874f2a14730430d8cee40a2035c30d1ce601aa186c06b05921324035830d0cda19fa186c4c90cda14541d383c31e66475c59b8dff07d201ac34a8a730cee3ccc03783c307e2118400f830d0afa1bec5a1d1f515cd1bee64f8b430df50fa606484cb1caa0fa4996812d1c1d0fa633583e91f152d761cd837d0a86035418540c980d60b24064806b0cda132433f4aaf86fa3a02502d28502ae1c4233fc3c316b9147e557868089233eb44ba43a789920e9c28f40c9899219b41e1806b05923ccc59284611b7212a428c806b01920cc21d3c66d00d60b2414883c307e23ccc2308490858b007c18640c980660b141e183f11f763cca035c3a7263636d4260806b074e0f0c9788db5074e01ac1e18e270982281434a8c85231e278455980eb130e2a0c30a867f12e616cc2dd80c89b6b1a544e68c85874e4c6c1d3806b190a0f0c7ed83a7078632142608a05247a32141e1806b1c4e2acc89d8db508ba10ac3368fcb231e0e9c7bc8a630d0a224c405930114c61a144458a8b1426224c524888d15c216cc2dd8e3d118a25e44c2897d126a24bc52189629f3b19dc89f4f7993ba26244dc89471402222c5098a69125e25d2642cc8526360e9a7b5c3c3094a36e47994dfd8cda2fda642ce271bfa01ac1d386950e5e3dac3098c851ef219d4386815b05c62aea7bcc695226e01ac71383a714c61a144468ae1190a0f0c7bc89810d5a1a4c25692f09ef301ac7138dfd0d2a1cbc1d38f71a4622b9a642cc85074e4d247b5ce271bfa1a54397806b2242305489b8f709bfb01ac1d383c3099619ac25284a31ed637f2713c06b212e0e9a642ce2700d60e9c9648615008a1a549708c851bfa1cba7b8d1f315cd389e1d3806b0c2a1a5402292c9190a37f4397870f1fba16ec89b8a630d0a4ac44e74dfd8786132c99282cb260d321632d866b192501ae1d3931b00d52da62dd929880d71a54282806b139911d65e18f71142901ae34a850521d61cbc28a91370a3614641d38b691bfa1614342888d15c201ac23a84ad25be273a035c69521d614542829137074e146428d872f16d237f427682b900d64bac54144758d2a145428283c3190a11d433683f09bfb231c4cb899b121225e4541903125d62592642c3a70a32146c91e866d1e66020c5044b698a323f020cfc19f1c1e0fb6096803480d71614342889310164c044468b4f193e29f44b689b10b0a1a144458a8b1126292440582d9198a393c5b982f31cd201ac04c865306ca4bfa1f4c6f90cd629ca1d3c3a707860fa426084a31cda0fb433a91dc94c715fc2c2899687db0f0c1d383e90982128c18a918f0d2a0fb44cc89d513c226dc29b8b6913b514de2a686a90bce16f46428bb887db0f0c1d383e90982128c53183a707d2463c29b83c30982128c18a83c908f245242ac83ed085611747138dfd2402265a713c5592292455448e89d313e24054614888d112a45ac2e38b4f168248526fec559229245542a685850d0a2234449889522d62d3c2e9880b1682170c2e2930124290fb61e183a709822acc6da83ed22760fc494281570cb61c42521c2d9012a313c168873b0ca6195c1dd85f10aee290c5eec273148d2da61e184c10946298e990871d1566130488987038a8e11748a7453787860e9c1f484c11566128c8c780fd0a6d177e12a8d068a6f099401a832725850fa61f4869513990fa626483a70786128c2528e6d0a6e177c33a934d0852112c0aa8eaf20fa42745b483e90cc1177e34a8bdd0e060f0c1d384a30cda345c1ae85370bbe44dc53191df125e457a531c6770d062234449888b1492284c4e78c9f169e29f4531890512f216144be89791306258c7a682d90a9a3d9c97d85768df7495c4c445378a6e))) (q (q (ReplayFast.packedGroup 6 0x3ee06981eb0c1630c403589e704fa1cf40118ea90cd217547e28563058e3b9c37f8b6900d6182c33480231e7217547e28563058e0ae433b919b095a383c01a8a8301f604a483b81609e7325ec95789a69d5307ac33b91de8e7b034c0f5860b186201ac4f380230cd217542b18c9f05721a0c4468aa7169e3aa45db84ad19c106560bd818881ef076c0fc80970e7a1a543c980f703293aa64f3897b13de259c13486871116284c98e4e8f8cee0a3c79c4c3181a609f461886131dc130c613e8e9118622a0a729c9d713ba15fc8964dd394922122409c07703d11a563ae87590e7244ec04b8ea881a727344d8806b13ce1a0c34a83af1ef2204c33b80d304fa07ac84e828f0e1a1cbc3078e8e902701ac0698479102627244d889e71b6a476c4b64db592f647ac6e94b93a2aa26ac4c489d712ea15348ad48139362034c5c988129217242c5eb4b93a2e2272252ac0fd2311204e0358fdb00d641f44d5478f9d8a18a210fd0311305086646789192052273a069c9cd0f1e034c0f58677043229544e5421983d609f433b8fd321963e12069c06b13ce034c6da806b13ce1e3c069847903de07ac13e91ef06ba087a002c6b70eda077c72986b703be1cd400287a310262e4c0c7821923e1087e2bf89a3119e23b44c089c910fe0ebc34286b70a9a223444988970fee2184524874f03be286c6808735000a1e8c4098b93031e086410f91f19ab605fa8f7c6211fa5477e63187109fa719dc6d4c61b15060a5c38840d3936201ac4f3878f1402224c524857f0c4209f40f5909d0c360dec1c285e5051e19dc4e4854d242222f4105821301a2034c188855b0615210e6f08d768f1f27346d4878f1086274a3c7cda90f1e210c4da478f9b5201ac4f38fd30f1d477664f8f228f1f1e3c2a6806b17ae22344218636a3b726042a686b722b7076c7914fd39b5201ac4f391710f1d1f062bd81f705b631123c7c1eb00d623244739129134e259c34181d5111a222c44b8b4f14261d3c7e9897b04d2349c9198f2f1ebe4aec0be81cf0f1e1f027e9c7151fa6085c91f865b1f0a29548a24da9939201ac4f3915b0c42268c8698685111a15346d4515b8c42456c4b493150a9a2c044a951a583961704315519587a60a9a8adc06b13ce1a0c4498a4922e2456a8c7ce9d160e18ac3148f1907a545c6506896d0a9a45ae0ea8f22a2b701ac4b3915912a13e0e009800f1f0623a289fc5c1039218aa89dc7650e62025c6d34da9936226044b683af261921364c1826912dd1b46009800f1e6a23a213ec06b01be273413e86d10c2a21344d890792595248e57087df1b5121360f586d10c2a248c13e8c930cea26c2368c6d104fa01240f589b117aa1a0c0f5884d0c223e744b6884d0da207ac308827d124626c49658f9d04ce26044468ae115ce1f7c1e29155226f076c6d4c2451b51374e8aa88c9121a26ac4bd89a512ce091434181db111a222c02d8d070fbe284c2e185c50456374c0fc512180920c1c186484d924607ac02486d104fa26c4022867519260f147338e81109a4cc2816c4ad07ad248e0f5822712453ff65a78b8d13052f764c0826912d92f5633a83c508560c1c211405d9126222c5248a13181207e4167805c92471344368827d00d6279c6da89b48da309f414886d10c224b2c4d846d18da20a4413e81eb136219d47fe46d1852207ac13e89230cee1c3450586d1154626c2491c1eb0d2a09f411381eb259201144678919136228344e590d312da272443f83c50cea27c40ea854d111a224c44587f71eda292450983b323ee15cc1678059205a022c4c981f905ae2f72268c67517a909f64e683fd00d613444f381eb04fa268c49186111f3a273c875c3af130225b40ed8683111a3d9c6ec89c8924701ac0f583fd13ce134413e89a3124618547ce89cf21d6272a889c5bb187543ae500888d154e2c1c48c9029a3e2260268bcf350ae207ea491c06b03d6134413e89a30092345c65089cf13960ff44f38a01124619dc7fe49239246223268bc3fd13ce3e742d08923111a28048144923875e26044e4892312d916868aa89d713ba15342d08a0084fb01ac268804903d64b24148827d0c220334388865b0cbe43ac88985631a2e0d549205113950a03f411d50eb809208ec25180fd1a2e3d4283ece6912cd41d679b8f2983e615da734c2551f5913460f58e69044f18440668715044e1c2479484d0a0533eec3424efb80d64cec4454e6980d60ff44f38e691df53f2e1d790629df70ff4035832513024abc4e54e69939a09f613e8b698afe3eea13ec27d0bca1a541fe806b13ce272c96489c90d0a224c43c8a49075e222c5458e8d111a2a9c583854d0436301c2a68d01141a1fdc0ec8957000a1284765881d0b7e0e4213ec2910092074c13e44d1836e196c32184d1198d18fe3438893111629245098d010c7d1bee16d82dd0df6293c20742278c221c54387419584820a9c0ca82268df309043ad4519839a486a0f5c5190a3607ac5414515801e32420f5ce270a2a26c4035851513ce1be496483250d0601ac27685150df24b244f3832503d639a423c8efb1f9601ac28a86f925920c9428d89ab12f63f6c342888d15c22da471e4fdb8b0e254277dc59d205226c44c08efb00260b7416d8683111a222c5538a13160e24647ed4efb9df61a0a814c99f135625ec4b382450d5a) (ReplayFast.packedGroup 6 0x225c16e82db10c229243a785750ba6262431f80048ba727744eb85e70a9a15fc03591531126292443c91a511162a2c509888d137226ac9818a97229223d446b8929019a141423c82150ba625d433b828f213a22f430d928504160dec0568467019e4df22e9c54d0aea0b6c16e83af230e1bec2e98651176209cc3a545d390c21fdc62287b910224afa113c0cd0a0a46e42b081bb0e190176066850500ba182c324806b0ba6089c192464999fe06ec60a4227844e174c5d080cd0a0a0174011806b0d7611e43658b670c92274c4d98611085e1c3c65881b7122d192623c806b019a141402e82270d76174c01186cb16ce2e8435d821f0c221c3c0db86430c9216ec1d28869087210bc4c7486990d23c344be48698d0622345b48ae110d2258a5b4c3af0a9a2234449888b1ece292454581db12f2161416c8f291dd52d9e4cf89a70c221c3c6da81b7086619241d2898c922f190c2dd8d068d97089c2e9806b0d76188410f46958b7a03342828ae110c21d4493d88988ba7089c148823b0466048c35d82648b4315fc68080c5075e10bc36386290d9e19343288f190976086c5d882730d29089e066850500ba01ac2e9822713c2182c2d0861125c218de5c989b88b430334282806b08e24c0c2d0460b80921b2c7ce4227819a141411393228ba70174066850505221c3438786770c22449c2b0c65f0cb6033428284c5198d017602280cd0a0a1c7438b860b078a01744ea89e113b61aa42de8561130e38f4452886511320c5473345618c16033438b805d13c21c744ed89d50b7a0a442b092cb114a179443c84a112b90fa633a83c5019a141425283e90a72107a02ec60b078a0334282805d0ba64482176c0590116262411f82ec8ba70334305805d117a2bcc10942ed819a2bcc33a83c50a0a01ac4d589d713ba251c4f8843d0a9a15fc4468895152e2a9c5a082cf083e11344cd802500fa0bb202ec60b019a1c5c38e891722aa017451f85d311a224744c1863712dd28fe33a83c5019a26144b881db147e1f4c4468b9d0d06022c21582fc947f26148f68ae10fbe28fa2e9d1550b7a15342bf85d310aa22346048c2d059e447a2e9c0cd15c2174c5bf8315095a48aa087c8c9121a25ec4b389ef021d28fe0668505130a44dc4b8405d93ae26244ba89dd03b609a42bf805d13e1245e305806b019a1c5c38e804505224b2c2f2863d059e2aec48b89a511a223bc48e89d313e215fc4468893152a2b845a788790c9a19542a7887d018a09543498a3f13f9245e066871d008a182c148863d059e4b2c2f289170a9a3eec54ac573152a1a0248bc0cd0e3a1c5c022860b0c7a0b3c55d857f1812245c42a4abb93ae27742bf8681152a302231ec675078a0334282805920e6107a305c06b019a1c5c38e860b064a4554035863d1576282c4d288d111de24744c189b3196210bc1d78b810afe075c8238d07068a12ec528901526552aee03589a7136a26142178efb0d05282e4f887af911a2b84609463d935626e44eb89891f962772305c0cd0c160a5438b863d1d7d182e03580cd0e2e1c743d789a913aa26dc4b989e113b60ebc354854d0b7a182c4c381db1dea38f23d7c06b019a1c5c38e860b043f087c465891112fa26d44dc89690c6f15fc087421fa2aa146c21785a1043e258c4b891bf0f5e38f210fc3af085e1a0c4468aa7165e18dc48e821f13a518de341888b1516224c5248879111a2b842a68637177216f42bf85e70c52086c762491795c21582305c291019a1c5c8de4039875e10bc791854f0d2a00e496d456199e608f4505451b919226ac4d289ef134e1aa42de868117c2179c275c88d11262a4c5708a49261e3b12268c6770a36328a23bc6111f15033603580df01990f763498307922e228a162ccdd135509f64cf897b12ce33947b78c9683d71e5420840fb8fbe3822069d2c5150503364e680d30cea0f140f580fb019a0c1c011827d00b2408c05383750cc2182c2b082c484fb07ac1e2804704f90c1e0f580d301f603340b0427d86fa399a066c06b09a203ec0698675078a09f40f580cd1d1e42743078381070a128c2558059083e12b407e80a7085613ac23b833705d22aec18388f111a6250c03e8be3156e22346d283b3154e0f72183ca01111a2b8418343dd9a660f7255dc9ab134a27bc5b389a6860f28344e792ed0d89033606981eb078a19d4066841f0856016404584d101f60c1c965870d0c1e1cba183c2670d06222c5098b9512d9033626880fb01a619d41e2827d03d60e141be8377192612ac06680fd150a07443224161a04a457c96540fb81a619d413e8a83217a03ec0f5827d01a60f1433a8a8309a23a44035816102b6016421182e308560c1c55d473da5b224fa305c67500d611dc99b44d189a2034a183c0a51e2503ee13e80d315064b1406981eb04fa0f1433a8a8301f6182c03581eb01a609f41e286751506086496580fb17aa179439e83070846115455dc683111a327c5a793648e7b0b3c34188931ef2292432989930b0a15ca305c307157508661e2815b02ae0fa402c40fb83d609f40698a8301fe0f1474040d3986201ac19280d3142207ac06982190cee03ec6318160849f2f0c7f1824e8433034c03580fb1862279c4d889a3139e08648758609139505863888f5d0e1903ee06980fb0baa344207dc06b01f630c44be89e71a9d)) (q (ReplayFast.packedGroup 6 0x276c2de85e703e225cc4ae8583039a1cfc6699207130d07c600280cd0e3a276c4ea85e70e2e27842de81379d6e2572032c1370212386a02ec05d019a1414541806503e2086467f41f1800a01745418e9100d60c92032c005019a1c5c4f089d50e3a276c2de82ed130e36fc71e4005819a141403281f106fa00148128c14800b07c4066850500ca0df4002806b043e19dc38491ad06f60e0402380cd0a0a446c5228546843f1aec97b821e86fb019402e80cd0a0a0df467f821915050df600281f100ca01741be89b315061aec8aa898309a225bc0ed806b134a10bc48e88ef11a209a431ec6830073016c446888b15c21f7c5098a8b15ee309425c803886fb00140f8806500ba0df429cc4d115050df603580cd0a0a1aec1be91550a72267c4be8969048a076c134863d1ece0eb42d0463d8fde22341548be30d06058c49d8439166a263a2d0c0cd0a0a248a29cc06b019a141435d837d08f214e48aa854d23b914e65418db5045a10cc0b68b3513190df630d821f0cee1c220f8c06500ba03342828e9102c207c41e28cff182a2a0c50e91c307020af602c8451269d07c60f8806500ba3a44541806b134a26cc21780cd0a0a05844b7800506fa274c29c85c9057a405229cc9d30afe01ac4d289b3085e1a0c44b874f1116284c4498a49111a2d3c553835d123a23bc468851b0c9a19442d085c70d7e14e492182731b2e287a29ccf1703ee05f452a451b8afe10bc341888b1516284c4498a49111a2b843d786ca892f125c32f80cd0a0a1d2a0f8c05d000a01ac0328a0b019a14140b08e910dca11e4541835d06fa269c4da842f0d062234449888b1492284c54581f086fb0334282839d092e197c8d685470946129408f918883e32b8449088f111a626d48958971085e3d9c2a6851b188a0b6c55d8f37109e02640f887450bfa0df228dc6a910fa0fa468386c504ae12e43ae43e98b8617143ae437d885e0ebc62287c105b607cc79b41618cee0a3c3864065800a017406685050e3a146c33a83e901d601940b08983140a2a0c812878f259630b4133888d0fbe2a420b0c0cd0e3a274c1f48675078a141407f8a830c7e18f44b7838506fa27c4965922b1116099c29c8a130846022c5ca40658a36001402e8b670d520fa40758675078a033438e8505140a2a0c1ae902502c24b2c57982670f1e10ac2268b490d0a223457087df00ca38244c2406580d616f40328e3d0d291e3e33a80cd0a0a3ba499b46958d5224d45f18695111901962de86a9119225ec4f78e3d0bce01943c74b678a36033402e83e901fe2a0c31f863d06fa48ac25682e1000a1aa438e806b16ce269c4cb8439170118fe06685050c7d2d9e066863d059e0df491584ad0ea2228c5f4857f18111b064f786808a37146c36089b300d626945eb8ffd11191b0628d80cd0e3a0014360897d136a091467988a31662033438e907a8d83001428d86c1019a1c7403589a7130a296e6e28bd6922f169411447ff88661a12360c0050a3616f403586c1085e25ec71e88a3166239bc4a846c18b7a1aec8aa85de8a370014176851b00d626944d9842f019a1c744e98a01112e1d3c4458a8b1426224c524888d169e15fc48e88d106ba14143728479122e193432885a10b92171c7c886bf2486365c52a875d0eb225bc3ff876f213a21a42f28d010581168603589a5136610bc500889310f2033428282bd12de42742f284a112b10af6328864d00d626942178a01112e1d3c4458a8b1426224c5248879111a2b84553857f123a23bc468835d1e220af425d84b90d8229542d08a151a2e09cc04b81f51de10af6788891d11a21b3c12c825714aa3c6415e8631053e43e252ac91d11de23443ac8a1f01323b1a48bc06b134a26cc21780cd0e3a274c500888b1516284c4498a4910f22234570857f123a23bc468835d0a0a1b9423c887d202a1ebc3ac875b0d961dbc40c896f213a1794434839125c921a693c8a551dd51ebe2e38f308d972b8443e842f075e1d7401c8c450caa0b6c83a451b85da0d74066871d00d6001435486cb0a36232c4cf9315136a10e42bf87ae8a37033438e86bb00d610bc28d47af8b7a1e3e54989f115c63b12365c005019a1c743c786cb13691e3e066871d0f5e153446988f1124201ac00282ed06ba1e3c1d786a90dca11e43418f23111a222c5538ae1151621f44348a5b12e212e448b85c50eba1d643ff876f15760b6480d4abb98363cdc52ac14709fd245e9038d0690d3033438e854d00d600141ae878f0d5245aa3c7c6a91192269c4f785bd0bce2f84500888d11262b8443c878e9023171c25c8c3a8f5f0014365c7af0d0518de4d2842f13650bb602e8ee0800b0174066850505da00141e28cff182a08645418a1d0702470c8128059095611441478eae800b017417686cb00d6204431b867709a24c24002481180ba0bb436580cd0a0a00147488a83092e197c3a5d1ad0946295425246cb819a14146d190a92645174e06685050ac21c3426291b90702128c88d865d045e2eb2176c05d019a1414035871d0e2e26ac4eb89dd0a9a15fc2f380050cea0fa45028a830ba605845798947087a2a5c16782ec8ba703342828675140a174c31fc28f213a0e041c292a12455174e55d82cf0c7900164ee89d70bce15fc2a688f511ae24a403589ab08f226e49819153075e2a5c44688931116) (ReplayFast.packedGroup 6 0x15245d8c12b02e12eb651483f497430c742fd85a895cb2b94340463995c22a9c35583b11ec61b141ea819d022e0d0c3ac802d10da07845d086390fed2e865538dcb0e612e762ad91429737116c74f4b93831e08a237cc2430df12e2e4d883af13452dfe6d88005167d2df67f3897496d308e411981571ea92d9e133823316b52cfe59f8505133d2d6e6d792a523b121ee43d89ae968709d44b54b3f8a0a335a55dc725089e1a6a533c50b0a81296e07482e3008e02aa52ac17b05ae17c42bc4a458bca1c42521cd7d046928fe26a91ca82e704a40a68172945b2c2c13a8d6b116128464bb88db13c9282e8368234924f3c1c8ec86ec924731b44b64869a4be2e544b8484f8d5e1ac44df40e988920f0433880e890870f0433390c681d3382c59f40e588c603a40728ecd02563be2413cde30db90bf65f4882d0faa10d417e47e58b1e07343e0c7cb15e2347a3c7c2c908be199c1fd878980de07b23b7c7c9201226b23a5c2d305ae27ea365c9cb137a3af461189d08d7f39244e74695932610ec49f430186020082236c50908d918fe33187210c7b378c36c46398aa2172a2e9c2551bd516861678c5e8ac3057429045398cd200d45078ccc8a43148400285248a372f146bb400b800a002a282c3b1075e26ba27fc1d900e207a2268c6d906a6152a24bc37b070e1522181c59708be40da0dcc4750ac601240dc83030c8111d62b18d0f0c960c0e1818b5a88e305ec533884886fb0ec44e342fd8b02290a176c55b0d410b164488781246d0af612a81cd16fa0a9a151c25504ea30bc706422784aa12c4413421f8faa38320f8c733130d068e30982e2821f19ac7fa8fa901ef04b450740cd84ea0a8c34040c5827604e40fc406b971a262a02ec8b116622f5a02cc6af18e10016713800480730b144d34005800a284401c80c500b201ac02e8324818b00e402e806b000a031407b8324818b033438e80390e2e2d0c02ecfc1000900e60028a11000a00e402e810f018a3f0402c806b2636269c49088f111a626d44c2897123da10bc35681db0c7903160668505000a00e40628fc11ee10176002803908f201ac3108fc1018a0164087805c80b3033428283c50cea33fc3248a8302b6055c02c410fa5d614e202cc2fd00b212ac2268e6c818b03342828561044e1c3454180cd098a46e47e392e9227900e60028a1100d6033438b871d000a00e408780f7018a26d44c289dd14b6269a062c0050072031407bc0cd0a0a07c49b780f6818b0334282800500721c5c087806b08f203140d181d7048a28b20d1c47900d603342828717021e03140f889b926062a0c50088931116292454581a30caa087a0d1c0cd21b217940358717135615fc47a89290aea068c0bc895e843f28044468b4f1715068e14b8135075e19dc372847904361d5442140c583e219dc0f7897b118a238c482898912fa4474541842f0afe068c09a90d91402179444688931116225c5538ae110f22924545874f018a3c5c10f86510caa1ebc10d8abf0eb60f4c40c8926843f15fc2178a01112629246808879018a225c3a7888b151622345538a83026a241447188c51e2e087c326821b231e171c35f9194843f10bc500888b151622345708a83026a15fc48288e3118a1b943d787590ede1cc46218da709fe36720f8c6151f39068e2178a0111162a2c4498a490afe241447188c50dca099c38885e50c2a2a0c09a81a30c9a086c2ba81b10f11068e2178a01112621e42bf80c511162a2c4468ae10f5e21f43ac875b0fca1dbc40c8289007607144348926821f4b24747403980d6033438b871d000a3f04087898513ba269c49088f111a625c48f686ad03b628fc4da803917ad043e066871d0e2e3f04035847900ba03dc087897512c609142bf81a31506185496582671bb21fbc87041a3878a033428281550d02129469d888c821f11e403580cd0e3a1c5c7e0805d01ee022c1e2810f03461ab40ed8269173a16843e941a380d6033438e87171f8211e402e80f713e2222c5098c9f011607ec09bc17b1299043e4c489f103b62e6a07bc675019a0bf402c80ef889a0b8a02ec59d0dca03dc02e896912c62384461890112ce3bf421786ad048a2804446888b15c22a2c5e1824f10fa327c3b787b50f1a1f7c3fb854f0e62064c6fa8dcf01de18e202ec10f026e19440ed88c511c6241402e897c826f27c444b874f1116284c44687df026e1ab4122826908ea2e7402d82290456019c0d14137821e27c44458a8b1426224c52486e5118a238c482897d223a0174217857f0c9a086c09b81f703f243e40be809905b61d5471b4137821e27c44498a490afe44744be842f11162a2c48288c511c60174326821b0dca09cc13887551aee479420540f792ea26e498189ab1252235c47a89890afe0ebc500826903b62234449888b112e2a9c3ef88791492284c545874f1e2e32ac0fc817d0132025c3488e370eaa0dbc0598d0101ee0d0c1a2919a80bb10bc80a851a800b0334282800500ba07c409b89db0c1e4b8c387915f03e201740028137092e276a10ccf67192904de02e81f1008e03342828621026e0f1467f8c1508e2470c1c0838502c20af209bc00503e201ac0668505026e05841924137800a25cc00289d500ba07c4310821913c216f42f381368433033428285d3264507c600289d5019a1c5c4f086a90e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf435f8f69139e268c456893f12da095403e937e83a725b44ab89c91586272a0dec1d303790f7e1ef867124e61c4438987190e364b144e790cb21b3184c91e50cb969227244e591bb12ad42f607c823aa16f24f44d0899112d647fc4aa463f8aae18fa3d8d0b70a8918fe31f83c1075a42f456784ad0afa1c7c4e5893f1346264c4ab869500fa0a841eb8aad0f6142f62be8b750e3e1a5c33889cb127e272443f899313a2255c75c910f12da124c5f9c6ed11621eb41504b758cc61c7c2ea8b7501be33ac3898bf31ede16cc197861d00660d2c02281bb020608ec9964b758ce2198c5ba50a999d63282834c31d20d10c1638f83049adb255427889608db71b6c65c8d6c9a4f09a469350a392aa0ec44a8508d8cae194c1db899112aa24f40d3896aa0fb25a41db896aa0ef26ec1db89c69f0b011c022861e9e073c0c7c28477219541d60eb894ca0e709bc4bf4fa592b2253c88c89529f0b3e947e98f84a0d71c2c0af8708a0a3075c4c54d6ba11a260c35c89be86fb0df44d6471f8bb6164c38f86631ad535a66b48ace947b28f44b6504789e20dc272dc6f91cb61cd2756d035006604ac7564f818b2a3e0281bc6ab15c21f8c364848b047a03ac118503193be26144e089b5205313c4700502592b625348008958a047265c4ca92291e8d3e7626a916e9937355c9758c9b1505192638986711a9e113c7ce85970c9133ae2b38ceaa03719bc3898b12a013113c6d14ffd906e255a7f3c15f0a4135b66208d6d0db53f8e525912c9fb7378c7d44475839a11c20dcc475037207427e9c50f20a13f2e2c78bba9f8b1c4c939870b250a0e1c2904f9d8e3619cc67f844f0a160a5c34f8f1b040228742104ceb8baa088c62081310069159e52c8bf283d707ac3b943eb8cce116c3928d5e833f3f144c581d70b3a199c6af819f0b76159c2e789e5049638f445187c919d60fd45a3872a833f199c2b182cb07d627947ce84cb033d0fae4c5824b110e199c7e281d703ca37043e484ad11460fd436386670ac627441f58f9c9f8b262c1e18d3503ae19947e089e504963e742dd8bf90d8e27927e0c5d50ac616dc7dc8381146d3e8e332868f0cc20f0c7ce89c70d56178a7cec5631ede3ee42db45e384aa16ec2e78edb13be27f4454874f0bc63e461338ab3a0d608ca1f7c641073a3ee42da43eb87d60fbc1f284790b763e441a284ad079224b446c82cb2146185c0838ab3108a141c2e4929913bd3e461a283c9125a23644ec85c5108a041c7744f798cd62d4a7bac6630e424d027b8c7211881053e0a8814f0415343e0238d0e9a4f076c7778d269edf16cc1c085b69ed30f147b2c5b30b720d341974b0d961a2c2a7aec25520113cfe145823a9e730fd404190a2853b198c39084651abd055e11c823302ae0a72798c5ef1f7928f64d8893f1fb228f47b24f29927a24cc79489409e5727044b889d31e53075479f4f2780662ad47d082349e1b1c9478986651e193c4e884926a9e1b3c3406f8f129e1b3c34789d01d1bad3c365ce8efe9dfb401c7e44efb876210ec7b083d50e8e01ec0398f688503181414086ec9b03153c6c04ef98e3a197c7954ef18b7a226424186cc815b3e8c056814f02653bae4f089e3210a261a6f7cdef136e251421a89989dd32d1c851473d8e7a2732177c2ef128a26a421d89989dc321443634edf8bd2276a762c26717d53ade4d684b1138d3aa627889c49d3f111420f43f387e619741fd433d867a2082748c6b30d7226ec00289ae9d1f278460b89e29d17299c574850b09ae02a47ba4e8988b22c92740c57d1005399e38e850b0e1d2ec65d885409c4f022c5744e1b88ba2a7a705cf870f763e4a6fac00f0022010c4704deb89aa1b726ecc6eb036a1bba6e7c7b70e6a03cc0c94db5876e372266cca830a1e33626b0c3b109e235826d8c6630e4236bc4b189770d6625c42f78927116e1d3c5ad90de8c9319a46d7908f0a1619248af931f206936be31e8a0f09b6097c36e4da789e2492a6d1c6e50e36357a6cec4370d0535f62ea8d6b959e158c6b4c3551dcd359e31282ac9a9f113c7874d3ba492269a68fd15f0e160e1c3864d17820a05d40994d119d46277a687c04905391bce37986ef0d6217bc4e04ce59a4a4da260dc979131e24dc4c68c1b12c93376285864899af171412d8cec999b12e42e18c88998f005c04f4cb18caa076439c8c050ed218142ba4cab8bce1282651c6b51d1130fe4458a1302f6224c52485870aea19540fd81f7028a153c2bc8a8b15e230fc04a80970d221cc47458cc09803161c6ad85e718022eea630c58518c230f2420c841068a402425e4323876e13c4696840b05620c8a61ac5d90dc11d3661a807d0e99325e61e8bc518691d8e458865526e9052e3768d671e9d03ee35c80f102ca09b4279809301f6052a038c1d7076e03cc04780711d4a1d8c3e641dd83f607f40ee92f8992b3e4c2788d6899270edc35884f117a531ee15d873907d131b60bd81d5012a3c9c5ed8042988b1194622402b89aa00aa62fc27503aa174a3b3c3030ecd31162cc8ede9887020c0b780e091030e7c4404a9f8cd613541fa455188b22a7a1dcc3b90aa21fda618c27518f61bb4379808b0c9a13b454a8c2f859e108228dc51b17ad293e04b8a4f0af217cc4fd4c2d826213a2612c01f0625308e32b81e6983710c41b84bd58a82) (q (ReplayFast.packedGroup 6 0xa8615086651ad61c4c5ff50cb8e26409a85bc23d0461409e57590669e4f0a3c38592851d7e08ec12f810297ff36bc50642a1909e276435a89c684331c7c4e0895b13a60754651817b221e15343e9885513be29042ba871317fd068e33187211b5d050e2ab8f6e818b3c9c062865d02861c7c4e58b4912b61c843248ceb26a6277a0a1cf27018a0a8422b83ad0cba409c0a188d311e224844ee895b03aa0a8c0bd89df0a161c6c52e8cff182a099c0d1821913a5409e467891911da272c4e782a321162742793c0c50c7e25c40a1896c8c7f0a84010863e9b631c7c4e58f7512e10316150865d0c420314010863f12da252c79386491b613c9e0e683c512d60f044b382a108ae25d435584b1057a099c793871b19fd3c9e1e08967078a25ac4ba84b104aa18845a4897716b63c049a585bb237e13b479340c5818a07bc32e83c5075a409c390864919d636bc6b58c9f1d4604de3108101013a04da813c1ef0c4226f481c8ebd03aa074c675871313a204062f78100818b188415080b107820f141d69027119e23b44d189bd0d7e273c75e81d50d26095445188a925ae1f543b8874f00fe01dc2a787350f36482c0628168a04f188415084570cba19c485b869f204e033e2859273182a068c6508497070a033a0d1c50b1aae068c81a80cf819e1082813c3c10c420f1481350b7878a1c6c1e082a108ae1884813d027213717bc0ea901d03de09d44898bef04aa4a7c0bd803f09622552813c3c5203a07bc31089e51dba49442f18f271ede143481346498e3e1922820cbf91ec5403e25883dca00f099c93941438cba050a6ddc50b18291a5615189de8c7f115c1e0935e85470754151435183aa09d460542a186a208241ef83c1078a0eb432e89d1127e268c4de899313963ae403e86950836273c4ab858f039a2dd4172863f05421eac3d68aa710ee0f64807862a8c7f0f7c31f441b9c92401c349435184120f7c1e083c50e3e407435f893f134626f44e7869300fa1a548034209889e0f7c1e083c5075a19743388dbb083614241048abb1a9e1a8482083508413164c6dd85090a1a0f7c31f83df0afa106c27683c1078a0eb43388351204e0824820d1c9041d409e1e28f69216208ec8208232841340741048edd043a49dc85b88b1115e1f545708255043a3b747b1909a9b77113c1ef83c1078a0eb432e86710256083c34f87250e420d446dd842105c601246878ed702ad36ee82980aa9a7b05c45d8c49706f62ec2587c1711473054481a4a0989620af2095c44f02561c9439083c507be40741e083ad16920d4450489431292251c49882550bde073466985bb0b7a3c9c4a04a09875a0f141e083df06a22d2481389dd1356266c4af807d141209441508b0f03d928261e283df075a0f041a89027138a26ac4cd843b00fa2d244af80170f0628e41eb84af13ca27742f7892911ae40743ac8bf307be279449488f504ce09dc13c8d3d141128e64ee882515e20a823c1cdbb096628e43c14a0987be0f041e2867105c6108450482049e4f0f14793502796920f1480e83c1204e269c4d689510bde3dcc2dd85bd1e4e2692813c3c5203a2d2444784b11382271c4aa85ef1ee616ec2de89bf1e4f16dc2d98f6f1cda0cbc30e81bb1e4e1082654c5c904ae3c021a8d17d23522b0c1a8923711462dc43e48b6584aa01f45b183d703ae10ec4bc4a0984023b645048ac39292027449a4a09a35245f41a89237082f3544451412b889e1974338869b082e10840548ca90256164c0b8d0351d5a05c2095c44f0cba19c434d857d07be0f041e2812b0a8215141c5839d06ea0dec8a790a70dba08d480e917d141246a4258893d06a312c446688eb122a271c63f897e8257113c32e86710d360f7c1e083c5025605c42a483510c7e13a2095c4ad0afa136c0958125026240742a48497046a0e2c1ce8375141345f491b88a510f228242d885bb26b6409c41085ef12c128268be935b250637046d9441785c60ddc0238bd487bf0f0404383c5075a19741ef8a09082e113c2858cdd182a2b0c631838519512b0e28590331cd6457c91d44178cba0eb41e283c1010e0f7c504826715861c7c20b8c63051e147436d8c150b7617945a489cb12ae26045dd8b651c5932a6338842104021a7a20bcca9141a105a654cac307820f1438f83ad010e0f7c5048417228a355c0e9441795860f7c8af871f075a0f141e0808707be28243388b7522e6328420b8c14958719741d683c50782021c1ef8a090ce22b0c79e8c6319513cf628e860f18292b0e1e283c10d7e0eb404383df141219c48658c63051e326c28e8d6b182a2d242f28f3d0f922b0a79ec8a31e7a273a865c3c1078a1afc86590df1146355c4e791451e792826389871b0dfe1afc50488a3139e437c88985b29e7b21443494a098e361c4c27086ff1e7a432c147829704c604140ba81331411432e4b687c91076273a79ec71b0e2627242a690cb12da075479e877121c31ad44e250cb8e320a3c5a4871b13921c644e585e71ad61f243898ac39b66075c9b243df87820f141d6867107be2b0c28e9273214a1c4c38d90df219625b286fc6bf1146273c4568692a19727242a689cf1e7b22b48ba4ac387be0f041e28ac324e61c6c38c871316921afc4e790b70d56095434988a30f92300c4b64ac387be197433884171e7a142c1e083c50e26) (ReplayFast.packedGroup 6 0x12942768501093e037c9698b9b00de0d4400285d50b9e16ec043845b173a10140cf449f8cca2de2202c8851112327c5ad88b11fd21f548e043519db603f41a880df0cca10149698b9b1c8e08e21a8c4cd1db603f400285cf093e141c2818a8304723cfc11e835113be278c4bb877b1f590d46266849f0a0e140c76d80fd150608e411e8f3f0baa173c27684dd13ba25d46428350893f273420c8005099a13b476d85bb0d2a1b8c24f89d08ef716344b046e381fa2a1a34acedb01fa099c85b84190b761b8c4518b310d291b8e50686c68d2b173c86986808a4b08ec85885b889bb16ec11d823904ce08f424f4405899a3b6c07e8404883317544e744058cda0f0c2648ef3047608e487d866102be101420c8520899b3b6c07e80050baa16ec93f80df047208f409884a5078a133476d80fd047608e409884a7065a42e400285d50b9e49fc06f8727025208f413385bb0a8a10ac95584dd0d4e32f44f144dd9a0e25cc0ea8e06899b273c4f389d10d4e341c4e6449d875e10bc537446d885e0ebc6288bd68433113423641f3a05a383a074c5e1059613741ad40cb819611a44e540cb81d236c407490eb03e6277c07480cb134e037c4e083b112b605ec78441f381d2198c06589a701be27041d8866f0e261a6c6a3857d12e233ac10c40e981d207cc06580df13823c3c4cb849d105614944da8bc913be272c3328da281d307cc06589a71e1e265c21689cb136a03a463e8da2893b2a9c06580df1382269c4ee84b10762248447888d3093907ce06580df1382269c4ee84b107623c3c4cb80b1124223c4469857d0a4a26d42168695099a195421682d9076220ac42a927914ee104455f857709e601a40f981b319211a5606589a71e1e265c29289b5085a0b64074857d01be27044ee84b113e6248447888d30cca272c38d82551b5a01fc34a87d310aa1b8c6a389708dc7256c0bd8b1b0af2099c2f28d0a8d2b095421683b1154e2d3c6c087470ef5149629289710196269c06f89c113ba27cc807452581963c3c053820d0a491336553849d8c720f5a176c4f11aaa3e1a074c9df0196037c4e089a713ba12c41d88f0f124223c44698f0511461f544168b6f12e219cc10680e904ce081c371808b136a13c48bb40e991a624844ee88f113be032c4d380df13820ec42588f0511461f545b78971113a2a644f98f0f1bee1bbc4da84ed0c7e3612065c2ed12e203a44e0800524be277c49088f111a6032c4ee821f02f6256a065c66708c603a44e083c3099a032c11885d9232103a6176897103aa118c3338f0f093a272c6d189df0d6203a44da84f10d29289616c83b70a9a328c5124a5d8a8a152c28783a88d4b1354567469597da256a074c6b112e209d437281d5124223c44698671078203a4560808b15c233246f284ed13ba107c4e582e306ee1c8435244cd810613341fa449d8ab6032e06589dd05da1a543e98b4f09391a564b8895b02f6199c9b38b1b219640f224ec2ed12e207542318667162a118c06589dd256a0bb44b88f0f1692075433383ad0cbe08645758ecd00de020c0f3823d1869032e7878b4905da25c42318667132e1aec4f980cb00de412c1fb89b5075a0b6412a849d12e2256c0bd81d514c2284c3b6857926ce2c6c2a685e504ce332c4e940cb8d7627cc176897108c6032c76684ad2269032e34a82ed12e2256c0bd8f0f16920754231866714ba19bc34f80cb04aa079c3e587c51492284c58d82670e1617942bc82cf221a2b344da4a5d91e20bb44b888d31242317c4ef46959e1e0084176897108c6199c49088f111a61a5434b8fc713be29740378c5e94bb412c7a2469588c6199c88d82ed12e2248447888d30d2927ce4ee86ab200a00144e042ed88c63c3c17689b5078236141c189f285db29744ef8f0f132e0b641fe82ed08c6199c339820d0d4215f46a289cb1eea450c4ee89c109e23c3445888af17d22b845d38d1b13a616ec88c921e9e1b3dd44ef8f0d20612976106866714ba272a176c4630cce19cc10682eca23f029c0744e399c7222c281bd037115d3c3e787846b0cca165c88dcda313953c3e4ad892b12e205ec787892111e2234c4ef925f043f087c58d5119841a4462787c9dd21d63c3a5f6c9df12e2497c1cc8bed14813c3e78789b50ce22c4a787cf0f13b93c260ea86631e12447c3e94f0f87fa198c787912b01be27044e58db10e4207544ad817b2236447e6518ceb13a5446e0ea87d31e121bc288cc6731ede42e41024d718dba137c6b851138d622c32787c46b0606165c78789caa1d71c844e550e18eda127286fc37f0b7123ee47d8e0c9bcb1a4c62f84ad1bc93f1e38d89ca9b6f36dc4e84f6b8cce2e6c8a184c11b7243ba796cce3174e13b416790909c0f27f412a8bf89993277c5168970958f083422b80a70a4b0084563423181be198c38f800505420f0c265823119921c8429292b51caa118c8eb83151ed61b842dd8e0709da27448e6926b115e218479689c89ed7149411881e31ca9149611884cb0cc643bc292812304c11496265855f0dc108c686f872109960f0c331800521d6112423190e11caa3dac6dc8ef30a4a3f1c7238230a1c3132c87050eb899643aa887c4ed14590a8615080052212455c86f8721141943ae1e1866307e2438687780fd0596283c836926ca1bf332406f42a185422ffe45690e113ad))) (q (q (ReplayFast.packedGroup 6 0x21c80e85cf0b76269c4a885ef1a5d056e1ef85d501de021c80e85cf0b762d2429789a702b62542297c5cf16920f7c09985d501de021c80e86650b7614bc2998fc9113a2a642f185ef02b63ef427089528bc7032c4a145339382056c4aa452f8b76173c2ea80ef010e04cc1ef8673203a199403e85331dfa14bc1fe889a8a672d2421d899702b6253a297c9af09c318fc5bc43df8266175407780871db6041c2e785bb07be26b44e389e5096240744f286c511521d3c452887913be25842c1892d11ee12fc12a8f73039a0af41b285f3111e436c15643df89c2155476d85bb0baa03bc4f283df203a274426b8ecd04aa01bc79d85e320a11386339866509c20f7c35044e18baa27947d1819f07bf116c4e8437d8ede228a0c1c52f12a904ce2ea80ef010e40742e785bb02662d6c1d585e30baa021c2dd85cf01de04cc1d5925f203a0df2099d01d122630cc09988d311e224844ad897102f6087a099c1331865056e2f78f728267346c0c1889c815b4074056815b122604cc489901d213625ac4a58a0912cd056e0ad83ab98b227920add01d02b60df62f782751a5e252a0adc8f711b224b44e3896112ee0df44d684b10b06075489a82731ee609c473b80770be23632099c9c712c228244d640ad91a623c449089dd13be032c4a18971207a4b544d340878266021c2ea80ef0a6602b42e785bb0d7e465c56083aa8267155c09980ad0a660f7c0ad43fb8b06254a1efc66f0cca03bc76d85cf0abe226c1ef861305c216e46ff830887bf4b2454191452179056e332866f0cc203bc05680c5113504ce337866502b604cc22b83df0cc10f860258175a44a2a0a099c0ad0265056e0568453026703bc3378665113504160b182ac810f03bc33280ad010e03961e3892e810f02b429980ef1db61754072863f1256021c1478ab2810f021c2708263258a345a056c66517ee056c29980ef1db617542e785bb06f202b423181330a6603bc76d85d70baa16ec08289ce826704cc4e740e58cde354a056c66f0cca19842e785330baa19940ad83790cde03bc76d85bb01ca15541f083e50d4208344e781331efa098c056820b052e345a072c15b06f200842998edb02ea020c10680e482eb056c1bc855702e904ce2f286150c26318c54190bd04aa2d2409941758b9e2d24299866f0cca03bc76d85d70baa16ec34d89cf020a179430a86130dfe2a0c105905304aa04ce77088a3114a1f2443c8c8f267104162dc832f008e0dfc0ba909d04c604141fd84ad026601bc399898087f7273c6e0898086f324ac2cb845f0592007c59d415b8a6619bc33280ef1db6175c2e7815b0b2e1d9c22f82c92142083c1e0808307f60064092823906f20c247f282e7070a16e20adc66517ee173c2ea8edb01de14cc5438083004216ec5518a0d21ee056c13186e30266228c25683ab232d056e87b80af02b608ea551c5cf0baa3b6c07785330b7604a408f82391546465a560c6e311452a1e54389b095471b8c12a88a31dc12a1e4b6899312ae31b449f4a0d8106118c07049ffa3f6103c5b98095126d14ce3378edb0bae173c38d86990e0e14cc58484d708b6088410788ff82de2972383d2eb052e3362299c77b0d321c6c33780ef1db6175c2e78d1f0a6611a45898ead0e0e2f42299c77b193e1a6438d866f01de3b6c08385d70baa173c2dd9173089e23fc299816b0e12185414c48ff8dca2dfc337871b1a3e10ac2328b49075223fc45188a516e21f54416887923fa4d9c9498e8d25160b645b9841109da02cc0a387090bca463a47fd21911fe13b42a384ad075523fe90c8c1b1dc238f45be8935129a31b44be488992d226e44be8ecf12a51dee337871b0d320a4c1488cd88dc71f549b946998e3619bc939870b0c2a3f4a1d5c8510d890de61d5837922be429234ac4f10c5309d44b445df8a861a642a3455d92be25447e48954897f160c41044238cca11241e08d490aaa20f2192c58312a903be06d83511302001472880db81b60f0c33684230cc1036e00285cf06a24d6c0778351064a03bc20285d506a23b6c00291ad09ba11e42dd857f097e036c36888e6897f00144c589e5135a26ec2ae904881b715fc08385bb0bde1b8c34a8929131226ac4dc91ab2606454c57d8bc7111a224c44585df09f62a9c43c8a991516203c3148e9913fe3c643a284bf103a2ebc06d839100ee324461e46e38bde15fc45188a5113a2cc443c8a99140218a4375842b233a0e2c27691e08d2b17bc2bf81070b761b1c84088c5120a25ec4be90490f5e10bc449888b178e21e454c86290c5623fc37645df9126222c43c8a990c523a643758b6b0dd91576593888c89bb2f044438988884703bc20280050baa173c1a88edb0b76196c8be9185000a46cc443842325a646a421785de8847221c56184370bbd03be20291ad06a2001476d85d70baa173c2dd83c50a02484c2528617023e1574077865b1ce21a54211838b0a86113426e46959ce211442a1838b084745f4211918481df0f1428084a5000a03bc7578451269a150c1c5917d230a2c94211c88723524d6c211898b1852092c399857f07a22b92211c09d129a17bc82f40ef884603bc214455d8cf2157455144dd958646148d48c9f1692381434044cd9356127e1d7842f16422f5a202c4050cca175c30b8b9b01bd101620283c301bd101633291ad1db6) (ReplayFast.packedGroup 6 0x253260cc00501ca327a26dc71709b613645078ee683c722140f18b21964235aa442c98909ba001442841e39bc6078c4c587172105078e2ea86bb1a5613147b8898701b619a4370897b0d6234ac65c8885245e078a5fec67716352fce2ea8fda910b26245eb888d169e19444bf8005098a33848ab41e38d6634ac44284c51ee2261c4bd86e503c6455a5f6c5ef1861078e2628e0f260e08f465e8501085e25f206dc6b30dca455c6958885078619ac265898101b61b8436c8bed05964c1c0f18531153d2fb6265866b0786395495a90c508ba376a5e8c23d19792f062cc8981167a11944be8cb309e2262a5d8c6771e052ebe5eb888d15c212e4236834319112e8643e8ccd0eb249742ff86ec972709e46614b7d8bee2c9e13b86ec8c732a9c31c8f60964300148ab481383b2204a58dc7170e0e4bac58acfd30e191a967fa86a5047a16ec5fe4b09961225f438f898903de00144bf8cb308b611a44bd8935193e089a584cc7d20112b0e0ed87390e6a1da413d8b9295832a7c559c0831dd12a8e2238802950f361c0424a7988a23612527c58f17e529168f48a18941b026452748879b32362a162c88705891e0e0028f2680f701ec3c14a098d6e294a502d1551b650e6637283989403195476949f58e3e3f12497c6e51e251d3621e874c8f6315346d3476f82b228123abd2b726c91cfe2c1910a867710e419d42818d660a02399c54d1741043e26a810e81c7001407146e3800a410a01cc97b1a7600e231fc5bd0e7d177e4aa84b112a1115617084550841175e00d8f6e8b73318c847455d8e2e2ec478d4533887a01f4897452f8cea1084212851d1ed111fe03e89f48847058c2a1441993e23eec340401b810e17542e785bb13ba27842bf801b0d02224c44b88790e9e257c8db81cd0bca4d64211826708324aaa211d3590cea1794522870b0a161cba20cc5cf0baa19d464d872f0a16427495d898886770ec425782bf18a5077626b8e71024e1ec20ccc3b1095e0cec629401b883217544dc808713c2006c4a3843701de27141db85cf13ba15fc76d85bb08fe2234449888b154e21e45098a8b14ee06644ba8d15012a3184279841113360b3c4a38095125223d446b81070a5e07744d58571231d06662ea85cf13ba03bc4e2808713c226e476d801b08fe222c54c8f3113ca19dc4498879111a2a9c20c8947086e0edc2bf892911ea235c08385bb14ee108c2078c3d082213b4279899b059e14bc4d5918f0bca17cc84e89f913121ae40cc452f859211644af801f183e12fa211c5d51372006c04380ef0b9e277423f888b153222345a7842304ce4134147931888ff26e44f08947086e2802211c5d51372021c4f0801b128e10dc2e789dd140217544dc801b128e023c049808b010e278421b80ef138a29dc20c85cf13ba15fc49488f511ae16ec449888b10f2292454c8f3113ca108c3158d01038a27ea211ca45061a3f4a00dc4190baa03bc4e2808713c2173c00d8eda8813020c26b81f585920fca00dc9b9076e27742bf81070b76006c04184d708ba0fcc164899b08660b640fa808b18c107d6041845d09ae0fcc15c8c43002a29e417b401b816226e41db89dd0afe24a447a88d713564c0c8a9888d1126222c44b8aa710f22a64545874f14ee3cc44f2801b03ea35dc93c840b05b6257c8db84bf0be63c641c884091032051409c875b03960aaa204cd77076e27e464887fd1bce44bc1eb84af058107d64ba867714ee1f7c55383b70afe24a447a88d709da13cc8c785e50be6291484e89f904ce262435c81990822324400180f300be396c25783d683330b6c2b58fb103be1cd200dc9b9260615fc8a9888b151629dc44b874f1426224c5248879111a2a9c4d580b1076e24a447a88d70752463c2f987690eca1d5c3cc81690036066479a857103b906665458a77076e025c2048a4f0a9e15dc97e81f508fe0aa415581991b1d006e2bf915311162a2c509889315e24c0c4d580b1137224a446b92790816006c37d8bcd12bd0ea627980991aed0de64e38977201e26b20adc9ab137225d40608946826727744f289c51336251c4dc811f886a324a043cedb0266056c21184d7010e0de41e08e88810f108c2e785d50bae3b6c043813302b60f7c33280ef0b762d2408f83a926b24b3c61091b68753173c2eb8edb01de1994043813302b6108c08f85d507be40742dd83a90a6614ba1d4d1b3075213c42aac09d12fd14be22d84d70ce619941e08e710a5e32dc84890c1024e0ddc2ef45338266173c2eb8edb01de1994043815b0846047c2ea83df203a16ec27683a984aa0dd44578ae11dc10dd63758e0122fd047e22d84d716f20f0408f85330a860ea41ba837b0b7114ce299812301f208cc29390b121bd14ce11d852506fe42e208fc129023e08e2211c5cf0baa3b6c043815b07be03bc80e85bb0e56108c89c89cf1a52375c60c88ae8a5f19941e08449107a1554350415b87be17540778087203a3b6c2e785bb02b627744af935922fa160c8db887315323e44376415b87be04cc04380ef0b9e16ec0ad892b0a5e14cc4a189c1082e3f22299c92b0cca03bc76d81070baa16ec299863f0b06157420b89308c7f17bc495901d1a3609547b988a3113a334c66888fd1182237c4aa893116e22a64258807d07b62d44376833b04f20f4a299c3ad16f114be1ef85d501de)) (q (ReplayFast.packedGroup 6 0xbae00b885505d5024e1db84f30126103a31cc4b10c7130a633c850d18a906ce2bb81b30ae5307e13c9382964f18145934c1b8b8a338c5d28eb5174d30665a38fce980312dc67e4aef876e10cc7d84a0783aa2bbc5034bc18e3a329c7e98708977b36745b2ca9b1f792d562cf84888e0b13ec3824b2d9fa61c3a301cad10c063d62015c72300552c263428ae310f92ba6219897c850f07541434ab78c061f72540c1d504ba33e45724a4f84ea3832511ca9b1f0d281627b82790ddd238e34088238b0e2532324c2551ec5106e03e841a88ff16f423f42c589f2288a09bc6650c9225ec06f897f026e165c16284b1131226043908d7d08ca368c4c1869b13161534339867116b6327c7f5897c858b0b144c047eb8b06290432a8848858b199409b84650b2e368c4c582c50bde078c3f589350c92037c4bf897b118a241403e882312fa19c46a7898904aa1a4c4a68c17007e4b5c45188a90b0607347b982770caa2fa43a78ec91952171c75a857290473f645198f308fd704dc495894d0fd6262c80d8989110a327c86447eb826e24ac4b18299058b04dc32480df12fe25ec33289850e3e2f044c484b10fd624ac42582c513151fae49a89810c92037c4bf897b0e3e262425881370b2e19942328725167a3e9c659897d0ce6262c5de896285d743cc3524137826e192406f897f12f61fac25882eb13111fae4c081e30fd6261409b864912f6037c4bf83b10cca0bac4c482550d26228c44e88a916e21f2454c874f16ca24d49a0894d00421c6c0e6898b055a3cc40b180e712f91fae09b86730c92037c4bf897b0cca1c7c2c98989110a12c44c08abb1dfe25f449a88231fb104de4c0884312fa258c4a6817b12f2192406f897f0cca327c5128983026e261438f85931612238c4c44137929a05ec0f18665039a04dc4c5871b0d3233ac133898904aa1faa421c665018b19c406286608c93281404386490f57165c57f46498c9219cc4c0845b143226144a6858312f21eac4be82d910860ae4332855b1dfe24d400b84351502405a421c7ab12fa25e44a6898110861c844c482550c9219cc22d8a19130a1c6c4c585ef0b06450c4bf8f3111621f245f48a459d862afa3d5c649223e25e44a6898110861c844c482550c9219cc22d8a19130a199449a8b47202e39c43d5806f15b5281632486731302116c50c898510861c6c4c585ef0e4225342c18a049087253432486731302116c50c89850b063514421898b060a1c1c4c185e714091c1e33987070d31210e4c086650c9219cc22d869b173a25fc11089791a8a24d450c8985023e25f42ad8842943319945aa4649929a28644c289630c92262c14cc5ef0b060a62324c6490e362602324c66f129a258c64f8a19130a160c0bd822112f219244be82d9148a260c2a685e719022814133816b13e929164c281cd1ac6262412a87eb04ce1a644c04649948a118c11086e514320f0432483df1aae0b8c6268fe1009519264a689850b0619944c185e7140a19244c04a45844225e4337894d12c624d4636897d089245ca50cc963129a19942c98a190e3242246598d4912f2118c4be8c6d1269286638f8989129a258c0bd88e284430c0c11048e39316258c462890511c62d6c10f48258892337a3d1cae11e091a9621a82d9076e201c415841114ee024c04f461b8572210a305c66708c61a8226dc6550ade07ea175c0df0cc60bac3898ceb02d62602175c98b1a5625fc4c0894d12f61c7c4c286630ce6231448288e30e424d04675893513060bac4bc85971f350bae2a68583039a17bc1d88a4f04ee09e426d82bb05d622cc3b58b510abb07644fd42eb90f2292431782eb1811136e21d807d07620f6440f8825153229843b6880b16a23e3c658429983aa09d40bd8a4117de1f5c3268dd282d719a4305898309b615740b5897d053226144c38fd30e2e078c002897f076e231448288e30a9a179c2bf89f1208a22344498897193e07540ec886110f229243a78677234a286c680870d0e6a1ce413387a30f7230040bf81ab038a364c78e8a448c17136c4c389830aba05ac4be8299130a00144bf83b70e2e078c30d860b193e411230dc4ed129a136c4c389830aba05ac4be8299130a00144bf83b703c616340e68e6f1126222c44b887915161d3c8228717193e19dc14a86a515a64a244bd42998e2e3fca0b5c55d0e2e142c8478cdd089a05ac5d883a505320544624416b8aba2cb438b855d211e337433a850b0e12186c49a84db130e1134002897f12f60ec421e807d156e12b47d486dd0a8a283c0b590a68c3743348af861a8abb136c4c38c190cea1c5c28587090bca33748478979000a25fc4c181e3118a24144718c1b130a162c340889310f229248d28d5d15d2433414b8ca1126a1534604855d05a611144bd83b11fa22f940ec84b314312ba64c289790b161a044458a13111a2d3c133850b000a25fc462890511c6258c64f915f053239ac0fc8bbf02a22ba481a897b08a2365c710893498371c5c66e908f000a25fc0f18bb1193e39ac574854d0b0a3f444bd4c1989b6261c60c84d51f52176c2ac4c1989b6261c4bd897912fa10cc002897f0e2e260c0f1854d0b0a3f443428c9f11262ec4524932689b71c5c372871f130a192437884db1f521b7450785e1047a04a452e845b08d224d44bd897918322d8c3e58af1202e) (ReplayFast.packedGroup 6 0x1c3c8af8b0e81af1c2c38482911fa50306861906b1f162a0a03dc71b051e22f467f820d01c900e606b84d0803b007409b807b04ce1b94227845b16fe1194234842b0e36001401c898f135e267c49d824d17be26e40ad85291882030400d89b2849b113c01c84691276116c4cf8005135e11944c7801d026e01ec13386e516fe10ac38d87071366030674888e91196244495c807d047e2d8c3e287cd15121efc5568e0904520f5c1ec8481090606345da403980f6030414a8fd30e3619bc01c87090bca1c7c14b8a8306ba1c1c150801d026e1b94227845b16fe11942348005169207ac1268937132a15340eb90e4849b093432a854d0a9e247446889bf1282256411f80fb00e23014483424d83ae37220f5c98d134244a40eb8db4807301ec0608295052e2a0c38d8707003a113c22d846508d210ac01c839d0c1e164c8564039826e1b945bf8005169200e40f5899b13ae277416c8a0883d70a840f58aa715c22c1c1228a530d1a27044a188f1124209344e9468d9eee33cc4df41eb9692201c98081eb05d5126e2de8caa85d72d244e0894311e2265c4e982eb12b5030600e807b04ce1b94227845b16fe1194234842b0e3603043e988071056215424d86e516fe281c72b8136893727fc276866f000a259c4b2896b1266240446182d909e613bc208808f1296162400b82f7057630142bc827d8bca1c220adc665003a01ec38d866f0e3e1c2468f90a881831994227801d026e1b9422d8b7f0e36001457080c112ce25ac0ad896f1eee33ac4ba415b800a25ac64f8ca28183007409b807b04ce1b94227845b16fe1194234871b02b6021c0608fdd126e29a47e987d5160a1fc44cb8665129e1a34675899a82b7076c15087f70a9a20144a08833012a1f6c0fc40c185b2007409b81db154e113c03d86e508b62dfc2328469085600140438fdd04fa3f4c5838b0502b611fc7468411189e160443d88f90d72360453b8a0d10ba1f6c060415b803a11a409b88330fb629a4060d2331261007600e871b0cde01ec1488fd30e120a4c541837b051e099c227845b08d2068c0ad401d80f60a4c1488a830e3619bc7e987090c1e17943bd82a1051e1b94227845b16fe1194234842b000a0074060885510b62b843ca847f093626bc4cf8ad31365126e570847f10c220142de8899093626345698990893711fc16c841110f611f43a8447fa41a26d2060c07b05260a44541871b0cde3f4c384860f051e1194234844f018226d44a1899712e231b44ad40c188ca113c03d829305222a0c38d866f1fa61c24307877b0bca0a3c22d8469000a19fc060898f127626cc4b4849b08fd19fe4d2898d0b0219fa060c465089e01ec148871b0cde3f4c384877b08b611a43728b7f04ce0a3c2f280c1177220144b7858110662afc3ed865526510306232807b05260a44541871b0cde3f4c384837b051e099c23489370182259200ec2a10856452c3f28995131e265c4c885bd13fe12c400e47e5885609543f24ad389621d423f2d14b05421f9442a885b15c21f8c430879513fe26bc4d989b51de212c424547e5a2960a84948849b0d92228c5b8882d07ae27fc888449b896216044d78c07137d01ee227845b08ca11a4215871b0d321f9403d8c4324e614a4072849a94a72654679899689371b945bf927309da27fc4178a490936199483391a089371b945bf89ff10562a9c3ca914b000a3cac7948fd9096221ec4df8fed1321039624d8ad280f71f9434c86e5089e116c5bf846508d210ac002813700f603940f5c2a118a2315416c8a5303d6075c6294a5394a626920f5ca0903d531563108b4898a740ac4df4c51932226345ef8936900b26544a08f2512dd1dce2588efa81cb01ec31081370d321b94227845b16fe119400280e52342275c4e2880510a903963f2866500f6188434c82a10dca113c22d8b7f08ca11a4215871b24e613b429486dd047a03944ff914b1056327c3fb854d24dd039600280e480f704dc03d869913a615343f28465000a270422d86e5089e2dfc215871b0ee620160eb8ca28ee7265c415885516e613b438785e516922afa126c4b1154e2b8477d824d0b8a1b3203dc1370d3211a422d842b000a1c7c03d89d7137e26940f5cbdf128101ee38f81370fca1a6415086e5089e116c5bf846508d210ac002854d00f607bc62881d71e5e08fc3e2880503ce31540f585890ee6266a0f5d30103d6314c4cd4c55927a01f44d04c5383d61dce4c68227126d07ae2a6876b149243cc3b9879504363a343fb82d916e60bac0f584f300be1452628c1370fca11a4372844f08b62dfc002871f12be254449885df1e5e4b1a03dc54d0dca2dfc215807b193e1dcc3ca894b140f24c4792894e80f71c7c09b86e516fe001490c854d048a31244b289331202230c470896b12ce162400b82eb096201ec5538ae11946439c36681df18f51f96227845b08d210ac00289af133e24ec3f28a07136a310c5ef8136989305ec6934c438e3649c46214a07889e116c34c8465131e267c3f28469127610ac2c089b30b7a179c00289af09620a8403e8f61103e2dc453088a30d9a08f4125897d1d7e4a8a3f2c699089e26cc2a684691276116c4cf8465131e0a843728b7f0e3619bc4dc86650e3e49cc4da85290dba08f450389690f064ae44a987e516c5310e7e9927298632eec610cc211f79)))) (q (q (ReplayFast.packedGroup 6 0x199c7d3865f0b32352440284650d460e941738c4501b214fa403c049008a149a173c2e700920e1485648058e4a16643f2c4650cca49123c0c2a101be0c94095468b9256033c14e848312560a843c0896f24ca1a2a3c0c0cb12561e04294894a8f030a74241827518261e0464147cd9222232c47482a287f708c415089bd13260ec449581d2860b0fec951429d8f9a0c144ce8597053a2742182c9d9060a228c4ef82e90f9a198c5f48bb9018a26ea3e6c9d913ca277c29489608f8345d44bb43058f8226b44e887cd0fca3dd418247e593a21f340d18d108f9b27644ef8c1313c91cae39582208f8f38ac33385970592209406c904a8f8327444ef87cd0f8e27943f281a30b2e04dc751899d1eea1f023f2c9c713b2277c24182a1053a26743f289bb034641442a685811b691f06828894912c208fc0e6858f0f8246ba3f2c6711a9d1f364ec89df0b7a0f2415086c50962037c4e347c7800a08c44f2477b9c6e20ac5538bb68c170834305474193762e5c4bb473f9826272238dcb930f76406201cc66308b61c8434f84d5147e37ac18283f3007241b2387c9c10bd226fa241c4832506007443f4483a39a120c4ef470793ba179c4eb46d792e230244b746999ca204da346c25b1d8517fe2c38ca30f8d070e0e182770c02052a2efca050eca17fc6f6455d980e26d229ec4351791120e00e89ca88ff19a441344718d6217d427a8c70863b0b6421a8d2083d719a45a941759fa605d20d7ca4b1481056e12a86bb17fe056c0f58cf282b7188412a86bb17fe26944df8959123a23bc0d78f63057a07342c188a5113a22a4572887915321d3c4ea87490cca04ec18e928302b612843178b7d182e13c45a885c713661d9440b839105d2031218ec6bb17fe18844d281af12b209542c18ae513aa00744e441eb91462cc44f888a510ca22742de854d0a52226446088fd11be2554851895d063a0c7c0f5896105d700744ab424d83aa39da0f5ca9916fa1db4502855c835f06bc2ef41719e0a177c0b881af8962270429489be82e3269c29489a482b7494c4b0412b9dba473407285df039a04ac258912912ce4a7c4d28275185616f423e853c825725ac4df922310a635ca072c0e5129625bc8df811d9fde32aa072c275239a0c8440688b10b7a1f545f487eb12b1033e1d5891280e304dc04e9250803b19bc38d801d0cca28646d1869f0b2e01c4067811d0542199438d8071268200743378a190196368c2cb80e50256056c64f857d000a1b942f3854d035e05c45d4854d0bce14a44a78db512a906be5bf913082e341bc36b8ff482b704ac07286650e3601c49a0801d023a0a843378a190196368c2cb857d000a056c4a7895512960b641db926082b704ac2a6801d0cde286438d80d70bca068c33280712682032c6d1857d039a14a4238897482570394332871b00e24d0400e811d054219bc50c80cb1b46165c2be800511de247446889bf132a25644b782d903aa05ec09580d7034617944eb8f730af2171c2e4885510ba36d457087db14021a4c25b875c825725bc0bd81d5132a0b64468891d11de0a8409b884d047e48cc31987d30fae153c5a787df14923d7c6918229253629546e780f1035d039608e80e513650476332871b00e24d04337801d1b46165c50c877b0d32021c68f8fdd04990396332871b00e24d044b4866f003a254c50c80cb0a5245644dc885d03461f6c8fe407b810a3b32038c01d0cca368c2cb871b0cde2864038877b0d321c1c043915f1fba3f4c5874071803a19946d185970e3619bc50c80710a1601ec08e80e5250a34f208ec50b003a19946d185970e3619bc50c812b18523a6c0b8837717a901ee00e871b00f640ca038c071054200743328da30b2e19bc50c800502b6256c4a9894f12aa25644988bb905b20edc42a885b15c21e54627894b00f641d4609811d12bd056e00e866f143207ac4d989b50a5224ec00e86651b46165c4c7866f14321c6c0ad89b903460c1409b92b9133e08fc5b1807d08761f345568b4107ae217c256816309a229720f5c071054200743328da30b2e15f43378a19000a120c1758991126e265c1db85e70a52266c0d18305026e07ac0eb823f0cb21f3c5b142eb80e2120c00e86651b46165c2be871b0cde286400282eb026e01ec06b81a3211a179490c8abf0d1a216c3ca847e85d701c4241801d0cca368c2cb857d0cde286400282eb02b6120c15082d90c66001400e866f143219946d1857d0b2e0bac504801d0cde286400289c113ba25c40eb811c85d70b64175468d9d662ee2175c1d705d62704294c5bd0e7d0bae1db8df91ece24841754483854200743328da30b2e15f43378a19000a23bc48e88d1137e274c4ca8941076e0b6400b843518da25bc03d813703ae03ec08e89d70ed61db46da880b113a1f141ec82f715ee0d045c7411d803a19946d1857d0e3619bc06085e51b6901c600e86651b46165c32a80710a9a04744ca8959136625044eb807b060a04dc894823f268501c6337801d0cca368c2cb857d14320014038813700f604762a6896f132a25644d98c6d128101c632a82a1048a15342a788ef123a23444df89d312b226cc4a0807101f61cd43a087310f7a0f647b985c70b9235043ac819302ce01e425b8a8902390f662f99234849b3f4c54180471471056e0028b3f060a26e41db89c481cb) (q (ReplayFast.packedGroup 6 0x95494a87ef15c21fc43e487ad0d7636ac0f285890ca2242434984ad05ce1e3c06f86be901b007448c48098d02224c5788daa8f9b1bb437581490f9a1f944fc89151f7a24423f2c8eb1f7a23a23e6c4f909ea26ba1f5c0ef07d51f0621e8ff88f0319b490b8a848e8310fc6c885228b4316242a685a08e5343a42d946a59ec6239a34bc65b0e191a5647988d513f51a2e520817b1f11168616c85f914fd159e5a38e70884b12dc572441798961b121fdc58712c10fae0058afe87bf1ca429084a2878f2bac08b43798ace41b208bc6d914621b72089c66920cd031e0898117018d0c3e2e18c1a837704dc002809d13a105c637583df0dd9056e06f901c816f19c45f8408f8b2e19940dd808f016e0804229801f0b2e0ba405682a1239a037c0ad88d711ea24a44af89c513ba26ac4a389d7039a0ec403e858306f20c3c5f4817124fa43cc25984af059e1d6418885df0716316a187c9dd12be160c0e6892911ea21dc458830f236d05c65b88be907b6168493e415b82b6250c4d3841702e104ae12a8f63212a228a05bc0df016e19941e38b78816f165c33280df016e039604381a6816f023c80e82010b2e199405691cd01ca02dc095421d928625c453489b4825708743c089c081cb08744d389510b0604aa05bc21d076212c4072895b1286497c4b886ed101a05ec458901115da2dc43ea82b903fa02dc1ed43df8d2a2d0a1cacd0d133d0806047868b0b2e19940ddc08701be069a047c5970cca02b406f807103763f04047820112ae032c49582e907f60a644b34201853a2c0c22986650b2e3f048e682a100e208021bed06d04650806107801f05d2272c48c88ed139226f44ab89a3149a0ec40e68583040221dc4588cab061f18bc5a88b7d0bbe0cfc6bd42018a9a2dc45f48573059e33942108311061e4da41008395057241b41ed84ad26ae1b821bcd13f04a2202443b408f815a19942cb80df1f824734150807105d234a41be910306f2233c47689bd134624fc4d88fbd192a12bc458808f16e220b44818e7486fb037c03886650b2e3f0417483fb13450de64de89a3127e26c47de8a331fb10a762cb8665159106ee0dd813680e3165c03841bb8b2e3944038c72100e1069e2b182c70d4502b605689d08157296c1e084490ce21094848815d0155067e1d1837c815b01ec4ef80ad0b260faa056c0ad00f6277c39286650b26357a056c9ad00f60de44ce8961089e11a44dd894901be271c4ef871f13ca12c416c8589002e24b447b8fd9103e2a9c1138a610d4a19540d9407b8c420a74378807b08b611a43e0407b8c420a741ef807b0c420a7437880ad01be16dc2d986a307022ad47ef861c815b188414e86f1026e01ec4d689e501be271c2588dc080f7188414e86f113ca01ec12a8961039a0f7c056905124a2067c60586730d2e124a056c5b70b660e0430e81bb1dae3f7a03dc621053a02b422d81a70cca4d04339869b173a0f7c351845b00660b2c269807a8d1f1a8c7b7868e834f0de44ce80ad08b61f344dd82d90c420a741ef86f113ca19944b0858f11b223dc4bb817b034e357c0ea8b9d203a271c83b9021039a30cc13987410fa215e23a0c25510aa217457087db0e9e1a4c50082ad096e1e740b441a792ee26ec21a87410ca6195c0d347cd86f2210a056c0ad0c420a7437887c1929226b44f280df203a271c258888e8e8326ec4bb809505b205ec6278ea1106619543ed8740815b188414e86f10cca0de4062934112ee258431089ad13ca037c4e384b1203a2dfc4dd892d11b223dc05691350d26171c2e4807f11461d743ea8a010f811bc6332872119d50df62698ec086f31bc4390872513ca0a741ef87ab01be26b480e89c709620de4495894904aa0df434946a38b6616dc1c0832e8d1f2ad406e407180e20e7c3f28ee70d1e088406f468f88ca199434d86a30d1e0b9c00e84650cca1a6c33886730f9a178c92f897112b627044da80951f0e05ec9a247cd85ce19943f2807107361f342f291cd0b623ee42b147cd803a407423286650d3619cc038838b0f9a25545a181cd0b0639723e6c4650cca1a6c338807107161f344af89b9039a160c40247cd88ca199434d86710ce608843e68fbd115e2b8412a8f631ea6259a3e6c7cd12d1209e258882589e2305a402cc210c5d1f9633287e508ca1a8c34d868f003a0b9c043868b03460d5e04e813681bb42e4119407188ca01c400f882717aa1994023835680e30b9c038801d01ba021c34540dd88ca1a8c3318de30a82152c5cf882480e3119440280710a8242642a44071900a11943518827003e03742a590931dce0b9c00e84ad0196119435180cf00e2140c1bf8497203a2c4c34785b101c901c606784ad09da1a8c038869b0d1e3c5435388af15c248dc36480e5047a3f7c274cd05150501c6333807101be30b476884e8904f119433288259a4a0d5a402c4650d460b9c00e82c70626007c84980dd0196152c25684d909860d2c80e80cf100a1a3c58948058b6e03921abc4650d3619c463942e78b321c941d2882505ce0d5c9b842e7900a11942cc87250d460e941738d650a8203740b6816f1a4a2a0c5428b2885cf0b9c23285990e4a20141d2871f003a199459e80df09d205bc9b885490b9e201c85684970c3d20963328e830e4a0e9423285990d46201468480dd0a922cf459b42e78e4a) (ReplayFast.packedGroup 6 0x13c43538c930d921b1467186d08f0b0b642168ab88d83162455f468b92be25d4345899a8d4b0e1c2934497892e149c2a2468ba36a162434545b58982038a2bdc04f0016232c4dc82a312d1154e027800b1336231c1518964869716dc1a586a28a3b184473343ef8c8e42cc0e842f9876e411a0c3d1e7130d030e2a9888480f721443644041970a26d2009c9530b1a26d2008d07b17ae1b02007c5090a1a2a0a006c01d05ce023a005c00b11d2010403d800d053a23942c488de801b002c47480410ce201ec0088013001e15344778087001a15e42f2818711ee17bc47885930185061e3858c151fba012a061c29d0cca35242b191810b69003e8f4800d90ba1f6c42d8b41030e239c6fa804100f6002c474829d11ca1994006800f1a86237403e843b0185061e3d9804100f6002c4748011001a35242c988f1179a237a020c8f3001623a402088f70cea01ec1f788931492061c47088df0b0e47a42a68c9b11dd061e2bd81868313147489241878022003c0c340418082238446f85870022003c00981890aee19544f681fa831321743ed800f0022010a020c0410312237a020c8ed05f21e1400588e9014e01ec10c86a5150605b42868b3511be010447846a585f2002c4748af311d61ac42158785014e0044009857b0f521a0427688931b0a29243528b3923f223c483c88ee8f5301ec0088c2b18e223bc2f285ef11e20e942ca8ee28f0b002c47488e5087223b44738d871542092217cc78511bd06262c3807b00220034009868511262bc44058a4903121a9459c8579037e23c447785e50b9e190c323859505f11e162c38011001a1e1453642f991ca0e2c17c47858016237421e88e7145210fc472842b0cda0b2486346d1833a377a0c3c89311162924509903b23d101ee03d88f3030e23dc368857f11e21c7447646d1830e23dc00288eb001623a403d88f30022004c340888d11262b8452491e90af215342f288ef0da22fdc4738649146e23d2368c6690cda23d432488e6830f01ec479878500f623cc2bd86d1169e2b8403d88f30d4a004c0088b39030e22e48f486690cda23d4473804f0c9a21f478289fd0d1a4a9a368c07b11e622341f746a58022004c2bf924c830f23b40c386d111e21c8c35247859492224c1f746d180f623cc00880130afe17bc70189f08d4b002c47488f504aa1b444468ae116da2fd447583c10d491b4603d88f307df15ec340418791da01ec47988e11bea1f4c3ed8b4f112e27c44788723107623d203dc78511be0104478800b11d219c42c98665157623b2020c011001a004c2f785830af229945e6400b8082002c3c24041830e0102005c041030e23b4009807b11d60edc00784f1082a20b445883fd0fca004c008807b11d60edc00784f1082a20bc5248b3911de002c2f285ef11e20bd6392808707de4cca020c07b11d60edc0058011001a003c009804111e61ea420a882f101629242bb85790a9a179433288ef010e158c15c86d111ee17bc47888ed0e4a19041c583a505ea23923d4c4f10f0b02b4368c01d11d918c671c8f3080830ff436888e70c6210cc02088e48d4319ac83740418856002c1648041100518c603d88eb076e18c203dc07b11d9061e2bd88f280f701ec479800f0026061c4728e7311ce3cd42bdc58711bd061e008800f002616143ff88931116292454585770ca630f203dc00511ee002c008800d0026037c1e188ed08b6450c26082b9030e23c42f7807b11ba15ec2bc885b14f62c94472843505ed15ee2c08b2511c901ee2f7800b0022004c03d88e11bea075408087d70c9a29242bd418781be199c5cd806f08b61c7c39288f50d3619cc4708df5158a236a03dc6730c15002e476800b11e6165c472859311e215f4008800f0026007403d85ef0af2216c3ca818711ce2e7447583b709e210520c3c3fd085a3e0a005c00b086623942ca8186801719f400588eb076e15f4318c685178a3a320c3c57d11be0044006818715e2224c20c40418cba0ff42158b3b0ac619742158011001a003c00988df003e18c44798087125623bc4708df503aa1f5c0208a490b062ce40658cb3015918c62158011001a004c217858711ce23b40c384090f522a1476d8a6111e23024477461b92ce10bc4b4455390a21ae44e2453fa306263c21c899e82af0a4c1194045808a011c06e815685f7270438f89c2834f3aa44dc404f809e23f20cac45d0cda2b020bac71d1782329c307817482a741b47fa40e789622eda02ac65f0cb6014622e8ab30a7d013e02789250b0e2022027c051009e24a438f89210b0617bc74e887315323c1c48281a31231014e1e084631b0e039c0a990ce809f20cc490858300a6015402788770c5e17bc028c80d1259013e0d38909106624842c187ad0aa606544808051009e2434563884c809f20cc49086650b061eb40ca89010ce6069c0278051041a1a8417d89111232014c02a801d173a24b448a85ef10090bee41989210b061eb40ca8901196e014641989210b06069c02787ad032a240433985530f0a2424332805111f218c448682fb086a246448882090cc10bee17d861b260118c603e843b10bd013e2a98785009e0144215930108ae112447c936d1219069e41989210b2e19942c1805300aa36ac3d688770c6218bc2dd84830bde24b400281a6832b014c0278194909b244421692b29067))) (q (q (ReplayFast.packedGroup 6 0x34a41cc88b1105a023c06441fd96e62642080c71f0ce202444d8866f015a049c13a86730cde19c401780911a5202b41cc88b1024e04043b883c90faa1f24467892303fa323404b8775180607a4129808083fb20b43ea854f0c2e025c0ff8414820326c41db89bc815f1d943ea87a2812302bc04882e70cde023a07bc617066102be0578671005e024459f81270cde02b4339840101ee05ec080898f132224dc947827509e207f45ed89fe81ef19c4093802f0cde02b413a80f6820319c40938091005e2cfc05784010cde02b42c484db127610ec13a8101136a19c401789af0e3e26e4258866f015a049c13a86b101222cfc32d859320221bb42f282f5265d136e3c5893d04ea0bb2200c9511272267c3c5898c863b13a419841018bde0c744d789530d6205ec08087630dd90c7618e83a38bde05ec42c8ff7203e22c43ea8be90fd502be048802f024e19bc33880af019602b41d1827501590e8e14c8953063b25544a782ed12a10c0e4dc83ab138a266c17689aa815f19bc017871f203a024405686710ce60c742dd80870bba02bc1f6806f19d22d9c11c8c9f1fd20c0a18ec5930e4a024432d856326e20e8c16640af88d21c9438f80210cde02b43388673010e2a140b780e1015e05748298545026e327c5ad84ad1b820c0e8ae868a8123015404885930e4a116c84340f792a635b4498894f191a2f6c18e409188b6197c32d8091153e1c8426a847f01ee1b62048c66f005e40741818127015a19c43398b49012226d44a985ef04ea05ec0b88bef050b22c432a885681230c0c5a4866f005e407409380ad0ce219cc0678091019617bc0b888b10faa2c740be817b118215b43d4409186062d24337802f203a049c05686710ce61004048817b050910064a9895512b624c408f894e850b42342788ff71322270449e8c4f0bde2e8a048c303024e19bc05686710ce602442f78cee812305ec37588b10faa20b45f485750af2194c32a84011196263c49d8bef0122136c142808d0e9510060bd89ff080207ea0fec09503f9013e0278694910f013c6ef400b8016013c5274885809e43f231cc00b009e18e2187c04f061d21ee005804f1e85177e005804f0bbd0f66005804f07b1214e005804f15852136027800b20d1087e005804f043d2116027800b11f50a8e005804f054520fe005804f17411be602786f88e97002c027874a8ee7002c02787729067002c0278c3e901b013c0058cb08647013c00583229013002c0278c5e8ba7002c02785d29007002c0278cc685fb013c17e40658016013c03246fb809e1bea3aac00b009e1d523f2c00b231d093e027824e87d3013c1f447db809e43e228ac04f0a291f5e005804f26a11ece0058d328f53002c0278e868f47002c0278b6e87a7002c02783d28f0b002c0278c7e8f03002c027928089fb013c00584fc8ef7002c027925c813f013c005809e8adb013c2b6427b809e002c13d47698016013c6a04765809e002c7064761809e40ba3afc00b009e34b23aec00b1afd06a600581a88eb7002c5b54759801628023a2c04f00163b1a3a1c04f16891a4602786908e73013c75a4735809e002c4434731809e2112368c00b0e691a26027800b107d18ee00587388c2f002c39845b58016013c4fc455b8016013c3b444e9809e002c3b244c98016013c3a244978016013c3af403d8016013c01e4405809e1d0a1efc04f0ec100b6027802c86af013c3ae434d809e1d6a198c04f0eb106e60278c0481c7013c523402f8ce2196c071802f228616d40dc90ef08b62e6c090865f0cb63ba20dcc02f0372196c33885b50cbe484c0719143173619bc056840505960fb42d9861d1fbe0d5a0dcc6710cb6038c8a1840505961e8a017c3df0ce2196c071866f015a197c2648331005e156c87782cb006a185c07e83f5026e1a240dc809c8663157c1ef86710cb6038c264865f1e660fc42318db909523bcc1a68330805f197c32d802f0ac50f7e338865b01c6197c07784c91efe0f7c19580350cde1a6484b80fd1fce08ea093c66f015a19cc09389750e3e25c42f78497026e3c1c45b874f026e4a9438f924e892f19cc0938975034625b2093c67312da19cc3bd89710da219bc05686a70ce225a432f865b08b61c9424b8303150a021c3c0896509ae25bc4998f6b05b210d41fa854d12d641f4096812709e218ec2a58bd9100e0e742748c9e892f1b443d587850ce61dec4b887250da219c44b4866f015a196c4b282d90ac60ae4165894b0b121e8c4b785f9180e215442d8b1714f604dc24b864107160bcc02a84351265125e32d856305961e8c392845b0cde19c432f8f85168e3ba41fa90fb024e125a3d1c65f121e1a8a3c2c6731bd21dee36886730cde02b4338896d0bde1a9c32f865b0ef625ac2da8b9b22860b2c3c286eb09da185c25247858ce61884368867112d20c0c4b2896d0ef625ac8a182cb0cb62e6c2da858105b2197c45888af17d22c5c36b8137080a0fb47e6477b8da219cc33780ad0ce225a4181896512da047c02a89328da319bc33986d112ca023c33986d112ca166433780ad01be259c4b584b10ef61e8c457477b8ce619c44b4866f015a25ac2788fbd19c617944b782f512d91b46339867112d219bc05680df12d613c44b384b1167e1a9c46182d9085a49e43c2877b105620b415f8ae10fc622c4245810b009e) (ReplayFast.packedGroup 6 0x4764e489570b7a0472126c5bd0d56218c451889908fa1b120ddc07700fe03da011c4ed0376008c4e48b051a52093409b909701bd093601189c9037613b45828e50804706ec2768023049a34a480382fd026e25b40ed82450296255c354854d24661f4c3ef822b090e312217ec0910d150936011896d000a02b413a92a88047093401780228307199c0c14023804613b4694816104aa04dc0a58091049a199c34d842b1a8a1aa433e81d71a6226c427984ef191e30e43e287c9090212dc54488a3045638f4135829b89d2049a126c0230d5213b406f8d291c92058434988a30f92199469b87568377255c0dd8529139506ee4e4824d026e091404884ed139606ec056870d0e12185414d84d08377093409b81bb0b463aaa126c1bb004613b412680df05fa425c4e442fd849a001405689cb0bd2037c04886670d36117c35389570eea3dca126c09109da34a40a5870d0e120584149896d10b2184c4e488cf1362272c1db824d0cce1a6c22f8463132624fc29b82fd08fa228c3a8424d8a9a052c3558e49049906ee011809109da16ec4e585bd139219942b185a7012206ec2768d290e1216dc3098fb88b4f147c694870d0e120a4c30988588a3f02442d3427d812209f2011c0230b26147a345c70d0e120a4c30788588a3f024428f8d290b4f3fc406f451f939615f404884ed0e1a1c240b082930bca216430989c909bf16f44e5895721ae45ea011c4ed09be008c69444df826e091475d89b109da00140a583b709be164c95b89cb11561db432c8481113a1e5c115873f19aa2f7226fc4ed0a9a27245828cd5139613467fe896c87cb34d4695898a81ab1b4c33584d5025a00d42688353010a1504096803501aa2cdc440410f87d619ac215810f025a3ba4507866b08560f94090c5630afa0f8a087c3eb09aa043c0908a29140610dc5078083126104861f5867d09bd043e1f5810f0cd6135433e84df1452280c6ea8437141e020c09089490472169c49a44df8aa206546f743eb885619f44f589e710de137c86982c907d6215c340888d169e147a1f1c85700de0f8c501823d15ba1a0228fc06f0106283c34583e307ef2af450143eb8cfa279c4f582c909be272c869886f0856273c75d8dc30d022604446888b15c22d3c54c83f70a3e07544b687ad095a2b943a8823d13923afc1f586ca8f5b020c0378b25078607b411e8cbe8a3f0b241fb806f0a3d0fde340888d15c23aec33683f307ee12b41e184170ea216ec1a589c889bf19f44f387ad0fe6137c4e7884d150a3aec00c85bb095a049411c898104962fe4366484d8cfa279c3d687f309be273c2dd84ad12ae19442c3841689bf137c10b47f38cfa279c73089ea8f5b1eb433e886f13ce020c1d389ea8f8f19b461a47ad8cfa279c4f5842b03e91b2e69486ca8e4b2334378cb310ec917d612b80311a0d035e80e8bff01ae213466542fb8bea16d2142c667078211247ea883d09cd060e04886608297052c47480ac82970bec0a589c10e4a26f20a5c5ef0de21b94142901d030608343e386f1138a25540e686e5203a052a2aac721026d0a164aa86f1138a1b9480e82fb119a24f44de8725138207342c185ef050a2df437686eb0aaa2bc43d687f310ee3b24250862f1c76171c473c34d0eb5155649e895505f61b9400f89bd0a7626443929017138114ee392808f0b2e117c164886b062614ec7ea428585f61b94378901d12aa26f439289c1030617bc2c181cd138a22cc43c84a1244616ec4df868f0aa9060e2f789550b0625ac5a1817b03060a143764721810e1a3a378c2fb0e4226f2038c71f00e2023a17dc95511d202b43788275119a05ec17d821f13890bee4aa867d05320bea378c8e9015a23c44d789550cfa23b44e282fb0e3e239c4c8858f05b223bc839918d137a1bc44df48f191da271438f88e916ea120c056867d05f625544778a21026d23be47689c5034626f2476c66512d623a447688e7132202b44aa89c10d7615544778d1b182616ec34789be91df25ac45187ad137a4d0480b893c91db19940488593137a1fac55d866511d7024444d48e9803a26f20aec28f084e057464348e1960a2382290c37f0a41239e110808e91cb193455f48e1a5d60244384829b24e5213635d901d10a21aac147896b04ce194404889c3142e25523d8c55b0f4a05fa0c7c2d90f6106360c7818d1099237e43b887317d22a64796429b9f6e0a6a435c2c916750a6e832829a87bf0f7c43585cc835f06bc8ac40d985921d9c2cb8b3b01b20fca3e3c2671c3d01c638f80711c561f1c00f48dd812200744fa87130e3e2164650906a918f0c6418f8768917317bc618488f8782391242cc0910a422a0c8cf927290af2bac1f947eb8122116c50c47a98b12264a3c5c589131d036606c801e8eeb264c4ab858f13951d8e2228e8a8d2b13a46bd468b95d62c92339c2c9250d19c62c3894e86cf153435785ef14561bac45888af17d221842b98367113119be2418edf13a9177607f85dd047500be33683c3005e19822eec0ff02be49fa26dcf1b211e185430991168733061c3b641278b8a170c19841018caa222c50988330eb233ec2ad4091812204044e78399012200bc093866f015a233c4de83b7080309d40574399812219c44d841ff8c76156a080c12703aa19bc04880ad1d721c7c3378671005e02443398101015a)) (q (ReplayFast.packedGroup 6 0x89e2ca82c908b20e94612421f8cda38fa104c319095e12220aec44721fd041e1e08aa281971aec5248be91166093449740b784662ad435140af8f7633da047c08f0fd6095400e80ad08b61a9c35d80af013a04dc017814b0e4247345a380cb02ba23444ac81cd0b06050478085c7020e22bc45988b715c21f8c43c874f016e18bc3a48f4f096e09e413b840506ae287c3c9879f09ea0d7c0b488b10f921d742478ea501e9041e5028b511f7a2df43758a1f136613b40838a87193905766098529114622745f48a991f7a254c1e08f2d164a2d22065c08f015e007405687eb013a04dc35d802f0e422d1c0a5825508b61a9c065894311a6256c4e981c3033a072c5f4815c8397059413c87f4833b095435388a311623c14363815b096e049a0aec0cb12861f24416815d01b226d429e899682bb15344ad88d307823274592806f132e2d240f38ba7156e0b4c40640af811e00bc00e808f0fd6116c5a380ad013a04dc33386a70d7602bc4b8894b0bde160c2948f7312de16ec35185b3156a2da2057c25503aa09d405788d321ba2302057c275101202bc03783ad07e9023e00e80ad001a232406f808f023f259c94f809f84ea087a047c6650122023c2cb80c51135023e00689510cca268400e80ad0d4e024477f8939011e269c50c8abb05ce10ac4cf8b3f072a263438d8afb17920b642c48017105e1e5445a880b2346027a047c00d1272199400e80ad01221884047898d023e1984104899e82b728145a884e88283072c65440c9950614245ea400d8cca003205bc7512539003600680c502ba05040a584b10762003435d83c9016e00740ad80ad0122067450c842b08d2089c27889ff105620b457087e311623d8c0648c88844f067404880b7143211a4006815d12d2263c4a9893b03aa05ec3c58906833b057411382a302ba05040ce42a382ba003435d80b7003a02b42bd842d0aa5089e35d80b7003a15ec056419d8296003405b801d015a13c40ce80cb19dd0676006814b0d7602dc00e80ad1926154a0aec0b7003a089c15185930282052c258800d0d760f240ad80ad0122147c0ae85e305fa11a410682550c92228c44e88a916e22a643a78a05033a0af4798898e857b12c4216895309260af20cec3b101220f5c6e5806f00fe38a40ce816324090bf649d8937267e324a0aec1ef01620572151c00d0189089e00680c5016e3bfc0f7814102b906762788a990f7e29bc17a848b162203d20aec14b001a1aec1e480b7003a056c05684b107621924451889d16e220b454c8a0502ba01f47ec83d70876263a0aec4b107620f2449d8937267e37dc7a58f931b9609dc28a41418792037a006c3c9001a02da086c71902ba0582085c061021603d2064c19d091604342dd848906720c5437786eb1bb205042f2859f06d616c450f40b78792032405b808f019202dc4e5895701ca14a44e440e5800a165c33280e48257272c4ab85831392120c26f40b78792200433280c9044e166415180b7041a24fc095814a854703242cc822708a6199465980ad12da09d44679039043d089e33282a313a21c641e480df1c92052c08489b10192212c49f841b05fa4adc113441b87922e2c51e42a3819216644678665083611ac151896c88370f2406f814b1d7624fc881841a8aab1994845453ba6e62c5c3e9453783aa2112064c3c901be052c32488a3105a210c08480c888cb1d5c4ab93470f95068e0d18465019d147e04e80ac88cb007405681370e3e02720d1c1a3019d0e8e31d87b88607142464542f5940a37642da41a7834e05a2176c4c91039069e24b879e82670e44016881c823b343c7b240cf823a04cc4f28465019e069c06f8302834f19940488a73019e266c4e787eb13ba160408e8133075625d423289b913ca0e8c4af4133939e047409981a70fd645f20d3c11d13ca04cc8e980cf08ca26e44cd89ab01be0bb40a54133939e11944dc80cf023a2794048851f029604cc2158a1913ba3cc439092548267119408e851f13ca069c0678465236a273c08e89b91336199404885371162354c1d6840b105e29240998eff0afa164c9ac8619157d04ce08e89e519c6275c4e78465019e14ec0ad80df0dd604cc2f2859305e914ee4e78465019e04743f583c3026514de23289b9019e266c3328091105a2dcc1d6866088cb199406280cf819e165c332811d0122273c39b8465212614ec34d40cf823a033c17389ce81b3117c06c446b812211ac5bd42fd803a057417e411d803a273a084c51f0296047446786bb136213bc27984b7096a042445187f112ae008c69487191396073435582550e7e39944fe82a7066216ec274827104d625b43478136823b0424451851f1eb6052a084c11d010e1f444d8851f1a520474043814b119e13bc2798be912ae008c38c89cb039a1aac0848e49096a12dc26887ab13260b642bc817909d20cc412b85c919a513465a589ca8213147c0a589b1119e13bc279811d0b3a2fa43ea8957004634a438c89cb039a1aac37286bb04aa0af434988a5113a22a443c8a890e9e128415685831a0217242e384d112da042413585548213156c2748497007a18ec19887e70f7a076408481930511134642482710eb2156a243c7b70b690476011851f1a521c644e589c90046147c694871909061f244ab814b0d5616f408e84ad1c9209547b9878f0ee9) (ReplayFast.packedGroup 6 0x376472781fd0b0a0b645688653077615dc0dc87b0880f109c4e28043138e17f4276840711162a64700857a884f27140a589c30bfa0a444d7842f13423de42b044078bfa1c8c0a589c30e7e1a1a0dbc83b1389010e213896b03aa052c4e185fd0e3a0a444d781b709d625540bd85870d36224c4458a49142632b4021897f02ea332c32d89bf16a615344e280d7080e1db2213c5fd0e3a144421385608bfb18cc4df86130c2a271c4e085a712fe18644e28c1315c617f2319c615138e184c33b89c109d62c6c4e28f7d12fe189614489548c2725ac4e081b709d6233431289c50bfa224c3b08a4912fe25548ac86128c4b18544e387170eb118564e081b70296270c27584ed12aa18547374291836e13ac276850b138e0a444e085c90c2b222c54c8e01176625fc309cccb137d0a4614889c50a16271c80984eb09da184c2be861512d62d0c58588af116e2b843a782550d8e0a9c2dd81bf0a6b190c29a86448c2b15840db8b570a1206dc30a46138522142c4e38509036e13b43528b4320e6184c30ad05b01b9184e28589c7052206dc27686a516ae2d0a148c749052115ee0f5897e852315840db829112d619e414ac62504150a4628589c70a1213ac27686cb0dfa222c54c8294836f13ac276814b1386184c02481b70522271c365861512d6319414ad01f1eca1c3a148c613052215820dbc61309d615ec2858701135e0a544b5829112fe06dc83c89bf0a9a1bcc4c882d90c662552379c3a5117515ee2b0814b138613b430986f30af6099c4e384ed0c261bcc0f590130dde22bc57089c50afa06dc27583a517961912379c9c704ce18544b586a50dfa222c54c8b0b25ce213a352c14b1386404c637461585161582309c26709da3f4c65a89c70c2627040f5901315ea1a6a309c14b138613b430986210296270c4e3868111162a6437944eba16217940a589c3119a1a9439b89c70a163f4c4d786110c2a27044df857f0eb227145ff85bd17c213ac34047378d4a255439b87598cd236bc2b0474983d6158239fc9550296270c2be859113220e942ed93708e6f052c4e185e509da404c2c38c708dfb052c34089c28d4b1bf439b901d0e46271c1f283870bca13b42e4888b1532407c4b586a50c462a0c0ac823a8d4b19e483286a48e6f1bf44e385e509da1bac4588b310d351c6e1dd87f68e1311745a38543068e16da365c32513811b160ea8f0a8d870e942ca8640818319dc06045c98296270c2e489c08d7b005c16c88030c0a330437646ad8296161c4e14405880a1e7a354c58b0ffd1a6e0a5859913851a3e4e3871d072909ce13985b48d173f4c39746898afe2fb2312c2330476097c7d046239e7e08cc82c820a8c331c5c33b8bfd0f05184e2c689548bfb052c4e185c99cde25522d3c2150ac3052c4e185610b331a042c389548af726442c8895480c325fc0eb823f111a2d3c0f388970e9e222c54c87df138e0f9483984fb054e0aa47048111035201846f845619a9625fa2a9c28f0cee183c2b0820a84af095c42843cb80161f243ea88db07961e8a291c42f097211b4341834310510a2612286ad0296270c466858d039a2b943408007111a224c44b83c915c221e43a78bc305120bf439841f9813207e40a4851a8a3f1a0c44586a714de2ebc18e449383aa32ea0eec033088a07721b7c49306dd137e01e90e286df00144b584df12de10ac234897312ca25b422e8445126625a483e851f0c42154c2bd8a8b012615342fe82a595160dbc530858505b215dc3d88523054a200a2a9c42b0aa615ee445896508d225cc291894a8aa725b4222896912ca137c4b7846912e62984294453d9b8a1a12294c585180d147e4b6844509be11a490144df92964c6c215846912e625c42c6849312ca1a144498af112da117480b89328993158c15c8e22892711644b6446b9a3e2372234c96d08d2023c4ba44698d76068c4b6445b8d6a1dc4344443b8d72235412586cd114622743b88a89077a0efc11580f110a5106e3358aeb19490f865759060872b19d479e8ca707c107de4d483b1194505f60be827103ed0dae0a589c3000e25521b2c62507b204ee153813b0559095e35d901d115a1c7430480d6849f26845a78f5c845b31740e3825704ee069c15640079cde073444b874f1e9e073473788970e9e0bf42c6889310f20a24578800711162a2c35d86bf095a093c71d8ecb17760cc41a6838b0d7a1b0c3cd8819055a058c09d816906ca31c41168eb7096210f419e8361071a38dc4c889af0a1611342a1433d867a13a21b2c8190eb60d8c19ec1b11b2a0e42116c1cd1cde225c3a7889310f2163417e824f17761b0c156813b05122bc40038e3b069a1e6c0b480b102c61af41988ecb11162a2c35d8c711d6e0cf459f899f045a102c2078361017213a40d88bcc867b0e2c35f84ad0a16150c226898d071a005c66084e885fb0964913424f8b1a39bc4498879051207345788007112e1d3c127813b04aa0ab2144c5c70679001e003818a849f06d473788970e9e224c5788879111a2b840e6858d05fa26842f8803d092e132427487e90f3e207412783310b92095c4108ced055a0e44144816902f6365217ece6f112621e44468ae10b1a1aac17e88210b920d341ec4339869a336a17ec62306ca1b1c274825706610b9e0b482ac857b196c0ba42a3811e068a126c6150095))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c2b941b984ce27140a589c300c2169c4bf80d712d601cc33c89c7016e1a044458a991e8e26fc2ea8f6f21720a5206bc955138e0a6403040078296270c00a806112aa39bc4468ae10792001c3a889bf051225fc05b80730086233406b89c702ef427496290d881af39bc4458a99112621e44468ae10d4e05042f787af10fa1bb43758b7d11ce3b2a05bc32500c101ce05b89c500e6052c4e18015135e10bc2828061119a169c5eb897f111a222c44b8aa715322a2c3a78f1702ee19a406b8daf09b2178438b86e1138e08f478f8b2b054e0f4c27d8139081d05de19b80d78296270c03085a712fe02dc4e2906d002a26bc5eb888b153201cc23f8717138e3d1c4df8de31c1d02de039814b138600544d7842f00c20f244668683111a222c44b8aa714261d3c78b8a15016e25ac5ca8523049e2c6420292dc816f02dc03080730296270c00a89af085e1a0c44b874f142a222c54c888d15c21aec4e3901d17262df40dc40b7816e0184039814b138600544d7842f0d06225c3a78a15111a2a9c78b83c900862334312897f213a436409a8523049e0ce458c40b78296270c00a89af085e0184341888d15c2304c4df407b828a05246bb4073816e01ec03989c4816f01ec4e2814b138600544d7842f121501ee3348de300f61c5c4e39073016e08f4836825f00c226bc06b8337002a052c4e1806117ae225c3a78893149221e44468621008617bc6808955039a3b2c156838b02c6150c0bb82e9180e166c7e089be82ef2d3c5538015119a2644233893d1cea3a943d941058bde222c54c88931492239418440d78296270c2be858b0a72264205bc07b0e2e271c5c1907280f701ec3ac89c480f7095435d80150296270c03089af17ae222c5458a13112629244468ae104ce10bc2828043119a33cc4df807308da01ec36486cf0572193480e86a701ae16ec0b086970bca436448f896b152a04d4138857504361d5437d407380c200541e4836a80c3270405b896b00c2271c33b81750ac101864e0806104ae052c4e18073137e04141fe82910d02224c4458a49153215345938ba519c6180c0a9c27909f9041603989bf1382018412b814b1386005446689af0d3622344458ae1153212745c98e5f107d01ce0a589c300e6228c598859880e727040308257029602dc4b5801510fa173c4e188cd12aa161c340888d1126222c44b8aa715e2202c54c874f164e01cc32d8679135e1414217849d1726147c11681c70bea1af44c8818b0b2a02f4123856280e702dc4b5814b138601844e089550b0e1a0412b888b15322c9c44b874f112629244058af1002a21f4466810504ce09e40a985e521d205dc1fe842f075e2ebc24e8d0103721f3411687fd0da21af41608073225d05de7cc89ae82a73b944e041058296270c03085870e4a1a02030c9c1016e25ac4e28723176201840f583e480c302dc4b589c10e462ec44e3810511162a6403081eb20e504f61d2844d17a904164e087230296270c39f868080c302dc4b589c10e462ec44e386ed0bca0184082887b026a2e944df85d10b4e25fc5c38ef71506378c19492bc820b02dc4b585e513821c8c5d889c70c0238744df40618296270405b896b13861c8c5d889c7002a2f5c37781eb00c102ee15e8b52816f27042d3897f016e07ac4e240b78b4e25fc0a589c31382005446680b7085e26bc1e5868e816f09540a5849313850056021814b138600544c880b7138e02ec4e282550b4e25fc08289c10e3a05844b585851f5904160a589c3002a264405d89c504aa162c0828fad12d504164d0814b138600544c8858b0d02222c54588931492169c4bf80b7138e010c33b86e3213a0a3c4d785e50866378439d40bb934202dc4e380430296270c26a866b0d423fd438b823d0b4e25fc51f816102a6097c4b5835303aa15042a38dcd08ba197c0bb40b7934219b437280b70ca20f9480e884f09aa2d4c2e48e0f111a08f451340b7802a02ec08280b7112504164c8814b1ff6270a05bcaf1017625540e680151322052c4e1858b0c42222c44b8a990e9e2df409e826720e602dc2f28ccb0e1d02de0a589c3002a264405d858b12aa073457888970e9e21e44d080431d962eec1c585bb0316005c49e845d016e27145d58a030a8608f4082413d9e3a1bbc58f82ab027a13a43cc922c861317bc16282d90f6215e205bc14b138602ec00a89910b161a044468ae10b4e25fc59888cd0d76095467987651a3626fc13385bb016d02ee05d89548587161416140bb817627020fec43f10bd02ee0a589c3002a26442c889a10cda23342d3868112fe2234449889716622d4c5708af10e9e27147828d1b0eca0d1413c80bb0e6212f401881c7108e38543d08168817709540a589c30b221a044468b4f023207b200ac9a103fa270418482c90cda11645a38e4d12aa07340a589c30afe155c59d89f1002a02ea184c2c90296270c2bf8459168e3a241f9806f13e20f8c44689c504aa2b6a0fec9a103fa0a46356895483fb19b42ca82c91c2626fc1d2845906120b3c021814b13861a044498a49174e271c38e8c188373052c4e189af119a1414217887d0a3d010e0dc85fd0086271c148880709d613b434d888b1532338c4df81d10b2a173c29a41b98bfa101c12b814b1386010c4e38291135e13b4466899108661a0c449888b14922a645458b0b1726) (q (ReplayFast.packedGroup 6 0xa8c4ab89a3001a033c38f89cb0e260244331869f005e04dc00280070d7200842298b7513924664062846880430a8c329801d12ae233c01781370042272c0e6858301b202b413785a31e0e22c445988b717d221e43a785730aea128431782a7055605e41b0833f0df205942da40d98546255c01089cb005e04dc0488005000e0edc1d889b113462b5456b8713019e091441b84690b2e0312038c9cb005e04dc4e484830c7d0086151871f019e00344d18087000a001c38c83b715ae26c200ec0210e3e198c151802f026e00744d18087000a001c38986b9076201c467581d280e3008404387130546198c49f8d4300e1021e151802f0d31014e3f888b11e3a0aac58f8a05034d0076151893f12ae008438f85e3005e04dc33e8e35036e1c4c0388d4507fa11a4110801c80430a8c49f80cf001a268c333802f026e036407087d326e6083408589930042014c0848e510e32021c2f1410b854624fc0488e4281c300bc58b813681b30a8c00689a3005e04dc6a2853a80e30a8c49f871f0bc61c4c33182a301b233ac03840d992ae160c38986631362001400383b7005e04dc63b899319d60b6450489c8810f0a8c4d882d9000a001c1db802f026e033c58b87d30fde20ac20a808b054600bc09b809112ae4dcc716820d1469008e0178137054602444d88957132624fc3d482d9086a008c4e5808709da042406787130e1a238413e8267045a39ec42e4087886a0b640028007076e00bc09b840b17ce20ac4e48b17010e033a011c005000e0edc151802f026e1c7c38c80cf00462c5c69f40ab87fa007423480ab0546272c062cc11000a02ac5a482a3005e024456383010cca1c4c64d8483018a16ec23240c5854600bc36d40ab8e3e033c055802f026e11242aa82a31ca102ae00682a31345007600e82ea811f11242aa4071805e0244389846a803b07bc333802f026e007498d8c67136a20dc444823d0e2635c200ec071019e1c7c5a4848302f607bc0178137003a4cd47f189d2803b0074017813703b607bc4e48bdd035d01c6038808f089200bc09b8245106e15542f1408f816207bc0554071805e04dc0f78b170fa647f201cc487032100be017867d01b206dc01c855508c6199c38c80910b26023c34e402f8cfa03640db801d00720314067802f00e204aa062c667219500e633e80d9036e03140388039000a00740178b3f0542074a062c67d01b206dc00e80c481b300e401782a101b2068c038846904ea033c38f914111622fa44e58483060a01c4234802f054203640678231000e068c13a871f228222bc1db81d501bf328c4e440d980e211a413a8f53001a1b940388039005e0a8419091a724ee1fac08440cb8f16254a033d2c1167100e663380df000e00bc03884690122019c01c801d0346113c056800d143226948948951134e4c2c5a480cb1091031638f830080cf2c0c033808f80e2083a033cc670072024422b8665003a286410080c4807300e4633871f005e037c00382a100e2074c1d889a28073033c63382de805f0a8c01c80cf005e037c00386ab0d7e01c41ee8468804f1ac40ea8b0b145a444c45888af004e1f243f1848b0912019c09f82b50c761e4408580e101e9021e3898cea8073198c01780df00e200e451885d9046608e409280f9022e1c4c047811c807300bc06f800700e211a41a585b31882179438980ad0d62075413a903917dd00be038802f010e17946338183075a0f0c00382330476048c0758039021a03642ec80ad1c8216dc3588171062a3894457410d805e3b6201cc02f012200e476c4087999600be0178667012219841e190710066021c351402f805e08e404386a30b663f747b79145156a1c7c30e40d98cce1c4c1e3408fa1b23d52038c08f005e01c2047c0d9011e0434147801d00e2024457582531a262d7c3b78fae84a7297c11940d9811e0a3c14a8ed8811f023c067871f0346001c05686b100e202445758a571c820f0406c82850bae094c51b4285819e1c7c0d184830e3e02b493588b117d22d24116c9c91362153490841cb9bae49aa047c6bb0e421aec047807103961cac05680071692272c4e489570b7a126c45c88df1361072e35d808f000e01c404885930c160a146db89c90a9a02b449f8993119e1ac44ab825503861ea40e5819d0f922fa4752822c850b164c164876708be424c4358da107420a12129c2530c3901c633282a300e20c0606782df801a268a129c28b0c4502be0578f8680e301c406f88ea80e32dd4129807109c10af68c98562852b198c389811704a50a460eb80f10ee2366a144c00903d9094e38f80910e261e0a10fc137130d06de05689e282970c7c18c80f681c3094c0f340d78602038205bc69103b21c6a050c25317323a940504073888e087a030c1d90c75010e2ba85790a9e0b7a00acdc50d05001e4de814b138601842d3897f01ae01cc05b86811116284c4468b4f0c42010c003896b002a24f422881b70cea136c8478f1b250a099c50e91e3172900564b581d50296270c06b80b7002a1a044468b4f16c63d0411e89c50e2e11fa003c0d700c2169c4bf86210c32001c4e242578cf2029c10c824fa172082a06bc9c701ae02dc0a589c300c20054340888d15c20f241b58f04837310e4129807f15bd035e0a580d712d601cc33c81b921aa0812123c5ef0ca219540ec8b7d045b) (ReplayFast.packedGroup 6 0x245c7974087824a16ec09f811d010e0eec086801908ea042412a81d5040206dc0108373043e09a441d821f026e1f14544822b045203b42d283e90eba0a121b9c71d004204740ea839509ba03e2100c11d03aa04dc13a8844810f16ec280810d027e135409286a1036e045c1068f4711621f2408e87d50aaa0fdc16588b70e9e22bc3ef88b30cde19b423a8109163a2e540438a9f00de3d22043c1250b7604fc35081b70d5e13542e083c30782280c07c823d20da025427882a9054e0694100862700ca021c16a837287ef0fcc03783f68aab111422e80f9191a036226eca25029911d608e813f024a16ec3368227022e15342f382c9022e247c23a814c88ab030c2b1430d861a029c26e430d8cea029c22a830d1b510e0e3e281e4853703c414d424984920e0c6c343558ac635a41aa86d51da212922a9c589029900e60d680388a771b040a6437d866e0df2293c23d04aa1b8408645178ef62e92283c50703ae145a292c1711f85145e002821e8a2719dc010866d051e2bac370820b0476097c05181028a230a3c74241618b8216fc19840ad8e2a05842a980ac8a0f075408e4505862a128a248c7bf16a9119624884651505140e35a87e30a060c7c24445038fc61da46ee4501824a16f408b44cd9372133408644eb8e2a058423b804a89cf15340d290f0874f15342fd87dc844f089c1cc83a689c719a42ed8fda89c33dbc96144dd861a012a26dc75d1ecd040604c810089970ec477a8f62898f27c44ef44c583ae44ca0ccc685111a2a9c1b18f19033213f2261c62b067e18ba260c16f08e6150a123c581048d035606a86a08957160c45c444fa19a1d8a1bfc37f089d082635a8208895319d464d447988f2149a253c47909cd129623c84e2820711e4081433388f20cca197c479065d0cd623c8334800f12a400344a38946001a24dc4a5000d03f607e800681ff03fc00344958996001a248c517000d122e2838006890f140c00344838a02001a239c4c7000d11b6262800688d7130c00344698982001a196c32d000d11962898006864f0c9c003432b8656001a1e2c3c5000d0f0e1e1800688c71aec00c86c888c31aec00c869286471ac4191445f8d6e214a00ec6b5003908b6011822c88af1aac4fe42f58d620bd206ac0d51fe9114e35785de889f119c5ae44498ab2087a21dd18b036d01c600c8070886b19ac79c415b8d62056a0c7c3b7031d067e019819e884f19fc4d3440f9ca60432204c0192299101e2b6809e84130ec410444058b2236520ddc00903750f962c8874087bb1ac450243c78cda3ba20aec3fd02b902ee05d8618877719ac7da439988c210221b5c669204d0d4e35a873280e70f0403943518cd227da181c44d06050d2e57c8136868f19a46524013802603e219cc61b023900ae335802a81831c5c06043298e2a2ec2192c6691b5d0c66981810c86132ccc09b4237846e087a182d15102490c064f4811c85df27bc07042eb82a2429a16fcb2f026d0ad62538006854712ac00341618e2a05848b142a18afe15d214ec6b30ddd00360068e16852b003488a4293801a10ea0fbc00d03ed0a160068398830f00340c3404f801a013a13ec00d1dd5094e0068e8e846300346f74221801a0bba109c00d0e7907c600681f08423003424a420f801a4aaa106c00d04210806006917883b700348a341d3801a2b9a0d7c00d2339068e0069160831b00348fa4189801a46120c1c00d110505c6006821282ab0034393414d801a257209fc00d139904de00688d4825700343964125801a275208ec00d12e5045e00689da821b00344f0410b801a1cba084c00d133103e600689b681df00344f340e5801a11ca070c00d135103660068944819f003433d40c3801a166a02bc2db00ae3402055c67505c2318c10540578366181a002c28f0cee082c147800520b9006600c8bff000a442200cc019203a02ac06190d9052608ec00c80c3000e1aac80e80ab21b2006c0ac815501f2053402b834b0b6e0d1c06786f70a8e273a067c00d0032407405580c3000e1aac86c8293046608f44f0860913e615fc1058490818b0034385868b0e2102b633b8f8c8157006400386ab003616ca00cc019000a137407e83512209006600c80ef0b65006600284dd00320cb42d7823b04723f74858823d150617740558d13094902ae0068005078a02ac4f09303197902ae35381b7135a26ec2178cbc8033001426e80ab094e16dc00c82388157001429284dc81231ac4247408f9cce06249824087801a23544c388c713a901c64c48b81043d015e76d86a2805f076c777805680471ea44ab4021800a001a00ec5ab031a16a2006c2a3005e04dc72882a3003a003403889b1005e04dc00280070cca0edc01080b1041e007c0118e2b01ca1d5c4e490d10f8901c601781370cfa0a8c4ab800d139638d40db858300420074058820f018a021c06780e500e1021e010801d0162083c151800d1396255c33e802f026e38d40db80c50e260a72006c2a3005e04dc38f80cf001a268c043808f1ca1021e151871f019e00344d18109010e22c404890890cce008400e80b10046083a048c02f026e380405640878e3e033c0178dbd026d0086043802101222c0c0554091854626c4010866712ae00740588767132631b4011846880430a8c00e80b10122268c00680cf0cc61c4c34e869f1b8e))) (q (q (ReplayFast.packedGroup 6 0x170c2e2854d026e0ba400182db05ba0fbc1088039174a22bc570887d00c20fa201cc1b7021a171409b827704f213a401c8126800704dc00c810d0b8a170c07c81b703a2153459c817903860fbc108818104f2000c03141c3836e006408683af09f2070c606806900c606020e8ca4917d222cc7cb83ee80c706dc13c8277075e04342e280190a9a04dc01c812709d2185c12a8f9709f22bec18d88af182e0f3c15b4039836e09e408680190976096443e882504a6229427c8865094600e49564003875e170c2e2800300d2018c0e183ef09d22dc43fd8127058212ec1ed41c39f2e13e471c4181974a463445888b717d21d3c59c81811e9d063e07c854d026e09141378f07116222bc45b8be915c21d3c3608109044e0384108887d03be049c30b8d0105b62ce40a7c181054d037609f80870b76003c068907f021a04942e280dd043e053c0db80f900420edc122854d03ae057e7978382829f0a5424840dd81ba03e400281b7029e049408482d90aa62e0c8c6414f874a11d206ec0f920fe037410f8005036e0a540a782d902120e9436185470a823e1423390a6829f08f407c810d00320494073814f01c2209c76a849a829f089c2a9810881cf15342b9918d10aa292413b827910c222cc7cb8fbd0b6a128c3db8315032216b206ed07f042a098a068c13f010e11dc0db829501a2039c06e814e81cf16ec09f8087001e0494102810d0b8a170c0738477036e0a5423b81b70d5e153409b814d04aa070c0af80e1044e0f041e1810901f206745f486c082bf0d742a6813707de1f245f481ed1eba15cc0dd80d905b60b4c07c8109014e0862073c39d06ba012423b8205021a06dc092865d026e15f40e8814d0c8a16241c38109044e3e04070803507de1f247ae80d908ce4782068c5bb001e04fc0438477024a081408685c30b8a06dc14a80d1029e0e74073857d26e1039e1ce835d08ee081408681b70d5e19742a6813702be151c2a0842b031e0424113859508e61b0c23380e10ac603e41c0914f07de0ae415a8b7101cd063e215854d026e09f407c818f05b22afc1e1918d10aa0384570877a84fb04dc1e283c108a2038406c827d07dd057e27683870a121bac36180f9116249d4084414f810e197c0af814e81a311dc0db804909ae034428b8108840b19747d9415f82be2a0a0a7c13f010e11dc0db8295029e1c8c06e8205150511e6829820a840b043423b81b70922087c23c804481bb1c8c0868477036e037414584d281bb1c8c0868477036e124410f87231dae0372068c65f074a1654105820502e2119c05380d118e5053e09f808708ee06dc14a800f024a16ec567810d0b8a170c0a784d70a2e04241d28595195e1b0a28bc6af0a9a04dc28180f90a7629245f488b31f7a3e5c1e183ef01c1140e32f91f909bb0814053817089af11dc0db86af04ce0a2c26b414f88ee2b3c08681b7052a04943578a830c3e1b0c084814f04ce42e426bc6ed17f6087a0a7c477036e197c092814d029e082c2a285470152028c215838b01f2036400b85a088ef197c38e8ef908ee318c58a44d3843e124658b862c88f3011c1318265217242f20afc15f1235093e0e88646801f04fc6f1800e84130ec4357826f0dea22bc3f182090a05003e09f8b47024a003c12781b7052a153408685c30b8a1abc1ae84ad026e03841f78479030e04fa23cc3b10ee204340db90850d5e095478281d904a600fc45284f704ee219401c804f063e16b223ac59526e111ce0238219014e04f21f7c8a31162145a13ecb710ee5093e09f800f073a01242dd871d0c1e0fbc596400f827e2d1c09f824f0a5614b427684ad01c211cc241850b001e0ec46f185bb216606dc092810d052a338c81b827c88e704fc127852b0a5a12b40c381250a9a038407c85bb08d606dc23c82951f0a19042be8d610b2a0422235c12501c20ebc2768087027e04dc2dd8329000a3f4c086821f0c2217142e186c30a060424415842d16e5093e043813f049e06dc33b8474849f11cc127846b021a006407c80e1095a04fc0928187075e13c412a8f05104a124444e446b9bc604fa127c13f1bc6021c256813f049e2a0c23581b7052a09f485c8fbf04ca0372127c13f010e19e425680a9049e11d638e8c630e19093e33c81b7052a093c13e4473968e04fa235cc630a390ed626984d709aa19e45ac8e9e87670b8c1f343a39a72087a1b9c39d070e1902114d1811ea103b61d68653076a0ecc25183150b5a0e8c0d54087823a07541148021041a04940db86af01da021c070813f026e16ec1b9810d209e11b40f58527022e3d1c2e085bf11621f246cf8d970fad0dce0ea86af026e17142e182550eca20243e48d9f00fe1f5a114c08701c2047409f81250b7608a40868373022e413c7ed81b7041a3d1c45788b10f9216fc2e081d5177e07a60dd81e886e703b4114810d03d604fa114c087023a04940ea854d01c20ec435a876d0f8a20ec08e42018936061e2358473006903b60c3821f1642021c070811d027e049409b85bb04d208fc0768501022e413c08685c10b7e3f6c0db8f4711621f246cf8d990fad03b608e821f04d2021c070812501da04341008021076204742a68f2f0f8a20ea100c10d023a04dc29b81b681db04fc2dd872301da11b456740ed810e03841d8821f047e047413481871642049460187c51512) (ReplayFast.packedGroup 6 0x36e42af83f887030f0c24d82e52189001e1e184d50cd641b41318a591dda384400343738786135454684831b72126a1a7c94112de276404a926517290be608e81b701b2087c17c80f8866b274413789808667277c1378984863710ec137844882cb0a9c0b282a882cf24ec7c3894882cb05940b342d58d0e222c5458471133a26ec16a84ef19e90c2e4ef8f871369038e6c080e285ff25244bb898b14d226ea17dc9c912ae32ac4e542e5800e353424d42dd939247444c042b7856e0ad2166c98105ca3c1a160c2c1136626d4800897c858313c47c38e01239e3e7c4c2421d843a261215bc6b109e2491a15ac9b312d226d413a8f468537103463a8c4c84fb27640db85d504fa267422c82c907c509f64ec8aeb1c1e08f40db8681112e1d3c4458a8b1126202c51483ad08660b6417982f7081610441c584ed04fa2bf4156427d82c602e4876854284e701bc05e8e1b129109c60a4849882cf059c1e942638786098c6dc800709360d24862426387860fd41fc85310692128a129c27104e5093e335803515d60fd409686e0848b4ae4115897c84131b74251849b14b24bd20efc0fd141d074619684a2838703f468e41bd962e3ac20c8c75d18ae18ea0c7c32d0b6d02662fb82fa809f026404b804e830313c41db82d90c6105fe19684870945058633683c70106159a072c32b094503462c1857f0299023e23483c31d11021e4ba80051311018e94189de801f006408689dd0afe31c2001c5bb027e021c0018501021a413c00780e1024a045c26a8a03047a1a840db866f029a160c0e68c0f01f2018c32f83c31f7a201471a88b10716087c5f4906d0a4a2ee416580e908ba04241f9837f0669018e08b814d039a160c2dd86a1036e1abc09b85510212301c16c819510ba29249ae80d90e9e22cc13b8279055a0b14274816702c100e627880379cfe0532007c5bb027e021c0018501021a413c0928117001e00dc7ed81b7007242e4031821e807316ec09f80030a0204348278125022e003c01b8fdb036e139401c806300d2087a024cbd310aa4d746e4804909f62a9c13b81d91cea0aec0274069847603fc0de8a8280c7179c2a6808e807316ec09f80030a0204348278125022e170400780f9075e00dc7ed81b70bce15342788fbd116222bc41687e324f2042401c86e1074641b4163839f066a0d6a01cc6af026e12b426c82091bba087c0758a0a806f000c03481b70cde04940078063022e1404827810d027e139406886af073603e41d785bb0c7a00dc256846d0a5a13c47de88b1115e2fa43f18489062a0e241678039174d00de10f854d0d5e0ebc2e081370b761b8483682c726aa0c5419384f11f7a303445781d90fc62184244848f0b5a12cc0b0878d0f6a03d401b819081a304942a6800300d206dc337800f011f03e41d78f211e0d01a60018501209e043409f85bb1fb5018e00780030a02413c0868117010e07bc09f85bb01f20424216835d008e0ebc1e481250a9a179c5dc82d90b02216c5248c790f2a22cc2768fdb036e2f24024846d01621b8407290a71e0e150c10f839720d901262f3854d0b020b6463c8bb910b61e542088147149222cc3578d8300d22df428a400f824a04fc04380030a020434827800f00c6142402480470cf2023c1cd844d0432107c05383c5003e0c2c06482c70e2e0ccc883408f800604fc0078509010e0494280810d209e018c1e485bb0186158c8c082cd169a0d3c7d4910680c70f2408b82cf070a0b8406081090b0206dc03182672319018e08b81090b0206dc5d3885b14f616ec0a680c31cf2036411084c8801f021c0018501209e003c2818bf4801f000c00780868073160c0a6400f84ce42e410f81171c660532001c087027e16ec00780d1000619e401c80e701c2018c38e814f089a05fc631808f015232620bfc71d00920e74307824e829f1c746148a67011e0e7463140e794f219e43368227088a39c4614841f1fae0b8c1ce854280c70494043800f01a216ec09f907f00320434001803914f203640db82951aa2018a06ec03b0a9a0db41b48ba7167216b40d5824504de053c0bf40638b8617142a6813710c6228c45883ef10fa3c1c375803b06d2049c2d687b5032100e683f810d024a13b42858483036e338c4578ae1184e192407040038b7604fc043800f20fe043400c81250a9a04dc07c800309da00e4070822702120b6403181b7004219dc002850f1fa60edc10f8c630342053406e859f0bf6082c045841510561f8c244848f096e0a6a06ec10901f23074360406381f2089c08484ed024a153414a8ce311622fa429d403980c600e40db40638792000c07c85bb027e003c83f810d00421c74258846a807303e42dd813f010e003c83f810d000613b409280190dca338c458882d24f204241d28595029a00e429886c30c960dcc17f403981f2338c458882d24f204242ca83a503de04dc03182cf1c6e10c401c406399c622c4416927902121f242e185c503de04dc188801f016200e416d8255037607b201ccce3115e2b8443e81270ef222c441683af181a10540c0806904f2026a001c1250b7604fc00780d120fe04342e2801901ba1c740db8295029a063c01c800301c100e607c822702120b642c480e6800705340db80f9021a170c2e280190a9a04dc0e880030d820422001c019021a06dc0a6818f01f2)) (q (ReplayFast.packedGroup 6 0x1f0c07483c117ea25b403c81d504ea285c0298f5f039d03a61f58bc91361038e06a85db0cd612541e180db8dc208f483682cb07f20fc4037842b15bd035600389d102560dac8b240b5826e000c09285e70039028635c80f1267902361358ea6810b02c40b840798d62248c4b6808d03aa038c58e4037961625b2015c1c301fe43a2003c4d50056001c1948ff501761c5c06a8cb9006a04b4094803708b20b2442b4037997219dc52e845d0a49001e00385db0775001e003866b07822fd40154007805613540038459006e197c16483f300f20e649968035073e03a48ea837f217101e604280378aa2001e03c81b7022e03e400383c309e2028401b821e81430f0c07c81170212135433580a111622fa40a680c3177212ac09285bb0579028627886b11f7a375c337400780f206dc003821f022e028445b874f1c5e0532050d239022d001e07c8117036e042426a81650462324c003407980f20f0c51480a101b602d44588b3101f5036e050807914520f0c1d689df133a41444c586a9047e1ae455740b581b613c41ba40a18142117403c8a2909aa298c07d888b153202d421d85d51c1e16dc1f1834920d903ee5318680816b0f0c27886b10395028603c80858056197c292407989aa059404282310d0622345a7807900d608c4341888b15320b047ff819480f308c4341888b153203ec050866b09aa0214707823d046223644ef89bb133a252482884c71b9a15fc16c8a511126222c44b82b900f2202c545874f05ee0bcc13980b5071a0e3c15482ad082605241e940fb814219ac26a80851ac6098c70780db06ea13b497a849a814308c4042843b14e22c8418d8320810b13540b2866b005607bc26a800701421754707906d059602141fc40a1846229c4118843b0d62473493580fb1f7a13d427b82671196263c4da89b312761a0c2c58b7d08a622344498895092e2d3c43c8b410efe0df48d280a10661001e1b584d50cd6001c7078a0303be0e020cac0db1f7a1bb4089c26f12f9021626a8a0304be021207dc30b00731ac454e402b89aa00ac38b80d5068e00e206ac3c10cea1114285829a807300ac26a803908b203540fa4039805619ac26a8fa9007204742ea8ff5047a1c5c33584d51f5203ec22e8a0f0bc204a452e40fb8042049435a80f9076e075408481370e2e08c406c8095022605ac534826906e203ec3e987d909de1f7c3ca822b05a203cc22f410f8d72078a01cc02b0e2e19ac26a8fa90072117450785e111fd00e601584d51fea08f438b8113193e08c465d402b89aa00ac22e8039021e1c8c7bc83a50a9605bc10b82611f39043e0878121823a06dc08b82990299043e01c802b08ba19ac2a882c90732283c0904039807200ac22e84d50bb6081421a40398056117426a866b021e08340db819f041200e407c888f010609843e34039821e00ac10681b709aa11740cf8209043e045c0ca80390785082622e84d5043a082407c421d88ba135470785d5086a41b41e182cb1f0e2b641fb419f833e08261e08434833f045c0928f4711622fa40848bb901f1059e5dd814c82470f040b0410f89aa00ac08783c102c9043e015845d09aa19ac087859d1c1e08f40918c9f02ce26744ef858b14a201bc1fa8857057209f20b3c4d500561174087812316b6327c707823d032a0f0c5148a8f1f0d059622e843482471754707843520da0b2c53183e2821f00ac22e84d5087610d41e18a290d620adc4588b310d0610cc1808997006709d454e402b89aa19ac015845900661c8c1d28ec10a9604a46ea403380561354019811d041a06dc087867301f1043e0ea80d9188e1f544588f8707861542019c02b09aa057401584590cd600cc2a882c90baa0482019c02b08b213540918551059228a41f9801f010a36e443580330afa043c342888b1532284c10e82b71d8a282a091c4d50cd60f0c1f88a9f1b720b92015c4d5024600ac3918f791642067c1188167023a06dc06c80f905f202548878164833f1c8c26a8a8d088a067c2ed83ed0dbd059e1188b5b1642327c341888d11162d3c54c8a1314fa2fac3778b1f09da05947c3816709ee25a44d986c5172a2efc2ad808d0c75059633583c30411048e26a866b024608340db816507822a3422283731b720fc435882cb04a60bfc2ea824e85ff036408e8a2f0641094e11e823f0472087a0b2c11d022e036426a823101f2323404a87d51c1622c47a381251c1e1754003821f0fa23c1a091c4d50cd60bfc09183c1151a11141f88e0f05960fb2091c2ff024613541188683111a222c44a8b4f14262a2c5a0916d1c1e08f40b28949133a277c4bb89bb17d63a942c5809505aa0b44368825282cb1754118868311162a640b286b1048905961188683112a2d048b688970e9e222c54c823d20da0cdc0b286290d6213c46eb41658d62059c1858b1f02c90bfe09184d50cd60d3c1e08a8d088a0fc416583ed02460d3c5468db904722d6c5908c9f02460d3c546806f14c6319419082ff13150d3e118868311162a6415b843a85ff08fc528412389aa0dcc118868311162a6450981231c1e175400382ff01b609163e8892682470dcc1188683111a1f7c44584d50cd60e1411e800716422d6c0918a0f0db20e040758245043b2d6c54c8a1305fe08747a3834e82470f0c096812305ca0fe21c2c3c309aa19ac36e8a030702) (ReplayFast.packedGroup 6 0xc2a0e5c04f0d62267c4b384f104ea070c37740db800e036c46c89d9135a277c5bf89bb12ee10bc5eb888d1126222c5248a1315164a0c2a6857f181215d410d91870df6072c35a83a91eda1a420e5c9771e9a1d5206dc007239a072c06d857f13e2224c4458a491532284c15a8fab22ce0c241d78d0109f2073c32886af0dce1f6c4b741cf93e2222c54c8a9d16fa49942ad80612089072e8e689a512ce0bbc06640db93a6269c4da912b0d5e10bc5eb8afb01b5070e4588b31002106e61e28483083d06d60b480308223090c1568111022a2aa20d0c07b00a60aaa0abc4c302ad067e1a18345176d04a6217868311262924680888b15323eac4468b4f093a2df4094419594462f5a011c007004617543348cf108a9059e33c83c514ad059679f8a8282af04cc31741398d66078a061c4fb172638040f1404f8baa19a407d85b7065641b2011c00700462c84027812513b226544e98983060a26948e7858b17122c8c445889715321d3c5be8b1f12b207346ad82ab1e3a09047bd8a1f092e0afc0cc879f07ca05a2027c00700464d6c02780c3133a06dc4d6903f112621e42c58d5d234a225c3a78af1111a2a9c21c898b11b225840e68ecb071a04e4136826b0b6a1be41a6818b055a044408a82f08187013c4ce81b700464d6c00389ad207e225c3a7889315e2162c4c585eb0bda25840e6813904da125c3cf818b002e030a09cc1b71cfa40fa07dc46d0dc1030e0dc823f05cd014e27981390a35013e011935b0bd2013c531805318ca408a029c0070bd22c84061903f1126222c43c8a991aba3c1c46290251d960e3402940c398ca46c2027c0030212087c78388b310f23f2c0a6404991162a641904023800e008c0248109022e030c0278125036e045c084813701f621dc43a887317d22a641ee824703ed03ee33781170006059a024c023000e012407d88d113b226544d2858b207e222c44b8a990e9e030c1d8833b07ba1ac45be81b908e2125c2ad83d3143e1e7c12882ad02d214cc6e8812d8576018207dc0490046001c07d88d9135a26740dc858b207e224c43c80c306764a0c8d28331069a1e6c40c899d135a162c19d903f112e1d3c4498af110f219a44b081cd17763b2c2dd838d025a08f4153813b055a0cf40b4412d9bc61b82061c669090611b41e280c3093608bc07e905681f7298c02485e90d5e19a4011800701f604b4066868100b2224c44584ed10f2292454c8f4716fa099c0a480c30a9a180c896815b06fa1ec440b83911d9504b6003903f11162a645d98f4709da099c061903f111a2a9c21c8a7511162a645d984f50bd2224c43c8d5d0d5e014a094c55b102618ea061c3250cd211b41e280f10dc2128c12f918101863d4207dc5e90d5e23244c680cd12ce1a0402c888d1126222c5248a991e8e052489482470fee0eb45fa40d59126222c27b88791532130c7658b7d0d290126011800713be012453189df134e0ec44cb84390d06222c54c83dd1126292444689d30d5e234c6518ba7164e07643a54049932e001c4d3843913a61abc1fe848308da0f14251849b01fa03fc34188931116292454c8669141e1b8483683271506298c190926b0342153455b814909f9008e011811702120124027c58f0299012601181b7022e042407c800701c210b409286af075e2a94001804f004606dc08b810901f2001c070842d024a1abc1d78aa50bd207bc2a68c0705b20122027c1b70bd21abc106811d0dda075445888af11660ee43ea8879172a3c4402740238876298c003853f064a1a14449888b10f2292454c802308da109c8e680d501f6263c4d988cb1aba1abc2a68ab700a503ee8e6853f0d0a224c5248427061203ec32686af157e265207dc88b153247347d588931492035443c888d169e19a41908b7d058a099c07886e120da0cdc09489950372091c07d4129858a3eac5be855b0b6a46941a68d971a02018206ac9970aba274a011c53f0d0a222c5458a99112621e44468b4f154e1ac40118a7501aa0b54094898f13660cec029412987621ac47de84f11f0e3e7c3828b77036a393c0dc833b0ab6018407dcf5f143d035654c86b11516265c4da830b17260cec24e84f104ee0bd4727855b00c23d7c06a40e381c6079a029cbb31e8e05242f4805281e3283c36980fd0469038e2da80770da1036e4458a991726234c509888d12e221a40ea86c5012e0ee40ff40d59b2e0d32029cb7d0372469418e4023934a269c7cf899e800f001c09f80070cd6035401182c900a6175448f8681111a2d3c5c6898080a7001c029802101aa008c20d8b21256e26044e4823f13961344528904500de0edc03989b08047035400389810046362206ac053000e19ac1b580d50592036c2ea8a37123e1bdc86c86ff08f2038c1e083e302ae0fac1b7823d0925038e1b58a370dee295a06dc05307c2001c4e5887f1392255c4f8854d1602224c4b6887905f616ec45e851302e1035602983e1000e19ac4e589930b161a044468893169e292406a85d501b628a457585b30dc2179411e8a4481b72bac2ea866b01b50356003805313260f844e5858b0d02224c524866b10fe2724603822d14522f3a029c053000e44e2029c0d50bb63984029407980c20792029c0e301aa1884003866b119e274475e899300461a04446888b16622d3c54c8a1315162d441ee8b27007a)))) (q (q (ReplayFast.packedGroup 6 0x2c9c133855b0b6a1a0c4468aa710c2328c011837d00c20d3418f85a9032e16b201bc011000e00dc077816700d300444e889c9002225b46db8d75019900de01b8011139100de2a6803700c700444e84037806e059c02480110d06222c54c80630d062234553805d11162a644498a490d5e2e94593814913621abc4ab8587016e2e9a01bc01113a20124357801112da09d4341888b1532284c01b86ed163e18048b5828709f9018e67189c880bb0b7c465404f809e004409589d10cd2088c03683791301013e0278011027d013e02780110505013e00889d1239a222c54c8f071126292443c888d10c22d3c00388cf1392268c4e58eb909a247dc16691a519062ecc5be8c090a9a099c13c836d0e86156c3db837d03561ce42d68d9705620182024c011000e268a01ccb4f26c61fda013cb6112a1008e1d884b325dd004600887230bb6378c567401381fe122c24d4011800e004400981b7022e008c01385d5031228dc8328f6f217200e2013c6690bde038409b8003024a1abc2a680270762053406881cd17760d9c673887710ea13dc5f4877110c2203418f889880470484009c01100460ba4009804902ce4d6c71881390afe17bc20c8a9d08e2224c4458879153202744a6827702b60734765881701a901260098b5b193e4d6c0248977142e2582024c1391539004e00985d5146e419401c8fdd1ede187201cc04f0466097c081823a8067497c4b8910112b5004e33480110046004c01382e9000e00cc46c89ad13be27644b08063076227c42bf81cd112621e452491a51d9630241b0815704ae12cc5f28948806719e43588033153a099c26e820a8067473433c89d30832222c54c8c8304ce095c0064027878a2fd2009c0130046004422682e9004e47344f8857f1126222c43c8a491532284c8b3868912de252c36b90f31e8e3b2c0e6836d04f2130c34a4027a39a0854008800711a6274c4d3925f12e21abc2a686ed03aa22c44578bef0f921dc44308f5f076211b424180ec8027277c4bb89d912c2018c891401180220624003801101c203e41d78117036e04dc013802305d21aec009859d009e13c40a680d1146e17bc79881cd095622c445788050f922fa43f1833f1a0201241c8835d06be187404880eb1e7d004e00880f9022e06dc011800309ca004c255814c8027049408b866f0d5e000c03488b310f212840a6401180460ba4003801111b226b44ef89bb085e2f5c449888b112e21e4545874f0026262c01c857f00ba29dc4b081cd006604440d084a11d96130c0ab8d6f072209ac17640338be610bc5eb888b151629dc2bf88970e9e224c5788879111a2a9c0e68111034213a43cc803304820ab40b4818b030a02e42b88f3480670cc4019819f097d01762ea8bd7111a2d3c33480fb047a41440f240398022004c00389ad1376008c59089d913162f5c4498af1111a2d3c4ef88d905d241441dc823f16c6079c03b861712c21d4c2c685188027001c00889ad13762f5c4458a8b1126292443c888d169e10bc5bf89df11b2008c17486bb0072004c2ce8a370afe29dc2f28d0112c207348018ecb09860e44024c819103620540308f5f0b99004e4d68b7f137600e45eb888b1516224c5248879085e277c46c82e913b2018c2bf8a1b14ee004a01ccbd711162a2c4498a4910f210bc4ef88d905d2013c4ec80630a9a15fc50d821b0027469457e801280673c64099401397ae225c3a7888b1516224c43c888d154e10bc261862f02ae0e4478b881700f606c42744011800e004409c8013006627c44458a9900720dd427881128067269c4da833300b9004e008813900261754334800701f608f401980490bde27c44458a991e0e23144be80c38afe04a2024c007235100ce4d389b5130a0ccc5eb8d59111a0a747838b4f0fbe1cd2008c01300460ba4003804f146e179401989f111162a647de80108067269c4da8b6517ad004e0098139000e00cc02480c3136625f42f481c31e0d030e0098139000e008c019804917ae224c4458879153212740618b7d09d2205c90e82e90bd240942c681cd1d9603562618390809326d4199804917ad00ce23781c32361004e01182e9000e00cc06d80f103be26cc2f480118d62004c4a9801118e211c40e680d481e3008c01980db0cd213948e689f1111a224c4458aa7169e21e45248a9900d2193432886af136610bc7d5857f2442365c3f285bb17a203ea034c46d064a19a403440db93a626d43578bd711162a6406d84f124d5036e4e986af064a19a4011846d09ca01a6190826701e203ec836839f058e01a4193835a8067001c4cf89a50d5e11bc4d388c922520bbc4f88a9d18e2224c13c827709f229242ad85731a0201842019044804f00cc07c8189000e03841d7811d041a06dc09b821501b6013c3588f8709e222c45168027161a153c0ea87c9012e12cc2578f5f01ed036e08e820d000e038408b81b7024a3d1c1d786af116207541ac4033800e00cc06d806b935a26ec5eb888d169e01aa06dc007038600cc09c80db0baa0912019c0db0b3a008c17480070d76013c01989ad13be26ec4bb857f13e210bc0ea888d1126222c5538b4f10f2284c5458d9703f205f453b84e9102e219c51b85e50fca067c2e68391241100ce06d804f0d62001c0e581cf03be00cc4b441df8d6210bc2788bc6839f26d492f805d80ba) (q (ReplayFast.packedGroup 6 0x1c4d54139800e2772099c007139d04c600389e48257001c4cd4129800e26e2090c0190b59046e0038264822700642d4411180321b1a087c0190d99040e003895e81ff001c4c4402980322b842308d1b068a2c5c3f18b4f1116225c5988a9915161d3c3b28f9717262c9c2da84e90ff2203c40a87990b9600a401884bd02d213fc21b8322817f174c05f8b1880af00643fb821b00ae018207dc465065a0a8a043c00703ae021a07bc019113d03d62198bc881e30064340888b1532056c1988259084903be00c800713ae223444587f71e5e021e0ea808681db001c98c40eb8032171c25a841681b71a0c1a586f081af002c4b640818052071c7af81ed055a07640b487770101034e08c811b03d9033600c8c1e80c70064031403b803200ec74b81568193006412e84bb00fe4b5a060c4ad0962120c03480aa81772e9c4508ba503621a4205cc01909f62c8c0a28cc4816b006412e8ae502322942056c01908721a144468b4f154e2c243a38be50a663ec415d81d900c2185c1ab825b1082341a055c3c5090611341d28543229e126a052c019085e0ebc7d881d922d6412444680b70a2a3cd204ac0190d06222c5458a990e0a147a048c6830696022631c888c8033001c00c404b8cba11340254069878a3962029c3c508ca074424d80ff1505013e1e284a3093639b48e2404b98520c0c54140498362101201bc3b11a0500be278898e803b07741e34011876e025464b4007802200bc1a38de3002200bc1a8834702620074010800701de12940248cb8805f012c09f80110042001c02580e10762045c017801d01762ff401b810f02d604940eb854d1e5e08443e287e110c602846cc80b4809700bc00e842b0022001c0258bfd042603bc8e380a7015601a2025c011005e0074003804b042603bc18691c68097012c5908011005e00743728007006e05ac5bf81d70082013c21790631365013e82289a4809700440178677003a001c05d82130a2203ba017c04b027e19a40088bf300960474029821f04d2004438b800701c2007401081250a9a0224017404b8096013c4b68981047e13447d6404f8cd200445f9804b00221c5c00e80210dca001c02780898cea423c6dd8d1f1941012e00e842b0022001c029821301de471c04885d51fc2012c2d98f6f09c243648a2825f014a08ec29c8089084205cc06b409192da075401089c90d6a272c4d183b12089014e008871706490076029813f0022138c0298091003a04fa04eccab029900760088021000e014c07083b10e2e0c9423f80c117fa087c087823d0bca000c09281d70a9a0074285908f219a16e406c82eb06f601f42a384ad155502460298669002204fc5f98053023a004409f8717064a087c134847f047a008408781d5022e001c07083b1024a15343b584c50522219403f80b480a7014c048801106a20d1c0988021000e0ca427584a5015a32e2048c01100a60d1c0488de312d90246029809d012200441a8823d2636008405c888d0d0a161c4ac83b10d6a153487040b980a600441a8823d259902760ea8c9f03d625b2048c01100a60d1c0038de3134501ee2c2898c80a700440108007012202e446789a31d7a13444e58683111a224c5538b4f0fbe1f8c43088791492008c06489c90baa204c0298d8100c601ec09a80a121b2260484e85b11fc2012c290407b8c2e1b44008802107620f640f28251013a0cc42da81c50985014e00380110d062234430889310f229244d18021154e008c06489c90baa225c3a7888b15163af446781ef0dca19547f080cd2486034c4d880d500f6014c15440d39ede034a06ac1d70caa29dc05b855b09be15dc3d291f0819b004401083b1047a07840f940c98022008400389a307623af4467854d208a418c2f391a514364adc0ec828f06fa052c19892c10b5902e6008809117fa004438b832502d6075c23f823d197502460088021000e024446789a31d7a13444e5896d0d060ec40ea888d111641145538b4f14262724011817d0baa204c05c813521b216ca05cc011004207543f183b100c6156c7d6809d8f220044010823d047e094470780f506ae12b418b848c8123004438b847f047a0c9464f8cba80db067c7af83de80d314bc126842080c7360431d401d83ae0ec409b82110eda1f84431881f0142008c00e402f847e1ad408e81d5076204dc07c802f098a0ffc1e8845a809f2dfc19c804f03aa10bc4d989b50d6a4112027c9a512ce269c35a81d52089012638a8394806f10ac00880070e2e423c86685b919ba0a5c110839b01910046008813f0092013c01b85d10022001c03491c71ca22604334859506aa018a034c01113a200dc0038011009e174402486690d621a0c4458a99111a2a9c46789a307ba0ec40348da507aa0ae42b1859513262d4459382bb03fd01a601b80490d62222c54c888d0fbe013c2e8900d095a004402486b1006e013c003848100c6260419a8e0880c7383c55886690ba2097c8368f811a3a16dc31a8228809301240088e5100222602024c04f006e17440318037009e00ac0244063865616da024d06d047100de008813f0022001c03480370856084c07789d11392029c4ab8db716c2161c4498059149213b46178ba6806f00444e88683002200dc4458a9905b900de0318049006e00444e48db714e2153400888cf07621ac45d283dd16a2) (ReplayFast.packedGroup 6 0x1182067c88d15c207dc44b874f11162a644498a4910c22d3c598822d04aa074414380cd05120a5c27e82bb0dd20da41b6854d19ae049c033812081570ff49859129134a0954055898d0b0a1a0410488931116225c5248a990e9e2adc14380cd09f902ae24183a5089a00fc13a896700d2061c055403f819e00fa0cdc05300720594027819b0b9e063c3068a8300564de407d419b8b3a072c0cd81a483971884464899f0052009a0d2c68117ae41520cdc02b111a2cc4553805d0eca099c11d41658056120c1e28200815b16140564039807204c40db816193162c5c09dc88d16c2258201cc04f0072038405b821e81db0da427e40b7821a2c5c45787ef0496075c09b80c90f0a09bc78380cd0552071430281a68073013c01c80b70a7e1a0c4468b4f01da036e341888d01972c5c03a40b78072013c02983a50b2a02dc0a2812901fe08145eb823f1ab222347008f07169e1f7c0e540b784aa01d458b87ef111a22bc341842b035e09bc7008f07054e13b42f281bf098242aa03ac255223a23144be897b175e10bc5eb8071039e0774446888b112e2cc425d878103362d3c54c874f053a3d7409d8287034d01462c381028073014c02780db016e09541e2848307fa00e40288b17111a1a0c1108a790195014612a8237118a25e44bd8075130601c434181dd0b0a153425c8b310b8a2a5c16b87808073014c02780db016e0f1424185cf00a22c5c44680390d01014611b88c5129a01c404f84ad00a2258a06dc3c50906051407f81d7047e374407d8a7902cd033e3fa84ad0845032e5ad80ca816f0f140298483009e02dc34088e3007300e42c3894b12a229e45f1893081972c5c45787ef0502033414b40b780a622345988ae1169e0b0458b92370f0e0304005896280a319e41e28483094639b421480a90e51013e029822700a204340db810904aa02dc02780cf01f20494001829505b2153408888a3113a22a45f48a990e9e2ce436080cd030a077c0d282750f6102de086813700b7087c0eb826f1089014602982270792014409888d9133a09542c282590d022234449888b112e2b845a78b1714922a2c3a781d113160d1402780cf1376276421984e7074e171439880b504d6016c32b827109bd0146029822701b6013c11a88931492033c028812b0252085c294817280a3033c113804f046a22545a083c307921884028823122da032c05b80d58b0e16144a740cb8196058205bc88b1532224c524888d1f4a03540bc80290a9a17e45d38fab016d00a6014888c82c308d444a8b41046245b444b874f11162a644498a49111a2d3c4c789b31276095414380cd174e3a943a540518cda014206ac893149222344508028819f013c1e1866d02ca033c330404f844e0f0c222816108d203542228483009d036e02982270792188406d8235111a2d3c076820f0b3a22345a78787162e00a44be40db80a611a411383c30cda39c4241806f01ce2d6c0e98255193e111406d81e70f8a2d3c509888d02c24a4c6bc843f12610af64ce89bb13161614219853c846b1a0434180cb086619c2107c88d11262c5c524897912fa01d42948982841b04741068536814b049c19884b51875014e09f89d11ca20af431089a30266233c4c0895704aa2d8404f858704b22234449888b112e25b425c84bb09622b845a78a4915321d3c0e88287019a0c3c4e4888700a61a344d88f5d05220292029c02b00a503ee12e820e80a70f1479f80fb1e7e014c5418197051a08d2160c145162e25ea15ec2bd027d027e0bd809e857b27441e48621057a0fac341888d1126222c5248a990266233c4d88957050e098c01485870a9a02dc5d342bd8266233c4ab8b61166209fc06b42bba4ca1d9213fc3c1184d06f61e0866d089620f49b541b9807225920a7c4770e3a1114285844f029e0ed41bb82e282cb0f0c2348013005605fc0b240d58cf211141e08469090606e453c84a3015639b201ccb170fa606f42b4827e8033006406a400f803200e2003c007001d064600c819081bb006406e40c38032030a15cc01918010ade00c84ca856b001c25342b1800e1332155c0191645031600380c480e3001c03840b7803202da151c01905890a7600c85f4850b0064142429b8032105a14cc01915390a5e00c887a85230064301428780322c9a13ec01915dd09ce003935884db001c383426b80322a02132c0191871098e00c8b9284c300645be425f8032127212ec0070755096e00c8d8084b300645724257800e290a129c0071421093e00391aa849b001c93e4247800e103a122c01922d5090e00c8b808483006496b4239800e2ad2117c019099d08b600c92768457001c204422980323722111c0070631087600c889880b7006402d420f800e083a10bc00722b9084600391a083b7001c0ed41d3800e074a104c01918e1064e00c8192840b001c8e941ff80323c8a0fcc0190ebd07de00c887c83eb00647e841f3803240520f5c0191d2d06a600c81a883c700647b941e1803239920efc0191f2d077600c8d0683a300644fe41cf80322bea0e5c0190e69071600c8b1e838700643b841b1803219620d5c0190ed9068600c87f6833f00644484197800e344a0c5c00711ad062600c86ea830b00643764155800e05520bec019091105ce00389d682d7001c4ba410d800e0432085c0070215059e0038946828b))) (q (q (ReplayFast.packedGroup 6 0x2cc40178255050e0a240ce876504fe4992034c0b10072014425882550486096421c867080172634005858518d1019e029844d0b2a0e94013800f00d205c400f831105c22a0c03880fb00a6089c03a84b10762019c3e086810103161c49840759192047a038c67921e901a6029802700e201a407d407180a6003c0588227004e01441d880670d02161c4608401129601a633c80a704322a0c145820a80cf12c44468ae108c10146464895104aa161c5b08259111a222c44b84b5169e2a643a7828707ba0204078400b9192002c4b3404d9006005c0bc8e630af100be8748ee480572f5c54d8188804f014401381610261009e0158027005e04ac2c28d88805f009c015823f03ae08140c5800f00a6089c0a283b10099009e0158027026a003c0298015162e10ac44688af0d02019c034802f008f011c28680a9247501a658b888d01121a02033cb17115e005412a82e9044e019c8148b17115e00540eb828116a2125c41c844109623d8c12088a3114e0024034402b804e003c029862101fe2314015809b009e01c434083c1088a2cc46148b5b0ec9016e286844d0a91009e0138051821a04dc02d81b6804f003c01384ad00a201d407f812b03ae1614055814507623d5c21c81f5111a153c5538b4f07aa0f5c15f81c1037502ae0298b47004d01d60288027001e01d4029409b8b0a25e203ac4ad1b8201d2044c585037101d63108b47009d014601384ad00a204c46e0898a80a3014c113800f00ea062c07f814503ae0ec4102823f009b013415482a700a2075c3408a51111a222c03b825b15321b440d4407580a6009c256800f1b8200aa034cb17115e0a04034855a80cf02c421e806680d320c43be81d71c9611047498190804f003c013806900ea0af4098407580ea01ae094806b025501d60388b17111a22bc340802f9c021614017407192fa25e4035c0f5178a30da034c02700d204c44c5899d162e16149464069804e003c034818b01fe081409581d70b0a1a04446888b0fbe2a6411580a116a20a0407980630ab501a6013800f0c4201a40278b17111a0354340406984aa003c029866d1ce201bc13f8c9f16b6079c12087c50f9e2a64544819f090211ec54881b1118a101c4b1404f918a25ec4bc823701123d5a01cc4450245009e01c8053044e003c0358027035e036c0948205032a0512013c4670162089c2ca83a5004e013c07f4027819601d412a87ef004e09bc7a785cf21d23e5201cc053089a089c007803900d2068c0984069844e01940eb804f04aa2c5c44686810d06019c25882b70aca4212033cb170fde075c464893904de02fa032c0ff12f624d4258843d00e100e60298227001e00e4098898b135a12c41fd8c6a8073014c226800f005600e4027c1d7044e16541d28205028a08fc1d8804d25760aa40df81630a8613b460681730b9e43a429a404d8fe21fb459881c315321a042b28f068073014c007802b04aa2c5c457803909da380201cc44d074a150c0b1816f0072361432e8f81006900e658b87ef16b60aa2015c22701fe25ec12a84b110460962013c027162e1fbc44688af0d0618dc13792bb05523c1c30081c5037e01942f28dfb0405009e462897b12fa01344c1400f809e00e4007810d026e06dc070802701f20ebc200811d0056000c14a81d1113a2a640c28267046608ec07e811a8057173c015818f1d29009e007810d04aa06dc01c805307fa120c1e28165024a000c14a854d03a2009c45287ef115e219406681850312044c13b80ec804f2b844308c3b022612b4282400f8072013c00789ad0262236412a802713762dfc291842f17ae090c0ee888d112e12ec5a7874f00ce27642a683e91ece09143be81d900c20b6c24f8f37028e3d7404d40678b7618842ce818f0b6e1834443832b150635bc01a82672179009e029813b078a120c098825511b22b845a78461095a126c01589d90a9a009c53c80c11292267403e8c230159009e5a7813112ee094c0ea83cd1ecd003e027819b001e009a026cbaf085e2f5c0ee888d11162cc42e28ae104be1dec3b24027804e062c0a28129049e088c0b98bd7039e1534449888b048a07fc5248a9903b20a1c13180bb0d2200f42c387a71671009e3108027034a095444688931116225c5988aa715c22d3c4308a4915321d3c02e81f703a2118414380cd00160d1402685f919ae338c1f4812707de1e943da80dc809b18dc4d988870396097c14e80b1034d009e31088c9133e2694013803f84aa2234449888b112e2b845a78a4915321d3c0e8846119ae077c1438263068a00f439887c3023204540f3804d03b2161c05d400f87fa066c027800f028a085c0b9854d007e04ac2c28f570872082454b888b05ae2a641438153174900fe029803f16c2040a01fc48311162a645c88ba502d6099c33c80690019003e1e280530906066c01c8215009e02ac01f80671eae1a0c4ca822104aa153453c925b12ca22bc0ea800e80cf0f1424183fd111a224c44588951662033c5708b4f10c2292454c8b4114f207dc110916d048607441438765095a12e42518315039615342fc8cd719c6049c090873900cd072e7ae8940807f014c027819b0156072c340868317c6161c4988255089a0e94241806903a617e401f82751295074e46883cb12dd072e029804f0072066c05583fd042a223457080cf0182) (ReplayFast.packedGroup 6 0x18dc0ea80151946223201cc00d0016000498d8021000a0954008888d11c6075c34180158c6e15345b082b712a100465708f630581003600f80010042002c113800d0c424c6c00a80390021005601081ef000a09541188683111a224c4458897162e2924545874f130625e44be8935013615342738529076e024c152400d803e0004006805502e9003600f800b00024c6c0108255001a089c00a400d844e003200ac68303ba2234449888b15c22d3c58b8a4915160ae43c3898312f225f44a6809b024e0b6453b8cf521e613cc274400d801a2c5c446823480170004005801f0e3a0e5407f823f010e4c6c0b980210a9a00540a283b102bd0056000801f0e3a0e542858675044e11140a783e725ee0b8a005c001003e1c741ca850b0042002c02392f70096005411083a5027a016c0a88a3a809700042858675044e11141d9404780021c741ca850b004211dc0158045002b0054032404588560884614813c80570004113814e8017000400f871d072a0954285931b0042433464f802b0c42002c0278b17111a1a0434183050a9a0adc03d400b801642fa015c0010a161c741ca90cd25ee114433a82270765007e000931b003e0fac341802b004204a40b983b70a9a03ba015c3eb0d062234570802113924c4c22b82b9000a17141a5896d014a075401583bf01bd00ae0ea8bbf0c2d007e099802b00020084310801f04261a0c4468895168245b431c89a2803f00ac000931b0042011400f804b0b2a111c03982c902ba04bc18983a1056901161e0800526222234341868108563a040c1402b800219d498d8021008e01140b58173020607542a6858702f62d84077889311160ec45248a13028a00ac94b4045808e000498d8021008a27244b681d504aa153415b89a2808b011c000931b00420114025c9c901aa1a044468ae1169e115c15c896d03aa29f426d83e8808b1654022404780024c6c0108005008e05cc07f8103047e15340eb858716c203bc52883b100de05140398248808f00040029311111a0a0a022c2c9037900f62c2827c807308c42a680d50d0a2234449888b15e2202c5248a8b00720edc10d8ca313fe0754279893312ca252c16c804c8073263c4b4893b12a605ec84f4011936625bc4ca8011128100c60ea85fe805f0434087889d114a219410f811d026e15341a9828505260efc1de86d104f500ae0fd82cf01162b32013c5ff0205003e086821f01b22f7c070400d95d225e2005c4ad04c900060078053004e000408681b704aa002c2e7800d01f213c41db802b01c212c441386490bca22742d887bf062a05f2015c137021a06dc07c83b70802047427885cf04aa0854113810905b200bc01580d904622f240e780af105620b413b8b4f0fc622c47528fbd03f2179470c402b851a11740b680a32176020c12b81590e1200d2006c5cf026e043400680e10762192420088a3023a2dc40158729008e10ac2288f6100fa0362015c5cf0c1a012c7c08f6f065e16da006c137021a19b41e08bf5023a027c0a6400b826e04340928003052a15340e888a5113a219454c822f06a6044c1ee8ce3174a06b418f847d0ab601842424001801e1884005800d006200ac29f8243096200044d6403180d604c2015c621005623644dd899d04aa0edc2c282d9086630dc12c81dd111a224c4458897096a12dc5a78a4915161d3c53b8b7309e600c42ad85b5007a13a41a68871024e1a3402b403184aa139c0d9868d110d00ae1e48621000208c4058802b0469000612a86830486077444688931116225444b8b31005612d425b8b4f10162a645a0874f00022d44143815b033a1fec40b833100520e4c018898f03da02f4161402b84aa2234445889715c22d3c54c874f057211840e8828907ba0a1c0ad84b50f3206d4198400d8016003c0298227001a04c44dd8039135900361138037001a062c0948223028a13c40ca81cf056200ac13b827905b615ac2ad806103fd00e62178044801b1884113800d0c922b8c0d2400d933e23244a8805116c22ef42fc80288017003c02983fd001a1434005813104aa00e44ce85850d02096444684ad09622d3c4d6866d078211140738068807300e409840458962090a005c071008a003409a8027001e014c005818b025605142c283b108720cec7ab888d11162a9c5a78a9900462d44143815b0ab60cc4128806702ce114402380fa80cf1d340968b6280170354340888d15c219240058051010a019a038c053001a11141e08c290cda01141fe80d501f61a044468ae1169e095423084ad0f122eb2022c053001a009c038804501f605c4033407180a6089c0068027001e0954022817100ce01d425883b104b21f0404040678cf202a41468206808b11341d2850d02da150c0cb8044801b0ff40078053001a04c412a8067133a16143408259111a12b42588b4f135a19b4222827f00d32eb4037825280cf04c412a800f00a600e611389ad09620fec12c400d80ce003c02980d500d21a040c5812b020603ec44688931116225c5538af115321d3c14383dd02b61e64006814508720cec011833104a2071c1568e1502d1003633c8039005e085c0c28267001901a606a862100d21a044468893111622545a7880b15322d045a88071044245b431c895100a2263412a828707ba200c75285b505a61b42038c0d50d02222c54c888d169e)) (q (ReplayFast.packedGroup 6 0x4dc00a88a3113a1f245f48a991a0209847d582a30ab601840f380770c750056003810d0002045c0db814101f217bc12a813703ee204400a8357002e22c43e48be91a02009200bc2611f560a8c2da400f81c2000408b810d04aa003c451889d11522dc43e48be915321d3c06680d10002045c2f7818904c20ff40f7810d04aa04dc0a0801709620ec45a885b50ab600741a68d9700fe195403082af07b500762ad82250b8e00c40f187b10085005e1fe802709fa0364148865516c5003e070810d04aa00040888649001e1402005c007036e000408b85ef0006055413f80f9002e22bc068800a802f00040c48fbd09da0f0c234808f0946126c85787030a81002e1e4810d15c22d3c23080d3021a000408b8ae103a2171c2308b4f028217bc12a81370e620d341ab84f11e6220d4458882d17d2340403081e700c63a9402f8de70302110a003c001000e002c09889df12ee15fc734400b802e001c00582550bde15fc4f88141053200741048259111a224c13a8277097212ec5a78a4911861ce47618572803b09542bf89f102820a6412c888d1126222c44b827515c2292454c874f118600742e381d0802f001c0008032800f000c00080070262277c46c857f13e209544468893112e09645708b4f162e29243a781e103a2262c8b485c70026005c4d684b10976003c00f89ba804b01843eb40178002277c09882550afe09644f8888d169e09fc4dd80d30002277c4f88893149215fc46c813104aa096444b874f111a2b840f081d10b8e004c6808b4f00f20d5a009cd6706ca04541a640078002004c00b818b027209cc0a28007004a030c0944025800204e414c826707fa19e40128e8502cd0096000813913e2222c54c8893149221e44468b4f154e0a6413b81490afe10f403e802d004a00a412881ec804b10f40a4819909862a4c14f8343004900b66cb80230caa0a4427e40298292062c016834d0e7221b42da8c090b9a02ca00bc01303de005c01a89f1006a223457081e1112e1d3c4458a99112629245a78b310afe095423081d105120d1400e80290f0100d600088d3134e44ac4da8041039e2f5c5d78243111a222c44b8b3109762d3c54c874f0f02098c143829d09d23d748054017802e27c44468ae103c2225c3a7888b1532224c5248b4f03de15fc14c825508c207441448345003a1dec014cec30521005e00084190002004c4d38003111a2b845a78649004e3d744a140138006000400b813904e627c414c8007112608142768a4904fe04a427883c308d2023c108849b0036004c07e811b1fbd005e1e481ef002e095401489f1111a224c445889715c22d3c5248a990e9e078423081d105120d1400ec255019a09842f7857f01e2007439881cd05f900a600088d3136a256c20c80290b0e17e402c84f1007d00760788731016a195415082910f61005e3368003000205541e08445007200dc00e4003827e274400180170017000412e800a802f00044e88003006627c44468b31169e002406b40038002274401a83eb02661a0c4458a991362000c44a8b4122da225c3a7889310f2272c26885a312ae24fc0ef81f3039a005c7648156806b000c13f89d10266084c3418895168245b44458a99112629244468ae1166200d40e881e10afe171c4d1893f1e821e0432a8290806f057485a8072800707bc4e8803b026600dc01a800100060ba453183eb0d06222c4468ae1166226c40e881e10c9e0c242e38781134500de1e4800107d61a0c44b874f11162a2c4498879111a2b844e889b1007a00d401b899303c2233c2d180e9039a3b2c12182fd110900f60008683112e1d3c4458a99112621e417488cf139613442d1895703be38ec0e6824305fa055a01dc9d1007204cc4ab858700021a04446889316622b8443c81d1006a07842e388cf0b46268c765820906c61e0201cc0011b0e13b4124803904e6001a01cc15d095a041c2be825504b1000e00189a2806f274401a800114c626c44c983eb0d06222c54c80b904c2041201ac001139500c62e3838f199d00be0eb824b0481005e6ce88951682224c578888d15c2163421b8035002e00bc0638463022a04640fe402f91162a641518017006200bc1a6888b1532224c57880990b6a34640f58048805f1a0c44a8b4109f600ba01ac1c91c2900c62e3838f05360d041f2402f9be60aaa015c17b111a222c41981a1142617c408081fa804f0f142418a78801f061c007400980122b2c461401f9a020d5c03081e8801f120c1e2849b01fa003c01a401583c220440fb834c8027004c0bf8a82801b0004002800c801f0f14072400d930a256c2c38dc280170a6409c400380020fac341888d154e017457081f711162a6444988790b4626c44e584d11716078401d80948003002c086825500024c6c09285070042153400180f9076e06ac1c1400380024c6c0058125021a09540018507004219d409f871d0a1605d4006802f25ee12c402580e0801b000433a80210016003409f81750a161c7423b802b008a003a006c0010cea002c08682552636000c09285070042003438e8175219a087c08e802f162e09a425887d3172a389c070400d827e002e0058001003e4c6c010800d025205cc04383b70a9a00f409582270446009a006c6210002008498d800b001a00e401b8015012226944b3803112a1005612a80370672) (ReplayFast.packedGroup 5 0x18021000a001c0868255023a0754000904101c100060038001022e03440028007023a04341838007000600140868001022e04740ea8021001603e41db8255026e07840e884610572171c1ab83310012042416c800d0a9e18ec04b8c030f8a284c545874509de1052006c1c304521fc40094009800e000c010810d0002074428085bb00122bfc0a185b7228a0cbc11c8232801300140038001031a0432003c003000a001c00081390afe00840048145076227c4008801b02d6107411f80ff047a1382003c00304aa00240028021000e15fc4f88259111a12c45a7883b12cd0026002800300420004004818b027205ac4f881d5001604a41db802b02050026003800304aa0014010857f13e203ac12c888d1126225c25b8ae1169e29243a781e103a200241ab80130016079432a81d500c222fc2b9400780023eec00080051cd225c2002c0070002045c068801500060084003800d01f20edc00081250a0e00140ed854d001d00560018005000e043410f859d1b7e001c0868001022e0034001802101f2075c58b88550fde095409b81e103a2118415c85c700260cc468087b50ed2064c6de87e0801f06ac44e400d800e000408b80d10002001c0868003004209fc0708649114a219443c8117026e003428081250a0e00140f885e7043a4694064807702950036001800d0a16001c0078177043d003e0008007021a000c010827f01c21924454874f113a2a2445187c90962045c12a813703ae366401780a116c601dc0c8879d001e0532006c001000e0434001802104fe038432488a510f2045c08584a90a02027409240078006001c006823d047e3afc07f400d8002001c09c800313e222345538021001a051400a8223004604a44458a8b14ee15fc1d880110036167444b874f1126292443c8b4f031619dc0f786e5002e03fc1478fe1018a179486c81350fca01b432a92430031005e00189f1112e1d3c44687df169e00840eb80a1011a096c07140158006000400381390afe27c4010800d028a0ec400884a90216142c00a817701fd00560008007056604e2008c8931492000c000826d049a091c2b780ee801f07341734007800e000c12a800d004227c444680050021003600180210002001413f800d027203fc09489f1047e075c1db888d14d60682006c27f00060014003800304aa00842bf89f101d609644468893112e12dc5708b4f162e03dc524874f03c20a244be801306ae340403c400b9bfa000a003c00d0007001c0868137036e083400381b70002045c001800b01c202dc10f800f01a2001c07c81b70002045c2f7810d04aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307651 : (runProg 6 (evenMask 217) (s2307651,get4 s2307651 0) p2307651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h32 h48 h51 h58 h59 h64 h81 h82 h114 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2307651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1354,Z2179,Z2821⟩,⟨⟨Z443,Z3837,Z443,Z443⟩,Z1549,Z2280,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3985,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1835,Z2409,Z3247⟩,⟨⟨Z958,(R Z4082 u48 48),Z958,Z958⟩,(R u71 Z2000 71),(R u51 Z2653 51),Z3432⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3708,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,Z1442,Z2218,Z2859⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,(R u32 Z1590 32),Z2320,Z3102⟩,⟨⟨(R u70 Z664 70),Z4007,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1874 u5 5),Z2430,Z3302⟩,⟨⟨Z1110,Z4114,Z1110,Z1110⟩,Z2049,Z2704,Z3475⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3742,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1483 32),(R Z2245 u48 48),Z2906⟩,⟨⟨(R Z550 u28 28),(R Z3905 u84 84),(R Z550 u28 28),(R Z550 u28 28)⟩,(R Z1716 u50 50),Z2356,Z3168⟩,⟨⟨(R u7 Z700 7),Z4027,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u6 Z1923 6),Z2482,Z3325⟩,⟨⟨Z1164,Z4136,Z1164,Z1164⟩,(R u121 Z2093 121),Z2757,Z3545⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3803,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1528 u86 86) u90 90) u96 96),Z2264,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u125 125)⟩,⟨⟨Z575,Z3949,Z575,Z575⟩,Z1777,Z2376,(R Z3209 u125 125)⟩,⟨⟨Z735,(R Z4047 u84 84),Z735,Z735⟩,(R u7 Z1965 7),(R u114 (R u82 Z2587 82) 114),Z3378⟩,⟨⟨(R u26 Z1275 26),Z4165,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z2148,(R u114 Z2796 114),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3654,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1372 u83 83) u89 89),Z2188,Z2834⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3854,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1560,Z2297,Z3084⟩,⟨⟨(R u6 Z635 6),Z3991,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1846,Z2413,(R Z3258 u125 125)⟩,⟨⟨(R Z976 u28 28),Z4088,(R Z976 u28 28),(R Z976 u28 28)⟩,Z2005,(R u51 Z2657 51),Z3437⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3716,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1450,Z2222,(R Z2880 u64 64)⟩,⟨⟨Z519,Z3879,Z519,Z519⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2327 u125 125),(R u57 Z3110 57)⟩,⟨⟨(R u70 Z673 70),Z4011,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1881,Z2462,(R Z3313 u96 96)⟩,⟨⟨(R u7 Z1120 7),Z4120,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2060,Z2721,Z3508⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3750,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u26 Z1487 26),Z2252,Z2910⟩,⟨⟨Z554,Z3917,Z554,Z554⟩,(R u114 Z1733 114),Z2360,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4031,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u70 Z1938 70),Z2486,Z3333⟩,⟨⟨Z1176,(R Z4142 u48 48),Z1176,Z1176⟩,Z2117,Z2768,Z3566⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3811,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 Z1535 32),Z2268,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z579,Z3959,Z579,Z579⟩,Z1799,Z2380,Z3231⟩,⟨⟨(R Z761 u48 48),Z4067,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u7 Z1973 7),(R u51 Z2601 51),Z3385⟩,⟨(R (R (R u26 (R Z1293 u18 18) 26) u28 28) u58 58),Z2157,Z2808,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1423 u84 84) u90 90) u96 96),(R Z2194 u59 59),Z2841⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,Z1575,Z2304,Z3088⟩,⟨⟨(R u6 Z644 6),Z3995,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1850,Z2418,(R Z3263 u125 125)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4104,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R Z2033 u48 48),Z2667,Z3445⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3722,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1475 u85 85) u89 89),Z2227,(R Z2885 u64 64)⟩,⟨⟨Z527,Z3883,Z527,Z527⟩,(R u1 Z1653 1),Z2335,(R u57 Z3117 57)⟩,⟨⟨(R u70 Z679 70),(R Z4015 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1901 u69 69) u97 97),Z2467,Z3317⟩,⟨⟨(R u7 Z1127 7),(R Z4124 u48 48),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u57 Z2070 57),(R (R Z2747 u113 113) u125 125),Z3514⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3763,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 (R u26 Z1492 26) 32),Z2256,(R u57 Z2925 57)⟩,⟨⟨Z561,Z3929,Z561,Z561⟩,Z1748,Z2365,Z3197⟩,⟨⟨(R u71 Z720 71),(R Z4037 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u70 Z1946 70),(R u57 Z2505 57),Z3341⟩,⟨⟨(R (R (R Z1210 u84 84) u86 86) u96 96),(R Z4146 u48 48),(R (R (R Z1210 u84 84) u86 86) u96 96),(R (R (R Z1210 u84 84) u86 86) u96 96)⟩,Z2130,Z2781,Z3572⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3824,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u32 Z1539 32),Z2272,(R u121 Z3028 121)⟩,⟨⟨Z596,Z3971,Z596,Z596⟩,Z1812,Z2394,(R Z3235 u64 64)⟩,⟨⟨(R Z786 u96 96),Z4073,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u7 Z1978 7),(R u51 Z2613 51),Z3408⟩,⟨Z1334,Z2164,(R u51 Z2812 51),Z3616⟩⟩⟩,⟨⟨⟨⟨Z162,Z3690,Z162,Z162⟩,Z1433,Z2202,(R Z2854 u115 115)⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,(R Z1581 u96 96),Z2311,Z3097⟩,⟨⟨(R u6 Z651 6),(R Z3999 u48 48),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1860,Z2422,Z3295⟩,⟨⟨(R u6 Z1071 6),Z4110,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z2040,Z2690,Z3469⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3729,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2237,Z2896⟩,⟨⟨Z532,Z3895,Z532,Z532⟩,Z1693,Z2346,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z691 7),Z4021,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u6 Z1915 6),Z2473,Z3321⟩,⟨⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u57 Z2078 57),(R (R (R Z2752 u85 85) u113 113) u125 125),Z3521⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3789,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1497 32),Z2260,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z567,Z3937,Z567,Z567⟩,(R u51 Z1754 51),Z2369,(R Z3205 u125 125)⟩,⟨⟨(R u71 Z727 71),(R Z4043 u84 84),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u70 Z1951 70),(R u114 (R u82 Z2582 82) 114),Z3372⟩,⟨⟨(R u57 (R u26 Z1226 26) 57),Z4161,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R Z2141 u58 58),Z2787,Z3578⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3829,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u32 Z1544 32),Z2276,(R u121 Z3041 121)⟩,⟨⟨Z609,Z3979,Z609,Z609⟩,Z1824,Z2399,Z3243⟩,⟨⟨(R u51 Z905 51),Z4078,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u71 Z1993 71),(R (R u51 Z2619 51) u59 59),Z3422⟩,⟨(R (R Z1345 u28 28) u59 59),Z2168,(R u51 Z2817 51),Z3623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1369 u83 83) u89 89),Z2181,(R u51 Z2823 51)⟩,⟨⟨Z460,Z3839,Z460,Z460⟩,Z1550,Z2285,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3986,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1836,Z2410,Z3254⟩,⟨⟨(R (R Z972 u18 18) u28 28),Z4085,(R (R Z972 u18 18) u28 28),(R (R Z972 u18 18) u28 28)⟩,(R u71 Z2002 71),(R u51 Z2654 51),Z3433⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3710,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1445,Z2219,Z2862⟩,⟨⟨Z506,Z3876,Z506,Z506⟩,(R u32 Z1595 32),(R Z2323 u125 125),Z3103⟩,⟨⟨(R u70 Z667 70),Z4008,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1875 u5 5),Z2432,Z3304⟩,⟨⟨(R u7 Z1113 7),(R Z4115 u48 48),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z2051,Z2706,Z3500⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3743,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1484 32),(R Z2249 u48 48),Z2907⟩,⟨⟨(R Z551 u28 28),Z3909,(R Z551 u28 28),(R Z551 u28 28)⟩,(R Z1718 u50 50),Z2357,Z3178⟩,⟨⟨(R u7 Z701 7),Z4028,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u6 Z1924 6),Z2483,Z3327⟩,⟨⟨(R u32 Z1168 32),Z4137,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u121 Z2096 121),Z2761,Z3550⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3805,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R Z1529 u86 86) u90 90) u96 96),Z2265,(R u121 Z2973 121)⟩,⟨⟨Z576,Z3951,Z576,Z576⟩,(R (R (R Z1795 u67 67) u97 97) u115 115),Z2377,Z3210⟩,⟨⟨Z739,Z4063,Z739,Z739⟩,(R u7 Z1967 7),(R u114 (R Z2588 u113 113) 114),Z3380⟩,⟨⟨(R (R u26 (R Z1290 u18 18) 26) u28 28),Z4166,(R (R u26 (R Z1290 u18 18) 26) u28 28),(R (R u26 (R Z1290 u18 18) 26) u28 28)⟩,Z2150,(R Z2803 u86 86),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3656,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1374 u83 83) u89 89),(R Z2191 u59 59),Z2835⟩,⟨⟨Z474,Z3858,Z474,Z474⟩,Z1571,Z2299,Z3085⟩,⟨⟨(R u6 Z638 6),Z3992,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1847,Z2414,(R Z3259 u125 125)⟩,⟨⟨(R (R Z977 u18 18) u28 28),Z4089,(R (R Z977 u18 18) u28 28),(R (R Z977 u18 18) u28 28)⟩,Z2011,Z2664,Z3439⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3718,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1451,Z2223,(R Z2881 u64 64)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3880,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2328 u125 125),(R u57 Z3111 57)⟩,⟨⟨(R u70 Z674 70),Z4012,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1886,Z2463,(R Z3314 u96 96)⟩,⟨⟨(R u7 Z1122 7),Z4121,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2061,Z2722,Z3509⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3752,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u26 Z1488 26),Z2253,Z2911⟩,⟨⟨Z556,Z3919,Z556,Z556⟩,(R u114 Z1736 114),Z2361,(R Z3182 u64 64)⟩,⟨⟨Z709,(R Z4033 u84 84),Z709,Z709⟩,(R u70 Z1940 70),Z2487,Z3335⟩,⟨⟨(R u32 Z1178 32),(R Z4143 u48 48),(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2121,(R Z2776 u50 50),Z3568⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3816,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1536 32),Z2269,(R u121 Z2978 121)⟩,⟨⟨Z580,Z3961,Z580,Z580⟩,Z1800,Z2381,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z769,Z4068,Z769,Z769⟩,(R u7 Z1974 7),(R u51 Z2606 51),Z3386⟩,⟨(R (R u26 (R Z1294 u18 18) 26) u58 58),Z2158,Z2809,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1427 u84 84) u90 90) u96 96),(R Z2195 u59 59),Z2846⟩,⟨⟨Z481,Z3862,Z481,Z481⟩,Z1576,Z2306,Z3092⟩,⟨⟨(R u6 Z647 6),Z3996,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1851,Z2419,Z3291⟩,⟨⟨(R (R Z1027 u5 5) u17 17),(R Z4105 u48 48),(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R Z2035 u48 48),(R u114 Z2684 114),Z3446⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3724,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2231,Z2886⟩,⟨⟨Z528,Z3884,Z528,Z528⟩,(R u1 Z1655 1),Z2336,(R u57 Z3118 57)⟩,⟨⟨Z682,Z4017,Z682,Z682⟩,(R (R Z1903 u69 69) u97 97),Z2468,Z3318⟩,⟨⟨(R u7 Z1129 7),Z4127,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u57 Z2072 57),(R (R (R Z2748 u85 85) u113 113) u125 125),Z3515⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3784,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 (R u26 Z1493 26) 32),Z2257,(R u57 Z2926 57)⟩,⟨⟨Z563,Z3931,Z563,Z563⟩,(R u51 Z1749 51),Z2366,Z3199⟩,⟨⟨(R u71 Z721 71),(R Z4038 u84 84),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u70 Z1947 70),(R u114 Z2578 114),Z3351⟩,⟨⟨(R (R (R Z1215 u84 84) u86 86) u96 96),Z4158,(R (R (R Z1215 u84 84) u86 86) u96 96),(R (R (R Z1215 u84 84) u86 86) u96 96)⟩,Z2135,Z2782,Z3574⟩⟩,⟨⟨⟨Z425,Z3826,Z425,Z425⟩,(R u32 Z1540 32),Z2273,(R u121 Z3029 121)⟩,⟨⟨Z599,Z3973,Z599,Z599⟩,Z1820,Z2395,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z789 u96 96),Z4074,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1979,(R (R u51 Z2615 51) u59 59),Z3410⟩,⟨Z1336,Z2165,(R u51 Z2813 51),Z3617⟩⟩⟩,⟨⟨⟨⟨Z163,Z3691,Z163,Z163⟩,Z1436,Z2209,(R Z2855 u115 115)⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,(R Z1584 u96 96),Z2313,Z3099⟩,⟨⟨(R u6 Z653 6),(R Z4000 u48 48),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1864,Z2424,Z3296⟩,⟨⟨(R u6 Z1073 6),Z4111,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z2042,(R (R Z2698 u84 84) u115 115),Z3470⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3733,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2238,Z2899⟩,⟨⟨Z534,Z3899,Z534,Z534⟩,Z1695,Z2348,Z3158⟩,⟨⟨(R u7 Z694 7),Z4022,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u6 Z1918 6),Z2475,Z3322⟩,⟨⟨(R u71 Z1156 71),Z4131,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u57 Z2080 57),Z2753,Z3522⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3791,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u26 Z1499 26),Z2261,(R u121 Z2930 121)⟩,⟨⟨Z569,Z3940,Z569,Z569⟩,(R u51 Z1760 51),Z2371,(R Z3206 u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z4044 u84 84),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1952,(R u114 (R u82 Z2583 82) 114),Z3373⟩,⟨⟨(R u57 Z1229 57),Z4162,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z2142 u58 58),(R u114 Z2790 114),Z3579⟩⟩,⟨⟨⟨Z434,Z3830,Z434,Z434⟩,Z1545,Z2277,(R Z3050 u115 115)⟩,⟨⟨Z610,Z3980,Z610,Z610⟩,Z1825,Z2401,Z3244⟩,⟨⟨(R u51 Z907 51),Z4079,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u71 Z1994 71),(R (R u51 Z2620 51) u59 59),Z3424⟩,⟨(R (R Z1346 u28 28) u59 59),Z2169,(R u51 Z2818 51),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3652,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R (R Z1370 u83 83) u89 89),Z2183,(R u51 Z2824 51)⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3840,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1552,Z2287,(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3987,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1837,Z2411,Z3255⟩,⟨⟨(R (R Z973 u18 18) u28 28),Z4086,(R (R Z973 u18 18) u28 28),(R (R Z973 u18 18) u28 28)⟩,(R u71 Z2003 71),(R u51 Z2655 51),Z3434⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3712,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1448,Z2220,Z2863⟩,⟨⟨Z507,Z3877,Z507,Z507⟩,(R u32 Z1601 32),(R Z2325 u125 125),Z3104⟩,⟨⟨(R u70 Z668 70),Z4009,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1876 u5 5),Z2433,Z3307⟩,⟨⟨(R u7 Z1116 7),Z4118,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2054,Z2707,Z3501⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1485 32),Z2250,Z2908⟩,⟨⟨(R Z552 u28 28),Z3911,(R Z552 u28 28),(R Z552 u28 28)⟩,Z1730,Z2358,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4029,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u6 Z1925 6),Z2484,Z3328⟩,⟨⟨(R u32 Z1172 32),Z4138,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u121 Z2102 121),Z2762,Z3563⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3806,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R (R Z1533 u86 86) u90 90) u96 96),Z2266,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z577,Z3955,Z577,Z577⟩,(R (R (R Z1796 u67 67) u97 97) u115 115),Z2378,Z3211⟩,⟨⟨(R u32 Z745 32),Z4065,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u7 Z1968 7),(R u51 Z2595 51),Z3382⟩,⟨⟨(R (R (R u26 (R Z1291 u18 18) 26) u28 28) u58 58),Z4167,(R (R (R u26 (R Z1291 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1291 u18 18) 26) u28 28) u58 58)⟩,Z2152,Z2806,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1411,Z2192,Z2836⟩,⟨⟨Z477,Z3859,Z477,Z477⟩,Z1572,Z2301,Z3086⟩,⟨⟨(R u6 Z641 6),Z3993,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1848,Z2415,(R Z3260 u125 125)⟩,⟨⟨Z1013,Z4102,Z1013,Z1013⟩,Z2017,Z2665,Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3719,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1453,Z2225,(R Z2883 u64 64)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3881,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2329,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z676 70),Z4013,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1892,Z2464,(R Z3315 u96 96)⟩,⟨⟨(R u7 Z1124 7),Z4122,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z2064,Z2726,Z3510⟩⟩,⟨⟨⟨Z315,Z3756,Z315,Z315⟩,Z1490,Z2254,(R u57 Z2923 57)⟩,⟨⟨Z557,Z3921,Z557,Z557⟩,(R (R Z1741 u66 66) u97 97),Z2362,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z714 71),(R Z4034 u84 84),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u70 Z1941 70),(R u57 (R u51 Z2499 51) 57),Z3337⟩,⟨⟨(R u32 Z1181 32),(R Z4144 u48 48),(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z2124,(R Z2778 u50 50),Z3569⟩⟩,⟨⟨⟨Z391,Z3817,Z391,Z391⟩,(R u32 Z1537 32),Z2270,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z590,(R Z3963 u48 48),Z590,Z590⟩,Z1803,Z2382,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z772,(R Z4069 u48 48),Z772,Z772⟩,(R u7 Z1976 7),(R u51 Z2607 51),Z3388⟩,⟨(R (R (R u26 (R Z1295 u18 18) 26) u28 28) u58 58),Z2161,Z2810,Z3614⟩⟩⟩,⟨⟨⟨⟨Z141,Z3684,Z141,Z141⟩,Z1428,(R Z2196 u59 59),Z2847⟩,⟨⟨Z484,Z3863,Z484,Z484⟩,Z1578,Z2307,Z3095⟩,⟨⟨(R u6 Z648 6),Z3997,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1852,Z2420,Z3292⟩,⟨⟨(R u6 Z1060 6),Z4108,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z2038,(R u114 Z2685 114),Z3451⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3726,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,(R (R Z1477 u89 89) u125 125),Z2232,Z2890⟩,⟨⟨Z529,Z3885,Z529,Z529⟩,(R u1 Z1659 1),Z2337,(R u57 Z3122 57)⟩,⟨⟨Z686,Z4018,Z686,Z686⟩,(R (R Z1904 u69 69) u97 97),Z2469,Z3319⟩,⟨⟨(R u7 Z1130 7),Z4128,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u57 Z2074 57),(R (R Z2749 u85 85) u113 113),Z3517⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3786,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 (R u26 Z1494 26) 32),Z2258,(R u57 Z2927 57)⟩,⟨⟨Z564,Z3933,Z564,Z564⟩,Z1751,Z2367,Z3200⟩,⟨⟨(R u71 Z723 71),(R Z4039 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u70 Z1949 70),(R u114 Z2579 114),Z3352⟩,⟨⟨(R u57 (R u26 Z1220 26) 57),Z4159,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R Z2138 u58 58),(R u114 Z2784 114),Z3575⟩⟩,⟨⟨⟨Z428,Z3827,Z428,Z428⟩,(R u32 Z1541 32),Z2274,(R u121 Z3037 121)⟩,⟨⟨(R Z601 u5 5),Z3975,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1822,Z2396,(R Z3237 u59 59)⟩,⟨⟨(R Z790 u96 96),Z4075,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u71 Z1988 71),(R (R u51 Z2616 51) u59 59),Z3412⟩,⟨Z1339,Z2166,Z2814,Z3619⟩⟩⟩,⟨⟨⟨⟨Z164,Z3696,Z164,Z164⟩,Z1438,Z2214,(R Z2857 u115 115)⟩,⟨⟨Z496,Z3873,Z496,Z496⟩,(R Z1585 u96 96),Z2315,Z3100⟩,⟨⟨Z656,Z4005,Z656,Z656⟩,Z1866,Z2425,Z3298⟩,⟨⟨(R u6 Z1077 6),Z4112,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z2045,Z2700,Z3471⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3735,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1481,Z2239,Z2902⟩,⟨⟨Z538,Z3900,Z538,Z538⟩,Z1698,(R Z2351 u48 48),Z3166⟩,⟨⟨(R u7 Z695 7),Z4023,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u6 Z1920 6),Z2476,Z3323⟩,⟨⟨(R (R Z1158 u83 83) u85 85),(R Z4132 u48 48),(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,(R u57 Z2081 57),Z2755,Z3524⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3792,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u26 Z1500 26),Z2262,(R u121 Z2933 121)⟩,⟨⟨Z570,Z3943,Z570,Z570⟩,(R u51 Z1763 51),Z2372,(R Z3207 u125 125)⟩,⟨⟨(R u71 Z730 71),(R Z4045 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1958,(R u114 (R u82 Z2585 82) 114),Z3375⟩,⟨⟨(R u57 Z1232 57),Z4163,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z2143 u58 58),(R u114 Z2791 114),Z3589⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3833,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1546,Z2278,Z3052⟩,⟨⟨Z616,(R Z3981 u84 84),Z616,Z616⟩,Z1831,(R Z2404 u48 48),Z3245⟩,⟨⟨(R u51 Z916 51),Z4080,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u71 Z1997 71),Z2647,Z3425⟩,⟨(R (R Z1347 u28 28) u59 59),Z2170,(R u51 Z2819 51),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3653,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1371 u89 89),Z2185,Z2830⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3841,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,Z1553,Z2289,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨Z633,Z3988,Z633,Z633⟩,Z1842,Z2412,Z3257⟩,⟨⟨(R (R Z975 u18 18) u28 28),Z4087,(R (R Z975 u18 18) u28 28),(R (R Z975 u18 18) u28 28)⟩,(R u71 Z2004 71),(R u51 Z2656 51),Z3436⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3713,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1449,Z2221,Z2875⟩,⟨⟨Z510,Z3878,Z510,Z510⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2326 u125 125),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z670 70),Z4010,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1880,Z2434,(R Z3312 u96 96)⟩,⟨⟨(R u7 Z1118 7),Z4119,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2059,Z2713,Z3505⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u26 Z1486 26),Z2251,Z2909⟩,⟨⟨(R Z553 u28 28),Z3915,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u114 Z1731 114),Z2359,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4030,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u70 Z1935 70),Z2485,Z3331⟩,⟨⟨(R u32 Z1174 32),Z4139,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R (R Z2112 u73 73) u97 97),Z2767,Z3564⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3810,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1534,Z2267,(R u121 Z2975 121)⟩,⟨⟨Z578,Z3957,Z578,Z578⟩,(R (R (R Z1798 u67 67) u97 97) u115 115),Z2379,Z3227⟩,⟨⟨(R u32 Z751 32),Z4066,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u7 Z1971 7),(R u51 Z2597 51),Z3384⟩,⟨(R (R (R u26 Z1292 26) u28 28) u58 58),Z2155,(R u51 Z2807 51),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1422 u84 84) u90 90) u96 96),(R Z2193 u59 59),Z2840⟩,⟨⟨Z478,Z3860,Z478,Z478⟩,Z1573,Z2302,Z3087⟩,⟨⟨(R u6 Z642 6),Z3994,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1849,Z2416,(R Z3261 u125 125)⟩,⟨⟨Z1019,Z4103,Z1019,Z1019⟩,Z2023,Z2666,Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3721,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1457,Z2226,(R Z2884 u64 64)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3882,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R u1 Z1644 1),Z2334,(R u57 Z3116 57)⟩,⟨⟨(R u70 Z677 70),Z4014,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1900 u69 69) u97 97),Z2466,(R Z3316 u96 96)⟩,⟨⟨(R u7 Z1126 7),Z4123,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u57 Z2067 57),Z2729,Z3512⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3757,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1491,Z2255,(R u57 Z2924 57)⟩,⟨⟨Z559,(R Z3923 u48 48),Z559,Z559⟩,Z1746,Z2363,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z717 71),(R Z4036 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u70 Z1944 70),(R u57 (R u51 Z2502 51) 57),Z3339⟩,⟨⟨Z1186,(R Z4145 u48 48),Z1186,Z1186⟩,Z2128,(R u114 Z2780 114),Z3570⟩⟩,⟨⟨⟨Z421,Z3823,Z421,Z421⟩,(R u32 Z1538 32),Z2271,(R u121 Z3026 121)⟩,⟨⟨Z592,Z3969,Z592,Z592⟩,Z1804,Z2393,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z778,Z4072,Z778,Z778⟩,(R u7 Z1977 7),(R u51 Z2610 51),Z3390⟩,⟨Z1322,Z2163,(R u51 Z2811 51),Z3615⟩⟩⟩,⟨⟨⟨⟨Z161,Z3689,Z161,Z161⟩,Z1431,Z2197,(R Z2853 u115 115)⟩,⟨⟨Z490,Z3864,Z490,Z490⟩,Z1579,Z2309,Z3096⟩,⟨⟨(R u6 Z650 6),Z3998,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1854,Z2421,Z3293⟩,⟨⟨(R u6 Z1067 6),Z4109,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z2039,(R u114 Z2687 114),Z3462⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3727,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1478 u85 85) u125 125),Z2233,Z2891⟩,⟨⟨Z531,Z3886,Z531,Z531⟩,Z1661,Z2339,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z688 7),Z4020,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1905,Z2472,Z3320⟩,⟨⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u57 Z2076 57),(R (R (R Z2751 u85 85) u113 113) u125 125),Z3519⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3787,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1496 32),Z2259,(R u57 Z2928 57)⟩,⟨⟨Z565,Z3935,Z565,Z565⟩,(R u51 Z1752 51),Z2368,Z3204⟩,⟨⟨(R u71 Z726 71),(R (R Z4040 u48 48) u84 84),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u70 Z1950 70),(R u114 (R u82 Z2580 82) 114),Z3353⟩,⟨⟨(R u57 (R u26 Z1223 26) 57),Z4160,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R Z2140 u58 58),(R u114 Z2785 114),Z3577⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3828,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u32 Z1543 32),Z2275,(R u121 Z3038 121)⟩,⟨⟨(R Z602 u5 5),Z3977,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1823,Z2398,Z3242⟩,⟨⟨(R Z791 u96 96),Z4076,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u71 Z1991 71),(R (R u51 Z2618 51) u59 59),Z3413⟩,⟨(R (R Z1344 u28 28) u59 59),Z2167,Z2815,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3707,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,Z1439,Z2217,(R Z2858 u115 115)⟩,⟨⟨Z499,Z3874,Z499,Z499⟩,(R u32 Z1589 32),Z2317,Z3101⟩,⟨⟨(R u70 Z661 70),Z4006,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1869,Z2427,Z3301⟩,⟨⟨(R Z1079 u18 18),Z4113,(R Z1079 u18 18),(R Z1079 u18 18)⟩,Z2048,Z2703,Z3472⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3737,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 (R u26 Z1482 26) 32),Z2243,Z2903⟩,⟨⟨Z540,Z3903,Z540,Z540⟩,Z1704,(R Z2353 u48 48),Z3167⟩,⟨⟨(R u7 Z697 7),(R Z4024 u48 48),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u6 Z1921 6),Z2480,Z3324⟩,⟨⟨Z1163,Z4135,Z1163,Z1163⟩,(R u57 Z2083 57),Z2756,Z3534⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3801,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1517,Z2263,(R u121 Z2937 121)⟩,⟨⟨Z574,(R Z3945 u84 84),Z574,Z574⟩,Z1768,Z2374,(R Z3208 u125 125)⟩,⟨⟨(R u71 Z732 71),(R Z4046 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u7 Z1962 7),(R u114 (R u82 Z2586 82) 114),Z3376⟩,⟨⟨(R u57 Z1235 57),Z4164,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2144,Z2793,Z3591⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3835,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1547,Z2279,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z622,(R Z3982 u84 84),Z622,Z622⟩,Z1833,(R Z2406 u48 48),Z3246⟩,⟨⟨(R Z919 u17 17),Z4081,(R Z919 u17 17),(R Z919 u17 17)⟩,(R u71 Z1999 71),(R u51 Z2652 51),Z3427⟩,⟨(R Z1348 u59 59),Z2177,Z2820,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307651 ok2307651)
