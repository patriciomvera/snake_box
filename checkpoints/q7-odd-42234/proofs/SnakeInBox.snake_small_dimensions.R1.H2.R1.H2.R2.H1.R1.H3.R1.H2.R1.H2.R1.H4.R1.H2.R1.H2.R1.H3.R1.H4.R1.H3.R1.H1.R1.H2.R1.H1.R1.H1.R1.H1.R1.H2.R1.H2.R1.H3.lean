import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2115876 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203907735727) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 3424615) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 105015911276699) (lf 119311441748119)) (node (node (lf 927837191354318982) (lf 8255266907) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 14630821978) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8657444897) (lf 53332555767885)) (node (node (lf 118207768879251) (lf 3326229) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688745) (lf 16107044881) (lf 62125695688745) (lf 62125695688745)) (lf 12175256455500821782594) (lf 106390194929471084095537232)) (node (node (lf 12684861595) (lf 3211577) (lf 12684861595) (lf 12684861595)) (node (lf 34638307581975) (lf 15033172040) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192777) (lf 61030211084331))) (node (node (node (lf 1089541) (lf 111225344864161882050265136) (lf 1089541) (lf 1089541)) (node (lf 3691323431) (lf 3441009) (lf 3691323431) (lf 3691323431)) (lf 103916399665325) (lf 48934106505241)) (node (node (lf 3422773267) (lf 115457101795695841518534718) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 11274616839) (lf 1417261) (lf 1417261)) (lf 97322144410151951708749891) (lf 8265136760400524181660)) (node (node (lf 84628054252196339615170568) (lf 3440925) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3557187619) (lf 131951596797976) (lf 3557187619) (lf 3557187619)) (lf 6241755211) (lf 1013430876934635680)) (node (node (lf 4228112407) (lf 3457347) (lf 4228112407) (lf 4228112407)) (node (lf 1515577) (lf 16644751446) (lf 1515577) (lf 1515577)) (lf 6107586627) (lf 131407411962027))) (node (node (node (lf 1368199) (lf 958515) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 3359103) (lf 26940786663433) (lf 26940786663433)) (lf 8523341871) (lf 1008925627905638552)) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 15033171975) (lf 12685025453) (lf 12685025453)) (lf 13758931139) (lf 69825364418639)) (node (node (lf 32437673631771) (lf 3227943) (lf 32437673631771) (lf 32437673631771)) (node (lf 6863008549520194945170) (lf 102266661453876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832738501) (lf 15906660517)) (node (node (lf 6509830175) (lf 3457359) (lf 6509830175) (lf 6509830175)) (node (lf 136901614297257) (lf 17047683198) (lf 136901614297257) (lf 136901614297257)) (lf 51133264076821) (lf 1941739))) (node (node (node (lf 1679493) (lf 7852433461) (lf 1679493) (lf 1679493)) (node (lf 128104984289445) (lf 10201636888) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833759) (lf 122610379350219)) (node (node (lf 117110136348821) (lf 3260685) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 12214255633) (lf 7449600047) (lf 7449600047)) (lf 117661570228358) (lf 140202699612319)) (node (node (lf 837756402579759250) (lf 3440943) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447603) (lf 128655075131446) (lf 103916265447603) (lf 103916265447603)) (lf 14966989007) (lf 13208364209916231598118)) (node (node (lf 3422871587) (lf 3359067) (lf 3422871587) (lf 3422871587)) (lf 34638576115739) (lf 119311307415701) (lf 8523751535)))) (node (node (node (node (lf 548899) (lf 1144046262788374702) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 3359083) (lf 12148056227) (lf 12148056227)) (lf 855787295844155546) (lf 122609976533143)) (node (node (lf 401425) (lf 1933532) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 15704563818) (lf 102815948431523) (lf 102815948431523)) (lf 11806492702015303843872) (lf 15101305051)) (node (node (lf 118209782145171) (lf 3277079) (lf 118209782145171) (lf 118209782145171)) (node (lf 7583703085) (lf 17046683665) (lf 7583703085) (lf 7583703085)) (lf 129206375243971) (lf 106390194929471083827036192)) (node (node (lf 14832378013) (lf 3506491) (lf 14832378013) (lf 14832378013)) (node (lf 93696104730989123407855638) (lf 17046683720) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1008921229322190992) (lf 61030076801067))) (node (node (node (lf 565253) (lf 132507192107241) (lf 565253) (lf 565253)) (node (lf 3691372583) (lf 3539313) (lf 3691372583) (lf 3691372583)) (lf 12685107357) (lf 53332287234073)) (node (node (lf 12013707411) (lf 17114579134) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 12214255623) (lf 3288703013) (lf 3288703013)) (lf 15235326147) (lf 69825498701915)) (node (node (lf 101715094462613) (lf 3522847) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405331) (lf 100066832859176) (lf 3691405331) (lf 3691405331)) (lf 7315529805) (lf 811043)) (node (node (lf 10805829787) (lf 3211591) (lf 10805829787) (lf 10805829787)) (node (lf 3825655849) (lf 131956025983066) (lf 3825655849) (lf 3825655849)) (lf 14295916739) (lf 1071986469458493610))) (node (node (node (lf 79791760533807327459983364) (lf 974899) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 3473791) (lf 57727649128485) (lf 57727649128485)) (lf 69823216705591) (lf 52233044189259)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 16107044871) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 123710025195727)) (node (node (lf 50031738707987) (lf 3424553) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 119858847760436) (lf 33538661834773) (lf 33538661834773)) (lf 1695823) (lf 15637979301)) (node (node (lf 6509830169) (lf 3375445) (lf 6509830169) (lf 6509830169)) (lf 136901614280857) (lf 102762089264516544363790356) (lf 15906726061))) (node (node (node (lf 918828892453732484) (lf 974935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 12080685108) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1144019321196232862) (lf 121510733373595)) (node (node (lf 1237015) (lf 3211535) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 589841) (lf 12819243183) (lf 12819243183)) (lf 48933703852103) (lf 9371954918371161129118)) (node (node (lf 1286173) (lf 3375413) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 12482838586) (lf 103916265447573) (lf 103916265447573)) (lf 16040714443) (lf 1908841)) (node (node (lf 11208532131) (lf 3539291) (lf 11208532131) (lf 11208532131)) (lf 94902964506261946789871642) (lf 972894631594852500) (lf 69826572574767)))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 3506539) (lf 12148121765) (lf 12148121765)) (lf 4094124085) (lf 999917878962077846)) (node (node (lf 1450129) (lf 15839494332) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 2031749) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 14832853149)) (node (node (lf 7896026205551489900678) (lf 3473689) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849705) (lf 100065759117336) (lf 132503030849705) (lf 132503030849705)) (lf 129207314800843) (lf 123710025212065)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 105015777091735) (lf 128657088397396) (lf 105015777091735) (lf 105015777091735)) (lf 1728595) (lf 109411845445267746617638954))) (node (node (node (lf 1613957) (lf 8892402629997261095088) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 3473779) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 136904298930391)) (node (node (lf 14161207443) (lf 8658083953) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 589831) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 53332690001951)) (node (node (lf 119309428007063) (lf 3359011) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550840499) (lf 117659019165736) (lf 12550840499) (lf 12550840499)) (lf 100344827939109294114947140) (lf 1859779)) (node (node (lf 10671579287) (lf 3424585) (lf 10671579287) (lf 10671579287)) (node (lf 3825639449) (lf 131956428636256) (lf 3825639449) (lf 3825639449)) (lf 14430134419) (lf 62129722712141))) (node (node (node (lf 368645) (lf 811091) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582308) (lf 1105925) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216672799) (lf 52232909840411)) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 17046683655) (lf 3288719399) (lf 3288719399)) (lf 5302198343) (lf 140202833862871)) (node (node (lf 102815008792731) (lf 3162411) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661720085) (lf 16644472884) (lf 33538661720085) (lf 33538661720085)) (lf 5302214727) (lf 127558517031076)) (node (node (lf 725166411895472272) (lf 3490133) (lf 725166411895472272) (lf 725166411895472272)) (lf 1116994424628740248) (lf 102762974726248130400518164) (lf 16175177901))) (node (node (node (lf 1433745) (lf 16712007896) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 12483338298) (lf 1400875) (lf 1400875)) (lf 8657559613) (lf 990912328639266970)) (node (node (lf 47830836387863) (lf 3326223) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 14362001425) (lf 16040452267) (lf 16040452267)) (lf 99135754491495030974873608) (lf 53332690051161)) (node (node (lf 4093911069) (lf 3506485) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571348) (lf 123157785346106) (lf 846777897163571348) (lf 846777897163571348)) (lf 8781650092566125297862) (lf 62129453998121)) (node (node (lf 12013854883) (lf 3408225) (lf 12013854883) (lf 12013854883)) (lf 94905178124557991190806554) (lf 52232775720983) (lf 69826438324303)))) (node (node (node (node (lf 1335443) (lf 70926084186161) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 3342701) (lf 30239321546787) (lf 30239321546787)) (lf 33539064504349) (lf 48934106603593)) (node (node (lf 1812111379) (lf 115457138711704186634747966) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 1105937) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 15101305037)) (node (node (lf 31338296188951) (lf 3195163) (lf 31338296188951) (lf 31338296188951)) (node (lf 1080961229026295952) (lf 117657945423896) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1053962173398221003) (lf 8302034753247350751392)) (node (node (lf 6375612447) (lf 3473729) (lf 6375612447) (lf 6375612447)) (node (lf 855785096552530070) (lf 119861129461846) (lf 855785096552530070) (lf 855785096552530070)) (lf 5704933395) (lf 131407546245323))) (node (node (node (lf 319495) (lf 974965) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 3449251) (lf 819750800901554310) (lf 819750800901554310)) (lf 8523341883) (lf 123709622493337)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 14362001415) (lf 11611234469) (lf 11611234469)) (lf 46734143692867) (lf 69825364451415)) (node (node (lf 7969822186296669536392) (lf 3195173) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388643) (lf 131952670539816) (lf 12282388643) (lf 12282388643)) (lf 15906480331) (lf 15906709731)) (node (node (lf 14966579351) (lf 3162443) (lf 14966579351) (lf 14966579351)) (node (lf 101717107974313) (lf 16644915306) (lf 101717107974313) (lf 101717107974313)) (lf 1744981) (lf 16175177963))) (node (node (node (lf 1417361) (lf 1859795) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 1187845) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 104576584825608357357895706)) (node (node (lf 117110136283283) (lf 3227913) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 11274616849) (lf 4228243499) (lf 4228243499)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 102815008776339) (lf 3309867) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568025198314593337364) (lf 116560447045686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7449862223) (lf 7449665575)) (node (node (lf 2617548835) (lf 3424599) (lf 2617548835) (lf 2617548835)) (lf 34638710399027) (lf 121510330785989) (lf 7584211051))) (node (node (node (lf 1695879) (lf 136904768684216) (lf 1695879) (lf 1695879)) (node (lf 58827026554915) (lf 14228168788) (lf 58827026554915) (lf 58827026554915)) (lf 4094042145) (lf 53332555817037)) (node (node (lf 84022336846697872777953286) (lf 3178773) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 15033171985) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 53332555800609)) (node (node (lf 6241624093) (lf 3424567) (lf 6241624093) (lf 6241624093)) (node (lf 1499191) (lf 139650460008506) (lf 1499191) (lf 1499191)) (lf 62128917192783) (lf 136905372803241)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (lf 103916399648939) (lf 103367511405016791359471638) (lf 140203907735787))))) (node (node (node (node (node (lf 286725) (lf 140203773485263) (lf 286725) (lf 286725)) (node (lf 10773132750418740527108) (lf 3457383) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 102816351084699) (lf 122610110881991)) (node (node (lf 1187857) (lf 8255266875) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609451) (lf 15033171973) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806195463340117327904) (lf 53332555767837)) (node (node (lf 118208171548823) (lf 3162391) (lf 118208171548823) (lf 118208171548823)) (node (lf 7583703087) (lf 16107315312) (lf 7583703087) (lf 7583703087)) (lf 12175328513094859710530) (lf 106389051217826615441096736)) (node (node (lf 14832345243) (lf 3359035) (lf 14832345243) (lf 14832345243)) (node (lf 65424633159703) (lf 15704342600) (lf 65424633159703) (lf 65424633159703)) (lf 101553901283135817486237712) (lf 59930565173323))) (node (node (node (lf 73733) (lf 111225898279995991998988336) (lf 73733) (lf 73733)) (node (lf 30239724199971) (lf 3457393) (lf 30239724199971) (lf 30239724199971)) (lf 103916399665309) (lf 53332287332425)) (node (node (lf 82814444134824463330082835) (lf 140203773386943) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703019) (lf 11275395112) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 1826911)) (node (node (lf 84628054252200188107210760) (lf 3522845) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3557187603) (lf 16644243480) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 1859683)) (node (node (lf 6375596055) (lf 3178821) (lf 6375596055) (lf 6375596055)) (node (lf 3825655861) (lf 139652339056726) (lf 3825655861) (lf 3825655861)) (lf 6107586579) (lf 131407411765419))) (node (node (node (lf 1630343) (lf 1007735) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 3383707) (lf 57727649128487) (lf 57727649128487)) (lf 8523341855) (lf 1117015867454570648)) (node (node (lf 46732801122323) (lf 3260675) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 15033491552) (lf 15906250925) (lf 15906250925)) (lf 14295802051) (lf 69825364418591)) (node (node (lf 32437539397651) (lf 3326247) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482805) (lf 12080185396) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 15235326117)) (node (node (lf 2214830105) (lf 3490127) (lf 2214830105) (lf 2214830105)) (lf 136901614297241) (lf 51132995510293) (lf 15906726093))) (node (node (node (lf 1417373) (lf 1040503) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 11274616837) (lf 128105521160357) (lf 128105521160357)) (lf 860289795624386718) (lf 122610379350171)) (node (node (lf 6641530511650192507012) (lf 3293453) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122169894) (lf 12215001142) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 44535120453701) (lf 140202699579599)) (node (node (lf 981871590655615122) (lf 3522863) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996995749) (lf 131953610063926) (lf 103915996995749) (lf 103915996995749)) (lf 16040730831) (lf 13208400238713250562086)) (node (node (lf 6644097059) (lf 3391835) (lf 6644097059) (lf 6644097059)) (lf 34638576050203) (lf 121510330671253) (lf 7584211023)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080995317913600174) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 3391851) (lf 99517413531813) (lf 99517413531813)) (lf 846779546229620890) (lf 999917878962176198)) (node (node (lf 663569) (lf 1933500) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 16107044869) (lf 129204227498147) (lf 129204227498147)) (lf 11806492702015035408416) (lf 123709890977949)) (node (node (lf 118209782210711) (lf 3375385) (lf 118209782210711) (lf 118209782210711)) (node (lf 7583703081) (lf 17046839422) (lf 7583703081) (lf 7583703081)) (lf 129207314784459) (lf 106390194929469984315408416)) (node (node (lf 12684861589) (lf 3522875) (lf 12684861589) (lf 12684861589)) (node (lf 93696104703966975552176150) (lf 117661971955796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1080978823360118928) (lf 61030076604459))) (node (node (node (lf 1122437) (lf 132507192107217) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 3359091) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685058221) (lf 123709622509781)) (node (node (lf 14161191059) (lf 140203706269886) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 12214919222) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 119307280507029) (lf 3178785) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840803) (lf 102265856147496) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 7181459523)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 3825655833) (lf 16644784218) (lf 3825655833) (lf 3825655833)) (lf 14295916691) (lf 1062978719843958954))) (node (node (node (lf 684626317392527492) (lf 1007715) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112224777) (lf 3506559) (lf 57727112224777) (lf 57727112224777)) (lf 69823216705583) (lf 52233044189211)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 16107233392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 10404224882845128286226) (lf 3457321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (lf 5436465227) (lf 15906414757)) (node (node (lf 87046200935750735069642768) (lf 3391829) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136901614182553) (lf 102762974726248130400632852) (lf 1974509))) (node (node (node (lf 385055) (lf 974903) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 12214255621) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1144019320927797406) (lf 999920078253867210)) (node (node (lf 30238247673875) (lf 3244303) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 1187912) (lf 16040468655) (lf 16040468655)) (lf 48933166964745) (lf 9371954918370892693662)) (node (node (lf 2214830107) (lf 3391797) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 116560715481146) (lf 101716973625493) (lf 101716973625493)) (lf 14966972615) (lf 7584161865)) (node (node (lf 11476967587) (lf 3318163) (lf 11476967587) (lf 11476967587)) (lf 94905178124558541550665770) (lf 990909030104334484) (lf 8523735147)))) (node (node (node (node (lf 1204359) (lf 62129722695761) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 3539307) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4094124077) (lf 999917328870719638)) (node (node (lf 1712273) (lf 2089087) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 17046683653) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 123709890928845)) (node (node (lf 7896026205551422750854) (lf 3490073) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 102264782405656) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 123710025179297)) (node (node (lf 2214846491) (lf 3375425) (lf 2214846491) (lf 2214846491)) (node (lf 101717107859607) (lf 131955623329876) (lf 101717107859607) (lf 101717107859607)) (lf 5839167571) (lf 109412288176133265261412394))) (node (node (node (lf 1105927) (lf 1085498367919390896) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 3506547) (lf 100617059360931) (lf 100617059360931)) (lf 4228341815) (lf 123709622509721)) (node (node (lf 12013756563) (lf 8658083937) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 1105992) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 69825498701903)) (node (node (lf 119307280490633) (lf 3391779) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170915) (lf 119858042454056) (lf 12148170915) (lf 12148170915)) (lf 14027432139) (lf 1859747)) (node (node (lf 12819095707) (lf 3457353) (lf 12819095707) (lf 12819095707)) (node (lf 31339638497305) (lf 16644833376) (lf 31339638497305) (lf 31339638497305)) (lf 14698569923) (lf 62129722712109))) (node (node (node (lf 630813) (lf 811059) (lf 630813) (lf 630813)) (node (lf 89464347826474012186542088) (lf 1089543) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96114251522628260181950494) (lf 50033349713947)) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 17046757502) (lf 4228259887) (lf 4228259887)) (lf 5839069255) (lf 123710025162911)) (node (node (lf 102814874558611) (lf 3195179) (lf 102814874558611) (lf 102814874558611)) (node (lf 64325524299813) (lf 139650057355316) (lf 64325524299813) (lf 64325524299813)) (lf 7449731147) (lf 129757540286628)) (node (node (lf 1008894837821505680) (lf 3539285) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1116994424628641944) (lf 121510599237843) (lf 1941709))) (node (node (node (lf 1695889) (lf 16712007864) (lf 1695889) (lf 1695889)) (node (lf 58827026571307) (lf 589829) (lf 58827026571307) (lf 58827026571307)) (lf 4228259873) (lf 999919527894007962)) (node (node (lf 47832447000599) (lf 3424531) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 14362484822) (lf 12819226791) (lf 12819226791)) (lf 99135754527523827993837576) (lf 53332690051105)) (node (node (lf 6241394717) (lf 3522869) (lf 6241394717) (lf 6241394717)) (node (lf 828761849185206420) (lf 128655343566906) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712209) (lf 16712081641)) (node (node (lf 12013887651) (lf 3440993) (lf 12013887651) (lf 12013887651)) (lf 105016045559987) (lf 52232641470487) (lf 69826438324271)))) (node (node (node (node (lf 1597587) (lf 62129722499121) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 3285391) (lf 2751782947) (lf 2751782947)) (lf 4094074925) (lf 48934106603545)) (node (node (lf 5570207763) (lf 115457138711704186634616894) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 1187975) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 15101304989)) (node (node (lf 48930482233367) (lf 3244315) (lf 48930482233367) (lf 48930482233367)) (node (lf 1466419) (lf 119856968712216) (lf 1466419) (lf 1466419)) (lf 1053962173398212802) (lf 1013431976714764448)) (node (node (lf 2080595991) (lf 3506497) (lf 2080595991) (lf 2080595991)) (node (lf 828762948696850582) (lf 123159664394326) (lf 828762948696850582) (lf 828762948696850582)) (lf 6107619411) (lf 131407546245291))) (node (node (node (lf 581639) (lf 1007733) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (lf 4228309039) (lf 136903762026649)) (node (node (lf 29138736029715) (lf 3195139) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 14362402902) (lf 12684992683) (lf 12684992683)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 7969822190145161576584) (lf 3227941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282388627) (lf 16644374568) (lf 12282388627) (lf 12282388627)) (lf 14027432133) (lf 15638225093)) (node (node (lf 14966841503) (lf 3244363) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974297) (lf 139653681234026) (lf 101717107974297) (lf 101717107974297)) (lf 51132995625029) (lf 16175177963))) (node (node (node (lf 1679505) (lf 1859763) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 1089553) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 104576584816600607743361050)) (node (node (lf 99516339658901) (lf 3178765) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 11275477032) (lf 7449468971) (lf 7449468971)) (lf 118211393151171) (lf 140202699612375)) (node (node (lf 120407194820755) (lf 3391789) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568007182266614972436) (lf 117659958689846) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 100949364644900102929465414) (lf 7986536487)) (node (node (lf 2885984291) (lf 3473751) (lf 2885984291) (lf 2885984291)) (lf 34638710399019) (lf 121510330785941) (lf 69826572574827))) (node (node (node (lf 1433759) (lf 8523833451) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 14362001413) (lf 58827831894059) (lf 58827831894059)) (lf 8657543217) (lf 53332555816989)) (node (node (lf 84023517438318590189256710) (lf 3227925) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 15033573472) (lf 1450033) (lf 1450033)) (lf 58829979623499) (lf 70925010313297)) (node (node (lf 85837127663781805736280084) (lf 3473719) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772796951) (lf 14227767368) (lf 31339772796951) (lf 31339772796951)) (lf 53331750395977) (lf 136355549880488)) (node (node (lf 29139809902627) (lf 3539297) (lf 29139809902627) (lf 29139809902627)) (lf 103916399648923) (lf 103367511432038939215052822) (lf 132507192090831))))) (node (node (node (node (node (lf 286739) (lf 140203773485231) (lf 286739) (lf 286739)) (node (lf 11342749859) (lf 3506535) (lf 11342749859) (lf 11342749859)) (lf 855787295844221098) (lf 122610110881943)) (node (node (lf 139273) (lf 8255135803) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 15033475168) (lf 102816082665643) (lf 102816082665643)) (lf 11806492702015303909424) (lf 123709890978005)) (node (node (lf 118209782161559) (lf 3211543) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288703017) (lf 2031633) (lf 3288703017) (lf 3288703017)) (lf 120410416455883) (lf 106390194929471084095537184)) (node (node (lf 10805813397) (lf 3391803) (lf 10805813397) (lf 10805813397)) (node (lf 93694038668630720082395158) (lf 16107044936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 123709085573325) (lf 59930565173291))) (node (node (node (lf 172037) (lf 111225898279995991730552880) (lf 172037) (lf 172037)) (node (lf 3154436131) (lf 3482023) (lf 3154436131) (lf 3154436131)) (lf 12685107381) (lf 53332287332377)) (node (node (lf 10134659219) (lf 17114710238) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 12080021511) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 84628054252200188107194376) (lf 3408159) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3959873587) (lf 139648178307096) (lf 3959873587) (lf 3959873587)) (lf 5436448837) (lf 876643)) (node (node (lf 6375858207) (lf 3195205) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813353) (lf 123159932829786) (lf 31339772813353) (lf 31339772813353)) (lf 14430150867) (lf 1071986469458690250))) (node (node (node (lf 40134926082057) (lf 974947) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 3408255) (lf 31338833174537) (lf 31338833174537)) (lf 34638576148527) (lf 1117015867454554264)) (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 15704342535) (lf 12684992677) (lf 12684992677)) (lf 14295867589) (lf 105784551419033653416149022)) (node (node (lf 50031738724379) (lf 3375401) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579221) (lf 116560312827956) (lf 31339638579221) (lf 31339638579221)) (lf 15906611405) (lf 15906709701)) (node (node (lf 53328528777241) (lf 3178833) (lf 53328528777241) (lf 53328528777241)) (lf 101716973658265) (lf 64327672045589) (lf 15906726061))) (node (node (node (lf 1679517) (lf 8523800663) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 11275378728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1144019321196298414) (lf 121510733439179)) (node (node (lf 7822122132367603810436) (lf 3326221) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 12482723857) (lf 11879702699) (lf 11879702699)) (lf 57729259987013) (lf 140202699579551)) (node (node (lf 981886983952629915) (lf 3178801) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996995733) (lf 16644489270) (lf 103915996995733) (lf 103915996995733)) (lf 13893198023) (lf 13208400242012188098598)) (node (node (lf 6644129827) (lf 3440987) (lf 6644129827) (lf 6644129827)) (lf 67624193450011) (lf 990910679573217476) (lf 7584210991)))) (node (node (node (node (lf 1204357) (lf 1144046262788145326) (lf 1204357) (lf 1204357)) (node (lf 11611218085) (lf 3441003) (lf 11611218085) (lf 11611218085)) (lf 855786745484361882) (lf 999917878962176150)) (node (node (lf 1187977) (lf 1802428) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 16107217008) (lf 129205167038635) (lf 129205167038635)) (lf 11806492700915523780640) (lf 14832853205)) (node (node (lf 6715326495144419672198) (lf 3408153) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91882494582086001678942224) (lf 92369177608216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416439491) (lf 123710025212121)) (node (node (lf 14832345237) (lf 3277117) (lf 14832345237) (lf 14832345237)) (node (lf 93696104730989123407757334) (lf 119860995244116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1080987069898670224) (lf 109412288176133265261609034))) (node (node (node (lf 1220741) (lf 1085498367919587536) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 3391859) (lf 96218610196643) (lf 96218610196643)) (lf 12685058205) (lf 136903762043093)) (node (node (lf 10403111059) (lf 140203706269886) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 12482723847) (lf 7315267629) (lf 7315267629)) (lf 14161600707) (lf 53332690001999)) (node (node (lf 101715631349911) (lf 3211553) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 11274879016) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 7181459491)) (node (node (lf 12819112095) (lf 3375433) (lf 12819112095) (lf 12819112095)) (node (lf 31339772715033) (lf 139652607492186) (lf 31339772715033) (lf 31339772715033)) (lf 14698602707) (lf 1071985919098699946))) (node (node (node (lf 756683911430455428) (lf 1007699) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128457) (lf 3539327) (lf 57727649128457) (lf 57727649128457)) (lf 69823216705567) (lf 51133398212635)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 2031623) (lf 1433647) (lf 1433647)) (lf 4899528771) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3506473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286629) (lf 128654940913716) (lf 33538930286629) (lf 33538930286629)) (lf 5436465223) (lf 129757943185604)) (node (node (lf 123705863954585) (lf 3424597) (lf 123705863954585) (lf 123705863954585)) (lf 833265998702641304) (lf 102762974708232082422267924) (lf 16175177901))) (node (node (node (lf 9961593105864873607174) (lf 7986667575) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 12214902838) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4228358193) (lf 999920078253867162)) (node (node (lf 47830433718291) (lf 3260687) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 14227767313) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485877828) (lf 9371950412022486253726)) (node (node (lf 1946378261) (lf 3424565) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 117660227125306) (lf 103915996881045) (lf 103915996881045)) (lf 16040714439) (lf 7584161833)) (node (node (lf 12013838499) (lf 3342687) (lf 12013838499) (lf 12013838499)) (lf 94905178124558541550665754) (lf 990910679573102740) (lf 7449960527)))) (node (node (node (node (lf 1335431) (lf 62129722695729) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 3178861) (lf 1368103) (lf 1368103)) (lf 4094124061) (lf 1777753)) (node (node (lf 1204243) (lf 69826438225983) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 17046741118) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 15101305045)) (node (node (lf 1253401) (lf 3522841) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 10201137176) (lf 797232803100295312) (lf 797232803100295312)) (lf 981897982156300482) (lf 123709890961617)) (node (node (lf 2214846487) (lf 3408193) (lf 2214846487) (lf 2214846487)) (node (lf 105015642841239) (lf 16644735060) (lf 105015642841239) (lf 105015642841239)) (lf 6107603027) (lf 109412288167125515646877738))) (node (node (node (lf 73735) (lf 1085498367650955440) (lf 73735) (lf 73735)) (node (lf 783718705347707014) (lf 3539315) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228341807) (lf 136903762043033)) (node (node (lf 14161240211) (lf 8657969249) (lf 14161240211) (lf 14161240211)) (node (lf 90673421238059478307651620) (lf 14227767303) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8338874188302428700867) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 3522851) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 123156577386536) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 15772442819)) (node (node (lf 14966579355) (lf 3490121) (lf 14966579355) (lf 14966579355)) (node (lf 3825541145) (lf 139653010145376) (lf 3825541145) (lf 3825541145)) (lf 14698569875) (lf 1639370194860736556))) (node (node (node (lf 9887797121271134814212) (lf 679987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582280) (lf 1106053) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309487) (lf 104576584825608357357961290)) (node (node (lf 99516339626131) (lf 3178761) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 10200743953) (lf 7449485359) (lf 7449485359)) (lf 5839052867) (lf 140202833862863)) (node (node (lf 120407060603027) (lf 3244331) (lf 120407060603027) (lf 120407060603027)) (node (lf 93089501971846011145191444) (lf 102266795671606) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6375989319) (lf 129757942939812)) (node (node (lf 1008894837687255184) (lf 3359063) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1116994424494424216) (lf 119311307530437) (lf 1941677))) (node (node (node (lf 1302663) (lf 16711876792) (lf 1302663) (lf 1302663)) (node (lf 32438613270563) (lf 1089608) (lf 32438613270563) (lf 32438613270563)) (lf 8657559585) (lf 1810525)) (node (node (lf 47832446984211) (lf 3490067) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 14630469649) (lf 16040452263) (lf 16040452263)) (lf 99135754527527676485877768) (lf 70925010329689)) (node (node (lf 4093878293) (lf 3359031) (lf 4093878293) (lf 4093878293)) (node (lf 846776247694688404) (lf 131953878499386) (lf 846776247694688404) (lf 846776247694688404)) (lf 53331750412361) (lf 16175145129)) (node (node (lf 15235113123) (lf 3473761) (lf 15235113123) (lf 15235113123)) (lf 105016045559979) (lf 103367511432038939215151174) (lf 8523735119)))) (node (node (node (node (lf 1597603) (lf 111225898279995991999184976) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 3375473) (lf 30239724216359) (lf 30239724216359)) (lf 4094074909) (lf 53332287348809)) (node (node (lf 1812127763) (lf 115457138711704186097745982) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 10200743943) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644359235) (lf 14832804045)) (node (node (lf 48932092846103) (lf 3277083) (lf 48932092846103) (lf 48932092846103)) (node (lf 3691421747) (lf 123155503644696) (lf 3691421747) (lf 3691421747)) (lf 1679437) (lf 1013431976714698912)) (node (node (lf 4228112411) (lf 3522881) (lf 4228112411) (lf 4228112411)) (node (lf 855785096552431766) (lf 128657222615126) (lf 855785096552431766) (lf 855785096552431766)) (lf 5839151171) (lf 130307900334251))) (node (node (node (lf 1122439) (lf 958563) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 3219847) (lf 26940786663461) (lf 26940786663461)) (lf 4228309023) (lf 136904298930329)) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 14630469639) (lf 15906218155) (lf 15906218155)) (lf 46734412161093) (lf 69825364451407)) (node (node (lf 7969822190145161560200) (lf 3309861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 139649252048936) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 15638225061)) (node (node (lf 1318945) (lf 3260747) (lf 1318945) (lf 1318945)) (node (lf 136901614297269) (lf 16644964464) (lf 136901614297269) (lf 136901614297269)) (lf 51132995624981) (lf 132507057873101))) (node (node (node (lf 1286277) (lf 1728691) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 1187973) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 104576584825607806998102042)) (node (node (lf 117108525703317) (lf 3195149) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 12080021521) (lf 4228243495) (lf 4228243495)) (lf 963883583311200390) (lf 122610245099679)) (node (node (lf 120409073901723) (lf 3440941) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025196665124454420) (lf 119858981978166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14027448523) (lf 13208400242012188328006)) (node (node (lf 3422855203) (lf 3490135) (lf 3422855203) (lf 3422855203)) (lf 34638710399003) (lf 121510599237829) (lf 62129856929871))) (node (node (node (lf 1695903) (lf 8523833435) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 14362386518) (lf 58827831861283) (lf 58827831861283)) (lf 8657543201) (lf 51133398294605)) (node (node (lf 84023517546408279781031942) (lf 3277077) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 26941189365801) (lf 15704342545) (lf 26941189365801) (lf 26941189365801)) (lf 58829979639883) (lf 53332555735073)) (node (node (lf 10805813403) (lf 3506487) (lf 10805813403) (lf 10805813403)) (node (lf 31339772698647) (lf 14362001480) (lf 31339772698647) (lf 31339772698647)) (lf 62127843418185) (lf 1925227)) (node (node (lf 29140078338083) (lf 3359079) (lf 29140078338083) (lf 29140078338083)) (lf 103916399583387) (lf 103367511432038389123694614) (lf 132507192090799))))) (node (node (node (node (node (lf 548883) (lf 1144046262788374734) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 3539303) (lf 11611185315) (lf 11611185315)) (lf 855787295844221082) (lf 122609976631447)) (node (node (lf 270353) (lf 15906611389) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 15704342533) (lf 129204361732267) (lf 129204361732267)) (lf 11806492702015303909408) (lf 123709890977997)) (node (node (lf 100615985488019) (lf 3227927) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695672361) (lf 2031761) (lf 62125695672361) (lf 62125695672361)) (lf 129206509478091) (lf 106390194929471084095471648)) (node (node (lf 12684894365) (lf 3440955) (lf 12684894365) (lf 12684894365)) (node (lf 93696104730989123407855654) (lf 2031688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 132506252353743) (lf 59930564976683))) (node (node (node (lf 303109) (lf 111225898279994892218925104) (lf 303109) (lf 303109)) (node (lf 3691307043) (lf 3506545) (lf 3691307043) (lf 3691307043)) (lf 12685107373) (lf 48933972287513)) (node (node (lf 10403094675) (lf 17114710206) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 12080701492) (lf 7315234859) (lf 7315234859)) (lf 14161584323) (lf 53332690034767)) (node (node (lf 88520954929301) (lf 3440927) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405347) (lf 98967321215016) (lf 3691405347) (lf 3691405347)) (lf 6241787981) (lf 811075)) (node (node (lf 86441664369572614550798358) (lf 3342661) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339772813337) (lf 128657491050586) (lf 31339772813337) (lf 31339772813337)) (lf 14698586323) (lf 1071986469458690218))) (node (node (node (lf 79790579942186610048679940) (lf 974931) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 3441023) (lf 26940786647049) (lf 26940786647049)) (lf 34638576148511) (lf 1794139)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 15704580202) (lf 15906218149) (lf 15906218149)) (lf 954875284410613892) (lf 123710025195735)) (node (node (lf 50031738740763) (lf 3408169) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 117659824472116) (lf 33538661834789) (lf 33538661834789)) (lf 8707854109071898132676) (lf 15906709669)) (node (node (lf 6509830173) (lf 3211601) (lf 6509830173) (lf 6509830173)) (lf 136901614280873) (lf 102762974726248130400632900) (lf 15906726093))) (node (node (node (lf 1679533) (lf 8523800631) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 12080021509) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1144019321196298398) (lf 121510733439131)) (node (node (lf 7822230220957683957892) (lf 3162383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 12483436602) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 8265145767599913156766)) (node (node (lf 981886983818403986) (lf 3211569) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447589) (lf 139650191573046) (lf 103916265447589) (lf 103916265447589)) (lf 14966972619) (lf 13208400242011785445414)) (node (node (lf 87650737709102135901454371) (lf 3490139) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 32439015923739) (lf 990910679573217428) (lf 69826572574799)))) (node (node (node (node (lf 1335429) (lf 1144045712696787118) (lf 1335429) (lf 1335429)) (node (lf 12148088997) (lf 3457387) (lf 12148088997) (lf 12148088997)) (lf 1548349) (lf 972895731106496662)) (node (node (lf 1319057) (lf 15839494332) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 2031621) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 14832853197)) (node (node (lf 7895918115861830975622) (lf 3424537) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 98966247473176) (lf 132503030849709) (lf 132503030849709)) (lf 129206509461699) (lf 123710025212113)) (node (node (lf 14832607389) (lf 3309887) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091763) (lf 123159530176596) (lf 105015777091763) (lf 105015777091763)) (lf 1080987069898653840) (lf 109412288176133265261609002))) (node (node (node (lf 1351813) (lf 1085498367919587504) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 3424627) (lf 100616656707747) (lf 100616656707747)) (lf 851282596235411612) (lf 119311441764505)) (node (node (lf 12013723795) (lf 70927023743073) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 12483354682) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 69825498701911)) (node (node (lf 119307280507017) (lf 3277089) (lf 119307280507017) (lf 119307280507017)) (node (lf 12282405043) (lf 116559507521576) (lf 12282405043) (lf 12282405043)) (lf 7315628109) (lf 1925347)) (node (node (lf 14966595743) (lf 3408201) (lf 14966595743) (lf 14966595743)) (node (lf 3825639465) (lf 128657893703776) (lf 3825639465) (lf 3825639465)) (lf 14430134467) (lf 1941613))) (node (node (node (lf 237573) (lf 1007667) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 57349) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216672815) (lf 52232909905947)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 2031751) (lf 3288719403) (lf 3288719403)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 10404369013426501148690) (lf 3522857) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (lf 6376005711) (lf 129757943185572)) (node (node (lf 123705863938201) (lf 3473749) (lf 123705863938201) (lf 123705863938201)) (lf 1116994424628740264) (lf 102762974726246480931749908) (lf 16175177933))) (node (node (node (lf 1302673) (lf 136904835801273) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 12482723845) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4228358177) (lf 999920078253801626)) (node (node (lf 30238650343447) (lf 3293455) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 14228267092) (lf 12819226795) (lf 12819226795)) (lf 99135164195684672269221896) (lf 1843297)) (node (node (lf 2214830101) (lf 3473717) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571364) (lf 119859250413626) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040845519) (lf 7047028777)) (node (node (lf 11476983971) (lf 3375457) (lf 11476983971) (lf 11476983971)) (lf 94905178115550791936065562) (lf 1761367) (lf 7449960495)))) (node (node (node (node (lf 1597575) (lf 70926084186193) (lf 1597575) (lf 1597575)) (node (lf 25841275035683) (lf 3309933) (lf 25841275035683) (lf 25841275035683)) (lf 33539064504365) (lf 53332287348821)) (node (node (lf 1543675923) (lf 115457138711704186634747998) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 1187847) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 123709890928797)) (node (node (lf 18143619768341) (lf 3162395) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026328720) (lf 116558433779736) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1053955576194228418) (lf 1013431976714764496)) (node (node (lf 4228128799) (lf 3440961) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552530086) (lf 139652204838996) (lf 855785096552530086) (lf 855785096552530086)) (lf 5704933443) (lf 109412288176132714901618730))) (node (node (node (lf 188423) (lf 1085497268139327664) (lf 188423) (lf 188423)) (node (lf 819750800968704134) (lf 3252619) (lf 819750800968704134) (lf 819750800968704134)) (lf 4228341791) (lf 136904298930389)) (node (node (lf 7748434236364146507923) (lf 3162371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 14228185172) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 52232909938767)) (node (node (lf 7969714099905612644488) (lf 3178789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550856883) (lf 128654135607336) (lf 12550856883) (lf 12550856883)) (lf 14832738507) (lf 15772442787)) (node (node (lf 12819095703) (lf 3539273) (lf 12819095703) (lf 12819095703)) (node (lf 11511025036863824265240) (lf 131957099724906) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8043744303020015894674) (lf 1639371844329504812))) (node (node (node (lf 1286289) (lf 111830139851395718072385586) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678565896) (lf 139269) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015911309471) (lf 104576584825608357357961242)) (node (node (lf 117108525670547) (lf 3211529) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 10201735192) (lf 3154468903) (lf 3154468903)) (lf 5839118407) (lf 140202833862815)) (node (node (lf 120409073885339) (lf 3260715) (lf 120409073885339) (lf 120409073885339)) (node (lf 93091568025198314593337380) (lf 12214403126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7449731143) (lf 7449894951)) (node (node (lf 1335331) (lf 3408215) (lf 1335331) (lf 1335331)) (lf 1531963) (lf 119311307530389) (lf 1957999))) (node (node (node (lf 1433735) (lf 136904768684216) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 14227767301) (lf 58827831877675) (lf 58827831877675)) (lf 8657543225) (lf 53332555817045)) (node (node (lf 47832447049751) (lf 3522835) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 14630920282) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485861384) (lf 53332689952801)) (node (node (lf 6241361941) (lf 3408183) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163456660) (lf 16644522042) (lf 846777897163456660) (lf 846777897163456660)) (lf 62127843434569) (lf 16712016041)) (node (node (lf 8338730055520019054755) (lf 3490145) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105016045559963) (lf 103367511432038939215151126) (lf 8523735087)))) (node (node (node (node (lf 873787397950718084) (lf 111225898279995991999184944) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 3408241) (lf 3154452519) (lf 3154452519)) (lf 11658617006051033448476) (lf 53332287348761)) (node (node (lf 3422740499) (lf 115457138711701987074490430) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 10201653272) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644392003) (lf 14832803997)) (node (node (lf 84628054252200188107210772) (lf 3391773) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959857203) (lf 128653061865496) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 1013431976446263456)) (node (node (lf 6375596059) (lf 3547567) (lf 6375596059) (lf 6375596059)) (node (lf 855784546461073558) (lf 131955757547606) (lf 855784546461073558) (lf 855784546461073558)) (lf 5839151123) (lf 131407411962059))) (node (node (node (lf 1237127) (lf 958547) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 3416479) (lf 22542605918217) (lf 22542605918217)) (lf 8523341879) (lf 1117015867454570708)) (node (node (lf 29139004465171) (lf 3227907) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 14630838362) (lf 11879686309) (lf 11879686309)) (lf 11953832472922519257092) (lf 69825364451359)) (node (node (lf 1269787) (lf 3211559) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 100067638165556) (lf 12550824083) (lf 12550824083)) (lf 15906513101) (lf 15906660549)) (node (node (lf 2214846489) (lf 3440973) (lf 2214846489) (lf 2214846489)) (node (lf 101717107875993) (lf 139654083887216) (lf 101717107875993) (lf 101717107875993)) (lf 46734814781461) (lf 132507057873069))) (node (node (node (lf 1417349) (lf 15168323762) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 10200743941) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 122610379350227)) (node (node (lf 117110136316053) (lf 3244301) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 12080783412) (lf 7449468967) (lf 7449468967)) (lf 113263053914246) (lf 140202699612367)) (node (node (lf 120409073868947) (lf 3522861) (lf 120409073868947) (lf 120409073868947)) (node (lf 93091568025198314593222676) (lf 123157516910646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14027448519) (lf 13208400242012188327974)) (node (node (lf 2886000675) (lf 3539287) (lf 2886000675) (lf 2886000675)) (lf 33539064422427) (lf 121510599237781) (lf 62129856929839))) (node (node (node (lf 1695919) (lf 8523833403) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 14630469637) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 3825606689) (lf 51133398294557)) (node (node (lf 100615582834835) (lf 3293461) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719401) (lf 15704662122) (lf 3288719401) (lf 3288719401)) (lf 58829979607107) (lf 53332287299617)) (node (node (lf 10537361557) (lf 3522871) (lf 10537361557) (lf 10537361557)) (node (lf 30239992635415) (lf 14630469704) (lf 30239992635415) (lf 30239992635415)) (lf 62128917192781) (lf 61030211084363)) (node (node (lf 29140078370853) (lf 3408231) (lf 29140078370853) (lf 29140078370853)) (lf 105015911276715) (lf 122610110882003) (lf 140203907735759))))))
set_option maxRecDepth 524288 in
private def p2115876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27e44b84c71935e31be51f89ca987f072461f4c6d8c6221c2635c5a50c56183436886c7152621f453f4c6994862902633c6db0c253196268875c984b2234205888b0d3615146124c638c6e21c262bca510042311e19d8339003d0d7e51b894084870f7c1218215023604640cd80e9009e295c0138025004600045278c5701e629ac5478c4114ce311c12b8945128e234c4648a4112d63154537814b066e317448c839f0a9222f4218845911d22a4c03682df06aa219423e88991076213c1ad435586aa21041af4c55988231645334c4794d608540278a570002293c1688c471086315403688e9117a2464630c14b110a0532623c869042a29ac23982d11882299c0278a570002293c62a806d11d222f448c814b063e11e462383eb18bf234c4c14c559882299c2a4847918ba29bc18f8c55188e212c42688d313aa27f46294c5d866e0e7c62dca5914a2115c22a808098af090c10a8119033603a4027802700460004527822114d603f448288bd1232052c0a68885151e31045338c5912d623244a38c5704ad316618f8027004a10441aa4c57842a31566208a67063e11e462388d308e6260c23c83ea988713cc1f3c8cf136909fe3e0888a8487085416b8243044209fc1efc76f14e509fe535819b04fe0f7c1f3811901d2310a629c4d70bea15643ae4c519142313e4ec8a39148d310e01380250046095c4a388c912d6310a61fc8710c622a0a121c19b05ae09fc1ef83e7042a046c08c80e90052009c0128023048608845358c3f14f62a3c6208a6706aa25ac46489af189b29cc625c4d309e53126434859b0d6e135c2fa4c47804e00944b48c4386aa310c5334c3f94d60b5c10a80e914ae009c0128001149e17bc07e8907118223ac0368a8f1882299c1aa896b119226bc61f8a72988b16542e64c3f8052008c61f4c43951e310619783bd073530fe279854d09ed09fe028804f000600040a5827f187b24744abca1b12ad30ee18e83a504420d6c3b189691873290c4fe4c378a8201a261ac63d10e9306629b8c1898671694316860c98630c745208a4711a6232c4b4899312f20d642438117071130be3a8874f0a8630b63e6806898571d443a78543098d309e2b68c269853290c5044c2785ee0202612c2bd00d1308e10a81f687ff2bec1ff888d08522a14213806918431f4c4444c1f84a230764fe8c1b9486251260cc5391111305e42e83fb0cd90a1614284089823117422d808087ff0ffc5d78881174a1a3c57d8a850d2201a42138c10982b1ccc42f4c138ffe2292608c881174a1a3c57d8a850d2201a43ea888a981f03dc07a8be8981b2c740648b4a98170e1c3af8bef92f62fae5128a0297d3089c1148bcf979e002a3d1c0b90b951e761ab81f90ea50ffe1ff87a317690ffe1ff8be905260a541468afb15862a1443e8beb174a144c288850b17de007c040806902be0cfc348879c8f472fa41ff87a305262bec5618c0b08ba02042b388a498172fa41ff87a3114d1e7620381bb0cd90ffe1ff88590f3a1f043d24c0981e60e225fcc221070d2fd660189d487ff2fe444683ff15f62a140c18bd517f2222a3cecbe917f230221ffcbf917d20a541468bf5174a21f45da879d07fe30263cd888a8f3b1e7444543ff914e0ffc42f4bf595f62b0c542867117ea1a440344c058dc21b7c0404bf997f22ed45f483f507f20a541468afb150a10a42128bfd00d2301442f87a1114d301642c88890a8230145d94c079192272c2e54c05950a3002601c8d3139130063a9874d0eee084a5ffc76910e12fe65f483fd052a0a3457d8ac3150a21f45d2842900d22fd6347867117df16d42d9801e97d32bec5428be917de216442d840b17ea2fe45da887d174a10a4213867117f71a3c0344bf997ea2fa45f7885b0816103457d8ac3150a11745f38bfd0f512fd65f48bef10b6102c2068afb15862a145f58bb508ba116c040850717f12fbe5f48afb15862a145fa8bb517f62f9c3d68bff0816102419e833f17de007a5ffcac315f62fd45da8bfb17ce1e9c5428bfc97f72fd45da8be915f62b0c542845d0812103419e833f003e2fec3d58bfd88522f525fdcafb150a14245fcc429084e01a25facbe915f62b0c542887d174a2fd42898beb08162fde19e833f003d2fae2148bea97eb1eac5ea84290d22102c42e867097db1e9c3d682c90a7201a25f4cbe903022bec5428bd517d92fa657d8a8517d2054c5f9cbd511152fa65428ac317d20cf4200801f17e62e945f8887d036a22a45da4bf395f62a140ab8bd517bd2fa65428ac317ba2bec20281b317d21e9c3d6853917de007c5f881570a2201a404082c705e607da5f8c163030622325f7cafb1586144c2878ba5010221f422d8bb497d306cc57d8ac3150a0bdc04088030ad22ed45f4887d174a055c5ea4bed97d22bec5428181084e01a429b888897d72bec542887d174a109c285806897d32bec5618a850f561ea439a8737003e057c0ac8ba510fa2ed45f3c805100602025f2c8e911bb015445e88dc97c71f643af4be1916e002a5efc7350a261eaa5eec7350e6e007a5edc00b00aa22dc51d88da97b3290c4ba4bd793fa1d725eac7c90f8e01a25e9c867089222625e8c8690eb92f3e03688bb147a23a25e6c8e900d92f2e25484a50f492f262d785b1003d2f1e082860e978b2e545d0861717652f0e0b0800d00d1) (q (ReplayFast.packedGroup 6 0x25144bc8253070e298c18e83c714cd33263f58766998f25d4662ca431325330e53d8383198629aa2e8ca9314e618a431385d0922f28ec48b4cc38c2a2f9c5474cc194ee189c5394cbf91521b445418c9d8c5229ca2e8ca7718fe2a0a1c1ca6b07560464074802500460494485890d1222234c46488cd12ea272c4d983830ba210c4535813f0052009464e8a9310ce0e1c547831b1082215418e83250b9a299c5378a77084a102c61982ef197b06ec2354c9d805200940118cbd1072211c2e68a8f14ee18b464e4cbd886229645288029004a0e1c4208855064a2a3c2e68a6f14ee30443718c328ba310c42e84cb59136156444c45d1921e232c4cb890d1192272c09f8029004a17445498a8f17ce18c43168a8314ee22cc647c5c9090e318633a881b881e22322e8c90d1192272c0148025151e2f9c318862d150629dc2e486750cee29fc2d68c8e8b93172441f85d08707243c46589f3132e2434464896b1216234c50489750706206a62dca8f0b9a30cc53b481b827e206c5498867087e0e1c18d831d064a299c6108a6e903704fc52c8a51004e009440d88a7115210cc37286e314de02041788409081e10941aa8a668707066c1c18381121e232c4f989971216234c5208a09009e295c0008a4f10362a4c5478be70c622a0c459848b11362264168855918ab1aa4474c06d029a23a4626ca3d12312f9e43882210eee298a40dca5914a2229c45487d70d461b4437286e30db62a0c5f3808114fe2a1c4008a8b0e4a22d424587090e0a206c326878c97ff013c0008c60890321cc121c7691899046e2fa8557112d04665ff80f314d6090c08d8119037a04fc07481c9150612045478cb51076315462d8a92996b213c41d8027004a31745338cb506b5316e43f887d10f629bc53f8a8718b61a2436485110cdd12060e48a8317fe03cc5358243023604640748027004a008c240843108e611bc65e8a8f18ba299c430835514ee25ac31b88c910ea251c1e0824f14c532f62188a83004e00945478c5d14ce32d41aa4c21884a101a240c1c915062ffc0798a6b037a04540748c2109022a3c52c8cbb14ce218453b86370d2a21c438d87210ee615842c58c5b00ca019c3e9842f112132ee5288021065e31041de82f310ea21cc31b8777046a00640f48cb986de0dcc21680e4996f0db43a94481984207245418bff01e629ac121811b023204fc2408a8e996b009c011896b12e22324467894713a232cc53b863710ea21c41e0876904a6298a659c029004a17ca240c1bd004e009462a8a930902312c533835b06aa0c6c18f840f14de309652c80211849312e014802500460ef443a88730c6e1da453b8a730b2617344e588c9135e312a62aca5914a200a4012845f08c2020436a8c13114a2a2c4018563150e1c7c38e88690e4a18dc33a8a7714e61744269876b13a21d8c4678a04984307245418bff01e629ac0de80e914b231545478c5d14ce218453b86370d2a21c438d87210ee61584610858a98ab2ffc09f81190236090c0798a6b03922a0c54780e918ba299c62a8a93004e0094240835506b6103c208831b080e29ba240c029004a25c446789d10902298c1e088750c6e29dc2f9c5930b9912064b888cf13a225ac464894712d2234c52088650052009c0128023049e094c2408769113621c42f986371963173453b4c5d865e0ef41cc4c55951e29645288027004622a445386d50dae020417a8801073a317454583c114de298c62a876d195f25bc129894b919a252a656c85712d2290c5154cab8da222a2654c69d0d3e32863ea806897ff2ffc5478a7b037a03a452881c9150631e46468a9298f3066c0278001149e10e421f814b01fa246451e890497ff31e44208839151e29ec12181190336013c0008a4f07be29ac07e8905117a24640a58ca114c62ffc6494ca798d225a25ffc027004618c46518a6717fe3162650cca114f530fe3bb887687bf009c011838712ea234c4a28c3f14c60f7c1294ca58eee21ca63cca7b151e090c08d8119033603a40278001149e31e453580fd120a22f448c814b1942298c6498027004a008c3188ca314ce0c7c1ad8bff92d623244a38bff04a5328e1de88749837306c5204c45805200946224ca1878207245418c9f8c6221d263cc86b18f1326e316887098f331e464d8a62993b169430784c914e621c43b484f299370f7c0148027004a008c1298945128e234c464897513fa272c1c3885310aa1d8c2e684c914ee18b464cc5a50c1d325e5ec8968992b0f1c4394c7998f2324e0e48a82991f1b6c3364c798c62323c18e8c78992323244ff4c8f804e00941c3897511a625a41ad8c7998f2299a646c6310da21c7c30686110abe16bc26f4c8b8d46183263fc5a50c56315e368860c92831cc43a9424381d2066c08c811b048631fc0798940980b0f04439494194d6298c10a813f14b2294454783c118820e6c1ce8a670636217419b8c57086229bc208894110fe220c4428a93150e29fc22f8c050a2619ca644c4f314e525060278a57004e00940018001149e0d544b488d3130627541f582d7045624fc4a088bd11822464475814d189201b24b9c8d112e5321e36d88a8990b1b94400808099071f2c41b4c81865e0ee41cd4c7f94f6090c5318a8f187f1ddc61f4c7d919e274263dc62d10e931e61e3887498ef0d6c63ac9d118e7) (ReplayFast.packedGroup 6 0x90c0e48a83037a00a40138025004621d443883c10ed229cc53183df04ae251c4a688c9119e272c4da84f70ae61c8433a86950b9229da1efc30b0ee62a2a121c023004a049448888cd136600a41218870800304740748a7b0002339c1f28a830c620f7c549887d14fe24662d68cce87cb213441d8029004a008c1f2862d14ee17344e588c9121a23021f2c84d1076009401183e51183072409243e5805200944868911119223344e58c8919610006673800087070e8443a424f9306172208cc9cb147e27c2000ca7b023a03a4014802500460004318862d150629dc08c843103920e0c092824f15250e0e2188029004e009401181c9087e0494535890d18ba2324533896b139621841ad88550b9904663188a830c5a29dc5398029004a008c0e48c6b024a22cc48689111526232446689cb1366172433b86fb14fe13bc2d686db17fd000653d811d000603a4014802500460e0c53b81190862000454983df15060724092824f921a23244e585c90cee321c53f400181d2000c08e8a7b023206842188a570002293c2208439087e29bc53580fd066e0e6465183c1073e241c5338a63042a230412788eb11a601b452083e5185a11d42388c7882330e0c53b8029004a008c08c8a9307be2a0c0e48c6b024a243448888c9119a272c4d988710b921da437d84f714e50f7e52c8a510da2184445488a5184e06b46464119823222c466f4119870629dc5398c6b150621d443887690232246441c884110c2299c1de83c714d6298c11083df18b504660148025004627244e588d31192278448689af024a13cc27b81bd099215cc308860f0e421a8c36385910cea0462635c029004a008c0e48125121a243c46488cb1396265c6474383804e009401185a51866183c35188750ad63224466891112de04940e48a8318fe2a4c635846f087e0d541c14c8990e21da42d2860f099200a401189b3191131ae2648a51199a31aa64ec4a309bd31ae438876910ea00a40138025004629cc27989ad135e234c4648a4112d6226c41c884910ce0d6c1c1c38314d530b643187f5112d2ffe264861297cf0ef443b4919805200946684383877a299a08ec38301d229ec616811c917b057c206411d823a2a3a236c8d1129d047653d80e9023a11b453545d194722522236cc9d15061854651811514a20084539862714ee1694619860f0d9e137c00d84a30bd2179434b80e287cb1a8c35e8c6b0c19093e0138025004625144b4824f08da0d5208eca7b023a10c421f8cbe823b03a42e8811d0c2a03a45f388670c2a330208cc65714fd000e08c800307ca03cc53588bd151e339c427883b004e00940118125121a244446488cd12d626cc1ad848114cd22f61c183e5951e33ac0cd800317fe246445e8905149e000407e8a7b109e20ec08c813f004e00940118ce1024a33c4486843107ca2324537896b06b633a45334ce187420eb46704cf1909a20ec01480250046049448688c91396173453b862d109e210c48588d312ea2f9c1c34cef8c2a21c2676c6b3113d33ae0748003185a29ea674c331184130b66168a7298d716b453f4c2d8c52189c5418c6b14ed000e0018a8e87bb1f2c445404f8f9e30b2001c11900060e0c0798a6b01d2013c2188c5d14ce10c409f83b118f2103c1ee8a6f066e101a027c00301e629ac08c8383033603a40278ce787420ed46704c43988628122efccb314ed013e08a80250046049448888cd136612045338c79009e177c54944818052008c1de84808bbf17bc09f840f19ca29bc2088a67065e0ef46518cbb111a0dc42ef864099cb0cdc22c8406809f008c01281251216234c520890f1196265c09f8115009e22cc5418ce514de32ec533841118f132ee65d8c5c99cb0cdc612840f084a31e4533404f809e122a504c6af10ca226a027c04f14ae000452788651136226436086b905aa23a21c1c62114e5000e027819b0002293c1c1837901fa241445e8919029604640748a8f000610c41ee8c5d14ce282463c8ce387420ecc670cca514c5336644b8c8598d227ba63cc027004a008c092835518b333544864a0981d2000c53d8c790ba101464538c851151000e547804f03360004527838306f203f448288bd123205340a58a7b0232000c504805098070bcc0404a09874200a401283b1076a299c5318ca310e618c43168779150629dc5398a8b0cee17242c088b51307273438588cb13e520666018a4080a300a40128023024a2434464896b139631645338ca30c6218b45418a770cee1722001c04f03360004527838306f203f448288bd123205340a58907118223ac4a9811901d2047430a8a8f14f6014452b8003149e328c5338c59063e10444b4896b11a623244c18a09148226541f5848709060b3c036828109fa336442287ed0f1a206466fca8b19bb1dcc4384cd999b2174266dc4c90eb9336635e87f11141335e4ca8cd5947e25aa669c581151533462e68c450b2229fc667c6c70c19332e634889899872f644a2491393f2244a62dc029004a008c092890b121a234c46489751482272c1c3889b108221543518c5a870729ec07483831986332c2188c79197f32fc5494ccb94d629ec66588670ba1332e2e88a8f0c2a0eac660ccc114a230cc2d2887510e21a8c30787690ad6332c44d8ccd91662a0c34a84df09461792665c0270046290452388d31196))) (q (q (ReplayFast.packedGroup 6 0x360657785931ae135f605c80c906e22b7a6b6c65f00b6015c350870d00de01cc3768d6115ee217442c8aef15e61a8c33a88871ada2b5c6bb861b00e619946c089d511a627246be8adf1b0b21846864d7d93ae23244f189850c36103c2c98a9714b2020c0388059084a0d9c5738297110a1eac57f8d051b0a21041f58b07086635f26c2c9d511a627242e38d83896e1d4a6c0c61b081e164c6b98adf1af635fe4368b071afb0ef45714d7b8bee03cc5718d7999462c1a6b9c61b0b2621840648d4318ea35ca05ac06f00ae02d40b14d7790ea2c1a6bac0f30bed35ce1d08359109235c66ad85f49adf01bc54d80b1021d35b6047808d00de2a6c6b48d67026e04f405881131ad70f0c5834d6998d62c1a6b3c05714ba02ac0734d65939221b407988d313aa17da6a9cd5306b1358600e80190cbe016c02b86a10da216da0fac07300e2016445388a5111622246b083f5052e07cc0fa8d638cca1e926b0c07300b61ea43d38661096614526afc07100de109465184629abb1eec4194d5b89a62baa6acc30b103d355e33a88889aab164c2e34d53990e25a26a8c7db112d353e2da816098f322cc63c4d4d8d1a19aa6a5c6a31a931f5c4524d478c762c1a6a2c40f111d350e2c985ca9a831a2444643e583920f9269fc5170ce52676526848711a323444ce4d2f8fd61d72123cadb15ce350405c8d4315e607e430a80711536015c52e8115076a34fc69780e901e60dbc571840f18820e64218824703922bec31b80e5003208d2123c3b5024a091c2414d438c2a18c431a8afb15d62b5c0e48045076a04926a0c1f9011e02341b9837706360cbc2078ae3075210cc1c4838701d208f409a848315ae07246978afb0c622bca69fc615024201145754d3d864a0e2269dc3bd065e0dba69cc581103934de45a8581104d34d626987629a671fac3af4d31870e08f42424d2f86360cbc57180f31a5b10cc1c44d2b8cea12dc2f54d298f5e223a693c2210ec534962cb859917b5348e1998335003d34864ba8d1f9486242a68eca9714b2020c05e80c717b5346e2fc84e7024103160e180c5023d22ee51e88ba97cb2f940364d1987be13b25ebc4d30b02207450e8a4310d22f5a68bc31d071134563cb878f0a461402689c1c1087a122a688c3c704dd17ce06485f29a1f104424348db91b601525f0c6a30d522f82686c5931a1703242e54be18cd62bda45cc8b917c1342626985f49a0f03241ac466590be12c467b86651111341613b827d0cae19540a2814909fe13ec5ed4d03916210e444e49b9947626e2680c1e907260dca67fc5a70cd933f6446888b0d3e013a67dc0af021933e629f853b0e9933de60c851499eb15042634cf3970218c45be4cf1811e024c5798afb0c621c7a675cceb16721dac5964ceb8ede1db45c24ce7807e010c3098aba99c72c0c4578b0a99c31dbc53a4cdf876601140924cd38d522eaa668c5ad0ce619ac30980ad0d2205825fdc69117f532663178c98999f21f45ff4ccd845e0e6a665ca25136532fe3d7874c996710cc10a838698ff112450442d585aa122a612c2c500d1177e1e4887286fb2a3c2ef837d1849310e621875c86fb20f441c83a10002297c0748029004621cc43a87690c2a18ec31e863514ee29cc5418a7b10c2299c3b98a8b0b02134c27b89ad11a627f43b1821506fa31fa612ccbf0002297c1c187690052008c30a863b0c7a18d453b8a73150629ec6128cb2997f0e844394c5b8c6a21da4a7c7e11995177e547800114be253c53385df107220f44308a770c7621d40008a5f0c7603a41e183cb14d6298c6668a7b10e21da462d8a73128a134c65f4ccd8b4a21c4307876918b613244a28cbf8442234c4fe87628bbf000452f894f14ce32fc53d8ccd0052008c439876910ea185431e85df14e62a0c612c9cb119226bc61284f6999b009c01283c3079629ac531831d06b625ac4b888c9119e251c4e88c5b10e2177e30a863b0bbd33063fc88a4997f000452f863510ea000452f8635129e299c013802507860f2c5358a63063a0d6c4b588c9128e21c462dc02700461da462d4c798d5e2ffa612c77319a52ffe433843f1135253e0008a5f0052008c1e48bff18f231ac31e8a73150621cc3bb877314c62a2c612858109a6253c27788d1136d32ee3578a091963313c2fa4c9394722762647c61510e932265fa85f4990f290c4ea48199032225a63fcc4114d531e630a8c6b879221d262dc22104a5312e1e48876984b009c011876d14ad2ffe0008a5f079229ec31a887494af0c2c12b4a4f9132233452449b5837a04ea000c001151d260e10a876491e315cc38e48c7841e1dd43a7448189a61d72121c72f10bd04764f6800380da231c4784001823a00040798a6b000612045338ce314d61204533884f1076009c012802306b6090c4b589711192233c48689d1024a32cc53b86371925120641d8ce7004a008c6258a830902233448888c0890326cc240400399ce000a1f2c5810e110f7e4fe8a431359000e08e80e9000203cc535800304860454013802507be0724541863714ee32ec533886119662744467897106aa0d6c2078411063629bc52c8021184a222c44681830a8a32821efc029004a008c092890b121a244446988c9119a27844e589b30902299c63c840f111a19d42e48a770c6e1a345418a7f0b361a9432b424394d6) (ReplayFast.packedGroup 6 0x1a944668b0b10fa234c58588650c2a134c2fa89dd13f2292c4d987731b3126ce58587d71166225a469cb0b10ca1a942cd8b0319c6160438089f31472276468448cd8c5a2bcc5758615114a22a44698b030b02320c4fb887310d2134c2fa89db144a26cc27a8045119927de1d08aeb0b0210c43168af30c2a072445a87031b8627dc57189f908b20ef44cd8ae71a1e2b7a641c76b15d5234e3eb80930122234c43484d30bea276c5128a030eba1da46414dc9990a1c126e3c06f15360e5467d4dc593f227da6e1c63b0c6e2b5c57d8dc1839235cc3828dbf990e27ba6dec84f070d234e3fc88cb8e4a2bfa05ac8cb016a01cc037868d0d2a1b9a465c8cb11a536ee40e8db9948236ce5218a1c9b4b0cc42034da181be04f26cbc08f011a04146b5c3c30275234e05a807300de1a3434a86e8919702d433a808f011a3694465886b15c6234c56b862f020a35ac09d48d390d62b8c4238843160e2c0c36d8af70da22bec2d286a300e601c43168ca310ea2b7c1d083c115b622d40e4830b1b42229c4058db3091a264c46989e10caa13e46cb4da19b4221d2465cda5016a19d44658b069b531f644a4c7250eb9232e3168871119623363bb8ada919718b4438887516061b4457d86a31b522b7c57585810ed20e8445a830b03ea28745108a2311a6232c466897513fa25244fa87070e02072456b83c315c6088418e8d69070e13ac6dbc4311b561d926dac31d06ad36ce207841111162b9c3cd8337080936c62078da38f5e222a464c9f113e62324465896b13620d6c27b80b91b4536be46687af144634da0fac827104a1ebc3eb87d903ea2bfa6d6c75f086236ae3eb88a69b531ddc56d8aeb074231ac1de8ad715c607243148045116a1c146b485d113e5369e0828c989b4b02d4583862d19b9368e25b85e89b4301cc54d8391071e183c42f8819895e137a05ac05b00ae02d440c86d10db61a8240cc8191b2a2c0a6cfc63515ad36763b98b069b3718d46354d998126024441a4d958126024458387731905206602d805710321a8433080b50b5a2bec5858aef0d4619d46ca8ae31b322baa6a8c87b1aa136664578d8b13de234c5208d9715fe21ec3ed8863112d365e03880590f821cbc3d5885f066e0ce414b4d959616204457786a300e601c46ca887b15fe1f04397880d0f4936564578aeb1b1627bc4698a4117fd364e3128d9183921c126c7c0c906b53636110875e9b17188c6bdc5810e01206658580b515de1a8c33a870d0d8e2bdc583887510e235ec40c8ade9923088442b875f192228b240cc86110c621f42ca87770ee62bac56d8b030fc2362c57183c315ae032431388b11032172a6c5c863074221f418e82211b1322c421f8bff1b0f0e1c6c0ca4712f328e44bc4d7b90c60e8443e8ca318d60f1c5718ad715b610fc3b98aeb160601143f08d69183622826b6ca471ab728e450048cf949631f42e3411180ae2974082810901c902d66ad81110d4602d45838aef15f619d4467887315e6185c2c98af30cea1dcc5758b0310d2134c2c085f513aa234c4f788b50e01233e42d8aef15e62bec30b859310de19042ef83cb15d62b7c56d88610dda1d443a787cb096e1ebc58185c706161dc44e88d37119e289a376c05914ba07b410940b59ab62bbc5798afb0c2e044405a85930d462a6c52e885f1ada20e44208861160e2b7c3988733003e35ec1d083c9078e0ef456b8adb15c603cc6b986ed1aff27744fc897c9af721cc39e864101a20dca6b6c0b500de01cc6ad86e70cc6044435186751ad935e64eb8a3f145935b642f8b070e462bbc5798afb0c2e164c54d8a5d10d21cc4399801f15d6190426985f513aa276c46988cd1392280c6a180b9016e04c407f887315c61da43bb876304422b6a6adc70d02232c1c43a811115e62bbc3518675011e02346b68adf1ab62b5c09b83c301722b8c4368aef10c22bcc6bbc59315d618646bac4d3191332246a14d5b9ada2b7c43085930c3603246a189c911a627546ad88690be935ce4368d749adb0e842c98ca31afe0f241e38ae315ae2b6c079861b0bee2754469894510e22bac0228d698ed21dcc58182211ac30c2c12a4111960e2bbc33a86a302222b7c43080e915e6164c6b08ad70c3603246a189c911a6275443485f69ac32b7c047808d00ae29746b080ff0786039c09e4d6181d22bbc5798593011e02340378a9b15c6044c436831d014a04f41d083cb15b61bb44be88cf13ba17dc30c8aea8ddb08841c54111811e02340378a9b0dda2c1c6518111079204f2376c06f153602946bc8112816b2bcc33a807300de2a6c02d80570cbe1bb43508d610e1a02d46b68d730162044c6b78d69011e02346b38d6b027935ce4458d7b15de023c0468d730c3635da6bdc85d15de015c52e8861160e2b7c4388c6b0e8e0dd405580e49ae7023c0468d731aef2b5c09b8d691acd35ce577885d1aee164c3518d731a86032456f8d81080e2b9c6bf83a11af235ec57189dd01e610cc19288cf12fa0e226c0cd7f0742222c42e86a300e201642188d8113ba233c4be8d7915c603cc1c487c1064a0a642058ae69ae72bbc42e8d770d46272446989d51ae6361c6c080c91afe2b7a6b9c9c911a627542c9840715ce21a46bd8adf082235ca6c3c9d1119e25c44e488d313aa0e843518d81109221b46bf8ae315be11641ac841115cd)) (q (ReplayFast.packedGroup 6 0x2b9e03680f911da286c4844a4f863e0d5a520c459073d27664348de49363378c2fa496b97de0e1a0fac96b1abe02d4454843118e62c0c33a84030d122bec3468aef148226c45008a3903e926c66398b031abe1a2457d896b016a22a4218867508061a345778a410b26185c43481f5147227644d88d7083eb28844cb88b50f82222c2078dd710e61da43bb8aeb15b6160418581f49363357c3448afb08061ab405a8c73160625ac52786750d1a2bbc5208aeb13b226c445485930c2e21a454b808300b2015c52c858109a61dac27685f90eca12e40748215181e1f04571888b08b23104217496b880621a46af868d15de19d43448afb18e62c2c67186af16061f844b58897188e21fc5734c47880621a46af868d15de19d405a868915f631cc5208b0b19c601cc038880d0d5e2c0c3f0889f087e2b8c19b8c470e5e358a623cc731abe1a2457d84030cea02d43468aef0f822906581886900e201cc57f880b0fb222945858ce310f61abc44b896b9482290c4f7896b15d52fde18e8c0897bb0c2c41346ed8dda217a527c7d70fc2229458549cd947227324b5cb031616338c3578d8a90330cdc42f44039536297403780b51abe2bcc58385ad1032217c201861317ba18d467d8ded15fe1c94623833719a2129427c8ae711060ce41978dc70d122bec038805900e631cc6008b0310161ebc3ec88ad0f1a2c2c6718a0f0872218c527481995e602d45838d5f08062f7439787310b5a184c31a806f153601cc02d8df71bf20432201ca9b00e620642648d5f15e616b405a807114ba2a6c039885f1bde2b8c68f86731be210042018bf7066237cc2518adf12d61eb45ef87bb101925ae585886715e62c1c5ee863515ae0e9c6af868d15de032443085ad10be0c6c575868915f62bfc6ca8b0b0fd61c945818ce30b021dac3ae89ff13fa28fc521896b143a0d6c40e81f90f5e1d4a68fca9b00e612ac26f4bdd960e357c57985ad016a01c40378a5d153618343058bdd115221d41c884631a3e217c2008dd917ed347e6af8af3016a16b40398a9b1032182a5eecd5f15e616b405a8b070c16132430680e90d1a2bbc3448afb14ba2a6c5858dc31b2e042456b86251bde217c3918bdd15fe21d44388ca310c61fac1d0876915be1d7406489fd0392347c08f490f9472243a6f7cdef1bb2311a6e1cdc3161537ee6fd8a489bb312ac3394dc395c602d46af8af30b5a2c1c306860b087e21d4438876907422b8c43384c901d201bc54d8dff021a0f241e58adf15b60c74110838912f6289450187651bb2370a6ffca9b00e6006c26f4dfd947226c24bfc99f12fd37ee5f5875c9bf3297454d801f188e30526fbc01b015a34fa6fac87b113137ce05a88a89be301bc02b80b381660582623ca5d1536311a6f7c06f00ae0cdc19d81609bdb16b43098109066e0ce46688513003d37ae197885e9bd31f5c3d34d2394ba2a6c691885e9bcf07243854de58bea1d746f1cbeb13b5378626f801b003a12bc6efc34110bd377621284629bb7372c4cc4dd9812602443eb88330f761fac57f4dd78742121c24281c906162b5c1e58ada9af718746bd4dd59ada225a6e1c7e11605357e1238b068ccb0e5442f42478cca091c57b80b50126023c6398b031abe2bfc4408dc30fb21c7c57d88a51616218c5818aeb0b021ddc56d87691616338c35488971ba729246e8ca251446373e18588249b9b20946e5ca251445370e12388709b331dac30e8d7d89a616042764d5f80e2016452e807300b61f0439787a70f4a145400e84a509620a5c6008c838662217a332c247016a01c40398d951aee2c1c6418d7d101a016402b8073111622a46af842f07ea0fcc33287aa9afb01c4039880a990701c40398c829aef01c4039872f101533c619a885e98e71f2c04980910ee620da466c5a50c15091e05a88cd0dde091c6788b0693a3274463983589a8f10e444c4247960e233431b8aeb0c7a2b5c577861515ee02d4038806f00e6091c41d8839107a21044308adf1aee2c2c45288a91afa351c2314d7d88621f5c0388073077a0cbc22c887315ce1da43b9880b09a61f04397875d111619944ff840f0f5628fc138898507d535de2cd86b918422b8c1de88730ee62c0c4588d758fc2134c6b7ccb1112d308607983ab1ae610fc4e5cd7f0711091e58388cd0c6e2bac31e8ad715de2bdc2cd861500e201bc33a8247161621f443286b913962b7c6b78ae308d603cc1d58d73087e275c4ee8a3f13f2278c4be8657071204fc18d832518422b9a6b7cb0b10ca2b5c2f7807100de19d41de832f10e635dc05c8d7d06e6109439e885f08d235bc62e49cb90ca03246ba4247919a2c1c31b80b5115210c44528aeb0c7a2b5c577861500e201cc33a824715ce116457183ab13962b7c6a3c42511161f2c641c7c1101527de00c801d0b6d272e079886d01920c746a1838912eb2f644e44247816a22a430a807100de19d41eb846313ee350c4e489cb13a2290c51f89f912ea24344a3899512e2091c56f83b108220c7c1ac4247877a21cc3b487730eee2c0c56d8869076a0c2c022824704ad27de05a88a500e2016403980b901922b7c1de832f06e20dcc439888704121dcc39e8665052e1eac40549b3881e222a475c389181e0e1a469c8eb00d9233657b805700b61a846a38afb0c2a02d433a8ad7160e18b45758af30b36) (ReplayFast.packedGroup 6 0x24d2051ca390145267e51f8a2c924b28fc49241e7947e079a0bdca3f02f5262e51f89e2930b28fc4c24933948624ca48fca43123d258e52189e085c7267c17142b5933e0ad2490c99f1241069e4cf81a691e7267c47948ed933e23b24b0c99f131524564cf8914925327e449448e593f223924afc9f913cd25764fc89dc8ab728942ad44a1944a128242bca3510ad256e5198856926b28bc42b49339456215a498ca3110ad156e4e0855a9253270c2ad4531937e14c2250c9a109410b8e4b182e2924f258417142b592be0ad2492c95b0569248e4ae82b483cf24cc0f34921926a079a48fc93103cd069e49481a691ef24940d348f5924e069a0bdc91f02f523ce491817a91df24840bd40a391e6028a476c8f70145239647a80a280db23bc03648e191da01b202ac8e500a9237e46f8054918b238402a400b918a002a461c8c3001522fe45f800a91d721ac4754d0591063412500c86b140130ee4358c3a98630e9c6184c2190da30826c4c8671b1135a61d48d6898a721a46294c0f806e303a5f4c03917d136f64248dbc916f009c45b47c38e5e1f0a6cbc86d1c1d03161d880c49a030ce46804d0390fe340a63fc87f18fd33263928cc881f700dc07d430d81120c320e5c0870395033e01280ce97a721fc5e94203804e080a100c027040103f601b80fc81f300dc07c422b807208aa26cc03b09b112fe01484be8093008c02440478046011a2c1c08b0b05033601280cc9057024c4154d1f8c6a365a64ec043193933d60188cf48b1b024c2c644dd80861372270c04309c1137e02184de809b00f4026458f8126163a2c4c0930b11162e049858a81c700b407140e5805a0392073c02d01cd0c5604883148633024418c41d1811e07420eac08f03a9012e01e804a984f010c613410d807e0432087c03f021d08de0208236822700fc08944c78062131a18bc091062d074e04781d28473010411c4235808208d2109c02f042524de29a8d1e916f1c9c394800b040222dc51d89369c8b07241d884869c8720bc2b188369c8316b43054a0f944a283a4b6ca3912d9282e51f8a0a8f871f0c3d285350e991efe0da84068f7b1ef43df80689c7f0a3420248e791ce01b271ec2bd05312526269894885bf0b8416f83869c771ad444d48e380aa27ac4714e398e12288e5118a2513e938de18e886d01e60e9c1c58d7f0bf538d665f881c9c6703a41c548bb9176002a169c2d305a20e1a718c8551ae5271e4e389a5947a2692717c1f103de1012716cdb9103d38ae33a87049c5303cc58b4e2790d6089c394875e9c4b1fac44b4e23852a1012710c2fb042a09b270fc6db115938762d6885e9b6720744fecdb313f9386e28784b49c33166c5c64bed881a10140c08bec9c2f01b447388d49c2b0c9422483ec9c27384c433886d1745384e5ad886516cd33162d3868d111a33fc4e5c66b0592060460c806888cf210441f883901e6272c707446588ce01ec23249d5875607246b98487198a2752708cdbb17a5383e07986210bf136f64278853140737ec44c4a018eca28045018a39144a291c4bd8dbd1131383659a8bb1176a2dc418584390909382e090811f03922cd40228b809c131a7c34e80689c0f1a6434d80689c0b1ab4384854d0be937b60328067085d35e60dd846899cf185c6aa4c2b98562f260188750905714fc2c4405199ce014401f804100ea01dc5538c41105637741ee482b80a200fc0208ce7154e31045558bc915460884559876f10d6229c3eb87f9158e1c943af8a03144a25ec4158829111610945578c8d875230461928433070d20ae453805119ce2a9c5e48c731c0222a4368882b00ee35e25e4c779192901467008c7300a22f24174880118e622943688e010ee637b2516ca2d10ad2f266398e0101021b9423081ad036e2294646882b182216bc26f86110c6a1dcc5e44dff8e4a302a5e4cce7179231cc43983cd1af31f2c6bc4bc990b21de443983c714d22f243e58dd7840a1d3a6bcc88b106e10ac18a4c118dca06dc2308c731c0230446bc8613193a137c257885f0f96222c1b18df692d721ac110896b0eb9339e7008c730bde0d0c6eb86db0b5a22a44528ce7182220040408461036e35e26ebc3431bfe005400b8a550ee61f2c43988711112222c3168631031e33d46eb84270d4237dc29e821304be20da6ffce0118e601447008c73182237fa601c0411805380e400845b114d38063718c129bff375c1ee4df9805a00c42f44dd79bae20043ff87f918e617bc6f88df90db616b434788a919ce02040d981b70ce6184c25585169bf337c4443818f18e6375c3ff88011bf2019c02f82c51bfe005c3b98df710e2177467a4dff81021b9445481ad036e323461986a09bf337c40c78343085d37de3b987549be71dcc4394df18f9622226f7c889106e063c6ecc2c1085d20ae4158dd89baf103c63988a5114e1b4437186e50ee621cc43886150c5a18d46eb83c108c60ba46f6c82f106a1f3c2c44dd787420d0c1e6837908be375c040831f15662b0c5518ab7153e218402281c90192049462c83589bcb0c7c18e8b549bc3169431685e69bb3162429e88889baf2abc5aa80811b8f118437288a89b872b3c0404d799bc2184a6b8c01b003a377a6b1c66d0cde12c428b48e79476239a68fc4a50a2d33ee016818b009d334642b8d790be9311e01680310bd5)))) (q (q (ReplayFast.packedGroup 6 0x2d247688b4f1686164c33b85f51dc736fc6bd4ee19dc22e3c30c8b809dc3185c30e8b7a92a31dcc4a88b8d16fe2ea42c98d749dbf313c44b49518ee6166c4a88bb11aea2e024a8c59b063e1dcc76e85f50bee0df44a84edd92ba292c72a49518b3600ec2698b7b170a19dc3f08897148e292c4e689351b8a3a52151c2a312a13b6e5048e451daf23445264ed59c9a11241d282211dad0a8e7398e9705462ed45d18bad16a63b5430e8b889dab0c7c2cd8b0b152a3adc76a8ed997761c9466884d317113b5639787c10e9e222444582c51c113ade3b98bbf1712134c2fa8cd1190e1c944f78bbb1af61f046ab42a39ce63a5c1518b4b16922d1c75b8ed49daf36047384ed58b3610e4769ca09148e324c2fa8ed189a62d0a766c7251d77134c4ec42a39ce63a5c1eb831f05462cd45d28b9b0b3610e420883af1136291c526896d126a234452787231c1a07e447ec7cb10f31dcc3a742a39ce63a5c75d861505462cc472a8a4d11a210e420883af090a0c2c76642a38c2a187430f8b7f063e16e474b859b087210445048a47148a29344b68935130a23441f583ed03ca05140a48ed110f20e842428359059e0a8c06788fd12ae1c941404ed18ee62e145968ecf86160ebc2424ebb9ce63a5c75d8b311caa29344688439075e1044722848516320c2c31d8ecd99ba2e7a75dc31f0b723a5c75d8b3308720ebc2088a091d97291c5228a4d12da26144688ec986b20fb4722848702d602640c9814d019e23ec48d4ec788920e2275dc31f0b72166c75d8a63154210e42088a09148e2914526896d192624d44c288d10bea17dc1f583ed1c8a12740f28147028a052445c88c311f2242406780f907460d62760c7250fd6267c75fca45112d3aee2cd831f0b7210e41d784111412291c5228a4d12da324c49a898511a2293c1ac85f50bee0fb4722802703f6025c01d849d028a3aea4a8cb5117822e8459d8e731d823a5c7618bb3175629344688ebf130a335418f85b9151e2b3421c83af082239141ac83ed07d6293c24281450292076c0ff82ff019e23e44a888b90e560a02762c5a9098612d2761ce971ca93b0618f8e971d7e267c2cd8baa9d7f291472a4ebd8abe162275dc0cf1d73230c47e4eb78c3a2d0a75ac63b1d670f0c43a4eb182922f6a757c90501f13ab62c084f49d57022c04387089d532bdc00b8013002a2702753cdc50bea3a5674a87009d4b1044751c30b146d002e25f800b134d3a5624e85cb0b8e030c27185251d293a8618f899e9d3f258c6148d050f1d3a7645f891a9d372e5c4328b8a9d330f0c4394e9790fe22145d64e95897e268c39488b89d27241c4694e918c8221d2747c33904693a364cf8a449d17150c2a088889d131ebc4444e878f5e355a742cb490d4a2d1a741cb8f171a1a945c54e81939a279273fcc4d179939f62cd85f69cf7393c73cc87f10fa2dba73bc87f1c9d39ce7398e75174a1ae45cd4e758d521abc5cc4e73976a2e8c3528bac9ce30c941c34e4f9caa393a737c2870f5139b637186e5002d2fb614a8bec9cd715fc2bc8be49cd32dcc21983ec9ccf06d40b14e65898a1d4a731c2f105ea07da3dec2950f7a1e9a730c7bd0f49397e03f8567147b1eb451e82969cbb01d403c86e69cb7010c01f860e9cb32c845ee8b0c9a671c944318d329caf393c4318e558872226a729ce4d16c635445b04e518fb21e32727cbff16a92f260178bc89c9b219c224889a9c97160402284f49c9301ec4064e478ade2034707c07b0dd53326017802d06e52b4e39b8acf8666217a565c07900ea1baa563c5a90e6a217a561c1b9021d2afe5d98b230c522e1a55dc1b902252ade3ec8bae809b02340264ab3955e2ca41d58b0c955f0ed41d48b10955700340078340954f2c6c0798b5c954700740f985150f592a7e2f4818d0bc92a6e19a85ab10bd2a66084839895032ecc5d0861f16452956017802d06ed29465b28a1b03de0e5a51cc1eb1471290e58783c3167d28fe21983a9090928f63d282bd0f5928de4358a36947707241da848c94730ae41094a37864a10cc1d48221070e28d6663848480930ea411082550092187c6b94a3383ea2222518c8631991007e546801e945f29f45174a2d94f228b2515ca6d145528965428a2494372a4450d49f9952a27e24f5ca8913d5279e53a89e693c729a44f149e194c227824eeca6513b9270e53889c293832a044e0408194ba02024dfca5d137d26f652d89bc807b00ac01e403394a600ca4c8c02113210136015804c809700ac0254049810a0122023c085008d012601a8048808f00d4023408194aa020200bc0170101005600a80808027004c040401f9596007a517cabb003d28b655b801e94572aac00f4a259586007a50dcacf003d27e6569801e93d72b1c00f49e79566007a4f1caa7003d278654f801e93bb2a8c00f49c3955e007a4e0cabf003d26fe54d801e937b2a6400f407780ee007a03ac075003d010e021801e8083010400f403d807a007a019c033003d2646528801e80f301e400f403f807e007a02ac99100a9002e4c8800a928726444a1490193222402036c9eb00d923fe4f588fe91c3286c47048c594362312461ca1b1185268650d89bc917f28dc45f493b946e24ea483ca37120d23ee51b88fa91b328dc46c4953947a254a49cca3d1271254651d8950920728ec48149359472) (q (ReplayFast.packedGroup 6 0x189418f86f30d061a0446d841703fe0d544b48971126631f448985cd19be125c25f46f18d6a1aa418f85970b321bc476c4ef78c6a21c43b98ba90fc2351a76ccabd14fe22ec0fd8c4d15ea0c7c2f78625076603241ad896912e2317c63e891316fe172466f8045097a071409088dd029a03f420b8e1498ef112c44c87d70fe631da61dc915140d1bc6428859115ea2af453f86a30de21bcc2de86830d02349476c8b1b0c6a21c443a860b0ed20f0c2648c3b16b934960fd81ff1a493bd65e6809d11753b661d9835b12e2244c66f8b7e98ef3b645d348ff876616ee0648c771a150bf6522898b148e0c7c1eb85bb172a2a3c5668b051756165433b86a9126a195c32a8723028a05240a384f905fa2ee476c87c1111622243d5818f05760bc435082970a8207ac3a942fd893e29144c58a4d1a0a1cb427d84fd0f0622ec45c88db179a105c0ff82fd056916ee5248dcb148e16ec3548b8d11fe1da43b98ba916fe1f846e7c5811b9d23fe57a8abd14fe25b448789cd063e21c443986150c6a0e8458d8b7f01920d6c1ac8cdf03f607fc20c86f31a16172469884bd11b516ee5258dc511fe2e342dd8ba71dca1f043b9888917522dfc33a8d8a8b772bd455e8a7f14963714523896d063e16ec30a863516362dfc1d980c906b60d640fd81ff0832255446d8ec11a63165c2cc88b892ab1a0477a45bb949637145238dfd063e21c443a87690ee634c45d48b7f16363b042c086231b1601142dd84f691ff3bdc52688d1148a262c4c28a4712da0c7c21c8411075e39141f68a4f06b2121c1f584851dda05140a481fb03fe021c18582ff050225644aa88ff11c6033c33c85950caa24d424f88bf158a2b243b98ee49e17362c5904ef7949a23445238d5b12da10e420883af090a293c1248ef69e13160431487009e0f2cec5998b2f0cee16547834d0b8c4a342a783c6a91542298c18f85ef0872104444d8a47148a29344bc8935130a262c46883ed07d619547228149028e079424f8b0d117618d4482887501f60e841e1838916513c1635180e91865334e2c087db1039026e04d8cd317653c0e2d2862f1df304143064cd39df2026c669809b17813c063958eff8b42267a77ec21f04362f3a77cc09b1df22f024d1c8e713453bee31785e49df3026c5a88e971caa291c526896d1ab6234459d843908223be41d784850492293a77cc41108722a445838b3b09360ebc5dc8485149e3bde11e8d329deb15ec3804eef8ea21d3416382129d731f2c4164cf999f21622753cb3b1d9e2ef26e9c30b09090a8e15185e695ef04141cc409b8136045a28fc30b1475026e31688710ee61da42d28df91d2e026c35188cd0992147c5da8b0b167a2efc5c4849b0b022eec39287d90eba30e450e8dce8a3f2bdc3548afb1762126c3f0851f175d2bde57b8ba90fc2126c5d3851f8e4a1d745f58a491a8d126e3e08eef1c12222204dc62d10e21dcc3b48e9701362d4c5938b4b169e2d0c72a87e10b02374a120c2211a65026e31688710ee621d474b809b176a3ae476b8e548137090431688710ee621d404d8b3d177e2e243148b250786091e7528b668137090418f862d10ea0e8443887690b4a37e474b8e55148e2914526896d1ab626144688ea71dda091c7048eef0a3e1fac76087251a661d7401c84c90c16183c0dc86e90a9210e42088359149e0fac1f6848503b20b3c24380890136126c0c98bce9193168c2d08147179d147e59b8b831daa18a45b083c3163d090618f862d10ea0e8443887730ed216946fc851f176a2c2c59e8bbf1712160477a86751c121c0477789f313ea2eec6ad8dcb0e4a1f643af8825047a09044644ef58c5a21c42d285e51de71d14444451f863e18b4438877310ea16946fc8e971caa291c5228a4b149a25b44c58dc511a23a9c33a82471c120a847778eb90e02147c5d4858116fd3ae61d083d70822383228fc3a1063e25b47768d5b0ee61da42dc8eab0e021c1428f85a30b423bc46998039082207240e38359149e033c0ec8eb89de32edc2c08b829ddf1f54397888b058a0aec3a987a70f56130c2b48cf68a3f24d432a86571d821c9c28f854b028a140c4dc88da9ddb0094013835a9d4f18b443a83a110e216946f082a38bca02e43a28d4506b1045e15181169d2b185c2c98a47149627346498ea71269045e08b8bc1022e2e8474b8e73022e2f1474a4eeb8232171a774cdc50e013a5674a8b509dcf2d343eb8ed89d2b2eac5d9831f0b363a5444b87d71d823b645dc4e958b36291c52589cd192624d46e285f50bee00ec1be8b950cee3a5276cc72f0f821e94444888b18323b7208bce731d2e045c5da8ba3172e2d4c30b8593063e3adc7728ed89da3261c4f289519a0a0faa08bce731d2e045c5c58b99168e2e6c2ca831f0cee25447728ec1173925463b98b9f16fa24063f08cd91b15045e7398e9712a23b947688b4d168a2d2c5a485930c2e19dc72a8a47148a292c4e68c93131637142e585c70bea17dc32a86570e021c1404b849109f605142718117097e033448089a69da33b847728e731d2e3b4418f8b8d174e164c7604d3187420c7c1eb83c316ba39ec21c8411148e29344b6897911a234c45274ed1863e3b947398e970b363b047688b829dcb1cbc3e0888911161d342a08edd831e1a82768c59b09a63b742fa49518ee63b844a88b451696) (ReplayFast.packedGroup 6 0x3c8e217888c9e433c7c3e087d50f962fec4e585ad173e1f6c5ce4c3d87ae222c4448ded0d2210bc44582c111121a440fa840f112a1abc35187d707ae30f466a89951c8a12141858f131e3530f644582c111121a440fa840f03fe07ec3eb831f0c8e0f5c7838359018603247898f1b06161f6c3f48485132a26141f683eb029a30f41404f1b80be2c842ab8b9e9e271dcc417444d9e3611347894f1f8f821f2c54487db15193c6e3238f1a822f045c6a38a471e1f25b478741179a8e0d3478f86b30d6a10e4523896d1e0e191c7908a4d11a210442438485010e0c2c08b87cb15913c86523896d1e0e29144c281ff03f60c7c323888b081e0d641f683eb0186053448e8957149a23445238d5b090a0bfc11e82491a660a0278fc897149a234478f844d1cfd105e20b81ff149d3c7e323834d112e3c6e5238a45130a29344688f1a9e3b1f545fd4f1b92da3c1c18f8eed12f210e42088e45090a293c1ac83ed07d60c2c17f8305047a07ec061814d1ce2246c48e895705020d3c45f8aa9153a2b2478cc3c31be50d3e2cb872b12690d361a686af16620d3c1d088750c6a0ec45864f159b96273a1a7cadb14ca0d3435186af166216b44e58bfb0d221a3c18f83d7069e1f5c44a84110aae2c3477ac0c91c8a3abe66b83588aaf16b431a860d0c16040c08081610ce6159425585171cb62f5439b828b0f4d0d3e5328adb0c8e0d3435a86a30d5e2cc42d689cb17f60a8421c834f11310d365508a6315b20c7c1a684390822226c5238a45149a324c4c288d107da0fac72282db161a3abc1d08f1910ea185431a8b310b2624d42fa85f703ca155c24e8ef49d5f29344688a45130a291c4b684110872191c5278e7f1d5e0d3a1a6c897148e324c5228985069a113478a8f1987420c7c20883b107da2c340cd88750c2a18d45988f178b2617da78ac34d089a225c789ca4d11a239fe20881c1090d0d3644b8a45130a299456d831f069a0a8420b8bfb111239fc13b87c1166d3abe20b831f054a39fe21c83ea91f703cc586434f948e25b47838a45130a0c7c21c841107da0fac5278359013223ea1a6c8971496371473f834d0d060d3a647c59312690d3e1d081c7191e1c121a6ce7f112e191c1a683a1149637145228985148e25b45318ad9063e10e420883ed06ba02640a68875123a1854462895516590d3673f83a1112e29144c28a47192627345318ad9063e0d3c1a6843907620e8c1f68b0d10ea185431a8b310b26350c2fb86f1013a3aba73fc897148e25b47838e7f1e1f10445274f07863e106477bc0cb06b139fe5228985148e25b418f8647087210441ac83ed07d6030c47dc1db029a246c167c93b0401045e52688d1148a2614523896d063e10e420883ed07d60d642428099029a0b3c73f40cf8136033c43f8116819f026c06788fa9d97005c00980409d931e3c29187969d7b31344a9828107de02640a647c58e5e1f143a94cc5808a13da47dcbc1172a2cec1d7868d1112169c62388fb1caa1a8c5838cc491f7191c47d40cf819e026a47dca4d11a229144c28a4712da0c7c21c84111d91033e067811796163b9c5cb40cf863e191c08b8aef14f22cbc5768ab51d961a8c35a86b30d5e2e2c2d689cb0d1e2fec77b87d5087210440678ebd1132265c4ca896d130a0d641f683eb013205b4474c2db11d1033e208831f148e2914526896d130a23441ac83ed090a3914243809902d60bfc06788fb11a53bde1d083b310ea18d458b4ebd9116103c1608439090a391444c830b162e1f5c5c9863510663af430549cb911a22244e5866c9d970c7c323843908220ebc765889a822f045c773c68d111a222416485a7188e33143e087d300d206040c586710bd60bf62b38936822f1a34446888905920f5c02b842e81373a5c04d811716a62d445a58b4505fa2d145a58b490cee16543548ee714963bdc6e283250e0a3c1c43981c914853b9e5a58b490d52389477388969def291c52589cd126a37142e38723096e3c1c3a687cb1ded3c1e3b98ef79686362c5a742fd8c462d0a08bc2fd022e2eca63bc72711ff1ca45e7411781360bf45c78ba50b2a2cd45da831f022e3a5c1eb8c7711fe3a9458e80c91dee3c3c4b4897119aa24cc63e89950b9619d47838f118e4a2eba787c595063e0d64207827f175e3c3c2e589c90e4a24ca787c31f06b2106435f86bd0cfa192c7874ea58c6a21c443a877307862ec47528b5e9e1f2be45418ac1063e0d6c1ac81ff081e237413f8bcd175e112c13d87f307e22264786c96114993c1e4468889081e1eec7064c7787420ecc43a8635163923fe59a831f18ee2c740648e55148e27344b68ef70b9619d447f4ef78c4e2e0276ac7731d871f845d84c778c6a21d41e18ed516bd23fe40d835885fb026c08b82fd175a23fc5e049a5896e2c245688a9303f207ec3a88753117222fc3b487af0f821f2c46d88d317762efc29287df103923fe5cb86770b2a2cf418f8247164a0ecc0648d0b13a625cc20883588de7128c30942478c6a21c443a87730786091c5df42fd8136045c74b82fd1e0d1bc6341868111b90bf618f8e9705fa3b0c35486b50d662e3453f8abd15ea2eac63b8bcd11a6239c4d289071dee2c6c31283b301921bc437988ff1a1607fc4e789d3199625cc1ac841911b62dfc02284bd0af61dbc27b4ed98fc22f4a379c0c90766))) (q (q (ReplayFast.packedGroup 6 0x22fc482891b01f20e8c78749a9935213626b5c1050c6a35aa7b1c4391d9f10447674f618e46336a7afc58119893d2e7a5866a9ebb1ee43a64f5b8ea628e43d54f598afe1c027abc5b50676217a7a8c67b1ea13d5621c8f53882239122bec57d0f6220727a8c1450cad148632b85210cb93d3e02284f29e9b06d405b4f4b836a19c2497c8e1125d149e38485270e093d2611983969e8f05fc05380e29e8b26144ca4ead807600d47568ab09e8719dc5d54f418f82223a79fc6f117993cf64a982809e771f043a94247863e091a79cc6450c193cde02384f49e6b16b477c4ec7864a3b1a299c5330b113cce0e4848695bf2b7c0098017002a278a798c5a50bd1154e2a9849f179d3cbe0cd809d02993cb60d0819702453cae00a89dc9e53005450d4f2596ca3c945914f279b8a1c12792c6a30d5e3c0c5d04f238c5a18ec58c4001804a008c00081209e4325c448981209e3b07ec5ed459f8b3e02742fb4f1b89861792789c0cb06b93c3e18f8f0706b2030c0a64e0d8b32030c2e54cb197d624c208dc6c10235155e3608cb11859033e4738e0d1799026e04d80cf16a62b7c2ab8ee71689155e5938b510872155a769cb4d0fb62d3a6f7c0c70249155e43f83d70aae16e45a583b507522c3c59f84ef168e3b8435785931da5155e56f8a691d4a37b42078b4b0aae226c52688d1090a0bec1858b4f0f961dcc6f78eb79c8616222abcadf14d23a946f6840f0d461abc5a385ad13962fec44382c10aae2c3c0e48487132631a444c87d71e2625063f08b4e8aaf3a942d689cb17f60b1444386910c6a155c305856d193a250426f4ea5911a3c744454e0d91b60d3445d48fd8d5e3c5a067c09b019e2bec47e8ee7171d23f65da887f166a2be45418ac1063e191c1eb85b9087210441d78bb313da0d6452780c903f22c747528b9b0b263adc44c8a47149a24d4468872311fa383275bced51d323adc39787eb175d27b61d78411087221fc18f896912e2335462f8c6918fa26541f683eb1132226c2438485033e0b6c2ac816b060a239c5e680031256236c62689ed0396053436280c90c36167c6a1852b0b99322e5d887db175d26962cb859911752256397874e8b7f239c5e688d3117e236c378834c849707bc14b411792ee29141c4889b01d2322a067c0cf0136045c43f888317760f5c54a8b0b0b7209fc3e0872f1bda22245fd82bb058a2f7c11fc4c70ea5045e08b8b3d075e0c7c2df823f164a091e2088ef4847f16fc59e8bc116122b4454985b9063e191c20882471746185c2c9823f16ce22547838417149e0d640fc81fb0186092c3918b6707ae269475bcc2b003600742d98dde934b1dcc7518bbe8497104418f89351266261c4cb89c907da39fc12548958c2e104418f896912e233545ec8c5f18fa26541c4838707da39fc243848501ea08640b583050497092c0a6423f848e2e8c2c9861708220c7c1e188730ed22e2444a81ff0ee63adc5df86b10d5a0c2c2c084d3090a08fc4cb89990e461c9c4b68dfd1b963c1c1ac84ed01862692692c593174516fe5e085bf0c2e18945d18b2509de30f62198b668b7f2cf45e08b0915a22a4c18f85bf1746164c61e8b250192104421a843703920d644b4897119aa321c63e8dc5132a350c7028a3b0d061a04473830511b530f659e8bc10b7e2e8c2c98b0915a22a4c18f8411086610d421b8b67078621cc3b48b89112a07ec0ff87731d6e2efc356858111a62f3426986f1047e1c9c45f80c312af27446a1423f933e26bc4ff84f5047e1d8a44ac411063e293c4b789691b96252c49987690ee62efc185858104a21d5c41245bf863e10442198b6709de2c9406481c906b225c44898cdf171113be31a8eb28497246c48e88bf118a1a041a64117822e2cec1d7824a892f125c4cf434d8b2e12ec2e3424b822e2cec44a86af0d46191c1a684391132092c1eb8f2100ae01642018f2284970c7c21c84110c8e045c59d834d11321f5c44a86af0d661ad4351824b149e25a466a8c5f132a0fb41f58487090a04fc0b582db010e0bec1858305177a2a3c5668ba11066239c2d688db0ce61474277424b8c8e045c59d88950d6a1acc3578439069a22642df81ff03f21a8c1eb888b111237b433a86911bb2092a2dfc31f08223bd418f8acd160a16fc4b48bd918be0e24474809d07d916fe18f8f0706b2030c5668b0511d216fc4bb48e987120b7c74980fa84970c7c21c84111dea16e41258615178a16b45918ef916c9092e18f843908223bd4591824b16c916fe4c283ed11d20faa125c7d7082210e418f824b12d2335462f899507da04fc5d08ea70b5a20cc33984ef8aba1622125c1fb082210e418f86471e0e0d64061824b130e0fb41f5814d05b624744ab87eb0501092e4e68dfd159a2c145d085ad020a184c2648b87049624d42e387231b05092e0138d250b7e15ec277824b09d922563238e55069b291c4b684171e0e0c7c7768a4d11a229144c28439082239fc24283ed07d6293c1ac82ff03b6030c0a68acd1236247445f8957069e0a0208bc34d075e045a226cae315ae347c5794117869a045c22683d71e4a30f435186af112a3c841eb8f250fae222c444840f1bda1a44527842f19aa0b044ca8f130fae3914242830b1e3530f61a6844d1e1e291c72a444d889a0f5c72a86a30d5e3c9435a8f2118793c9602b805903ea) (ReplayFast.packedGroup 6 0x21d4207861508660eac36286a31fe628bc3688ff115093fce52e8011001e003443680f3071225f44ae8d731e2e166c5168ee713813fc60e486a30022003c00686db0c5a01444e08a7914ea007c33b88b51e123fb67ba84868d8b29b45558a55075629c4219840f10e621d418d885d0022003c00688a511520bdc7f68463150a01f40db86c5145e3fbe26f86128d8b072445287d707561da443680f3071225ec4bc8beb132e121c45a8a8d19821b145444fed8c6218dc53e8a7914ea164c43680f3071225f44ae871389a6365a0eac1d503a21c4c7f5c1ad11513f9e43a802d0056003461a8fe70c6a2aec09a81af835e074a7f4c3c91fc610b4346868f03ea221c034802f0022332442d823e9fcf229445482f708c606dc0d681349fcb22cc3578e769fc7295444681f517f53f8645a8d7a9a1321a46844bd18fb22f427cdc62b1f353f7e06f83709fbb21a42fc8de30ec50f7e1ef84f488e70884079886909a61dbc0228d9713b6277c4a5891512fe0954091847307193f6e26a84d7179d3f66215842d00d130de4458889085610b461b4c25911622243a7818f18493f5e4e489d317b224541c4846f023d3f4e21384291fa53f564bf88569fa73824034854311113f4621884069f9f164c30d80c913a217327e6c18308153f2e20382bb08193f26107874e9f8f214c1ab42a38d2a222444682c9054601a429f8fc58e2e1c840d781d08547061c0c582a29f8711642024fc187fe22145b84fbf87fe2dc27decafb002a004c5124fbb877a0e5a7d8c03b11ba3ec27dcc86b17b224cc1c483870e4e03ac0778be89f6f0d647dacc750b953ece0d8810c9f6315540d2c1a517993ebe1c482dd07153eb62ce84cb0bf13eae05d832306b12f8e3928be2947b216c51e4f9f802a005c01f4f3d8d7a30b2753c60f0ad632726b7c56d1939341e045808509ee2ba24f6c5950cad23a605280e2916f1f9c2678d6e8c9f0b6c5e64249804a008c1be8eed1e42297a093c09b07ae3a9c1248b390c9e1a8c093863116621ae44f68b32889731f44ad41278d462a8456c887f063e1bbc1eb8f9f087210441c18b330d7a1afc35c8b31024e2cbc2ca88b712d2335462f8c69126626541f5844b113207942428bcd0fb60c2479e48b79662104421c8aa115b221fc18f83591e0e03240618b0d09de2ca445b897911d20e2444c80fb149a242446888e112570c0c24248b78872265c5238487089624ba327c87f063e10e4208889b148e25b4327863d0c6e2c3459787898762341a327c411087221fc18f889b148a26141f68a4d11a2291c4bc896d0dde0e0c1ac84870c9e02e40b6809903262cc47ce8b2f01922c340e584ef12562ca448180fb0711193e208843910fe0c7c44d8a45130a0fb41f58a4d11a2291c4b68aa106b2293c24380b901320a940de82a3165e164c45b893485471a542f687210e36158429d858a84933a9c04d82490d460c7c1eb82a30f1218f431b863113da193c5c58b1908220ebc75e8cd71ecd27b63448889111a37b4164842f0302061c337871d0aba162a3c4c2a307061e22093c6951f3a30cc4f681270e353af621c8f8c93db1a547ce8c330e3602940c280e28f1321fc21c8f8d129e264a327c87f063e1b0c36086b9157a2bd421c8411075e3e344cb8995132625b44c28c69149e0d6420b83ed089622640fd816d179a1f6c75e42a3863e1bbc5648a8b16021044151863d0c6e18c45908b93173e3d9c35c89ec85470ebc208843916022b24351887f063e0f5c7cf8ba90d7a1afc35c8b9f054625a466a8c5f18d226541f583ed1132121432782db060a24cc5e6878903ca3cf2151c871075e10445808a8b15920c7c527835903f60a8c5c985951ece030c59084ef16c628dc11082ff1ce22f344bb88bb0e4e267a7cfc6890e3622244468187059210ba362c94914e9047608e86c484933a9c04d82491f1f0ebc7c742a38d2a16941514f899ab6324c3108f88849321fc18f843908220ebc44d8a47149a25b44bc8d5b11a2293c1ac8485049208f47388b631f5618f431b8f9e9f572a345818eb3164203245c98d331dce126c5db4fa989a62dea753cb3b075e21fc18f8ea69f4f15cc38f4fa5811602244124fa3811e024c201871c889721fc22587e9113132863e98ca09f331cbc3e0802f00621d4a05ac0b51f313e86016803114f21a542f640b5811e024c05a87209f3f2c840648b929f3b1a547cdc5a50bcd3e6604780930e3d3e5e34a888c9f2b00ec01b85f89f271c944cf4f918d121b1c38d465d8cba19540a481450cfa2f6a789c5730e41106618f84191e253a9e7c88ea717793e461d78bbd1f1f21fc21c8f8d1ed73b5c44d4ea788722b345828ea70822265c4ca899312da26146348417149e0fb47b583ea9f1b10446e94ea788223a9a7c5c61d1f13134c7c3c75d10a217d27a4c3391e913e1619683ec9f070ed40e4848a9f0308847384f7f8e52086c3af4f7d9e8e17aa799c4391e653dee26984ec9ef3236446f4f77891a3dd646889fa833306643854d8383f2360a7b9c72b117d3dc62658f0e9edf025c07d4f6d8c5e179a497c92f03953dae65a889903f6067c16d8bcd0fb63cf27b4c58116593d9e1d98d069ecb1fd42688dfb18593c3e2ce85f49cd7022c73542478762091a24ecc9312da104418f86170b2617d42cf8f17126a12740cd81e51176)) (q (ReplayFast.packedGroup 6 0x19d40de871c93073c841ad46c5861628fa233c46714fa0c6c42e8011001e00344c18c471112223453c840f178621cc43a863d13c229d43628a2b065e278c80483b31555402606488610ed20044007800d06b225bc5f587730f82007c5448ff789a61c945e846c590ea1854446840f06362174008800f001a0de443680f307563fdc534833114e21b142198a951fe60e2435c887f0d4625dc4e089850cda04fc70a4ff786f20eac207885d188e29e418d8011001e00341a18d5306821a8c60b900913821ae454a4bc3930621746238a7d0022003c0068ff7178627026a9c8610b26186c0648d531ae53fde806846713062234006800f06c23fdc1a083fb10ba004444480610ce21b243e08516a01f186c610500d801a003c4c1888d06c23fdc1a08011201a305c4e04ff786c2017c02e8ff6a01b260c42e8c47178629f2805c87d1b11260e233869514fa0034008800f0d1227045e18982a00f21b46044bc3874229e42c9831b10b600c4008800f00c20034017823f0ea21ddc3b987c10ed229d44ee801f1512186426987250fb2276435186b9152a22a4218838f12d629b24c1ca7d08ce1a5453c8593001a00440078689138219d418d885b00c200bc43a86150c7a278411f88870f822954544886913c62204392886108963432233cbc308ce21d224ec13d027206ac0e94467978629f42338a95150a401c42d8615093a260a71bc5931a1236fc6c54983930621ca24ec6151786119c54a8a7d150a00340078011200e127433a868d138229d443e859b1a12275c649898b13e6291c32a84f91c6e22bc6f98a8c9c6f219442d8011001e00346bd8897151a1f5c3f589eb0f761e925e1ca7d08ce2a5442e885b178638da801c617039234347f4c1190e0938de42d8ffb150a29e430b900710b621c44c1ca790b260044030802f200608fa23bc9eb0f8208fa233ca7d150a00340078011200e127433a885b00ba00b4015846708ee0cc419b89e314da2aec4c18e3714f221847fa8a61035e3fec09b4e379306217442d8bc39ff637e24c1ca7d08ee0cdc536849d001a003c008846715760cc44f18a85200e21d430a89830c7629d44f084d31c6e0884555cca514c9260e19b8a6d001e0034008833113c619d4542805d005a00ac0308a790d4221847fa86e114c2074c09a4477801a003c0088477114e1f5c53e849d08ce2a14803831b10ba0174030886917861b840dc89c10d42166c6fc86150c7629d44f08d0913be25fc4c18a6d15561b1407983a1078e0e2c7f1c22113b9260e30a8a751a12276c5f584d310d23f8c439839d0ed2260a7f1c85b1ff52f0e53e8011001a003c434849d08ce11dc453856f14e22a14803831b01021b9c402868d151229e444187250b26185c5e1832f13c6218466884d313cd2f0e538831b00be0044007800d14da2aac7fc8fe91fc627841d084331fe511de53e849d001a003c0088467150a401c18d805f086206ec23b80810dce117c3468a6d15563fe453c8fe91fc6185c4f083a11fe511de0dd88a3086229c433a831b10ba216c52d8a5300ba0044007802100c2003403f86df1cbe118c4e086a115120cbc2cd88851bf2278c30a8a75082234246498ed088cf402453888a9114a0bdc2188a85200e19d418d885d14b6294c02e8011001e0084030800d178621a44e086a10b3622146fc86150c7629d44f084d31a12072464989f31fc21c1454687f90ffe2a2404087251da21184668847708ce29b2804c8a9114a0bdc21887d70636216c0188011001e00340178331066e11744f18a6d01020e8c4018a890e4a1d443bb876914ea2774269896aa00f2174008800f001a1a8c35786a5152a270445288a905ee2f0c22e8401201202025e1c8a511520bdc42e8a5d00be0174030900708c202045e190098ad219ca803c8a9114a0bdc803885d08c63fe403e81b31116202c3cc8672a00f21740088061114a330445488010ffe145c0409005836619ca7fec30b13b93fd630b85931ae62fd4685449d893a3fd454a885d188e29e453e8011001e003480289e310c23ff2802ca8510ba311c53c861714da164c357831b18422984459886500ba00b40158011001e003419883c914e239dc5238a4b1926371478b80e9026a06f480387050cee27027fecff5152a29f4542885d188e29e430b849d14da164c357831b1842298402e8011001e003480289c1200e3ff442e8abb022606c4336500790ba074c0d481af0cd9401645986af10ca294c010887d0cee3a5463c449d950a29f47fa8a950d5e219442e8c4714f2185c18d8a53005a00ac008800f00420034197833713c629c4430887f1166104421c809b1412091c1e08a47148a292c5308c93130a371478b83eb07da03a424e81350cee06f4382500394ea1da478f87c11d9b3b3454450018e4a27627ffc5670ce13fd602f805d111a3fd41978ff7866e10ba7fac88d14fa2a1442e8c4714f2185c2c9805d0022003c0068a6d10da3fdc7fc83f311522aec0d78ffd13c203cc0e48d731fea277a7fec85b005a00ac09b81351ff721bc5e44ff980ba0044007800d15560d847f386c513c13fde446885d0022003c00686a30d4a229445489c107e60bdc33681b308c53fd61d5831b0022003c006891512fe047c1c480c9086629a419889c29fe321743168df88d8b2aac5388a6d06360044007800d14aa) (ReplayFast.packedGroup 6 0x399c23b8a1a9e3f18cc52e802d005604dc30881cd184d11de008800f00c200340178c35079611dc4ee4c0b8fce2984536831d0022003c030800d005e17bc81f904b0c7a346c1e589dd1e3e2a54733904f08ef302c391872508ed413e3f38a612096004400685ef0c7a3c7c54a8871207e119c016802b0d962aec2db813710be1c44826c7391111399e536846700ba0044007800d086210cc45488a713861b5436b86cb1ccd302e31e88710ed222943eb8c0a9e3f29b421f8011001e00343f38a61209617bc31e8d1b0796277481f8a790b262184436831d07460184017904d138221f435c8221070e25dc4bc899f148e1c8c4508f1f047d41368258a6d087e0044007800d0fce29842f7863d1a360f2c4ee886d063a0e8c5fc868911121ebc008800f001a25ec6e58f1f0f96007c67088b11ab1412e008800f001a286a824c86d063a0e8c21e80f70711411e52d8a5300423c760ff8f1c9def218420e8ef68d831b0426785f4a08b06f409b4d0f874610cc68750438fb637d2820c407138540fe3f38a610b723e8281ec6a31149346e016802b001a04e409e81ab02251f9e008800f001a1f9c50d4d0d9102242e392895a8fcf346c542811514da0c741d18a5d00ba00440078061001a3434517902714f221847eb87e7152a014400f88b51dea091c20789c3111a1a842d686db114a22a422e8c27021a184a3f3c00d0022003c6868a2f14ea3f5c68d8a85204e29e431280c910c20724536831d0746219c459890b1dea03bc075840f08361074446888b0cea1f9c3e58a8c8fcf22cc53688670b021c2c4308a6d063a0e8c52d8a53004227cc4f789fb139a25b44bc8c6911a20d6c1c387e70916076418180ce9faf29b4233805d0022003c0068431086610fc4e18a95114e22a436d86e30dca399e733808105e21032485cd1b150a0034008800f1a1a28bc8138a790c4a032443081c914da0c741d1846700ba018408f890d121633545ec83590712103c2088431087e270c54a8407111a22a433186a09a1b346c54281c914da0c741d1846700be0174008800f001a17bc436861f01e63434516902d1382166c3528c210bee2a544ef8c9312fe27cc1c48431086622a445389c30ade399c373840d00f60a643fc879b003e222445a8e2a9a1b29b4079861f10da072418e83a314b6008443080c90b26047c486890b18de33545ec8c871a1a0d641c48faf1e2e17e4340868308363ec268dca6d063a0e8c008800f001a40f453e886d01e640847eb8d1b13cd3f5e81e8a7d2042186c064886114da03cc436831d0746206c7eb8cec9a37164c30d80c910c23f3c1ac896912e2321c4898d1a93a3032430d89d11a1940f63188115068640ee43a88710eee0f3281cc1211a420e2a81bcbd913dd40d63f888e688a3219c22883890346226a819c099029540c64338451205f03bc1c4502d806200b4346902b8b4e17aa814c6a910fa226c32b8431027e101a4c6c8c51319132e2658bce9f430034008800f145a18e47d050278c5a37e62d28df88aa703ac2a9502594e2112419286af2039408e3928c0aa0430044007800d145a18dc7d0501f92fe0e2a80ec61f1fe5406e07b85f6a033004403087990a2d404e008800f001a16542c99012981721ac1108c0b08ce0e841d28cc914d1119e008800f001a119c50d50178fb232463928c909cff10dc73f4ced8022003c00686750d1227042ca85ca8fcf1f9c67641798d4a35ea0b8c48b02e212120b9c179090e05cc0b78d4282f305e40ba8d42a02b3c7c3a943f987f20a5a809ca2f0db6270245bc6c1116d404636588a8a01b1a947f049a3934612fa804c43f070d351e43f8d469ff70fcc2174ff9837606d42044ff18daa304a7f5c1af1fd6074a52ac8010ffe0202233c4671fe237ca233cff10022003c006801f08ce29943bb882088cf119c534832f14da3fc452a83311ff22a5453888b1081e3a8a7f8c85b1ff621c47f8877315193fc62338a690022003c00683c713ba0c2c4388769065e29b41988a7108660f244f083a106360884435838712f6252c12a8e93808a279a5e4c05d005a00ac09e81390206074a410c05f005600bc23ec26b04de0b9c18b446790b62f24006800f0022119c7f88a7910c20c6c42d8061005e1da453a823f0eee1dcc3e087af13ba007c54487250fb20ebc410900908fa28ac31384ef14c12086008800f001a1ddc4ee8773003e0c2c23385ef075e216c01780611fe208fc3e08a890fb21c943d78a750ed229e418d8a5b14a603240618a610c6a3acc536822110d61d7c5038d5b12fe28841c583871042068407d843b0aee3a4a23ec011001e00343bb89dd0ee6007c1858467075e216c01780611fe208fc3e08a890fb21c943d78a750ed229e443083430636017c02e847d201228ac19b8a71085e104444683590cea25bc2e485cb1b962fac423882109c61d72804c30b044221ac3af89ff140e356c66a897f14420d641c38471103d11f6008800f001a1ddc4ee8773003e0c2c23383af10b600bc0308ff1047e1f0454487d90f5e29d43b48a7910c20c6c42e89cf13a6372c48a8973104234dc40f83590ae62a14458847d0c622a5466f88750da22984306812d0e3d3c8631a8c47879621d25e1c6d111492aae26980450ed2032430d859312de25a44b88ccb190e31f448984f51a12172c66f85730d46))))) (q (q (q (ReplayFast.packedGroup 6 0x324c1ab86c10bea07642654a65837a3cc40e9481b8022003c0068a1b0c2a11dc53e81cd150a020454a86af14da10fc43687e714c20c741d18011001e003431d83cb14f229d44ee859317f225f44ae8d088f37206c0d687e714c200ac01681b7026a01ec02f8011001e00343cd8fa106291e6e40d81ad0fce2984015802d036e04dc30a8135032201f40e6847714fa29b44368081152a10fc54286af11660c741d18a5b14a600440078021001a29d4825863b079629e44ee879b10c2164c3eb889f148e292c4b68979192637147f38ef7070e1b044aa821d17c9206e0e6847701021f9c530805d005a00ac00681d3022611ac7338137026a01fc174879b94ea07343f38a6100c216245328a6d01022a5421f81cd150a22cc23b8a7d07460d0c008800f001a08ec67083cf10de20d400f84d304421f84500408188ee29f40e68a850fce2984016802b0022003c006881b1386412c7f5808112f625f46e5895d179229e43cd85930c2e11740898135079629d44ee8ce11ffa2aec4524ffd8022003c00687d714aa007c45a8dce9d9b16044124bc9a0961f9c530863b17911e6e76681cd001a0044007881b1386229c3cd88a89d9b02044be895d039a00348258feb08ee29f43f38a61005a00ac08981370c2a18ec53c8a751152164c55dc6a31a1102060e6800d0022003c40d89c320963fac23b8a7d0fce2984536831d074600b40158abb026e04d430a863b079629d44ee8ce110da02042188bf8810329e42c988a711521f5c2b786a30f3602044028ecc8f37119c02f805d001e018403d86e1036a1a8420688890f360a6255dc00d08ee2aea7f5c05d1fd53f5e536847714fa21b40e687e714c20c741d1805d005a00ac1c480e91fae04da7f3c41b03fe0d5a7f1c41b06ae0aa615484849faf06f40e981ad1e6306a478f481b8fce2984008800f001a206c5168bc90c76286a5e4c477039a1f9c530805d005a00ac0068feb026e2aee0898abb036e22a240dc1cd150a11dc53e861710c20d0c02f805d07ae10bc20887e714c229b418e83a30022003c0068a9114ea206c4bb8c6f19aa3bdc527835901863f9c1e5888d13ba19d46aa84bd0972411a40dc7e714c211dc53e8a9114da10cc1eb886d07460174008800f001a39c47f383cb1fc511de3f38a610022003c006881b08ee1f9c5308103005600b409b81ad00ba07340d78bc911522a5278fca6d0746119c008800f001a121c687840f20812f263f38a61039a11dc0818bc914f22a140068011001e0174015802d026e06bc30685ad138219dc2c881bd10c20644536831d0746294c0108867116610fc43e86a917fe291c5228a4d12da25e449a898b11a23bdc1c4838703c619544f68d0f093e027474e814a9bf318bc798447788ee2a542338011001e00346fc887d10f627044f585ad048537e63f38df9001a003c0088a6d08ee2a5421f81cd150a22cc433805d03a61f9c530831d074600b4015813701d20e244bc8a471136226435489c10b5a2a542338011001e00343f5824313d537e65308011001e003440d44778fce29840068011001e206c23387e714c2073402e81d308ee37e442f8a6d006200b401581370bd203a453c886b08ee404c4308f1e9ef30a4c2064f1f8e460034008800f08ee1b6c4e08a6d063a0e8c3978a891102215c4bf8fd7071137e6016802b0bfe181c09b4d2780a2286a23bc1cd150a11dc45a88a514aa2a3223bc7e714c22f240e6805d14ba018423b840f152218d445288a9111a309c72086a098173de40234bc98c5e37e223bca6d10d6073402e81d31fae07343f38a6114da0c741d1802d00560044007800d08ee0e240748137103718d450d44778022003c0068979132e121450d8011001e003431a80511792007c1e58ffc847b237448241cd88ee2a540068011001e302c51787e714c218cc81f8477152a0034008800f181628bc0e686c7138221f43518a6d087e219c3f38a610c660c741d1802d00562ffc5238a4d12f223441c480e9026e06f4388881b090d07365368477152a10fc43387e714c20034008800f181628bc319831d07460734074838912f62fac11e860b0992286c2338011001e003443a83cb10e2217c4ee87690e46349a11eca6d063a11dc54a8867074610fc0e680e9071225e452387e714c20034008800f181628bc31988590b5a270443e903f047a22626aec2ed0f4d08f6018802f2029073611e8477152a1f9c530800d0022003c6058a2f0c6600b40158137027218440e684c91e3e02042af903f14da10fc3f38a610746017c008800f001a40644ee831519c2088450087e10fd62a346ae89eaa0330044007800d1f430f2c50d4f1f80fe004426f423d94da11dc54a843f10ce1f9c5308fa110c20034008800f181628bc319831d0746119c02e802d00561f5c80c8137027224643088f1f037a07340b1856d01020bc4827840d148e2934538896d12f223442088a4f070e120c11e8a6595220f2c53250198fce29840068011001e302c51786330206406404085630e3e04b443a8a1aa03311dc3f38a61001a00440078c0b145e29b418e8a9510ce0e8c21f80e9071225e452387d70c6601fc82785ad0d1219ac80c8888a09f0044007800d138221f444c903f91622a4466e8a8c9ccf0bdc23544778fce29840068011001e302c5178633005a3e74536831d0da2) (q (ReplayFast.packedGroup 6 0x103c67684850f3723444e94467801e2a440308777099629d43b48f9915120084233839b001a00840db879b01d21f64392802d10ea18544108eb50c6a29e453e886909a6164c5e889199bc617e2410ca850b0206dc0748011001e00344ee89e313c2043c1d98045204e29e406481211ba224423f3c86301351e6e43a86310c7a043a168c00f001a0044548802d13c60ebc03084311f322a243ec8021143a28a463488d11f1a270c22c8a9505a2218c44c44cb85e608d2030c8111f322a245488021006200bc3ec80610eaa1ebc265879b078220823cdc2150022003400787d913ba08d4185876d05ea207c5108d5b0f35132e007800d002200b44f1802108ce0e5c1cf83a107860f0407489e113ba0c2c3b6881f1442243c4388011001e003430a8e930242048c06481c920422a12030cf9915120044006800f0fb21c944088a91005a278c010846700c21da43bb89dd14ea0c2c1d784cb046a0e5c1cf886f0786278402287e700fa06e408581ab0b161c7c53e8a850c3e134c2c083df17a11f9e008800d001e2784074805d021e07448138a790c4e03244308121121a24446378dcb104a15cc3f344cb801e0034008802d13c60ebc1858a750ed21f64408802108ce0174030807f00f6162c2658397073e21bc1e180e913c2043c0e88045204e29e431380c910c20484486891118de372c41287e78b022a146768720899701ec007800d002200b44f183af06161c94010821505ea132c1e189e1008a09544a28c390f3734cc4538a9489970084233839901d2008400688750c2a132c53e810f09a63ad47ee859314f1132e30a800f001a004401689e3075e008427790270c62278453c8a85008a03240e4825519be244c4a642dd85ea08d2016c02108ce00b401783bd06e50b5610a839e85a30044007800d10f63e644f5424d85ba09320ecc1e103b20d5a126c2d1090908663978f3a80430044007800d0042286a040cd7f0bf100ae1948599133d00860158a6914da0044007800d004210cc3cd405f9e4e266a010c011001e003402f801f005629a4233802d005e0dcc1e489e1078e27741ba840f0996185416a8021145e409c3188a79150a29d467081c9116a01142c08487132e266c4878dfd1b8a049404084f680430044007800d005629a4233802d005e0dcc1e389dd00be007c18583c913c20dd420784cb0c2a0b545368a5b14a6008443680f30fce0e244bd897d12f2252c489895d132e120c0e481bf150a40847f98a7519c2164c0228fad1b2e095409085550432087405e8bce80bf0044006800f005629a4233802d005e0dcc1e489e109960dd430a82d514da017c54a843f084a29c4192824d14fa40947f98a850d722704228c6891be109360158a6908ce00b40178375001a003c008842514e221fc5368325087e219c1b983c913c20f1c4ee840f0996185416a8a5b14a6409c3188a79150a29d445981c9008a3ccc4cb89951326243c4bc898518d2048c0928e7108a20fb465a889b01d6031c10e8c5480bf119c536805f0022003c006824d086210cc4e188a71c0622a452a87f9053206d4206424d80220034007824d00a228ba126c011001a003c0158a6908ce00b40178373079227841e389dd0996185416a8a6d049a2a1431b8a7914ea164c239424d802200340078a6d10d600ac5348467005a00bc1b983c713ba088416a83c913c203cc1c687e712f2265c4be891306ea103c26586150392120c091824d203a1a8c66088a515121f5c81147e780220034007802b14d21f9c536481b8daa2292265ca6d10d600ac5348a6d0022003c00684cb0fcf0c943cdc9c308ce00b401786c0899700ac5348a6d08ce00b4008800f001a00bc265843313861b0621283748997132c16a8a910022003c006801f10e21da40158a6908ce00b40178373078e277418583c913c229b453a804504420e1c66182548b872974008800f001a16442ca859320262704517860b114a22a47c889190356309a265ccdd152111de30d8d7285ab00ac5348467074233220e6c02f006205ce3e58df68103170c385402b94da07345428081152a22cc21f817305aa00ac52688d11fad00ae0b987e714c200ac0168a6d063a11dc53e886d0746020454a843f05aa0e240748137037a412468d81cd150a1abc4598a5b14a600440078021001a31e444f883b109a21f416f8fd71382265c4cd902d12da324c6e28a790c2e2a44702870507962f344ee8fe70de10b560b9879b08ee29f40e68a8501022a543578a6d087e22cc43687e714c20174016802b0022003c006897d12f225744cb8a4718f221f44e0902d14f2185c78b80e914ca04da0b9c47714fa07345428081152a1abc536843f116621b43f38a61063a0e8c52d8a53005a00ac010861510362a4431d8a7914ea21842c984cb12ee25f44bc8c6f19aa25746e28997148e05cc78b86c112aa3f8c44f80e901ee237409a8bcd037a0b52265ca6d063a11dc53e81cd150a1f9c530881b01022a543cd843f116621b41d1805d005a00ac1c480e9026a06f40e981a9099629344688f1e8997073402e881b005a1f9c530802b14da0c7423b8a7d10da0e8c0408a95087e0e24074813503a606a40de80f5070e41245428a910c7629e42c9886114ea18543cd86af1166119c52d8a530022003c010800d18fe227c4e182df080e3c7c207899712da) (ReplayFast.packedGroup 6 0x24c0478d5f0e3a1a8c05a86150c6218dc5798aef15d6164c4658d0913b62fac2698c730f822c0c57f876b17a1232e3e088ca86c30d9c1b087511856129c42f50478ed61c947cf50419112357e3448d5e97c32f84583503f86e6029460050258cee3aa2257c4af09bd3e0615684849b3f0e7c12e83989aef057c2054be195d631cc6bb8be1161640f46398b03207e2bec2c0872f15fe1f643b590250c2a07d47c088890f5e20745108a271ab637147fb870915e607246cf4be198e62c0c81f8afb0b021cbc57f87d90ed6016c03987310a2e07d47c0886310f62f8444b8a491b963a2440e503f8e5e2bfc6398b030fb21dac81287230c6e2bbc30a81f50126023c318871d15e61a8c816c5931d75409e0e48dc897c321645f0502583ea41344384fa3921e02e40924f818e5e2c1c0fa88890e46024c0478aff1b2a2c0c39c88710fb23e045778fa319c62bec318863d0e3a2bcc5758ad70d4640927d1cf8115de2bfc6ca8b03160e07d444487d90e7221c46bb8723114a1a8c45a8afb0c7a3e8c5758ad7204b164c811c76b1f3d3e0658381f51112016c6ca873910e21cc439989bf00e6145c39f8d7710b201bc7c086370bd62bec0538ce30ce21b9c4524fa395e61b447d15021933e25dc60442178602085c12a501d909a225a80cc66b1d5130163bc8c04a02b2d545bc824116e5404e46884849fff0e6c26583989ffb218c6fa4a3f88660c9451f8ff39e8a0faa7f5c2950f553f4e1b9836f03163f4a7ecc33106de108e210842300d13f5e199873306e60dbc3a787510316150c7e9c2c900d13f1e19e833f14553e1e61c8c871f0d361630d8d849f43257c5254f9f8c423aea7ccc5a51f013e3639987529f0318b42f24f3b8a8a063c034417d82fa058a798c71903561842793cf0f0d3630bc0278f1f884e222a787c88d111210a40274ecb952210b44464ea5907a20ec3d884fb0f193a7e13d87969d27220474f4e6795c6005400980171455350e2d38fff19fd268630b88610196382408c8d428a07140c4d0891c9cc302c456149e195ae005400b801313c1397618e83a3070d396e2bf868114d138260e386830e09381e42e8397073606dc0874df3907a3f1a6e8cb43169e2d1c3b584d313b235763ec8b4c9a4f346c4368bf8946f2c9c59f8b4f16822d2c18588b5146d346e5b6886b1f0102ae1b980ab180133f61848be4986f1244787400d801a30da676c00d1fa533860068fd8999300347cf4ca1801a32825f9c00d17e530960068c248547003415149cb801a272a661c00d1d4932e60068eca8937003424d47bd801a1ef25f6c00d17d901de0068076959700345654cb5801a398203ac00d00e900fe006803e80f3003403c4041801a0102654c00d1cb5010e006804298ab00347044c2f801a381a600c00d19712ff60068cfc809f00340274bfb801a2fea5eac00d185d2f260068c0080d300340344a91801a2f5253ec00d17f928960c7818308110e3e5e4800d1522217450d89e714fa28bc1c787c113d61f2c00f89bf1942185431b8a250b022aec2f584b70ed61c942698d1917a12f26006838f137e3284548885d0bce2aee0c5888c952b21f435c8896952300341c789bf19510e3e50d88890d2a28941c7801f14fa22d45488a2e94fb003442e8a7c9523279c444868d13821a5451286a50b3619d41c7801f0c3a35ec546c9f319263422544c5350a290fe615d83f8950b0b0418b4a7d8c5a396a1c7c38f111129e60c08160871f00344df8cfd001a01e434e868d0a2a27044df8e090cea29d4512831b10ba216c03a803f008600cc4de8991081e109c15d89c30f5622144f5838f13f21ba445986a90872184c517859b141229144a8c985131625421c7c00d0d3a1a344df8e091fb2109c1a08a751a4e003472e88a9071e37cc50d4a758d2a2222538c2b9052d29b60c18162834b153c0d24a698d5e1c02532c5f90aaa17da530c00d008200fc18d831d063e28ac52089c294bb03cc08f4a5b8362043a52ac6b91aa1294e2cd86a50be923f610a80e9073d23c607888f0834f051c21b81a691e31aec78b42d585aa1d7a0b9c04502e5208621888a88b8708d417a8d5c83ab166c0ea44678abe137a168c2fb0909075635c85f6839b072408f4173899a13ca030c1c117c9017622c88a6806321f435c889a805f166c35285f6805b1a8c454402190ca23f2008c5930bf1003e1748316801b0044007800d143600bc010805d0022003c006802d13c6073400f8f9915121c943ec806107860f044f089dd0eda22d44588a85152a408453a88610c4e032402281730c62075453e84d30b2600c20b9c011001a003c4f090210c4e007c54487d90e4a170c0b986a30da23aec53e41738042017445288a905ee202c230856303a21c7a030c011001e00340e6801f1f322a243ec8725005a278c017805d10e6329443a876913ba185453a88b511622a1454a90210c6218f44308a7d13c207542698593008a0324018cbd113b227fc50286a318de0f9c67688f109e900be018802f152201840b98a8c80c32a440308873005e00c403087550f5e3e645448011001a003c54887d900420f044ee876d06160b4440f4061952201842188f9915120044006800f0fb200b44f180210ed21ddc4ee8a7508ce0e841e189e106160b4440f88250f5e160454290211112222c43080c90c4e))) (q (q (ReplayFast.packedGroup 6 0x3e260db84629f0f19cc335818302c13d9e05681609cef015c4548e771149332602b8013199135766ae8b4e9eab22047a8ccb11b513cf631281c91fd22c2a799c231072d073606483b1039923ae2c9861719a2215c26b84d512fe23aa77ec45f1df93c1e3718f019006229277ec805114d3bae17b880a9d8b0e8c30b831d01e603240e490071a42047a760c2e904d939de0db8c269cbf0bd40494e5582161832049c0570125394e02b86e51cda00540098e67008200fc1cf465d910a19726ddc76d1ca5049e11d812688e718842394db5912636ea6cec3431b69347e4318d9c91970eac4654bf7863a347a52cc8af14b12bce1d38bf69533218c579480986762a62403c80700fe202232ec5950cb92aae4308aaa9ca721ac80b41279126049a4eac61f13a939364348f8a88e70ea42394e1590c2400a706c03b1fb5374e4328fe49b770d0c09345bb90c216ea6dac8930135367643d8ec09b2b00e477e4d8f90fe394a6b4c7d9208d359e4348f868237219408d48cb90ca232a4e8c86113a1354e4348f889a5f21847e74d2390c23fd268fc3a71aa534764598f32848f21841234aa390b62a8a685c3d71ced29664328a5899c721846c74cd390fe395265cc86720112fde4368bf691e3186c4784c03875e3f9a5f0c8b31ea92c2e4308d0a960f22147a849558c462552581c8611ecd2bfe4408f0095f715bc72f4af38e4a34ba577c76b1fed2bae3f58ffc8063219401841d590ca07520d2c08b03492b6e43e8f3c95af21847064a9790c23c1a538c87f1c99296e43f8e1494671cdc7f549bf8c563e72376c3371f8515663988ec484970bb412544038aca413a1fcc1f307f10fce0f58a7086c302b47d94301815a296a0fac0571805024e00a8cb880af015c575408384261d4a039c91513a501c600c8209180101be1d18db480af365402b405b894e16942634059867a217a02bc403160e07d402c80830e8a2c0c5f08057060221c4439888d0c2a016c26185d510be348c2ac842e80b7020c03987c1126e1d140498afb116a12dc5f0807100de016402b805b15de131c1b084a715be10bc42f886107f60fcc33888a91d521a8c33b85951dd6362a180c1f50f822bfc02d87af01262bec581858101061bb426384a706011bb63e08aff01061d143d7809315f62c0c2c08c9b15e61dac56b440394662c1a180c76b1a3902462d2885e81072c1c0498afb17c2020c3a687cb160616043e08aff0f5e1d4454b840315e601c40398f9910161dac0488adb0dda2c2c6718d1d19a626fc510820906011bb65f088a510e2223443985ff06ce1bb2048caf308062f8402c8057012208144df8d1d10be22347fd88a69a3b1c9458187d901262bec038806f00e62c2c671886310f6207450f8a1d141631a43c68d5109f21a8c3549018995f18d46254ae3808a0ed412b4ad79606024c57d8b0b19c621943ed8dbb14b12a5e041809315f62f843a687af0f961f045818aff0b021dac3ec8ff71ab6288445a881c81071da40418af3160e1dcc3bb8adb1466024c57d8b030b021ebc3e08aff1fee356c51088b517b929663578d50889b0cdc22c83968107020c6ce8b02811b0cbc08283bb0735020e3b4809315f62f8402c8581160e1ddc56d808d132e27cc5108083116a0c2c5ee88250f5e1f5c3ec8bc90ea62bfc0f587a6822321840228caf1b1d020e2f784031f322b6c0498afb00e2020c571844d065e0ef468f808f041208d47ff8397022210c41b8840f116a374a041c09315f617bc2018f9915de188c2c08d9b15ae0eb40498afb152e020c52c88b5061607245ee88251a261c2c82b87e30fca3cfa046cb070eee2b6c04683a9089b2b6c2f783b5089902363b48b070eee17bc2018f990602356c6fe89790ba2243c4e6809315f62bbc3118adb0b020234571844d065e0ef468f8045198a12f425c808f03f2082412b82531ffe0c1c10d80e91a3a0482047c32f180240fc00c8ffe811b17bc2018f9915de1ddc56d808d15ae01146b4408d8eee2b6c110886b01262bec3118769011e02341e48635027a04ec05c80e90716210442988550ec617342738d68860325e44878aef15b617bc047808d00e201bc02b807315be416482f831d10d60884180838b15ae03a431a81371ace039c307801b09bd417e56d807300e201bc56f809315f6188c22680c90392337a82cc3a520b1334e3b88cd29a2303241d3835881231ddc048808d1a2130b63598c2ca03f0f141b94559867e1562688c20f1a21124680f8a06860321ac110831d01262bec2c08629008a17444bc8dfd04aa094c1c58cc509ea0c040fd849109a2417a4c6c425111d107e4c6841ea0d7385c0235069852a1e9a633c5ad18cd419e1178396a0cb00640734d3d886634f2831c8a50fae3e7a4dfc5b10b5e26fa830c31d0715417e54b808314b203bc0758bcea0bb25a41ab505b8036038a82cc3b30899415e15682b30919415629785290e15414e155830ca0a31aa444b4fbb865e3eea010c6170041333e45986a9199d413e25584dea09b16c442f504b8f762222820c59b0d7234220d0c89b034217da67ec30319f93a3e1cc8e8f0739357e0f7840c8237321c634811a997f08241ba4c738ee2295e02283b514ad302625b8cbe8ab30cf44df454f8a9e156440e4bd18fb6351a465c43f1811024e0498b06816b0c2c2464093a082) (ReplayFast.packedGroup 6 0x4ac2f24e6d802e136c736410788c2041c1cf50c789721972862c3bf009a04da6f7cdc50e1127e639086cf0b150c1617488328553004c00b89f884af0aa418282568387070c6f750c3821216c430950c1906a20b41618314a17f144c14b50bd830e0742517c017002600545174d298cea34a285dc18d01c942e6136826b057e0c5a85bc803115942d619783b91e6542ce03490b1898a1792857c20906e539b673685af0c2542b63718612a1571164456503599b21c1a3f9c7f3206942a670188a70ffe3322853cde11f32062c2a18068a14b19b433581570a1601a2851c48519ae0d5a850c62d119938fe2138e3e93ab2e845918bab177a2ddc5b28bb308661a9445a89d4a13b220c4408b6e9c0f381c1178040a13732843a2818b0bd93dae5fe909b1e47222c4448ebd8d3a33826eac2bb0535346e45a8ebc8ba710e42e945d78fd6375469945d38b4a224c2d38b99110a2e8442e8d1b1ed618542e985d70c6e3c8c5cd8e7316fa072444d8a4b149a3714468870917c216045a38b9f213a0dc27b5cd1b0b4a21d45d04ebd86163e0a68dc5a507ae2e842d38b9907423af45a383c9077a0f1c58c8b5b16623dac68d8b9b0d2a0f24151909f911a4276444909b8f9e338268dcccf148e25e468d4f6b874216945d085a71732174c31b888d1736103c68e8ed7199d3af61d085a51126169c5cc88851742104475e86371e462e6c7398f6b1a393af62d28ba110e21dcc1d085a51126169c5cc888517422e7c84d8b5b07820f0c59882a31d7a39cc7b5509b8b4a2e844388777173e10447518b30a1332d6c68d8b3085230a4400a509784e207da732c22f0ef5176e2ed842b085a39922edc85d06ea42542ed8ca1111d425642e80e106e9424e44790918852109c034508f911a2224846c4291941422e27d8be49ccb21640348ca11cc93e0626986b916fd0abe1598f8085530abc1544f4382c601a40d984270512101279dcf431765015e02b8f3a9fb3015c7ec4f2780ae3c9a787c0571e1d3f5e02b8fd6801b015c0064ced80ae33b2670c05719c1328602b8ca097e7015c5f94c2580ae3092151c0570545272e02b89ca9987015c6614ee780ae3b9a24dc05709351ef602b87bc97db015c5f6401580ae0052009c0570025005e02b80169cdb015c7364c5580ae3152617c057185d33ee02b8cfa97fb015c5fe404f80ae013a5fdc05717f52f5602b8bd48097015c0254c2780ae309a034c05700d12a4602b8a9094fb015c53e4a6d881610140d98a6ca1131eec3d450878b361a94684508581be061c0c48fdf10ba179a0a0c8df0282234a841c18102c542061df8af6a0ff0ec47d5507d8e621ccc50d42c780ae338444582c706e93ca602b80171e51370e02b86df0dc2370a83cc05720f21b943718012a0f722ec46e8321180541e602b86e50dc600547368a1aa0ef229c72f839e9fa7015c1078fc90ea2150c7e95075887e2efa839c22116bd41c6420883920df10fc1c44a03907a20e441d87e10ed6280a836c71b0e3e14f42c5505f90d636a45f78388a0b3015c3688cab114a1174613860b0c2216c4086442380ae108a827c05715221e9a795c057002e3caa819c5690b5a19cc633866b1e9b060c7b34d65814a043262bc45b080a0bc445647bf83761efa610c63118ad1a4e02b86930d2e01a2569c61d1a111e6e458843f113d0da6427884d0d5e3082007c7c100ae003c76590190cea213441d888b085633842128c55185e14dc73c8b6b16e22de43cd903315a60a5c42d87351152229c4e186a30ade20140098f4d03721b9405c836901a20e645b685cb162635945aa42978f561e94178829695a7015c3cd800f1116109476590191cf22de467085370856315439b87ab0f4a0bc44018c0111522b4c37289f68f37015c007888b084a3b2c80c8e7916f210ac6178b7118aa2dac6708537031e103c0068675049632d417b8803203a22d46008461036e06cc5aa879b0e6e1eac823c3f30ea540ce30a862516ee31ac589479b8862213441d90330f56216442d8735138602dc05c80d1162618941d581c90b961e6c2434c0180ae005400980171385003e7659019110a003c5d5424b8f4a411c3d4400f80ae3b2c80c83d71d2e221413f842b031e221c6708537185e2e948278c55171a19d465a901d001e22a445386a30ade201475486e51732185c71b8b7e801f015c20783d7001e41643d587a505e20fe4125903310060fcc00c801508c22d747518b33078e09941b988750266300282cc057081e0f5c42c885b0e6e1cd44e090330f520bdc401801308c206dc0d98b5d047202dc751836d06d20344599804b04c932d602b8cb4a09f015c45a8ba9196b1fe465a87a9114e411e39b903385de0a5a80ecb75110a2ea280cc0570d1e1a446708bf29d97015c7658888a02f2fac5248a0512ba1f84432861d115e1abc80e8d08a0131abc6ba500384421dbc3b14ffd89a618844348aef0bf7378c2fd4f4d90b621640dc8f4c91db159425585148a1f007428782988287237445d80c1028623b27fdc109073d278e19f833d13c53d9e0d88f669feb06140e84feb8fd62d327f4c46108be2b7a0cfc65b0caa067c8194fe7861e20ca299c55d0a653f962c587169fb718c43054fcf933e29144504fc396820c9459f4fb38a6e145a7cec6170d4a1c02696c3a31a593e2e1d183af1651)) (q (ReplayFast.packedGroup 6 0x47c658b851f165d17ce5c78b9b169617cc58e428187de0fb416c8280816b2cc405a8b9e9ddb3bb45334f7b96ae2d7c5ad85811ef541ee83d8bcca3df2db45ad8433213147b66848b569ef73dec5ab51eb90ba08cc1cf51e997162e3c5698b7a97eb2fd478b51e79d562be28f2c43316c5478e2198b58a3c30c945b251df845203d470651dd814a00fa8edc7a505e21eaa8ecc7e116c629c45ba422d845a07da143c805050e1e9a0adc15b00e9436e19d90daa3ab22b48ea866aa3af45145a851d58ad224da8e9c43f16a943de87b8bc0a3a3183c0528ca885231cdc14887a6a39f1cdc14587aaa39b19ac8e386709f8737947e151cb973a2ebc8de8a08a39311245ac51c7836a44928e2c4d50be9470e5d98b230c4a2e528e0c44916c946fe3f58d46a37b10e45b951bb802605828dcd1b7113235b48dc51b78fc246da8dcc8991492372c4128b85173e25245db51b78fd62eda8c1c8890a821cec3a49182872b0e548dad1a3111146ce14687aaa2fb0cc48be51a5836e33228bdd13f17822ee459d8bbd22f62d928d1cbfb15f7109c661439591121cec1ca912b15f646528cdcb53169e2d0c8cd8b4695f700742328afb0376005a8cfc6610f4a15bc40651838d1a08fa8bfccc71a35228e33088a30f4911962d9801b0a2645fa1cac73b111212dc8c191950946130c8cf91a3072a1a240dd91a4872b1ddc3b991410cbe1a8c33a84310d8e0e5423286150c6a37ac7afcf5f236346c445988b1176146c65da88b5177d46be59e8b5316062c927afc7692352456c44d8a47149637f46e28f5f16f62e3c5c991ad9e122c5a7afd1172356026c4308b2716862d2c7af8b0ea3572dc46c58b68a2b72de45cb915b16a546a64238863234f2ed45cb8b531e7a2c928d1d19f230606ec44491a30d124696375807f08d1468e8cf913f22824654261918303762224351867508621b64363801722a20c148d18bc1177a22bc5d951a3972a2f045c38bbd1766226c8d0cc851b15467e8ca801d0036460c444865f0e761b7c42f90cd001a0d028c1c889232a006c2d99182a33b2dac5cb8db51689466e2698a02a3332e545bb8bb917422d442c98d550e4a0c7c2255197831a063c1ba519591121a348c65193877245528c8cb6d01e62c4a88ed11d169d463e17b88a4a31b33d4444518b976622d45de5189972622d45c75187864a36ea8c2c3bb22a90c1617b8304a30712948bfd17f0ce50e56307885f072a11928c0cce11bbd45fe0c181b302c145f621183749cdf0bdc737824aa2f7451c8bccd6d15d545de2698da898872f045dc8b8716762e8459187250fd6134c0228c42a2c72e0c59b8b9d22c62c7a89dd17722762d1a8bbcde51b6a2dcc8878b55165636ec5ba513b969e2d0459f8b4d168a44ec59351758c26182c31a8360a02b4054595412796ee2f040938b3aa2cf459c5cb4ed39da62d4a8b9c535094a131a8b8c7e116e945be5d88baf16be451c59a516d96ee2d4418f83eca2d704ac6515169973e43ec2fe5167971218645d1516597762e245df8ba309a6164c39287d913b1458e2698f4ea2c30cbc81f839aa2bf2f045dc8b8717422bac2698d6d153100060008a5e8c072e445c58b5916f62c5c3018b92a2bb0c7c20883eca2b7218404d515980fe118a8abc7eb114145561978372a2a70f0443a51518a7616228a7c59313b12b2e6548acaa29b004c00f514b8c462e6a8a4c03f1ffd451e1108be2a28b0e8c5b251438b6616d403c5141a28221fc43d8b72a2832de44418bbaa27b44f45e0512fa25e44fe4318bc0a24b029c892513d90ca2e8289dc3250b2636ea89cc5b30b6a01da89bc86310d62d9a301c0f31ff9137630184dca26b0e4443a513388b6117400a51319ada0902897c09b16ed44b644d88990fc2441a895c2f705de1e9a093c12716a144a60dd81b30cdd449e230845f002944960bf8160a2472d1c5a58b53169e2d0c80b911ca2432e1c5d0861d1765447e399833910bd34d68858ba31a6a2e2288ecb47169a2bbc5a1413b827204ec0c280e6a2371c943af511990d22e8288bcb75169e2ec41238b20a22b2e4c2c98b9ea2271c945c85073a0e62cd2888c5d71721443e5b6859316d5443636f866ea21721a44318ba2a2131fac5dc5107977e2e7c3578bb0a20b134c5ce5103973e44065df8bb721f643fe3f59000a1fb2efc2eb8bb6a1f7134c5c250f9976a2e5c30b8ba2a1ef2e843578bb2a1eb43d487b8b170c3e2e3a87bc6170c362c7287acb9b1716189458c50f390d621a45ad4fb9885201a263bc53b098d113e7dc8933089e31da878cbe9070d3ca60098f28888f0cfc2064445888a111c5e650ef90b2183c306856b095d43b610f87ef0ebd43ae36986cf0553005415450e98a7615043904f518e4a3d426a1c42b0fa2222a360c3310d810b962d38d43126e19c215bc833105a0b9415b87750629439e42d8372a1cb08146154c0b9b96332c40e8c0909d9082e1058376931f071c0e48c0a88a7263c22950e39d620fb2870c0df1bf13ac60a28eb0a1bb1b9486e50df98de171a86ec6e301251efe0da8337081a1efc15d8298a1b70ce403a50d9820a18cc3088cab114a1184613492392da248a86ad0d50819435e33b8b0aa1ab0bb41cf50d39002229a868c04b04c9433e118839ea19b117c230801681c717a454f80e2a19708c41ce50c98bd6) (ReplayFast.packedGroup 6 0xfa1caca9917710c662d9801702ba19ca14fcb89176a3b345df416189520e5445492630d12499457d9195095216cc2518bdf0d2212943398f670c2615043b987770036058403d8319003a08d40d4807d17f61d2439d8675072a12dc8d89237053e0b2c2078ce101ce442c891915b236e487c8c08e8f063617cc1d083c321fa21845c786af171543f604d919d16da34bc5894bdf89520e5445492630d122bec8ca90fd17f644445ef82bb1115444692b8769240d43f69318afb232a129434885b3095219cc7b386f2a18b10e461e501596622e745ad82212235404603b880aa00321ac5b24f5f971e16045bd4afba4ca12a4931854122e6131c2d9867303062bec0344d7d965e08845ac465fa2361d942698b828bf7010c01f8610895335f436d8d7d0dbe1b841ca9263095201844538e5f0fae40442a092650ee6198c32f86a3096e1da439d8749243e08fc770831b0036007400b880517f61a44006888b050a06bc8c480e7081e46047af8f7b200203a445a8b9b170221a42fd5001873a0e8443790c5116a3f865cd8b4b1a5e2c727bdc8b5175d3d7e7bd8b9e9afb018425492630ee61a248d84d7b85761eaa621d1371af912a693284a90dba1b6436d86c700c2310c93186630cc2197c35185410cea0e543b484c70e761ddc00b9237009a2fec3488285035e45046bd8deb1ad646a48ad9245149637146e690151c2a21845a58b431e122c3a70acb8f235a2dea6e6cb93169e21849054d7ba28244dc5fa8d7b1afb2cf45dd8b6716f2451c5f78c8c9af745045fa9137249e291c52589791ab637141e7916f1b162cbc5ac822122212fd689b8b3916c6088487e44a998860184931865f0d46150433a8395096e3d7c80886df0dc22fec348868d035e003444588a7084e0aec3eb8e5f23062f7c00d801d0952039c8c085f38ed21ddc7708d550be620f441f8bf523d221846e84bf5907a20e47708f7b13b6324c6658beb13e635f48fc88611fc22dea2f9cee10ed21ddc6aa8f7b200221a45fa80e9073a21bc86285f317022dec5a18e15162917ce434894913fe28146378dc51af617ca6aacb9f17162e6c5be8b311b1616041858dcd13e92fd67708f7b20022fd42fd8b7a97eb2fd46aa45fb9292134c2fd500197062ebc71b8b909fcf2da45b88e3716d53dee5db911521f640027afd2630d122fec8ca84a9003a006c707868d0d22310c03086a30a8219d425b87690e921ddc885919f009a3b848b291b71fce450414f8897148e292c6fe8c931ab637140d783190596338407391231ef63d7c1e1813501d245a480a883f10c247a280ad19d013646aa7afd1410ed245948db8ee122163d7c8b19213087225245b64f7ba2163dec80a4fe7a346498a621c77300c10f3e5b48b2d191a2d5a030d2630d120f3c36d925724ce0f3c36d839524c6198c5fd806123290f3e1e78c4324c61a248c54c43879e498c34492650d4619d45e28bb3172a2e845de8e37170d0f3e93186891886495c1e74f65865e38721e7d26718860e54931866317f646541e78061a4c20a148a082cd05421a2493286a30cea1da489f8a8f159a2c145d98bb9172a2f045c392110e4a188c7b28a4b1b8a255470480610e090a162138284879f310c93186890d222fec9329267232a198c1ca9257079d310e931868917f6465436f86e122a2005c4008fe6879f2f1400d84b70ed21dd431f81af240e013489e84271f96369419b80e7079e04f46215267a32a12a400e92630cc22f7c9338297057609fa933c28d17f549963469263a32a006c2d984a50952223c3388f4b10be0fec53c5169a22a45a2930c6d90dba005a92fcb93173e2d8c5fb8b20a4bb442c9225211a422225a92dcbc124b322c45de5257978222cc5d9514f89a618648a75255969a2e445d781cd163d493e44d924f1aa241d2929c43f16c949462c98d088ac315842b78832a49f2ffc5b05165a2ce4592926cbbb17062e745d78bb7236e405c240524b96c22e745fb8b1ea4931fe44534e23867a388a1fec3fd0f5548f619e923ca48f164c68f5245a36e225a716cd510fb638b2921cbbf167a2d9c920c31d1b7540265c18bb720122eba7b9cf7311a541d683a8b62a47f47b45ad523d852a103291dc4c522f948e60ae86cd0cdd48de3d291db101948d659a8ea316bd383e03f8e0ea46747747ff52318872351c5238a4d12f22344696922f96c644167678b289ef746dc6a38a471bfa356c8b79105153234cc7bd90fb173d3dee6ad8dfd1ef6452c11084d3166148b65bc8bbf167a3a8c5b35165a2ca2e5a915cb271b1a2cfa914c07d2249489e0948874a44b2c9c6468b3ea4472d847518b36a44321bc1bb521f8e76217a8a5cb83228e2cb2770cee116fa452c5c5521d91a23b3a90dc4df0c2132361108c8ca4333b5c6a352178b5a1b1c33551bfa37e2dc290ac39702520e7a909c43916d1484644d87eb2379483e0498cc90739483630692038ad6137a8e0cd8f24062dca8bdcb77238245ea905cb751b6a2d3a904c0ad007d30f661e8b78a40f2f04902cb770872457a692cd25172d47fe36691ff0cdd480e6a88b74a4030adc3d351ff83521c728fec6af16d947ee19783b906dd02ce0c080b2a20b2e0c778910509d947e62408b809afb2d0c6be8b4a84cb012c1e88264a3ef36ec58651f590ba0e7c04991eb008147ce41282ad1039)))) (q (q (ReplayFast.packedGroup 6 0x234442b529b82c249b43bd872f0f821d4c940820517f6429450d82970b6a142c94d52bb9872264a90bc883063e215c4988961141e4574728813f242d4ae621888aca56f30a450e52b5930e0fb2959d119191e2e82958c7d5040e1d4a957cb7516e61f649565287a22a2edc9438b4ea55b2dd46ac8b2aa55715a428b4cb7996e223a954cb63191a2ce2953cb61191a2cda952cb9d200e2c7a951cbaf03922c7a8bbcb7516d22dcc8bb8b6ca327083c8c94ddf803a1cc46ef52a1914a095a67fc68d19fd4a7e34488a5125a4a842da8d41115229e494f8eeaa5431a244e5529f8ad219ba808c5b50b66450c808529d8fb22e7a8acc07d22b14a6e7a0866d058a4a660c08068a52f1e6444452958866401a949cb5f16b22cfc5858b10a52310cc733528f88222d3a946c56d0ad212d403c492d80fa01ec40541cb925a072a945c673239e056a943c725243940ce2b69032a50308343e2526f90b61cf41b750478e5e411a728c7251ca1353e03285451a9d49b6940825724da1b7c3658dc310021f2c444888b17f61a3c160926ea4e349ec453526d96ee2e1c3ba8b3b04ae33049368c13177244645d092870e4a134c938527da00249f2944c4d324014a1e94288a908c23ca2942c45f115149c65b29201991a2fbc8014cb58e5e1fe43dc8cb524e24802802cd3f0a2e4012892c1ad08c540ae5b58d7d1ce22d6267fccff224a40aa941c72f2256411e82387a6a5033c3c5fd87d11e3d49fe17790890cc2412a93ecc8d16c949ee230845f22d23ca28cfc431233d4876441921ca4f30c944cf50a9866e42a2897d12f15d142a622c90a920ed49de3eb90aa90531a2441451bb96da2da48878d089a7f46ec00b8d3e905322944148888a4db16b436d926d22d222a440092731fdd49d622f88a6a4e71b6c0db81b3218619ca5f6c45b17da01da938ccc10dbe162265ac06500ce32d2937c589106549b636d88a4996b32d4034526b88ba44cc00b801314594736080803e996b142c65a45438d1a169c4468889084a33842a18539239a40aa4cec99d15d549a6548869124cf29f44465265a122222a931c2ed03de08e275fc87f1d7e3a8643f8ea0a3fb1a3c4444e078b5a381a8dfd1fd237d49862d6832f1df2023457b86d90dba07d280cd0191d95381e2d985b51c0d496614a81f6830b06140c3837099f733ec4445253867a102a919c2ef080d487618f8932a42f13e43374d4f8cd6353c33742e58d1a2ff48258889009e33ec0c082e52055482e00b8fbca40b169c2f24e2590f638928d1cb6d063e2d1a8bdcb71063e2d2a8afc08b010e1c2a833c33920cd45466698b40a25f022c0428af109a613d285fc0790a2d429600e8735217d3ee6063811e97db1cdc19e8bec9e571fd426b875c9c7f004c7954e119c2238fc7dc4fbf99c2223a7b2c9c50b053846203840502ae38427b0c87f1f7d38461468068990300ec01c87628a032fec852425784ae2f021cac5011901095e12b925708a2496212bc161227e095c56583950e5e1f043a98bbd0fc2454459d8b77177a330c6a384390a02293490e8b50990308445fd8f408a030b143e0872f041233842858296872b2ee45658b7704ae2ef42808379236e450489f87690872351c5238a45149229346ad89851b9623441ca8d33042a38445a8832f0ef6083c8af91930b5a3d9460a8c810e624772708cb05159a2a3c3b4831f22ba104476783eb05ae077c13b822b170e0d7c2be84d1028126ee5db8baf1de22072280c257236e2b2c8a08161227e1da45de8b7722f62ee45b2832508921c945e98b8722be291c5228a4912f2356c4c28a0b1b960e543af8e270afa133426882291ec214043d78ca11c221e34348858109f2485c5d94501841e2ef45828acd151e191c3a9907d012a22fc4dd85010f1a1ecc0a083ed081e330a7b0cb77160a2a3c5a88f37864a4574696819b013a2fa2720cb7517a62d8a68ec07d0d9a358a565d1b5194210a466145f3941e292212bc1610f9646d472082570e5e1d4c108820917f60a5c7a0850b19c1095e72084510f9646d43ba8161227e1da45478acd160a2ddc59d8b8717722ecc90284390fd62bac5238a4b149a17444bc8d5b1b8a234464683951a663dfc5b284cd042a0cbc56591a31ec202342f983a10d462c8c04a80451a3a072445f8257082a149c46f4acb95964482720c4510f9646d43ba8161227e1da47209141225e2ddc5a88bb91766481421c88610fd616b444c8b95149a1a342f2862f11a22f845914e418f961cbc3a9888919860b145fd4acb8c2a16b47b28e411e6e43bc398873302122b2a903c0ff007d46b6197875306e61cc439992329ec316b47b28f611b4946ae06d8376a3531c9c3ae454f8a9e15545108d5b15313cde3638e409e6b236479b4e418c2a16b47208f350c1a100c55f866b0ce61a2c7b34de984e237a28d1c32f0b5a37ac39887330e7a48cc87341618e8a05828cfc13f22d946561d98120a307226c44b87e120e946069298bc0a2d31b7c609516394721e9a8a8c20d227b2fec44451118442090418e8bef197135de19f8d76a1fb16cc28984b50f4a15b491b4fc7866e3f1a861c4030c253fbe00b8cc91fdd3a3e30c8eba9b4b430c5ef491f8fd6276210dc1fb0642086c48f4bdf8952184a57dcda508160bbc14c45f3a0fa217c3a985b30412286a254c7310e66) (q (ReplayFast.packedGroup 6 0xc4c0278eb79d6e20da7deca4314f1377e4598b9a94f31904438479f96d62dc45b6910f16f22c4c5aa86af201d1e665a588b316a5119652188731bbe119480c83bd25b911966ef88a511520bdc52184651d3211843cf8fbd10061a246a0801314f21e623cfc46514863a644388ddf24e64a7c32044659486229445482f71fd2118c0d987990d1e1a445fd846517e62a4415d928b0f3e3092970d2e1169d43368668b58a5974b2c5a350cd971e2e2c5a28b171ea6331c5794fe9a5ba377e45288a905ee290c0288cc125d245a46ef887307423a647f490cd08c2449c51789e1002630045308a2d0b2603244f5841110d21c94430932d86b24cae90e89689bbf4ba452188a511520bdc23181b31bbe21649935329882248744b48788a64f47f43e58c24a64b245c0a64e299c522e2a6efd1691982377a991c4df18cd4c8610791fa9faf08247eb529b8fc21dac94d531fa63e2dca84ccb9f16621db484c531f8d5e347a98dd31b17150c4610783c71fae09bc13583110471312e31e8c4aa63b07e4037531ba22633fa98cc3a307562c3a98bc7af103938162188ece8de3104418f85930c2e072406483b1048e1e244ab8437086a25a44b88cd5190e37144ca8e05091a2f3418486f0a62b12e46ca531390e23a64320531188da28a2987c979126a1c94953530d841230aa985d1732613476c1f987aaa60f0f2c4395305971e2e2c5cb8b45162e10e45f08ed714114c0e3978dea9f7b3ef445253019cd61c2a916c4331621377e33686730a6e145c9168ddea5ff18c43068e771fb54bf61de8872a52b0c941d59294a5f70d2c2e54c8f991e291a97ccea114894bde162806882ff10c41f640e5814e05fc07247a3863621543d18370a5eb38342fa52f3987a4bc6592824716a52abe2a2853d106d290e773882990522abc3b992f10d12290a978d1fd198622a445289cb111216cc3e08ca125563bac0c0910c948720a43b98aaf24e63b84661840f22921ddc0b088a9086222943eb87690cea2fec44382c50f8a3e343a98eeb25ba4044391885b0ad20de47a68fff07420f0c96a8a43259621a497852cb96da2e2c9658b9aa5e33b8497892f316e24bd45cd52f3a5e64bd4965d2cb16314bd618f88610b26274458a8b1f110632c2979cb6d16562da49798b12a5e33b845bd8b2f17163d7c58b84d325e1290e5938b4716862d2c521886925e7134c2c092f1808a0f7a3ccc8a511121e64337528ba51621643d552e1916a2d2a96acb3916ea2d3c94783af063e4b8288bd11717253ef6454846105ee10c496a88031fd243348938fbd00262784516801f259722d4123522d803616d49558672955f2abc3448d4123fa22243e08ca11a7f06040c38d630cde157438e4aaf90521ddc3b981610ed220342d692cb10de18d466191fd2292272c207869117f6221c16287c51f1a1d4c42d87311a7e4a248d8922d146e44dc97292db25e22cac5aa8b73155e4442978c09b1a8e21845268b8f11a247c2944c1091ffd20363b991b10eee1da4885880d1b9a46fe8ad8ee10fc246b45b68b2b16d22dc426986af0b020c2c6b3cd67143a20928d6c09b21fa46b45a38861171546b62698439140543f65bd88611685203677087730eee05843b48071101a43f462191b72282442c8d891010e4a4a24523924f1a8e46fa406c7c11019452666191fd19c101c63bb8161077a0cbc97385b50b664524197820900e242bc8d680db19414bbe2088c30a0eb46c45c99075222d47fe22585c69a9f2e5c4598b8e8a731a246a0888919c214e429f91ff1a9d4bb65c88b9d00422eba975c3a91b114ba66a18bfb213d4b9e3bb83bd229a37aa84cd0f3202a2fbc84c4a35946a397296ac8a9114a3bf423092d4a5cb2efc4318dcca5c72d043f38b52996332c42404f3788663cda939c5ad24e537366e68bbe85e70bcc11c4e4980fa3922970cb9f1726274459052899ab64a2480a52df94163942567c733159d34fe03a807900ee34fa96ec8a9114a456477552dba36e1f645dd514d8e7a1ce48d646858b4e1a1431b85e4a26300548a64e41976e2ce45b191311c810f7e1ef875ca5b303a47ff52d780e23ffa926cc4118ba0854218917917c54406885924d173a214480450fd9dc22e7c88a9107220133c61998070901b1cbc3a990fd0422082414b8511101a44e46788076901b2034823529b9ab6324c5c78b8b0d5e3932939c8a9253622949398f0705ee3fba96ac80318014b4e1d98d2e95572aac58152d18c7a3aca967c6190c422c5a966c1e9008132ee43184d319754b2e2d692cb0c1947268e48b6aa597182c2018f4c9fd73fac5a952c997221fac5cb528992f2356c94452c79262215c5f5897f251312041e74cff96f62d649448b2e9053095c67f8829200a4b0634492a18f822222802ccc1231520a667f82572542095c414816119861f2c8fe888918261a445fd858905820b14419875310022164398900511514a8694f918aa5374b1c45251fd8fa647f2936cc131e513d363358f4d0ce533fe94d8bb902c249b45de82570ed24a7c5d992c104762e1c950892d19fe2e5479f92c7a0664b1677588a89e7f188c2c087d90e4a2c145668a8f22322e844a484d30b2628146ad89d907ce371451086b10d5a13d4412857d23e6263c1818f3f0e154b0e18f88611ea14b06936877aa57f0c7c4308ecf257b) (ReplayFast.packedGroup 6 0x4bd658e88b316494b6e4b48c8721d53ef63b98fbca5731de49834e2b9b8a38aa866d1e321994ac600d801d06814a8600a8339224e47ac42f459d8b3a13546684d1190c2344293dca0f126106060c084650d1249ec39292a0a4f70604344846524f611444448bbd0f8222c494f8bc0a4f70604344846516ee0c7c5d08b950b26218488c845124f64a869508bb8a51329146a3527b977a2ddc3be88830fb24a7c49a8bc1148e351a1aec86111b6237c45c893b01860d641ae9261875e080292ec43722b9494643080cb0d06172a75fc7e11d7d20a606585ca830311945bb83431052494496e8180a4a3191c2328b771d3a2f145ca8cc124f51bde43486f68de32184378512d912644b277ac8611de9059e00c81668aaf21a42ab5201803248028a6c73b2299263e043898e8f7f06ec3df45d790f6175a72dc8af1cb53d8e4588f62a1371db484d524f90224b6a083c33b020d429e02b90a69ff70cec7fd449b9dce126a926cd43185e427a878c869071203dc07a90f0889f21ac22748eb90da23aa37bc0870ded48c618f92309d2b218474a46f1916a1bc279bc86b1e6d466688c9198828726940a14ed191023b42024cad3009146e643191b8822f219c08b4cb190d232c290bc86324994816449924ea25b442c8964f558e4a3d526bac8651ae93bd61d88ef48f4721043d14a35874628d24abc86112ad32ee30e8cbaa02b224c92e4f43a1e640520b3cf4302cd04461d98110916f219445b42a38c6e0a8a71bc6231c6d155e26b85568d5b21fc356520186764a228eac86b2401197e434865ea2230ebc8884afb86622bea4c7c023131d1efe03d87be8baf218c2eb4e538dc6394a4d0c6831341396e30b8e5a82e71dbc0b9514790ca4c2a3c4c8610f113cae4328f2a929321a44a44d8d90d6363284dc86b228d221e443909aa1db1c94876448190d21202801c86b2005073631281cc9f3b19dc7ce479b90ce1e6a1b4c61f06d134b618e8d2c9ba70f5c6e94ee589363b9220cc8610831467e1dd92609c4b218c71250eb8c3249425f6c80517d9086e394821a9b4b21646d24bdf90b22f7a646c86b1919429e16490a6a1af165486b50d98da24362843c61d210d3b1e4338ec68f7b1cdc3de50c587ae4312857c7332561398636588a48ad71a3490244dd8ad613724f1c6d121d5143e19990ae87f701fc28740b387f602ca0d4c33113c505f60d4817c8c0f181c7304a89894a2a2202bc2c900ad358e46e88db179a358c45c5143810e022424648958f82225237bc1c10dee4bd2808c6b11e5f07043824d638fca308e112875e8ecf1f8c5e641818c8e119474e8b510ece45141d78b3b07420c7c5ca88611772220c39292b3141a261c2088ba10b262ef45e2911903021ebc6508e510d2213e490b866b08624ae4833901083033cbc102820d17f6223c6f6842f0302358c8a1866c8ecf11945ca8ba10b262d4418f91191772220c430872512622fac90e8969256628344cb8987177a1f645d988b50822191c74e8b05151e2f1473f8359149e030c0fc8f2f0f5e3284728878f0d2213e4138827b04fa485c3358e0d2572216442e876718464042797c465172a2d44430911914861d543a784b710b2466433a866d233e475274ed257178a44645478acd172a2ecc5d08b51178243dc2c98861063e104443f843919a6291c5228a4b192624d44c28dc500421c9c394916d1c123cbc2cf8e9ca6371fbc114911aa6171abc712527b88ca2d44521927b228a4c2a93dd27b11514c2e5dc872516a2218488c88831742164c90e89690822293c9859199262719d46f8530b83f212dc3e58754a427484c5c08b43048e2c52982cb8116862f8458a446588ca290c96ec72f0f821d34985874ea53710440374c8f90fe0c7c647528b9a7e2dd2835c72f0f820e543a746ad8872351c786915c853f442c5d18ad116122eec5da8bbf17121f64392876b09a62bbc2c0916507be356c35686b114420a7c185830320d549ce621876d1679489694d8b7aa2770ef43208876a0572184750500f9a362c9a7f0cb8b162e4a545ac4f8b96e22db4887931e9d57185443b4c8f8872351c64792ca9a7f10e488b49cb97462a4c5688b09164a2d4c5da86f1177d1f3e3e78b6b10c22d023e7d137218a351c52389790f9e218491247cf968a3e2c8154465948614e42328e9910e2403c4e585ad0c8114e634485391a8222241648ded1a7e10ba232c465226e45043e78a4324e622244e5888d10b2164442e85ad081e21cc438861523fa452465091b10302358c03f91431baa3aac1e5912322b644ec430931b16d53aae0eb8fc323620e8489b914120ea0f343cf8205218a4c143a881f7259612dc10a8fe125e246dc6a386af148e2914525890f12f2324c4c28dc500020e1c01085f507da0fac7558b1116c203b40cd827b1c1949ce521900f8d1e1a445fd8cc319420b1461287550e6233d2720cbbf236e39023e7ca43201e1f3a860c8b31e79403e8258689201d1f3e97487cf0d1235044448ded009e061c0c0871d0b0e358a3e7ca430f9e16b480789ca9f7b330c3e5932711121cc45fd82c5058237dc63b88368f9f290c9898a431f7a403c44489cb111a013c3e785b3030221cc3378d6307964aac03f855d2181403e347869117f6013c4458fe985823ada7ded2e914863ef42d6887313960f34347869117f6))) (q (q (ReplayFast.packedGroup 6 0x27cc2ce8b05151e2b3445a89a1059a0d0c3be87d9106a228a4e5c3bf2195268e18f8861159a2c145478b65228a10cc47548a3976622d45e28acd160a2e848cc8701202215fc4d1483588220c7c33a868111121ebc3c7827704fa0d723cfcdc3063e21845668b05151e1a8c400927116ca451421988eb11062ee42ded27f21a502ce0c080b30b7a1e7c39292c116e51e7e36586c90d460d0c3448d411112103c1648ded085e061c7de885110961c943cf88a30b161c8430a863d106a1f045db8b83116235d2451c7c122251e7e3e08bba8de3313c87545bd830202cc36586a30b7a2db45bc8b6b16d243ac4ed8beb1f7a2dd43f086f08b7b060405986cb0d921a8c3448889111a0b24207831f22160d0c6f6842f030e3ef43cf858b0e42185431e88350b7a21fc5c492db053d20d618f8ba3173e2c643f08789194e340a2dec861063e442c2c985bd19a2134c87d88b117111e7e5c58b97172621fc21c87e11142291c6ad8b7b0de31dac24045bda216164c2de861922ce3afc5c245bd863e164c66884d321f63afc5c4429f8f122c92059c181053e02ca2cbcd7f15e50a7e14f885110961a8c2cb85bd16da2dc45bc861711663ef45ba8d7516d116f614f8e0f0e4a211441e872306863ef48d88e47013616f45ce87770f8222541f987a68b7b0a7c1a1883d108a3ef48d8809b109621443928ee10eee4b748048bba8b2f2dac5c58b8f1a9e2e5c21c8cbb16f50a7e37086df0e4a1c8c351829f0b7a1bc42cb8b7310563002378cb9d105628ba2cbc7230e4a1e7c37885968f3f20d490546f18e4a1c8c30b86f108224c7c4158b831de22cdc6758bb71ef6134c18592231ace117c6d546f18026005c00a801f13d622d43e089e7111219d471b45978e4a211439185970f3e1bc441ac82b175d1bc639288450e4620ac58f8ac5150e2bf4378482b8f82201489588a68f3f004c00b920b002a27844de803313221bc22dec6e10dbe1c942de880121a60ba43b98835105620ba2dec013002e005465a89ea853f1b8436f8723222602d440287c1114e228c44440b58026005c98540b383021a8c14f88431092442c87988690dbe1b845b68b9b145e104422f90d3173e22d405a83c31e9244e44538e991dfa4c7c66187d71cbe2df43b48b9d166235541cb8581061619d40598825111219c450f87af09f24b7a05acb9b173e22d45c58b190762072405a8788853f06043518fbd053e2db48878b7516d62dc430b88b50b7a1e7c5bc880d25ba2da48a08d748f3f2db45b586170d461b7c3708c010f3e2d5474c8efd23761da46f191768f3f2db45b58617263e46ec5b48b2b13b6134c5f590028b7b2dc45b586a316ea22d4430910f06862c4c79e86750b7a391c3cf89cb16561db48df49cb96f2383c1e08e0713963004234856720ce19c41808399063628f47c549cb837606e47a583990636436c2898f8a8f3f37943cf45bd96e22dd445a8b6b221e1a8c5898f3d0cea2db436f86e118022fdc444888d16aa1ebc2078e911dfa2cac3b6830b255e376c51d429f9f7a0604351831f19fe218414f91b10dbe1b842de8c8f139646c42c9931f1dc233ac45a920b17022cd426989d923aa2adc77e8b5e991f2e7c5d891150c2e4c7c67592bf2506058474c45bd9f7a0a7c0c08cff0d46165c2de89cb916a2e6a2dec1810d463ef467f829f2362165c37086df1986103c2c991b110c20c7c45a8d23163a482c77e878926562eba2cbc343251e497c7489224853f06047de8cff10c20c7c35185bd053e3b845be8b9f15e22e8c53d8ab917361dac2c087e110fe334c6478411087220345238a491496165c96e896d1ab6372c6e2910123721d7c2be91f31c121c2423f81d906b90a7e4e5811510c2164c64790f9053e34fe40692dc991f4be466949cb90c20d0c4e58d3f0fc2323a2dec1811f7a33fc430831f0d461b7c37090cd250e2e7c5cd8a2f08224c7c5be8b3119d6160418583af1d462d6c22f8efd114e2e743eb88831aaa2094510896d126a16f41ac52878b26218418f92cb07863b8474c931f0ed20584941928709a643ac4ec89df0fae2344453843108be3b3c71f52878b26279c22f8efd114e2e0c72f9286a50743ec4ec8cd10fae220c4538bb70f824a0a965c4110b264c7c7708ceb257e4b2c26989d90fae1f6445392230f82118c397912aa5972d5c7518b2ca57f2d8c59c8b8521f64752943c39d110603a44cf89d71e2d279e0098017002a279a866c1810dc21b7c7de8cff063e1a8c1a18cc3081e43345cf8b9b25962c640e4843307621e245ad80b599aa3a444ca80b4a19b164c87a8861063e348c7489225219a0ec43c489d1049225a44b88675190e48746e288891f2a479c3e086f1175d43362c98861063e2c7454e8a5f13c22c3486689a1059a1db418588830fb2487495f8a1d12d210dc4128c031cd54896430831f06862c8496a87890cea25a444487c1250d348e1a1864120752fde5fb8c611a4543364f08efd163d411e1d88b1099ff1a8c5c9918919fe2e5c6699225148d33fe5c586a3219a3d7c7708b7b09a61dac98f8b2f19fe0c2c74c81611ace1f5c3ec88a71722117c3e09046a63f0f2c652530b802a28b2866c411171e0d0c87a8b17219a07247488b2f23e21db44cc899b1b963714382867511121ebc3e08d59260f1f645c84e9187823a426efcddf1745) (ReplayFast.packedGroup 6 0x44dc8d891c11492372c8db804b20ea3b0487c83a10ed6391c71085d6a01f31740388acb08ca1a8c8079137236230fc1d083c71d82363e5b88b8f176a2d7c58e8b4b1b1e10e443092ee9d8341d48a0913723623b048e08a4d11a2436c58b8b59168a2dac0e48d0ea1b7470452688d1149637145248dcb148e46dc86d8625214a43e42c081c91fd543e69098b68a1b725b47e18b13161e297c56a8a9d163e2c4458a922d1b1221842088fe31dee1dac2be8227069e0d72807cacb1c393b065bc8c3d25e22e5a70ec77725b931767908e0e8cc3345c5a24605a01e2c3a038ce1d0cc2383c56584650dba1b6435180710c6a181486d887798ba3102038ce1d009a198456584650d46383c76090db077a01c443b50db99d646c486d8b97176a2efc59e8b2517122d4c9278045039218940648dcf145224541d78124a1b746c486d87e7971e2d2c43087e6a1b746c494590db17222c5c7af8b7b039218a47f550dba36e33ac8a091b110c649145248a4d1b962344866809b260a21846e78b26a19b2da46e78b2a9d83467c08283c3240204ea70ec3c11c1e2b2c23286dd0db2454c31a860500961ddc70e4c5d83ea317270ece1d04623b041ce4e1d812642e23f3c7e716e119865658e0f08ca1b642d693030e5e1f0496e8e1d246e058419c86610ea62f241628f40a1970f046524fb38ce63ecc33650a5975e4a8c7788708a0d73bc43854f33866e11547995049a2f22a6281cc3a307522c9a804c88f0a8e424268bc3a31a2d3fae3848c851c493f9e06490389f93362c8a54f8b93fa426a7aed111176d3d5e6e5897a9e971ddc4384ccd820a3332766d26923693afe0fa839a808300fc020839a9d3b372c6ac46698cd246ca6c3cd8711313a662258b0a9d2333e441b4e4b865222fa644c5931911108e1e4833108463f641b8821101b601a2334c6690811391e3b58ecc9c2f0c840054e0f95960122520c093002e33247338fc71481381e7e582989bcb10747354de388760c0c2454dab8b0233f44124d7990a632e26aac86909aa46a269fc4d31c950c5e3b983169a6b10ec70646e18dc2348e22e88a89a07207c6ed848c9a0347f48484cff99fa234424541c5838a1c12661c1c10e1132ee3ec858115de1dac6d94cb597ba20743ec8b36994f0c0c40f48218d46208218cc5130631323e22d926a95870e8c4bc8c93209239741c491df0be9268e30c8b8488a3268c8a4845090571ddc7e4445188ca1b2c5a9843910fe442c351868908a24b0441588a1148e356c88e482b96a63fac8258940901b083c7eb826a8dbf1f041ca906b00c305843a94049809201848a48b5084d709bc13582e704710c5e3978f5c858727fc80140498092018439282c316da2d045b992e916ea119435183170cea3b2a161c0490e4a214c4288845107a212c23286a300c23ef436f8e0f236235e4415880d20d6444c5ce8baf177648445238c93004203a462e82c3261d20ae69f8b4c8dbf119436f86e122921c943918b4d10562b7a024c0610092268e8a48b40862f2dc445a8b6b0c2e3f9a143c3c71949012623286a300c20a1c7de80491c1e442c8d88d79062e268c5a38ba3173e3eec66987e1042a291c6ad875f0ed62df24d1c4650092383c6bc8fbd2362442c64789a3194e3eec62e8235003234048b58ac2994f46b45a949a39f7a01242328e0f1af2323c8d8910b0d460f044d18fbb18ba08540748ca7176a334c5238c93187e185478b4ca781d2164c8d8910b0d46185c2fb89db19262fac5238cd317121dac69a49a38b262d4c5a5887f0872268a647d1b1169e2ec45df8c5d10fe10e450480e918a7291c6498020862f01841438fbd009246c488584650d460c5c5a38ba316b621fc8c18a4712f232341618b30862f018414380491f7a1194351831718a62ed45af8bb1166a41cc43f832525d5314e18b806108ca0a1c7de804918a6164c86291b122161a8c406906b2282323c93991831976291c4bc83ce991f2efc9548d8123050c5e03082871f7a012462982c3878e1194707880d041e3f5c11c8267150a0c5c1b782c310b63f22629c593218a46c45a98b4b10fe268e65d8b4280933ef423289a32292164c35186df0dc201245a58adf0c2e3bf46e84a3d81da3652024c04922924b8250dc8b5173d012602489a3a2922d1a024c04922922d2a024d1490c2e164c56e8aa5169e2b7c59f82cd00922c9c451931f161d228e6b988359afe4a52024c76d061632341d4897b12fa25e44a58beb12ba265c62980491a26385a3cfc45f21a50a1e03091491689060617a88a680c302cc0c080610d96095c5bb8b951742164c43091190d460a1c39292dd17710a1e5e0843910fe3a845228cd3114222c43f58689177a412c5dc4061816601843928bb90e462ddc0c083430c8e3a746e187c1050e44f2030c0b3178a2e545d0859310c22ddc88c8b05151e060435183430c8e3a7420886df0dc2370c166879f11062ee4402872f0f820a4414390a5143602547ab8b65086620d44b4806f03f222540308752906b2f6464390491cba17d41138e0c8f3f02cc5d98b951742164c5bb91190302191c1a18e9d0f3e2ef46e186e10dbe2f1418f88610d46256c4ae8f1701d2268c41a8bb90e5e1f049508f57050e429450d48358d462e545d08b77176644645e28593063e218466884d709a624cc4b492b3141a)) (q (ReplayFast.packedGroup 6 0x3e5c444818b19410c669488bbc832705c4412854d0631012677380710092064c1b088031cc10d8602486cb03262294454880506c23ca22b2c3ab16450fde108874e86c301243448e61252e44a214cc0172261064e14c819322d22ef20c9c2991022012436583f7253d05ae0c9816b125d0a6614c83611e51141618f878888432c4c6888b408803005c009801513d50fde02486cb11521a247308569221a0fdc6a0436180921b2c4548689036644a460c8d1c86330c2c10e892f09150a6602486cb1cc20bdc4544131a31e32aa080c4b70ed21d52024cee700e204c408080491b864012098c101009240142de918a820301247738e0f0b5a1b6c45288a905ee1e847f7916900e2462a024cee700e20122040cb8b16d62d647148fe110da0202024c0490202198c5218ee725b901260808e0f0cc6012481988a4825f26148ae40498cc6383c0248f290f4222a2080c6631e9a2d947738b951766383c2d680490cc60c645dc86e1177a016445e856518ce400407487250fb204bc282850d0ad2424485f91dd1c3e35dc0af810108620a64591842116a2345c69081cc825f16b402c85650c16319c5de8b650ce61004960815f06c2387c42d812f02624a345c381610ed62a1459d8fb3a37e363245ec66300921b8418c92b68f9b1f3441845658b5a15b42b284011c3d19863308b588a03478c28047a18b5a06dc0d98fb318cd14065c78b451ea62c5a1fec22104a90c667808f290632117489c815d247a0ff403a87a111790ff628083fca5df1c8c4cf52eb97d63632532c8df11b622fc53280f51f5d4ba60689192a5bf083c3aa40b5972622a4609846101694b6e06890e6a583217c9608672a4db0ae414c46e18dc249b2965caef170d4b060af917e9c1f3b9c70752bf841e0f141b752b7901644e479452af86121ecc40f523988f21c2a89cc45d11593fce208831f110610d413d8ff31d9d004601d803700222ae2183c7b3060e207a532c8e7117203d45324f8796e610cc5b04f4d88b222a2400c1c91629012677380710cc6012440288a4809344e43318801177a01245d08bb314862ddc5dc88830b5a01fc5c3876b0b023e1c7a693229f0f1f6403d807f00361cc47c384f9126e1d343d792391ca14a865b8843316bd406e5ea820d00d11ac6358901a80933b9c2f780492273198c89c480190022292948c76b170d36ae2be8daaa517104c46e4663a50e198c6e14ae7806e2b9a030c7c100c222522dec8050b794a1e7738070a4bf40b45c34f5f9c1216044aa8e4709a2497c3844c1198222dc2680c40f00dd198e77386db0cc601225fdcf5f1725198e22d8d0117f6198c1424ff797162e4c7fb8b7aa5072e3c5c090eb17353ece7d98672a4e3117c1198339073d433e22f90ce9f6715942558fb29f1b24b4938479384123e323c8c7910f2549fe29585250e0123065af88c1162149c60d988ac8b3b1c9c2ce526b90aa0fb209ac04d026949a66508069111e0b143a7525f838233f2921c45f139548e695b881c8f23212c3c8523796ae1b145964c1198222d7a919c33d071d3d9e6198e7721413d367a685171f6601947b3517d838e121a210c33122fa108415c840aa44b0ebc586521393fa467a907c43d1c1a3f72563d29118010d0600d801d06822b1a8fec0d30bd147ce6df8708a3bf187426985811acd476631d8c46a37f27f46e751b9892221542394db39b661202887c49109a621446cb4d3f8c3e1db469f449189a621a411083ad01e612448014eef98563bbc1098067098d11de5b68b6b221e2d5423b8b12830b06140e951b5971e47c45c951b392f2345a703ce070819305e60b8b929c230f2c61a42898512102a2f9c87b0f1a17cc6fa4c8ba63219a260bc7db172119be6458bb48cd310fc6c345018d1e42445fd869115220a3433443fd8a02217470887c70a16223c1fe866e8a03217c2808c170f92223a823d319208d46b61e48c34880319cc0af840122fe217a232c55f0e3d02ce3188cdc80e301c405986c708ca1b1c56551a98e4a1e3a8cfc76d1ab13a3618e8e8ca33322c45b1517f8e621ccc03c48bd867e22f2717c2210fc2361a542d0b9047208147178a8504dd0c06180840ca1ff18f44384451816a0aa400b8013002a28bc4f38e3f13d6164c269876f21fd02ce038917f016611428bfc0710d1234028bcc72f051a2a443d5517792d201ba680cd01111945ae5dd924316a5344618e8d10a2cf46dc44c513d8ed6412218cc07b00fa0c62565c6891a8246d421490910a7e306438e8717247218f40e840719c1e01c436d8acb08c944e622d88a8a22b1cc46f551019ab63632807c3a719c53afe08283c31d7e2bda7dec469241d3b065b88b5f191a2cd2038cfbd00e1016639980589c4348cc2054d0b8a7a317641b882d05d60c523f3c7310e6628b23e7c7cf16f6189458a47cf8c4618a458b46dfa2fe3232038cc5d00e244dc56591b10dbe2b2c62e91b108ca1a8c03891371a1629246e59149226e46c46e687e719d61f843e7809b219938769548b748dbf456c5df92730e5e1b7a6c7cb71171e2c745a584110f11342e8ec8d0b23a6227a62dc3cb18b531760388acb08ca1a8c62e900f0c2a012c89b91b10eee387483a8d8f23623b0486d8e2125e62de2710cec121b644dc8d891c11c42292c6e290a4a1b72c5c1d58b58a0eb1ddc1e3880c9c43) (ReplayFast.packedGroup 6 0x63455d417d837a074c0be8d0f0916061c7e889c2919f0054009801705ca007c18580431992184423986d1241622d465485ad1d5217ec51686770d4602cc6cd89e103921c144fd88d11a3612342188ac7081e2fc46744473802e004c00a8ca90b5a3aa4154887d05ca007c3f0804319921844351885d0b2217ec51680b3012622c42398a2b188247d41cd8ebf15be10c41d083c113c2218444e8e3f0192291c526830b139a23442428c610b9511ce43882a90026005400b82e5003e1f840218cc90c221a8c3cd8a471ab632a42d68ea910fa1da43bb8e3f075208846c688531b110c468dc885108e50b9618882e51ed61dcc3e5887110e6222431b863b18aa1a741e683131d6d131e2ca88cf199d0c5e95c8a788623005400b801305ca00f43b9831715be0c443b987cb1a02131c29d806718b934063aa887306ce222a18bd313002a005c0098a2d00e23aa42ca82e51cce21ac3b980b30f9638ac68088811112100467a83169a03218418e885723fe25cc25b875503f234044454e2b8f96005c39187250e9a100467a904a97bf18f4905445184420e9418e80f3221e35fc83042e588a20b9431b8cdc85cb004c00a801708a217ec5178f1913c2482c37382e5198201242008ea9180a279c392859b0d4a38fc3b7906285cb3c644f0920b0392004c00a801708a217ec5178cc9012602cc15488b30d5e0e3c172839f1d5210c4234887d14123c3c7158a4a8bf718b42fd4451802a005c0098a2d21523ef41e08451145e01c400a8017002633240498c4100861dcc6368eef0dd22f7a228c015002e004c51690a91f7a0f0478c89e11992024c6208adf0bde0aa400a8017002628b40388ea90d72114443280c910c202cc64484d313cd1146059867520961142854ccc90126310456f88611e3227841d88017002a004c02490a914c23aa44e18595110a10443c4805112d228bc43489d1126619d4392904b0801402e34a904a9f7b005c00a801300820cdc7de40b393ce02cc30a8017002a004c01e8cc90bf628bc30e862124162784998869513c7328444445fb8b4a32a2059c015002e004c51680b3145e18644f342998d72402a059cf290bf60a6405993328bf74ccc00b8615002600547948ca90b5a3aa42fd89e310fa4cdc99a885d0d46279c31389e11d7e0f241e58e6715be38fc18e82211b114cde30a88751e514cd630a83831e514cce905862313cd4cc606e81cf026d4cbe7cb869505922222995c6950bcd4c9e07a8c0f11ff1d943b187e511fd4c8e31c8f1a9fa70cbc7e9530f97122d0c2dc8b1500e22dfc2ca930b8cee4c0e3548f3ca5ff031c2e5418587920cbc6b58af7035a061297cc54106ea465c2f186a0a5e72d9c5d18b97164a2de430d88a2a5e31c5c38f92c183120742796c4fd0fda1e326bdc057031e1cd43a98541094a35ec0344ee98b52130c2f580570ea52a6e35786a516ce01245ae46cb8b4a2a6c567885f190632a426185bd0d9514863ae875f09a213346ca8bcd0292168c29088dc91833ba452547e38cee44c45ac417796ae1dac5888b5f0c5216045948ab302ee1d6466286750cee12dc7cc8b5882ef2c445ab804504762d7c314876b0b022b845358aa9136e332c6fe891508da23444fa8a21061622d455981c91ac23e0c6e788270eb2230482b821f1e5a1f8c82a817717c94ade5b39137115e1f84354887d112d4a7e7f78d3e8eb30c2c3b58581008a072438589f313ea17446fe8dcb1ac213d43ac8e46a52f21446ba416182c21a12945c27b07d5474e20a928aa18b2d7c58e929516e138c648a81229c33291c4bc8c931ba738c44654dc991462d640e488a316ce2d744598dd30cee3722692cd250092307e70c8c1f171530f661e90c523a52a9e5538b98a52310fc5ae4e19983e38626c8cb191b222e6a919c0730249478e18e8411246546fe11084d10fc61d928d9cbff087e41be8d98a469e0b2d7c3548b5c9c9f264c634899712f2219c7278f0520dd44a68f18867237d35968948d64a47b44dc8a0923d176a2c945a98b6716f20724946cd0f198e34b291ed1b723fa291c526897911a2478a919ceaf1a1d390e8488e43080d46fe8df8b5ea3c73f0c8f151fd9a8e474c44c51e3a31e41bc8dfcb3f16222f845aa518f96962d7c21f8d16a2d321ec43e8ba685130cf414451399dae3d4a753c62d0b4a3a9a898c77719353a9e7538c32a25301f40dc90a1993a4282071c5a50bd2038c052801b221b30cc901860ea17f03cc436861f005d421631d85ab23f940ce44687c9185d4016082813a9fdf26b464390869d23252c5714e61842201a2721c33f246538a626684d1179d071633d81c49c3f3cec5ca4e0f8f9e2e043138b1c9b87222c4448427185d35de396899e9a833564690cdb91a8d34760dc86e699f3150435046eb90b6217425a46e78dce012437545458a8a1a82633cbbd17c62ee212bc04904ad307e2ca859317310bfe17f84351f052a8e444853f0e4120b62b1856f0e3d04f607083c90c76421409e42eb950a01fc1758cf910592a167218e9093d70ea41108c1f1b1924be3778ba31ce638da45ec59517591e864e78c6f199627c427b898f0e151b8644588890db71a6467045438a8601c2365c85d1e35198e42e86d125fd00fe305860f0dc61b94057803f1992201455145bd8e5e2a443a9821104120a5c29b806886c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x540098a6100923aa4172801f116a06a490540b38326370a021c017002a004c024803305ca007c45a920b19ee010c1bc92d1148227844f3817d016506a631b88fe82fb1f04397849b11124c2414b8cf50f8902ce0208a2f00923aa42cd80150026005c172801f0802202c81e8d688087005400b801300660b9400f88b524161da401e8adf14c2010451780491d52166c0598dc300860e3c5168861032610043ec8725110205f20c9ca7d206502ce7338015002e004c01982e5003e22d49058041145e0124754859b10d202cc4e1846311521a8c45189e10c7a311c71f8c8d12fa0ca44ae85f6808700540098dc3211a010a0beccb113cd010e4468a6d185e0a3471e403d809200cc00a8013002e0b9400f8cc9068621dc45a920b0dc21f0471e880b114e118c6ee81a914da2232019c0432416005400b801303ba0aa4664803315be21dc733843f008228bc059803d22923aa435c8031148e25e46498dd313c218f41e4813901be05f44f340f7844222646c38093948e214c8804033808228bc0ee82a910ca010c90580150026005c172801f1992024c3ab8e3f006628ac7de87e10786278407b8d4713863f1c1cf84310062227c4e086a3159503de51583c3075e007c1858a47149a27344688f6313863f1c1cf8431090a103c44682a30cea361451640338eae38fc1d780150026005c172801f0616010451781dd05522194021920b016626f4019843f063a1f844c889e10c7a21c43b492871d52166c43e86b900620a642398a471492293407b8c931b9623440c985f48eaf1d5c733834303ba0aa4021920b002a004c00b82e5003e00f466487e1132227841e591d90c7a04ea4c8c1dd055210fc0208a2f10ca02cc00b8015002603cc579897d12f2257452381d51bea2f4c4e084011d9a270a3abc1dd07823ef20eec0432416010400b80150026012475481dd0c6e28b42db875714c2218467b88f511ff005400b8013145a21844f38041145e166c172801f10d21dac2698f55080223de3bb87c11b864b7247ac9e7008228bc2cd80150026005c172801f1c7e1dc443484d31eaa1004397827f0f82217c1fc87aa8eaf010c90581dd13ce18f44f08041145e332456f88771cce1d5c1888e3e8eaf332443b80150026005c01e907483bb005c00a801303ba3d2c4ee45fb89a6417a0eec041145e0124754859b0086482c00a8013002e0b9400f80b3137a26440198cc9012621a43b681dd1456290462089c315be221418f83af25a2279c4f084d3008a17ec3ab88cf19a2352c65848cf90c20a8c516412f910a051c0df84370d7603c409788f68eaf0ebc208876d061620f43938757119e23946ca8147037e10dc35d80f11aa623d2472c31f0b36052407680bb1f5623944b848cf89a61adc2bb8d668bf71db4434859b1ac225144a68c39190e17ec3b18c4901da03c439388fe83bb0054009801705ca007c3b68041145e21a418580491d52166c05989bd132208840ee80f301ea03dc4f08c6b15be0ca472e84310876229c45487d70d46233c706872903f627aa467c86913621d92194c041145e03dc00a8013002e0b9400f876d10d2012475480b3137a2644019897b12fa2fac4ae8c4913ce134c8018727264d077611083a9002a004c00b82e5003e1db40208a2f10d20c2c0248ea90b36010c90580b3137a26440ee895d0bf217dc35186bb065225ec4bc8dcb132e22a445284310fae122c41281bd1f4d0ca6434838b071a0ca41938d3483bb08841d48869129a25f4128838b071a077442983290876483a2fdc91312ba048c2fb81bd0d4641b2239c86503aa1ae476f405f8b36017a0bec041145e0054009801705ca007c0598a2d00e2164c754805f90fa1ae46ba404393ce010451780150026005c172801f01661dac02182a90d5e1f8480b848110964a5a021c0150026005c172801f0ed6160402086ef0dce28bc05980491d521a9484389db1926372c4f987010cea229444487d7262d01060be80150026005c020877713b9010602186312416005400b80130bf628b40388ea90cee0104733805f0c6a27844f382e5003e02cc1d6875882fb21cc02f80430c62482c00a8013002e0b9400f89e70b0218d44f085fb145a02cc43781c900e205f475489dd0cee32543858adf13e6273486b417d8742017c0218631241618d44f089e7002a005c00985fb145a0b9400f80b300e240943ac405f808618c49058015002e004c17288b5003d0106021863124160054009801705ca007c45a8cc90126310456f80430c62482c31a89e1002a005c00985fb145a017c020839d066e10c412389c280bf010c31a89e1002a005c00985fb145a33240498c4115be0324318920b05ca007c4f38581016626f44c883c11c7e072418580450ee2337c488890f1b96332c4cb89f31a6e373c27a8a3b1a361c2482a82b305c210747d84043802a005c00985fb145a0b9400f80431992024c654861110ba11cc368920b116a21d402f8a2b1ca629046208ebf0862270c56f824713c1017e00a80170026010c664861108e61b4490582e5003e22d465485ad1d5217ec51686770d46164402f8c47078e278479e8ade80bf0e841bc8015002e004c0218cc90c2211cc368920b05ca007c45a8ca90b5a3aa42fd8a2d0cee1a8c42e80b3007a38fc18588cf15be0f3453c8137037a017c0be4a7981ce) (q (ReplayFast.packedGroup 6 0x3c1c64788a9114e20144f045bb80e22e341e088750c2a1c044f989ef192631a48438b8b144a10c422c85bb172d289619b90670732202430080750e6a2062485c90b21962d62485c0710b6e113c8c49113121610c444e8b9316f61dac5c78a7715da2d1455a8675087e21ac21e8b971152229c2b7892d10161b9c1788f21144a2c5c3e78e150d4227cc4fa851d121e356c6e5875f0eba391c1c084d1018a33f2485c89d17222e4c5c68b8f21962d64435890b09fa15e45bd876b09a224a4502875c9447288c380490b968a242c98f8b16921719d408a886b171e29dc5768ab516f638543b589f313ea27ec4bc8dcb11a2345c723857d1c8a03bc20e8cfc889f01c42db86750d46113c55a8b4515da29dc5c78b8d0d4e1aa435586a5172e2e2c45288a9191e3c840288f070fae10c45bd8b17172646245c8876b129e27d44fd8dcb11a236ac20e8e44889f1a8c03885b70cea113c4528f4d11521f5c17b843108ba005c61385491826200c6ee8c1f21e6242c5d28fc116962d7c5d88baf1736218418e872512622fac5778b809217307c485931f16361a9458c490b822a18944854ddd8d4634d4790890b0b22211c42a85950c262d245d28b7f16ba2ea458d80e9208e253c81b8388921733244e98c6f18fa245446889f11af221846c18d0d05562e947e08b5f175e0c74435890a9a1b2c6c5888d0d163d0aae82381cd0392253c45a8001006e068c5ab848b1c8a1c2c6f182ab1bc9374e392831d11023a626c1cba916c62edc686c31d10d634324a7c8b5129d35e65a78b0f16964b844a78b4299934a4c1248aa514ce2b745a78b0f16962d249708b43169a21ac3b585810d564c6419489f313ea243c6ad8dcb1b5236ac0e180c709ce1722124c8611a960c741d18b0b24a2092458d8b1516422c7c56a8a9d0d5622d4435876b0086287c6d5444f80e216dc739844f175a2ed45a98f21164a435c63789f113a625cc5c48675164a33246028b671acf33fc6884cc9976a46c45df894f8b020ca2227c0711a6a16dc33a8cc90b2a1aa435f86bd10fa2b045418af9169621848658f0510ce10fc1d1831d1a9627245ec894f1a2e2ec495c8b1d01d6113a6a5c8610b96032498f8b1c9a6b18546238e0e929f22c421f8867129d33265a490cb174a1ad435988b31e0a4a441d1831d19922ea495c8b1b1dea33fe20783dc99934a445bf862311662af457a8a7f0b0232941e58b1b0192072477a8329049e10744fd84bd19fd32a618e8e9898c32d0c8758b4681af035c03a4c4b863a403a624cb67167a32345bc4bf1877a3f5c1078bed065e3ffc5f3810f0c0237aa5f6c32f077a3ffc03d81b7046a3eea095cfd7065e45547ff812b014a477481f84a909861d425efc63510de18b4678832f011e3ffc3a4860125cd08de11b8bb51daa1dc411d8d5b12f217441858bdf16be41cc1d48d791b192f7e11d804d17bd08de11d804d0ee21744408830b046e2d7c5efc185065e0ef48a68b1d15c607e4048808e846f08ec6ad89790ba20de4435822107523b048b7825106621cbc12181f90b5e16c45f68075046e496257dc29524a52b7e3938efe95972e845918621170d2b1e34990b28d2f038434b85e695772c943ed8b1e94f32c9458d8473163102ae42e80aa94db2c8c5ca8627170d16d63548b8e8b6716d42d9807480f32d7433b8b5e80ef39e444b407580ea01e403b80168c8717b42f585a50c85298643f8885174601245cc4a5396da0c945ad4a4187762bda169c325103a207c2bb82d3088a40bc5e64717a5821c5a517c7cb118d28b631c932a945700c462781d493cf003439f8dea93c31b94371801693bb21a452949c3806e00e48308aa892a7225c170889a8503254c45d8149050127062cd8cb0937b005c36a8f009363165435c8e8e93232d9c5b187e10d362d5443f9137187a26f45238a451ab626c447f8b610e4a318c5ac807116ba16548158b3f1896012c5ab907515de2644559909893631a6c5aa8b6710fe44dc5b187e1137a29344688c3d23321da43bb8b29220a35044d88b3e932318c44388773132204c634d8cab0da204c48ac912520d926463188990937b46648fe4991a26e2d9c43887690ee61ddc5b18b290fc21a6c5aa8991167e46646a089b18f5e1b824c8c69b16aa21c43bb877310c246646da469b9b86328434d84291119247e35c891e91ff1cbc3e088890e9a150461248f5966e0f045b048cf88c2005a44fc88d0d362fca44ed307172521de8ac88a70ade22a23abd273177d11ae03f846a8b77218c2dd875711350af6198842508162bec03182bc8fef04642e542bd80ce0af4350898c8f8b0ef45b3475790fa1f845d445bb913e210c44e45b786621094445888d04fe32843ea8183232e082457d440199421d1c8d5438f95c6360c6624329839218a438542e58d52334a154c6d102610776215888a835349fc2e3419390a60c8419188bf1b2a234c3fb875e82fb1f648cf404391023e4a020c7c10e5e3d6a01eca91111d00ce33b85950b75005e0098f28802b30bc4484013802e005400982e5003e00cc01e88b1055100f60198041002a004c00b82e5003e01247548043007a2b7c530817d145622d490588710c6e18f467b88730b6e0f0446788f482fb0de4021834310e221cc0be8033002a004c00b82e5003e0f3445a8bde82fb00cc0218871002e) (ReplayFast.packedGroup 6 0x134c6b492cf025e1adc4ff8a05140e0f7c50583e712ba11b427985f91ac203b440b8e51092636521c8ccab0c621b442308875114a0e44613861086a70204597805117261db47478b91092205f45108a291ab623441a98ca3168a1a6c7fb8b6b1c0a32aa248d2d1162e0204597805117261db4747889d107e20f43d7869b0dc2222c5b58b4516f6124435186d11f3e2e2a248cb930eda2e4445288a9250a24b44058431217a20b476792bb06a502d60408b2f00a22e4c747889d00e22e345c88839172e22c405a8a21148e05f46a88d470f5e1aa424840b580a22e4c5cb88b101022cbc3b68e8f113a01c45c68b91107217446ad80b506a62e3c3548d511492372c6e78b7a86a718c47fb40b580a22e4c4588081165e0c2c3b68e8f113a2e4441c8ca31d662d1458b8b7b15c60d4c05a89991326372c634817d1b9e351c3d78491971e370c5b540b5972622c459791b51ec6025e34d8b6a80a333740388b8d016a18c45c78051172e1aa404b8beb149215d204bc0b50c622e3c0388b8d092201445cb86a901022cbc5bd8635162e01143b786151d1e2e4453b8aed153234cc26884cd042a15d45238a4b149a243c6e288d11a9e0ed40e48123024a1c1407480970cea31046ca8f0f168a39fc5b545759d1e2e5c5c88d4f1c49124605a8081165e2dec3b78e8f17222d64248824100a22e5a248c081165e02d431a8b1716b20eb46be88411072281c4bf8bf9086210cc65c8b6b172e380c4f088a8816b2dec0408b2f00e22e34420883d1716134c05a8b590922400c58b8a050c7a39c205ac83d1d1e2e440388b8d0c2a2e2c0408b2f16f61dbc41f84d3123e2e5c05a8f190c8102d64088ff10f3e005c36b80b48267253c0e486490e11020686581330eee3a3c98f8081171615d444e8c6d171e1f9e3e783a796f62e4c3b58071171a2fec58b8b8f039246245c98b59168a0e9c53b8aed156a1f9c4a787090cea19ec33c86ab0d4e22244468cfd0f5e103c68147e7a3122e4c5ac89f513f6372c468881d0a021ebc5b58d35111115ee3548fea8aeb04cc5bd931f16b22d1458b83a701022e2c3bb8071171a3a3c5c88a7715da2ad44208839107631b4028903b171e353c5cb92c90c2a1aa40e48c8b087e46cc7f58229133a03bc2ba857b083610745f24081962e2dec5ac8e8f172220fc2f784d3259e365c4ed8beb15de2e4c3e5903b0102370c32041338eee0f1c406820f187e012c3f3813306ed1f9e10783c7009633843e9882b25b61f9a730ce6106dd3b8e6bf90be9dab0cc419a8297094a01d243cc72f0f7221e2747ce8f1d9b1cbc3e0827f1112063c03482c51af608fa75fc72f0f564c2451c9091047a3d02690cd211b9d3a3e7478ebf0f8f1f1c4448c190a82010275fc77711fd3aa67f6894e9d1f1f1c2db8065001a16f444444b1803a12c414b4e8d8dae005a738c95d210e2e3a733c6a90caa3e8403b4d6d907a20e42408d6d152938fe21883a112d526264af89889c5720e441e85f2867f0cfc03a47fb8ff61ff400b446b80fa11aa6f2c3310815359e1928fd51ce1352e42c8c8f8f4e15a43d54c859d1a2ffa602c5b10b5e01d2512c4551ef124be848869d1e1d04e631d83c901be04e23ccc8110dde46c46e745439a4a16dc37785428ef30c2c3b88bdd0f5e0e3a2a1d2f30a8639ca36dc92f0b7719dc5d645539dc6421a2a5cecb0db6227a227c33f20990c5e5cc8317089e2df2281d10b0efa39cc5cc8b9b17462df44409245089f32146f24317999e2e8a16fd0110e02052c2a58502847b01c433a85b7089e16ec11e8779062d08f63bc8c051e4201444388615047a2e3c5c68b59162e353c5cb9027199d08f63bc88710c2a21cc1d080511e4217bc602823d15822a0c57c8ba51f822d2c5af8b1d176a1654430831d10ce10fc6a589c918d22f644b189331142463c65c90310caa078c16f8552847b38ac11e879925ea22cc5d690d713a625cc6b3423da61e2894433843f191e291c5258a4d139a243c4b689791b8a23440008e0912aa479c38281c903822c3c430831d1a2e2b5c7f1823d01f5323e6678bff109a323a715cb5d167e2c445b38595218116ee22780710b6e19d42dd8d351c563c8471f8ca507822d8c5ae8b3f162222d42ca8f3c9ca722d45c24e3f9a6a38f2715cd351c5638f68658b5e9c5734d42dd844f0cea38ac8658b569c5738f471590cb16c538f68658b5a9c5722d471b4d35a63e34d26f2cb9f116a362a69ac5bb089e01c42db86751a6a0e045d28fc116961654430831d10d6352c4e48777126623fc788438186f237746f28aa514ce2b745a792e1168635e44359319039216043b589f313ea27ec4878d5b1b9623443bb88ff1aba2d3440e911b1b521ebc268888b081e121c21e83811f7236aa6f2c379063a03241d18de5108e16545bf8ba9039222d44a785810ed627cc127890f12da356c092878909ce103c13f8da9174d37964308b0b13a631f44b98789081e379413f8d829bcb22d479e4ddd963a2c3c5908b1b162a218445a85951b16371468687771dc937064bb89d7238a43c25fbcdc117ee4b82647cb49174a3cf458d4a25975a16548d3490b88ba116c00b45bb80e2113c8c48bfb16f62e4c5c78675121616ec5ac8a25151b2dec5c68b8f1716307c7708a8d20192896038844f171a2e3c33a8f211c2a27bc6348ccf172e))) (q (q (ReplayFast.packedGroup 6 0x91423b92dd236e4c7c083881100a220f441c8ceb079e40b47a1447787923aaa122c0ff048a041c2db8d3521ea342c357883f107220ec4498811236230f45048a47192617d423b80711b92134c58a4d0b912630f440891b1107643144bc8a47225931466288d72848b2d6c2db8b6d01fe11240838d35173622bc87a88931022014441d8071225a39cc5cc8a4b0cee37146c840ff9a6a041c4088245174616f407f8b5b050e2cc45ce85b709224a7421883a9213103fe1228ba3050e2cc42de8b9d0092150c5cc85b716da34d45cd8a7b15e22ae40838811108220e441d83bd065e4bf465187691afa12447ff929d0c822df42078ce1086203fc2c088b50616147403a8825091e288450f8d5b130a282c7bf83ed1b9e3ac22a1c9f7159d091669a85b7020e204412285bd0a863406248887713473bac452891983761b9a2a1c5b7176a1d5c98f8542848b432c69a8ee1065e0ef403885b7020e204441c85bd25fa1da48a689a3092237ac6be843113ee103c2168fff194203a444486751a1624647468ba7166609146804919907e20f441c8ab723f2134c48c4245907e20f441c858109a61f641ef82451fb93a360178c9313e64032685c841107e20e45398ae915622da45c08b7f17061a940178c931da1340641f88390616134c2fc89db13be2fac4688aef1ef612124d1ce7322c90bae4588d46820f01444308107169e0bac69a8bb088f72e7c3b489a322050bae028810710c22d3c5de82eb00e22ea4352847b1b362e7a23dc6a30b6e1aa43528bbf173e22942de828708c722a417b8463077a21dc405446385ee33c44398c05125a383423142eb85d601440838861169e2ef459086251a0201c45d486771a1633c45c28777167201143b486ef0b6e2dd40e483b510ea16f43208bb7180a11ec706d14d1bd511ee59c8ac916022a2c420883f10722d8c8f2847b2551342e5c28777167201143b485b716ea2b245808a8b108220fc41c83a1077a16f45b191e525522edc0e4847b844211ea680c051020e0bac590862510c22d3c5de85b716ea2b245808a8b108220fc41c8b8525ba2edc0388ba90cee21cc1d083bd078e2d8c8f28b3919d64aa40e48221008a11ee4bd897d12f2252c6e28ed104aa11ec3824c8b9166409c66942eb80a221840838b4f177a0f2437785b716ea2c04545883f107a20e441d91490b7a366c5d48bb71dc22e7c5c28677194a177c59c876921f643ac81689d713b61fb44c58beb13da19543b18147029213fc6ca4107820e0baa612c8891dba222a175c05110c22d443e5888b11121dcc1758f27084e424411e8d0a85d71f2c444818f0ee637b42178c25058a1cc467a8df6857f0bac15f831494ef2fbc88d40a5a176006c052920d23a10fa61da8045038620e48768841107a20ec12b8d950a420524209827707d1095e41f883b037e051c09285c50cad041e3e581070ee600346804107820e08443e582570e7a322a12bc051020e08241078b3b1d1a16f45dc924d17662b345478b05042207e43e58841107a20ec3a6876904ae2eac70f8b8714ee222444585b7081e33845bb853d1dde49f45b28977086638344c2814907d93bbe3118deb0f3e301418a8ba110661a943eb902c94ef2f0492b8a769d1b1f2c0064a7780a22ee43f58bb3159a2a3c5828841107e20f441d8bab1c3e1aa47128a45130a262c32a89ed09f613fc27e813f057a2ddc21c8d050292051c1f58d950826079c53b41078f9600340834e7186660cd403a41078f9649346fb875504321d4c5d9876904ae1dd45dc873320fa2eac70f8b3b170e041c5e092570d521fac6b685d7174208541108b65011a042432290ee820f025459d924d17662b345478b050f96222444585b703ba103c6708b770a7a38345b2879f046a0c5408388330ffe005a706c841107e20f441c883b086632348ea897712f625e44c28beb1da20fac98d86ab1c0b09f47144dcf907a20ec3d982770f1d247e7528839107a1d7441f883b0cae195468281470292154427f891e9afb222c4468ca10e8e465a69ac80d085610b46508c40802b084400a4c2781b6309a645c88b111233842a0853d0eaa083c62e4c41985e222261fc0d1184f0eec1b84bfba5f2223a53bc1451d62015427f8a190f6e38aa48fc78f0f66358a415c4c100e9035619a80d506e916f62db87c11d9609fc006818f0b792036445888d0faa30ba1fbc7d507ed1b8636a8e8c816b27dc02c40978ee2373a040c7af0f1d01465ca8051172602045978e8f1722025c5ac909b140e356c4bf8a21191a2dac34d91891019025e5ca8051016a025c8c48b8f01022cbc5c98e8f0dc213bc58b880d144e28a46e288d123e2346c2078431111a00b433a8e14901b2e4c185876d113a2fec41246e1812e2e3c0408b2f00a22e4c3b68e8f113a01c45c6883f107a2e2c35286e116d61244218880d194618547d489d8901b01c45c68b8f17161a940408b2f00a22e4c3b68e8f113a2e4453b8aed108220fc41e883910762d1477084111fe63b3c4ec8997132a324c6ad89850bee3dfc1f6819b013a3832248c49111511b8622c8f4d0923229c49683538ade1b9a04bc08125a20d4c1c885750922025a2bad2d1077a4bf43708747011d12465c58081165e2c5c1da805117261db4747889d00e22e345c88a7715da20fc41e883910762d145bd80451fee) (ReplayFast.packedGroup 6 0x41c458852100a2218402b8b53032a050c5a586a907d1050e351846300a2218402b8a6715ba2a94083881110721a6c636863116821da43bb8a43128243f4593847d16922d3435f86bd05d6041c02888411072291c5228d5b14163dfc6d490ed1b9e3a9426484cd179a184407481428a43015c028862721f90656028886100ae06541f4c0711691065648a805110c2015c5a9846314ce2b745528107102220f441c883b07d2171433b867f16961a6c636863116821da43bb8875128243f4593847d0742225c0228b4d148e291409281210bae356c4c58a0b032a087c6e7852087d3258448a805110c2015c5a9846314ce2b745528107102220f441c861b0d3631b45a091510ed21ddc21c8a47148a250487e8b2708fa280c6ad898b0ebe134426683e91699186e02b805110c22d4c0838811107220ec5a581c90e0a27bc6348941112d118e02b873d08fa0144430805708c62d2c4f18539968e3a14357804916a5118e028886100ae1cf45a3846308fa14e40248b4913621aec35b805110c22c9c58783b5168e186c5338add020e204441f883921fa33ac022911d09a6281450383e712ba11b427985f91ac212e451e49b180ae0144430873d08fa26c229cc0570e7a11f434d805110c22d1c5a9853913c701444308057136320fc5a38463161e186c0838811107a37423e3c43923351de607983ad1ae635fc763473d80a2218402b8b4708c62c3c30d8107102220fc41c883b0eee432c47f8b3f0e7a1a6c5a0877916a63b4c2248c510a731a8c35c853916911de602b805110c21cf434d8b4121962cfc3bb88ff168e118c587861b020e204441f887711461a8c96288a48e7b01444308057168e118c58790cb167e03cc3bb88ff169a186c0838811107e2d2c39e8b5300922d24742867717ed1cf66298a5888c7015c028886108c64c7c593446380a2218402b8b47020e20fc41d8463167e4b445a58ee121fa1cf45a988af0d5e35d239ec05110c2015c2318b3f25a23b845a5823b020e204441f883d00923a146e8847d8f8e3b32231c05110c2015c08390fd0ee2118c5a9886100922d245a38841107a134c8018a0512ba318484386a3169622944548c350fae38fa231c10700ae01444308b4721fa1dc4408883d00e225044d88b48848b1a9471b40ff8ba237f46e5877880af03fc1228d9b00ad091607f8107102232bc0258245077a118c10791fb0856095a231c24517ce0cbc1de80ff0e7a32bc09592011ffe12a45f843cf8cee278a12bc20f08f9091607f8caf10e60f1c07f805718da16dc0838811107245242de8ceb0e72091423186a3116a20e408388110b6e0f1c4388ceb18da1ce430a83a117da041c02883cf04ad2fb60838051107e2a8456c8a6316562c3459b8b330fb2072433b891f8e0a27cc4f88d5b1316282c583891e94133e8432b49e396de2eb45bf8ba716661f6c1b1c7711a41091608388112362014441c8ceb0e72310c8db83630cee0912231c5bd0b6e118c452473d803a1ccc986405780ae1ccc1998365841235f42168ca1001a1d4a02bc7770ed203fc2db8107102220e402b83a1077a16f469a8365116a1ce67608bef22dd0d960288e0f00e21ddc3b48107108220e41e7836515422b645318b29166a2c3459b8b33165a1f6433b8581065227cc4bc8d5b071236a4713850fa63603bc0758e28879f4a840bb843316de19dc25843658ed2041c12bc84110720c2c0bb822117f225ec4bc8beb132e2f8c951848a82ef05dc5ae405781fe327c07f8c0500e21ddc3b485b7020e210441f80570e5e1cc439c873d229a49bc873807523ba103c05c8095111219d41b1927310ee12bc30986a304ae3dec45a8a8315f22b049508b7117022cd45d282371da1095e08385b706ca014470787d9096248d42db810700a220e412b8a05140e37144bf8d8b079d12c65b88b1316562da4559875886cb488c5b9425780e216dc083883904ae452c5ab4257907220f43ae875f020e01446c584cd09a227cc4f889f5139a243c4c58dcb0b923e9401484e7012e2cac5948b0d16662acc12b8be886c7041c4088893236230f41b1405781fe301442f833500ae01d21b1c1071022014441e8839107646dc8b38a47149625e46ad8dc51d820f3c6c584b11b1a3c1202bc33506c6015c1b290bb1119015e1bb8057085a278a1b1c74706c6222a02bc37719c2015c26087528a0720448d091c08963041c028883910762ccc59684778d522402200c677166509165b78b7f1a422cca07fc245077a0cbc07f8cf108021ddc8a68bed1ffe043c058885e8803091407f8d35227503fe12292fd048a03fc4498d35020e20448d88ee1065e0ef42db8051107e20f441c883b0ed21ddc0388e730802143c7ff80e90b7a48448db8a471492292c6fe8c931ab6372c6e2912f250600442fb8a7b16fa3d7c3ae44018b6e34d407f8245077a3b843bb8071080210b46508ce1229a0db406887530982150c03a4401912639cc8a68107102246c41978051107e20e441d836f187e1004108820900ea3ffc074885f111e12c433a9211148e324c2fb850325d9091607f88930b6e30f469a8107102246c4028883f107220ec038912d1ce6291c52589791926371412287771dc248fc94191bb079e362c33b8c8d1665091669a80ff1126041c40891b1107616dc61e912d148e356c4bc80711ce6)) (q (ReplayFast.packedGroup 6 0x346a028c36700ae01442908bb310c22d4408388112316452470f80a701aa103c212842b085a3384650806116460bfc59d83b90536012c12b429b80ae01444308b51014e0cbc083852106ce20448a48e1f01aa10b46508425085633840308bb32316103c59182ff16760ee40558243177240fc5bb876906d62e1c32286a30c1a3cfa030c32f07764614068907d0ea61d3c26080751cca01840fb839705de0a6a17fc30b0a0628ea06ac05110c2015c5a880a7065e148408388112292387c8c5836717662b3454791fb06ea0dbc59d80b907420eec1858b23238607242db8b7707a6346c24682ff086e104c20a8e6b049e12dc06a43d380a2015c083886116a214840538367065e0dbc1dd8b232292387c2818bb281ab015c1b3805110c22d441e98ca101aa41f43a8876902d21ebc10c8bb90a422ecc053832f06de0eec59181c92386041c8fd8b3b06160e8440891491c3e2eac8c58acd151e20e43ec817d06d6340c5108a270d56104c6ad8dc521da4c021e9c05700a20d9c4308b51014e47ec0838811072b1dec3aa436b820e1f6402b80510a422ecc59181c9238620444308b512292387c5d5918b159a2a3c582883f123d029e083805700a221845a8852122920d9c5b2836b19420f4c231837517f608643a9875517721ccc83e80a701a21f6415e8b23072a2dda231cca110b61d4c67c888e87a7015c1b58ca106ce01444308b5119c20f4c42d8333066a20ac3a943d380ae2d94231805100ae0f4c5d08b6510c22d442128b770866338428e840f020e14841b388112292387c1b58ca123162ecc420883910761d4c3a7885f096e1da46028b870a1e2c8c2e48b3b06160ea451f86c504e2265c0fb89791965172602880570a422ecc31181070b0220444308b512292387c8c58367108220ec11d901f017217244e489cf0f42317c6e5830907d60a9c413450f83920eac754446380ae01444308b51084a2ddc219840f0a42041c40891491c3e462c1b38bb320fa3a8c59d8463164607241d584870a07266c5c38dc5129d118e068901e87a7015c0288b6510c22d442128b7708663384215840f06d6328408388110a4245248c58367107e17bc4ea83d320fa0344751901f16750f4e02b805110c22d4408388110a4245241b38e1f0bde150c5d98bab0d4a2ddc8c58acd151e2c14420883f10761d4c29a8b87052e362c5dc895113e10dae02b805110c22d441b3842d01aa41f41e985b706d50f4e21680630f823d0410c919706663b521cac0570ed22e1c028852100ae041c4308b512292387c5d98acd151e2c1441e88390756253c4f989791ab634f4713850f0eb90dae02b805117720f4c5bb839510c22d441b3842d0a42041c40891491c3e2eac8c58bb3111622343d79197031a21741bb83c51646470c0e484630fb20daa231cbb30d461a9401688a517420bdc7c48f3887a7014402b886116a2148408388112292387c5d5918b176620e45e086a90b7a140c5c3439588c6015c028810716760c2c4308b5106ce01945b285211022462c5d98b2307a63f645bb83950866264c7c1446380ae014459d810710c22d441b3842d01aa14845d980db0d822ddc1ca8a1d170e2cec185907d10221dc469b87af0ef61d3a1cac05717b249f21b5c0570a422ecc5668a8f160a20fc41e87051d2627ba1b3c05700a214845d9839500922eac1b38ba10d4a2f14231886116a2083c59d8107107a1db492f436780ae0e54024873d00a221845a88209041e041c4088c0513c60cbc6f5824320fa1d04900810906ce0dac44780b7030605943728f8c93c7014402b886116a2083c59d81070eda118c39e8b77107a2d944d8cd8d140e25fc93e446380ae041c23187d9177123061f889890cb50e5602b810717821f84083805700a214845d98bc1115e1cf44308b51107e20e441d88c117721f04397839526122eac70f84f91ccd230602b873d16ee014402b8bc10a422ecc5668a8f160a21845a88107108220fc41e8839107610e41759149148a2eac70f89851316282c3548d050f1e36c41f5473d80ae014443085b716a1186e4af8a108b8b1f644f545458ed21db43aa820f1675148602b805110c234d45a8446380a2015c43085bd16a1018639782091cca0184046854287d322342a2888a872303a490b438185ca1aa433b88c0832b3c1c77e81439b8e005a02bc10710220144430805708c6050c0988195169504c631883910261065602b805110c2041c45a814300922d2433b8195161e14841c090cb164e0ed43ac90fc870301444308057020e22d40a18049169219dc3778195161e1484408883f167e4c6487e8d790eb227cc59389cd0eee0e0447f86a71aba33220cac0570286118c083881100a2218441e88390c6a13bc98f813121fa2c9c23e8b4b25c23574675809713fa48aa0a1c46300ae0144430819512fe050c5878635188e2c9c1f48b4b0d364b445a08c8d167d0fa6083805110c2015c5a988af07d229246e5861b08c606540a18b0f0c6a311c593809721f90fa6028886100ae2d4c1f4861b00a2218402b8b53020e20e434d85c48c370144430805716a61f84083419580a2218402b8b53149a06541f4c3e9169517161758b4087d3041c457881100a2218441c883b00e225048288b48832b293402b81071022014443088390d362d044a082ea82870144430805716a6) (ReplayFast.packedGroup 6 0x1f043978403008235bc3d24181a2621ddc6368c5b03021cc402581a3034e1f0444a874d0982129475f41a383021cc489881070eee316c636804b034e068c5c7889d0f9e432c1d341a3820e44c43bb8c6d18b601c40c087310096069c2d7848f17da383c0d18855117a16542908951175229fc55e8af5174a03242c0876b116a1f640e483b104921a04341826b122225bc4fa81cd19c61c2407481f90d461bcc3a8426b8fb21dac2ca8847109a1c946e58beb141e302c9578be309a2236c4dc8d3103be3452124c1c9116a16044a7824f13e627d44878c0b09ce04920d1c77718b644c46368e0f020e01c40c087310096069c5f68051034609ac155826d16422c6c3ec86772196377494986a704910aae9708b4f1aba2d245a186770b021dac6bc85c713ea12dc6e58e3484db072486b80c907622ea45bf85cd116a1f642c0876b096e1d443a681f90f5e2074510890f12da356c0928ce309ce21246d4426b8346041c898877718da316c03881810e62012c0d38bed0e4a383c2d7805117622c745d28ab717022d2c06483b11f821dac2e684b70ea21d340fc87af04d625bc5f58a0f0f1a13e425a84c91b5221ac71e41a3820e44c43bb8c6d18b601c40c087310096069c5f687250b5e08ec4e489d3185225cc0d18bb1163a2a0c57c8ba5156e2d2c1d88fc104d607e43a787af194246a43c682a503b6080449d816909f6237a135cb4b1896338c5af881922f5068e63789f113a624544e78dcb0eee316c8988c6d1c1e041c03881810e62012c0d38bed04d62ea453f8abd15ea2c6c5bf8b49116a1f640e681c90b021dac4a78e470e1215f460586830aaa068c67e426b98de27c463e81810e621ddc62d804b034e44c4083807118da014433b8d7904d6432c686426b820e0604398877718b6012c0d38c6f13e231b433b8d7913a6234448a8c7d2262383c03880512196360c4a788b51e7a4c3c41082aa834f1ddc83a83c71fa506060c081a70eee44c43978895259a113c96e41818302432c0d387772262112c179889304da22cc557877718b6012c86587e7034e44c40388c6d180a08e403a826b00fe01ec17681f909be1ba48ba844707021402557d0cb0fce069c898810700e21ddc62d8c6d0742096461588590e6608e4179807500fe01ec17684df0dd2184c8ba80e9088e48f20c0d0cb0fce09b40d3913100e21ddc62d8a5910e60964615873304720bcc0c04a5980a244dc5b38b97175a2c9415f8bbb16a619dc6e947e38e4a32a2174c0b9232509b6865877718da44c40d3821518b61f9c5af886b17ee2d7c5a5831d2632363c64b8c10834f44c4038877718b631b40288bfb04da1f9c0d38fc316e2363c5c78ba516be21ac4b48595110a24cc39292dd175d09b662d81070782012c13690b905d23d247fd8074834f2fec898810700e21ddc62d87e70a02296403a81a716c62d745888b3f16ae1f8c86b8119129d2966898877708971ccc87241a78eee316c3f3931917f614047e19131020e01c46368051012a012c96e82ff17da069c0fc8c2b04d21c8c17d844b0a424b845a78d5d168621ac7238dcb1261112e17f805108962c8445e8b13245a22d4208886b257a1212225c1c90192112c5d48b6f116a478a225c2ff21ae1654435844a834f3f0c52c88b510d6069a52ccba9164200cc5a741a785fe383c7e18051034e25a44b88c7d148610cc52c87250a4224ca0d3cfc300a22abc67181a716850e06083807105fe383c44988b310c646dc61e91fd222e291c4e6896d07011f9e3bb8c5b009641d2280c77718b644c486d810718da14040fc8895113a1f9a5fdd1310eee31b45fbc23d211d2fc63548e2497db041c5db92a3175e2c7c5d38b4d1ef6189433b90d718de27c48354a85963e2e9c86b8b4c834f3f0c6718b41167e10cc2c081c9169219dc542870b0d5603bc0d389fa955f2c44587929b16252a162c082ff1f86014477681c919c6148456e8aa516822cfc5a48b4d0cee1c2c28789f313e227ec2098415139a262c46885c70916378c25e8a3d19fa1a9c32a4a5985fe33544ca8411228639fc4b88913000231f44b48c5f12da01447a991172146121c1f58a9d163622f458f83030612071c13e86771da21a9c067450180a22d148c48b6b0822140466b8a4e8703290c87c858107022c6c5a48c4b16b90e062ca86770702219c9494a4396de2dac58990d7168128fe3548863120128f627e908a8547041c1514a3b962618a45b849e3911637b461249d58866359a2dac5b5171925465bf859516f5247e5998595165d22f658b8595163520ae5ad859b16b91e865d1859b17591d065968d0916611cf65fe869519f64caa362cc3d16da2e6c58c8ddf168e2d6c89c8bfe8b9301445b58d4f0135131e33b84c68a432d242ca8b4487b73fc41ed879f119d140e595831f164d118e21c8b6e816f02dc03a43dba1a60f4e37088a886d719448ae41bb914e06ec452436796f20c7c5a942ffa13a2dcc4428ba6857f22f45cb429b96c22ebc6678ba684af11248ab41078ee61f2c08388731112222c0c782c100d2150429e8df704be31720f0cb53161e2d245a08b47167e062635c88a2820f1f2c3b9883710e2222438a8aaf1d6d035654282bf0e9d029e836806503123f92030c729133e07843b140578616072441e883b0fb205f46818a1f1452282c468878f07b6)))) (q (q (ReplayFast.packedGroup 6 0x3dc179c86b102222c411f8db504422caa14dc379102201445d28b4b1f8211f42aa423f90d61f8433440f790d62c9c5a98941087e03da098c1070261043631a85a50b620f0c80240ff820e05dc08685a50b5a21648d8823f169e2c3c5a48b4b168a2d0c2c086250cee253c0c089f313ea03fc593423f83020bcc0838177021a46c42d285ad0b5e21742c8885904d60e046158769047e1804437829b073210c41c783930f5e0d1a1c7d1b10cea113c84788630b920f3c88b429b84d6041c0bb810d236216942d685910a023a1c14d43818b4a0434083817723620bcc1c785ad10ba16440fc8ceb07022e5c5d68b25177e100486b438183a21f3c1c08ba916424c2c5c9438187022c5c60b866f165d0e062c0838101922c6c5868abb0cee1aa45118096870301441c089c913a631a44b1897306aa0d6c20784111092100458d8b130cee40a2200cc6f13e2273c4a585810652295c200438180a2172c1c086770fb62c6c599866f812e4c4452b42f3820e05dc08691b10b4a01442d7859110b22c745c78b81176203247078181166a1dc4185826b0cde0bcc61581f914ae251c2e88c6f14421734604881e85e709ac0bb8b81020e2ec459a8771021a46c411f886f05e52086206908308091c5e05386f3905a158c38b4605814e16ee0d6906c8a43070c33f8c07121907460e89225161d07461d883b5164d029e83680a703a10aa60288b9710c646720bbc63110e208fc086c5af180a148408686310da20aa44528177224e15b42dd41778da241647c49159243504362c88c050b5a16942908431020e04348938459032a1b8c4f188a50f5e1f5c0c08ceb02ee445c379881d144228a44e688d114861f9c302481da33e3da465a47e79ea63b3c58646f396962cd45b88d591bb63b3a0bbc2ff00a246249708e0f06ca2e945d78b7122f605dc3928d8f12de25a45078c5f0f1a17fe326915c86cb22d41b2831f16e916ee89a861086cb22d45d48b2116ea4a3c14fd0d718ea1e220bbcb1d16e245ec20880c91f6a1e22086c181020e043497085a50b5a16442908431079a21d42ff88a504d616ec3eb915902ee0ffc45a87e282ef01442aa88b516c60c741b2410d8b4a16b40838591180a148421886f322661b8c78388a50fae043414f88530e4a06045d7836516c104360c085ad020e30142d885210de644cc78387e307fe117408686e3114a15b4308861502ee4c6484786750e8d1f8e5d48881176d1d1e2bd888116362dfc3ac8b328af72cdc58f875917050a7e2d285ad020e164460285b10a421bcc8998f070dc622943eb874708ba04342b686110c2a01440c0908f19d619d4559857b0aaa0a7c0bb8b628e8f041c2d285ad0b222e345ac8b4517220c744408181074d1bce29091590b77041c290826b20763bac2ff88a48b6b1da42258cea8a43148437188a88a431484454457b969e2c9c5878b4b0eb22d0a290c521180a217442c85ff0dca005c453887110ea398c13183cc8aab2d7c59a8baf24822ec2290c5b10b5e22a437286e30c0e47d214fc31d053d0e065428b9086cb21ac0288ceb074e0a7c3928b37163e2e9c5a683b321ae25d45fc429f90d6267c49989ff139236349158b0d21ae2cca11fc29f099208fc3ea8ca10fa60e043d7876904d6060408391b106ca2ec45d78ab7176a2cd49098a9886cb041c0c0826b0ed2216442e8c050b4a0d9411f87af0faa32843e98381072619d48d885ad00a2113c431809b211e467433b8b6e889f16ec5cb429b871e29648db844f02ee160440e8a1d18d20a6c21f8aea853f08fc3ea8ca10fa60e043d7885910ba30141b2876904d60604083829f0cea0e4a280d13700a229648b48501115e2c845c98bb7169e1f8c5b14501a26e296428091b722d2113c44b8a47149627346ad8dc525263f2470a4501a2d2014478286a90b6a2c6c5d387e31691113e8b48ba90d522fd21c9c5a50b5a16448d88393071e09b42278ba917262efc9818b4e889f493c2c0881d144e3714194439380a22ec458e8b8f156e2d2c59a8e0f0192467c78a85ca853f21d411f87d519421f4c1c087470f5e216442e8c050b4a0d9402885ad0b221da41358181020e423c44682ff081e46c481d92e525c60a7c351861101d20e4c0fb8271089e2ed45b884b590c636d2227d24f0f9e0e3c2c0881d1442287c4878a0b2352495214fc05123624b8c972924f089e1f3c1c78581103a28845138a29139a25b46e288d1148642948da831f1a3e0a7a227cbaf176a45ec68f4381820e30bc446818713f21c6a11fc85910ba30142d283650b5e0e04444888b0d3230bc162823e870316942d685af0b2221641358181111219d467a875303f20e02223d1f7163d0e9e0288b93165e2e446dd8b58870301443b4810723620d1c5d88b1d171e2e045a58b351c1e032452b85cb18fa25321a3c1070f9e0e3c1a3826d962e09b458f4347868e0e021c7d30f16f50e060838ba917262efc5a78d5726050d1e0e4924f0b020d1c5998b3d0af62cda1a3c5810616025c51085d11bfa0e3a179c5a50b5a014442e859117622c745c78baf156e2e045a58bb5166a3d84707872501920ec4431911102ee0aac2188399072e03a410a8e0b18762f8a155c30b076222645238a4d0ba224d44688a57068e1212136cb2116362c9433b8881147d09ae0c082498936069e2de847c8347) (q (ReplayFast.packedGroup 6 0x301442e871b07360e648938a5108c216c422c822f0b4a0434073882103a604d414f48218b6216bc9668c050b4a21647f88820853f01245d58b9516a22ddc5d98b2308220c7c14f4a5190ba1c6c1cc85b10736301489385af259a169442c8a5106de043452bcc2b1c023992528c85d0e360e6c602927121ba0e6489385b10b5e4b342d2885903160dcc609810d1043399461546f38de6229238dc601180a16940828cf1021a181c08580e900a216bc2d8885d0b222c8c5ca8b5110422ddc536871a904301241bc845914a2208238dc3b1019201245d58411063e0d644b88c7d1226435c2e5811f176619d40de871a947f2c845868ecf162528ee10290d0946b19dc7974a239b7234e24fcc76b1c9927de310805e93bb225c6699170937b003c5904547962a2c742a38f0a937338bc59949918f9e383c5c749758eda2cc2009c9e11a46004a4a6c9f7223d250687991ed0bee34240798b1492773bf423089bc91f32dc45af8b1d11462e6a45ec6f108ba116c4de47c9841207da378c8a9114e20143704669a2b242da2f6c6b9087e2d6a2b5c76d17b9151e58e86a91635105e51d8b68867f2024833807482ab055403a422d840a08b216fc24303970cf419f413d8bde1bbc352813d220d033634f8ca0803f1f4c262869d0a8d003e00f8b93170a072c31e8bb10c6a2e7c0288071175219dc269861513ba275c6378ce7097a12e425b86a51926291c4f989df12fe276c5f5898b19aa21a46448595022a2c045648a8b05be2efc98f8ceb1672003c4f6865500c205b404c84f91172207c47c80cd068615ac1d7804116c6105c0568b74801f0a6c007847c85bf1a9433b88690b2a21f445989ed0caa38247128cd301320b7a0e5c01f172601c45d4859500a221c47598c4718d61da45b1847d039515ae59c82211b6e397209dc105078601349008185027506ae35c86f10061007e00f92871751007e00f863b10e1007e3b48647003e3ad45b18139169e0c744358b8516022b2454591d916721d140d585010936222c4bb897b16ea40745db840f130a2fac8f2872522ba0fac801931b028e052470242c389a6166c435872500860b0a19ac71b0e421b542c5401f8c7621d48ec8b391d6a2d8c31d8b85035625dc4bd8cd517d6007c41e9003099243ec5cf85a51bf204a430741ab96c621ac2808e1c803f04e45a78eb516c6476459c83a5063a18ec00f85e901720d64947850116e9007e31d856b02722d3c75a8b6323b22ce41d28ceb210a0c742c885a90396007c0d585ed017203741ac840f007906ae2d4869d18aa1f248e7828b1a96145209ec049175104e61e486688227037c1e4863b009a04f46d08139035622f46cd8113066a13147ef92f706e522f609c83c90c7636840d5908521c2044a421c1051d4d20b622684591152229c36b86d51cbd207e32b865502da124c5ed47e38faa109c53e8c5511111f56446869f17e51d1e43e8c848cdf24cc8bb46698c7621d22fdc863177d172698c8b1107622cfa2bdcb5f15362d6a123cbaf163e2e441238b4c8907410c8e5444b803a112a1b6c18b058a0db421743ff8d460f3e43391b285374a1c14d4393973a2c7c77192a4871f1c246df8d7285370e3c17f884d1086041c2db87e3015a0e4c5d38b61079e2e4434d908f08ee0ffc7bd867509060a6c5c18635048a2e72241cb4d16c20e8c58f86250e8d0f3e28082fe87270bfc34d839305fe16dc4408b49071e041c0568b5d07461f8c42783ff079e2d7408391d92262120a1c9c2ff071e220408380ad16ba1f8c23b83928a03423c62a87d51e3d120e5538b9909222dfc218876b0bf511de34d8bf6815b0cdc22c8f4d114e15bc496880b20ee0bc4376840d085202b40b143938d360f3c1ff438fa2d22eec4408bac8537041c675804d207201c417f91690fc6213c425837900a20e3c5c88b83166e2d345dd830b044221d41e6869b211e0a6c7bd86750b02188c20083810b9232d21c7c071079e11da0e5c86b020e2d3c5d48b39176e40e418e804304424444392897713fe2efc6d68bf8833321ac1bc810700e2014467590390a020e9c2da8199158a2cdc5d38a87061608841c9855510ea0f3434d8115071e2dcc7c38987132e10448ae84831ace05240a281470e521c9c45d81ca87272cdc110830b170616d481c886b06f2041c02685810c4622d433b857b047e45ac1c083931a6e17263eb87af114e222c218840f14690e065108dcb12f238cc1c0419980a214042da810706f20e9c81c886b00e233ac3ec87251b763d4442b8931126a298c5508ad9165a2ccc26684d112e625fc4b08dcb17d627cc77b875f1e6e2cac34d829b0b02188c45a86771b5606647e445b5964e36ec5a6450186f2041c0388ceb10a60c747e18b43164e357420084778d360a6a200c8b51f650f3e45a88810fb22dfc5998f8b012d0e4e45a8b83012e2cda1c7c979126a1c949538b728703273c4fa85cb0e1602e482242a980a21bbc04d915b1b9a0aa45b4847716dd0d1e07f8635188e0e041a385a5020e2ec45a78ceb167204c423e8f5d177d0e061a3838101fd043607f8c0510ba0f0c0868ccd00990e060838bb125a22d8a1a3c0ff10220d1c790804d021a2d7c0988990868f03fc31a8c4706f230142d785a5102216d407f863500a216b42c8829b026221d423e83a10d360bfc7e192731162) (ReplayFast.packedGroup 6 0x2dbc5b582c30cee2dc469a81728587041c5ba813116d20a440388b6f16d60b0c5b8824516da0ba498f813b8c6a04ea174cb6b0c462dbc2ca80511626253c2d889f31656273452182e90b950b0e69a8131052205ca098c7dd16aa0bcc5a083a31f860b0c5b882ab16d20a445b5862300e22dbc33b886b0b2a0144408876b0b0225ac1228b7916da105c52185c7263e18d425b8b2b009a04c4110830b0f821cbc1c088250ea61f5c8b1441785222dac0388b6f16d20b0c5b8896b16f21dac1558677139e31bc6e589f1129e362c58986a3263e22943eb8a9485e70b0c5b882ab16d20a445b5807116de041c5ba82f3048a366c5b642458cee0912179c10716ea0b0c5b882ab05222dac0388b6f0cee012c83a8416858710848d682f316da2d542108e1116562da4148807116de01447e182c316e60a4423e42f396aa10847088b2b075218f449d86ef05222dac0388b6f0b2a014466e8b750bb62d041a38fc305e636ec5bc8b730cc6090a2edcd9b08432d545b48b1300960eac210863119ba2dd43b5903b20ea2cac02282210bb63582210cb5516260eac5b4829116d6189c025886b00e22dbc2ca8b6d2322134c18885f91656275c4ef907519aa24544bf8b4108422bcc064846f14b925ae33b88631cf21aa44804291852230444b5829104124bf44f392e692d70a44083896b0b4a18b475a911f01c6130c372496b96ea2da45b88291155a2cac5b6896b18022de24b5c04916de4a7c75a8b128dcb04247534291820e2dd45568b2b16aa0ea4148876d04422da40898b13008a0c446b08b6d0bb7251461c909b04d62dca148caad16562d540838b7516820a445bc84518fc21db44588c0a85232ab45958b5516820e947e1810716ea1db45b4829116da134c24d8b730e4a1f644b5843103321242148c4510c762da40838b55155a169409887c11e0e0d0426f860b0c1e176c37291cd100a0a42098cb2b16ea1db45b987250fb210040988b7088a32da45568b2b16aa2d04589845116da2b6e316903a955b2ab48988b6c955b432c65283cb16262d543bb810716ea2ab46318b70955b0aac0c981c916f201245b7859b0d4a0e3c2c08b6894ff1cc403a4a6f9b7e421a1b4c7d51d7a3b2a155c8b50fb90aa625b80e283270da463c861f0d5e38620b9c071020e2dd40b990cb165611f43b68b7303321c943ec8b7113c622d43d792ad1442273452184ef16d229fc5b6417396de041c5ba8b79181205cc0c0915316da185402f8b6882e72de473c886318122dac5b7810702e62dc433b82a882e72cac6048b4116d601440838b7514de2b9455692d108fa2c4c5b98b690e4a0ebc3b6830b0fc2218c2ca8627008a0aac2908441088605cc25e84b9032625bc524893115b60c8c83d41939b962fac41284e31b5105ce31380c910c616542e689c9139e31a461c893319962b6c0b9819298034a1c6008b7118234b441514c0196de2dd4595876d0fc230246008a491b962a52605c3af063a10fc1108a2514b225ec42592ea980339e4354886313b906665bb804916de2dcc0838b7502622db42cd8b69033222244468ca10fa6061c19a863d162635a435188a511521c742b18eea833334d45a08b6900922dbc0988b6d0b36041c5ba8b730cea1a545b58199162636144e48c3915dd06660838b7512764b4498f863d03322d5249dcc0105ff24ec17f4c018f82222434c86951d99271e73883748dc712fc4e385828bb71b8c3728c008413176c10480e68fd31fa42208898927701248a0435b8646030c1ad43d392763bf41e94c0996ee22c43eec10716e91e463c887950fbe1f747b94445864a22fc45d88d3088a4a2a603c96d0f112fee2c5855f0d9e23325fcc6331df113a627184e90b8d2fde91985ca94cb21b453242ab8ee20aaa5facc811ac5207e012881e97e722d46d54ac390d62b0a258c86b1b81064e4248192882f105c2584bed86f2393a40ec8b510391b1644986c497b722c46a040ad809202b2290c0c70a412f5e4338c84920322bc48040a5980a029255dc883258500fe024803e955f17248944a9b90c23a6254ac8b521992a164499182928317bc4a0438f8c3e0e3a11fc8b1047d1f9e45a87e68a1f22d42874491820e12422d8c8b50b6129fe3b58bd694fb1dac6d94a5990ce361a52bc86b2295095e43d825694ab21ac8df459d90d21672528d17b1b1d29063928f2c944b21ac5fc482190ca2952228c86b08a10b9645982e48d6321b435848098672333204bc8b5012d1f2660291d08eb30ccc3e4471b865e309a322c86515290d8634a83608b5721ac98d44a9866e289219dc32f14810a7e2d48f1a81cf16a414f40d98672039a03ac0d900e9054e0a9807482b3056403a4109821201d2069c0d300e90346068807482bf057c03a40a9815201d2057c0af00e90a7e2d5807481cf0cec03a40b1816201d204ac09500e9006e00d80e682c7006c0b140198032058a087c019021d07d601285930b72014401485cc83a70cbc05581d30dca1b8c0fa84a883a70cbc05581d3053e12a61cc8809095237aa2d8c3b50eb10a7e23081f483a702ac0e9810922fe37aa0e9c13519e20cbc055860d1ffe329469a8644826b0cbc0558a41020a0234230845f1cda2b3c11a92e900e902ae42c885d0b4a16c460285af0e360e6c1cc822f259a449c09a80ab009a295c64f8184826b))) (q (q (ReplayFast.packedGroup 6 0x311c02686ef068e04b4306860f21de1b3c64e84df003a05dc00d81cf0e2232843a98bc9058a224200dc1370e42063434a801a82ef162c29f8067179104b631888750dde0d1c09681770d4641b438f855f1fb505de3188875025204b407492d1188e003c34d8111226e18c443a83a1026230f47c889bf1d2e11f493991b71142291c526897911a23b1c59f919922090446377811119ba21d405391ad05020d1c610812d02ed0a06270829b014e4b440888cdd001e46b4438877708ca0a0434d8fc30ed2224c3ec87250a0643cc0288d25258d140e53a88871f2d0a0623280a725a204442708cdd001e46b443887770ed201245d38b37169a1a6c5b08221063a2e0c2698a8715fa2b1414d81311f0e104464691d512ee25ec41e87270e5233544c28beb180639a41f5865f14aa0a040a3864e88cb13842328b9c89c3029c968811119ba22f437887c10e5e21dc89585ba88cb029c9688b5b022221c43bb8b3110ea337400783a12136281c34d897f23dd0c065ce929d213105de368860b08ca41b2053c11119ba029c45e86f107a61f04397915922561382053c11119ba140c3688301014e15d44968716814f1b44088887519ba0ef40bb86b51fb6029c2af92f08603044418090588a071b5c14d811110e21ddc43a8cdd0092180c59c8b31165a2ccc59b8b0d15de134c2cd8a0512ba365c59483bd0602140c37046038c0e2c640888b7d19ba180c34d8d35054604c48d18b4700a22e2c2088b030192189c4b88c7d1226172c66f8675037a2a8c19a46078dae0a6c08888710ed2337402488690dd6198c5bf8b15170a166c3ec869b1a6a0a8c0988b4300a2181c18f841110ae25cc58146638cc61a6c098466389a61b5c375829b07ae475430186f30e2634d40888cdd20762c3c6b4852b0d46198c45447138dd60a6c26991d50092044443887690de61f64434834315760a8c30346f3822233740248ba916c634d4370831f169d1bae14d811110ea01245d38b83163e0c445b083bd06022d34098831f0dc304444388769054614ac02887d713811b5e08888710eee21d442987250dae2e0c59b8b9d163e0ef418082a3169a04c4889841115551b5e3928b6117062cdc5ce8311163d1b563f287668b771b8400b807d0b75198e0888eeb125a456496886f28c0b0bdc8d2460380920a8c60f457591564564302452b903606ec93a8016860311644168f4d114e32ac1e186d70dc21b54178830089c31b84302421390da4082088c69b0262084c21888930c6218dc69280510c7a1854024811116fa2e645c58b1909c234d4301870d111211843e08b9c89c31854318863700a2224c692821308621a6c098811116fa01245cc8b8b0c7a2c641e98b9d1a6a11865308ab914f62bc45a391a3019210443c4896912e2317c4b18c7d22ba0fac2e585cd0c96193413b827d218d044627090cb0426138422f86e1114a1f5c0838461002e15241e9829b0d3604c444986310c6e3494028863d0c2a01242ba8ceb0c0e21a40888b1517062d0c392831f265104460e8866310a61c943938ac515fa2a1c5d38b1f166e2d340228411025e2394969852113a236542958f1d0221198e0e8886909a612046588a05140e0c7c196850307ce25742368b0f169e299c56e8b49008a13cc47893151ac1181e0288b7b171a444c5a2831f1381138644986310c6e349431e861509c2275c4a086a30c071a6c1098637020e229443b86031dd5138631890f30d36224c31b8d2500a21384303860316c1181e0248b5d008634d47e144e18d3604c444986310c6e3494028863d09c2180e47b81a689c30c94879829b133e1c942708835163d14665bf8b57110a49e2109c21311521c348474301866e0c0483b44e197062c7c3898b608427198c434896b10221bc414d88930c6218dc69280510c7a185445388a90d461b8436a870d05ea223420782131282180c4eb8d351f8627544cf87252495084e44688890592103c27088a90d462044453892d0fae21a4098829b11263494028861500923eec6f6894d21961464675821303a21bac43789d513ce0c7c83b80e90c0e17dc42f92ef13ad279e028885b06361d4425b89e7163e2c6c58a87251381279e6978b911ad22dea4eacb4d0e4a3742375c873072e0e743a286eb015d25ae09881070de22edc392866310d218f45908049175218dc44986311a4a014430a896b00860c7c69a8b4e92d72e1426989d713fe34246cb86a316c622ac86587d719d6120248cc22113a9198e3788631173a1c9431e8b190c6e2e2c0248b9916fa2ae453d8af10536224c69280510c2a041c4548b9f0dc21c341668d35111a22245a3840f0f5e03243318b5b015a468c65090cb03a205a45988789008a25bc4b8894b141e244c6398e51024a07fc0df8a3c8fbb294c6dd8b5a8d7709c420546459b721912078c59b0d7603c42fb47d5888638ea35ac6d31ca9004e7018e0100251a5e31683c3077a038a331c86b063a32b468845db9b0231fa0d8c3271aed068636181a082c7058c0d8801882c748240d88162884304c45bb44178c662f1a1c0c567123106de20787d4821f06dc08742f38c6e16947cc86971f8a14ec5fd42e98ee22f72161c1e904250aae35a8cc280e716e402885cd00e60482148c76d02e728944298d8c826304c40b98c0905562de45b883d3033105ce098829100e2) (ReplayFast.packedGroup 6 0x1e244de44979612044457c4495892a125a265c32f011a132c57b47118396102a37dc5790d4e1c020e2c85d197e3012076c1c501da2fd2379c2090622037c2f546f18d5628d2375c7c104fe08644448d7b19e91b7e42d831b0f391b6e93388888927231446f891d117e124c0cf466385d6306c639465f81a617a21b3c01d0e6e0d9a327c0d910bd17b644b85ed113119165d486a9176117b62f692908c0f1db45238a491ab6372c876830717c907d65258dc5148e324c4e68ce70c2e07d472d8c3715ae385c74a45e38396217a2bac107236104a60948ea68ae731c4662456983920ed40914455889e041c5df444f902209240fd41b385761ea200cc1b300310d9e3d387ab0ad2145215fc645104909b622b8455002d084e4ba8f4283f707ec5cb8213182207ec5cb82130c6e21c43bb869b0ead084e0fd8bb5172e2eec5df80ef250e1c94109826d167a44c45c48ba30f4239cc3b582be84db2eec3929287176a2efc077876d04da2e8c3d08e7317120afe269861d13b109b63928bbf0b4a1db411d863b176a2e24026840116ce06be4218f031ad62a7c0d7421397761c949438bb5172e2efc0778b25057e2cf41368ba30b4a084c5c4426d81de2efc9438bbb0e4a2c9415f8b3d175a09b45da42bfa2622e245d187a11ce6408a136d29f1711084e3b88799031a289a0fdc1fb250e46c45dd87250b722ed45df80ef17121b6c3b58181167a084c2008b6684272ed42278b89167a2efc8d8813b0b7609b20fdc5b917762efc077829b250e2eb415f82130ed21a6c3bb81fb167a1d5c5c4872506164b445928575167a2c9402283b50c4e0c2c09885b900a22d4c1b38411019227048d78ba312de25c43188dcb18fa244c41285cb024a15cc33a81bd0e4107ee3b485b917760a6c34d877702622cf49398b8906164b4459281fb0aeb0ef4651808f0c6207e45d18ae3183a25220fdcb3d164a01141da86270b7201445848a9315a22d4c1b38411019246bc4b7896912e2252c62f8c7d122631cc2e585cd024a07ec0ff867d097211d487142138b720afc5d6869b026216e46368ba3171201445dd8bbf053621cc87f83a1164a15d42f18b67187a1c9410945e3964a16e40288b0915262b4497e90cb16a62cf420889d111ca4b4c1858771235e19fc33e84b912de3c74748457582620c943e28366871f34741cf43658c2a2dfc58d88b507c906361da80450ee20724314858112260f9c6e28125198a253c05c8d2a81df0d9407787d7249e044445288a710e610c43ec85e3071e326c0c689e1026249d47bd86df078e091a1c7c3650fb22e741b2924f02221f647bd85e3254601245d3859b163e1f5c45286a301de21cc55b85751de24a7c1c788f48bc70d9492780ef10e2044455b80490c6a18ec327857486cb46dc07787d705362edc5df80491752044445281bb10e60e841b285b725fa0f1c098887716c62ce43738c9b00a22e4c2ca8725078321ac48c436590e218544538431114a1a8c4398111176201245d489bd16022a2c5648b4f06ca2e7c2cb859b08b20f040988b3908220c7c5c290fb19d6421c022865e87272e4c33b92d486cb2d3c453843102222ec4024800f031a326c5c98365222d03be8db85e302221f5c0dd88a501de1b9c30388a708624a1c8ac85b71aba165c55b87d9174e2d8418e83a307261bac5128b3723b2198a375c7d70bc6229c30381110376229407786e722b216dc6ae92870862165c3ec8b9d174e166c55b86a312fa25745698b828b2f26f45d48bb10b2e2e7a077c6070fae178c4538431114a04443b4829b031a278409882cd030215d436f8ac915162c0400789bd176e2ce45d88b631566011431481c90e4a323419291d5044225dc4bd897d099226144a5891304a6048c09281f901d203bc07580b91c52075c13e81fb180a0fac5a7860f081e488236fc6df0fb21bac6cd841116991b7e55b87d9166e2c7c36f8b608dd72adc3ec88b5244515d62ba8b848dc326f45d48bb1173e2d3c2cbcb630b2e42fa36bcb49161e2cfc85f8d7f200d181e3eb85e3114a49d44f08607001e3ad4331c111250e15d455b864f8fb222745d38f7b048a2e72303d0cb0fae229c22c8131114a49d44f084310d46044494387690c0e357418f864f15922a2c58089bd176e2e1459c8ba917622e7c94790fb008a18842cd90870cbf276c4ef8c931996234476884f50df63d4a327c575156e1f6459b8ba7173a4a7c58f4607914a49d44f08111077a328c3208603a29a08246f545e3a49e2efa2ddc6290b6115d63ec8b828abf04fc32d44e18c5a038a1bbc37306ee216c7748e7088fb11f4188cc5508560c4223ec20908fa3284070842d0bd61d2c26189c688fb138423e853f996e140e3998a7e89c308242f5847d898a3efa188c69f18aa3284108831106ea216c738846589861d4a188cc5504221a7c65085e30ea642bc53f42819652025c5ab408380ce1f4c041418d914a229c22d89e0814f2d445a18b0f164e2cfc1888b4705022d2c053818d16a50a065878b2705022d143138071169219dc2d88107169d0d1e43e80f685032cfc59383cd161e2d0c1888c7b168d0636135829b0319073e5f78a24831b041c07bcb2711262d3c458876d01ed05de5d489bd21ae2d3a09bc12d0c623e647cd8ff50e4243a45fd412d8c6231ac00d40f7967e40e407b401b8c62)) (q (ReplayFast.packedGroup 6 0x291c4bc8d5b05210d1e1a38b4883572ccc59681ab165d00460088538810b021438f40ed810a03b2249c011010a124a303c011010a181a0fac01103e91b5600880850da91116008808508891e4604280110f21239604280111479207e0088085103d238e04291d28963021425848e1810a004478e48df8022021471442d3810a0044169416b802202140b548dd8022021453245bf802202142df48db802202145f948d3810a2b9a464c08515850d76008808506b9002e008800a918b00440428cfc9187021479b411d810a004408e48bf8022021475847f3802202143f94141810a00440a048bd810a0044475441f810a107a45dc011010a3a4a0d2c0110349197600880850cb922e600889a49157004469840cf80220214067489d802239aa43cc011118521be00888ba908702140088ed0906b004404288c8905f004445f482d802222e240dc011010a2f32404c011010a234a3e2c0850022239a001c011010a000a3d0c011010a2382036c011010a01b23cec08511891e6604288e280ab021402a4779810a237a3b9c08511b91d8e04288da8eaf004474a46d3810a3652349c011010a3412342c085181d17f60428be88327064c58744f393761dac5c144e189a61864644446d8ede12021d6c833060a0c52087c39b021e0e5a0c4c59b03110e963498f9a84bf26f459c8ba90c42166c35c877884a7394c5c040d596be22d40838b62807710947e683e8807340044998037a3c22dda01acc6917b239ec62440138d9e1b4c00b401180222ae4566801310c621ac5688aa9009204442778abd15822a748658ab1154200d463d8873156a1dcc33b85bb159100d6566801115722ac4009886b1552432c550876f10c62b440888ac109de2a743148049157a00d401b803b077a2a942b4890d122231bc66590d709e62ad425b84e08027004455c8acd00261da464d8ab5007200d401b887310e22ac41d086150c6a1dbc54e8aa121960a1c5548aa5063a3f9a009c01115722b3401c803b04a61c8c3928ac50f82004c3b287d7071a2b443f08ac90ee621e4636882f10e6097c06a438d914e229489589e084a73204009ca0712fe11b40088ab9159a00e401a8037074a2a941438aa1075a094c0fc85fd15520e2c1c683250262358421f8ac900262b422fecd9b077a31ec04743ad80222ae45668d9b153a0a1c55083a1075a21cc43a8bdf15510e96503897f140a244c56685fd156a1a1455489c307420e946528aa08d0b2b340088ab9156200d401b84ef21962a7455080c90c4e46522fec46d159a004455c8039006a326c63d87730eee0e845648d61154117b63678bf8889f0efc404416183a64582008c161157a166c434803700762b342f685fd13be25fc22780110d0a2a843b78ab08d0b21cc1d090cb192a270c552465f841e00343aa45ed8d721a940fd81111581113e5668161157a166c0088039006e00ec2f68ac50e4a113a2f6c01111fd113e6778fdc82c34a1c5664011959a1da4434803900761dcc5648ab100222b0430e85ed135a30e4643876310a23e52008cacd15621dcc56487770ed221a401c80370076044422787e10eca28144ae8011156a058455e859b0d7217f22f6cab10c3a3ab2008c5ef0c3200422aac7330e62197a29cc3271c95125e2da8b4e87fb15545a542bf8fd6412424c85f285532ec459a90731ac106be29c8b4a82b31da43a64151852a0a340ac81510a1201a20c6cba9020e2eaa045c0710bd9008e0428023006a2f92042c2bf010a3b9c57a4085835e2bc40c68b05010a2b541548b0902222be430f8ae914de022a154c08515aa2c140838b01035e2bc40c682a8810b2c1415f863b010a311c56c42bf960a041c58081af15e20634576807115ea2ba4122876b0d0a2be2154c9f715d106be0428ad903022c120c6cb05020e125c580415390b230140f4874e826f0c442f584c5098633844e3411382a601a2045caf90d4a479a044c87b11350216582823b020e2c043b68ae9010a2bb40388af5092e0224584811115f2188c33b82450b76457c5788ad513e604ec6cd85d115c20ff456e4089820e2c0424b808500e22bd43b688630fc221f47d28a1d18d20bac44b8ae50d521a6c57c4085810a2be431b928715ea041c580811116121f8434a876d0112022c24b82bf15e204b47cc813705e640ec0858ea6810b02149438af4810b2ba40838b010eda08ec044808b010a038c56a929f076a2bc42d284970b76063433a8a2713363784412875701c200f407740e38c76328c089408595ba021456a83b301c50216377823b009a2ba40838b010eda021430e8af1010e2b841fe894517b214046468ae4810f169431d81ae810b2ba40838b010eda02145788fef225d021631d8ae9020e2c043b680850116169424b80871a0e13d425b84c91bf2489c3074087810e022c4db8ccb08da27d41fe870915c21a8c78140e395d2041c580876d010a021c56a8629253e2bc431680e305523a9c4db80e91c611a162698089010a022c0888b090fc23e9415f8a2115ea37f40388685096e13c2154cd07055244ba3b3c0c90c4e337a1fec089010a0e941fe412b877a04ac5f34497916222d424b4757881e450a1fbc89507ee1f043a693090a6a45cc62a8fbe88ab0aec61741fb88aa1ddc08388ff03f51c8626983de8e3f2b345478bce8e2f035c2f547139726) (ReplayFast.packedGroup 6 0x2ee427d84ff01ae014462a82a10cea028c4ff8985151e210441d8bfd0a02103c2168b768e2f10d447245d980a2169427e84ff151e078441c87d90b02253c7238b23060618bc05787070d4619443558f030c1a23945b2914501d210740bd9061017e17f2057c1c70382236a051c0d714022eac54781e109f2014441e85d916ee028c38b869f18aa328415087ef015d1c5e2ec8b7714022eac051864d0ca20ddc54781e1107e20f438b8bb90fde37c45de87d90f6622ec50e92ae8bb3140402840af97721cbc15c87a50bb22e1c3eb80af09022e8238bc7c11e82078427c8051107a1cbc8ed87a50f562e1c3eb83f9090218160488ba081472ddc1bb80e116a228045d58a8f03c20144420883f1076126c5dc84110146033430286570cea22243d78ca10f9605a40c58bbd0fb21c5c5d98b871a72287c4c281ef04fa0fba38bc05109362ee47cd87168c0b014424d8bb90c0a1a5453a83610f963e6c5de8717a5962e82302c6a301c22d445bb80d708220ddc0f08051107a20e441d8bb311ea00b42d288a508621f5c8b6875d130a13244ca860b1c8a1c5a066c0511116033444640a393d225844f284fd09fe2a3c0f084f900a2210441f883d107220ec208915d07de10c421b8433086a09f413b878b16ca2394042875d0ebe02fc05184c9042a03a42ac80d9073d0dde0708b5114022eac5478051108220fc41d850109362ddc5dc84ff09fa0ddc4458889081e19d462a82a1128227fc3f786050cae27a44b083ef07da09f413d843708ea021447280bf11e518164a089ff00a2035c1bb8a752316078441e88390d4623d40168c130b4a229430287d719b6184a3f7c4fb09fe078441e8839028e22fc0a288e50fde308a4a0c05106ee222462a82a10cea035c445840f14022eac24d8bb909f613fc2808b77151e210441d8985085b05fc1f583ef086e10d4216417f93162614420883f107609f434988bf02fe00b21bbc05109362ee42808b7714022eac547883b0f5e32843e581690d3e2ef444687d9081e062c8c58f9b17422e1c57789ff141607bc13e91a883df1f6427d84ff108220ec4c28a0b1b9e46a445f827b07da10dc47240d781ae07bc3e5925a83df0144444869524ad035e5e08a011756078427c8051107220ec0f78b3b170e035c4a08d6d174216944a68beb1492225c53a8376929b01442d28b3b01c2078427c883d107236343ae8b65099215646d3911f01b204241ea8ffe81af03845a88a011756078402887af19421f043e5869f17722ef48db8a231ada2ecc5d0862b0b4a3e6c14f80d72222447c5b241ef978203845a88a011756078441c81ef129a2a3c3d78ca10f821f2c0b48429177246dc5de8b7709fa13ec3568147118a1944716494d80a229d427c8bc1128207bc2078a0117562a3c0288841107e20e441d8bb30d52225c52289851316222433a869d2122126c5bb8bb9087225324a0c7d70fd625045dc47178c5e2c8a0f7c05103de1a7c650888a83df2e1c5e080e116a228045d581e100a2223c7a087af19421f2c5dc91b70e2e2ef427f84fb1ada2e842d28a23176626fc31580dd1e8e0a7c54f804b01ae1d140eb89c716ee072c40c840b051e0f440f790b89447288c5f84a439ab6319a099c581026528fe3d78a74947b16947b64a35907e20f475d4a019dce01424f3c49b00a1277e21c92191d9d27564fa8dcb012d0f166ed809684170f1410549d1963a22d44de49c3911e0b2c62a413d827a2e7a1f2cb1907ca2df218cc27d117d07864e181e10f960c624e3cbbd17722a3c41c8bc124b646dc6a386ad148a22fc5058dce8e2f014442c87310e661cfc38b49c383c21da4028831917fa222453a853f8d3a3fa462a40e181c201420f0c05103c2038618880e10a7d23e6028872f0f821d3451984c301ce178a0c9cb3f03262d1a0f0c0510ed2318c4e189c70aea07ec8ec9131020e20e441d88711dce126c86586151ce648145238a45149629344bc89851b8a23442808e730aea07ec41f883b026230f436281e111f22abc2cb930522ba2a9c3268178938f270c02891310ed2318c083849b219614046804597969e47942cb49c3820e33aa4e0c13108722f8451f437797661a8c3548d4d1755037e06f83c5041e0dda4ddc76f170126de3b78b7c934b333c6c08cb8919f117c467442d828a239215cc72f26121d4a070c0510622328421680e0815f014439791db0f4a1eac121880307f207cc7a08c55057208642618c9d0bba02bc3074975993a1d324b5c36d0ea5253634983ea92831cbc3d24551a2a22d4a070cca100a20824070855092230704462453f80a23efc262805104120c4429f85ea8aa324443a585ea8a9f1c9443d87e110c6153c44b8a47148a356c505875d0aa23942496c7310e660342488d09501c204da47fc105248641e247bc7e5194d23d65d98ba121ee1a940248baa91e3071c0e093250ec523ae3f08cd91e1119860fd8e730aea2a1452389791926307c18b866106fa292c6e2800f1dc247a494188eb0cee05e43ab8b4291d734245bf46618bee463c30b843f0cc10c5e7398b9b17322e2c33b831691cf21e448e479b883a45f238fcee50eee069a0b9cc3917b205ca29cc82d0ec50a460838b8483571f143b140938fc222c40d58b99166221f411083a9047e024c44c41ab916206ac45887e104420ea45008f810f36))))) (q (q (q (ReplayFast.packedGroup 6 0x41c5ae90cb01e213bc13580ef03f606344588b3310c60f144ef8130878b2c6c5ae90cb16fe0634599869b0a02423c5d289910cea16c21d5c6150c423acc58d40f1820e18240778ba90c9204445d288a9086203c458d83ab0c9a2dfc5ae90cb16660f1468d43ab82222e940788b1b0c92229445482f70c12202c2188ba901de2e6434b8b5d10ee0eac599828716923b142808b8c87570eac68d876d02e6264a34bc0f1163619244548431175204445d290cb1666346c4cb8dfd1a7e2dfa078c609174e1c940778ba902222e9498f8b3319d62dfc04b80f114422d746ad84ef15de2e62324c6a30c92041c5ae8609174e1c940888ba5175203bc34b8b330eda10045bf469796ba19345cc8ba90c122e9c98f8b1b154e3ff45bf464d8c1203bc5d48ba70e4a04445d28b7f0ed610040c08b328c931a8c08390cb166618240888ba5175203bc45a864909de2dfc58d8581012e07243148e388c93432c5998ba906161db40888ba5116a18240778b9923be2dfa304c1110add06ce66081b28703229c1c087a48c0b0c9422489b881672eac14d80b30add06ce77e88a5036622a22ecd1f315a502ce14d8111016639e40fd456f89361c7a2acc07f00f61b9a29bc7df11c911a6765925723161fe43dd888b1a863384212824b8a6e092c453435f90120d7c11543f38fc21dac6b643e581720d521b2c19b11c90ce613d827711c90a1613e882c83e725e446541ef8c3a2c520f0cd651d4d075602a89a6839f29bc0bc41b381ae200c467410f8672043a0d1c0d902123ffa078c00f01de1002070c1b30495035e7248468819b1e6450b87b48147073c84d40579176287200dc0cd0036015c27c80a3250e01440818e7301c2041c0f080d7034603c43e081f281e346c402880a30c76185473981fb03c220fc41e8839107603bc8819015148e29245258c931ab6372c6e2828506ca0f9485284ff09fa13ec0ea9041255e0df458a80f101d9068e0288615020607ec083883f0eee140424d81312246440c41f8839107646c44ee8a47149a324c4688f630e81035e028849b01460fcc3bb840f0036015c9438051020639cc0fd80e1020e078441c883b01de448c0d186750d3a315484882a1236204c44ee8a47149229346ad8dcb11a20a144e080d71d6a003c0f7842c8347068c44443f390e2028a142c83d107247e45cd41f38e5e476c3d5889511f20fca0d1c051110e21c2081c6950c6e318c40688871111006e07080a3020e01441b58adb0036028c083805109f203841b58adb0c5a1694898805703f64a1c0f0883d107220ec2ba81a300823e642f48a9f01de315465090af01a61cc42ac84db10be1d4c26492b114720b140f98c330206058c00b8285086237ec8b341f39ff21ba20d1c0570146014427c80e106d62b6c2ba81070c5a169489881fb250e078441c883b09863a9c0748103239a1ccc60a833d03e604c42ec81a3119a1a8c2b789dd006a1eb45238a1d01de1ce44bc842d207241c20d1c107107603dc41c81a301de48c22ecc6e921410dae02881698c5a05fc43a405781464a1c070810703c2014441c81110a02126c02b8b4b174a2e040b4913118f61ce40bfc5d909861a5a0b4c0a30222041c077813103c2014441f883d107612441bb8b9b086221dc2408eb513fe2c744c2836b1f3d015e05180cd081e041c028849b01de1404098811101c205fc3d790a7092210c41bb887721963ad40e8816900ae04f20b4c1d1014603bc0f0883f107a015c4de8b9f1f3e2e1202bc1e102d2094c5c18b2d00ae2c520b4c83d0b0205a47bd8a7d173905a60f0816916322cc445a805686ef04442488107134505fe0f080a3250e0444028849b0a0204c4066840f111219d406b8c55058a0a8408380ef01c20ddc898862d02fe3a9c877875282ff01440518f670d4631ec3168131022213e430485590bb228dc81d800f239a075c0bf88b503dd05fe420883b085a2d745358a1f09fe13ec4c2817f117e0fba0f7cea308662ccc53181ee8bb3169434b911f0dc910b61408b6286ef0ddc0f080a3250e0444028849b0a0204c4066840f0cea035c62a82a101c2041c41d8b47092229ec5cc8b9f086207bc3518651114a4574775898510ee26548658eb50fcd07be420883f107607ba1bbc1e101464a1c08880510936140409880cd081e19d406b8c550542041c07780e1108220fc41d85ef092210c40b48b7f168629cc35281ef9086356c3f78657131245720b4c5ef03c2210441f883d10761204269861d13fe27644c2813d07d6160445a878714f9035e08380ef174e2e0c5db8f7b01ae2e74352861d1469035e0838bb700a244c43169223166e3acc2dd8b1e814713e40288a011756028c502895d01ae05a45dc872f0f82476c7a087ab14ea2e1c1fc8bb3210e18120b4c0d71be22ef405189ff141628045d58a8f00a220ec3ec837717663e5c53a840f0a021ebc6508b77235205a413e81ee86ef038406b8df1177a1f641bb81e10146356c51092af14022eac27e8a0712fe28146e2895d13fe26145a88a8f00a2210441d8b87210e160469c80af085a2e843d787870c9a19242d2888f0e12103c30a83ef0bca33b45bb40d78146356c5108a0712fe28146e2895d13fe0ddc0708b5114022eac028867518aa1a541508bb313ce2ee406b8bbd170e10b684385d91741035e5008bab13ce) (q (ReplayFast.packedGroup 6 0x1245d5888523162ecc20991d7028700b45b28b9500a22a3c45488a721a627843fc8ba117721c9445e4067a4ae462c3cf80671c02050a033d25723161e7c02487cb1be2222c0c786a100ce37b429e832f0a860af43ff88cf002e22a40dc8399073e0ee411a42bd8f96229c75c8775075900ee212833107d200ec8cb818303d60af2209d00116ca11a45dc8725172a495c0248bab0b2a220479d8bb300a22a3c5bb8037007210cc42b89351392258467f80cf8b2a22041f683eb108605140a3814904ee09ec13e86a70dea033a1f9c051172a165402143ef845210ec1c34197890a065c24642cf859e1de21e3c31d1f5d0e9e06d892d17a90e4627d867d0ca90c1e2278c0485e731bc02888512226171c2e58495097a1ca432442db898a130c2d280490f821cbc42f8451007d0b4e42c860f0c1a1b3c25742a3805200942e740198032102a12fcb57165a461c5c1424990d22df210bca4b1b8a362c5be81f51685080e5a180c9162907ce431890083cb02640b6814a8207313440d40ff97023b8402f8b9a817b2a0c5398a5f0d52218c4754081902203bc21988850cee16e40288595129e143c4f989f113ea103c2098415139a282c6e585c70b96311404b84b9097a02f459b8779105e222c13e872d0101024e5288b351d3a25ba045c015020e22d44e892e12312094c23a8a51166a31643b3401584921a6c08181e5054604440fd88b1026210e43778051002a2d0c2a59287170602cc4a888630e4a2bac522851919464bf430a8cf30ed20e445154015849200545878b450c4e299c08881fb116204c421c92870166022c1358c6d0c6203fc0c08b4d0ed22c9c0228aeb2092291c26484cd09a2183c0748120811707ec458805f168d005608881fb116204c421c887f0492041c2a580ef250e02cc00a8ca3077a0cbc30a8631050e33c47ff910b011e03a40fc8a2b14f2198c59840158222152c94380b3020e03bc0fd88b1026221fc00a887310ea1da430a8631183e384c0458a47192607cc0988439050e024a0f9cb5b0d7247b200ac1110a964a1c059810701de01440fd88b1026210e412483a1078e00545b08b59162229ac59485950c4e1dc418580450a4207cc1758bdb149229343d987b11b9623443cc8773104a122c49e8663129615dc0df8203042e206a0f9c111226d005608881fb10ce0e8409881070a9603bc4588bd3148e25e469e837d1492372c522898b130a10e4192887f14b20f1c94380b300a2092412f893503c607cc58f8b17161a2bfc3b88bdb060e15f400a41f3822207ec09881070a9603bc4588bd3148e25e41928867078e0e840f982db05a64a9a16dc10701de04440fd8131087231b484c42d3822207ec43383a10262041c2a580ef11622f4c52389791a7a03ac1be928701662914192805115fe21fc1e3825f126a1cb44378a491b96262c4c2876905a64abc2be8015074d097e0889287016607ec08383ee83cb040c08881fb0d3604c443f81070bf62d3c5c2854b250e2edc05981e500a22e4c2ca825f0c6221d465183a1078e2d8c59c87251231097e08389bd0c4e4a1c059859503f62e7c35c88a316c611ec97e41e5a50e041c5c28249022207ec34a863705e621d46518b9f078e097c5b141038d3604c408881fb020e4a1c05984610bf62e1408189bd07622a2c208831f087221fc0288b930e260fcc2ca80c90c4e25a44b88fb718d2317c63e915d07d617340a381490c96079425c88a110de0b6c3fa881a88c304440fd9287016604c4208831f068610e443f82490dde041c458810300a212d460f85db25ba21c443980ef0c2a0e8423082eb0d5a36d45238a45149a432c4b68979130a23447f0878907d6121c58a8b1f163209ec45b816a88c3014421c88651d362e745be84611631176e0fd8777221636d225ac051022207ec4588131020e060425a43f397261c4c2ca8cac87df16545c88b592392247c0518b92802b1ebc08881fb026221fc45f80150f0e09ec32e865b0d7e1af433f81aa802b04440fd813110fe0fbc1f8840f187a005469d4347985224cc3c6878f06560c0627f84fb04ee14e2124c63d10ea0e849688111020e04b47098c47001e46b40fd869b250e09240988c3d060202cc1a386b911623e3c6da83f31659048e2ed8ec682430ed448785d10242048c6b080bd037e1b4a373d1931ffd1b966878cc71a791abe43789a88d2f07a411a4569808a15a203dc07b08ba381a2d7c7310b5e320a252c731094a1d32199c333197d1936709809a8c93030c06585388c132cd42318b308c0b006c7154555975e2e74231c6af0d4a07ec02480b288a323b426f856d0f490f1626d8e1a85131a7c02741678d3a3154346909102ce0a221d5c8590aa90d9e34e8c550d1a0a2c1b341e19f3207846f0418d9eee1c2a043c63522a60134043813a81e3356c64989f8816703c40fd83ab06f2219c21f8451031a02cc1e288b10fc206041438899154e41bc5a44451a63e03c40fd83ab078b2ccc1d4886706f2063408380b31162181422881310b6e03da1d5c0f103f62d740c680b311622dfc3048b9907560f149688eb51ce6307c6ba43c581e207ec3048b9916ba432c599818d16fe1dc445884d3078a118c8248249174d18265ae90cb01e2041c5bf818d166607ec277826b163603bc30483bd0b6e31ec047813103f2218c33146099692) (ReplayFast.packedGroup 6 0x18a42b440ad948e292c6498dc5005e364203dc0710166005405e8e8f027a01ec05681fb0a7203fa03dc0bd1d1e04f4083801501de0a6c038833706a602d403d8b8b00e200547418107231207ec885889716f603c45234353817a3a3c09e8107002a03bc14d85b700e202cc0288677015a07ec29c8e73221614f203dc459114e3d3403d8352827b01c460f80150b6e041c0598b93137a2d3c5d8813d0cee3cf40568574847b087c171410d80e215ba05ec26b053602b400a80870b6e041c11e807100a207ec29c810d13222064391908f0cea02f45978b93171e2dec2d88b16817b33ac0598595017a26f45a78bb10c8a3cf205ec59510c6074405e854b16962cd45c08b1d181a01142e58bf7139206fc6348c3907d224ca2a5c59510c61aa44808b431e7a2c5211ec071002a08f42b086db0a9511ce33b887d12021f842398b7c8ac31b6c056454b80a202cc0fd887d020e16dc29c8015030239cc8858c1f202a291c649854b23d2291c4e680b310fa19dc10b81768a97041c00a80ff176114f610b88968a7300542ba4533863e051c49a92b48a3318743b58a34804f009401383548033006420240ad820e02b2283c501084112d646283a3091a378c20d81aa896710cc6878f4522b90d1e4408823068e287224ac503026d11ee0fd8bc088eb13fc27d853888e307e410c42cb86260b2a234c41d06b111962688461815e1c2a22ec32f25ad04de2f58137098a1d2c7df42b78f721cbc3d387a50a660ada22dc73720d1031620e80c520fe03f2229c3bb065e338438d8e6088a3140c3a1923a886f473464c442d8e6624b4903841387761b9a1fdd03f1b3d0cc62d7920882c70cc41dd84590e3633940b1839887eb1cc423242bd8ff20af44534295864620ba0dacc05052a352a0b3c69f02cd01ee0da807a816702cc5d543e98fc2213c429832106461fa446f875c841702e41054307860e2fe20a8c3bb19d20394360411385260a340a880170a0e0fec08943e3887a206a1d6c3d301590e364548c13119d06e622c83370ffe0d4c68e81b503710a2610481370bc2140c3a9406d80da114a140c07916c9035643b837680f301e414080d516522c44083801516c62d7c5ab828900922d7494f8b5b03c20c4456d4289820e2d8c5b387e1226e0354594876d002a2d7c03c828116222d5c02286290b020eb4144838d03c221443908b5a875b00545af810716c62d5c2c08281162218a406a8b29008a2d9c3f091370eda212c14d83df04d6134c5ad438d802a2d7c1408b1116ae18a40838b6316ce22bc03c828903c22d6c2bd8d74851300545af810716c62d9c457913700f20a0458886750d1a3c14475407996b20a04588801516be18940838b6300e201e406a8b290b622d5a06ac0d5002a2d7a06ac28116220e345ad861f21e61bbc2bd81c901aa2d5c0838b630b0217641448709109a01244f78b6718d22a121c6d13116ae2d640388b5d002a01e43bb810716c62d7c2ca82811622253c4f98c95139a4a4a144cb5f0af62d6c41585d885032d5c00a8b5f051218ec6358b3f23b221d41d088711dce2d74594810716c60c2c06a8a6b09362d84077829b0e4a0a045108a1f143a28a4649898b141631a44689087256e2d6c2808f6716aa1a8c9178411086a10dc24681c7071a3bcc7cc438d8cea315415088e50f2e0f8c32c40d5802a0352144c28916ae2d64083801510ea21cc98f81a70c6a1da45b080ef0af62d6c392914e85132d640838b63002a2d7c0288a6b07420f241e58b3f01aa2ca4185807116ba01e42ca81a716ae03bc3b88623085a288451389cd0ba2371456b85c724a21bc437d84bd09722384369825083230a7c2f385e501a60374262873324d1050e26286f281c3220449a88428077462c92b803b17fa37c4033cf6b16a224bc5bb831f00922eac4428ded081e2ecc54786750512315415082c101c200b49248bb90e4a06ec033879f1152005c83c8191174244642cd8143003619544f28c9315a62e1a0a1c88512b624d44af8843160e1c5c32a40e198aa0aec16082890d3e3dac4978ded00920e048ac81430ff2038482784b319ed0e0646781bb8ac2304a0a1cbb905122ddc8ac872500cf2d9475b85890ed21dd44198b3b0fae26c201dd2570092462c5d98e1f00ce033c47a8bc50286116415e81bb0076427a0ddc04917562ee45b28b5123ae0c740dd42bd88ba116c00b87ff0f76304c2b387a907ea222a0ddd11917422e542ca8051116a2a3c440872507e622f49598cd113e211d421d843d13ca134c26b87030f8a0e447b2414380ce462c92b80cf178a23d41eb80491c3e2ecc45388a90ff21ffc1a98d1d032206d46748143066e06e63df8d5f073d050e5a888a70ff22ee439280491756220488c8ba1172a16540288b6523ae0c740a192b319a211c421d89e509ae255c40d89ed189a0792067ce011c06005c4f08d2280cf495c8c58067037245641d682bd03762ee439280ce837701243dd87f903760e3400b873519ee39ba067d25700ce0eb45bb8b5108222d94219803700922eac4428b950b2a387c0288bb3151e2ee4800803910ae24d44e48961019d0af615e8380875b019c209918a870301440248bab16ee22145ca803711ea2e845b2843317662a3c8eb88bc857b1c8c15e872517710af63dd87f9070222920dccb7700ce2d94219803724ae))) (q (q (ReplayFast.packedGroup 6 0xf0c75a8b8100a23b845c781a709a603bc5d780f115763d545028b4b063625742a192d90bf103b60008131009202cc442801501da2e6c59a8b8122f62d2c58e859b10d226ec02284d30c42041c5d881690d4622a40d98d490862155407887251eaa27fc50383df0036282c4688e51102e3b3a0b4c0490166166c6b4856f175d03b6000813101da2cc45a38b7d163226dc2088107173e22d418585bb0a3e19d44cc8daf111103b600a80ed052205a408389bc82d30124059908713b62fac66584d30c3a041c6758b39008a13d42b78ef101de2522076c81119d601240598001026200540b48b2d14e62c542b780ef06ee2e0c2a48b430e4a072430f88b510d21a94208851f025e265c4cc899b1926356c6e58dc51aaa4abc017852701d905a645a88110d4a166c30e90870b02154c4ed85d90cea372c0e488890f5e3962049c5ef00f605a403c4087802a021c0e8402d82d201240838ceb002a000409d8991032a03bc09487af012620746ed802c8253005400089e2805b04a40c280490166041c00a813b032a03bc0168b2716862c3c5a286770b6100b6028804901660004098831f08221f9c8f884310b2a19dc7db802d0192080c23489d51619061602480b3020e0054000813104a64b8418f84ef03a22744314816900a246242ca80c90cee04b62088fb68253013400a818502230ef463d887525fa11743008e0c821b218c3f0836281ab0004098887f064a264c5f68c6900e2333c05940a9800204c403c83251a4e3b1c47d91ee814726f41da8b3880f701ec1bc80a901462cc402480010e5e1f043bb88950e9a4c2454485670cd102a603d80a901aa44c459640d590d6041c0778111000204c41928379226231ec59b8b3514c633ac59c83a1086622d406a869f18aa0c446508b2711160b141fa853901d2417c1c486e509a225ec6e580ae81ab18b42d285e71f3204a40f040a986f2029e00080d4810721ac6ff407b82220de4000813100f6020c0518b9b173e22d40db8ea2814700042d2862d0e5e1f0416d8091153e17a43a981ed0d960d04054408382221fe415b407b82220de4000807b092245641bb407b8476041c67580ef044221ac1bc8001026201ec9548a77176d01ee083823b0c5a0e0c077811110d60004098832506f2019403d92a717063d5c04b407b820e08ec31683830b4a33ac110886b000204c419283792236281c4bf847d071603a429c90ef1ae101961bc8baf2542028a00cc1eb24d900060838001002a006428091888033000400a85750b720062000c501000211ec0838065003316dc03d801900920444086849108621b841bb854901de307c02880b3053601e423b903907fa09542db807b003243cc086829b00f218245988b27166e298c30b831d0e4a267c2584065820e000423d81110032043403d807917222e4c2db8491168a10c423b831d0746028c597400180f600644498015020e4a1c2db8e7300ca00042db810d020e0054449801900f601e418e912280cb0064086829b002a01ec03c843f020e44b452688d1148e356c4bc85b7250e1b844498e73016603bc8798083063a397468b837d074601945ce8b9b04260fbc11387250f36476458c8e4520620724075840f083611d444e85f31a5240d2032c07b00f2005404183a300f601e4086829b250e02cc00c90f3002a10fc083912d148a16dc370859b01060c745248dcb01de019427986050085020e2db810d020e224c00c912280cb16dc08681071126006489187af021a4a1c059859b00320a6c03d8079087e041c8968a4d11a229144c58a471ab625e42db86e1112639cc07790f307ae0c7472e8d1707d2089c1be86751192223c2078485090e205437c80f0803300540c080190a02041c03880b300a2043414d807b00f203bc67585b7014e0c74435806517262edc59c85951921019643580a7063a33ac02882a30b2a0ff42238677153609543928b368033019400c8e8b0105019631a8cdd0259006600c80650107108c31a8c470a02020c083800f021a03bc03880b3053601ec03c82558eda09542ca82a388022e3a12ac76d00a20ff4200867704aa0d4c04b831d1b762e0a12ac2210eda21ac18583a900a2288450f89cd0ba225b46ad82a304aa363484d876514ae214c5a684eb18060bca041c107001e04340778423188e01c4028829b00f601e459b891f164e2cd4392886b063a24cc50e8871184a1da43d7881c803318d4623850100e20144086829b00f601e408385b71942020c42c859110ba30143a9874d20ca07ac0fc876900320134207849d0742125c59b8b270e4a21ac18e866e892f003c08680ef00a20a6c03d8079061608844f5825110a6251c24b8cd51be510068898b2f08022dea041c635188e140402c80830e6247348774083994216dc0388bc90106109c350888e8a7318b42d2910c87d3195400d83e888d31c0438285811001043600a810c87d321f418e83a317fe0f3c3a38d89148e29141be81e312da262c32b8655013a066c24f882f12360794234814a862f09145a1400180f221ac059805103f6000443e8adf148a2a12086c7e3021900067398c1f016607ec43e807910ce198454290f50b92291c48789791926000418b8cb90bee155c34243539686025c593407b8a0201ea09ecb3116fa025c5cf40f1975e2e6c39291f8817b20fc00d8654816b) (ReplayFast.packedGroup 6 0x2a403880b300ca19dc0538107015a003c0008131183e04e418f8051002a118c1228411025a11ec2b78a73000204c42488b8308621c94070412d848a19dc44281f519a5029e08380a7015b000409880a900e202cc4428c1f02720c7c0838065002a02b48c489d10cee04b454d8869143504b605680a921960054083872500e200d409480b300ca00041c987c11ef502b6054801521ea000409880710166221409c831f00ca04b40fd910b1ce604f46698677149602b46e2837d0eae3642096c0a90272432c0b48001026201440388c1f002a43d401a81d10166019433b812d020e0e4c2b78869092210c418f80510fce091c021899482d3019401a807101660004083839317162c5c597929f16f504f65c58b1708220432096c31f163203240964139806a02a45a2813900ca01240598b47002a041c5a792e1062d04e600a8035035e2d1c0548b45020e4b84000813103f621946698a4719263182088c4d30b363342086c87f08723b6a054d0cb015103b610a876081533ad40838035002a000409880a925c203b40fd87c725c503b601a80ec815301940548463006a03b40838065002a000409881fb0aea442c6698ed7138102a60838035000204c45a38b31173e069c076847a810722d428f4035820e05fc0778035001e019400a808300e202cc054867716f6444c3b58d9b16f63b8460f8b8b1d063aea054c0350bbe1ddc3b4808300e202cc028817f01de00d400783c90536019400a8001026202a45bd8a7317062544129872504be0cbc09d824908a62df4770851d08c6276426a810d08f612442a18d7d08623ffc20780e901c23c5c195832d13ae002c86f410da42e03a423940a9806a366c0418071183e00547708035001e05a405480650b021ddc059805102fe03bc14d8001026209145988a7b173a04f4185810d0fba1c945108a1f144e28a423d8453139a282c6e284910a3a172c37886fb0e1610c40b780e30f661d8c3e2827b047902a601a80a7801e22d40324083827200d2040c065250e39d201ac287006901de02480b2806b05fc032810719d6044403c8ab3006a029c2f7807b000204c4192810701de10cc03b822102e6020c50e8b83012e2eda03bc7cf250e02cc083800102622cbc5868b2d01022ce201ac0010262044403c8325156605fc94380b3020e33ac077829b00ca00540fd8575187a44dc72086a914b201dc0548035044207844f78b0d165a19d44a7411182220cbc1de92fd229a082442f4111802a328c088864082ff0da474740a983f6000461e8ab30152360472b41699d062a32095c1c7122101de03280b30d521f3c00a8001026201dc5258dc5025619dc645854682572e4c5bd8363165d038e3c783390f19022e30f81ee80cb04ac032808b077a05a4095808b077a01e400a81071762000409880e3022a01945cd90c512f2291c43692a103f615d443f8a7109064064739408b802a01945cd8107176206cc59a800102622d2c04581fb0aea21947c792871ce5022e0d9812b01c604541e680ed00cb00540838bb10256038c0d98b35076a0454000813100ca45ec5a583cd0822069c23d8049016622140f58195175e05fc1b58b8f14a22644094808b0b2a303410141eb825606cc071811500ca0f3400a810717622cd41da800102622d2c0d381b7805a11ea032c001026204ac1de8079064a00540838bb101c606cc59a83b50b7a0192095c1b703f600540958b9b10ca0004098843910fe15d407181b3166a0ed4541810717623b0c896830b0eda291c5248a4d1ab6372c468919f104a122c0b882af0a5206fc06687251e56181a095c01503662cd40718b81008a06dc0fd83b5000204c408389bb10c62ec476181a705d6198c5a58a4703f2174411b812b055106de0f5801501c6045443a8641002a06cc59a8107176201440f68001026201240598885036e038c1da811504d62ebc8c38079022200b20f6c1b703d621d430a81ed002a2e3c0838bb100a2000409880490166221407181b3166a0ed408a826b175e461c03c811122f62d2c0948a51181a022c20882038f5e25bc4b48fb7141e317c2ff8e5083db00540f5887501c6045432041eb98f621cc0d980e3022a05a430180ec836f00540f58015108e214407181b3166a0ed454180010262041c5d8830b0eda06dc0fd84391d860bac5238a49149a356c6e588d10eba1d7c8cf8825090a122c10f854d0a52238c0df881a836f00540db41eb8aea06de43a80490166166c2ca8b9b0c5a2e3a0d9c181020e432c00a8b9b01c604540008131254243144bc8a4702d207ec2ba887f225905a602480ff802a05a2078c27706b9038e00a80ff17362c740718b81020e26f4000813101e21dac26981fb0aea10e48248baf0eee476496e40ff81c600547908b1c81c7041c00a80010262038c0288b8f01fe06cc02480b3110a16540db856f07f906de0d98015163a13bc07841b3802a03fc5a58b35020e26f40008131034e07ea07fc015163a03fc6cd80f081ff00540718b1d170201c40598b35020e26f4000813103f615d443187e105d603fc5238237195d038e00a8b1d01c6005458e8b35020e26f400081311696069c23d80f11d6a17bc03d8078834f218c7b187e11dae0baa078c015163a041c4de931f002a012407881698ade029a078cb350eda041c5cd8869009202cc2cd80010262)) (q (ReplayFast.packedGroup 6 0xfde33c83f688470e343cf89e088031c943f68c64836b30140da890b1c450ff6385905507ef19ec46243a985020ea408943f3863e4cb21f7c63906a61cf2183c013060d0f061d483c0826722d4099402788b6009a09bc209026d0af644082bc85231cc4148406380c645e21f4c6470d410f7e323851487ab191c28d41658c8e0592059c67101650f4633580b2879b19b4059415b82b602ca0afc15f016505560aa80b28797143405943c98d2202ca0abc157016505760ae80b2878b199c05943c38d1a02ca1dec68f01650eb636e80b287471b3405943958d9202ca1c9c6c701650e4634580b287171a2405943838d0e02ca1bec51101650dde36c80b286d7144c05943698a1602ca1b1c5b301650d6e2d680b286a7169c0594025804a124a1a3c6ff0ded0cf6441844481c7220407141338c5204ca19cc8611f6d068643281a086671654290403f90ba00fa18bc8b11f1d0bde43484e085e72fec2c742db90c647f20b1c775203504de1888136809301240b142d18a4a1b8a15ec59507210ade43583ee81af0bdc06b42ab804a1922154c3bb09950a8e45887e884af22cc155402990d6095a005c02900150a6e4318d46852339c421642879e4e0eb2135c7350789099e39783f684cb21841ad422d8e6608b212fc881148109562d49322817b20ec05e4167867a059a129c7330eb1092e2518c76835b06b485e4249889e301420b423d8ce602ca118c105089e30145fc8417002608c44e5823d05de0bdc42d80d909561eb2123c56d1cbe203c17b839e847f119c309423d820a08de1df839a842703dc03d8e4701dd080e3988733021107ee07b81130eda064a000c001221100ee000803a80cf000403341f580020fca0f7c00123ad07b600088f483d700041ca4039800200e20f0c0010c85074600088fe806f000401b4085800202120dbc00124b506ce0008544835f000456541a7800229b20c9c00118cd0636000918a830b000493e418180024aca0bfc001200105de000918082e7000492b416f800244fa0b4c00122d904f60008264824f0004093413b8002446209cc0011cc904c60008f24825b000455f412980022a02091c0010c7d045e00083d48227000459d410d80022a3a083c001177103fe00083d081ef00045de40ef80022e1a06ac001174102b60008b94815300045a840a780022c8a051c0010ef5024e3ea89530f89022e4a988d2810f000489040819cfa166c04f859f12b6257c32b407b80022eca03cc7bb1116412c03c87bb057a1fe4024818f085e0b0415d81bb209e1cd467b908880f31eec15e87f91a86222c765824b19c101c6000856516c901960008a4280871cc42538752806b33940728332805b096c131844c804f1e9c08987a4803700045478b77177205240a28474802b0c947ea8d3c801f0004641850308a2190a000c001008611ea000c065116600b403c80010262003c5388015148d003e0078080802b00b403c8071074600d40008fc312f232e410a896d010e01944598131082210cc00d800f002a009c53886c5149a01ec46882d0810f00b403c8065020e22cc03883a3000204c42088433003600d47e1802708c6043463f8123137a291c5228a4d06fa36244b6898511a208541f5848503be0bec03d92870166166c04588c880f71ddc000813107964764133805103f2293a038c01b00e20e846524071805a01e401a800f168e21b400a81af020e4b8400081310866006c032807103f615440c98a4723b2324c6308b4480e300d40078b47003600040168fc300ca012498f86d6804f0004098888510fe02a200dc0010262010c0fd887f006a00b408380f7001e00b40838035002a000409892870166165c0008131082200d401680792072010c013801b107e07ec43f800f1c2630f400a85751f86019435482e5134a0f3c7c78a47148a29341be8b31130a262c46883eb0caa343c0ef86f91191010e024800f005a03fa013c00f005a00d400a8001026215d4326400f8302003c03880b3006a00040168fc300f2041c0328015026233ac2b7812901de1ebc0138b931672028c0bb91e502e62722013c88510d6014415185950b6a22d440e84112446010c50f400fa2620004098802d00f217bc03d81fb10fe00542ba886b0866169431680351f86041c0329039013603dc06a81170822270466a8985001e009c76c823f246e291c501897909a21334461402d815a00b403285b900e202cc33b8001026222140538035002a432c09d80870126152c0db4093805a16e403280a7002a432c09d87cf006a021c03880b30cee165402881070002024c09840ad80ca029c01a80150aea06040c240a98166012423d4093937a2d3c94780c9063e3eda016d0cb014e00d400a8001026200b40fd857510c60dac04d402d814e00d4043810700ca061401680931725029e0838001026202a409c831f00e2307c056800f014e2e2c5bd886900e202cc028801509a61dac7aa856f1721029e0538107015a003c1e180a900e204e401a8065002a0004098812d22161044434887302521da45be87af0b02432c2b78b31092232d418583af0862404c514412d815201c403280a7020e02b40078139025a2df4311858121960004098841114f602cc0328677183e0c7c0288107006a0054598830b075e15bc094818d1f6e03bc5ce87af038e030c3928346825b) (ReplayFast.packedGroup 6 0x20c10f87c50f42024c48480c70b96274c48a811f013e03f2041c11301ee1db44248855108204340fd806513fe265c6378d1b0106172c1ec8175083d046618d8343063e045c21080ab089a42ac60a82dc8043003c35180f900ee01ec00880a7039200ec42488530636008405689910cee043c18f90d7084227244e98c6f08b242ac61c891513e2108c3eb81cd0e1603dc074881305a9043e054820f07720582010c021016b169440c90ab1b4a15b4257400f81f2004418d87af021e169400780a9063e108440c845904060e641cf811704b209743aa90ef098a1774849400f81f2043c2d2801100760c6c083800f2326140c42f400f8b4a044c0968077014e212442a884f00f6043407780b50cea003c01040b58ede01141da81c90e0a27cc4f889fb121e356c4c588d1024a02d487686570caa415c0b68364821f01dc03d8011014e072401d88551082213c056899108c619dc6c980b9019227c44fd80a9131623448c989ed0caa044c09f83b520ae111c22c8ce881f301dc00880a70076212442a807b01aa07b409480db015a19dc6c989f3192617d426980ee81b7140401040d183d2081408b810e8043108401b831f0152082418884951bd500460108011015a1404210831f0152050c2294081a28e313c5694021802202b42808036802301ec22887af1aae008423d8011007601ec08387af01a2020415082ad05620a9c06d80f9020327246348aea81f3210442a85c7096e172c05c831b0f5e2bac52688d1055e0e841a280a90f261e8c1b98425041e0aa401b40db88f62154429831b1082213c083843102ee11042218af72102041419d83a102260e7c054821505860c84191800101b627244a285c70202094206dcc69187230a46168a310f2e126404240d18076212442a88530636210442781070a3a148c29685c7139231a4614800115d6351c3cb84310842028613890910809020623d885310821ebc040804d0152022e2db83190841013623d803b10922154420884f00f604343d7831f06420c8c026881115d6015452389cd24a10136210847b007601ec07b88892086222c5238a45212227344c5804d0779020623d803b063601ec3d78431087205dc8408421020a0cec1cf82151112222c2139091058615041de87550d521da42eb402180f601dc33b80110b72212442a831b1082213c08387af004202a418f831d06420c8c210828108b204148408423073e044c07b82150f661ec43b681fb00ca27fc4f28c6f009b49442e580250b8d0086429831b004200dc1dd8134804301dc212898d0b5e012495f83dd0502044c07b802101b603441f485410f2500861858425038a1b0442f81f90e8606cc2e24011822a00ec424885510a60c6c420884f00f61ebc06a81ed004202a4026847b00ee19dc00889cd0ba2324c2e585c70bea17dc04080b9096e14b461b80e90f26104c1408037064e0dec1bf842500164afc1ee84e509ce044c6b080f6802301dc33b80a9022a21544278107021a265c4f289f30cae195470486f101421dfc3c384ff09fa00442108447064a0cac1f082ad055e021443789271302087c1db4011814204341eb84250296012448d80110501013608a8021015207b401d8849109e041c0d081ed01aa212442a8c930bee16dc04f80e900f6210401d80d5023207b42dc81151092214c3d78421006e0c9421c8cd307760a440458a4d1c12234402687b30631013601d810d01ee015451782ad0566048c02689b5091100860f680d50076212442a8841109e01ec083810d063e0c744d08421050200844e28a15012603dc02e847b02321edc07c811b148e29344e68c9311a217d42a6858309c613a42e686fd068a415a07cc31d06460c7c210828100ba11ec04581ed01aa2124427807b04ae03e464981a1948e046e000889681f30c8c190831d1092215408685f701f224144378f7101dd022e06a8855109e27cc4f78c9318d2046c0d0808a823314a4297852d14d2046467340938f661ec43b14021863a0a0418f842103da00ec06a807b13420c8c190884910aa213c083810d105a085c20d82ad0f6603dc010847b00bb0e340dc805c8043024c4c98021088607042444021920603e43f98edf0041024e634811b0125085e191832103da03544248841109e01ec08687af08ee01dc23d821700aa14a4297834d023229a202ac05514321eda23bc84910aa2104427867708ea19544f289cd192630dc2e34217868607b403d847b1112354433a82168117212442a884f01aa07b404585f684831da412041a3a22a068a239c84910aa213c3548a09112d0f160af83c50e62217a0a7c3bd00d1040e6f28e210031008e22184411e7a008c35486b30206053a011c0c90762072422184411e7a2c2c5fb86b313a6008c20e88f2811f0544047446988a201ea233c27b04fa02121d6c3ad06ee005a231c5950cee1fdc6c9445b8d064bfa18cc31f0152212442a807b021a222c67088890cea0ef435482e5088a2912142c87b11423f3c52285a1130a0fb418c83ea805321ec0148449148a3f3c22d898515fe168c3b1828507d511761e891c701650bf617e893724520f320d5c1c7038206aa22dc98b130a2c1c0a2926a88a3188c077444788420cac00d44459102262c22284ff0ca911164c5899f13da0cac45f442d8d56008a1cdcdd503ed043e08780b10735)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc3b585810c46043c08a803b024a0414094813118de171c2e584b70172046c4f989f51bfa372c04b811303a2113c8c98c050152184c92884c91e6a1de208dc7d90cee1dac31181311416262c2c085950f621ecc39288810f5e1bec3788d8b0e161a8c0e380af035604ac3b18a211452245c6fe8d5b0236196c3c3813509ea1d8410f898e826b13243ad8da50c260b8c3a6885d0862367c05141318b0227c450f86fb08c104a605686230b021dac33b859500a21f64440810d03ea3d444f88a1f08c9049605686230b021dac33b859500a22204086828102fe07d47a889f113fe134438585ab0355043e03b80f70e4a2204053807b0b0201dc05686770b2a014401d83290b7627cc08989cd126a435c087817e82471db4089411b9102194474f81e482331654440865513da13fc08c411180a2044208cc4bf02da0752088c13b010f07b407780d5010e0442081c01108f6019c07e41019b4e480c78140679be2019c1ee40fd807620440838725002211ec03b8881001e1ebc02880ad0b2a37c41ee818f07d2023c21180cf050210846f683c102261dd432f408f80f602b433b859500a203540f6818102763b84047859d13e633447ce84d309ae0b4207cc3bb1fae0aa2047c13b1dc247fa026c1c91ea6143c259899b0c9637ba00fc58d07aa007a008c011001e1ebc04780db009902f63ba83cd047a0f241de84a50a2e4aac034855d06261f32026c00f002201340478001112605bc0568051020e03e4210828104761c9443d807b021a1ebc01d829b148e2914526834f126a261401588d11d0e26cc224887b14b60fac05e827b054e09f43d8882f11e205043598579206903e6210800f00220134047823b020e1c94000889302de02b4028887b00f604341bc803b1a8e10e45238a45149a0d3c49a898511a2166407283eb07da02f413d82a704fa1ec4437882f11e2050449f84890d6608ac40a85d681cb103c2089321015102f62cc83eb07da09ec153827d115620bc4b28a1512360c343db848900a607040a6408f820e02b4028807b0b2a1aa401d8d1e809b000400880ad00a2041c43d800f00f60134210803b0142023c05e85950d52347a05ec35b066e206402c87310406057c05e83cd06ee0eb413690d4817b02f4072408f8226224c1408177011d03961ad8337103201641e28e21075a3694201823c81b7423c44580bd877a4242050c0d503da491a026c113020e000443d800f009a0a04224808f84420a0401d83a914b10136083807b001e004402880ad112605bc000803b1a8e026c0268a4b011e14a42978dc50776029c4c88de6809b044c449816f00f6043404d808f0776029c6a38439149a2344026408f865e1c94449816f10f601ec0508a4717e238940f6835b011d02861978181126a1644047cc150345022e3998dd681031cc4261874c8053080c1cf40238f8a024a008c1071126003c011816f000201ec01d8011149a23445258a45131626145238d5b192625e439280a70f5e00a41bc81310116108419b80ef011e223c84884c5013e035404084d308da164451881132192085411b409f8b4a3bea047c0ef0786059c84380e701aa18bc40c810521dd022e01d887b021a1ebc21c8e890cea0c4462a83c301520a8405e8411050a36741f587b1041a09c407b82cb0eea14fa014c03b10f6224c03d87af050205dc2808421191a044c06f80a903de1ab472e8d1708220adc1578e7f013a089c1f5878711121c9443d810d0cea0f0c35480bd0caa03bc014883511be14a449440238f5e008c79180a8810714740508ec88047141c08383b100f6072401d843908222672008caeb1c4a10fc098400f820e0044053800f08f6020c0898023025a022c21c8506811700ec283807b039204345758a4b149a37144689055009b0ed40e490571a36121c20a805480470044053808302260ed4007807b039200ec4248841020e02b44c8808b0152026c064804d004614a4297852d049d013615882b320ae335c1aa4023809a204423d807b064600ec42a8841021a01543418022809b11ec03d83230076215442087af01ee22243d987b10cea008e011804c811702b4007847b10a6210408387af011e03dc3d987b10115023e4088011132202b4053808302260ed4007847b00f6072401d88551082041c086808f133a2bac1598a47149627346e2905508b60152047c00f08f60004047821100f600ec3d78431087210844c68ce90cea04fc0c18473029d023e0088991014e020c08983b5001e11ec03d81c900760c6c08380ef008a023c4ce8aeb081e291c7d18374811f11ec218843902ee023c21040838f5e020c2808421006e0c7c054820f04120c448fd828921623382041c00f0022215418d87af010602a418f831d0842027c14040c78792053a04fc0a9015a029c01d926508f601ec6ab8f3d0d4607b4354835b077a206460a83cd0e62057a041c011132202b4007847b00f6029c0e4803b109221544298841020e1ebc10780010106108401b84391a8e47ec526840f19c22344244851d055a0c62041c47b131a1094360867523f602e40bb81010b95003e0078281006e0c742db80a880431404212837106de0394081400f81b6008403b807b001e1a9c35586a301f2004405380ad1322046403b867702260ed41bc85ef039221544208107021a108c07b87b30f62) (ReplayFast.packedGroup 6 0x1c94150810d00723c9c21040398b2a21ec21c88a1148a262c15e84448007003c34a800f00061c3c38686a30cea004408387af00a202b401c83930da2004c2ca847b060a30bc34c830f106620dc17882f502de1c9405b831b073e0e5c082877501be045c05282c6816b00441ed800e800702d40018039815a03542c980510cea2044008800f020e04341ed838b185e1a6c23d910b11020a8421086b9087249340548411063e00e405b82bd0f0a27a44b083ea816f220449a89e50cae195409f877f1f9e10c421c8421066e3f2a001c0b50022003c3d78003002e042c61783db101e02dc41987150d6a184425684de816f0b0440640038022003c1ed847b0d36108421c8c2f054202b41c58595020e220434c80510cea20443d782cd061e05bc0008725016e185438a863301da20dc07780a711421da43ba86bd0d7e044c0018a190f6e14a429685730b8d02de1ed816f059a11ec34c8c2f071619d43d780ff17f2041442e8c05016e1844857824b060903fe34d842108720a84056859500a2204408680ef034e03b445086bd0d7e000c50c87b70a4614b48ff85c7065a0cac4e788df09420212076c0ad00a2291c52289cd126a40ac2e5831b015202e416340df84a608b408b40b7873e08cc17a82e7180a183438a8832816b1a5400740af947e02b204fc383072201a202cc775022501563ba80548023004434d800e80ab090408940398b2a015433f81450072261c4f283f10f0e196a01cc595069e24d439687850f0622fc460401f930e291c02c4011806e108417f8011015a01441408107021a10cc00f80a903de104401c80f70f661ec40bf809f08f606dc8db904314b2291c4b6834f152e07641ae409f82fe10840548411050210cc0568051021a01dc2ca8725078248741f98d6712d2032c11382cf00dd00e600787af0072025e1c5888880fb02a421080ad00a20d641f989690b26317c06a816900970e4c02540398842007c054841103de0a04219803705fe00440568051020e1ebc2ca807d02fe1c9401c83f3126a00544b480b9130e03a4037816903f204fc045c77501161d3c42c885b0e6202da03ec011015a1654210828105fe0144083811300eb1c941e0405987da0fac0a381450f0209ec3b188a10d7a1f12025c13f0799007e69a800e802328fc007c0ef0206004423d810f0076041c07b87d90f621ecc3928077001e01ec3d7804b1442287c5138a291926282c6e288d1210e035400f805902020444051808080b301ec2c087b10f66220408687af014e04b40e4832902661c2433a867b0f2e1aac353888f0ec60ff420787c505b2122200fc10f002211ec03b807b0f5e003c081810701ee1ecc3d8804b1442324c84380d50b4a28a44688a271b8a356c6fe85810ed600ec3ec8725021a0a040bf8d8d0b5610046d481130356132400f807500b202a40f7848d1a26107425a4075821a01ec0d584b7098604ac38584f70e1219ec216401f820603dc3b587af001e004423d81070f661ec4087804b1442356c0bf8da90992043403d82810b5610040d587d90e4a363408980771926421c06a8a271b8a160401d801f098604ac38486ab07f9012e01d810701ee1f643928077110201ec04b8213022601f408d80b50096007e00f862f013e0eac62a820d0ea5007e2d2805901520a0407b807b0ed600ec08380a70392007c6d48a0711a2343c283401f85f6169402c80ff01be01ec05381c901520a0401d80f7020e01dc440810d0992134409a842100ea083462a888f0bd64244214905b11d242b400f407587ea04f49318239138601fc00f909080b30c4410782890bc9012e14085a5060601ec3ec809702261dac01d80771102043425b84c301da132426880af00b2012c0548137159e01d2025c04b014e130c14082fb00ee04341a180ff026a10840e5885f243e1d0c1374135882210cc94684b30a1e066c1fb40df982a07c451d40598b4a037c21b8059193104ae2d28615025a183c06f843700b303a40548059251a1082076c281022601ec2c0876b007604346d48a05140e0f9c6e288d109da13c40968629131e011c06f88d711b202a40f787730cf61e6c383843d0d4e202205ac077020e220439280f70fb201f408d85a500f6025c08985810ed6044405a911f025a12dc26180ed099234646d4411b80f603540f68519010d02d603e807b020e03dc3ec8097022616043b5803b00ee22042d28111024a447c053812d0e62080c87781c901da132426e84af1b5202d42b689ff140a108445689851b8a039421883290e12192c1f6407d80f6041c07b87d9012e044c09d817f0b4a447c03e84c901da1cc4261812481db036408490cf13c2184a03ec07b020e03dc3ec8097022604ec0bf8111009604b42d288390076084c17d85810ed61c9408d807d096e130c27680d9135a217c90f8c390e8603b4134407d827605fc08880a70b4a447c41c803b00ee01ec092885b0e62080c6d280b5095e108403e856d01ca22b4218812b03c202dc34f8164825702e428180a907623abc7a941258b4a1d4c40c820d18aa223c1b685ea8237044405381c90b4a1a8c4f0870908be27cc85a896d1bfa02a427683b1096e046c42f8203219d046e19b86df08221082088c1d11e05043e083810301ee1f643d887b30e4a004423d80771102003c03d810d00a202b42ca86770222)) (q (ReplayFast.packedGroup 6 0x43e1f58205212d02d623e86951e8237b43e0872f04aa104443f831d0c7207bc5168191018a02e4069876905161e9c3eb82db148e25b46ad8359107a120200dc31d01ee041c00191b710f6410c3028a59148e2914526896d141623447f180b50216108420886ad03b2006c72840b5821e169405a410f81ee041c8218a471ab603bc57780d4816b17940c884c50e8a424a007c69508fa003c8058f2705fe04440d7828108f6029c05480d5021e03cc1ff80b482231694315873c816b0d4c05a400fa26e1a5423e817708f6045c2d289bf0c5604447a385e510fa0a7c262800f023a3d0439787c10236031208ec0a9014e0a04083800322ce46dc3028c30801f11f4054840f0822003c210411788fa02a4140831d01ee029c34a81af01aa2bcc079897712f228ac4c28a472086041c7a0872f0f82103c08b842110fe0fac6f48d4682370aec3d58c8f07bd003e34a85a50c561794262829f1c86072c2358e21001d045e1a98695212230646768f7d016504461a98695137e0e4c7a383cc821f0a0423d80a70842062406a410b86a6179c1a9845d05fa1792084c84f10aa196a081c53b05e504060808b9d173e2f445b641018d7200c466991bd10422dd207fc96b0bd503e63068e770c150396355881a81bf10ec1f140c580d231542f3818b111d02fe440877d000604343c683010f1d00e621c887b114200e45228277141646a2057c7eb10c61c941c58695015a165461782a100a219d443d877d0006043405f8935130e28343c691a909fe3c9c2108439007209f435f80ae817f30bc3e88dc3185e108418f81dd015102de03d91b117e211ea05ac889111a0b241e883cd18324a62057c421020e000c3c7827b0f1a043407184fd003610547c28084813f1dd496f409782ae024c3de815e81270dac39a87a480ff216c39a815f081501ce14988050f4d019671380650e4e20ba032ce270ebe1d7411488de80b7476c519801706c60e8c1e8402986fa018c5198028808b04343e28085017e1d8a014c09f06c60df41ca83d080472b1c06e83a4803f0da41e8401382ae02ca007c01309be162c79880168007003c00180ae8023424420340038022000c07b800f0f5e035407786190b26041c09d8aef09a61dac502895d003e11ec8208096803f041c6e181991a6a2aec05440118b72000c07b8011001e041c3d780230d9e00a46d280450492029c3ec805b1032182c309842100ca11ec0b7801f22e61d4c10782050152042418f83cb03ea06dc94440658cca32aa00fc1070e4a000c07b87b10f66003c3d7847b02de201c2b885850e2a22442078ce1003d016e602801d040a46343a940458226041c00780110006008c01486cf0b7203dc3d887af01de01fc655805b012612dc8b980b7016a02a403280e9020a029c02283b50192069c03940658d9e369430984a700c902de2c8859507a102d62dc8cab08f646dc0288107131a06dc06f8420812736943d780a30e99016e07781130d9e36942dc8051185e016c0f590af03f2084460280a9082e206430980a7034e108407480450766032418f898280b71a6436785b922e6016c3058715100e15c203fc003001e008c3678011020e00a46d2807f003a3014332861280ff000c00780230d9e004408380291b4a16e43d78065814646343a640298b7203dc264856d09b614ac077876b08f600a421881b7209100a607b80ef0ed611ec54c8a0507ce05bc06c854900fe1ebc04981130146019405381a71e9e12dc0f5874d0d2e00a2032c0650bd9024e07b80ef0ed611ec54c8beb1492281448989ff19aa21ec2f7805106f2043418380a7034e0cfc1dc81b701520a8c89e84430f8a202404989070189008e0018011001e1ebc03e80b7004602d4257880709be3274051801d095a1d4c131826104b6083440c839d053a042c17c8016816b12bc4ba4023816e000c007801100fa11ec8db80f7020e1ebc07780b5022606dc07280a30046029c20b8065820a054c1cf4023801e0044001807d02de03dc1858771016e11ec8db85ef0b72014408387b10f661bbc0868627076a011403284410886008c5108a47104a38942bb81a5023a0ccc3b940238c4e243c6ad81c30802008a032c0450c4e1dc48248aeb09a21334523806511fa048206fc47b07ae10e406f40e590ba0c6c1978337082e02a421080a71ec610446038996816b01f423d824902de03bc3b5887b0b7222c40728a4705d6225c21086a3066e369440c8c05016a112c00b810b1b3d039605385b912da356c699821501da02a40728421066e0e7c0858203002e02d440c40e581ca141205bc003001e004403e847b236e16e4028810701ee1ec4218826d084206dc05b80ef15d6291c4b68d5b01be1dac699824901ca085405380ed0a0a02a2076c20f0772458206fc47b15d6293446880ef01ee44f4268816f021a044c18580a3024e03e405383b5091605c40df8606816f132403e81b7086211ec07b913d01dd01f64678caa803f02a4210831f087202b443d810d0f1203241d8896d003e01f205ac85d180a0a3c8f582331e92041406f40a5980a0352001c7af1112003c1c58695015a16540288c2f020e02d423d887b0006161c2a486750f5e05bc0008725014a1afc0778f27084210e46d1840f08560b040548837063e3a843b4893513fe261c3ae915d07d613340a48466814b) (ReplayFast.packedGroup 6 0x5cc23d91b7020e05bc02f8a491b9621ec5228a471ab6003c02880ad00b617bc392807b021a05dc140802b00c2019e3b580ee80c738243b186811eb101863928d390a9e36a415f8e270d5d017e05b8d47008a108202dc107000601ec06a8cbb01dd013689b81771be9011684780db0792328201cc595020e1c9421c887b0006043401c8fcf114219fc195832d148a282c05f403f8b2a19fc414401b803601143dd8889007e0e2a022c47b0036041c0578df0807f49343dd8f270e5e09fc44480451bda00fc617404b8f560f7c1628d7a808b412c22a889e807f0b1464787ab1af60f7a01ec4ff010900a62459053090d007626c822b128626aa00dc1b7001e014400e847b01ee02b43e0872f02de1f8401480d50d3624ec96e8421014610e41758a47148a25b44c2801b01520c7c208878907d6029c13882310f560a048b9847100dd006e0b780f708f61f8434d842105d629144c28a47139a10e4007801d25ba028c49d81b70052035439787c1015a014400d820f0b2a086425b91730f4a035c01e8f410cea30bc2e385cf0416069a01ec7c10e5e1eac1388421081e10ac1f58297006e113c01f402981ee1f84077876b0f8202b408680510b26186402f84d3005200f449d92dd0842103c45b8d75014610e417586c3047636f45238a451962324c6ad898500c21c9c2fc876507d61a1416b835e80370e2c00d83691f7d00fe19783b9041e0fea014c72f0f8200a41c5803d00b60da4848401d820e007423d403d8716223a00ec16f003a1a6c07b87db036e003c07784211a8e291c5228a491ab6372c3b5842100060bfc6ac8113007e064c6d4803d042a132418f824901da02a201fc00305fe00dc01eca0b03ea394427c801a803b1a6c07b81b701de035488587db0842351c5238d5b15dd006e1c9838b06b60f42007c49b001e00ec01f8695007a37c400e813b00360a0200ec03f1f2e140423e932f085e061c34a8df1007a0d84444801d0a5500fe00781b7009605ca007c00f0166019c02287c10e5e020404880eb008a1cbc05980810122169423e800f00ce03dc0318077084222143e080a905020d04026862f018a1a741b3803f239a4832062c081001e11f405480b300ee019c07b804500c610844428281009a18bc1a0872f012216943e08f41147a37b406980c5007e100c8e7408188fa003c059806701ee0114031872f0f8203bc03b807b01aa07b42cd8ad3039e276c33a8ccb1e82366425b874d0ea603fc051820501cd018e39787c1021616942f184c3010209ac051858d00c640247a085092121042e07780f700ee01ec05480d503da166c56981cf13ae276c33a8cd5199635146cc84b70e9a1d4c05181f9040a00b407381ef07ca17aa022c0ef001e02cc03380f700ee01ec23e80a90006041c4408501084210443b587250fb234e450f8985141603d412f8e512352040427f84fb04f609dc13e81c70cf60514022817a809b10cc208807b01de1604053812d009902ce24d847b08fa02a4001810710f61404210831f087205bc0008d470e4a181435685f3148e24d409f84f90b22194c1e180b281d703642618081024a028a031c72f0f8201dc62a869d051a018c9408c8f09860f7a05dc0bb01d6047a081c321052904060868003020e1f6407140f98fca0c0c10940f5910a051c92e40f3886a24aa06ec1ab0e161c2433d877301c9034638287010df615fc0d540b589fe13f4042409781361082027c3690166008e04b815d0ff5003e23e8695001e008c1ed8f97050e4cbc444852b07a600f46f680690316061c00ec04f01ce007442e88591bda0cd431c85d501a21d4473181390735013e2f584c30e7e193a011c02300971a546f84023801e1a5402585a5137e18ac35a85e5009e2f1c2f681050946005c06c80d304664854177802321de081c0fb404f809626fc34a862b0b4a179400786b51fea0a7c08187190d9e137c88f87c88097442c007847d08f603dc05480d50096216442e835301ce21f435c850108420c7c208843919a60c5c5228113130a08bc087404b88fa02a423d910b001e1a542808421063e21fc2088439009618e412a8a2d0322179406c80d301ba1cec09c8749158e07dc138828b07d6042c78681008097035407b80ef014e27dc21084390152104443f80d501ee03bc0258a47148a26140b4813f079a1a8c3b587e11aa5012e07b87e105d500c629a9090801f1a54007803d1be200c201ec5a50c561b4407c4031a1e6003c34a888905021f0400dcf97081e1a54444847d003618e465087d3030e0cd200dc077020e220406a859b01520c74077810d035e029c079908f03324a5421988a3025e25dc4be86b7130a25741f683eb1f5a052413e833c801f003c31c811508fa07bc34a801b20163c9c1f78fc305fe30f4086828101de11ec0548107084200c406a8a3d01ba013c53a403188221bbc01886b9148e29145248a4d079e25e44c288d101ea32e48ae83eb090e09340a2816b04fa09dc0de84750fe2133c789855a8037003c31c913708fa07bc34a828102ee11ec054801b0fc6108405a80d50ba628f406e803d152210bc6f682bb04aa1cbc3d38c8f0f561f5c1ef804b0d5902d623e80a9001e05dc23d869503de44dc31c828100361f8c210841110fe0c7407b80ef0e5e02d442e835301ce00c414c86b9148a085418b89850226))) (q (q (ReplayFast.packedGroup 6 0x1084219880d081e01dc49d800b01520c740f780f7001e02b42ca8051020e05fc392893107e614cc50780cb020100d600083dd1be2063c03c800b00ee003c1ed842307d201746f640318b2a220439291ff10ae12dc4b9931d0ea900ae43780208053225410c872f0f82000419b845910be010c0148e23006228ca014c0b1073e367c2e140278fae2f2a011c7c10e5e016c4448c4110060aec0254021920a206c07d83c68027072405d8de3105e21bc40480130af21c2200ec28102fe0c740fa401781aa05e407740158196107419c4011863e1654086813b030224cc4c38a0d139203d401f80e2801b10444408281063a165408680d521e600541f985f10b820382005c00f015a002c69a846880170004006800b032a003c000800d0016005c089842301ee01dc0568d3500f619dc01d8595021a014400181070022220439287d902fa10845108a1f0042273450586a70d56172c3c7878d020209f413d84ff01820212005c00100ee003c0568d3500f619dc2ca8051050216dc21080370866002c03c826701ee1da400e83a902262894110830b12ee25ec637894b0b8e094400fc4b708e10076000800b00f203dc2db872f0f820a04210843300ee221401b800f015a34d403d867700761654028820f043203bc8b984b70b021eac3d285c704e21f5c4e489cf18de317c6e589f107d648e4723400b82fe000403b85b70842221401b8281001e02b469a807b0cee00ec2ca80510006041c392807503ea24cc8ff8931022627c44e484b7141e1bc42e5801d01ee1f6408081291ca21e3c02980c109fe09f4005401d8f96027a00dc9cd11dd004e35380e4801b003c056800100ee035400d8d35007601ec00e800f00a202b406a81ed000201dc03d8677003e044c01d832f0b2a04340088003020e108401080f7071a1e7c3e58d43001a004a010c7250fb2015c0be401fa32602e417b80ee803703540008077001e02b469a803b00f6006c00ec07901ee0914077401b800201dc8798d350b6e10844428037001e01440838725010d0066000800f21b2069a00bc3b9041e074c046916080271e4c18a823503760e041c74011865e000469a800f084a116402486ed19ca00d401081510032315c176855906620e7a000c00f003605cc00e80010026007c00b807b015a114403d80ad0cee11ec43e86a900a2008c0b7887d0d520b94008842080471cbc2ca87bb148e29144e6898b0b8e195425b84f90e9a1dd402040118e5e1eec44b889b0fae10c40118337004e0042011c72f0f861dd4015401f8026006c0b9800f00a244dc00b81ef021a01ec23d80ad050202a43548677199e21f42ca831d1e7a0f3c5eb8a450eae26940f1898b0caa27b424f809d033621e448480fa802f16f400040138002007400d8173001e014400b80130b7a008c014801f2216025a00fc013003d00a61ad824280471cbc3dd80d901260dac3fe87ab07f209fa00bc001003a006c0b9800f00a244dc00b85bd015211ec2108d9d003f1dd496e4017803a00043dd8017000200743dd802321222bec1b1801f005232f4149807f225500a68488409051a00a4447401f8f76008c848801f047a0a341b5871080271eec0118013002f0ef41b4804f14660d8a009c4a9066e424457d840708160d8c22b828d002e01a41be83c90025007e00f83cd00530f2403440018036003c03d80ad08a2041c00e801b001e03f4056847b00f604340b9805100521aa433b8595008a0154054816f00022fc401c8d1f148a292c0388dc50de10156056859500f619dc23d86a9020e21ec028832f02de00043928bf10072347c2398a45084204fc50584250d761e3a022c5950cee11ec354810710f6043489b8177050202242638a47148a292c4e6898b141606c46e285cb13da0af432a86f10002026440f84fd09fe1c943c7886f04e6206a014c10708f621ec00e801b001e02b403d810d02e601440148045084210e402f80a9063e10440b7809b15d602845238a451496019c4b6834f130a371435180ef07d638244aa827d01e1013634081a88053041c23d887b003a1f2c00d8173001e014489b8177050201345238a4512da25e44c28045084200dc01480a903de026c208915d1a5a0d5c1ac813f01d207e405c808a805344dc083847b001e02b40268a4700a2011401b8421003a0a046ad8055149a23444bc8a4502ee006c03d87cb02e600a40c281128053041c43d88110476083c46380010e46216c4cf8029074e407a026c10708f6006c0b98001009901c64c588810b2a195403084ff0206246a030c59518de0182033c35b003a1f2c3ba806710b603643a684c1094a058c1e483d080cf0d6c00e87cb017a1dd4022911f10be1cc41018da5047e05540ad824710620c4c6ec8069077a223a014c28110aa043405380710392296415b8029044e22e44b340619316172c0f289ec80bf427c6a180c6803b006c007847b003a01ec07b80ad0f82222433a805f008a21f435481f301dd017e00e87c1111209fc0c785bd001e017c217401f877a007a02fc2c50dd5016e3e0888904fe063c39787a70f4a0aec60c806880571f043d387a5147245cc10c401d803611ec0b9807b01ee000c08391b710f605bc02d85ef00be291c5228a491ab6282c6e591a91ca200ac1bc8067233e34e42a78be311ee36a40ef8499003900ae00180f70036) (ReplayFast.packedGroup 6 0x4c2008c31f00ee220403d8677021a31bc505803f15ae010421a88e51ca1001e0008077020e2204001800f015a0014004807b0cee06341bc80f70b2a002c054889300a20f5c19b84590022004c4ca89d713e2287c37886fb002a001c184848d090a072403682e1014e09cc012802100ee041c44080030b2a1c94013d27b0f1d0096429878f141a284c4e692fb0569005622c8337015201dc1d083af0762044c1cc80a7210203a4010802f01a9001e003800f00a2000403b800b015202b407b8005001201ec1eb818d0026287c4f886f10cee1bec0088025004e116419b81070006165408683390192029c00a8021820e000c09d817d2102044a00ac72d1102008449981db20b9001e0078051000201dc00580a9015a03dc002800900f60f5c0c68013143e27c437886770df60044012802708b20cdc0838881021a00540038ad71392274c61489730e4a1f64041835c802b041c015872b0029009e429832306420052012c077020e2204001807b0cee071c01f80cb1c1227244e98c2911e619447284015820e000c33b8595021a00e2009c051015a004408380770cee165463790d70b96029c0098309004a0d1400a81971eea1bc200ac32107ae041c03b8677021a01c43538014804b335422c833700ee01446018113210204ec0fa401580ee165463785cb15ae282c1eb81071102000c0868853069601c449286a304e642ac04287d709fe1e32009c0770cee165463785cb0b8e00fc505898b0022116419b83d7020e2204001810d004a075c00986ab03821bc415e865713ea27ec08c813f033a372c468858105d2381c243811307423cca009c72d00ee220400a827104f21034472855e802301dc0838881000619dc2ca810d081e107420d8ce50dda04fc138801113e21bc40098027108a00545068a11142627344af8ad70b96196c01b835111ca089449040159102005201bc88108ea196c30d8790804f01dc08380030b2a04343928021910224c450780158f1e14dc3ca40138b2a0c8c190834908ea172c740810880230f5c03b88811316282c01289ed0e5a1a8c93b878e8013000403b800f015a165400580a900a21a6c406852b07a6108449d840f0fae000c083831f0e4a00443688cab21b201f405381ad0ac60ec4064871d0cea0ce2002c0f7000201dc00780ad0b2a043400580a9050207bc18e80370cee22d4009817f000a108420884330672002477a8977132a27c469e8e7f01e6121437d88090f8a0c2448380630d4a3dba002c01302fe1cbc3e08001001602a403b800f015a1654140831d03de00dc33b80f7116a1bbc039800506720324061800912ee26544f88a1f002a0c2424284310042278445687d70425008645a8077003f19dc00b4015916a000403b800f015a19dc37d86f1001602a42ca831d002a043402485ef00421dcc15b851d10124244483804b01f6089c8304009800201dc00780ad0b2a002c054805118de33542e3801f00dd0016009817f006e002c0f7828101ee010c4bb899513e2287c45a800100ee003c05686770df61bc400580a90836165418e8015021a009c0028009009217bc01e857f0bfa1c2c2378e5c804f22d40008077001e02b433b86fb0de2002c05487c11a8a106c2078595063a0054377810d00962b5c4e9897304ca07e40228219112a14742bf876907d21c2c0c1847915f620940138094809722d40008077001e02b433b86fb0de21f0400580a9063a01240da82df056e123c0424049916a19dc377810d03da0adc06840438002002c05480130f82106c1eb872f0efa01dc00780ad0b2a0a0418e81ef006e19dc00a80f7116a04340288c6f15ae171c2e584b706a205640bf80ef097a12e43b98799019a1de415589590e52089c0f3828300d61b5469c89fd00c9004e000800b015201dc00780ad0b2a0a0418e81ef006e19dc00a80f7116a0434028810700261084208843306723bd4061804112ee26544f88e7f01e6121437d88090f8a0c2448380630d4a03ec0bf8d2c8083104444086770b2a31bc4c2898b01ea0fac13b827d04f61a4c35385be8027000400580a900ee003c056828103de00dc07b805107ae05fc009403d800a22d418e8773096a241406f881b039203ec1118384807311d401580390afe12ec1a689cd0a6100e644087730f3a206c48e87df02961e3430d865a8057041c00188b5021a20bc042877906061f7c2bf8822804b165463785cb0b8e2b5c4c5888100860d340124013820e1c9418e85950cee041c00983390186220400188b5021a24c449a88570072283c4cb89f312e61bc437d806f1fc60a940fe843b007a1e42009c8810b2a0c7433b8015116a043420d80390e561cb402085ef008624344bb899513e21bc437d801300562b5c4e489d312c625cc13280450afe13ec385865b08de02741c440458ee61e6406f881b127a0e1c10e8200808722042ca8c6f13162b5c2e5882f08ea246c0cf40418b2a0c7433b8015116a1bbc08680d503da01043788dbf0d61010633b831d0b2a01044bb89d713e223742bf8f9c808331bc0308ad711cd00e64408595063a19dc00a88b5021a24d44ad885723fe2a6c4f289f318fa25fc37886fb15ae172c01c85ef004231343b984fb033d00e633b85950b961bbc08680d503da05e40268118806f002c000807700f61a6c4068ded00460a04000807b0d36)) (q (ReplayFast.packedGroup 5 0x5fc4bb861900ea34b406a811301d20b4c0b140078002000c1ee8df1031e00140058077001e3b841f480cf1bd9000e002800f015a11a40008077001e02b42ca80f7000e001400580a900a20a1c29583d3003224ec0cc87d70006041c09d831f0e4a009c90e818104ee09f413d8969130e283407a825f0202206c77b841912724982003c005001e02b4234800b000201dc406869b1bda008c140869b084210cc000800f015a002c0f78005015201dc02881070e4a00346558bc310ee3baa002c001001602a403b800f000a204403c83dd1be200d4083818f0502220418e800700760fa46f680cf0e4a023a003c001001602a4002803505020c7403b8079020e22046f8867507ba103c3e5800f015a1654028869b084205fc03a80590061001600780ad0002002c054807700a203dc0028009031a01ec33b80070f8200440098947132a26bc4eb89f1143e006c150801f05620a9c00a83a1075e0ec408980a70052005a00ac309054201ec03b86770df6108400a8411063e22142ca833901e612142468033149e030c21880a712d2008410d8729022624cc1df80290275007e07b800f0002002c0028009000e1f040c6807b0022004c4ca89af13ae27c450f801b054201dc056894701521084028802507420ebc1d88113014e007c014c72f020a02ac22781d121860a5a00fc001001e01dc05680f7000a00240c6807b002627c400f4025861219dc37d801508220c7c2ca833901e6121424680c9018610c4053802104ea07f44918a4e80430c240868085091e036401080d5020a42041cf8113024608540ff8250804316541a38f9c8037014403b80a9015a01ec210801b0efa063407b810d004203342bf8f9d032a0352010c051015a01ec210801b031a005433b80f7021a0094010889d0e1611fc413876925b9009603d86770df60054208831f0b2a043419c80f3019222743e280dd0ad6235402380ef097a1dac27b401b882219dc0e3803f0196051400d4021831a03e407b40138002002c05480050012063403d8007002210842088077110a1f0400780ad0cee16540288c6f19aa262c2e390d7096e029c15c821909f207e432a8a4f0d4607b41d081050156430a008c72f0f82000407b800f015a01dc19b824300221d348b980ef146609140524011800200a401680a2800f000403b800f015a0014004807b0cee063407b800b0152000c083800708420054008801304ee0c24208831f1102043463789851416249456b83eb03fa10d405a8790802b1bc407a8c5f13dd0046000800b0152001c21081070006003c05680050012063407b80510022004e03b807b0cee04343ec80ef0ed6) (ReplayFast.packedGroup 1 0x1e01440008077001602a40028615000601e41ee8df1006a063c0038f271276066434c80ad0502041c2ca801d01de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115876 : (runProg 6 (evenMask 217) (s2115876,get4 s2115876 0) p2115876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h51 h60 h62 h100 h114 h115 h122 h123 h125 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115876 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2841,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z868 u50 50),Z3787,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1466,Z2200⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3122 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z3922,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u32 Z1607 32),Z2340⟩,⟨⟨Z504,Z3420,Z504,Z504⟩,⟨Z1170,Z4007,Z1170,Z1170⟩,(R Z1874 u5 5),Z2456⟩,⟨⟨(R u70 Z667 70),Z3582,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1339,(R Z4105 u100 100),Z1339,Z1339⟩,Z2028,Z2704⟩⟩,⟨⟨⟨Z35,Z2882,Z35,Z35⟩,⟨(R u51 Z907 51),Z3828,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1512,Z2232⟩,⟨⟨(R u1 Z385 1),Z3237,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z3945,Z1057,Z1057⟩,Z1661,Z2377⟩,⟨⟨Z551,Z3454,Z551,Z551⟩,⟨(R u57 Z1225 57),Z4028,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1914 6),(R Z2487 u128 128)⟩,⟨⟨(R u7 Z703 7),Z3627,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1375,(R Z4129 u60 60),Z1375,Z1375⟩,(R u57 Z2081 57),Z2739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2918 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z3880,Z957,Z957⟩,(R u32 Z1543 32),(R Z2271 u100 100)⟩,⟨⟨Z428,Z3322,Z428,Z428⟩,⟨(R u70 Z1097 70),Z3963,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u114 Z1725 114),Z2399⟩,⟨⟨Z583,Z3501,Z583,Z583⟩,⟨Z1263,Z4049,Z1263,Z1263⟩,(R u70 Z1949 70),(R u114 Z2574 114)⟩,⟨⟨(R u32 Z749 32),Z3684,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1410,(R Z4166 u60 60),Z1410,Z1410⟩,Z2130,(R u126 (R u114 Z2784 114) 126)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2956 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z990,Z3904,Z990,Z990⟩,Z1579,Z2304⟩,⟨⟨Z466,Z3376,Z466,Z466⟩,⟨(R u7 Z1130 7),Z3985,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1797 u100 100) u115 115),Z2424⟩,⟨⟨(R Z627 u69 69),Z3539,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1296,Z4072,Z1296,Z1296⟩,(R u71 Z1993 71),(R u51 Z2617 51)⟩,⟨⟨(R u1 Z806 1),Z3733,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1440,Z2158,(R u51 Z2811 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2854 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z880 114),Z3801,(R u114 Z880 114),(R u114 Z880 114)⟩,(R Z1478 u125 125),Z2214⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3930,Z1035,Z1035⟩,(R u32 Z1611 32),(R u126 Z2358 126)⟩,⟨⟨Z516,Z3427,Z516,Z516⟩,⟨(R u32 Z1178 32),Z4013,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1884,Z2460⟩,⟨⟨(R u70 Z674 70),Z3595,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1345,(R Z4112 u100 100),Z1345,Z1345⟩,(R Z2059 u100 100),Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2886,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z916 51),Z3832,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u126 Z1517 126),Z2241⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z3949,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1676 65),Z2385⟩,⟨⟨Z556,Z3467,Z556,Z556⟩,⟨(R u57 Z1232 57),Z4033,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1921 6),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z714 71),Z3644,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1380 32),Z4136,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u121 Z2098 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z163,(R u57 Z2922 57),Z163,Z163⟩,⟨Z964,Z3884,Z964,Z964⟩,Z1547,Z2278⟩,⟨⟨Z437,Z3331,Z437,Z437⟩,⟨(R u70 Z1103 70),Z3971,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2410⟩,⟨⟨Z599,Z3510,Z599,Z599⟩,⟨Z1275,Z4054,Z1275,Z1275⟩,Z1958,(R u114 Z2583 114)⟩,⟨⟨(R u32 Z758 32),Z3707,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1417,Z2139,(R u126 Z2788 126)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 (R u51 Z3013 51) 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z3908,Z1000,Z1000⟩,(R Z1584 u96 96),Z2311⟩,⟨⟨Z474,Z3384,Z474,Z474⟩,⟨(R u71 Z1144 71),(R Z3991 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1804,Z2432⟩,⟨⟨Z633,Z3563,Z633,Z633⟩,⟨Z1307,(R Z4078 u100 100),Z1307,Z1307⟩,(R u71 Z2000 71),Z2647⟩,⟨⟨(R u65 Z821 65),Z3741,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1449,(R Z2167 u122 122),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z889 114),Z3808,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u32 Z1482 32),(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,(R Z3934 u60 60),Z1043,Z1043⟩,(R u1 Z1644 1),(R u126 Z2365 126)⟩,⟨⟨Z525,Z3436,Z525,Z525⟩,⟨Z1196,Z4017,Z1196,Z1196⟩,Z1892,Z2465⟩,⟨⟨Z686,Z3613,Z686,Z686⟩,⟨Z1354,Z4118,Z1354,Z1354⟩,Z2064,Z2723⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2908,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3839,Z929,Z929⟩,Z1534,Z2255⟩,⟨⟨(R u65 Z409 65),(R u32 Z3273 32),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),(R Z3955 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),Z2389⟩,⟨⟨Z563,Z3477,Z563,Z563⟩,⟨(R u121 Z1249 121),Z4038,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1926,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u71 Z723 71),Z3654,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1387 32),Z4143,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u121 Z2106 121),Z2756⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z2926 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z973,Z3896,Z973,Z973⟩,Z1553,Z2291⟩,⟨⟨Z450,Z3339,Z450,Z450⟩,⟨(R u7 Z1116 7),Z3977,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u51 Z1752 51),Z2414⟩,⟨⟨Z609,Z3517,Z609,Z609⟩,⟨Z1286,(R Z4060 u60 60),Z1286,Z1286⟩,(R u7 Z1971 7),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R Z786 u96 96),Z3713,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1424 u96 96),Z2143,(R u126 Z2794 126)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3912,Z1004,Z1004⟩,(R u32 Z1591 32),(R Z2327 u125 125)⟩,⟨⟨Z481,Z3390,Z481,Z481⟩,⟨(R u71 Z1152 71),Z3995,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1822,Z2436⟩,⟨⟨(R u6 Z647 6),Z3569,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1318 u122 122),Z4082,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2005,Z2666⟩,⟨⟨(R u65 Z832 65),Z3759,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1454,Z2177,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z3817,Z900,Z900⟩,Z1487,Z2225⟩,⟨⟨(R u1 Z373 1),Z3233,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z3941,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),(R u126 Z2369 126)⟩,⟨⟨Z533,Z3443,Z533,Z533⟩,⟨(R Z1214 u96 96),Z4022,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R Z1902 u69 69),Z2483⟩,⟨⟨(R u7 Z695 7),Z3617,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1371 u123 123),Z4123,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u57 Z2074 57),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2914 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z950 u115 115),Z3861,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u32 Z1538 32),Z2262⟩,⟨⟨Z421,Z3318,Z421,Z421⟩,⟨(R u70 Z1089 70),Z3959,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1695,Z2394⟩,⟨⟨Z577,Z3489,Z577,Z577⟩,⟨(R u121 Z1257 121),Z4044,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1941 70),(R u114 Z2568 114)⟩,⟨⟨(R u71 Z730 71),Z3661,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1403,(R Z4159 u60 60),Z1403,Z1403⟩,Z2117,(R u114 Z2780 114)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2942 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z3900,Z979,Z979⟩,Z1573,Z2300⟩,⟨⟨Z457,Z3353,Z457,Z457⟩,⟨(R u7 Z1124 7),Z3981,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1768,Z2419⟩,⟨⟨Z618,Z3524,Z618,Z618⟩,⟨Z1292,Z4066,Z1292,Z1292⟩,(R u7 Z1978 7),(R u51 Z2613 51)⟩,⟨⟨(R u1 Z795 1),Z3719,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1429,Z2148,(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3104 u122 122) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1017,Z3918,Z1017,Z1017⟩,(R u32 Z1601 32),Z2331⟩,⟨⟨Z495,Z3412,Z495,Z495⟩,⟨Z1158,Z3999,Z1158,Z1158⟩,Z1852,Z2448⟩,⟨⟨(R u6 Z653 6),Z3575,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1322,Z4089,Z1322,Z1322⟩,Z2019,Z2691⟩,⟨⟨Z845,Z3763,Z845,Z845⟩,Z1459,Z2194,Z2834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2846,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z870 u50 50),Z3789,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1471,Z2201⟩,⟨⟨Z315,(R u57 Z3123 57),Z315,Z315⟩,⟨(R Z1028 u5 5),Z3923,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u32 Z1608 32),Z2342⟩,⟨⟨Z507,Z3422,Z507,Z507⟩,⟨(R u32 Z1172 32),Z4008,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1875 u5 5),Z2457⟩,⟨⟨(R u70 Z668 70),Z3589,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1342,(R Z4108 u100 100),Z1342,Z1342⟩,Z2034,Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2883,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z909,Z3829,Z909,Z909⟩,Z1513,Z2234⟩,⟨⟨Z391,Z3257,Z391,Z391⟩,⟨(R u6 Z1060 6),Z3946,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z552,Z3458,Z552,Z552⟩,⟨(R u57 Z1226 57),(R Z4029 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2488⟩,⟨⟨(R u7 Z704 7),Z3632,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u32 Z1376 32),Z4131,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u57 Z2083 57),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2919 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z3881,Z958,Z958⟩,(R u32 Z1544 32),(R Z2274 u100 100)⟩,⟨⟨Z431,Z3323,Z431,Z431⟩,⟨(R u70 Z1099 70),Z3964,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u114 Z1727 114),Z2401⟩,⟨⟨Z586,Z3506,Z586,Z586⟩,⟨Z1269,(R Z4051 u100 100),Z1269,Z1269⟩,(R u70 Z1950 70),(R u114 Z2577 114)⟩,⟨⟨(R u32 Z751 32),Z3686,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1411,Z2135,(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 (R u51 Z3010 51) 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3905,Z992,Z992⟩,(R Z1581 u96 96),Z2306⟩,⟨⟨Z468,Z3378,Z468,Z468⟩,⟨Z1132,Z3986,Z1132,Z1132⟩,Z1800,Z2425⟩,⟨⟨(R Z628 u69 69),Z3543,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1300,Z4073,Z1300,Z1300⟩,(R u71 Z1994 71),(R u51 Z2618 51)⟩,⟨⟨(R u1 Z808 1),Z3735,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1442,Z2161,(R u51 Z2812 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2855 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3803,Z882,Z882⟩,(R Z1479 u125 125),(R Z2217 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3931,Z1037,Z1037⟩,(R u32 Z1612 32),Z2359⟩,⟨⟨Z519,Z3432,Z519,Z519⟩,⟨(R u32 Z1181 32),Z4014,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1886,Z2461⟩,⟨⟨(R u70 Z676 70),Z3596,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1346,Z4113,Z1346,Z1346⟩,(R Z2060 u100 100),Z2716⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2888,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3833,Z919,Z919⟩,(R u126 Z1525 126),Z2250⟩,⟨⟨(R u65 Z403 65),(R (R Z3262 u123 123) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),Z3950,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨Z557,Z3469,Z557,Z557⟩,⟨(R u57 Z1234 57),Z4034,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1381 32),(R Z4137 u60 60),(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u121 Z2100 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u57 Z2923 57),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z967,Z3885,Z967,Z967⟩,Z1549,Z2280⟩,⟨⟨Z440,Z3333,Z440,Z440⟩,⟨Z1105,Z3972,Z1105,Z1105⟩,Z1748,Z2411⟩,⟨⟨(R Z601 u5 5),Z3512,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z4055,Z1277,Z1277⟩,(R u7 Z1962 7),(R u114 Z2586 114)⟩,⟨⟨Z761,Z3708,Z761,Z761⟩,Z1421,Z2140,(R u126 (R u114 Z2790 114) 126)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 (R u51 Z3014 51) 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3909,Z1001,Z1001⟩,(R Z1585 u96 96),(R Z2323 u125 125)⟩,⟨⟨Z477,Z3385,Z477,Z477⟩,⟨(R u71 Z1146 71),(R Z3992 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1808,Z2433⟩,⟨⟨(R u6 Z635 6),Z3564,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,Z4079,Z1309,Z1309⟩,(R u71 Z2002 71),(R u51 Z2653 51)⟩,⟨⟨(R u65 Z824 65),Z3756,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1450,(R Z2168 u122 122),(R u51 Z2817 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2871,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3809,Z892,Z892⟩,(R u32 Z1483 32),(R Z2222 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3211,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3937,Z1045,Z1045⟩,(R u1 Z1647 1),Z2366⟩,⟨⟨Z526,Z3437,Z526,Z526⟩,⟨Z1202,Z4018,Z1202,Z1202⟩,Z1895,Z2468⟩,⟨⟨(R u7 Z688 7),Z3614,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1356,Z4119,Z1356,Z1356⟩,(R u57 Z2067 57),Z2724⟩⟩,⟨⟨⟨Z88,(R Z2909 u128 128),Z88,Z88⟩,⟨Z935,Z3840,Z935,Z935⟩,(R u32 Z1535 32),Z2256⟩,⟨⟨(R u65 Z411 65),(R u32 Z3274 32),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),(R Z3956 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),Z2390⟩,⟨⟨Z568,Z3479,Z568,Z568⟩,⟨(R u121 Z1251 121),Z4039,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1935 70),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u71 Z726 71),Z3656,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1389,(R Z4144 u60 60),Z1389,Z1389⟩,(R u121 Z2107 121),Z2757⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2927 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z975,Z3897,Z975,Z975⟩,Z1560,Z2294⟩,⟨⟨Z451,Z3341,Z451,Z451⟩,⟨(R u7 Z1118 7),Z3978,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u51 Z1754 51),Z2415⟩,⟨⟨Z612,Z3519,Z612,Z612⟩,⟨Z1287,Z4062,Z1287,Z1287⟩,(R u7 Z1974 7),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R Z789 u96 96),Z3715,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1426 u96 96),Z2144,(R u126 (R u114 Z2796 114) 126)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1008,(R Z3915 u100 100),Z1008,Z1008⟩,(R u32 Z1595 32),(R Z2328 u125 125)⟩,⟨⟨Z484,Z3405,Z484,Z484⟩,⟨(R u71 Z1153 71),Z3996,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1823,Z2439⟩,⟨⟨(R u6 Z648 6),Z3570,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1319 u122 122),Z4085,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2011,(R u114 Z2684 114)⟩,⟨⟨(R u65 Z835 65),Z3760,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1455,Z2183,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z902 51),Z3823,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u32 Z1492 32),Z2227⟩,⟨⟨(R u1 Z377 1),Z3234,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z3942,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),(R u126 Z2371 126)⟩,⟨⟨Z534,Z3445,Z534,Z534⟩,⟨Z1216,Z4023,Z1216,Z1216⟩,(R Z1904 u69 69),(R Z2484 u128 128)⟩,⟨⟨(R u7 Z697 7),Z3618,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1372 u123 123),Z4124,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u57 Z2076 57),Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2915 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3866,Z951,Z951⟩,(R u32 Z1539 32),Z2265⟩,⟨⟨Z424,Z3319,Z424,Z424⟩,⟨(R u70 Z1091 70),Z3960,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1698,Z2395⟩,⟨⟨Z578,Z3491,Z578,Z578⟩,⟨(R u121 Z1258 121),(R Z4045 u60 60),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1944 70),(R u114 Z2570 114)⟩,⟨⟨(R u71 Z732 71),Z3665,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1404,Z4161,Z1404,Z1404⟩,Z2122,(R u126 Z2781 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2943 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z3901,Z981,Z981⟩,Z1575,Z2301⟩,⟨⟨Z459,Z3372,Z459,Z459⟩,⟨(R u7 Z1126 7),Z3982,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1783,Z2420⟩,⟨⟨Z619,Z3528,Z619,Z619⟩,⟨Z1293,Z4067,Z1293,Z1293⟩,Z1979,(R u51 Z2614 51)⟩,⟨⟨(R u1 Z798 1),Z3721,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1430,Z2150,Z2808⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3116 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z3919,Z1019,Z1019⟩,(R u32 Z1602 32),Z2333⟩,⟨⟨Z496,Z3415,Z496,Z496⟩,⟨Z1163,Z4000,Z1163,Z1163⟩,Z1860,Z2449⟩,⟨⟨Z656,Z3577,Z656,Z656⟩,⟨Z1325,(R Z4102 u100 100),Z1325,Z1325⟩,Z2022,(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z847,Z3764,Z847,Z847⟩,Z1460,Z2195,Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2847,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z875 114),Z3791,(R u114 Z875 114),(R u114 Z875 114)⟩,(R Z1476 u125 125),Z2203⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3124 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z3924,Z1032,Z1032⟩,(R u32 Z1609 32),Z2356⟩,⟨⟨Z510,Z3424,Z510,Z510⟩,⟨(R u32 Z1174 32),(R Z4009 u60 60),(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1880,Z2458⟩,⟨⟨(R u70 Z670 70),Z3591,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1343,(R Z4109 u100 100),Z1343,Z1343⟩,Z2039,Z2707⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2884,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z911 51),Z3830,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u126 Z1514 126),Z2236⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3947,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨Z553,Z3462,Z553,Z553⟩,⟨(R u57 Z1229 57),Z4031,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1918 6),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z706 7),Z3633,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1377,Z4132,Z1377,Z1377⟩,(R u121 Z2093 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z161,(R u57 Z2920 57),Z161,Z161⟩,⟨Z959,Z3882,Z959,Z959⟩,Z1545,(R Z2275 u100 100)⟩,⟨⟨Z433,Z3327,Z433,Z433⟩,⟨(R u70 Z1100 70),Z3969,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u114 Z1736 114),Z2404⟩,⟨⟨Z590,Z3508,Z590,Z590⟩,⟨Z1272,Z4052,Z1272,Z1272⟩,(R u70 Z1951 70),(R u114 Z2579 114)⟩,⟨⟨Z752,Z3689,Z752,Z752⟩,Z1415,Z2136,(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3011 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3906,Z998,Z998⟩,(R Z1582 u96 96),Z2307⟩,⟨⟨Z469,Z3380,Z469,Z469⟩,⟨(R u71 Z1139 71),Z3987,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1802,Z2427⟩,⟨⟨(R Z630 u69 69),Z3545,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1301,(R Z4074 u60 60),Z1301,Z1301⟩,(R u71 Z1997 71),(R u51 Z2619 51)⟩,⟨⟨(R u1 Z811 1),Z3737,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1444,(R Z2164 u122 122),(R u51 Z2813 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2857 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z884 114),Z3805,(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1480 u125 125),(R Z2219 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z3932,Z1039,Z1039⟩,(R u32 Z1613 32),(R u126 Z2361 126)⟩,⟨⟨Z521,Z3433,Z521,Z521⟩,⟨Z1186,Z4015,Z1186,Z1186⟩,Z1889,Z2462⟩,⟨⟨(R u70 Z677 70),Z3602,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1347,Z4114,Z1347,Z1347⟩,(R Z2062 u100 100),Z2721⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2906 u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3835,Z925,Z925⟩,(R u126 Z1526 126),Z2252⟩,⟨⟨(R u65 Z405 65),(R (R Z3263 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3951,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1681 65),Z2387⟩,⟨⟨Z559,Z3470,Z559,Z559⟩,⟨(R u57 Z1235 57),(R Z4036 u100 100),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z720 71),Z3652,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1383,Z4139,Z1383,Z1383⟩,(R u121 Z2102 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u57 Z2924 57),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z970,Z3886,Z970,Z970⟩,Z1550,Z2285⟩,⟨⟨Z442,Z3335,Z442,Z442⟩,⟨Z1110,(R Z3973 u60 60),Z1110,Z1110⟩,(R u51 Z1749 51),Z2412⟩,⟨⟨(R Z602 u5 5),Z3514,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1280,Z4058,Z1280,Z1280⟩,(R u7 Z1965 7),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z772,Z3710,Z772,Z772⟩,(R Z1422 u96 96),Z2141,(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3015 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z3910,Z1002,Z1002⟩,(R u32 Z1589 32),(R Z2325 u125 125)⟩,⟨⟨Z478,Z3386,Z478,Z478⟩,⟨(R u71 Z1148 71),Z3993,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1820,Z2434⟩,⟨⟨(R u6 Z638 6),Z3566,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z4080,Z1312,Z1312⟩,(R u71 Z2003 71),(R u51 Z2654 51)⟩,⟨⟨(R u65 Z826 65),Z3757,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1451,(R Z2169 u122 122),(R u51 Z2818 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2872,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3810,Z898,Z898⟩,(R u32 Z1484 32),Z2223⟩,⟨⟨Z368,Z3231,Z368,Z368⟩,⟨Z1048,Z3938,Z1048,Z1048⟩,(R u1 Z1649 1),(R u126 Z2367 126)⟩,⟨⟨Z527,Z3439,Z527,Z527⟩,⟨(R Z1210 u96 96),(R Z4020 u100 100),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1900 u69 69),Z2472⟩,⟨⟨(R u7 Z691 7),Z3615,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1360,(R Z4120 u60 60),Z1360,Z1360⟩,(R u57 Z2070 57),Z2725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2910 u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z947 u115 115),Z3841,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u32 Z1536 32),Z2259⟩,⟨⟨(R u65 Z412 65),(R u32 Z3284 32),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1079,Z3957,Z1079,Z1079⟩,Z1687,Z2392⟩,⟨⟨Z574,Z3486,Z574,Z574⟩,⟨(R u121 Z1252 121),Z4040,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z727 71),Z3658,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u32 Z1392 32),Z4146,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u121 Z2109 121),(R (R Z2778 u50 50) u62 62)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2928 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z976,Z3898,Z976,Z976⟩,Z1571,Z2297⟩,⟨⟨Z453,Z3351,Z453,Z453⟩,⟨(R u7 Z1120 7),Z3979,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u51 Z1760 51),Z2416⟩,⟨⟨Z613,Z3521,Z613,Z613⟩,⟨Z1290,Z4063,Z1290,Z1290⟩,(R u7 Z1976 7),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z791 u96 96),Z3716,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1427 u96 96),Z2145,(R u126 (R u114 Z2797 114) 126)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1009,(R Z3916 u100 100),Z1009,Z1009⟩,(R u32 Z1597 32),Z2329⟩,⟨⟨Z490,Z3408,Z490,Z490⟩,⟨(R u71 Z1155 71),Z3997,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1824,Z2441⟩,⟨⟨(R u6 Z650 6),Z3572,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1320 u122 122),Z4086,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2016,(R u114 Z2686 114)⟩,⟨⟨(R u65 Z837 65),Z3761,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1456,Z2191,(R u51 Z2823 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z3826,Z903,Z903⟩,(R u32 Z1493 32),Z2228⟩,⟨⟨(R u1 Z379 1),Z3235,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z3943,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1656 1),(R u126 Z2372 126)⟩,⟨⟨Z537,Z3446,Z537,Z537⟩,⟨(R u57 Z1220 57),Z4024,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1905,(R Z2485 u128 128)⟩,⟨⟨(R u7 Z700 7),Z3619,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1373 u123 123),Z4127,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2078 57),Z2733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2916 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3868,Z952,Z952⟩,(R u32 Z1540 32),Z2268⟩,⟨⟨Z425,Z3320,Z425,Z425⟩,⟨(R u70 Z1093 70),Z3961,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1704,Z2396⟩,⟨⟨Z579,Z3495,Z579,Z579⟩,⟨(R u121 Z1260 121),Z4047,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),(R u114 Z2571 114)⟩,⟨⟨Z739,Z3666,Z739,Z739⟩,⟨Z1405,(R Z4162 u60 60),Z1405,Z1405⟩,Z2124,Z2782⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2944 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3902,Z986,Z986⟩,Z1576,Z2302⟩,⟨⟨Z460,Z3373,Z460,Z460⟩,⟨(R u7 Z1127 7),Z3983,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1794 u100 100),Z2421⟩,⟨⟨Z622,Z3530,Z622,Z622⟩,⟨Z1294,Z4068,Z1294,Z1294⟩,(R u71 Z1988 71),(R u51 Z2615 51)⟩,⟨⟨(R u1 Z800 1),Z3722,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1431,Z2154,Z2809⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3117 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z3920,Z1022,Z1022⟩,(R u32 Z1603 32),Z2334⟩,⟨⟨Z500,Z3417,Z500,Z500⟩,⟨Z1164,Z4005,Z1164,Z1164⟩,Z1866,Z2450⟩,⟨⟨(R u70 Z661 70),Z3578,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1330,(R Z4103 u100 100),Z1330,Z1330⟩,Z2023,Z2700⟩,⟨⟨Z850,Z3784,Z850,Z850⟩,Z1462,Z2196,Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2853 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z878 114),Z3792,(R u114 Z878 114),(R u114 Z878 114)⟩,(R Z1477 u125 125),Z2209⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u126 Z3204 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z3929,Z1034,Z1034⟩,(R u32 Z1610 32),Z2357⟩,⟨⟨Z512,Z3425,Z512,Z512⟩,⟨Z1176,(R Z4010 u60 60),Z1176,Z1176⟩,Z1881,Z2459⟩,⟨⟨(R u70 Z673 70),Z3593,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1344,(R (R Z4110 u60 60) u100 100),Z1344,Z1344⟩,Z2045,Z2710⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2885,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 Z913 51),Z3831,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u126 Z1516 126),Z2238⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3948,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1675 65),Z2384⟩,⟨⟨Z554,Z3463,Z554,Z554⟩,⟨(R u57 Z1231 57),Z4032,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1920 6),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z709,Z3641,Z709,Z709⟩,⟨Z1378,Z4135,Z1378,Z1378⟩,(R u121 Z2096 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z162,(R u57 Z2921 57),Z162,Z162⟩,⟨Z963,Z3883,Z963,Z963⟩,Z1546,Z2276⟩,⟨⟨Z434,Z3328,Z434,Z434⟩,⟨(R u70 Z1102 70),Z3970,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1741 u100 100),Z2409⟩,⟨⟨Z596,Z3509,Z596,Z596⟩,⟨Z1274,Z4053,Z1274,Z1274⟩,Z1952,(R u114 Z2580 114)⟩,⟨⟨(R u32 Z755 32),Z3690,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1416,Z2138,(R u126 Z2787 126)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3012 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3907,Z999,Z999⟩,(R Z1583 u96 96),Z2309⟩,⟨⟨Z472,Z3382,Z472,Z472⟩,⟨(R u71 Z1142 71),Z3988,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,Z2430⟩,⟨⟨(R Z631 u69 69),Z3546,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1306,Z4076,Z1306,Z1306⟩,(R u71 Z1999 71),(R u51 Z2620 51)⟩,⟨⟨Z814,Z3739,Z814,Z814⟩,Z1445,(R Z2166 u122 122),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2858 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z886 114),Z3806,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1481,(R Z2220 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,(R Z3933 u60 60),Z1041,Z1041⟩,Z1640,(R u126 Z2363 126)⟩,⟨⟨Z522,Z3434,Z522,Z522⟩,⟨Z1193,Z4016,Z1193,Z1193⟩,Z1890,Z2463⟩,⟨⟨(R u70 Z679 70),Z3611,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1349,Z4115,Z1349,Z1349⟩,(R Z2063 u100 100),Z2722⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2907 u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3837,Z926,Z926⟩,(R Z1528 u96 96),Z2253⟩,⟨⟨(R u65 Z408 65),Z3272,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z3952,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2388⟩,⟨⟨Z562,Z3472,Z562,Z562⟩,⟨(R u121 Z1246 121),Z4037,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1925 6),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u71 Z721 71),Z3653,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1386 32),Z4142,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u121 Z2104 121),Z2753⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2925 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,Z3895,Z972,Z972⟩,Z1552,Z2289⟩,⟨⟨Z443,Z3337,Z443,Z443⟩,⟨(R u7 Z1113 7),(R Z3974 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1751,Z2413⟩,⟨⟨(R Z606 u5 5),Z3515,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1283,Z4059,Z1283,Z1283⟩,(R u7 Z1967 7),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z778,Z3712,Z778,Z778⟩,(R Z1423 u96 96),Z2142,(R u126 Z2793 126)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3098,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3911,Z1003,Z1003⟩,(R u32 Z1590 32),(R Z2326 u125 125)⟩,⟨⟨Z480,Z3388,Z480,Z480⟩,⟨(R u71 Z1150 71),Z3994,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1821,Z2435⟩,⟨⟨(R u6 Z644 6),Z3568,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1317 u122 122),Z4081,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2004 71),(R u51 Z2657 51)⟩,⟨⟨(R u65 Z830 65),Z3758,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1453,Z2170,(R u51 Z2819 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z3816,Z899,Z899⟩,Z1486,Z2224⟩,⟨⟨(R u1 Z370 1),Z3232,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3940,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2368⟩,⟨⟨Z528,Z3441,Z528,Z528⟩,⟨(R Z1213 u96 96),Z4021,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z1901 u69 69),(R Z2482 u128 128)⟩,⟨⟨(R u7 Z694 7),Z3616,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1370 u123 123),Z4122,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u57 Z2072 57),Z2726⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2911 u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z949 u115 115),Z3854,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u32 Z1537 32),Z2261⟩,⟨⟨Z417,Z3317,Z417,Z417⟩,⟨(R u70 Z1086 70),Z3958,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2393⟩,⟨⟨Z575,Z3488,Z575,Z575⟩,⟨(R u121 Z1255 121),Z4043,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1940 70),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z729 71),Z3660,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1399 u60 60),Z4158,(R Z1399 u60 60),(R Z1399 u60 60)⟩,Z2112,(R (R Z2779 u50 50) u62 62)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2929 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z977,Z3899,Z977,Z977⟩,Z1572,Z2299⟩,⟨⟨Z454,Z3352,Z454,Z454⟩,⟨(R u7 Z1122 7),Z3980,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u51 Z1763 51),Z2418⟩,⟨⟨Z616,Z3522,Z616,Z616⟩,⟨Z1291,(R Z4065 u100 100),Z1291,Z1291⟩,(R u7 Z1977 7),(R u51 Z2607 51)⟩,⟨⟨Z792,Z3718,Z792,Z792⟩,Z1428,Z2147,Z2806⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3102 u122 122) u123 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3917,Z1013,Z1013⟩,(R u32 Z1600 32),Z2330⟩,⟨⟨Z493,Z3410,Z493,Z493⟩,⟨(R u71 Z1156 71),Z3998,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1825,Z2444⟩,⟨⟨(R u6 Z651 6),Z3574,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1321 u122 122),(R Z4087 u60 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2017,(R u114 Z2688 114)⟩,⟨⟨Z840,Z3762,Z840,Z840⟩,Z1457,Z2193,(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z905 51),Z3827,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1506 u62 62),Z2230⟩,⟨⟨(R u1 Z382 1),Z3236,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),Z3944,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1659 1),(R u126 Z2374 126)⟩,⟨⟨Z550,Z3452,Z550,Z550⟩,⟨(R u57 Z1223 57),Z4027,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),(R Z2486 u128 128)⟩,⟨⟨(R u7 Z701 7),Z3620,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1374 u123 123),Z4128,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2080 57),Z2738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2917 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,Z3875,Z954,Z954⟩,(R u32 Z1541 32),(R Z2270 u100 100)⟩,⟨⟨Z427,Z3321,Z427,Z427⟩,⟨(R u70 Z1095 70),Z3962,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1716 u50 50),Z2398⟩,⟨⟨Z580,Z3500,Z580,Z580⟩,⟨(R u121 Z1261 121),Z4048,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1947 70),(R u114 Z2573 114)⟩,⟨⟨(R u32 Z745 32),Z3674,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1409,Z4164,Z1409,Z1409⟩,Z2126,Z2783⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z3903,Z988,Z988⟩,Z1578,Z2303⟩,⟨⟨Z463,Z3375,Z463,Z463⟩,⟨(R u7 Z1129 7),Z3984,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1795 u100 100) u115 115),Z2422⟩,⟨⟨Z625,Z3534,Z625,Z625⟩,⟨Z1295,Z4069,Z1295,Z1295⟩,(R u71 Z1991 71),(R u51 Z2616 51)⟩,⟨⟨(R u1 Z804 1),Z3724,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1436,Z2156,Z2810⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3118 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z3921,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u32 Z1604 32),Z2336⟩,⟨⟨Z503,Z3418,Z503,Z503⟩,⟨(R u32 Z1168 32),Z4006,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1869,Z2453⟩,⟨⟨(R u70 Z664 70),Z3579,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1336,(R Z4104 u100 100),Z1336,Z1336⟩,Z2025,Z2703⟩,⟨⟨Z856,Z3786,Z856,Z856⟩,Z1465,Z2197,Z2840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115876 ok2115876)
