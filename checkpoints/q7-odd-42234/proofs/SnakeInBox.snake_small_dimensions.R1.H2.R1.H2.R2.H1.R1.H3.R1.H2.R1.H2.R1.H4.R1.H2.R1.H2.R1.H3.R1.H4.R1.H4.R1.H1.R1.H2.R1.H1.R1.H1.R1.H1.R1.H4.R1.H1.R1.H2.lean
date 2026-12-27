import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130307900350669) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 3342703) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 122610110881943)) (node (node (lf 1433745) (lf 2039929) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 17046683653) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235326147) (lf 12839492372788570325020)) (node (node (lf 30238650327059) (lf 3326221) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959857203) (lf 17046839422) (lf 3959857203) (lf 3959857203)) (lf 110514274869385) (lf 6913024067)) (node (node (lf 10805813397) (lf 3522875) (lf 10805813397) (lf 10805813397)) (node (lf 3825655861) (lf 125357748158536) (lf 3825655861) (lf 3825655861)) (lf 16040714443) (lf 57731273269289))) (node (node (node (lf 73733) (lf 69826438324303) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 3219847) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022429913260) (lf 136903762043081)) (node (node (lf 1450129) (lf 8255266875) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 13422878792) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 139103053717661)) (node (node (lf 7896026202252887867526) (lf 3473689) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824083) (lf 100066832859176) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 59930430971973)) (node (node (lf 10805829783) (lf 3244363) (lf 10805829783) (lf 10805829783)) (node (lf 3825541145) (lf 126458199326806) (lf 3825541145) (lf 3825541145)) (lf 6107603027) (lf 15638241481))) (node (node (node (lf 1630343) (lf 131407411994799) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 139269) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309487) (lf 52233044189211)) (node (node (lf 14161240211) (lf 17114710238) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 16912539772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56629748359235) (lf 17114587351)) (node (node (lf 88520954912905) (lf 3162407) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 1062977070778040484)) (node (node (lf 10805813401) (lf 3490135) (lf 10805813401) (lf 10805813401)) (node (lf 1116994424628740248) (lf 128658296356966) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14698569875) (lf 61030076801067))) (node (node (node (lf 1286289) (lf 130857723297968) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 14227767301) (lf 101716168335525) (lf 101716168335525)) (lf 516129) (lf 122610245066955)) (node (node (lf 117108525670547) (lf 3326211) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 14228267092) (lf 12819226795) (lf 12819226795)) (lf 7896134315035445444742) (lf 14967054497)) (node (node (lf 120407194837147) (lf 3375413) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 136351656640566) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1695823) (lf 131407277777095)) (node (node (lf 15235080355) (lf 3457381) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 990910679573217428) (lf 1071985919098699946)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980484325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 3424627) (lf 125905692598437) (lf 125905692598437)) (lf 8389107765) (lf 999917878962176198)) (node (node (lf 1695879) (lf 16712007864) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 1187975) (lf 129204227498147) (lf 129204227498147)) (lf 14161633475) (lf 14832853149)) (node (node (lf 84023517438318590189256710) (lf 3260687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 102264782405656) (lf 3691405347) (lf 3691405347)) (lf 119310502125705) (lf 106993846205060452603936802)) (node (node (lf 14832345237) (lf 3440961) (lf 14832345237) (lf 14832345237)) (node (lf 3825655849) (lf 138551887888456) (lf 3825655849) (lf 3825655849)) (lf 8781650092566125297862) (lf 66527500509225))) (node (node (node (lf 1122437) (lf 13503584176538449985582) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 3441021) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1564735) (lf 16711885013)) (node (node (lf 1812111379) (lf 8389500989) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 14362402902) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 69825364451415)) (node (node (lf 31338296188951) (lf 3244315) (lf 31338296188951) (lf 31338296188951)) (node (lf 33538661834789) (lf 117659019165736) (lf 33538661834789) (lf 33538661834789)) (lf 120410416455883) (lf 13134568226422340206660)) (node (node (lf 12819095707) (lf 3211601) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974313) (lf 139652339056726) (lf 101717107974313) (lf 101717107974313)) (lf 5839151171) (lf 128108474212521))) (node (node (node (lf 110512261243017) (lf 140203773452463) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 10200743941) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866527) (lf 52232909840411)) (node (node (lf 46730922074131) (lf 8523849849) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 10201735192) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 122610245099727)) (node (node (lf 6789122479188201341064) (lf 3375401) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163571348) (lf 128654940913716) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497029) (lf 1892455)) (node (node (lf 2885984291) (lf 3440987) (lf 2885984291) (lf 2885984291)) (node (lf 33539064422427) (lf 136355146301546) (lf 33539064422427) (lf 33539064422427)) (lf 51132995510293) (lf 109411845445267746617638954))) (node (node (node (lf 1417349) (lf 129757943038128) (lf 1417349) (lf 1417349)) (node (lf 101716705222793) (lf 14630469637) (lf 101716705222793) (lf 101716705222793)) (lf 401441) (lf 999920078253801626)) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 14630920282) (lf 16040583343) (lf 16040583343)) (lf 8486466157489704943750) (lf 14564335777)) (node (node (lf 120409073868947) (lf 3506485) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957911) (lf 116560715481146) (lf 101717107957911) (lf 101717107957911)) (lf 5302214727) (lf 131407143526567)) (node (node (lf 55528088969251) (lf 3408231) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221098) (lf 1761367) (lf 59930565189677)))) (node (node (node (node (lf 1204359) (lf 16980484269) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 3252619) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665325) (lf 999917328870719638)) (node (node (lf 927837191354318982) (lf 8523849851) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 11275395112) (lf 129205167055019) (lf 129205167055019)) (lf 46734143692867) (lf 139103053766861)) (node (node (lf 100615985504407) (lf 3178773) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 119856968712216) (lf 12282405043) (lf 12282405043)) (lf 128107668971721) (lf 15369789603)) (node (node (lf 2214846487) (lf 3490115) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136297) (lf 125358553464916) (lf 66524279136297) (lf 66524279136297)) (lf 14027448521) (lf 128108608659625))) (node (node (node (lf 1105927) (lf 16040943823) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 3383707) (lf 96218610196643) (lf 96218610196643)) (lf 4228309039) (lf 136903762026649)) (node (node (lf 82814444134824463330082835) (lf 16980476092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 15301927012) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 10330428896601853558792) (lf 3178785) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464596172608782356) (lf 128654135607336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314800843) (lf 13134568226422339960868)) (node (node (lf 14966841503) (lf 3424597) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297257) (lf 136354072559706) (lf 136901614297257) (lf 136901614297257)) (lf 14430150867) (lf 136904835670185))) (node (node (node (lf 237585) (lf 16040960177) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 12080021509) (lf 22542605918217) (lf 22542605918217)) (lf 1144019321196298414) (lf 104576584825608357357961242)) (node (node (lf 46731190542357) (lf 3162371) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 12080783412) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 140202699612319)) (node (node (lf 7969822190145161560200) (lf 3522857) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 61029808136231)) (node (node (lf 3422904355) (lf 3342685) (lf 3422904355) (lf 3422904355)) (node (lf 94905178124558541550665770) (lf 139654620758136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12544200348022960848916) (lf 130307900137643))) (node (node (node (lf 1679533) (lf 811091) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 15435874309) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 51133398294605)) (node (node (lf 7822230218758660702340) (lf 3178761) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288703017) (lf 15436226662) (lf 3288703017) (lf 3288703017)) (lf 12101424440460528091144) (lf 122060287901856)) (node (node (lf 1946378261) (lf 3424567) (lf 1946378261) (lf 1946378261)) (node (lf 105015642841239) (lf 126456320278586) (lf 105015642841239) (lf 105015642841239)) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 55528357437477) (lf 3539303) (lf 55528357437477) (lf 55528357437477)) (lf 855786745484361882) (lf 1540282755446358086) (lf 68726792429613)))) (node (node (node (node (lf 1597587) (lf 1957999) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 3473785) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 119311441764505)) (node (node (lf 401425) (lf 8523833451) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 12214919222) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412161093) (lf 14832803997)) (node (node (lf 118209782145171) (lf 3227927) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 136349643374616) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443769480) (lf 15772442819)) (node (node (lf 4228112407) (lf 3408201) (lf 4228112407) (lf 4228112407)) (node (lf 8120639541) (lf 138552693194836) (lf 8120639541) (lf 8120639541)) (lf 1712333) (lf 136904835915977))) (node (node (node (lf 581639) (lf 16040911023) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 57349) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148527) (lf 136903761928345)) (node (node (lf 10403111059) (lf 2089087) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 15704580202) (lf 15906250925) (lf 15906250925)) (lf 8412670172895966150788) (lf 14967070927)) (node (node (lf 101715094462613) (lf 3195173) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740197) (lf 100067638165556) (lf 101716973740197) (lf 101716973740197)) (lf 1053962173398221003) (lf 125909316706469)) (node (node (lf 2214830105) (lf 3359063) (lf 2214830105) (lf 2214830105)) (node (lf 136901614280857) (lf 128658162139236) (lf 136901614280857) (lf 136901614280857)) (lf 14698602707) (lf 61030211084331))) (node (node (node (lf 368645) (lf 15906709713) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582308) (lf 12482723845) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4228358193) (lf 122610379350227)) (node (node (lf 83418980732527781374738436) (lf 3227907) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 12483436602) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 14967087321)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 13208337187768711561254)) (node (node (lf 12013838499) (lf 3342691) (lf 12013838499) (lf 12013838499)) (lf 94905178124557991190806554) (lf 121510599237781) (lf 1071986469458690250))) (node (node (node (lf 647185) (lf 1859795) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 16643981317) (lf 58827831877675) (lf 58827831877675)) (lf 97322144410151951708749891) (lf 68725718605853)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686313) (lf 16644186232) (lf 11879686313) (lf 11879686313)) (lf 12101532530700077006856) (lf 7181475939)) (node (node (lf 10805813403) (lf 3359035) (lf 10805813403) (lf 10805813403)) (node (lf 828762948696850582) (lf 139650460008506) (lf 828762948696850582) (lf 828762948696850582)) (lf 14966989007) (lf 57731273498697)) (node (node (lf 88255274378863047984037892) (lf 3457387) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094124061) (lf 12617996332616565440534) (lf 16980484331))))) (node (node (node (node (node (lf 286725) (lf 130307900350637) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 3482023) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 122609976631447)) (node (node (lf 1695889) (lf 206716307046456) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 17046741118) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 14832853205)) (node (node (lf 47832446984211) (lf 3162383) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187619) (lf 92369177608216) (lf 3557187619) (lf 3557187619)) (lf 128107132035271) (lf 6913024035)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813353) (lf 126457259802696) (lf 31339772813353) (lf 31339772813353)) (lf 14966972615) (lf 66527500738633))) (node (node (node (lf 172037) (lf 69826438324271) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 3375485) (lf 56628540153895) (lf 56628540153895)) (lf 1135011022429913244) (lf 119311441666201)) (node (node (lf 1712273) (lf 8255135803) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 14227767303) (lf 4094009387) (lf 4094009387)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 7896026205551489900678) (lf 3490073) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 6863008549520194945170) (lf 102265856147496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979607107) (lf 59930430971941)) (node (node (lf 12819112095) (lf 3260747) (lf 12819112095) (lf 12819112095)) (node (lf 8120639529) (lf 128657222615126) (lf 8120639529) (lf 8120639529)) (lf 5704933443) (lf 15638241449))) (node (node (node (lf 40134926082057) (lf 140203773485263) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 1187845) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309471) (lf 51133398212635)) (node (node (lf 7748434236364146507923) (lf 17114710206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 17046683655) (lf 1433647) (lf 1433647)) (lf 47834058006599) (lf 14967038111)) (node (node (lf 101715631349909) (lf 3211559) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (lf 6241787981) (lf 1044961022799544484)) (node (node (lf 725166411895472272) (lf 3539287) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1116994424628641944) (lf 136354877866086) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 8043744303020015894674) (lf 61030076604459))) (node (node (node (lf 1417361) (lf 1071986469257216176) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 14228168788) (lf 101716705222823) (lf 101716705222823)) (lf 4094042145) (lf 122610245001371)) (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 14362001425) (lf 16040452267) (lf 16040452267)) (lf 8486430125394151096454) (lf 14966988961)) (node (node (lf 120409073885339) (lf 3391797) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579116744491030) (lf 138550679928886) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465223) (lf 131407277777063)) (node (node (lf 8338730055520019054755) (lf 3506533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276715) (lf 972894631594852500) (lf 1941613)))) (node (node (node (node (lf 1204357) (lf 15906676941) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 3473779) (lf 125906229469349) (lf 125906229469349)) (lf 8389107757) (lf 999917878962176150)) (node (node (lf 1433759) (lf 16711876792) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 10200743943) (lf 129205167038635) (lf 129205167038635)) (lf 15235375299) (lf 121510733455565)) (node (node (lf 84023517546408279781031942) (lf 3293455) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 109961363914776) (lf 3691405331) (lf 3691405331)) (lf 119311039013061) (lf 15504023779)) (node (node (lf 14832607389) (lf 3522881) (lf 14832607389) (lf 14832607389)) (node (lf 3825655833) (lf 139651399532616) (lf 3825655833) (lf 3825655833)) (lf 1712209) (lf 15638257893))) (node (node (node (lf 1220741) (lf 13503584176538181550126) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 3473789) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341815) (lf 14564368537)) (node (node (lf 5570207763) (lf 14020088513050138345532) (lf 5570207763) (lf 5570207763)) (node (lf 90673421238059478307651620) (lf 14630469639) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 31337759301641) (lf 3277083) (lf 31337759301641) (lf 31337759301641)) (node (lf 29140480991253) (lf 119858042454056) (lf 29140480991253) (lf 29140480991253)) (lf 120410282221763) (lf 13134568226422340206628)) (node (node (lf 14966579355) (lf 3342673) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974297) (lf 125358956118106) (lf 101717107974297) (lf 101717107974297)) (lf 5839151123) (lf 16712016073))) (node (node (node (lf 6198790635083801870468) (lf 9372022478413690945710) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707362447494) (lf 10201636888) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551833775) (lf 67626341195803)) (node (node (lf 29139004465171) (lf 1040509) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 11274616849) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 7969714099905612644488) (lf 3408169) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 828761849185206420) (lf 136351522422836) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315628109) (lf 57731273482279)) (node (node (lf 3422855203) (lf 3490139) (lf 3422855203) (lf 3422855203)) (node (lf 34638576050203) (lf 138554169589866) (lf 34638576050203) (lf 34638576050203)) (lf 1531274456545771588) (lf 109412288176133265261412394))) (node (node (node (lf 1679493) (lf 1007715) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 14630821978) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806195463340117327904) (lf 990912328639266970)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 15301640209) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 122060556402896)) (node (node (lf 837756402579759250) (lf 3522869) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091751) (lf 117660227125306) (lf 105015777091751) (lf 105015777091751)) (lf 7449731147) (lf 1071984270166999238)) (node (node (lf 29140078338083) (lf 3424615) (lf 29140078338083) (lf 29140078338083)) (lf 855787295844221082) (lf 52232641470535) (lf 68726792478797)))) (node (node (node (node (lf 1335431) (lf 139104127590605) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 3375481) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665309) (lf 14564384981)) (node (node (lf 1187857) (lf 8389615723) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 12080021511) (lf 129205167022243) (lf 129205167022243)) (lf 55530236715075) (lf 139103053766813)) (node (node (lf 118208171548823) (lf 3227925) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 125354526933016) (lf 12550840499) (lf 12550840499)) (lf 7969930299079227113608) (lf 15772475619)) (node (node (lf 6375612447) (lf 3342661) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136281) (lf 126458065109076) (lf 66524279136281) (lf 66524279136281)) (lf 1712335) (lf 16712016103))) (node (node (node (lf 73735) (lf 16040943791) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 3408255) (lf 100616656707747) (lf 100616656707747)) (lf 4228309023) (lf 16711885001)) (node (node (lf 10134659219) (lf 16980345020) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 15435874311) (lf 15906218155) (lf 15906218155)) (lf 7822338331541218279556) (lf 69825364418591)) (node (node (lf 10330428900450345598984) (lf 3211553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363446580124630417428) (lf 136350717116456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314768067) (lf 128108474425541)) (node (node (lf 8191210140627843104918) (lf 3473749) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297241) (lf 138553095848026) (lf 136901614297241) (lf 136901614297241)) (lf 14698586323) (lf 9150634525732254580904))) (node (node (node (lf 368657) (lf 16040927441) (lf 368657) (lf 368657)) (node (lf 57727112241189) (lf 12080685108) (lf 57727112241189) (lf 57727112241189)) (lf 1144019321196298398) (lf 104576584825608357357895706)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 12214255633) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 1269787) (lf 3162411) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 109963377180726) (lf 31339772698647) (lf 31339772698647)) (lf 14027432133) (lf 13208364209916567371846)) (node (node (lf 6644129827) (lf 3277151) (lf 6644129827) (lf 6644129827)) (node (lf 94905178124558541550665754) (lf 139654889193596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1531274456545656852) (lf 131407411962059))) (node (node (node (lf 918828892453732484) (lf 811059) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 15436128358) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 68725718605909)) (node (node (lf 7822230220957683957892) (lf 3211529) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215841098488869093392) (lf 15704342545) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 99135754491495030974873608) (lf 120960776274080)) (node (node (lf 6241361947) (lf 3473719) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 128655343566906) (lf 105015642742935) (lf 105015642742935)) (lf 100949364644900102929465414) (lf 1071983720075411622)) (node (node (lf 55528894308389) (lf 3359083) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 1540282755446358038) (lf 13429788191944845393964)))) (node (node (node (node (lf 1597603) (lf 69826438324327) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 3506553) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971885) (lf 14564384969)) (node (node (lf 663569) (lf 8523833435) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 12482723847) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505183301) (lf 16980353229)) (node (node (lf 118209782210711) (lf 3277079) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 138548666662936) (lf 12282388643) (lf 12282388643)) (lf 8560262142083443753096) (lf 15772442787)) (node (node (lf 6375596055) (lf 3457353) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 139652204838996) (lf 31339638497305) (lf 31339638497305)) (lf 1712329) (lf 136904835915945))) (node (node (node (lf 1122439) (lf 17114718415) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 1105925) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 9150562459341049888920)) (node (node (lf 12013723795) (lf 8523735135) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 16643981319) (lf 12684992677) (lf 12684992677)) (lf 8412670172896167501956) (lf 17114587355)) (node (node (lf 119307280507029) (lf 3227941) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996995749) (lf 102266661453876) (lf 103915996995749) (lf 103915996995749)) (lf 1053962173263995074) (lf 130307766132933)) (node (node (lf 10625473221738958618640) (lf 3408215) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 136901614182553) (lf 136354743648356) (lf 136901614182553) (lf 136901614182553)) (lf 14430134467) (lf 59930565173323))) (node (node (node (lf 630789) (lf 15906513073) (lf 630789) (lf 630789)) (node (lf 89464347826474012186542088) (lf 12483338298) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4228358177) (lf 121510733439179)) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819243183) (lf 13422362641) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 14967087313)) (node (node (lf 50031738707987) (lf 3457325) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835947558) (lf 125356540198966) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906480325) (lf 13208364209916567142438)) (node (node (lf 15235063971) (lf 3375461) (lf 15235063971) (lf 15235063971)) (lf 105016045559987) (lf 119311307415701) (lf 1071986469458690218))) (node (node (node (lf 647215) (lf 1859763) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 16644087928) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 30238650343447) (lf 3244301) (lf 30238650343447) (lf 30238650343447)) (node (lf 797232803100295312) (lf 16912449553) (lf 797232803100295312) (lf 797232803100295312)) (lf 114912455614661) (lf 6778806339)) (node (node (lf 10537361557) (lf 3391803) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 116561655005256) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040730831) (lf 57731273498665)) (node (node (lf 95119098552483) (lf 3342701) (lf 95119098552483) (lf 95119098552483)) (lf 8389107771) (lf 122610110882003) (lf 15906726093))))) (node (node (node (node (node (lf 548869) (lf 139104127639757) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 3359091) (lf 125906229436579) (lf 125906229436579)) (lf 4094074925) (lf 118211661586583)) (node (node (lf 1302663) (lf 136904835801273) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 1187847) (lf 129204361732267) (lf 129204361732267)) (lf 14161600707) (lf 14832853197)) (node (node (lf 47832447049751) (lf 3211535) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 98966247473176) (lf 3557187603) (lf 3557187603)) (lf 114912455614601) (lf 7181459523)) (node (node (lf 14832378013) (lf 3375425) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813337) (lf 128656283091016) (lf 31339772813337) (lf 31339772813337)) (lf 16040714439) (lf 66527500738601))) (node (node (node (lf 303109) (lf 69826438291535) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 3391869) (lf 56628540137507) (lf 56628540137507)) (lf 1135011022429847708) (lf 136903762043033)) (node (node (lf 1204243) (lf 2072701) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 14228185172) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 1826911)) (node (node (lf 7896026205551422750854) (lf 3522841) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 109962437656616) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 57731139018789)) (node (node (lf 14966595743) (lf 3408207) (lf 14966595743) (lf 14966595743)) (node (lf 8120639513) (lf 136353804124246) (lf 8120639513) (lf 8120639513)) (lf 5704933395) (lf 136904835899593))) (node (node (node (lf 79790579942186610048679940) (lf 140203773485231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 1089553) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866551) (lf 52232909905995)) (node (node (lf 1220629) (lf 17114579134) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 17046757502) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 17114587343)) (node (node (lf 119309428007061) (lf 3227943) (lf 119309428007061) (lf 119309428007061)) (node (lf 103915996881045) (lf 125356405981236) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 1062975421309026468)) (node (node (lf 1335331) (lf 3359067) (lf 1335331) (lf 1335331)) (node (lf 1116994424494424216) (lf 138553901154406) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1744981) (lf 109412288176133265261609034))) (node (node (node (lf 1679505) (lf 130857723101360) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 14362001413) (lf 128105521160359) (lf 128105521160359)) (lf 499761) (lf 999920078253867210)) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 14362484822) (lf 12819226791) (lf 12819226791)) (lf 8486466154191170060422) (lf 14832836817)) (node (node (lf 120407194820755) (lf 3424565) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091763) (lf 139650191573046) (lf 105015777091763) (lf 105015777091763)) (lf 6376005711) (lf 128108608413863)) (node (node (lf 1351717) (lf 3539301) (lf 1351717) (lf 1351717)) (lf 105015911276699) (lf 990909030104334484) (lf 68726792478821)))) (node (node (node (node (lf 1335429) (lf 15906676909) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 3506547) (lf 125906229502117) (lf 125906229502117)) (lf 8389107741) (lf 972895731106496662)) (node (node (lf 1695903) (lf 136904768684216) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 10201653272) (lf 102816082649251) (lf 102816082649251)) (lf 8338874188302428700867) (lf 139103053766869)) (node (node (lf 100615582834835) (lf 3326223) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840803) (lf 116558433779736) (lf 3959840803) (lf 3959840803)) (lf 128107132035269) (lf 15772459235)) (node (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120639543) (lf 117661971955796) (lf 8120639543) (lf 8120639543)) (lf 1513254010252525584) (lf 136904835916005))) (node (node (node (lf 1351813) (lf 16040943847) (lf 1351813) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 3539325) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 4228341791) (lf 136903762026697)) (node (node (lf 1812127763) (lf 139104127525053) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 14630838362) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 69825364451407)) (node (node (lf 84626873552489231146975240) (lf 3408159) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93089501971846011145191444) (lf 125355600674856) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129207314784459) (lf 13134550210374361710628)) (node (node (lf 12819095703) (lf 3375445) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297269) (lf 126458467762266) (lf 136901614297269) (lf 136901614297269)) (lf 6107586627) (lf 16712016041))) (node (node (node (lf 7379382255801213173892) (lf 16040960233) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 11274616837) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833759) (lf 50033349713947)) (node (node (lf 46732801122323) (lf 1040505) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 11275477032) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 7969822186296669536392) (lf 3457321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846776247694688404) (lf 138550545711156) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 61029942616103)) (node (node (lf 2886000675) (lf 3539291) (lf 2886000675) (lf 2886000675)) (node (lf 32439015923739) (lf 139653681234026) (lf 32439015923739) (lf 32439015923739)) (lf 1531274456545771540) (lf 109412288167125515646877738))) (node (node (node (lf 1417373) (lf 1007699) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 15301640197) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 999919527894007962)) (node (node (lf 6641530511650192507012) (lf 3547567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 15302008932) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 122060556402848)) (node (node (lf 981871590655615122) (lf 3359031) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091735) (lf 119859250413626) (lf 105015777091735) (lf 105015777091735)) (lf 6375989319) (lf 1071984270166999206)) (node (node (lf 55528894275619) (lf 3457383) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 52232641470487) (lf 68726792478765)))) (node (node (node (node (lf 1597575) (lf 139104127590573) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 3408249) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021045) (lf 119311441764553)) (node (node (lf 139273) (lf 8389615707) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 12080701492) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412128323) (lf 14832804045)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170915) (lf 126454038577176) (lf 12148170915) (lf 12148170915)) (lf 8560226109437932765320) (lf 15504007363)) (node (node (lf 2080595991) (lf 3227975) (lf 2080595991) (lf 2080595991)) (node (lf 3825639465) (lf 128657088397396) (lf 3825639465) (lf 3825639465)) (lf 14027432137) (lf 15638257865))) (node (node (node (lf 188423) (lf 17114718439) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 3441023) (lf 127004935774371) (lf 127004935774371)) (lf 8523341879) (lf 14564270233)) (node (node (lf 10403094675) (lf 139104060407996) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 15436144742) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 12913148743045081579550)) (node (node (lf 10330428900450345582600) (lf 3244321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464596172608667668) (lf 138549740404776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 128108474425509)) (node (node (lf 1318945) (lf 3490133) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 139652607492186) (lf 101716973658265) (lf 101716973658265)) (lf 14295916739) (lf 1925227))) (node (node (node (lf 630801) (lf 16040927409) (lf 630801) (lf 630801)) (node (lf 57727112241161) (lf 12214255621) (lf 57727112241161) (lf 57727112241161)) (lf 1144019321196232862) (lf 104576584816600607743361050)) (node (node (lf 46732801187861) (lf 3195139) (lf 46732801187861) (lf 46732801187861)) (node (lf 91277957943850287122169894) (lf 12215001142) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486189767) (lf 140202699579551)) (node (node (lf 32437673631771) (lf 3195179) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307680279) (lf 116560447045686) (lf 34638307680279) (lf 34638307680279)) (lf 14832771277) (lf 13208364209916567371814)) (node (node (lf 11208532131) (lf 3318163) (lf 11208532131) (lf 11208532131)) (lf 94905178124558541550600218) (lf 119311307530389) (lf 131407411765419))) (node (node (node (lf 253969) (lf 679987) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 15704342533) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 51133398294557)) (node (node (lf 7822230220957885309060) (lf 3227913) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 15704662122) (lf 11879702701) (lf 11879702701)) (lf 12101532526851584983048) (lf 1859683)) (node (node (lf 6241361941) (lf 3506487) (lf 6241361941) (lf 6241361941)) (node (lf 855785096552530086) (lf 136351925076026) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027448523) (lf 1908841)) (node (node (lf 55528894341157) (lf 3391851) (lf 55528894341157) (lf 55528894341157)) (lf 4094124085) (lf 1540278906820018198) (lf 13429788191944442740780)))) (node (node (node (node (lf 873787397950718084) (lf 61030076833871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 3539321) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971869) (lf 16711885015)) (node (node (lf 1187977) (lf 8523833403) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 12483354682) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 16980353181)) (node (node (lf 6715326495144419672198) (lf 3375385) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 139648178307096) (lf 12282388627) (lf 12282388627)) (lf 1663051) (lf 8634112179769926238370)) (node (node (lf 86441664369572614550798358) (lf 3490121) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119913) (lf 119861129461846) (lf 66524279119913) (lf 66524279119913)) (lf 1728595) (lf 128108608430249))) (node (node (node (lf 1237127) (lf 17114718383) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 1089543) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 1794139)) (node (node (lf 14161207443) (lf 14093884496544365527102) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 16644104312) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 14967070879)) (node (node (lf 101715631349911) (lf 3260709) (lf 101715631349911) (lf 101715631349911)) (node (lf 103915996995733) (lf 109963242962996) (lf 103915996995733) (lf 103915996995733)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 10805829789) (lf 3424599) (lf 10805829789) (lf 10805829789)) (node (lf 833265998702641304) (lf 138553766936676) (lf 833265998702641304) (lf 833265998702641304)) (lf 14430134419) (lf 59930565173291))) (node (node (node (lf 630829) (lf 15638077617) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582280) (lf 13422362629) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 516157) (lf 121510733439131)) (node (node (lf 99516071190675) (lf 3260675) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 13422960712) (lf 16040468655) (lf 16040468655)) (lf 127008023044291) (lf 14967087265)) (node (node (lf 10404224882845128286226) (lf 3440943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947542) (lf 126456051843126) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906611405) (lf 13208364209366475784230)) (node (node (lf 11476983971) (lf 3391845) (lf 11476983971) (lf 11476983971)) (lf 105016045559979) (lf 990910679573217476) (lf 1071986469458493610))) (node (node (node (lf 9961593105864873607174) (lf 1728691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 16912449541) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 47830836387863) (lf 3260685) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 16912621692) (lf 1466419) (lf 1466419)) (lf 119310502125765) (lf 6778806307)) (node (node (lf 12684861595) (lf 3440955) (lf 12684861595) (lf 12684861595)) (node (lf 855784546461073558) (lf 117661166649416) (lf 855784546461073558) (lf 855784546461073558)) (lf 13893198023) (lf 66527500755017)) (node (node (lf 99517145063587) (lf 3285391) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 119311441748167) (lf 15906726061))))) (node (node (node (node (node (lf 286739) (lf 139104127639725) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 3391859) (lf 99517413531813) (lf 99517413531813)) (lf 4094074909) (lf 122609976533143)) (node (node (lf 1433735) (lf 16712007896) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 1105937) (lf 102815948431523) (lf 102815948431523)) (lf 15235342531) (lf 16980353243)) (node (node (lf 84022336846697872777953286) (lf 3244303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 100065759117336) (lf 3959873587) (lf 3959873587)) (lf 128107668906183) (lf 7181459491)) (node (node (lf 12684861589) (lf 3408193) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136309) (lf 136352864600136) (lf 66524279136309) (lf 66524279136309)) (lf 16040845519) (lf 57731139051561))) (node (node (node (lf 565253) (lf 69826438291503) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 3416479) (lf 56628540203047) (lf 56628540203047)) (lf 1135011022027194524) (lf 14564368585)) (node (node (lf 1543675923) (lf 8389501021) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 14362001415) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 52232909938767)) (node (node (lf 1253401) (lf 3195163) (lf 1253401) (lf 1253401)) (node (lf 31339638579237) (lf 116559507521576) (lf 31339638579237) (lf 31339638579237)) (lf 12175328513094859710530) (lf 59930162274341)) (node (node (lf 10671579287) (lf 3178833) (lf 10671579287) (lf 10671579287)) (node (lf 66524279021593) (lf 138552827412566) (lf 66524279021593) (lf 66524279021593)) (lf 6107619411) (lf 136904835899561))) (node (node (node (lf 79791760533807327459983364) (lf 140203773452495) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 1187973) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866543) (lf 52232909905947)) (node (node (lf 29138736029715) (lf 140203706269886) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 10200743953) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 17114587295)) (node (node (lf 101715631349897) (lf 3260711) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163571364) (lf 126455917625396) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755205) (lf 1062977070777794724)) (node (node (lf 2617548835) (lf 3391835) (lf 2617548835) (lf 2617548835)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (lf 46734814781461) (lf 109412288176133265261609002))) (node (node (node (lf 1286277) (lf 130857454665904) (lf 1286277) (lf 1286277)) (node (lf 101716705222821) (lf 14362386518) (lf 101716705222821) (lf 101716705222821)) (lf 499745) (lf 999920078253867162)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 14630469649) (lf 16040452263) (lf 16040452263)) (lf 8486466157489772093574) (lf 14832836769)) (node (node (lf 120409073901723) (lf 3473717) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107957927) (lf 109963645616186) (lf 101717107957927) (lf 101717107957927)) (lf 7449747535) (lf 131407143526599)) (node (node (lf 29139809902627) (lf 3359079) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 990910679573102740) (lf 59930565189709)))) (node (node (node (node (lf 1597573) (lf 16980484301) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 3539315) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810909) (lf 999917878962077846)) (node (node (lf 1695919) (lf 136904768684216) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 11274616839) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 121510733455517)) (node (node (lf 118207768879251) (lf 3490067) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 117657945423896) (lf 3959840787) (lf 3959840787)) (lf 128107668906181) (lf 15369789635)) (node (node (lf 1302559) (lf 3457347) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 119860995244116) (lf 31339772715033) (lf 31339772715033)) (lf 114912858317001) (lf 128108608659657))) (node (node (node (lf 1613957) (lf 17114718443) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3359103) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8523341883) (lf 119311307448473)) (node (node (lf 3422740499) (lf 16980476124) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 15301640199) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 10330428900450345598996) (lf 3522847) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464596172608782372) (lf 126455112319016) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 13134568224772871192612)) (node (node (lf 14966579351) (lf 3391829) (lf 14966579351) (lf 14966579351)) (node (lf 101717107875993) (lf 128657491050586) (lf 101717107875993) (lf 101717107875993)) (lf 6107586579) (lf 15638012073))) (node (node (node (lf 7379454313395251101828) (lf 16040960209) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 11275378728) (lf 1384489) (lf 1384489)) (lf 860289795624386718) (lf 104576584825608357357961290)) (node (node (lf 29139004497941) (lf 1024121) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 12080021521) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 140202699612367)) (node (node (lf 7969822190145161576584) (lf 3506473) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163456660) (lf 139650057355316) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 57731273252903)) (node (node (lf 3422871587) (lf 3277149) (lf 3422871587) (lf 3422871587)) (node (lf 67623924883483) (lf 138555109113976) (lf 67623924883483) (lf 67623924883483)) (lf 1531270608053633044) (lf 109412288176132714901618730))) (node (node (node (lf 1679517) (lf 1007667) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 15301910628) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 1810525)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 15435874321) (lf 3288719401) (lf 3288719401)) (lf 12101532530700077023300) (lf 122060556337312)) (node (node (lf 1286173) (lf 3408183) (lf 1286173) (lf 1286173)) (node (lf 105015642841255) (lf 125356808634426) (lf 105015642841255) (lf 105015642841255)) (lf 7449731143) (lf 1044962122311188646)) (node (node (lf 29140078370853) (lf 3506535) (lf 29140078370853) (lf 29140078370853)) (lf 846779546229620890) (lf 47834326425623) (lf 68726792429645)))) (node (node (node (node (lf 1335443) (lf 9298226494919463764140) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 3449251) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021037) (lf 136903762043093)) (node (node (lf 270353) (lf 8389615675) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 12214255623) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042021443) (lf 16980353237)) (node (node (lf 100615985488019) (lf 3211543) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 128653061865496) (lf 12148170899) (lf 12148170899)) (lf 8560262138234951729288) (lf 15504007331)) (node (node (lf 6375596059) (lf 3375433) (lf 6375596059) (lf 6375596059)) (node (lf 3825639449) (lf 136353669906516) (lf 3825639449) (lf 3825639449)) (lf 14027432137) (lf 15638257833))) (node (node (node (lf 319495) (lf 16040911055) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 3506559) (lf 100617059377319) (lf 100617059377319)) (lf 8523341855) (lf 16711884953)) (node (node (lf 14161191059) (lf 139104060407996) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 15704342535) (lf 12685025453) (lf 12685025453)) (lf 8412670170696942895236) (lf 14967070935)) (node (node (lf 88520954929301) (lf 3178789) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447603) (lf 139649252048936) (lf 103916265447603) (lf 103916265447603)) (lf 1053955576194228418) (lf 130307497681093)) (node (node (lf 2214846489) (lf 3539285) (lf 2214846489) (lf 2214846489)) (node (lf 136901614280873) (lf 126459138850916) (lf 136901614280873) (lf 136901614280873)) (lf 14295916691) (lf 61030211084363))) (node (node (node (lf 237573) (lf 16040730801) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 12214902838) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1144019320927797406) (lf 104576584825607806998102042)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 12482723857) (lf 11879702699) (lf 11879702699)) (lf 127008023060679) (lf 9371950412022486253726)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 117659958689846) (lf 30239992635415) (lf 30239992635415)) (lf 15906513101) (lf 108202919607636519910162470)) (node (node (lf 11476967587) (lf 3514795) (lf 11476967587) (lf 11476967587)) (lf 94905178115550791936065562) (lf 121510599237829) (lf 129207851638955))) (node (node (node (lf 385041) (lf 1666398938913718322) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 15704563818) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 68725718605901)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 16643981329) (lf 11879702697) (lf 11879702697)) (lf 12101532530700077023240) (lf 6913040483)) (node (node (lf 6241624093) (lf 3522871) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552530070) (lf 138550948364346) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027448519) (lf 66527500755045)) (node (node (lf 88253503491431971867082756) (lf 3441003) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094124077) (lf 1540282755446259734) (lf 15906726117)))) (node (node (node (node (lf 1089541) (lf 61030076833839) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 3187075) (lf 30239724216359) (lf 30239724216359)) (lf 851282596235411612) (lf 14564384921)) (node (node (lf 1319057) (lf 8255266907) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 13422362631) (lf 3288703019) (lf 3288703019)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 7895918115861830975622) (lf 3408153) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 98967321215016) (lf 12550824099) (lf 12550824099)) (lf 58829979623499) (lf 1876069)) (node (node (lf 10805829787) (lf 3195211) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 125358687682646) (lf 66524279119897) (lf 66524279119897)) (lf 5839167571) (lf 16712016101))) (node (node (node (lf 1368199) (lf 140203773485287) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 1106053) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 52233044189259)) (node (node (lf 12013756563) (lf 140203773386943) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 16912449543) (lf 15906349229) (lf 15906349229)) (lf 47833655337027) (lf 14967038159)) (node (node (lf 119307280507017) (lf 3309861) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916265447589) (lf 116560312827956) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 1062977070778040516)) (node (node (lf 10805829785) (lf 3473751) (lf 10805829785) (lf 10805829785)) (node (lf 1116994424628740264) (lf 139653278580836) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 14698569923) (lf 59930564976683))) (node (node (node (lf 9887797121271134814212) (lf 130857723298000) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678565896) (lf 13422862408) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228259873) (lf 121510733373595)) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 14227767313) (lf 11745452199) (lf 11745452199)) (lf 127008023109831) (lf 14967054545)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437233557518980268054) (lf 128655075131446) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8707854109071898132676) (lf 128108608643271)) (node (node (lf 12013854883) (lf 3424613) (lf 12013854883) (lf 12013854883)) (lf 105016045559963) (lf 8117540287063797563540) (lf 1062978719843958954))) (node (node (node (lf 1302673) (lf 15168323762) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 16912523388) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161584323) (lf 12839492372788972978204)) (node (node (lf 47832447000599) (lf 3293453) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 17046683665) (lf 3691421747) (lf 3691421747)) (lf 128106595147973) (lf 7181492323)) (node (node (lf 14832345243) (lf 3506491) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 119860189937736) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 66527500754985)) (node (node (lf 125905424130211) (lf 3309935) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 122610110881991) (lf 139104127639781))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25540ae815f08ce0a0437f887718c6167453086130c19119e4418a1311de25e423383d09993331c5324cc19982182a663c61b036a33162cd88cd0de233063608a80997b330465c4cbb8f2e29c465d8cbc998728c45174cbb8dee32ea660c6f50e1632ec5364cbd8f4629b265dc027004a1cb461b8882994b1b2c3084c9f898a1d4a267c6f70e5909fe4cd8a031431087e10c8129032a03dc0138025004609fc10f8775099e03fc52a8cbb14f231f45288ca5193e21b4437833312d223ac4da8cc0993f158410c8c7d14a206d40a98a4300ae29040128023003e000451c8c9f14b2057418c892706fa235c2148445120a2a0403e82d1197a28bc4778961066a0fcc2048a7d189b22cc1f788b10d3a15746264cbd917a1a9435488cb14d229f434385930ddd327e63e8a51193e0c044b0896911de23ac4bc89b507ea32f41e84ca598fa29440138023194a29641fa8c9f060225844b488ef11d625e44da8cbd07a221b4660c5cf14c232fe3148886997b009c0118429085e2a0446288870d7618a45348a610b4e173a65dc77504321dfc3c28a7114da1c2c65cc76d106a32de4668a80996b28ec00f831d06360072659ca41000628e403e822f120e32c65088944899f087c2678a64995f0fd41e84cad8f02327452e44cf8432133c648ca79132b1dd464744cf8efe2654538421f84fe0864094819501ee00940118021043e03fc52a8c9114f231f452884cf04be252c47289631957119c19a4c9f98fa328c5284c938f3e2222267ca550432015c5208003000228e41628c93193e08bc267807d120a235c493815d1146057a649c21914aa117c1628c7d14a2015c5208003000228e464f822f099e01f448288d7124e0574180846319260f44654c8ef12f1133e63e8a510ac2118c6528a590602133c649886b10da23bc4dc89e71931329618c8ca506f9327e02b80011286235c493815d02be228c64f4c9182523242653c809116132965218a3b08861104048421f84fe0864094819501ee015c0128021000228e410f8a550216245c46b892702ba057c4518c9114f231f45288ca312c623944a58c9f04bd328e1808ca1804a008c1994c9f8432133e63e8a510602118c64988ef08be133a648c025004211a412f8c85990a2532267c97908c60f421e7c33314a10f363c68886843f03dc0ca81290432087c1118469099d0f2e27a83c991d62672196c7ff116109fe10c8129032a03dc0128023059609fc1e683c9079e11a41e5822314aa32443ba874b0f021dfc3a78a5d14f231f4528832d12c223bc4dc8a05193a299464f85ed10ed327e2f8859f14c218b44434c9d8c42221a648ca55032a09fc1e483cd025203dc6484c99899a17c42b88752879711a40ca82cb04fe0f3c1e483cd0796086409480f700ae290401280230006000451c8a71193229541178943128a251c46b88db11be249c483891b02be01f408586a70b4e32443ba8c9d14f231f4528832d12c223bc4dc8a05191932763ba878514da1c2c3b6876f103220d425e8a810be222f464dc9bd142e28d2648c0250046008412f894b129a239447489631432324264cca71043204a407b80ff14ca133c3ba899514f2323e30e888698eb1b0c37849958eea1e143c48a6d14ba1c2c26b876e899f29945388a41004e009401080051472097c4a6894f11d223ac50c899d18ea297463b84f500fa133c4838a11132931d663a8c8e992f1bfc43b4c958b4e1a9c26685f0992700940118961142632461968a5118fa323e4418a78991b17c425e876f0dea21da645c5a10b9d32262d886150c19321e4cd8c8591d228644414c839426220a640c83510cd31fe63d8a7098ef009c0108c7698fb0c441d6837898f7187463cc793110d31de27a856309f131d626b87990c421dbc43c860c84ff016402b80030002057413f892b12b327f44ac4c7386020ffc1974c7185fe0e0c11183330eb231be4b08c6d9462279a635c55900e531a624e872c98cf1bdc3954c658c6e222a631c89f0b4221da622c54f188931862d886170c15317e3a187410ab620340394c5d8e861d042ad84b298a316146284c5b909216140484c59846a1e6c3b74c57935e27742e7872d018a07941a64c558df21f943e24c53946227ca628c2e90121313e2a88c4d856601ca625c447118531264f38c4794622522622c551115d310e43e83e10ccd310614183ec987f11242238090987b105c40888b098771c4443f4c399076230261bc9dd186b289c50a4c33820a040c6154c3186b61d54617c973185b280c4f64c2b844a089c5f7cbef001130a60b48666984f23a44f04c2581fe0d72611c86d184312742e54c1f84460d6a60ec5f30b9a306e60889b898331b443678090982f23944b18330982b20bc4614c1391ca26bc2e64c1191de26b2607c775110d303600481f517f5302e3488072981310644024c078fb61f8415f855100e5301640288b0980720bc3ed4c01920a23e602f88d711f12ffe468800897fb00245fdc05f11a2287c47b4bf9946225b25fbc81100e52fd64078072900b201c402807297e721ec5ef4bf189ae18225f7c07d11aa28844824bed91ae2fae482807c97d3239c5144be7940a28c45094be5890211f43ec4be38b7616f400e4be1822a18325efc23b0edd2f7607485e297b703a41a54bd984161d0a5ebc3a316412f561c683991671) (q (ReplayFast.packedGroup 6 0x29060a98a41150210d41ad82fd05fe0c1c528800514b1322e1ab8c8a998b29f446589f31501322e52083cf9502233453c861d123e23944b180250046222c4438c8b149a0edc1e74c8b84461e4c5384a41948628ec46188c50daa1b4c66d41298f26091a002c41507d5000e00280ff14aa000c094815301ee00940118a4114f2322c53e8cb714a233142048334998b0094010896312d22394475894b136a32e453086291116221c1d887751983096c5264cb9804e008c6464c8b81ee00940118c8b196e2944199833505fa0c041f98a59189b290c00f8c4c996f009c0128023004231f41d6888b111218a4319877514c229742cf85cf135e23944a5899904b632d627a8a4d098e08ec5384a419482001407f8a55148628ec4668a81089632be2268091195b1b1461c4c918f3e221a520c00502a604a400180ff14aa290454088cd14f203dc63f8a51004a008c645833506660fcc1fa82fd07d62962645c027004625a447589b5191629341d8888b0c522984646c59f0b9d322e4b188e512960094010846904ad31fe18883ad06ed3066474894c981f21dc4b08a31140929065218a3b118a230c36286c719b500162308005000604a4437886d14ca06540a980f700ae009c01180011472290454085ed13e629842e789ad11de25b41ad8a550216111448b8a5911ae228c493815e9483224444d8a7d14d216e434386b70ccd27ce36088c493472054039400588c200124bcc8351185237e5138a2480b3330c4b0400594ca001453c80030252065407b8057000228e402c8a550216245c46b892702ba237c4bc8a4c932b185c4454979804a008c010861d128e2944180833312c623944a58c0f04b5251e1d6888a8a07187436086f10c16183c2dd8577110e140c2714945804e008c64548df87621874445405980b2293463f88df0eea32b246fc027004a008c010825b1292252c47788e512da279c4d7835b10e621d43ac85cf097a298446dc6170b62183202cc8db14a20164538879b0c3a255246dc02500460bfc199835b0e9f2fe44b040598c3a016417f8a510e971eb44aa407b91ca27a202cc02500460d6c4b688ef12c20ccc5288955132a1ec43d38a5d14da1bdc668400594ca000c094819501ee015c0008a3900b22954085891711ae249c0ae815f000a01ea325c61b0b361bc22f6c5b10c2608b6360860a800b2994002822d1499001651d801f0bda21d41808a5119ae08cc5f188cd1502001436088830c161df430d8a5c8bdb06d42f6877d128e29722f6ca3b003e32444418233142600145f188ef10e216844f38a610eb2184c667422d8efe00940108c8504b5016602c887505fe0c1c5288a5900f600144418777119e29b453e821f901210544584005804e008c50a88e5135e173c53085b10c26001202cc35b12da23bc509805900f729c46708cb680b333144414005919a3302001c129032a03dc10f805901fe236c230800510de21b43ba8a55149a086402b8027004a008c00180011472335c528833312c225a447788eb137226d42e78a6100f617c425e874f045a29c44a1876f11ae1c4c4938a751142057203dc1530d4a192c534805b8b663362002c0f7032a04a410f805901fe236c3ba8a55149a001453c83b11111001607b821f00b203fc52a8a4d000a0bf410c8cd706fa29441808a59088a32da002c0f7032a04a410f805901fe236c3ba8a55149a08640ca80f700ae00940118003000228e466b8a51066625844778979137227cc5028a2f000a08b4538894311ae249c0ae815f0b4e32343538cb3059632ba002c195148628ec02d8057000a000c0008a390e961d3443b85a70bda29a40af88bd124e24ac54088d711be250c4d1822900f60b0c165852518321f3c460882f14e9236e52a8a4d0432054c5218a3b004a008c65c8a79076231f41bc837b14a20bf443e8319196a10a452c83f5066a258c4728999128a29c446d889d1142228c5408a7514d2112c60c85330cd9251665a802700421e6c5f984bd09a213d452e48db80ae290401280230006000451c833512c223bc4bc89b907a20b2c1148943128a235c46d8927120e057c64a807c997329545268219110628544728963197133663418666997300940118cd7195629424b5c8ed12d5324666c8cd714a1016602c8a6501ee32e46484ce18d82337e41a88c099bb1b5466dc83d012132e66628cb8998f20244344cb994e232e443c870b14da1e0c52e84d70c36183265cca710eea086465c4cc58efa331c52e49478c36331202cc21f149a0864094819501ee015c00180011472016452a810b122e246c46b88df124e251c0ae815f0452228c16782cb19ae29441808ca312c223bc4bc8cae99b300940118883142a289c4b1833299af0c441d4837880b3299410f8a4d0252065407b835706b2016453c8cd58f5a323a669c8eb13693346013802500421cb44ed89dd11de2394502899910ee13d42ce8ccf897a1832666c5cf1997278450189b2999326d465ec9d712d132ee4cc8bed944e26ba4aac3b71119119e613896680b32994013802300b221b44418a1511ca26bc2e78a610b62184c30586c10d6e2a0444d8a6880b329345328cbb0432290451c8cbd14e2089c6648a5d11062864474899b00b231dc5f640598042009c4418a1911d2266c27a84bd142623bc502822700b2015c0018001124e) (ReplayFast.packedGroup 6 0x1a8412b4bf78b322fda6a2c23b04e508fe41c823f0ed9350e62285349a13137c6844d418aba01cc34e88169a7f15642594d3d8b76137469e876b0c2220e441b811b012134f600d84dd0ed61dbc41c82449a7718745cf4d398c6618745be4d378ab212e269ac83910cd34ce04f80a315ca18743784d31807a01043088aa89a5f018c03280a3102e21a2696c80915d934ae3ba802d005e297c3c087871a5329cc5378d278e161d0a692c39b008604d2691cc0b17061e1c5974c0b8ef21dec59246938d26302a690c83b0b22219a68fc6350de1347626a876a9a37166c3794c35986a220a68cc7950ed9345e3cb88689a2b166c28c4d1385ee219a688c8691a1f0b7442f4d0d84660de2685ca031335342641b876a9a0f1e5c3b64d0584820de2681ca750fca29b2680cbed142933fe4758a1a99e70aec0394ccf8772222a65bc3b9111132ce1bf888a995f20bc4604cab9462276a4deca17137931263ac8c4904b531de60d85f0989b28c44dc4bf598da276a085c7750f261e7c5fa8a708003000453c83a502152fd66578a6c933b233c4ce8a7c8797082c3d1874082170f2c0008a79004a008c01088cf14fa2674528810b14c232e44d789b511ca23ac48f8969195604d2085c99d14a2009c01280230d2e22cc45783f30fc620243fc833514da29d44b386f902152676521801f133a1a6c34e807317c7204452ec41b11612676521801f116622bc4a2c41d08362fd2486c4c70ea50f2e0008a79074a299407b802300422514540890d026a06d436083cb133a3384538499d91061df43258a5c928b00044668a7889e3167430843cb8bda298436080270046008450a8a1911ca23a44d7899b09e20f2a486c91f1246239447589af1436220c1e58ce10c3629c43be8a5c89e3186c2e785d314ba167433786110dde12f42c584f091c72f8c43f446380fa238c48643cb8bda25145304001800203fc52a80f70796118a4a7c3ff07a524864f38a31132d118e07b800101fe295407e8463004a008c3148a61196e294465c89b3136a23a447589e112d20cd419983f308120fd417e887314fa29645218027004a007c62688b1116605fc3f1855d00e61cbc40a8a6c88c7295449081b5128e2944013802500460084445888719a20ec43ba8a5d149a118c12f894b129e23944758963135e267419a84f90812162c53e86f30cde1a5c2e98a6088c71dd4012802308c60cd44b387930f3e23a45388a6d13c232ba490c021004604d449088e91336253452a8027004a222c4438cd107621dd452e8a4d18ee13d412d825f05de131c659400181ee2994000861d199e2a0444d8a6919d316e4674400199e6299430e8000821723a44f0872e800303dc000810b14c9333e5218a3b0d82183c44388c5118231443b081a30a05042e6678a61110e1dd43d58a5d128a009c0118021135a26bc47788e5138a247c4cc813509ea13e40da84bd0b16183c30686f30d4a1adc2ce866f0215333e2d88c610c1a160c2f68a81110e28ec6674cfd88f6138a4a2c0270046251267dc16907e133e6405807292a323b44a84c8b87621eb4446410b8ca229a2001cccd18d1000600180f7000203fc52a8c8b021629e2657c027004a133a651c4af0e7d2fde405886884af203c5fb410b82a600940118021074a04d448f89211246239447488eb12c6253450d88cd1502220c12b8a4d195e29444678ca302160ccc53e8a5907e60bf462642578eea0094010877f0f121e145388a5d14da20d4385876d0432095c176859b10cd32be1888a431476335c1d48237195e0dda66ecbe912c90f2e1bf802700420e5c1d08a51149a31f411d888914e21dd43d88a5d19ba131c1e589ee99ef2fa44d84c8b81ee000c00080ff14aa33cc6454cf18dee1d4a66ec775043208ec3d887a714e2297453684c7196b1bdc3ac4c8b8046008409a892111d225344cd8cb514a2042c6458cdd1501330611d876c996b009c012802118fa0eb410c88890eea330412d8cb514b933760a983f319ba29641fa8cb714a1337618c844507d5322e0a988cb14fa322c52c8cb714a20fd40854cb798fa086465b4c8b863231341f9841502162942493cce31295000600180f714ca00041d289269473161443349278046008409a891f11ca26bc4668a8102a6322a1e7c6d302bb211c460410b804a008c0108135066a33b448f405791863374462400194f2015c0ca800114720f3c1a8810b122e235c493815d14ca000c6798cf099eb0b940484cf386fe0e846738a4c99e3008c0108135123e23944b18ca314a233be30e89469983009401087750f623302676ca2712c533ae3be8882928b173c4a2859d14d233a635b860a99cf1eb44444ce59332338e51389dc99b72fe44a44cd993ae248a1e7c3cf14c933463d58886999f232c53e87ab0f261a5c271847b0bb9331640d875c948325b45188984879f29541c5800301ee008c0108135123a247c47788e512da26bc52083cf19a229f44678a79199e10a41ad8a431476009c0118875060e3312668c42914aa054c013802319162a04466835b14f20bf443a82ff060e173c5288a5914c210541f78c6105c206c422b4cc58b9e29645308c3f0da631821e7c0f706ae054c1e7891f11ca26bc645c02700461b042f68a61128a173c2e98a690b3a19bc3334a41923a23bc4b68c8b14823312667c8cb1501))) (q (ReplayFast.packedGroup 6 0x26bc0f28af50df201845238ae10b3e36943228c571b3a0d2c24e80c515ba173431a80ef014a367a62bcaf5135e281c0548acd03e207a40f98ad11b2a35f44ee8af90f0a2b846d286f90b3e19140f28a851486024c041806500c2291c4678afd1b1a2b246cd866f1b5e0d3462b80ef092e006405280b7016a002429b88d111a623dc02f86751b6319ac5744d9b9b4a366c2e684971b2d36be57a89dd01522b340f98ad11b2a2be43c28d7d0df2281c570859f1b4a233c57e841515b2228443b830f0cde367c6d6c7291b4f1f8c4574d9f8cde07a40f88a851486028c04f8093092e002446888d311ee017c33a8ae9119a1bbc35d8b009b1b05141d5834d1b1a2b526becae50c3e2b946ca8af913ba2bd437c8d7d15c2367c57e87e51b4d367e4ee80a9159a07cc0f881e91b2a2b946cf8d7d15c22b2457c878515a226bc57a86f91b5a0d0430d8add1ace12746cd87e30cde22d26d6c9dd1b2a02a456681e503e607c40f48ae51b3e35f45708ad1135e2b245668af90f0a2bd437c871f0146028404f808100fe186c56e8d67093a1f8c6cd866f0dde36b46af88650c021b0419b84150f6611541e1876306f936b61a68311078536ae24785e49b53088c3ac4da79ace186c56e4d9f9b3e187c5644d9f81522b346ca8af913ba26bc57a86130f0a07cc56881e903e207945708da51b3e2a2452380c51b2e0d2c2368315062e00726d2c6f90fce127c3944d9f8146027c30d8add093a174c2e7866f0b421bbc35b8ae89b371be439485d30b961f9c6d24d9581522b340f98ad103d207c450389dd135e079457a86f91b2a366c6cf8ae50c42189430b8add15922b843c387290fc61f943f38afd115e19bc2e985cb1b4b168c6cb4d9f95ea3674570862d15ba1e1c6cf4da38f2622226d0c96d146224726cfcaf50df21ca43f187e515fa22bc34685d915d20d2c2d386449b3b1be42cf86450b9e03141a54d9b95ea1be444283ad15aa357c394878715ba18b43108ae115ca167c6cd4d5f814602846af4d9b95ea1be438f80a10b9e1914062834d1b162b64697c4151a5d36566ca8d998c662b726cbca851486024c06480d117f9365624e8d938c522b826c8c1e1048d363e3c98c809b1b105456c8d8b91420c1c43b464585fa0c4c43b88a115b102a60f280a1013a02a45788d8b15f21e6c1378275043208ec1bf83b715aa2b4417f864491cf188430b8add093a2b82322ca0713ea2bd437c871f014602846408d2f10ce21a458088190fc6226421a87c510ee0d6c28e859d12e2239c51a88bd0d4a191457486870cc9362e0548af10f2e36266408d7a9b0f17d427681309b0b288446a4c01980201f26c0c0ff0be935fe09988d30372244406d4d7b919a2c02646c0ff06bd2f6e17f835c81531d244d781e515ea1be405180a1013a020c0408c8d01521f8c3f287e90fce1c9c432886915fa206442587ad0f5e2be445888af1af609ac10c875513ce23bc509888317b60e64568838d074a2b545648d7f0c3e2b842cf8ae497b719bc50389af03ca172c570868d17b62ba46bf889f15a20c9c43b4d7b87e62be456e89af191a093c50389630df20dfc1328883142623bc4f387550ea6071c26384c115ca35ec346861915d22b2444f8d8110ee360c56883a9082a2b541838ad89b070bf417f830115aa2b64222837d0c0223126c0ca851486024c43a85af0012234446988f7126e017c0fb80cf066135ee3378ae10b9616843438ae8991b0794050809d0eea1ddc3bc872504ea2be456e83b70c5a188431c8ad115c22b94564875781a63232054c74913ba079457a86f901420274394848f1af62b7424e8ae10eae2be4054837f04d62f6c6bf839915a135fe1bf8311069603a41d28ac897b70dfc0408a8915aa09341c3839303be2b445ed8ac881532bd437c81e5091e35ec56e849d15c21d5c57c80a1013a220c50988ef13ce02a413582191afd02a657a86f903ca123c6bd8add093a2b843ab8af91106284c47789e712da124c38f80a3014201940318d811032219440b80a91aff35fc3ac4d77950a290c049835b06c2072c18580fb17dd02a640d8b01103a207c40c81e5038e02a46c1881b1aee2c026c1c08100fe10a42278d8315a2105418988b30bb20d326c1cad5150a290c049832505fe0f041ae861918662b92054c24f12f6258c5428a4306a20ea411488c315a2250c214844511ae2b6446a88a106020fd41e9800901520cc26c0c7531aff131c6bec61315c91d5e05180a1013a185c31887ad15ca2b24433826f04ea131c40c821906fe0ec41db875715aa2b444f682ff01fe23a44b9835e9af71d2405180a1013a020c0408a890f5e219c137851504ea206410c84bd06fe1d5c4f388ef1426220c57c83b10c42093400d84e89af30e6418083f5065d35de40c88c29903028c0508c809aeb212c4324d73906a21926b8c8f700bd35be05180a10eea21a26b6c59f1ad7034c2e64d698f3a0e9c5664d678f0612743944d65999a1ca26b1cadd0efa32045784bff91a62ffa6b0c4c70be135766ae8a1a9abf1f8c4344d5d99a617326adc0d30661356628a8adc9aaf12743948d559996172a6a9c6110c16186c2714d5190fe12246a1865b115d353e13c827d0ca2193c0ab815b0a46147c5fe4d4d88ce1caa211c47d0a9a12e2210c42300da10826a5c5b30ccd352645988b11a8f) (q (ReplayFast.packedGroup 6 0x1ddc5f3c87717ce220a697c71d106a315e36c88c0920b1dd43c9890515e1235657a80a9068a1be4093833d11a93046120877297d309043b7498b814602743ba87871ab1235646a8ae912c71a1c45948d58146027c041807f0c7a23542ec86130dae1bba46ac63d160203140948af90e3e028c04f809d010601fc0328061148e2b8407785a10032234c25c8add0c362b9436b86a90dde19bc2e689ad136623bc47489b913c217c439584bd0eea1452094c61d02522b92468c5370cd90d1619e87e315ea1f944588afc867b049c0628af50df2028c0508061148e0cf457c88d50fc61f9457e88d1068a0d044c58be91426285447788e513ce26bc4668b01115e219433785d9103220d457080ef15e2173405b80b30ea6167c2d084bd15ca329457448d1867a2be41f98127018a02a438f806300c2291c56880ed073e005c19a821512c6239450a88830eee234457848d5867a2be41f98127018a02a457a86f900c2291c6088ad101ea0e7c19a896711d22784395878311a9304657a86f9068a0d044c5872b13ba239450a8be9874a220a4c5c0a1013a1dd43c282751599234e6b3849d19990cf609380c501522bd437c808300ca018452388d315ca185c4738ae101ea03bc19e8017003202dc05a853713161cbc4f088e91366173c2e985a10cde36c24c5c71f014602843f188690f262fa2469c1270e3e028c0508061148e234c4c587e310d222bc3c985d901ea03bc19e8017003202dc5f4c71d10fd262e06280a915ea1be409448ed91da262a4cdc79315e1241626388d790361d4a469c0c501522bd437c8afd0fca04a6319862915ba2b842cf849d199a1cba054caf503ca02a4472891f12de27a446b8af91336241456681f315a204a4189834b068e031420a861d15fa2b9431b8ac90742315c07b80ff15aa0ddc222876391962c0209dccf7115504a637c81e5120a2b340f98ad10146028456c8be9018a18745728129159218c431c813b15c22b742cf849d0f0e173c4d689b311de23a450289e11b161ca456a87e318fa0864432888910321d8c4694129959a2b645f480c50c3a2b940408a8900c2291c09383a118ae03dc07f8ad518fa222431480ef002e04a25f4c1e5013e02741a582fd06222b541c4842b06ba03dc0a48ac91b7230424cdc8d715f202a4472896f15ea0dfc4cd8ad1075a0ee456a8ac917d22b64215830706ba03fc608c61d15c92fa646b8af915ea02a4472896f13362b441dc8ac9075a2b541db8acd110a0dfc48f81e506262fa457280ff18ae0314608834c98af04c40218d9898231c7c0508d2e97d3235c30e8af8933722141bf81e50df2028404e81f3159a0ec41dd826f15aa2b2410c82ff06be0d6c07f8429086a2b94580861711ce2b8446280d30d962ba42d08c630b9e30445024923860e0d72482c0a1013a1eb413a48f791562fa44ef48d7815223944f48a1503ca2bd437c80a1013a2344578877711060dfc1d283a315922b34135861f0c6a08645728add098e1d62468c8d711060dfc1c683a311a22b5246bc7751b11234656680a1013a08ec135419190361d52054caf501522b346ca8af91afa315c0c888d10c5607cc5688341066e1e141bf8883142623bc4dc89dd03ca1be4051809f01022a240318a470786233c57e84150532233458086970c4e1bbc4578add0d4a1aec3f18ae90e52169c24785f10bca131c43c85b70b6a2bc400e824103c5234e3aa8af091a3365457c8d7d01522b343c2819106fe220c50c88e91336284c477896d18ae07cc5688a0703ca2bd437c88d1159203a41d5862f069a2b5456e82fd10fa0c4c3228ad90b4e10ac4678ae906ba0d6c57e85ef04a21a346d584f491a3365457c8d7d01522b343c2819106fe220c50d88eb1246284c477896d18ae17140f98ad103d2281c0f28af50df22a1452188d3069a0bf4188864515aa16a42d580ff06be002448282511afe2342469cd9515f235f40548acd0f0a06441bf8883143623ac4918a1911d2266c62b81e903e2277457a86f9150a290c04980c5120a03e446b81350372189c56e8bfb0012234446988f700be1f9c6cfc49b0e512fee24984bf09e9235e0548acd11ae315a4a6c5a917fd24161bf813111af010c46ac62715b9064662b8d9515f235f42f480a9159a1e140f98ad103ca36cc56483a71106284c50d88ef11d625b44918191068e0d3c17e8311018a2b5407f835f04a204c20c8cc571afa365457c80a9159a28945038af507e6367c0c88afd11261f9445541918f0a07940f98ad10bd236cc56483a71106286c4758923143223a44cd894d142623bc4b681e90df22a14521809300fe2a2420a8ad9114236bc3138add008636e41a580c501c604d4098811f032203fc56a8bfb097e130c00488d506f2235c10c890504ba0bbc03e4bfb80861e1427a84f70a822fea6dcc2fd06222b546dbc0ff1b6b10ac1ae4d9f81522b340f98ad11afa315c6ca8af90f0a281c4ee8af50df219bc6ce841515b20e8c4508883143623ac4918daf1b3e36b26d9c09f013a01fc54480e90696052418b83110249367e33781f315a2079424785471b3e03140748bfb159136be2d5830f10ed367e1a5887d0bc936764678afc9b1b22fc4324bfb874e07a40f88a851486024c3138add0086124c09a800903722fea62bcd9515f235f40548acd0f0a07cc5688a0713ba) (ReplayFast.packedGroup 6 0x2b84572859f0d4a19bc05180a1013e027432c8ad101762be42f982651372031406988ef159226b450981510b960dfc24788830eea146c56e877d15e2219c41a8d7a81772b8433786a50cb22b4407b8ae50b3e02ec56480d3183902ee568809f013a018452380bb021a0ecc0798150817703dc5708ae50b3e027c04e807f15122b5409282ff002e02cc05c80bb02a20dfc1dd8acd0e4225d447589c10be51c86040806306be0d741118429086a10ac5788b0115b2230c1f8883f052d196604f809d00fe2a2432c872115f2251c09183b902a11c8607b8ae50b3e028c04f809d00fe2a242f989b911de26b450985cb091e1c84091815106fe0ed46c64721891e1c8418b8019021a2b246dd8d6915ba1274576834b04162b346b7c3a71add35a6051809d01062a2428d85130eea13a46b488829b77028c04e837f075236364418acd0eea1e2428d8adc8e43027c04e807f1512047c09283ab02a1196607b8ae5018a09962cf8c1c81832b84572859f0d4a19bc051809f013a020c03f8a8900ca018452386590d461b5c6dd86d901821c8413280f7017a04946de801d090a11fc2898add1b1a0eac0a880c518393636570859f013e02746df815106fe0ebc1d98acd15f21e2444185f31aa33134509426595c221f46a8837f0146027c04e8a89148e0994564814b018a02dc6df8d7f003a333c1da89af090a11fc57c8acd11ca144c50a8add1adf1e24441426595c221f46a888b10b3e1a941328d7f018a034c568834d1ade230c1f58ad906fe36346e38ad5138203fc215830711d625d41ae4d6f86fe22c443e86a50102018c21488bf1ade270447589751b1a2b5407f835d1b320c1c14b83ef15b136360318a4707522024108426595c221f46a886a51b1a26b447789b90b3e230c1f58ad91b8e2b441fa82649b1b26b447789b90d4a22fc6b7c87915c2167c051809d00ca291c2f985f101fe12f456a836b0ee62bc42638add0a26146439d847f097135462cf86a50146028404f809d1116053c57c8ac9074a33fc6bf89ad135e23bc47289b9142a370c44188bf0eea219a67fc0c501a60d2456847218cb2030403280610db21a8c03f80830dae36ec574887d10f22b84572859f0d4a19bc4568d8d19fe2b246de87211116370c57c89b9074a23bc5098d6f11051c864618819010635446e289b911de26b43908d6d15a11c864dd88e5138e167c5428a43012602040318415067e2b6414a88a30fbe2bd46a788a31376239450389f5137223bc4ed89ad0b96123c3a28aed0df2318c3e3830d0e421fa46cd4dc591860fcc2cf8081151209946e28ad09b8f02045448dc58be603fc56a837d075220d412342658b3e034c6bf8cc904c9030603f8061018205b26e1c37715aa370607f85f284cb028c04e80811512018c1bf833105fe0c042f88ad515b212f41be83f1052e20fc5788247098e099428c8adc9b7b01fc54480bd023d33fe43c8ae115ca167c051809f013a01fc5448063148e36f46df814b02a203dc05e812506fe00741d783b3090a11fc1078af90a261d1456e8aed0be61e0c4e08cff110536f6572809f013a01fc5448dbd0296054405e83ab024936f62cf809f013a03146de4d8d814602846c64dbd9afe0d044d6814f11de03dc6de4dbf80c2291c05b80f29b7b26e42f94dab9b560cc26ddc01b002e196436085c29b73020403f8415128e113a6ccc0a3014220bc3fc88649abf2bd437c80a9120a357c39589db11de28144f38355067a1c7c05180a1013a01945238c8110ce2bc440c8753097a131c56e862d0c7214545708ac9097211fc2cf80d309022b44322887e86ab241419e80a915ea1be458088990c6e18cc3148ac915ba2b84069859f093a31a456889db13c223bc47489b9140a28bc4d988770b9619bc1aa4d938be622f407b80ff0852364a1aac0a30142027c43386ef10321a9445e85f308520d5407b8d9398fe2b526bac3f3065d24160548af50df2364c58087ab1aea2b7439589db11de279c4824d958d761bba6c9c0a915ea1be46ca87ab15ba31a46c94d9593b623bc3d5879315ba2bc46ca859d0b3e169c5708d9915d136ce2cf85ca9b6320643a94daf814202741d88d449b5731344b0433d8c660cf26d3c5c102d50cf60548af5067a2b726ccc63115922b7409480a90e3e2bd403f806500c601845238d99102e1a342f288b3096a11f424080190cd621fc1f0816a9b331be405180a110d221943d6879310322b345788043098e1d4c4f388ef132e276c27a872b091e1f942f2868d15f935d605180a1010602043f18d5f0f2635d26cac4c715ea1be44dc89e70be21d4c35288d3903223022eccaf501520cf619e8d92868b0ec41bc433d8df21762094c0a915ea1be4062833d159204a457083450c4a18e45728add0bb3167c24e85cf136623a44f0872f18d21dd46af434595ea02a419e8ac902522b8406286f915f2187c31a8ae515ba167c3c1849d000504a6062812915fa1be431880e90c5e176457c8ad115ba1e0c1a28a1511ca27746d3872a868b0e6444141298df21f94094862b15c104a60948af90c3e18d45728add0b3e234a19ec0c501522bd437c8345067a36740948af89b130edc4444d7f8b3e17326bec90d15e134be50a888291ab30dc395433d8e3e049c19e88d500c2291c45985d901ea03bc00b8019016e0c5c697887e9ab3)))) (q (q (ReplayFast.packedGroup 6 0xcec43c870f0e6a354c1b6834a945f26d465e833091c7202405180a110c90cee5238a8911621d1419d820511c526e63c1849d0b96266e61a89ae81272ba405d806100ca19bc2d3809315f218a431b863315c21a8c5648add13362bb424e85cb135a28c44dc89e7145e33fc580889b0d5209945788dd50bb320646c98ad101a620b42ec4cff9182206441a8af1098e03046784c3381fe0e2c6e08435183b36ec1ae499b81262be403280610c521a8c3198add0c6e2b245708ae90b4e020403f866f183a2c0444d86a918662b444cd8ad508ae03fc1c58dc1086a26ec4e08a2713ae271c4ba865106ba054c17e8307000a2b624cdcac90bd2020403f866f075a0c44444899b018a33fc1a584150e6a21fc22a8dbd18fd30ce0698d7f133626b44d78a31144e26e4517891f1b8217c456a84bd098e2bc43858daf0ed62b3440c8d2508c222f260ec06500c2024c57c86290d4602ec46284290c6e2b24570866f183a2b642228ad5071630cc10f8ad0998f005c00d85c2986703fc06982ff1afe0d745fc89ac983b02ec462808100fe19bc1e3844f186635fc4da89d712d23074568839707ea0c041984c3381a62b4460ec3ad1925024e57480bb00c201943378cc70d521a9c3558b011bea024c3514a8587e622c2521c6f90e550d661ac875a8127024c46049ed86ba30cc1ad4907871a220a049cae10b4e027c04e80930c6a2b746f2890706fe20d46be8af113d227b42638a27140626bc4df8d7f1ac617d2483cadd1bca220c50c8a0313da35f2237c90700f9024e40c8ae11102169c2f48a85014602740498a43159218ec1d28c1d142a28646cc88eb106a133c5138a0315ea2bc44d78a0713da35fc2e58c630ea61d54064848f08de12f40e780090a2a23643d78a11159a241c110807c9beb1a5c6ce4d7d903220d42678d7c9be703fc6f8c4c70be9366e3c5873e998f331c6bd4d63818a03dc0a44cc7814602840308065198e366c3ba88eb0d46189c6b14cc795d2169c05d8d9d11820e945648635198e2b726cdcae91b3a169c4418a13146226e42f884bd142a289c50389f5138e26bc4ee80bb150a028c04e8093148619bc34b8ae10b96123c6f88add0a2a18d45648dc115aa23044628819105e133c22287a115ea318c56c8aed113e353c1868d9b0fd21f1a6f8c5a71182331e40c80a3014220d42678af1098e17c44df8a0313da1d4c3ba8779198d23ae05180a111d537a640c88649bcb1dd43be8c8115e136c62d88bf091a300640b488d08177379457e80bb11df233c57c48e98eea220a267c835105e2bc437f8af4817702ec26788e58c52222a267cde515fa02ec31480bb110e1dd42678ae50d4a1a0c57485a711ca2b544a383b115a22b343c987ab0f3e2bc456e8aed098e1bdc2f889b9137e23bc47489db13da36c46f448e5912a169c3ba87ad0f261eac3cf8acd15e22b745768223098e1bdc3ac89e913da23944748a07137e21dc2fc82ff01fe2b446678ac8988f21dc12d8c471409133e3608b011bca133a6f7c6f71b5137b618983ea9bd703a40a84de98146028444387750f2621943cf8af10fc632ac5764de78766053a6f2c6970175378e37f87529bc30bfc1974ddf8852230a6eec4bd1b6135de0628d769bb70efc07483c29aef123c2f14cab83e6319a4b6ccab12d902ee05d86c11aed37660f9872c9baf18946674dd5814602843c988669ba71f8c3944dd18b9631b44d64dcf8c4222326e6c0d30665372e11187549aef2c0405d8ae10d4a19bc36c86b715d2168444d8d7b15f2222c4438c7915e235dc568879f1b961eb45664dcb95e22bb437b877503e61eac56e849d18d2276c4f088ef11d228144d988770ba20bfc0698ad507662b2203dc22310ee1d5403d8a069b9328d44b8ca1712e135de1bf8947199e0edc56a8ac9159a35dc3cf8aec9aef088c21a87751136168437b87ab15ba127402185cb135a26bc51888e512da27144f3894b0c9e1d543ac825b0ad6209c2608d769b8f28d44f5ca1713d537160f9832f08ce31a2663ccc715d935760698d5d1105370e4648af89b7f20243a041d980c6291c0ec820e9b7727044eb89749b1b0d6c5038a2712dd35a600b80190e39306e4dd8a27140d24161d68ad0867b1dd448242658b3e131c24e85f11836172a060c7750ef622245668d9907760edc19e8ac901a62b4205dc0c115c22b942cf86a50cde028c04f809d0db202ec1328af91ad230745098a1511de23944dc89af0be235fc2e584bd018a123c0a5851315922b746e080d3098e127456a8ad115e22bb4188870b10fd307646688cf1602307457e4d69813e02741bf83a5029e2b2260ec0a30142220c475c77510ce21a441a880915e21ddc576426584ca222a267c8cb15f9099605d8ae515c21a94337809f013a0dfc1328ad1099e2b240a583b30776031456a8acd05fe221c5708ae513362bb40f9833312d223ac4da8d7e9337167c3d2878d15ba2bc4263872198ee35fa267c26515a2167c0698d7f135a26cc47788e9137227846e08ad507622b3444384cf0be119660f98334899f266c3ba84bd014602742638add0f4a144c576848f03e6133a132c59f128e0ee41db8ad515922b3407f85f3137226fc47788e9135a27b4443826515ba1e7c6108aec84cb1dd4051809d0f4a1e645768af10dee088c2e58759091e12f428940bb81ee) (q (ReplayFast.packedGroup 6 0x16cc34688b31a96199415f817d188a01ca229c1ad03623182228c453011611425f4c71717d138b62218c509c531a8434f80729aaf1a6c34e807299eb01bc038841e98bb0d2c1a3818701dd236e62e8601805e1d0a2ebc6f71aad015e3008e2519ea175c46d8057007a00fc0428087147e2a5463e850313e633fc45988b11a921f8c3fc881104ae06244048a3f00262ac4108834d05fa38a270ec3891c2f0c1c703c42b06b5140e3d68d8880af38ac30080570a06358e41e8d909a63281c43b45038c0238ac67a85030121339637f8c30987f07fc3a049e199ca13d2151c22305461d4a46dce2b0c0217a436585b9118a23046578d31107a02440d481ad0cce19b430886911c39175e67a8e2b1c4a18042f483250bae1b2c2dc88c5118234c461f883d012211340d68d628baf33d463188db0bae2ac44dac79f191d175e715860100ae33d463188db1c5638943008c3f13c2175c30b8625116622c43378809176e2eac5dc8b6f17222c4c2d086ff0602034c4da85cc99eb38ac300883519be31e43c988c30daa17fc3b88ca3807e33d2631c82f1b21236e7158e250c02383c6318617110e328c4f087750f5a0fcc6258e0711b6385a631ce0f1c5638943008e2d0fc622bc458866f0bae312c7038e1715422ab455c8aa5093a16842e589b5936a318c4eb8a0c9c5b38ac71286011c5a38bc625c83d189538be7038e291c2d38b630e89e09c571b4c61c4e299c1e2ad45508aad15722a943bc88e69c4f0bdc41e886693c338942eb88b110121fe43f188b30cde180463c88870eea1eb442688c111861b2c36986d5194627840488ab515422ab45488ab915622a940f986ff1b07168471049e18852112c6c68d831c1e2782651c5b11a922b66015802f0bc5278656c8ca303e61cac4f08a0313660fd45b48b6716da30862d08c209b072dbc1fa83011b0538963108cd09c3b120c29b45d79c3a22b466a86011b2220ec41e8e07105e20d41f98e2500d20aec7138015156a2ae437f8e2915621e7c70f88870bae34fa714cc0b11b5389e04886d5118a140e0d181ad0a05236e01e80411542236c5484e259c3a062c192841e9c4707cc710c49d135d387e3cf87469c3b3644457884d191d386e22688c49c0f0bf418082ff1c3536e615b841e9b231b0446048db872a371446d8aa49b1b0c0417f8b509b07328c5db8bb917222d6c5d58b2d04461bfc63183811b19328e7078ad9072a38345c98dc517052b667078b2516562cc44738b2693bb16c430b85e091cf12746318729184e282a300c5e900c2018c05080a31a6619146cc88af11662bb41f98d8315b2239c46088c31baa219c3d6841f0bd234cc459808100fe2a246dc844f110a18042fd831106f2364443f48e78fc62bd437c8835109a2bc4444888706fe189431088e701522b2456e87790e5e27744f08a271406252c4b389e715a20edc1d68acd19462b526c1c5e91a6622cc1f988af0fc619145768d9915ea1be420a8ad11c0e2134444888706fe185c312862111ce02a45708ac915ba1cbc0698d8313ca25ac1984e078c8a2bb405180a111863754433844515e21dd43d68ad5159a0bfc1c08e0c9b070bfc180887305fa206441a883b107a386c69988af0c8a360c57887e315da086424e87791c0e1d5270dce1b1c2e00f401f833d1531385e0488c3f1c2d386e54e8b51012238662268e178daa2312706c1f31c1a32aa70acabd0121384e0d686109ac7358c3084e118cce19a424485369c1f1bdc37c8bc09b1705f43354c1b9b16306c6e04927924e096a481ca1f12053836233832e9c1711f429b4e098ea6381e5fa87289c0b00ac0c382569b8721dc60d85f0928b29bc4a28b449b2f00ac01785e4944b02ec5788a2519be2c02512cdf915fa024c6e1410780fa041c48489fd1235279e180832e935f172c665872c867b11141be42a3985e0d6a0e8c149159103060608d5e8127024c34380930d062bf4699833d0176028c04f866f15c21bc431b863315922b74578859f098e279c57680a301421e7c43488670fc61fdc40c8af50dfe22240e88a27137627a42fa875301fe1e0456a83b11599074644989af144a27d450385cb0b9a22ac3e38877093212440e882a31b2d279e05180a10dee12743bc85cb135a26bc5188a2713ce26643a984f51032010c56687ad10cd380e416876a867b0cf43c980a3014220b44334e0199ee172a4d8ca17136137fe41f88c0867b1e4c19e88869bfb0c6443f433d9a660cf46fc8dfc93bf285c4ef4dfd95fa028c0508867106a1d8a6fcc68701250cf63c6833d15d934ce6fc8af9017634ca3ebc7d70cd9376637b877b1bb136c630a8db09bf71bfc40d8dca92ef26344bb4df981261a1c6ce4df786fe05226fac7d707e1379605c83ea9b7b131c6c9c5f10ea635f661689be9ac7138c00c801b090e354e191887e99ff10542274cbd8146028440c88651baa1fe4578881b15e9328e111804304b530d6386887e937312f42f848e38a6a1f7a39ac7a11945191640480a301421e7c4344093812602ec267c0a3013e1bc219dc5b10c11024e57480bb01460284040807f00c22a2404180650cde024c5728d330c26186c30f8af915c21a8c56e8ac90b420e944dc8aed11c635ec6f288c51b3220d4267880910d222c457a88831aba28545688a27082a26bc503844f0b961734322848f018a) (ReplayFast.packedGroup 6 0x1fe4457499395d20054008801313891286250800913253ace4b08a6a9d6325dc1ad4eaf86022642756c98d18a6353c3e342ab8fd20aaa755c3b311113aa644e88a317693a9e2b58bea923324642374ea590ee25ac5354ea3893e172a750c52711b2268274fc3a307322c7a74ece9d07220e7459c4e9d963e0e1c5904a6b87ea29aa74dc89d11362db274cc30706b50a1614287dc9d2f15e42c185189d2b3a04243860c9c6f0a4c71b4e9388560f4a748c0ff0bed3a3e5af87e516b53a360d5816c9d172efc3c28b369d1333e403984b10e893a1e17182e703c528c6047857f0fc228c414a4e858f2a1daa741c89711262dca740c041007a1832091c1af024539fe2c184e89cfb22544498bae83231bfc0c84e7b979a1f945df4e79835605aa094c12915d939de70787e50e5139d650289d51ce71be43944601805a18026f7cbbf166e2f1c6f78b649ce300b4015834a9cdf1c6c706c31510fd34f644b889116f134c60d7811e8a2712ac2894ac5835e0492560c7150ed5013e04e804e957b2af4590838b16052af61d08389160d2ae6005800d06452ad65ad8a8d16712ac658880ff16b12ab62f181890bb92aa608c8376954b225444b8b6c95430ab43ed4a87802e0c5c5434a9d80de05aa54cc02d00560d3a54ac041007e1dca2f7c9910eb217bc1af4a2783ae289a548cb0507662ce2546c1f318e52a265ad83b316252a1e0718a7f86960d2415d821094d70c041ca8a3f83e60cba51dc533091928c63ec82b30fc1289e157820e944307c46334a1f8ef6383250bc7151a790076533801c9423298c5084a0f94ae283a506ca7f1419282e53d8a0a94132a0c5044a0594ee2812501ca5f140527f652989fc93b3292c4ec49d794e6275a4eaca6f13a9272e52789ca938f296c4e349c594d62712048ca470121270652389c0934b29144d2403b805200ea018ca3d0061260e00f8982809f00a4027404b8052012a026c0290099011e04a8046808b025402240478066011a022c0330089024651f8090802b0054048401380260242008c01101210076554801c94232a9400e4a0f95320072506cac10039282e55e801c94132b1400e4a0595720072501caa1003927f654a801c93b32a3400e49d7956a00724eacab10039272e548801c938f2a7400e49c5955a00724e0ca8900392696543801c810f021c00e4085810a0072020c041003900fe01f801c807700ec00e4031806200724c1ca3b00390226044801c807b00f400e405f9306017a004c983001101f64ea807c91fb27f447e48e193fa238246ec9fd11b924f64fe893c91b3284446c493b942224ea48cca111231244e508891291eb284447a499f9442267a49cca211271254e50f89529283287c4a0492d942e24b24c8ca271a61263e51389c692f7289c4bd490f9462243a4c6ca31138906764c6819c930326344c04925931a2492484c9d7121102c64eb80b092bb275c4e5495b93ae270223cca0308f10aae50182aa90ef283c43b492f941a21da496ca0910ed243e50288769217282c43b470993b21c222b9c9a50ae511e64c784789213264423c42d592ba0b52155c95b05550676497819c920324b40ce40b1921e02c203ec90b00f923f6484807c80bf240402f48fb91f6017a470c8fd00bd0026470800891bb237400448d991b200222ecc59f0bb1353e4508d4e91cf1be44734dc58f0e3712704c6f71c11175e3bc85d69a7b005469e4c2b806e30aa6aec39f1ab923462e088d0928b20244a24cc58dfe3312722c3bb1c8938b60208e2c9c630c6c718400586260012655c77b195508fe38b823e98b7010462d4109806a0422179c09905e506ee04b81ba81b3008c06c40db8046036a0fbc02503ed07e601281f8845700dc1154229806e08a2117c037045d128601384a098b31c5c62c40478042011a022c0210089163604d858c81af008c06b4c559126315267ec04119f934fe0178d3e9b5f1e6c6d74d37805e34da274c04109d1138602084e089cb010427244e78082139a271c04109c512de01784b6809f00ec02740ed805603b2078c02b01e103be01580ee81e700ac07942fb81420bea0e1c09f0385012e01d804a809b00ec0264c518082314208ec03d0239047e01e811e824700f40914121807a0482125c03f0495091601f8244824b00f409244b3805e12ca07ac02b01e9085e0168216849300fc124424d807e0932123c03f048d12e601784b8896b00bc25a44bb805e12ea10ac02d042908460168210842700b4109420f805a083a705c54d1c15108e01784229cdb1e9c4464e6b863238d264bc5310cc9281e5138a07192d39a6430857b10d1399e02485189ccb0e1461249f9940627e24b2ca1712c927d651389f49cc70a0c1754e61895a1d1a72fc5a7171939763fd87fd00e5240e481807c9cb70acc14b4e3b898e38ea6f1c4c71bc5396616982d106b523fe02f89d511fd395e3548e558b4e17c2729c8710e51394643e83ea9c9f21842ab88669b0b361400442c5858e0b141ad4e4d818a0cc2722c7b11c89392e0ef81dd07d1392614b83e89c8f03fc5864e458c722232721c76f04320d7a6e7c7b11b9d37961908de49c8316e443f4e3b9c761d4a71fc7a7111138f62d38b8e9c7721c42fa4e39895a1cfa71bc3f107d205f46034cf9901a33e271ac23b06e938ce183843d07a538c6120837c9c5f))) (q (ReplayFast.packedGroup 6 0x40d6007800d00161e4c3d687ab13ae272c79d8a5ea06701a40338313077240c62128a98a05f0354816c49f092e2ff2815c6ff1b2540a62bf866aa04f0c44812c319083d408e5298313138d3ece43e861715b11d8652d8a5705fa003c006800b08560e2c3b086a51b16015c00e4d8b948e003c006800b01fe0d744ba895b1b823c2c2d38a111b1627123b0ca5714b610ac444888b05fa21f4007800d0016230446282e9089e02340d68fb3003a1884308876109c53ece460881907161dd4007800d001603fc1ae8973185a337c65787ab13ae3ecc53b502183861b840d188c49f43184c7d0480383ea290a400c803100201ca80fc2230e020d7c08188d8a03b0ee480dc0e906914066037806d102d405e2fa8d7d9afa1d6280ac4c70f02010c3ac8921924213da22fc22301fe131c3c080431b0226fc4e18c19124a25dc12e813308be0d82809c7ab0a35133626584cd17dd404620d841d00e531ae45888af083610746354cf3916222bc3a0818b19e5116e4d689b717f224941ae845b025d402e20b84192015403e1ae900d92ee21da805ce2900e6156c457500983821bca803c59f01a6401651785ce89d311ec274500386ba305e60b896ea00310241984fff87d60ac41f84ffd98da1d527fdcded07de0b8472d4ff984161d027fac409072a07cc7fa4ff786ba0b3c21989029feb277c4b2872b1fe721cc1974ff1834a070a7f7cfad0e5130360f68c0c9c071c4c7014fed8dfa0c0c4c84feb875a0dd27f4c3ff0ce63f9e1988cc90b993f960d3811c859f0d74167835e9fc716a425f85f49fc308ec1d882709fbf031c18283309fbb10241cb896513be0cd419780cf018e21cc181872b0e5a1fbc3f8849317f93f6e35286ea9fb3004c00a803c9faf20b43b64fd5805600bc2f34fd38b261baa7e8c60d1f9f160c67e4fcd8666119c7a94fcb8962366a7e4c6a9173d3f1e23d84b29f8b16843284fc383920a841404fc182663efe49289c29f7b173c7ddccd3125d356e1cb8d5a9f7327742f186951f6f13fc23d84b49f6b16cc34185e09f67378c52f4f9d93d626f47ce4fb19992173a7d7c6c30d7e3c127d6cc2712153eae0198037155e3ea60f9825a9f4f034c6924d33813e028c69986ee9347204c4d144cf9e4607cc57540bb8176133a7d2c02b005e298c34b85e68177027c05180bb0de53e8e34b8fa18b6217824e9c039006a17d2023c8f1008d23f632b864f02b6055c3388bfc8d6b23f45f589d30d6a168447c84990ce2172a7cfc0d30b9d3e762638f9b8ea621c42f842c985920b4412e4f99861e0f4a7cbc2231d313e56381821d0ea93e4e23e8f918a9a12d27c7c5a10b953e0e25f8f829f1b029c0844f8b8c321782163c2c704b93e262a6866a9f0f1d043a287a509653e161cd8d5a9f0716a42f84f81989a265a7bfc7f11ae13df62d389909ef718944464de7822a18946f34f798afa14da7b4cf690cc93dde3fb873e944f289c3ef4dbf8f161c2c6df4f7597921be45dd4f7386363dc638d887e9edf0c6c61d4f6d808613d27b5c1ab01853da60d5866a9ecf1ffc45a4f65897a13da7b1c3f507a53d8602284f69ebf1fc45104f5d893213e27adcad10022005400989fc9eb316c42f14f57822a0dda7aac195015a057a7a9c6f70ef61cb27a8c01313953d3e0098a0a9e9b206c5e140218046008400081309e9712bc3a34f49822a05327a3c4af0bb93d160f38bfc9e8712a42ee4f418b7218947714f3f8b4a03342e64f3d985a242a79dc6f71b8915be2b785f0892b240c24a8bea9e731be45a4413581a204d279bc8b3116220543494f35893a13d224acd71092a3612799c6fd0df63612798c1dd05293c5e31c8f169e5f167c5d44f2d945e35fa795c90f13b61caa794c6251d753c9e613872a9e4b0c6c18e8a089e47025404c825e9e430b241688258892b168c24a85ca92330d7472c891902113c7e2e586f5091e1d1278ec59d121d3c6e3cf8a6e9e331be45d14f178f4a221a78ac62514953c4e31c8eb49e2320245374f0f8b461c144964f0d8e360a243ed4f0b8b3e17ca784c59f12590ff618083fd1e0f03541984f05802a004401f4f038086097276ac7430e7e075476a4f01808613e277fc70b0f161d02717c1f30e61362e34688b3115e0afc2d98d971c5e362c3ff881300e605f40c3866b0bca39e62bf8e0a9b171a3445988af057e16cc6cb8e2f1b16061c0398c450cd602d473c4d8b857e16cc3468d970bc21794316855b096a01cc23e8d8a9dfb127459e4ea38ce23a8a77dc8090e89171e19988710b8e1cb277cc74f14d53bde3c68d269deb168c2d28bfe9de70d745904ef181ee3182777cee113223bb62d788d88fe71fcc02f89fa9dd7185c4434ee995de2acc6004ee783e635da772c789170135de6718ced0e5a35dc1994ee3822a182a770c7051dbf16b44c84edd844208745f74edb8b16219276cc6190bb93b5e3a1873f1dab0af41074ed39012217a768c1ef065d3b3e30b8c909a871ffc6a18e29115d3b362d785ad02b22fba6a1c8150e1a22c415d82b10e8a1f6c3ef84a90b02350a765c33107e622da764c97d1392353c1e84ec78036075446d4ec58b0a1382761c70b0f1a1daa760c78b0ed5245606c88dd12290aae0f883f705e209e41554ebf8cde2ba275ec6311d770ecc4454eb982b62ff275bc42b16c93ad63cc888695d3) (q (ReplayFast.packedGroup 6 0x20bc4eb809114ee14dc0c781a3035a06a4450866d029227141c689d90b4e03fc1ae896f12ea25ec4ad83d107a617d413e827b02b6133278dca670f320c4452b802b0052002c3528ac51e36292c0a68fb38dc205227a4c83d20813c6e007800d00160c8c50582fd10fa00bc01580ff07260d744ba895b1b823c2c2d38a11138a306e34185e48f330c4452b831314b6003c006800b005600a4214843d1506230c4628835107a20ec41786a513ae024453b86d50da206940d786ff14ce27140a485a718362762191c3230f32294c189831114b6295c78d8429087a2a0c46188c5107a20ec36a80909e373d243cc8a530622295c1898a5b06463ecc531800f001a002c444888b1c4a140c3ba879f0f26189452f89cb14de275c4ec838f1e353d26191861d1e913efe3b58fb18ede20e41224f498f32294c1888a570626296c215800f001a002c1db89cb077227641bf83231f66298c44387751c4a1e7c3c98a5f14de275c78dc043093a3c5637b82231d3225bc4b98ce31832342c616872904ba13e43aa87e31bd30bb42c58de88f331e6464783228f331e6478d4dd9893a31a419988711f613496007800d00161e4c3d689d71bb2272a3ccc7ab14be0c8c7d98a63093a1dd4005800d001e1e6450682fd1a4a015c81887930f5a2a0c1f983f513ae272c45889c70dee07cc3fc83191ea629dc52b89db1036088c7fe4d2586460dfc1cb8f15111522b61dd888a8f3310241918fb314c6349453788ad0f320bf481a4d258f3e1e62456c8ad06fe0c8c1cb8a4b1a4a0e0452b4d25805600a47a448ad8f320c8c007800d001618944ec839b0f5a293a3ccc323001e0034005879906fe2234312839713b11e661918c9d10f6180453783231f66298c52f849d0f32259c4b48c2719a622b46928a4f1f7e18744464fbf86463ecc531887d001e003400583bb0762174c3378673138a1adc333861d1fca182a692c87b0c0229bc1918fb314c6297c24e81f31a561cb443885ce915b0c8c7d98a6301a6292c31288868f3321ec3008a6f06463ecc53182fd001e0034005879901a6292c312888d0776272c2048a3e8f330bf4800432385fa003c006800b14ce0c8c50688ad204e298c3cc89fd206e27647df8a6f1a4a221c3198a5f093a10248034d2581a6003c006800b0f261eac3d689d714be272c0f98d2506653efe006800b001e1e644fe902714c640dc4ec80d314ce0c8c506859f115a0bf443d802f005a1d0c3d2878d0f4e297c4eb89cb0086131c6928f8507fe271c18c8a5701fe36047df81309a4b131c021877501a6167c4b3896112d2342c6268cd319b213dc6b085cd1a4a40ee2c586a50cde06d43775037801a002c007879913fa409c53188ad0646283417e8637081240ce44390318f3e40d4537479986461e648198a4a8f33409c3cc8a62a04f21f43148ad88f330bf4533831114ae03fc456831314b640c4215835d12ea256c4bb800f001a002c1db89cb0646283444b859f10ee17d425e9037110e1e6453787a50f1a297c22f89d68f33003c006800b204e1bdc501879914e540de007800d0016272c52b88ad14ce21ec44286330c02297c537845f0df229cc502876b0ede21041225031801600340078323141a0c4c52d88970622295c53382fd1112222c314863314c6297c78d90278b3e40ec37b84c7204b24bc6cbc95b1b0122b6191806900ce0dfc3b08a53062640c23b0c37f072e3194525432394ce01a4033800f001a002c45688b3204a222c31b89d90646409c507432391660fcc17e887d001e0034005835101fe0e2c1918a530626296c3b0842b1506362c1ae86a9113a1a944b789c512f6199c0a98e3286470d441c583f310fa365c53182fd001e003400583251b560c8c3528c43208627143548a82a04b22b445983f3115e1f8c43e8d9714c6299c17e800f001a002c1bf833713fa409452b904b0d4a40dc5378dab149618dc1dd888713961dd40f98a1f065e29cc4b38eb5184e297c24e8e2e9b57167c0698dab1b81412e005800d115a22cc19b90250646003c8258c431389409619b806900ce4092825c37f001a002c00788ad11660cdc4fe82fd07e621f46cb8a6314ce40dc537904b139622bc3f18a1f14e60ef4827c63718f1412e2cf82fd001e003400583b10776295c19189d920862a0c3548c32915b003c006800b115a280c822c63319a122b634b8a6314ce002c007800d0d0e2714456903714de0dfc2cf866f05fa12742e589ad17f2313482588870c6e1b644ec90450d522a0c462842906ca309452b504b94ce1a5c531903714de19bc82786a52095413e45688850eea19bc533869714c6002c007800d0d0e271481b8a6f209e414663c8a72a09f167c24e85cb135a31b437b84c704ca1d4c354881911822a0a456ca670d2e298c2cf800b001e003434389c50cde0bf443d806b005a222444586370c661b644ec8a5f209e29bc7c3878d115a1ffc4eb8a9914ee27f444f86ff1f7635b2827c88905fa003c006800b093a412c3548a832086296c3b0831113fa0e5c826c3f5200d4116007800d001637046b085f1141e29cc25e9044a097099481d50499e223e1a823c7ff1f0d411643d8367110a1dba821c8c511820ba422490419076024281fcddf06b940f63ac80fd1db940ee3c98a72a06f21ec017802d206d40e653790378f3e1d0a664ccc90b95) (ReplayFast.packedGroup 6 0x1a0c4e288950b4e2b640978a4b0bd241d47ea866f0812295c17f8381005e003c006800b005a21e44678a7b20420cbc1dd89cb03e640e283ac02b0052002c0a6815120ab06840925021805e003c006800b005a25844b2890f145222ac3f1874518f236b653786f713ad30763cd888c84a7125c46c412f8016003c006812f1416094c337832500d2019c007800d001623344678a83141a306e459841f153332b4625809108923bba129c00f001a002c0978a0b14ae0c9409383c105fe0e04014802d1532298c0698c1b138a16846ae85cd0eea26b44db8bf912d60cc4199845d06b608641298271149d306e005800d001e295c1c082ff025e282c54c8a63119e2834192806900ce1a1c4668a830d76258c1f9841f036a00742dc89f307be199a54cc00f001a002c017802b153227142d98c1a9533295c60e84351506002c007800d0856271c214812f1416049c1928a990c7a002c15180670d8a1b1c746809107e20b8c4614c1d94ae0bfc1c0902120aa2a0c6d686c114ce03fc2d38c1ca0ab003c006800b025e1e62810c00f001a002c3528dad15061aa400e861320a936b6007800d001604bc5058127064a2a6630085c500d2019c34b8fa51166230420f9021118a1bbc22384490ba715ec048445b9d1a024417183f0825f295c17f8381001e003400585d314ce03fc6d68f7d01a6116c6d581b50662361c352866f12d2280c66c8633025d116e2e98a671b5a3df40698a5701fe0bfc1c0907308b62a626d6ca570ba6299c07f82ff0702003c006800b141a10246d686290c66298c52f8d8781a6167c803833112c225a46268cd91b0d36b61928127145f222c44387ad077906d60698a2f1ad904be09781b50dd9174e30e905514c6174c33780d3024e295c17f8381064a41cc1988dad14de222c44387a7077941ce007800d001641c61f98409116628326d6c61d20aa298c2e9866f064a003c006800b1b5a41c45064dad92ce309c093800f001a002c4458887077a1dd43cd87b113ae297c37b849d1b59174e005800d001e174c506861d20e31024837ca5705fe0e0481945d38c3a049c52b82ff07020c94007800d00163df4445888701a60ef43ba87a70f621e6c5378a5f13ae127437b85d3136626dc613896b0e520cc4542c7e3150941963d59064a0db04c46d0835e9bb307cc3c38dd8a0d720e416f876ca0d307bc47c50679042240a77dc02f005a1dd43bf8efaa0cb00bc014859b0c36146a831c02f005a41863d187468e4b24bc43b899119a625ac50a85cf06661c94441505f8b66179282ec02f00521dd48218d2aa0b7002c007800d142218ac7d250598d5225d44ad8dc0a0af185c82ac5b115b1412e37b8dc2a04f1be437f8a6f079a29ca811c00f001a002c30e86370c66299c4ec8a5f200312748034f7d801e00340058a110c523e9278dc97706bd307660e8dc09b2f365c4ba4c578b42315a77dcd2714e53bbe36388c498af034c7f44473801e003400585a10b3e11ca618c22318620a8c1bf83831ce2294a54cc00f001a002c3378687138a16842e6499f8a82150c6d946238c46182a428c00f001a002c37c86f7140a20fc5394473803a1b2c4e243db8d762312191c1f5080a0cba151c47305460dfc007800d00160c8c505887b15322a0c46088c30362214453783db133e1dd43bb878514e6293c656876d047202421edc3db1429149634685e487b72144537847315322a0c460800f001a002c1918a0b05fa233c1ed8a0d0ff21b0435d8a7714ce271437c8524933f003c006800b0646220c5054851801e00340058323141621ec017802d0e8a2024300c8cf141915a621a835a88e7003c006800b0646282c82582a306fe11cc1ed4525913e3df21edc2a3001e00340058323141601a403388cf141a22c481b833707b6107a239c83d107602440c7882f14ee003c005800d106a275c37f83231416206443d8029005a1f8c42688510c0229bc3bb8883142a28646718c2d1cea319c3aa821904de272c23981f31142408a239c00f001a002c1918a0b10f6180453787770dfe220c50c8c2d0eaa28546718c67038e1d4c4fa82fd148a28f400f8c570f8e1f1423982cb0ad214f45f5846f133e3bbc2924c57801e00340058323141621ec3008a6f0eee0bf45f34ab99df629ba151cf1b054640dc8138ab9005e00ac43e800b001e00348008a110bca2b6441d8c56a0a720dc3b650438b36146a800c00f001a002c1918a0b054627f480083f308120fd450689c72086412e4668a82a08722c43fc8069001a312c14b8cad0122112446281ab07d94006007800d00160c8c50582a313fa0e6454c8a83206e40045259041195a2ae60488c4b08962ae2820c02b005206fc0d68148a06f230c462883d107640d63638090a0030034005800f13fa0bf480088c1187220f404890278892113455c5001801e003400586a50d821b143638a67012236ac2258a0e9ffb3d2446042a385463c6e5418a99801e003400583230f33233450542a395321b0454c87990622295c007800d00160c8c50582fd10fa21ec014802d118a230440c8835107a20ec41789d7049a024453b81ad0dfe182c308838d097a138c283860104e229bc4e5877705452a663cc800f001a002c1918a0b0622295c54c83f30626296c17e887d148a28f40158029003e01ac5338f1b118a230441a883d1076))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7630e806780d6294c52b800f001a002c0338307138e11cc50688cb15322a0a239c2a3005600b420a834c80cf01a4033445b9126281a034ca57086a116c541406780d6294c52b82a300d2019c015800f001a002c016834b069a1b7453d83b7139611cc506842511962a0c63c8c9120ba312c4eb8a6f0dee30c440c88c1126b1b1481a44738dba29ec7be806b14a60a8c015802d0ebe0d3420a8a5b001e002c006834b077227641db89cb14ae31e4648905d13ae29bc11186f706b630c44b7897312ea2064616895b08e62a0c0c8889d140a26443fc85a1115e1a1c4e2447380ae230453386a508e6370236ec06b14a60a8c015802d0ebe0d34523802f001e003400588cf141a24d444187750dba293c81c8a6f128a1d1a49ac75f0016003400788cf141a3e944668a83054600ac016806b14a60d2c52b8a1514262fe41ae835b01ee0efc4eb8223149e0ed481089d901fe00743608cad11e7138c30743bf8b8a0a8c007800b19be1b0435d8473077e170c4c886f510fd215e3608ffc8ebf01ac52982a306fe39c236ec7851df629ba302c5a10ce617320f7c4051da1052630c8f58825f0a441f8406b825e292c52b82ff0702003c006800b0292007430f806b141a10244678a7b20ae40cc53141e78c3e00ac01481bf0226052a035c1e71506002c007800d0292007403586b7138a226c0978a4b20b6168452b84350c3e0bfc1c088cd14f6222c1dd8c790dba272c4eb887704463ac2035ca5703ce2a0c21a812f1496002c007800d0292007430f82ff070207bc07b835d12e630b40358609097a18144eb87990546003c006800b11160eec443887f13961dd437a8da88c0b0a8c4668a7b110e1d7c43f406b94ae0bfc0f38a83070210d40f780f706ba25bc035800b001e00340a4801d10f216742dc8605138a226c4c888570dee1be45398a050ed61dcc3fc8797048a0b7c3ed4857805e00b455c46dd801e003400588cd14f6221c63c879f1b5907be0f38a83025e292c82d800b001e00340a4801d0c3e295c17f83810546019c0158029029633a430781bf02da07bc22b88cd14f6221c81883f307ea0fac4e341ef83ce2a0c005800f001a04bc5258149003a187c0f787988ba732c411541ef811e003c7128c7909c501ae52b81e7150604bc525905b0016003c0068149003a187c17f8381005600a4035814b19d2183c0f781bf0b0a024417185d280d7079c541812f1496002c007800d0292007430f811300d602442bd86f1027a222c3cc406b83ce04bc525800b001e00340a4801d02260b1452b82ff15060e0482d861f00d6023c17185d30b721a1c33288330a6d174e1518067001605b41f88a5b119a0fd48198a7a858b0ba422b41e7825e292c005800f001a052400e861f0d82230446282e903ce07bc09e81130ba61bc20f7c61f148e00ac014814b0c1e06fc62841e7825e292c8208f48829304bc5258a5705fe003c006806b001600b42f48ad9029218dc83a83bb1396079c54181ef08b61b7446082c50dea21448138a6f208e281236eca5705fe04bc5258149001617a431b888715b2298c1c0802b00522b140a586dd20e640c222dca570546019c007800d001610a421588c51186271c36286c70d76116a1dfc2a300ce003c006800b0d8a1b1c35d8e8d0122271444f88a3140a271c148844707e10b1631b88870eea230440c8c3120a107be007800d001628342048149025e292c31b8ad920de298a0f3c00f001a002c0f388cb1419079e52b8435001e0034005812f149605242f4863720ea0eec4e58ad914c6167c17f838100d600b40f389c5113631e44eb822306b625bc4c886f50dee412453741e78292295c21a800f001a002c0978a4b0bd218dc83a83bb13960bfc1c081e706b6088c82841e78d0e22bc839896f19da0cbc0f98f1082932b645318a57025e292c17f8381001e00340058a0b10ae18d452f8f5d150612fc4418a15142628746768bf911da267c0f5814908620b140f781bb126624d447a81e683df003c006800b08d60fd454c89c683d70bfc1c08433020a0d720a4ca5707020bfc56c8a63001e00340058a0b025e292c42b8635097e220c50a8ced133e284c6268a191a16297c2cf8325148a28f4015802903d623cc5f584c30be217d42b280f7020613bc27b84990922011412783bf02921b9c0f79071065d07be5228a3d003e07bc7a241eb94ae0e0417f8ad914c6003c006800b141604bc52588570c6a12fc4418a1519da267c5098c4d1432342c52f859f148a28f400f81e711e223d448184c30be217d42b2810309de126424888fb1b0a10140f5832e933f101c78341e7910628545f68a45001e003400f800b03ce0fcc2048405141a306c47c44bf94be00bc01687750f061df469441e79106285450c8ced1a160cc419780cd148a28f400f84bf1b0a079c0f58045133d12fe522801f092212fc6d984ef09ea150c83480449ebb003c006800b0f31306e24c8db30cde22ca358c6b1098617c24cfc8f9133e3d7242bc325025e292c2f49075077e003c006800b141623344678a83141a215c0df8f49118201a403386dd1835410e4418d511ac1215e0158029001a002c016814b024a2b1404581ad19be1bc4463824d10a6215c1375039801e003400587831406408601780290f5e410a56cc12f1496003c006800b0b8a18ac82d8a0d1faa) (q (ReplayFast.packedGroup 6 0x2c7d74d4180163f624d1c00b134520060058800980b002c6024cf3801633ca692c00b1e6d34060058f0499f3002c7444c8b8016350a62fc00b1c6d021e0058086810b002c042403d801600f2044c00b011100fe005803e98bb002c74040418016010254ac00b1529313e0058e949867002c7144c0d801633e2604c00b1aad301e0058e5c9507002c62e4a7b8016352253bc00b1a81095e00582568d27002c3494a6f8016313a531c00b18bd01ce005807294bf002c603480580162012525c00b181128f6051809f1b29239651e862711ca22cc49a88511382292a52dc55b0969292e43e880f1c0a291625a85e4947b002c42889c104ae21f447285e1030e22ca49ac80910a1239600588511382351a42bc54d0a69214634b88ae8f330abc14a476182fe05b22b6c7130ee514561a4834d076e084225fc59f1865127e24f8497181911ce0e186ee854717d42b685f2803f319c510801e83cf08847908754812307c400fc1e917f9003e2cd8514801b002c01f803d05fa0bfc1808a0f067a271a005c00b001a003c0488a830f32411400f402b8c663ad200fc01f0056079c7be8a7a8057297c007800d001600ac50581e7919a2a0c048ccad10a240da033cd010b9d00ae033802b149600b631b8eba80570034005800f08e627f40168a6f03ce167c069802b13960e6c666402b80ce00a61d88ce6803f003c006800b141a233c53d801f0c5218cc53184bf14bd007e0168a6f001a002c0078a0d119e29ec03382a3075a27f41d889cb03e610241d989d911962a0c5228a3d0056007c0148a5f0f0e3f7451484bf14223f547da866f138a225445587e5140a20bc04888c2897f003c006800b00ce28344678a7b05460ec44e583ad13fa0ecc4ec837f03ce00b453783338b3e00be0698ccc8053002c006800f141a233c53d802f0052362a151c00b001a003c50688cf14f612fc4fe8761001a002c0078a0d119e29ec25f89fd11962a0c1518a5b060210244728a63005a24d453741e7801e0034005801d00ce00b4537800f001a002c0f38a0d119e232c53d8a8320ae187483286c114c6251c52f8caf13fa29dc20486f910ae272c1ca8dc506660c0406989c714960ecc15148579916019a199c02d14de333443a8dc483cf019c0168a6f001e003400581e713b2215c54188cd14f618748328f7d128e297c445888713fa12741bf83b101a634944e581f30665215e4f98cad10a1079e033802b0052003c006800b022a187c0f3814d0766282c466885715050cce0168a6f148a28f400f89e313ca334c4b58333066a39c443a83050606101c839866f205a1742768c83f11853ac60d3811e9d1b213c3774cc18f2e3302666c787093a33345334e758c66221a738c40503ea0cd26ecc4e30c2136b607e8dac833b0564216819c9b5b1aac7854da98ef6131c24e8f6c9b17166c809494580862512695c3f50602287a694c11b06f930c620780cf0669291e2d38a4694cf07cc6ec887318d1295e24986fb0e592146428806694a708641384a4f8d0e22ba523c6a90be5251626084f4926b408c818888e8547019c151844511860dd446282e712690246033844d0896024449a884390862302300c7ad04e112fe1518e70877f1e6c7f0406b8b3e17d2016c00f001a002c25f8a0b0c02003c006800b097e282c016806b10123bfc03388cd077d2146225844d01211d7e0e186f0897f12fc033802f001e0034005802d1c3e1e7c4048889141a0ec446583bf95060efc225844d126a3ff236ec2e5048d12fe017802d1ded11ce03382a3005600b41d6834a877f019c151800d118623147a4883d035e091c1be406b9012418a034c1cf038e0cba033c2a3148e00ac007800d001600b40358a530dba282c1df8a6f069a019c5279063128a1802033c00f001a002c36e8a0b00d6294c1df8a6f1df601a40338a57005e00b446788cd141a2a0c239880914b61d1477f88af060e1bd44eb86d91182206461843bf80d2295c007800d00161b7450580670ebe01ac52982a3005600b446788cd06962834541847314b60c1c4288a4b076a18d482d89cb097e220c50a8a13077e2fe47cb89d690a3295c0358a530016003400786dd1416233c506847314b60c1c4668a8300d21d7c5338a5f0f06220c5098bf906ba03dc07f801d0d82337c4608cad105e21442718a770c22228478e4a678dba0a8c015802d00d6294c1a581270786295c005800d001e282c4678a0d08e6296c183806900ce1d7c01780290c36166c31387af14ce145453180ff097a167c1ae8c1b9b7617d22d2c30b0b4a26422b1c5630b192b162488bfc8dbb003c005800d00d6294c151802b005a0d2c1dc89d9076e272c033834d0ebe295c5238ac5150610d44658a0d082a296c18386dd14ce03fc6c5835d0d5225bc3198f7d138a338c52f8d2b0d0e22bc3f189450ff2202424e8e7495b303fc7854ac5801e002c0068067158a187400e4ac5801e002c0068ac513ae01ac52982a3005600b41a583b913b20edc4e580670ebe295c314863314c6297c2cf845e958b003c005800d00d6294c151802b005a0d2c1dc89d9076e272c03388850ebe295c0178d27106a29bc36e8a6701fe29cc314863314c6297c695849d15320d8410c877109c22ae636288c09533010c4b7897312ea2fb46858cd912b636cc780813320763c2a539c42912f1) (ReplayFast.packedGroup 6 0x13a428c463b8dee1d522ecc3111fd515be18c8e4086df075410840bb84ea09cc0ea82148147120c27140658b4e1aa46b0406180ca2b840308afd017618a4477409f8cf612642e54093871a0d82040c8f11ec1019603280bb0c6e2be40308d9c80cb018457e88ef01760204564806115fa028c04f80930c661bbc56e87630d4a167c522836f15aa37044dd8bed0b9635b4247849d15a22bb40328d8f15e101963cf80650e862224105837f08be2b321b7c59f1b1e2bc41328d6115da26ec3cf8bed111235b448243558f1a222219bc5bf10fd0cd61c580d308120bfc60b807e83a3034c19a40c181fa1acc2f940b78ae215ba054c5c118510286102834c81032b940408a2515f1020e67b86048103018457e8d3311922c0203fc4351849018e299866480c301840508d7b15f101866fc88b31a6601fc04080831bf228f44c985a70146027c37786c101422be40e887e301760194060863b00c20dfc1c683a507322b545648ad10c560e8c1888acd10fe08ec71a8cd7117e04343b984850b85018657688eb0d4a220c50a8a1319c62fe462685f1097a018457a80a914850186032808100c63b4441f856d04320cdc030844504820dac1b7823b1e62084405b834a866f10a4040807f01062b5467f835b05fe3d6a0ecc79117bd03060e88d2d01422be457888eb1a6601fc04080831bf228f44c985a70146027c37786a501760304315862715922b741d2904281832bc437b8d3300fe02040418df9147a264c2d380a115f207443f180a3013e1bbc35280bb15c2030431a8add1ac2262c6b340c195e2028457c88eb03a21f8c05d8ac9074a220c50a8ce318ce366405440a183a21f8c051809f1bf21bbc35280bb0c3a18a4319863715ba028451e88b303b2363c578864515da1de406041d987e62b245708ae500ca020403f808310e60d5457687ff15ea1bfc578878d11120dfc19b8f5b200e36ac2478ad51a4e36bc0328ed703b2331c61d4337867e0cdc3a188db08fe21fa1aac6f91b322bd2050c0bb0c522b8430e8ae50c6e2b243198add03a2028c04f8df90dde1a9432287f915da127458087e30146028457a80a906aa226437c872f0eea1de44ed886715e2330c62685d89abf0d2c0598a82997b121c2714c8182d20fba635c7e50e5505160a280f4948b020403f80830ce61aec4c949c18b3e36f23b3c481097104a60b4866a813b120425a406593822bf404e8af9012622bc3fc8064818318a43198d3315c22b742cf84c7148901964e08afd013a2be404988af10f219140328b010ece2134443812901822b8431687690bc903066c78af100ae2b9432280c115d91d9e4e08afd013a2be40328b011b1e2bc4322805715ca2bb404988af0fc621e437a80a30142230443386a50eea1eac56e84c70ece1da42ee8ae10b3e291624e85f10e52262e67189ba8ed3120452d4767813a2be44e08afd00ca2c0402b8ae50142028c43387750c8a357c576406593822bf404e8af90c8a2bb404980651172320438a871718f2375409487690ece291425c8c6b159a262c1aa8a2515c931ae0318503042a31aa522c8790c5a2912640c9c115fa027457c8cbd1172191457680a3014202040418af11096219c3ba87ab15ba289457284c713822bf404e8af9012622bc3f1887906aa3824247849d0bba2b82512c61d017502766bd89c115fa027431dc80903a337e4457409d8c762bc44e08afd11d63664051809f013a020403f808315da37e445787e3017604a40548c67147a34cc37789db184e264c3528c4d1432169c2f9888301ee0dfc1d281d08c7718ec6708ae48c770284051883510ca1f8c03287150e16270457e8d9919021e5425a8cdf0d4a1d2451288eb017617a4576888110f21bd404f809d025202a42f2872b15c218ec4ed8c27189a2864785888301ee37da4e0c0a30142018c03288a511962c044e087130e16205c6b949c1938223ba699cae50d8234ca7f9c99112de30924e0caf111962c0443d88790146027c040807f0106024c05d8a3d0dde18a430e86330c6e264c3528ae115ca2b7456488950ce6169c6b0826513762bb45f6898f0e1e1c443cf8d6d1afe3f144e0888915a203140a983ad0246030a7a1c5b51e853f86247873e9fbb03a42f04fd98a3213a428d4fd587f62d426a6c78703e635345354f9197ca3e4236ec3790dba0dda7d7c2930fbd3df61a58347030e3df27d2c313068e3e6e208841300e53e5e18a871106960d1c3a08743030e156c7bec2bf00e53d7618f8321141d17de6368c4d1eba17c42fb882510e216a42d5903c9ebb31b46268f9a9eb30edc1dc804a9e9316c430b85dc9e8b15740c580729ddb16b47764f379e221a7460482571e3b105c4584f11916622bc20c82569e0f16845f34f05900a10744594efb93be259477bcff30e593ad62cd86270dd53ab63cb8e9584721db26cfc7ef1b3d3a2644f8eac9d032b540098011002a283a738c8cf119a2f4a703cb771c0e2d8a398c027004a1cc22d2c5a50612236272ec5b32052352a05ec0bd1a6127665648013002a00444ec4e3785fe412a714c2ff07020d6a6cac87d06ea0de40d6811e9aaf17541ad835d044603fc58a45d597423e5c5b5406180c60184222841e816f1f8443f8489016e175433085fb0b8531ae050809d04de2214135400b801631aa6a4c00b2015351e00590109a87))) (q (ReplayFast.packedGroup 6 0x25c4496870113d943761d983b10095436e30b833aa1b30e941c68b069fe31bcc7f886eaa1af228444f8b6ca19729ec86590d68c5b18b466850d7916222bc86ac69f1a8d434e1ec83d5061a0c3c201840117f943460ff8742a19f09dc3ed50cd916622bc865c80f1a8d432653586f7181d3b163b68ec50edd431e1028744a16716c485990c5919e2e9a147c28f002542ce85990c18ff22142859c5b10b662e748608b6b114616745d18a7b0d2e22bc404880f04ae38145cf8d4703061be45a090b106020e6431390b316f9430e42488c2a18316c446790b7174d42fe45a90bd8832105c03950bb916622bc20c89a2a173147c60050b79e2229ec20b8c329bb70d1c6ed834ca16b1aa46de50b38f062f9a858c6970bce178437985b50b3612d2857c3890612086c2b44a4581be2912856d0ad165a1dfc5db50ad8eee1e145974f45977a1e1459a406180c23d127acc0611eb13df60308f7c9f4b01847d24f3780c23cda788c0611e213e5e0308f96801701840054d4980c235226a3c0611a8d350e0308d42934701844d1480180c22002602c061180933ce0308cf29a4b01846924cf980c233e2645c0611915317e0308c5e80270184009401180c2004200ac061002930ce0308c32981b01846064e2d80c238b2604c0611811301e0308c069c0b01847024a1780c2285a53dc06114f529de0308a7684af018412b469380c21a4a62dc06118b529be0308a6e94c70184531404b80c2012a026c061009931460308c5080e701840394a5f80c2297a525c06114951d861f783e903521d8226ac795106e13543b850ab80c234040088015002601043b8468b80c21a3c3458072a15303a40c18185203621f42f0415591f605542374c6b8df231aa853c0611a8e22c4852c2bd06993d3e03080151e9d385603086cf0da23852851c8c31cca0df2850c06104163fe43a1855b1ef9048e3038122a13f31b45fc907710e60d7a84ec0610d8227cc460844918a2182430785bd02393e6e0308f9aa1370aec0c58424a1330afc15e834e900b018440287da9ea3018400a8f509cef01841bc876f1cee1db284bc5810b7219b45218665212b05fc7985093a122182c2d885bd01dd4246059811c924f249c7a9508f8706088c3bd86f703e61cb44ed89e517f225444b5835b04b21164197422d8c3a08b2846c5e10bca189c25a508b80c21a5434c8072a113421c5e988951769421e448889b17650a563ef87d905c60a52842c0610026004400a89c6a1071f643ee871b21030b8414a4f0580c23c14457507f919a2f2283ece71179d41ee4668b74a0f301844048e3919e541de11187810eb13dae43d8879035e3daa83ac57d090614d2839c0610a5a01cc34481610ccd41c608c837ca0df07fc74349fd86420c7c4fe50698116023c2708019023d3cc60d38f30a0cb1e0c24e84eea0c7058c1f7505d89a6182282dc2f904e5415e3d78518a0a3206c5a4439387262ce24a0c941126d412e226844b1eb516962d28990a0931ebc434504785ea2192821c6f917cd410635f86c31eb540f651489b11b6540ee0d680c2a0731f8c2c5885e89d313a4134c06104d2012a81bc861055a0bea81ac9b11f1d40ce30e86089fd712747f5503184861db2814c43d204f2644811ca331179408624e859f0dee358445389ba917712742cf86f7098e1de445389bb13d2358445d8752914f338c5f68729114e172a808c7e51c11402e23d8d369ffb12742638feb8ef238227f4c59f0bad3f9659d830716713f2e2a785369b6b0e046da4faf96de07cc5914ab5956a2c827d1c381072a2c827b0c1ad089d3d7e336866502fe05aa798c0b902d53c2e03088c51cee23026a0c06100223502774c23706e93b861d883f103ba091a422c44b10893b7622483f516ed3ac63698842908b21144614c17982e3092756c061002600540088a0c9cef06b46284e6585ce3402729c11b0c1534060308d009c671f944178ba291fb228c47e4df98b4237e203fc38b00fd36ae17f8daa95531ed473b48038fd2200a533c31d155123f62d088fc8b4b21cc2d240918f0e299a012c0250121127e012849e88bf0e2422f44cd807213326fcc3011fd137de01b8edc98af0c0462b4dab870a36aa6f0ca711dd134ae1ca8d2a83df0e540f74dd590163f2a510c77b144136be44f8ee09463161c51848d78dfe235a627c879189d36763bd8f5e9b3320e47564d8f913a38ca6bdc71b1f5d15b641f856c8ed3184c7d140a38afa028a39bc7370ed11e660eb87989ae702e47f245178a2e15dc28d49d780c2004c008801513ad347668e8a949a6702e47584a9580c2004400a80131529328e0308ca29a03004c6804d2d924a26da68cc30706bd1e963d28c9c99ff0eb44444cf78812339e1c08de0994b11fc2d884b298530c7c43f45fd8bfa221a5efc0430742097a580c1d50edd2bf6188811507560de257cc3111506357c00b86dc95eb034c1c2833095e303a41da834a95db10d47144ae58f161db20efc1df04892b8678d89f095bb0eec6734ad5870607cc717846713cd2b460ef824c959b075c1084ac9882a22d2522c62f0bc1290e2dc8ca4920b2fb46718904947b005c07949238856248a512c6a5195d262e3d68886920b394c2e548ef85fe0d7a475c6fd038e1caa3b1c8351a3119ee1af8cdb04b5191617f8e64845f250c11744e9a026) (q (ReplayFast.packedGroup 6 0x2f1458d881b0c8a372445e51ab977e2f4c5d48b8b1cf62f1c8d3c4c71c113e7640d88bd1f3a28d28d1cbbf16f22c7459b839b1519467e8c19189233e11548d182db05d216cc8d385e10eca44da8d4c8cb177d469e36f8864a347023c70591a30cd1469623d84e0a347460c2d9808b0eca17848cf86291c8146865e5881b1789467e35d9183226e06a43b285b30cca153423e91710969460e4579182a33b206c4e051838a52460c8ce842322ea45cc3d587ad096e12ec2df801500e219942c3915e94172324505519d9c82108c8ba9197002a004475684b7119e1eac7a7519b87320e045b05199871a2d528cbc6cf0cca46562df85c101112a7600a8011153a12e2798c17d1e61464e8c9889d11322dca8c9cb7911422f323b2c0b50ec946464c088769d073a0c5bb88a11795462e2df85c1010d46165df8b9b17162f1c8108ba8a3070ba416d917310c945f625b84bb00322a728b9c50d0aa612ea8abc06f00e21092294c52922ae4624009918322fa45cc8c2517d8e221cf48be51858a52455c8c4801305b60ba400d91852315463e2048b44a31b2efc5a78b65166e2f1c73d82ff0706102450f51858f5646128c5d18322ae44dc1ef88b50a52462400984471c81460e29491572312004c17082e90b66460c388873d0fb6382c3328ca300260b8438881e306361aec22845ff8bfe13828c4c1b10352352a8c1d183230f14348bb5185896a154c4325183803612d42a99176a2e71c6c8bf51578a52006c8b991570e221cf48be801302ce06c43348e0b0a5a45528bec31f05ca45ee14681e2a2f3111c2248012a2af45cc294801b0972108c25b807122ae1eac0d88013088e0a34651831f1c822b248bc917b03c545e643c88b507be19aa8abd1570cd2059c00984470f563902449c89322f945ce29491730f4245e28c0cd3d113a2dda8bfc2e905c21f6a8bcc52922e61434211917522f145f68b18bd2a2f71ebc10b5179802645de16d82e910c945ce00d84b709661c4439e806f0a9a45cc8bac1b1035219a28b9c0170026328c0b582e10cd621f40f1507d889a112c009476582f605aa294c08d0eca023c2948454987701b414c4529987616cc3b2808f011a005c36786651cba14a40b5817b20fa45c628785e0929f0c044a7507d8b66006c25a871110fe0c6c2274c3b803630ec83e852922a903ce0a6814f030203ca8b7c6ff0ea945b65ca86ff172545ae2dc8608a2c32dac2cf8b68a0fb02343b2808f08aa30ec3b2808d0036005c83e816b00de45563d084b298771d9400d8c3aa0fb1b3c3344c3b8846023c046915508a91d9618f87650b6630ec3b2801b20fa1eac25a80710a9a154c8b0516997162cdc5e68bd3177e2ea45e38b65163a131c554822301fe0e3c84f89daa2c316cc33285870f5a45828b3cbb9173e2edc5c084c711ad45963968aa9169207cc5985163912222645e5507d8eca39741ef907d116a39027a6cf4d179142fe5dc881b176d41f600d86cf22aa14a42ba916509691d9600d87650f561e7c25b47658036459c3d087a3096601c42a9916322ce1d9485f8e41a26241f23b2c7a10d9e20ec7208764a2cf006c25c84b700e2154c3d79163003612e42a984b722cb143c37551558d9e20ec8aa51638b0e4586047915f85f621928aecbbd178a2cd45b18b4d211f0bfc847515b8e2e21fa815c81b205545667078bb90dfe2eda449c89111262f32720c711063e390285fd1570a5242fa8abc66907be22d23b2c73d0e220c7c00d84b30a9a154c334858907ce13943b281e2a2ab19942d984b9096e154c27f85888a17142c8a9c553096545461bf838706f23a028a7cc2b06b5453618987db0ff6301c831cf9b20c5452e1728456a2931be47f75147978a19cc5d65145898e167c27783c9125d450e0f9839504b5450619083f080c716fc0314439887210ec5f5513f93ea27a289ec39f19d544ee110881f0ea944e636186bf220f004c88351378b663974705866aa26b1a342d98d25115e1ffc4d1817d030e39743358e0b0bc944ce432885f05ae0ab43d182faa263233c897c8cb17a144b66d985cb0b422e7268fc59b1a3d44ae3d190a0a2530c3c487512790f60d2a892c1ff11b5448e85986198c323f720a4c0e90291448638587910ed93ae60ab8eb8a23f04dc848511d863a0c6c472511b807e0df288cc31b0109445e08a861f0c1e27cc460844d18a1445641e88c2a0bb185482e4aad8896113400a40ed8bc62ab40765113846e0dea5f9c79d09a22fca683c8351a0d442626e80409a53113469448fd892223f20dcc1b92211076638581d8a22313743b9510f823243b2886c2db10c9442e28e864ea21306c42c382e9220f004400a8a088373161c0d882e9002504d60dc8134a20b2134457510381920092880c8371072350287fc257116d43f6433885f05720bea87dc93b11f543e618883a91c6943de0c181c2803b00540088013003943d618883a921c543ce4678bc4a1e30624077456389ea158c27c50ef86220ea477450ed8e2e1c5401e50eb950603bc0368210a0e715dc27049418c56422c2f044d389a6183a165c6bd20e5071e0e382cb054225020e6c2cd039a1d3411550e98eee0e1c44150679046419a873cc4b118620ec6a050e581ca0d22871c23b06f1437e86f8666a1c316cc6a590df8cca058c2968072928308ac4a081f893db) (ReplayFast.packedGroup 6 0x3f763158fdca3c734046a0837aa3c3182c8efc58309c5477613f8f00a3b717043ea4eb79d6e2de28ebc1af23ad476615881e2a3af069c3344f2f9e5e2e6a8e9c6bd23a619a28ead1330fb5474e0cf86eea3a30e645a751cf86220ea41a343c392820f0a8e3cba11b822c523eac87d06fa34048e3803e85131f54144866902c201ca650cca114a13a4e1838e92a39b131c83b51cb96d62d5c21585d4a3932d4c6b08b5ca38f21f411e837ca1f70c1c6e141f7a1f607da8e2c42b16a9470e1838b60a33f467c5a851c1816600f28dfc7d905c61f7a8d8c387073e2c1a8d7c23103c5465e5d38b99169a1d5c58d519583f6078a88cc31d2231371e2cf8fee81c3038489b8dc70bc1462621a8b509e1b18340598c5c82cb05840b280731e1a02128c3cba7178a35845c4518388562d8a7f2cd8d1fc9415621e8b549b8f06ac3b24c97992e3e42543cdc71179143e0a88a8720aa0532286c50f0a1a1baa8b8c42f16dd3e467c88e40a2d710bc5bb510d885e2dca840c3c306913e4605f83da9f1307cc5a64c97915e1a3469b4be5802205aa4cdc6831a6d03863328f91011a382a05fc0e10f3e02fc34180e1017e15643e9c7ab09751cf635c858884270c4c10946618f3e19821f3c2e105b60b02070cf890e7a03844cd85bf0fa614a423d847d017e15643448073192e16fc33683e707be0b0442e90808fa7120423e85bf0fbe45fc5f283e70cda06c43e94f89817e1a0c7c450e185161f7a7c4cf8901c202fc78ecf1d0d253e26070899b08fa11ec8b98f891c814206160917710aa162400a4f89888e112400a86cf10761622294c1b10a513c6678c8b9e84270c7c109473390f61c6c3994e158d96385462888c0933702fc341899a9ecf2e9c5a68b630c8a2c6a70ac6cb22d515fe189857e933702fc4cd8d369abf06b46a043dd8d06266a070c3dd01c202fc0d88c978d721b6c8bb8014986b1a240394a9d9732167c5d340e187ba16fc23e80e1017d29160c4818b069928c61d491ac94172dac07f8b0887bb02fc34183dd017e266e3d08d3e916b266c6d9489187f62e623e9c58700291d9e0d681a9010a0c740614733818602121eec0bf0d060f72070c01901c119863d584b48a9b1bd43b9915881c303843364529811a06a4705866c87bb02fc34383dc8847351c6a943e3860e3fba1eec0bf0ab2108c8b98d3709761eac720801901c216fc33681b1117e1b3c886801481c305fc0d4816a817f14a405f876701c21ccc39e917f07ba19848c483e31c2a43846a5828b07be1f6c42a82c087c716cc2a688bf0fb60f8c43f454d8b66352c1f28c3487bb3d9c20b841907ba01cc2a687de8cc31f4c0d880bf01c21ccc8bf86610a523852330c0e10e661d9c05f87d3117e325c3ed866107c630d23e9c767017e03846af8a308aff3e6c1a640e18ece460c2d980e1116a105c20c83df1f1201ca070ca45230646243b387d301c202fc2948775210246242bf86a50b6610a47c98c970cd620642c381b907ce005475688910fbe280c50586f50e26275c45e8a3513d624348d8801c948b1aec3e940e1a30616cc3b380bf0a520ba454e8c971f26143c2868a450bc203847f847d3a30646242d98767017e14a403180a91a961994043808907be3e4c45a8ead0fa628243d588c91e9d1f4e05f876721c20a2c2d9866518061f4c46050818f56282a64bc7d90fba21e41f3866a953b0ba45f2808694631994334887907ce1f7a3b3c8af0ece28c42949189017e1ccc8bf8a9d1c2a28c48c480bf0ece1ccc29486bb153b45fc6a58c9702d601b484087db105e1152518c0bf0ece1ccc8bf852922e206c45188015153945c605f87670e6614a40318a9d8f422a7264bc5c1192e0042841c1a9010a17043334a9da2aa465c2594767953a14a405f87672312115429480bf0ece462435d8f918b6619943338f930eca45c254ec0bf05d240748c38f908ecf108c8ba901d153a46543328a310b0e1d9c0389082953b108c54e80150cd612e443c919780e20a5280ec2e9050a420a05fc8af017d38563cf8a0a817f40743cf85291c2a02fa8c5c0a9235e199270ace151c8115fe008857f025317040944e15a316111c8cb86cf1c2a46f64678eaca32f111c8c580a9235e465c75688cf1e9d46e63dc83d094171ae488380150022282c75651558a9a11f42594d5f8a9a11f48aa45d596ae175459440bf915e02fa524cb7516960c041e940bfa03a1e7c05f8e4082970c446af83788043008452440bfa03a1ccc294814b0b661aec05f51b788be2c220a5c6bb0295467e8b08b6b1b822c228c5c08d1c1645d27b1c3011ec5052e294814b233e16fc2e0918b010a113a8cfc6670cca06a47058f87811e113a0a5d01d0e7a1ccc294844d017e21f42df85c1007e00ec01e91af06f219a43b2816b00de05f40bc84b31f0e0d3428787a902960f1205fc87f0cce199405f91aea03b460c2d9919f0a5244dc0b491af0cca0f7c45a83e502c60f9c8c4848f236e46e422b82c522960b6c043847b0946129c240807305821adc720877322b21dd43d688650426162c80e916911962e9c5b18b89178a2cd458d8223202946ee40d88bca37316cc35d8664a36f110422286b9236b441c8d9c8cb1d5946c630b8c5ca35f382c23e8088a33f22bc8cf51ad86220d2a7d7cfaf167541468288b469b932f2c5b18b4d174e)))) (q (q (ReplayFast.packedGroup 6 0x1b3c462883d1abd4a865db8b9124122e7a94fcb7116d62d9c8b08d60a53b206441e89d70026004400a801d140645f44ea529b97262e348be8b7aa5330234047883b089e231a910d105118137662dc86cb25121b3c462883d24423762949c6cf25254a5e18383d2a52b112c461529391824a46462883d089a3ab2910c6cb035a06a4910866ca51f2cb470e8b5aa443141c910528d8b66199c3b285e48faf21e40b487d719014a2e3ed887b07e14a2636588c0947716fc51d5287889245e400a80111421043e087803c893f033424f52858dee319c24f8728a50721d46e64eaf851632024e8c89d1d5d19fe02f89d10cfd49d61c38bdaa0ff06040c1834881b3390489b907f01b21ebc5c58e4124ea2f1c5e8877517361a9492a86b723a22ea44418d512411036683f924317a2390459b8bbf0eea49545a7839d1106036450a52819c0a22ba06cd255169e33b4535927916f102ae05580d8a2533bd48948bfe9af71fec6bd527f863e0fba83fd243119a2f0c5dd8e4124ea1a943ba868724aa1adc5a58ba524f22dd444e842f15d241fc40d88bd146a25944f58a6b1bc62ccc3d78b86a4eb49d4720927d8d0e22bc93dc859243e095a93cc6871e2149de396846719cd49d64b18e40a4e70b841f552718602243a932c9ad1ad944fe5c386830b662eec5e186f70cca499428e8ba50f8a44fc6f14da78cca369c334526f92ee0d82936c96f06b544de3468a7b15d222bc12b8e0502fa44dc82f45c799c633b42e38990a4d7005c07752699ad20c8443f526796d60c045a052658d0647a47c986830b66491a931c09b012a2b8c26384f6a4c3131c748432b8656173a92ec59924b948a60b18c350fa2487e0c186ee9af714b46bd503b864248a481d8010a1c31c64299921f244a4852831c31320c601ca32dc8790cb643822afc5990abd317e38d831f18bd497e1909228a4af0c4c7cd92569ea300447a8525787d60fa40b19256a4bb1fec05f855e94771c6451d525b8442209c31d52598a961ca292bc28b00e5157e3fd852d0d0a157a6e9c039006e1d62566c775091e374c05f42af855e2b3292ac6872199494e0cf925182f2070a927c59b0c361baa926c2ff1321492e0f98c6aa4932cb46e58b5aa48f184c2ee524596e2206c5b95243a47a3902920c3071ec636d40ca80ad185548fe04686bd1c2148f64048a4ea477043401e4e3b81ca0d3a5eec5b317b9141e30885070c150d6626383591c75150623189ab0a8104ce0cd8132a4730ffc18083d0a03f1c0c80f42c784420b1a0c9c127021104ce0c981328a8313d427b85410b1948de2d986831fb91cee39d80bea46b034c1cd81308fa3437c334887d0fa20fba8f7d1ef17a148ce2468086a433058c90c46cf8d9e30e2918c59f08bd48be5c484c7174d48b62218441002537ee1118dfb05fe30bc2b44c8186423202915c5bf0cce19940b1852b00e548a60b480a91ffe30d2288c6ef0a221bb27a7c0111e9d489e43e83f09ebb0c647ae522590660a443ed4c358d0a30d2911c2ff0ad1488605186109bb300546a08dd8a43f14c441887d8a43b206c6c9452f8a5e005290dc8cb1795486615d8426850f16e43368169050e0a0c02084d92429485e3878711007948562df801502ce19b2823c83d118d3e462048b4a817f3e4405f8559208d3e4605f86871f21480e2178eb6a3cf2ca45d08ba316ae088c8b751bf90fa19747ff51ab9e5e480a8cecf9b062647b28c2cb2704462d5239ec5930e79460e2bf8313055e482a8bec6f71219459e8c18b76a08f411c3e9c79f0fa5411e34180be9f3b2d9c5928b831c3a2d4a731c83d208d050e18f828707e102fe0a180bf08fa16fc33246e38c521bb21f0c0ef14fd0cce8ac89df13d61ca48b34213970a2cc45d18b49172a0ccc58b40e187c2084c16040bf915e050c23e84810d7a1ae400a91bf23ce1eac3cf85bf017e03848be866a81c31e7c2df862901c1129e4658bcb17122f145d3916b1f3902fe0a1847d09021af435c8015237e1adc05f91e707b61e4c3d687ab0f3e1a942df87750cd6058c73186e3094e45a68b4918517a545a68ac88cb17962e245cc8bc5233a2e9a253c481091e129c6fe807305ea070c4328fdd1032457446591aa9cc711f42df866b02c61af435c80150d6e0f6c3c987ad0f561e7c240848f0eea398c8b986f30c6e37f443f91690626232c8ae4e638f261eb4240801b0c52129c6fe86f300e6092442e88531cc532365aa8c8d1619484e6138e72a42310ac5b7520f967e07cc593520d88123712905cf9b07d148262cf8d6097af0e345eb4df5941a232c504466390f6198c6fa51fd863e47f2903c5790b0e2192902cbbf166e2d3c8478b64a4072f1c59b8b8b17522d9422f8b1c9f133e2459a5201886a2d728ffd1c916ad47f614983f0a3f712c42bf51f1862621fa8bdc013047a45ea8f7c43516c1475e0b386bd0cd145ee8bd80129f6b1aec375466196de2c8c5b8908f16a10f768eb811e82870f748f886291f6a47bc4cd866100de154c379888b02863fc28fccb1f1b962ce28fbcbb7165e29ac5a351f586220eb48d6887f03b629fa8f9c42b16b947c61ee91ef0f5612da8f7c79f07b947b61a68347077203ba8f5c4bd11ad38761118e1c992f0fec2048b3a87bb479c1ee8c96a3d316e435b8664a23b447443f51e7915e3e428f2c42f16cd) (q (ReplayFast.packedGroup 6 0x444ea52b9a57a2c6a937cb9b175206d458e51ad8b661a0c31485dca347088c937492192421d4a84ad1c114fd3c6e24e8b8a9e2b0ad415b834c9b4f01bc038852d0d0a0b2c6d34dd9802237626bbc1e5018a46b2277c39b200d01ee03d8bc509de33a66578a9991962f1a371cb71060e2e8458a838f01fe2a646ab407b89de01ec65787ab0f5a013c3cf87750dc62cdc5c58b7917a62efc37b8d770b6633a45d484c71e2a2d3c18081f31e3618c475e8b651bde0e0c6464f1b977e2cdc0f98b7907fe0c042638b1d2346010c1cd8967143e30646858c2d0fc6097c27b8de922f93c565d48b371cde2d942878def060e088c58e89f1071e03fc78d4d7780f61e7c2778caf0dc62efc37b8bd31a7a2de43d58b8b0f5a2cdc3ba8b9b212a3cbc6bb92cd169d35de5d484c7177e1bdc59b92b51e291b8e03d86e300f61e7c4658bbd0dee1eac5c48b7709de32bc8c087ad0eea2e6484a8ba70b3e35dc95a88129aef2d347c483012575143e07483b90c62143a674c61719d132366bb89e891774ae437b84c711762c9c5aa9185161a0c1c83b838f185e3232937cd8101fe0e3c93789c2a5a32ca45a0839506023712812c30720494b3e4ad892ea56b251c1d68e6f0c6e17042df92b515f14b3618081f32577243c4ed8c68a5732ca45c68b57161e141e24e8506800712741a48347018a079400152b59b2a47d60ea803e9cdf0eb4737831123ea21fc36e871923813c565f28b648a0f010c21e838f1e2913be03d84ef0b661a0c31486eb0bba216405f44ef8a0e13bc910cbc711962f12277c07b0f3e141c3d687ab0eea18f484a84ee9c130c046e3c3f51b8913be8ac92b309de2e9c5e98bcb14fa2bec5c48bbd0b3e131c8d0849d1c121d4c3f387e913d22fb46e38db289df48848d492b309de2f3445d8ba289df13bc453c8cb175113be24e8aa913c60f248ac84c709de162c45352b397324a4e4658b9aa443232c5c551b7934e16328d3c1ad227f006408e46e38b661a0c02d86290dc64ad42f05055a0aa2da26e3cdc70b9d425630e8ce98b7233a430480a3212942fe5d4881b1745417e8288b4e98cf2e1440d8b8a914f167c24e88bb18ce229c59b866f13321bac6d486371639404685f8bbe98cf3fa445d8e7a920b2e5440d8b9a90272ddc5c48b3525722d8a283c8c1109a02fc633807b118220f440c86cf0a0e23143cf87ab0eea204c949844d20fa2ab44eb801d0022280c4ea8a051422131c24e901090271e7c429883d1032456474187ad0f561dd4959844f0cde068c3788637120a067c40988750e762c8c5b391b716a11cee39d830716c62d6c5a98e8f093a469a0cfd1591d062dc45e0819f1789241640c8b7d174e2e345cf91e71c66127448289e89027204c2cf873b22c1204e4858877185a25dc4868f9c8e772dec5aa92b9164d1a4626387e51fd501ee03d8caf01b117be4678b9880f70364910807a82f3204c34888ae80f701ec3ba80d90a0e417c0bc873b1d062ddc5d38bc517962d8c59a86ff072217bc441505f919e4a4a0bcd05f01b21ebc3d185b30d0619947c992990bbe20f442981788bbf177c463505f80f644fc82f92b7919e2dda89fc8cf1795417e3d191590f5e03642838e830eea18f439d8bbd174e29f457d929317322d8c3b28b89093a167c18389db135a1cb42e585cf1fde36941548dc782ea19fa39dc8cf00f5067e5db8b9317422e0c5ae87e5093a0c1c6e3407b9d062f2489f807b0e76067c3d9473b81b21cec633c8c110a6417a1b1c383169501ee89f8b3301b2141c5d28bc30dfe2f3c5ba8775172e167c9668bbb06c6206441d92b716c20c1c03d43638fca1bfc57b8a792576231c5b08429060e088c22d890b12de27a46138363227632d46338105020607a426652cd81b2141c5d28bc316ea1e845c384c70d9e4adc5b08307251b3cf483b513f81b2141c5d28bc30dfe2f3c5ba87750f5e1e8c5c38bbb0fca4b345cb85b30d06016c89f866510323e4c94652cd898e167c24e8feb1fde206418392bb16c1425633290950cd94b2e07f838f06bd127e06a849ea007040c0669002a59325f41e94f099e122e9240ac81504061d12963c5810a6d4b165d18c25162d4b0e1058a309aa7006c3878d529f0f02347c352c182fa01ca95fc4bd147549662a39258a54f2d1437b8b46a12f10ac74045df8d064a9a165cc3505961992288c6ff24e114362c29096833f1a0c02d850d0a22067c2ef476596ee2e645d38b630b3e0c1c48745df8b661a0c02d86270eca177a95ecb99174e35b45a652bba546230a952d2a517854ae62638be4a56f4adc462844d1e9d4ade22588c497cb3874617907682f3199c377819f02f22f9282fc68300b6417c37792b5833e1d92959c853107a1bbc0d1844ea55b113422592aca563153c33652af96d2461474c8b54a55b1b3c460801d0022275c0098015103228146f18a02a5573d6c1ff9084a55320bc3fb8798a473225c91c52a79a96417c0d487648f331c348bf87db0f321d12946c8c703524a32952ce1d16c14a8e226844b0d9e3d3a938c8a124e1498e1838990a1470c6485145ef94262fe450c8c2d142a0e4411183070bdd439e577926315b5428e22290e721453766009801513a91b2e22288c48a0f1b2c2838dd894431fa451052a1a5422e02944c75906ae243a910c6872441141e2dc92890a0e) (ReplayFast.packedGroup 6 0x1a1c5744575828e142e92a868712c622bc67a857504ad05e6692880902f222bc387869305760adc70f850b10d13e1631c88869e7b0cc4938896082f305e44048cf29c8f2ee45c28dc5166138ce7238b8c828f01ec64781469b172d8c70e8b349aa7154439f494d8b56253260bc2051f2d092e8cb85470cfd067e0698385182d051e0a3807b04962e645d3859f033e2e9c5e28e7519fe32dc5c4804d16c62c6c6db845f1669067e1258b77169a0fd41808b99174e167c5e2814700f6067c0148eab110e2cd458d86331f0a289c4b08e8317961bfc487419f84962d345d38b99178a051c03d819f1cea354c294c529144d354e5e9918116ee0fd42cf8bcb1b161bfc58d88130e8718dc6a9419f87b6230465788872532222417486330c6e067a125c1470e86092c03d8e75196e383e67f804d1b6e232c8d54db784160edc6cbcf9704ea09c417b824c849701ec1ed88c119fe0ba4125844e9877079467348a78dde49443344743828e01ec3a18e7518763aac0148a27114e2a646cb88cb16f1365e6cb9292944f1c343fb873f0e8245545134d978b3e0fec69e92e10dc6362e1808d5b12c2243c37f921b179930ee03d87431cea229c61d8a989aa70eec4474d3987020e2c5824c3b9112221c31b83bd0a523f9461d8b6916f22cec5a88335161130ee1fd9293187633a64658b649877167c970899b12de33b422d8d5b16912ab615a88688e8701ec1ed8caf1182221c44486cf107a18cc31b819f089a41f48258aad25562764842801d002228440068a051ab6167c4b0851113ad067e22783bd0352067c43c85c10b7e4494042473b8e1a1fdc39f874122aa083410282948a531c343fb873f0e82455410481ff0529092e462807b1112230441d883d195e140c125852910f221f42e085bf010a08145318c3b03c514a60d485290cce19b42a785370e1e21fc19c8742833f199c336854f0a6e4b546a94147828e18749774147833e2e645d38b7700f61cec5e99181174e2ef45e28147171213a4183830116c633fc5a644e98b3e1bdc79e41478c66223c0a384e88e77067c5e28bbd17322ddc03d88c11112221c3198637163632bc3678e8325221cea605c5b90c3a182c785903295530c1c1ff8385200d266e183838b1b6d13be8078b6688eb2e845a38b2f162a468c5c1419f80f6323c97392e900f6067c1d683b1076611d45b7916116762c8c584900f1cea2d9a23ad2e7033e43741d983b1075a4ba41fd8475176e2e845a38b2f162a167c180900f09de2e0c24786331b1511d6973819f075a0fec44b83b106a24ba423a8a89173e2d14596859f06023e144b08c0b121d11d603d88870dee4b9c0cf83ad07f60ec4974847525a234e223ad2e7033e0ec431983ad07664ba41bf859f08ea4b8c371c8cb169d11d669183db195e1b3c225844d20fa4ab41098aad209600444f4800d08b5067e97392e906fe01ec0cf8b7116de45845a886f708ea18dc1dc83bb028e2cec7f28b23241a2d9a23acb6b16e201ec584847516ce18cc2cd84e90de20f6c46086cf034620f48424475893a131c22f8d81164626ec1db8bed0eae2cea0cfd2e725d20dfc03d8475176e2d745d083fb08560c1c2cf86e31336309458a83bb028e232c6918bc7195e067a4cdc89712de26446748e0e8dc72e841bf86330c6e2e0c58a849d200e2d1c1db8d230dc62cba23ac89725ce4ba41bf807b08ea2d6c5cf842b060e167c4cd8aa90776051c5968b81098e2f94605c8cb22b232bc5df4aa986fe2e7c2cf899b162603fc612896f12ea26444ad91590bea32bc26384e91701266e319863717022c4c2638d97184911d623a92ee828f166c68f86eb028e404c28c847b133513a62cd86f10dd6061461a81c3011a022c27488bb90d2219c3fe884a88eb1bdc44b92e725d201ec3198637117634e49758b5708560c1c3bc849d15c6299437b889706fe32bc4608ba3103238cc55491e71fd63fbc4ed83b708ea13146368bf919522d049208754917718cc44b863725ca1bdc1bf873b204a10bc81c8fe5076e22ea39dc6f706fe0f6c65788c10852206481c8fe5076e302c39d50398b3e1bdc4c8896f13d2309481c8b52a5d32da497492ef80f6221a974c3fb17222e4c1bf86330c3a18dc97483ad07622cfc4658b270602287c5cd87e5195e2e52974cb9325d22e428d1c59f201f0e6c01748bba346225c37b8c0b204a22ec5bd8d3916162d4c592859f060e10f407f838f201d468e5c88d3b16b62c4c5c08bbf165a167c21e84c723454bb63a885f4a5cb2c1c18392e4a5d7232c812cf2f17162ea458e8b65098e4092974cb0d238a2d545bd8b8d11960e2c18387791736309465788c112e62e5440c8c2d1bc54b9e03d8888a5cb1bdc5858b0f0b3e3cf679e9038a5c70c049714a5383ca294a971c3fb0dee225c97080d30662258448788cb1e5d4b864658b1ca3eb0c1c8068e1c80ff0c1c4c8896f00fd365615d807295070c442e085bf1b2a47d454150398b3e1bdc4858c27093a1de48be91450e52206481c52df816a05ec07752dd8ef631aa96dc6f7093a3eea96cc78116594b5e68584f898df31bc67352d580321704963866c8aeb05f40c18e110cd215d4377527d9a4a05e46a3407ba4fa01ea7ddcfbb0b9549f693e8962a5a72d3c5c58b371e5e388a8f3d1e7185e1752966cf3d121949062159240a577))) (q (q (ReplayFast.packedGroup 6 0x42827aec3131f363e941a4820d01ca01ca19ecd01002a35047408f5d06790a5e7ff8296a5230ef4444528786320dd27bbc79f1eed49f6368924588922312911cb27072a2d548c29222a487312c367911322a21b44462434586320d12910c039006a00dc80b4f1d9e3a22ba90dc44722f2112400a92baa35314cc90a5113888e4a1a770c31906ee3b841be43378e320cda7acc49f065d383e299829301092a66082810317dd129e2538a991675346e1c485689533051c35d92550e7724545bc44a79a36129c93e873b028e1aec910473b9eb21bfc0a386bb0d721e7c65b8a990e76383c5e54f59828e1aec35c879f196e33fc54c8e0f009a36dc3cc4a998c66166c4478f591fb1129e68d84a7153249545e24a99828e1aec54c44a79a3649540a386bb2522051c35d8693094e1bdc7224693912e22745e944a7a226051c35d86a50d2633fc01487750f564ad42538bd320432efc8108b8a8d27167c34988cb16c60c1c25f8991163625bc65b8e1d0f5a2cd2349cb650d260c1c65b89910f5a25bc70e8b36a22749540a386bb2565346e0a386bb169e2d0468d923d11962d3268dc1470d762d3c59f8b47168a232c5a68687115e258c3f18cf5057e01cc0c191131ffa346c59e511395d2417a6cbc20b1b2d3dde3868f76a17f27a483b4e45a3522ef2688cb1316b6319e6e088139b76266a3ccc813174d14a60bc87990d762dd45cb8ba50b3e2f0c35285290dee490c5dd452997a210bc44e89d1146622f4720881b0d0e2ba45e44333875e444a0bcc799066614a4343817915d24562294c6bb24421aec19286f70dfe319c6888e450f3e14a490d4d11977e2f343cf852898cf1aec35c86bd0dfe1bdc37a832518ce42fc68887f72435344631987ab111e166c68888690e82004c15a8267041d42fe37b8e4591962ef2633d107177e2f343fb8d1086671e6435d833317262e845b88bc70b3e0c0444e890f12c20c045c9832507ea356c4658b15178a18dc0bc88ad23ed0cce3cc86bb06662dac5bc8325122a1a1c45788b3057e107c0c18d1b16ce1f8c5b481790ff22dbc9228ffc922b232c5bb43338f321aec3528e450d0e22cc19288af057e107c0c1816f07e61f8c18081790ff2464c48a8d1b18ce2ea45be8b9f217e10bc24e8779117a0ccc51a4c678b3e24bc4c8895b146648245c58c67085e22f268dc6331a3524561808b8d14c22a8c5cd8b91120a34ac2178b27117a00a451a8b5512ca25c44968381184a16a42d589149c8b1e6435d86a525663914948cba9226b232c5d34e458b3e39149488bd3177a227421789d1137628cc90488bd171220648d0859b22694a462cf830107fe225c497890f12b62584904929111962e2c78b8bbe9c8b167c180929325462f4c44e89d1121e26ec4b0920914d62e247228b34a547167c18088972042243c4b088cb171629ac7228b36a527167c180929317a62c6c1fa889d181e356a949c59f06020ffc44b890f12c24a46465927b9ab62c72937c8cb220d34463d5859b1a21496e6ad8b1292570bdc495525191962e62914cdbb0c8948366b68b1ca2a3004400a9150a3ab112c88a474f94d61d3c70e4a03802200540098a02a2fb0eec71f51518026284248ac38119ce0cc40f68914a1bb1c343fb917ea0732d4c2748b5aa0172df41fa92d09f0b0fd41808d5b14d62c0a76dc2ed1db505e63cf8179110d399e3d58f84929f3cfc942492b8f5a21823ccc14717861e6449586f7129d24ae3cc81471256253e91e8bba92571e640a38b75174a2e5c5e1807b0d0e0fd4180859f21ba13a44878b8712c2166c6ad86eb0c6a2c623ccc147178601ec49586f50dee1bfc5dd8bc90f32390249ec6350b36399a3ccc7f7105e231c42f87d90f32166c8aa492b828e2dd45d2807b172e0c045e788970b3e21dc4c08977121e25841fa8bc30c7a3904805903916c2466c952842b19ce36d471482252472253c15081f9127a0ff44958f54a0172e5c18083f51ab62c6438f8a6b09d22ccc5c380490b3618d48a885192016146a8b1c42d1ec545462cd86351f69453e06a85cc803f1dec00f4e9391423a4a6e4d1631b9101fe44e807e86b31df41ac51358fee475283ccd4122a140863bc9020833f0bfc0cf4a838b722a0a83ac7a120f141c63bc917c8e671c643994c8b863a41c25f1d13519152a565f18c09219920fe41f88c10d761c4c36288c30362328c3b98a9505c21f848bf855120e91cc61ae81050206453a00fc731003d3b2644f8ec8884742f421150d3912e434a81dc1692075480e0369228a3ab1c348ea51519a024542493c77b124d479e030927a9bf70e546fd50a780e2429a84fc223213d25163c089449ff70c4c7fd51db8ef6496a8c1c0712305420e0d890828e6721e439951c78b7e476a8bdc31b22f544ee37f913a9b6b0bfc6da494f912e253a608c717182146063bb8882a24717a489151178d82445a837c71120dd44e61e3920298171adc60548158e222052892c6bb118117fe2c185fe9bab1b0489c49fd8e16375245fc8b9230106e645f81b88c070c4c4fe40bd8c0602f242bc47d10ad018615f8060a1bb228444e8bc9195e2f42825c44d210940e695188c4a04b2024457501387ea339a7f5c8790b7e236a7cbd1c716b934965c68b0d13362d52349cba916f22c747978b65060e40344cd4575a4de2d3a0a3c1470aea) (ReplayFast.packedGroup 6 0xc7c118c2bd042904a63d68743009a00a4094808b05ee0a341db827304ea452c118820724be021c165cc3524550a3609482f701161eb43a1804d005203c479b828d08520b148a5892b1c9e09bc0f282bd186a01cc40b81630fa20fcc3708bc717362e2c5df8b65169e12743bc86f724ed0a3609482f70116023c3d68743009a00a40788f37110e22241bf82cb02c6494c1f68c0725a20a347328e8d04de0af461a428d90ce162c372828d07d20bac17e82192566224c8ac833512422f1c5d48b8b177e12743bc91449243224c8ac91350b3e26444b7856887db0bdc045808f0f5a1d0c026892b103220cc7328263112609bc17e81e507da2e6c5e986e99cf6446a1f6d159226a49442cf890f12c2232c97a433596ae40e45ae42cb85960cd461a806118810cd614692270ccd0b2e17b87ad125621a417182630dca310c1f642638116023c1718e6507e20fa490c826e8253140c3d68743009a00a479b812908ae0cd42c984810d1230d417c8e6905660af4968826f15a20fa2094c7ad011a059c09481a304c6212c4c582890dde217c43382b918690a262cc86e5247d098e094842902ce1eb43a180291e6e098c3fe8c350dd21f42131c1291dc21eb43a1802901e23cdc443888905120be41338263186a0b2c05491d7210621e443e8e0f03c50a2677084b70abe10a40b3886110d21b943339083051221f41f786e987e61b845cd8ba916ca485c5a746e1828a232c366cba717322d340cf8b1a828b232c5b1412982ce02343d687430052497c78e8121109606cc44386e70dd2474c91f855110bd03c63cf8129028a1ae435e80f11aa640ac6f286cd058a0b6c1708bf710c2203483146cd8d9a058c96f8c0d230601cc2cc8d0f17ed1b361898ded07e23e6c16b8bf688e70b6c433418d80363b5a078c1450d7a1ae4094879f1e6e1d0c02692e9066a0bdc5fb89210d12058c23983f324e60c8444380f10dc20632239cf37025205143cf8743009a4ba435e86b9066a11cc3528743144e3cdc3664a2797362ea45b28b4f1b562c72366c8cb16c610d46e444738fee1c34912414582521e7c0a28473011e164c22b925f0d9a354c24086850d1230d48d492908d9b164c3cf874309021a2461a8c0d05f239a2240c6ef24a6070c33381831ca111ce0a2848102523cdc5138d531c2240ac23986850d1230d446891a888e702a423986cd040a08348aa428d81520a341419155a456021a239cf9b08261664239502b803a280c8a889d71d0227649188f509c23354c6f2c79f2521354e3cf8c298c6e221a513c4810f3e1d0c02692e9066a0bdc5fb89210d12058c708492185ee1e7c606807312560824732826e866b3ab400e9151220e3a044ec83351eb512067bb87f722aa438469f84b30b321bac31b88a6828b1e7c046808b110e05146a9884b0d121b94606885e828b3ddc7708f1d22aa34fc8ba41298f3e3cdc01692e719fe221c4448a2709021a9435c86bd0db2235c2208427185204a46f28144884f02f48e34129863237f4614870f02d2109c09448d7a2a2235c8834481a5ce00b43cf8f3707ba2484047859321fa160445386850d1230d46068869056a387c53184810965248679b83dd0f3e4b9c67f8a27005a2484220910724de1aca490d25f1852047c8e348d7802a0044009801d1406275c7a88a050b3e131c3c0902a8d672e9c5cc8bc515f62afc5c48bcb23423ab459a8b1b0b3e131c37f82c30f02010c46b89211b2627bc2b286b30792150223ac475176d4bee4378899172a391c5a452f986320ec41a28ca306ed485e0cf8b1ca3fb258467344278a6e3ffc2134af585fe2bd28d4c20d2339437e61a90dea2372f1c5d48b8b1ffa2efa614cc29063237f43879217223542f65d38bc517122c6c59a845f16c53c76770816724be47f40424ee1811602348d44e6d841a0d326a9c16723ae199c91f915510f2354a6b4c3bb1cd90f760b3808b0632110c77083f11ffe497c1f58111186a48ac1ee80851c1e077491f85d9084f01bc21349638d0e258c78e8419217a155c62286ef0dd6475c31b81c2980329fc43f8d6921d5051619081690022030c9398187028929d653a8ab715e6300297bca6d155e2bac600403d808200f430852f5969a2d8c17f8b4d16c62c6c1c28dcca57704541d992bb1ead478e22a91e29ef70bdc11b82729b17362c5bb4f71978a2ef437b8f708faf1eb47bd46cd862647b40b19272824716e4189887f17ea01040b487d70d9a048c00880c3068249ca614c711185149ce93983eea5e721a442f82dd05f54bc65cc8bbd171212748ae52ef8fca2d22975c11b1a813dc63bc8c6897eb0c7c7b84191977a2e245e5877918d22fd40c852e18b72182430580a325c13dee1dd8f7aa5d31e9c6db52e7876238fa7e5c66d1f96199a774c31908823ba2972c38107122c7a5edc38117b541b6069906ca5c708243a052e19ae619b296ac5b90c12028c33252d1857e109a686c1151a194aee6518378a55b00f401f83789e8318942dc8f41022a15bc3648cbd0c194a8e15783e880071bdc3bc8002a29b312c367927d0039094e4d8892d0b960c2c18482529af70c4c38d829325564534418801302ce0fbc6bd8f9a8faf05a443c87d7254619b2390c59f0e414aae419829122994a8e2968f9a9c73202c71c529380da08345314f5d87723d727d2c7a7076e)) (q (ReplayFast.packedGroup 6 0xf6c2248445088e230460583dd009a4ba481585810af6229c0f086850d1230d42e091a887bb0ee463241e18cda05a41f281e110fd0926224844708523d6c889833d1d5a007412489d8850f131c71b413d827a350497c413d87623ba2070c0bf0d6e051c35b85b90c3a182c8198e25110e222c96a80a30f3e1eb461a866d050e0f74970813d0de2164c42c885d197a038443f43dd8d6e16e48198e25014619b430e856f1e8232f492982eb8b261bc205fd045017d0a0e0d186f084e70b14239845684c71bfc3e3424b97362ea45b28b4f163a0926204819e84272e9c53e8bd315f62d8c5a68b1b04261914203840512de2fb412592b8842710d436641e18e1e1c440444179864233ea05fc881017e05e425341919a46098c5c04163973e2e045db8b5b239a2cb2094c213177103c635c86bd07d902fe79b80f1025202fc04581e106260f740b1883305c60ba416e915907d23e6c2cc868509021a940c8877505d5064665b886923561f8c465828282c703c409481e107ba0c4c05f8f3702c60b6c170824904e60f7c2cc88591f36418c1f381e50322232c25b4191a2b22e645e28bd316c62cd4111819087bf3cdc05f81e101e204a41ee816305c20b6c124827322ee1f8c80c828307be1a941f044b7978e2e6c7978b8b177e46ac1dc800287bf0b8418983df190249cc8f682bd186a1bac37784878c6e494a1efcf9b07be01842a8866885072f4c8d086e084e74aac6bd925d0e323e6c64080868493393c4308f9b20c63204036865a82c7023c27381631f36166412486a505061dd4139916885d70bac1f0c8cb178e2e6c8108ba885d72e9c5cc8bc517a62e248d089c08507058c7cd8599196e0a0a0b1c3131bda0fa40b18169055e47b2141d1ab011e139c045886710be0b5c1f088cb0d65098e96c8bb683c302fc0948f3701e2078417182e905ce0bac3e841e1817e04a479b80f10506098c05f808f09ce04a479b80f103c2162c36f888704e61f440789159017e022c04781291e6e0c640168921084e49a4698837d0432232c5e38ba917162cdc80a8b1c83c3098c05f808f09ce04a479b80f1090e09cc3e8808b011e3cdc18c802d084e49a4698837d05be0b641f483f103c22192139c29124ba0f843e9928b02d209ca243c86710be0b5c17a83e12032205c96885510ab60fa4640887b10fa0c7c91943e18ff6301c25d8163228209ca175c319005a0df469983f084c702fc0948f3701e2098c141c44125e21104568426384c61dd405f808f09ce04a479b80f124be09248b982730fa23cdc078915924be02fc045808f02520c640168921023e471c1be8dfd047a1c74245865f0cc909260458481186a0a0c17a886505d6018472583e906320922131c0bf02523cdc07882630fa109ce62f8a3b010d098e0458f37063200b4220925f023e0df416f82d907d20fc443081e182c64b4205fc12901e23cdc2af84b703c20c4c1ee827310a602fc22b925f09021a143448f9b2546467205fc84d017e214c046826309ce212c0d18d7b24ba28ec3778f9b010a3abc61a427381e204a40f083dd1e6e157c25b82730b32164c42c91b51f360c4c0b3865d07de1a2461a82af051623448f642738626121c1f0845724be09cc24088650d0a1a2461a865b857a46721f0c313011a196c0d186ef0de21a143448c350c6e2214468919d04020f8232dc167062609cc6f68fff07e221942098c3514de475a243cd7b24ba24ac7cd925710ca438422b82fb1d5e02121eec313005a4ad41d68a8315f237f40ed8c0083c33cdc2af84b703c2121c429884d07ba115c04681a310961bbc3788ee10d1230d431b80f50cb62fd481d808487bb3cdc07881290abe12dc24388530eea00b41ee892107da160441888a722b2197e33788cb17364b4c5df4487825203c479b855f090e1f4232ec1670152475c91f86671c1e21e43ed44879e6e0c6401683dd07da164c32e886505f60adc03682ad090d19762c98f3707ba00b418c892b2032289c968848783860fbc377865f0cba1cf46fe848709c9078679b80f10252157c25b925f0dd2214c1318481186a46fc0f087d095a3232c56841e1863200b46fe811f06fa078412346e99e6e03c4094855f0dd21f4697887d115a32f1c5cd8b8b177e2d945a78b3708124b9417f8f3a8903120431b86ea944f396c537801b0026139439e492ba406301a3e8c8cb25e11ba679b925f063200b41ee827307da047c2c9837d0902219412380611c95157e35c86bd236912de09480f11e6e1ba467f892b08ae02340b387d110963b846bd84b7210602142af8c351f363aba3e8c31321fa16647cd83ef206e0acc61a87d1102d24ae3748cb719fe0c4c09480f11e6e497c139892b04c640ac2c98e691062120480c8c3501de460a495c3131c9e21847cd9257102e406415e91ec8dd304a461492911e6e03c40948c2912420f741f6859321fa206441888cb0dd22e6a490cba717322ef45c48b4d166a468c58d46e1974e2e645e28bbd1ffa2e221f6c9d91ea2376400e8a0322a2468c7ad427385f60ab415b83e884c7023478e884a82533cdc3d68743009a04a435c86bd236a0bdc13183b7111e09cc36f82e710cd098e79b80290f5a1d0c09486b90d7a46d417b804d01e2098c162833590ce0a3636f888684c70bdc35e86b90f5a3cdc44386df10ce21a4732826304de) (ReplayFast.packedGroup 6 0x3abc5e186ff125a25f45e7845b12de14a45a586bb00f6063c57b8abb14f210ac1fd8e1d13360f4c5998b1902a606fc68f8b8709d22eec10588c11fd620640b8466d96122bd459d4171860e167c49689f712fa243c4d6899113761aec7e5866d0cce11b428e866f186a1f143e785cd053a22a43f5827b04fa0f4c6a981711ae1281686c9180807b233c01e47658fd61fb447d450d802a00440098a04888b1ef41e8403d9c361aec3b285b913e623046fa803d18a2160470a850d148619b430f84451ae51d963678ee91e3a2ddc7418e1b00b63abc35d8bcb178a1bfc5cc8ba70b3e3ab43688b630eca0c1c509899112de0e344cd888316361df40df8d1f17113c767748e1b24fa1b3c7564ee99c361aec8928687118a3b046288ee9148647a42c08d409dd33b0470d86bb00b63abc93c8cad247a49544eb9151002a004c6ec8ae11eb605ac3bb8a1310fa41e44414ee18c6a1baa760c6bb118a1a1c0d49175188a48fa757c6bb19bd386e35d8eae9093212446046d18da2386a757c83d11813a5666f80e09ceb25946734e6b8f363622734ca4523d905ae0088fcb1ebe00440b585369cb71be43e24c1b971a2da45aa8e3318363492728c95b0be9392e4bd8f629c6f20344314e118e163b02707c2351a0d188e08986229c1732f467e873e9beb16e40d681a90a56290a01ec011007937965f68ced1eb2172a6e4c22304b936ae2ce89909af71c5c53f4d6984764482035c039006a01ac5534d5392062ffc08182a29a6748445ad4ae1803a004400a8013210a37647ad859f15c22812698cb87093a2eea572c70b15c9343e3fb870d1fc133ee531820900e50fde1fb88f8991b228437c8dc299031e34385824898873d6c66b8f50988300d408344b78e261e6c25b4c2990822e0c605c783176d30068058b4097ef2c0c6338b2095c31be49384ad187e6339a11cc79d047114ae295866c9507275c41a87950ee129be1d780491ef528ee56784cf1595289e9478b6e940301247ec496384962d12495c061214924865de8cf1178923468cd8bd516951f2e3d490d0872746c41c98b048a5715f42418fca82d701bc295808502d51e663cc87ca8a5b2f2c37c8bbc84972d6c908824a84db1e74136405b8d7632bc02d416596ce2dbc8388b6a82c3018c33286670a5a058460381648bbf131c5b5452f843232d202dc5b30d761a0c332805b11a224842cc85930a6e382c2ef883d0a5e06a4462492180b6059c2d986830cca23442cc85930a6e14bc223904691a3016c3418fb50dde18ac929427585f2081c13a48a7809a09ba414ca01105121765a38f6316e1213638882030e8121063bb87fb8efa2e023e9c2f904ea0af443147d1876a428227cc27f09f11f266a488b28f3321ac3e4473d994615b238ecbc917761f945e746e98f061e14592423984721dc2370c44b21851b3618d915a8d6718c46b446918dee0bfc83b81f319191a2684b90848d0b037c2f1465f8d7632ba32ec6311159196e2af887508bd19163cc8bc48af747dc5b8456f8abe131c4388d808abf131c111838f01fe2b8483b42438f26090a25bc8411d29083e46d8ed7041e01c425944a784760ec473b8e34890f266c58d4481a1d629fa190c8410fc109ce09e927d027a03843c98c4b0d9e090e41a90aa83bb07745a24179888e430a09ec0e1028e0b7438a87170e2604f40b381b1064104f60bc80e10f260b743858715028e1adc35c8eab027a33fc73a80f109c220e4121877082f303840a38793051a1ae41398481002205e416b8d348903038416e92790e2e1c546fa447388ae0a5a190c08b010a0c8414b423f847e004a1f8c55909750f9e15783ee868b3cbc1f042dd828e03843c982cb05ba08fc35e8012866b1f8c77f431f886a2d8a16ec0e1028e1af43c982cb080e0b7401f801120d605e216ec7930596005441c828906690b2e2c185870ed50a5e14b83f085130b7416c876c828f03840a387931112258c38987170e2a21e41448481010e02149378a0c85131e4c046808f011220dc2c9925f21fa115c1b5836d0689051e07081470f2620dc2c981e110ce217c15c8c350dde1bac243866884972e7c5ad86451625084e5d48b4f16ca191458e41df973648345d441dd97220f9492d414781c21e4c25b81df002e006c18f823f0026059c7e585b91112221c31986370512051c270876f17d207741f783f103460ef437786851f35077e0708793096e11cc240803f05960f9c10992150906077a109c79305ea139c69a41df81c21e4c23984b709020f9c253896323e218f43b582490ede20e40b3887f0632077c4438add0dce084c09081b30852232c12544e78dca221a25bc793105a380c27390df059616e425b44e785161ff43ed44b7910e18cc27044a7a21240ca109cbd316c610d4109448182d202a495888d088e716fc2e0803e880f09246518c510ed900fe01f80410edd0f9e332866702ce09242418040807b0054009803c87cb2d1417f8b5a87c32e6c5c58b4f166e2c748078bbe87bf21ac97d43db876239aa124c76f1cca1daa0a3c79b09c231640a341e18b0215f43b5414789c200fc3b740e1a08a038435d814712c6230440c83db0892111c60581e124861b3c657914d140645e400a8dd90022275c75686911409078607086bb028e258c1ed8c0b03c21b3c3cf8c290491078607086bb028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d4487866f0dfe2ba42864d65802a004c00892ad0632478a62ec5b118b934563d58d1499370fd479d4c8b94f61a5c15f88ae8a2716542894c4f8d2e1782580cc4f0edd2a864678a7fa04a2832522cf37138d290e2d487051321224630d84d70c1d1d1618890a08dcf381c5bb830716c5092630381af0491129e3cd831121ea443c25345c38e163ec4761436b8096146a1b2c36b06ca25ec67684291af20fd418081e507a20cc413b80c50ece1c5c0f1448783b2137411d87910e16414c6b48c8b007e0c6c718906f25d512064678a9516ed11f67ec808d1d2e11ce37586f1030a070a228c88122610fde290881d0f890186030818b0e321d142ac847d00e60ac43ef43e78b6a12a42f280610e890f8e573803d15fd0dbe13d83d086730fe41fb42df83aa29fc0598480848b21e42df85c1007e08d476241e18e2a11ec7df41b386263c4420a88b104ae29140bf83e681df2a543c98cff1b1203bc00d87151f7e120c0d9882d0eda091483587e083671e4c6478cff1b1203bc00d871505be3efc24288870c5218cc7a081e116ca47c40d942df8f2620d43b6824505ca0a2414688c6858b3cbc01e82dc83c31e4c4438629191e07844658a9c83c31e4c443862919fe3624077801b0e2a3efc25e8cb7191e3d0431988cb17122c6c59a8b6317322e9c5de8feb008636043c38f8109e906ae37c8b5e828f3f545b141218b3e01fa077c793110e18cc6c48c8f035603bc0908717160104863c98f4119fe362464788870c6606ac07781e1106a2064444834306720cfc15781e51c0618a465b82111f7e01c478a82bd0dea21e49638869152a0a3437288930cca0b7416f82c5024211440a38b6f16ce2c8c5bb8787093a26bc3398b6c858b0fbc1f481a905890b7e21483e91d6d07863b587710e2e09141b782d9057a21820d5c4e120e6023c7ac40ef8f26221c31486331b1233fc6478cb71e82380c0778fbf0dea21e443d8a9503c209cc16e83e311260b7c40c8837107206ac14b8473085206b404280c3018a11442438ff9135a330c7f08b8b166e2efc73d87871485121e7fe8fa488a32d545c68b9b1c662e3c5238c9b1fc106ae96f9253069a3f440308e8d03561b5a16fc771048a0b6417282df1c9e482a1f1c793106a312c122877083c31e4c67f8a9503c220d446088c30ee21b1c172844e83c31e4c67f8d8901de3efc43d86f51c06221c3148633191e32dc7a0812107e60d3406281e11122051e1fd8b6317a62e9c2cf814683c32dbc5b38b6916462ddc5b991610fca3592090c73b1e821e4c6478d89110e18cc3148e0319fe40840d98cb711120dfc09081531f7e21e437a814703c21dc4122808f05b234d41468fcb05bb38f45508b8c83c320dc41c92510b3e2a8400e86bd1f95051e8c9830710ee25dc0a391348367464c5c586bb166e3cbc5e68b79177e39ec3c38307229104868108eb723261b9c10c876f0dea04845c586bb166e3cbc5bc8bbf1cf61e1c1f14121a32604844b79135122a34946c783070b3e46420a3c8cb090d04864bd8d8f0e7503be3c98e0311120dfc44386291b1233fc6478cb7002e0c5438b81210ed61dbc41a88371cca086416e8fb50b861af40a3845101de0d341f9915703c206cc0a9902b1d6f3adc89c9188a0571b9c810c14516c91b9e449900b12de25ec94b873a83671af433486e703653a3e7478b62a0173a64505836081df4b7c07781810365170e3c988870c52005c18a8c8f0b8539ee73d8bd29fc33f8445e4ffd97562ecc3f28bae95632ac45ce4ff98c0a173c7f5cb89093a2ef27d2cb9d1c7a3e927f0c6a922693e965d58b8f16562ebc7d28b7e9fa30d342bf84111fa13ed67da834d0836351c7e8c59925e53ed61a080ef031222da16ec8350f26221c3148c8f1e822a5416e4fa58df2359624e87871ac90b7638b8315002e40648f682bf084a0b742e1c5c322b53d063c9870b1e82006c10288870c6618a446d4f59906e43f271ecaa11c793d063858f590f26362467f8f41090a222423d8d27067221fa7afc8cb17653d663858793007e0c5c7d28c7b19fe221c7a0863320e61384144824520a50a261448d349e831c2c7d88e109903384441b8c809e3b1b0c30e860a9e371b043754ee99d8233f404690908f931a5c3e44eaf9d5e424274ac6171d063a54760c6170b623f446304e958c2e16c474a8eaf811a06bc67e90da9d2b424408e85e100321a7c25a4e838b62178c07680b3003231848ef860c8d0b18c42db86849ce3137425a4e1b86fe368a403c8b3100e302270ac11501e537d640487349aef13042628bee89a71afc2694387870e0bfc3c18f06882f22c445784171811354e3cd88889a63031453f4c438e2630d63cd84a68bb735dc2e744fd89fa12cc27085db1f4107860f0853681b300f406c4aa18b42167c5ce4a43977e3cbc5cd86bb1ac9282645785570de522a654a8e70900316d42db8a0882a303ac1dc8631215205423fec8710cb51f3e2d08bb48da30e5c204867303690a5638688010e8a083410282950a9e01ca35dcb9b1e362efa02dcd31172d00f602d86bb1d2a00f232fc38b163100f632f803c8d9f1ff455088608a5335046808c4282e31e447fc403d8d9e00f203dc45b24d900f601e8e1b0d763d3c03d8df513e501ee01e8e1b1e9e49f45ba86d116c20c1c7608e8300b62e5c5d2859f1792) (q (ReplayFast.packedGroup 6 0x441c00a80130022003402c8f4f0732201c506803d1326169c2148d411a02425c45183f506f60df41d788e513b228440da8d5b0cde258445788c315d2243c404883522b1201e02c88cf1e9d180e00a801300223d6c301829702da01b42098e488e430ab413746b380b223347a74067a27a034c03345538b36415a274cdf11aa244f2216ca4b100d0fb64518159036e10b435580fd1c962402058c3010b4e056c07c80c71fbe02c44b4416b8602432202cc013002a0044020803b1c0e0054009801100b213a46ec855313b205ac35989ca82d701642a989d90c62004400980150e42007402084e91bb232044eb84c70f3e0fb4740816b220e10d41118a9917ca41dc4e389ef13e2256c4bb80651c5227147ad8bdd09623d7254cc2230f020e242638015002600444d2898300621bd443888730e061bfc38085690a1a25cc4ba87f7183230b44ad87410eb617d435881e51e422a622a9c013002a004402c87210aa6007246dc65b10e2117a274c0110026005402c8721003a13a44ec855382d6441c02c83ed1d02005400980110aa6283489b89930b4e1aa46338a448aa705ac93744e980b218c463c89d70dee0044009801500b218c462e801d18f2275c26383ed1d0205ac88384350cba333c7a88f5b044641dc6178e2882d701641f68e81002a004c008803d0486264c39089d7003a169c263816b141a29ec86583f31eb60e0417f81cb13aa1de437b84e913b219747a8907703e631ba274c4eb1b0203fc4df89c3185a25dc94e903e82d701640b58dd903971e7c65f416b807a264c44a824313ae0044009801500b21c8400e84c70b4e0fb4740871f0dee05ac4e5865d0a0627647ad81b39b020bfc967416b8486275c0088013002a0164390801d098e00f44c985a707da3a0401d824f0cb641dc4ec89e90a1e26440068f5a80b30fb47408015002600444c180311422154c4ea849d00b21dd43c987ad13ae03847a886f7132616840b581b3112a19cc2eb89af0b964b6c3f287ef039626b4185850d18da263465790770d4a13142608ea10c9d06ce0b58015002600442a989d500b21e4c4eb86f70f5a3d44508849d07da3a045068057003a131c5f289c7211e06cc7ad416b802600540088a1100b21e4c07089930b42154c4ea89d70dee0fb474087ad1ea2441c44d926f141a05ac3378f1123ea271a0b5c89b0b420054009801125b60c1c5224059802600540088a110aa6275424e83ed1d02236c02c89930b4205ac4eb86f7199a441c2818f5b05fe13a400e80571d5a22543398fba89d3284427488a3112a271c79b8a0c999b236c66685031eb5333646d80591326226c00a80130022154c4ea8a11093a05ac4eb83ed1d020bfc2748ccc82d716841f68e810026005400880411a02090c3b791070a061bd444d8f5b11120bfc1dd890f13b226b47cf4059802600540088a1107da3a040208d01007a038409e91070ee2380c3b789c70d12464c281881910f20c1c7ad888902d60fd41dd86a513b222f402c8d5a91b7005400980110aa6275450883ed1d0201047a8838911b6271401e80e1027a03bc7df89c71eb63f9437a8dc691b7004c00a8011142216847a888db141a3cdc4e38d15152a3d6a68ac3ed1d020c1c1c48015002600442a989d51422403c1fa89d91e7618dc63c89d691b7004c00a8011142216842a989d51ea21e1c1f68e810712127433985cb136626dc613896b11b63d6c0f984091ded236e4d98d0b135a31b400a80130022154c4ea8f510f0e284424e83ed1d0203bc65b89d713b2088c31d8f011032162c87e45538026005400884eb07da3a04020803b19021e7c4eb88db1eb636dc7a885531eee143437f8cb713b2196c666cc8f003929fe24888d90ec9154e00980150022010464088db1eb61e7c01d83ed1b6e12cc2a9855b14fd3326259855314ff01c497948db802600540088041190203844c98a1111b619bc3398a7e91b7004c00a80111422010464080e1132616841f68e8113ae1e7c46d8a0d10122c04568889f115e143469f8f7695a30bfc43b8fbb12d6123c3a381e515a222c2580c809002a1bd437f873f0a1a34fc57448db802600540088a110082320407089930b420fb474089d70f3e102444a8b010dea1bfc46d850d03ca3ddc673848f19912c0620483ed1d020bfc43b896b1ab6221c31b89d88adf088c1c182ff01fe15bc6dd88ee87db35046808c7d1eb6004c00a801107da1c8400e86290052221c63c8f510f3e275c4ea86f711ae441c5808f3723652c068838015002600446a08d0108aa0df447291b291af00540098011007a428c0068993138e169c4518ea48e43185c62e43ed802600540088a111b1e35941d88d411a0231f47ad802d13b2034c1cb83ed003a1c840708e25002600540088a11132616847a88d411a0231f47ad8a03199a26d46ec47218026005400880411a8234043c9861d16010fb60098015002228446c78d65076200b44ec8d411a0231f47ad8041007617a43908c811a2a0fb2390c5e9220e004c00a80111422275c07089930d52235c0698013002a0044020803b0e42131c703cd151405235e0708993002600540088a11008200ec3378673141a2ba446b8d158c6634526c7cd411a0231f47ad802d13b20e5c00a8013002200f412190a3001a264c4eb89c70b42228c62b83f5141a356c02b8961003a) (ReplayFast.packedGroup 6 0x1f460bf8a148ec31b0446345538c6a01242a9473381ee17b2243c0e90c56313a01fc3b500921ea410587d1182e365c6938317094a00fa0eccd69090e08ec0ec8c51035a0de426e911881e71b5436980f28e3700d401b88ef152d1ace2d392cc8d1b0014344c6c51085180e0f98697189e1774062848f1f9914a62d090b488331e7c5ad4417882e268c34e8419116514562e280e116b23cdc5a888a316ba168444387ad16422a540b58b3889df1aa490e44e78e1a1ffc457873f09131564679442396620ec45af42f385e611aa0b2c44d0009058e459869d180903d619283f5065e14547c2920e80832cac5358baa80272ba43fc869b0d3a302434388b1056e0ac42458833106200140b1801309ce2a5425c8b4f085a2cec574868716861a5c59f87f90d361a744588c09056e0ac4245882d168e20c4419866f117622143cf87ab0f5a2d1459e804118021aa41324041800a410437881bf24a6068407a87330082238a0b1c6870d2e167416e861d0d863c7427381a10de1004e3fc8ae90d361a7434388b118120adc158848b106220cc41684b90d2e2a5421680131fca0c041d983b116d22c2459184e711761e7c3d584ef16dd004e3fc8ae90d361a7434388b118120adc158848b106220cc002882d103212e41f98697152a0dfc21684e711761dd444287ab0f5a004c3cf87df0a6a006400d8489084621fc1d9836907c23c7474d899110ee27a44b5857b02ca058c28ad25b1721058e7c2929a80271fe4574869b0d3a1a1c4588c09056e0ac42458831105a20cc25c84e711761eb43d58775000a20641f986970cde2a5421688790e361c3438c8cbd0026031407a8f0d066200b44b3896112d230b45fc890f19a6058c7ce8c232535004e38c871b00263dac37881bf24a6068439944e790a6139a245c7dd14be219424585930a6912e65748c090ff222c41588687105e32b425c450d92e224b437b8a26897322bc3ed87dd0d361c6429a4459973e34445b743599f0e230c2c388c4867b023c22b42b38c16188465e426b8b4226ba0c4c49d161501062dd860a803b10544598041003a00f4346813c8083105445888b30aba087c1898017008230140398ffb016a429a020c06d0312145200ec415116222cc2ae821f06261d841598c3300e639a40c481d70a290056189816d24e6115c6f640138112021c042805880232d9c5be8b0b18ce2d4a002c0591e9e46f407989d70d66441c41a88c1118600540098011008238444ea8d010ada15340028f510c06375479b8f5b003a235c227419980861502079c0591e9e00344669106801b350401e899300b23d3c0028f510efe0054009801101e6220c50a800d0b4e00742d085ed142103ce0028f5100b20e8c7a7400d99da0054009801101e6275437b80591e9e00f44c980051ea21dfc3018f5b073a003444181f3065e264450c8a13114630645fc89c7067a088c714845904b105fe44f8a06808f284c5fc822307222864616877f0eaa21cc1af835b03321c043ad8f95189a30641ac80ff020613345ff8047058d03ce0028f5100b23d3c3bf803d132600147a880591e9e005400980110746233c5068aa110123cdc301866f18121a5c45889c71eb6284415d88a3001a220c2d08a1500632fb478f8990800b01647a78013002a00440028a11006237644678a0d0d2e2a8201dc7910e161dba018c0591e9e46f40098015002200145088697002a004c00880051422432c7ad80591e9e0e6453d8f1115d222bc4e38cf50a1a095c70281830df201647a7871f002a42c484686270b3a280c007d2710f06320a002c6b3220e00f44c980591e9e00540098011000a19bc3398a0d0c063d6c1cc8aa113aa003c19e817f1baa0054009801113aa01647a780411a022ba4457850d15c21f8c37c89db1426359c8c08a831405003e3599107002a004c008803d132600143398a0d0cde22bc38f86b3220e004c00a8011007a264c0028673141a180c7ad80591e9e1714020803b0ff2203c28684b9113e1be41c38a030f5e003a002c0150022004c3599107000a0cf44e38a0f049e14a41fa800d00b23d3c1cc8d411a02335c2e2803b119e28340bf8dd5003a3cb40da80c513b20ebc7d980f2800b00143599107007a264c2d080591e9e004c00a8011008226940188351071a09ac4e3844f11460c1c4678a0d13e6007454a8c671eb627641fa8f2d0d1227546f28a1511061dd43c1893d14051a264678a0d10122a843d1869b15a21bd4679460380b23d3c00a80130022233c54a8a0c84d701647a78f372379001600a80130022201c5068f370d4a004c00a8011100e283402c8f4f0d66441c54a8f5b02fe0d44006839919be275c01e89930b4200144d289830062271c22788a307ea27cc463890106620074417832f07fa033435386ab0a1a27b437f897d24e20f444d681c9054209ec24a417f8d66441c00a80130022003402c8f4f0732337c4eb803d1326168401d8d01141e0cf44e388c111460fd44808d5b065e27640f283af04e221541354005800a007421486b313e6441a002c4290d66441c01e824f002a004c0088807141a239400285290d1100167ad80110c0600143fc816d02fe2b22472c013002a00444038a0d11ca2912216c42d082d240602c8f4f07322584676890f142a1bd437f86f7110614346ec877517c641d458048e58d66))) (q (ReplayFast.packedGroup 6 0x1f3c5cd443d887a46ea295cba10d522eb2292cfc9175514367f289650a1a15ea284cadd114d140659c8b5b147e2c8222bc8af1162062c443869b00e60adc372886884cf1e7c4048457111222bc458818b056e01cc2ac85551c3e099c9794489891222ba26dc6a918cd115e404879f10d2221c37288ae88ab0b9c16c886088a31e8471c44439d3e233c54a8b3487d72cc43f28b2c8313062458643658d2e22da1a3c3b51c7504361ec810d0ca90a6635286a90a162d0a14bc7a71b1102ce15a82fa803343c400c80b323c23c3214ac70b1b350a4e18a8317010909b641d80048463329c20d841d134607ea10fcc0925e622dc2cc8d4683f7302445741b993f61fd2005c21f0ffe3c14196800b03160a520d7c4fb22a5045e3628116834f1c2c76b8889077a3c4c2e1820f09b646920a1cb2716aa461468d41178d8e0012086c95d12fd03b62709073147102e63cb8bbf11ca08ec5e686f9068e3c941f58b4f021a0ec4076837d01ee050c8768119022e2ea48808771097a02e45bc9193060239040d482c50b4e44dc5da40b984761e5c1a38f2501da0df447283eb169e04341d883af028643b408b91010ee2046405c8717052e3ffc17b9069042a09bc2828d3482873c941be80f70ede1db425e87090526046c0d381af022e3b1404281b916f239042cd86ef028630220dccba9177e2f3437c8301114239040d482c50b3a44720d4ce51125d03b61a38f2507d604341d88bd1075e0dfc5df8b4f11ca2f3437c823b0f2e10a41b682310ede1db48298d99080e206471681b903522de48c9830107ea09b41b2844308a235e4198927b03ca03145cd87670186078c14c81fb009a142428080ec88a312f45e686f915fe2b0c540896712c227e465483d307a209f413c827b08a214ac5da44519d9a16b4323864d0ae63ae42a287c488870fd41808429125a243c4be896107a235e4198827703ca03140f1876686cb0fd4180859d125a243c4be896107a235e493d827703ca2e6c0f1880084db0c041bf8dab06c908c61a38f2507d604341bf8bbf169e23945e686f904761e5c43c871704621354136800505ee166c69a426d979a1d9c22181a9036203145bc8fcb06020fd45da833112c249c42d385a117522e6c30a8bf0846321e41a38f2507d604341d88bd106fe2efc5a788e517161e0c4418a150462110c5bc919306c908c61f583471e4a04341d783b117a211445e9804d0e2e08ec3cb8709046209bc17b8f3708a908c63cb823104ce2182086c23b0f2e38d487181ad1cee440487687170ee20464086826d20e601343e9821504e109b611d87970ee2135400282f71ef609b4282823110c50fae1d48da311522f421a3c23b0f2e1c541a383a9062239dc87c4347977e2d3c3cb823b0e2a1dbc26e84d117161db4384847b090a366400d88e500522f443c18ba9179a1be41cc845111062f4c50a8a1319da0d1c5bc830124e20fd416285a706622ed40628524868f0c64716837d034e0a5a19ec01b0e2e3b120c6d0530ede3b148d2818c8627214c37981a50dd50af6418883300090ace3968c271432220c0168bd0855f189c30d82c48527068c0d0837c8523023419e428585fe32ac4b68c1e82f70c1c8068e98816b0c1c17f8b7708262d32043c7db0b021f7a00ac313002a021c389887f0b62289c4d2829325be0d241d686c8802b0c4c047829124e60fa422082e91ae600541a6834902da2fd443f80b504220af438c861700e20a14139853482db21e42dd85b902471f6c3f085510a6902d6047831317ea21fc3068211057a1c6409180710a6a0a1200ac31324e60a441f484411ae6111c04580b502f64b7c00a86b718c1021e1898087068e0d2415783e907de06a40b68004810f0c4c1d686c9055e0a4c1a68a2710fe1c6404291c1016a0fac22b800503620acc0434457811a3ac422b46c987d20fbc50381a91d6200120b6c0b502f64b7c0b685b10c2e1b247379092944f16f42dd808483a310240e84a119f360d042f085590bc504be220812e941f039c0c585e0941b18c41dc80e90299281e1f783e90352115a501d07510121bd4568494f99c62fb44a749ed998e456a4ecc449088e00124ebc3cf118a430c4eac6d50009272e61c8004938f1ec464e468f8bae34ea054c68f01c1018e03180a9010927165e38b65166e38745bc409f8b4218142e5809f01a2032456249a5852649fa3e5c7011dbd1c862db85b5010a21e425787ca83f707ec3909194932744bc5e742498e2a137430486bf0c1a092430449838e821cfc10684b100e5170607586990bc10af615e821082771814339813a8b7f44243b98087194502262e085bf0109021e0d88e12810b02140448087000924f6339912c92033904389882d0f2e1b3c6048ae891cb08ec3cb81d291c72e6c59b8b1d169e0f841cd92828123034c0f9838305fe3734233809090732e5c3398bb08e1320e4384486b8d522eca384c837000911de72c882108dd074e3898fd682e722744518ba9007a2e72004c86b0a8e0f4c1e8817303a6128400488d91ac223ec13c8708854b22544be89c914520f4c1e8864f1156074c23b853f054a3ae246bc6f90dee2c5c41f8b1491772dc45ae899b162921565878b2916fa2e348078b9e827f04fc026484396d60c1c5ab475f9e3617b4360869902361d7a403c6130bda1b0437681a1223d) (q (ReplayFast.packedGroup 6 0x10d479b8b710af6259c4b08c271952295c42e815902b62fe40c9c4350bd242bc5ed861d111623741de891b0325185600880570c2a1ac437b826700121eb43c987ab050a0a647d1872f16422d645b2889b0e9e3f945a883f502d618746e2859d0c062d523a7c0090f5a2c840f9829916b21bdc3ba8f11216e19bc6c192228e5f00243d68fa30f26004402b87ab04ce1cbc4e290b70d764812397c2ff053200243d68775086a2f6c60f80f71656226c30e8f3711162c8c0098b31103610f48138a350b3a27ac8f5860c8d6300243d68b1f16723874323cf371675185637b80090f26004402b87ad0eea25cc6168647169e47e430a90508c8f25bc67186f704ce00243ba87ad0f261eac0088057050a191c3588b211fca07cc85b8c6916a91ac64b78ced19c6099c00487ad0f261eac0088057050a3e8c3238b210a022a14655464792e228d437b8057053200243d68775050e2cac59b8435113622f440d8b310c2b1874009888a850f25cc6168c1912de338c37b822320ee07cc8a184ed1ea50a165c08b3d164a2d4c5c18b8b05fe07cc1c18223086a15a4142896f0fc633b46ba88b080230a6400487ab0f261eb41338011216e3f941438b8116fa2d9c5bf8b831f3a169c45186f720190a1e00890b700121e4c3d68267050e2cb45b78b9f16b62edc2638be521824562143c011216e00243c987ad050e2dac5a08b5716521d3c5d04287802242dc7f280090f260a643d68267050e2d1c5b88bad0af647cc2d388a307ea2584654898d121e0f4437a915904ee2ba43fc87df0cde442a143c011216e002414c87ad050e2ce45908b5116b2169c166c8a302d50a1e13380090f5a0a6400890b7059a131c37b907716562c8c58f85a711460a1a166c9e919da0b342d38515968601045b642cd93de256c6b040119e6e0a6416e80090f261eac3d6877504ce3f9400882cd0a2a2da45b58b670a0e2dc228ac2dd0a6e14545bf85819146115a29bcb8f11460f7a28ac2dd059a3f9428a86f70a0e300228ac49d1fca2d1c5d68b5d165e15ec8f988a325ca0fd44b08dc515aa32a437a91590fc60f4441790ce8a0f1bdc26382651b8619bc5748572859b2dbc5cf8b81176e4a3c6dd8d60802300243c987ab0f5a099c283826700121eb43c9829905ba142475b8e9b0a1a28d445e897d08ee1eac22b83df1fca004424e86370a2a222c1bf850b059a1982285c0090f26099c82892a700250b3674d828714e22bbc5598bad165e15ec42e83f512c205640ad83d11b8a313479982cd0d622faa284cb4f177e2de459b8bc71d5205aa283cb2d16de2d6c9508bb71b76387223bcb9f16d62d04594816b1741115e5c08b3d16ce2c940b58b8287bf2e445b48b27172605ac59f429980121e4c89b80e0802300243d683bd0022222a0e6ca7b0d2e4a04627401180121eac3c987ad04ce18a416e8f370022116414c8fe5039a0f7c5828b0d16122c0c58a838119350f7e7f284591b8226ec676857b0dee157c5fb8b2285332ce45908b55160e403c5a9421384262d62146c191176a2eac5bf8b2b16222db45c78b590a0e2eb2109cbab16fe2cac5a18b1101222e3a0eecb430b422cfa0e6c855168104a69388eb2805f2cec5b48b6f164600bc5b34009a08a0022056c08d0116212a004ccbf110e22240568767219a002431b8267077a187416283e101e332b43e780c1a3aa0592004c8870c3a221c31b81dd11120dfc3b388b307e6433405684570ff2099c65f83df1e221f8c1de812906a203c416e80c114da2abc5758b4517562e445b78b9f0a4a2a245c08301016203d480381b512c212446548c4d001249c2060c2dd06fe1be40608b3d16f62d9c7c28301181d030616e80c10532084a078ccbf015a1d9c866888908ae0ef478887f904ce142c07081cd01e20a3416d8d3485331be43c382991b8a35345b442999686239c59f40c18df2499c21387870c8e2b3c5498a51167e2cec5828299093a0c34187872913b6330c62688bd01821ac47c1882317dd077645c8cbf11120dfc44380ad08ae1d9c45983f3219a3c443fc826708523adc8f2910d22e23aac37c861d039a0b740ee8427085e185459d442796460c0458f41dd83ba084e5818b271652400458f41dd885e2cec6e28b68839b221c30e8eab197e02b422b82570ece22cc0be90cd1e22203c3fc82670a161af407080f1051a1ae421382890cd61c5429b40c381860212056c0ad110e1d9c78884570ff2187431482dd0a161af407086b9051a06ae3848d13000902b622b82570ece22cc78880290fa63adc3fc9193110e22241bf8add219a3f940c183f302de099c30e90450c5202b44b08bf9121e16040d58962815b464c75b8fe50fc632840ee866d100224b443b892f121625f44bb895b184e0f441098d2500d61cbc0f281c9054202b459c8d5b160d02b6496897d07a20f4c43b89771312093c3f1817b06ba4b1410c8195015a1424176885b08d61bbc04b86a5205a409c7f78477196207322c0cfe517f2243c2c0896290031c640ee86f9162e356c5ca472f8e5e279c77e47d38ece115c12b88b303061f4c74688c08fa7045c1468e268f9f44543b7c117118919b65a8866d16d11d9e22b88110ff2099c53b47199e722d12364c8c303622302323c3010c2b2da48078b088b872de41808b4e8b031be49624573a1ae2dcc4518bae8aab) (ReplayFast.packedGroup 6 0x238a0b2c013053200243d5879304ce05945c18b931d2a004429581e983d22f1a0b2cfe501ea004c0a1829900121eac3d687750dee05945bd8b8f164e2c3459f8b69241e46141cd80431146311a0b2c0f502860a6400487ad02ca2c845ac8b51059a2ce20b2c0090f261eac1338e9501ea1bdc7f2814305321eb40b28b2b164a2ca45818b23098e03fc45181a882cb00243c987ab04ce3a5407a86f71fca050c14c822302ca2dfc5be8b67167a2c2c07f88a3070640341af416580121eac3c982671d2a03d437b8fe502ca2c142af8b4082cb00243c987ab04ce3a5407a86f71fca050c14c877503e60e0c0b28b11059a2c220b2c2230086157c12d8b6b02e6254443b40f5802600243d587930f5a099c5a28b2d17022edc5c88b5b16263a542b78b9e8027004c07a8f3702ca2a540f441658026475415988c518720592159c013051b475408b4213968e2edc5978b71072a38220f4c05702860a6400487930f5a1dd413380111fca1a944608caf103245642b9890f08ee2584966857a832710ac0bd40f59e6e00be00487930f560a645bf81430f5a099c5b388a3005d004e00487ad0f56004c14c8b7f1716226c3c9826702863cdc017ca9508ad004e54a85c502860a6400487ab0f261eb4133819304263ca41f08013168a2cb45d58b13072a226c79b80d3005e0c0407a896112d2243c66991591d7e1732009c19304263ca40a1829900121e4c3d681e900262cac5a1900f162107a65a38b2f201e2c52009c26700121eac0a187ad0b8a064c1098f2907c2226c24e86f700262c7c58180d30b9e26b44878f37084d004e13380090f56050c3d685c50326084c79483e111360a3458280090eea050c44d83a1056607c40f48a5115262b3c37b85e91e6e187459d888b085e004c2858b4908ce369423a89ef146e24bc8ed8753117a0c3c3578d7688eb0e84021849d19a633641e485cf026a251488144678742010c44d89db13c6330c6368cd319b222f48ed81350d5a1abc35a42b38086294454986f7093a3d4c49389af13b6278c10e866f0ce20f247888563128a2cec89489a6851b127480781f302d63d4c58489e31e22334c3378c208427064c2e28143053200243d587930f5a1dd4133828d04262d3c5df8b37178e0f8435d81f3072a1bdc159428d97562cac5a1900f005a2c42109cf37113600243c9819302860a643d587ad0eea099c23b86a9005a11d42e28d61137633b41098b4516de2c4c07ac301072e03d2109cd61137e30b468589bb19c6131c24e86f70a0e32d427a8c6904a2109a0c9c143053200243c987ad0eea099c00881dd03263cdc2848e9b0d5211da0c9c26700121dd43d68793053207740088143042629c45a38bb715662d745978bc724020bfc24e8f3703e6226c35786610a1a15ec1fa897d12c249dc1e98bf90df6056c0c9421384ce00243ba87ad0f260a640ee80110d4a050c1098b4507ca2cb45ad8bbf0706088c79b861d113610d46fd850d16de222c5dc897d07ea05ec1de8ae907a21bd434e8277100a214c15e81bf0de1084e004879302861eb4133849d04262c8459c8b6511363cdc0b5866084271bdc00481430f5a4b941098b4f163e226c21a822302f6191a109c0090f5a4b9437b849d0f26050c3d5877504ce0bfc1098a4d15962cdc44d86ad086a21dc497897713023cdc30e835b0cc2222c1fa92410026391c26085231211084e17f92e504460a1c2b4920483bb2eac5958b59175a2ed45a182ff04460a320a1c29900121eac3c987ad0eea099c43a85eb05ba015c2aa86910e9e1d9c3e98467028616845ac82230426375c0ee828d87120a1c2b442138286168423380090f560a642f582dd00ae1e4c3d6826704260074146414388ce00243c982990bd61f4c3d5876704ce1d3c16e80570f5a1dd45aa86910aaa21d40a18287152a0772233c2990bd60b742338cef03b9119e14c85eb05ba3ca430180090f561d9c133874f0f5a1a4443a88710eea0e6c0f9880118d2119c6e6480180121eb414c85eb0d220b74794860307361e4c3e987ab0ece099c3a780570aaa21d4438886d0eea298456f8aa3171e16b479b861d16d2222c07a842f1a9a004c4b38961172a24146138c2d195228843f38f951d723d8a3e9cbad0b422e4a3b3cb7f0b422dea3a7cbab0b422e42348cb2b0b422c9a301cb0d0b422c422f5c5eb0c06185c2ce826700121e4c3d58ebd128e3a0c85b888b06d33b041b48a7b10fe33d404e4603a19618a443a859d053200243c987ad04ce222c1bf86910b4e2eac5958b430c062eb2348c8750b3a2e7c5948ba10c062d022f5d0b70b3a0a6400487ab0f5a013c3c9877504ce1d3c318869f0e5e143c2d3801117562dfc5958b4316b22eb42f583830d211a7e318800904ce375c44580110d4a318419d81390bc2178c34f8fb68e9f00243d5879304ce1dd43d690b705321ac439790cb1d291cbe5cf8b7d16ae2ca45d08b6b1c3a0a1c8658b408d6321d443885a716fe2cac5888b590abe2eb230acb570b4e2d62245d05517350a168ac85731321004614c80090f261eb43ba82670022015c1428b45165a2d6c5d58bb7177e088c6fd889b086a38a45dc897115d21fe451a88b1117a062c40c8c090d360ac415b848a850b099c00487750f5a1e4c3d5801100ae0a1414c861514e22d1c5598bad16ba2cbc5e3889b03e6)))) (q (q (ReplayFast.packedGroup 6 0xee43188deb03421a140a4812488eb0bfc37b83830ef63b9a233c22307061dec7d4442391661a8460243df85fe07cc48791fc879b0bfc0f98f2a834f1e3475583cd22fa1e343858f170c6232dc0d38ec703190f3e318888a877f0ecc08a83bf10fa341451343bf876618947718be109be0efc0d883cf10f64aea1dfca67077d0f3e3128be109be3b8c0d892bb18a20c6c18e85be877f44243038e3086d306c420342eb83ca0efa166c6170fae3a0c30b874a85670484314828e85331c243b8413d8f360ec409e42919a722c1c1cb8b38851f1e6c443412195ba0384090879b191d08563cd83b11b9e1b34026813d877e08546a24121851e03843cd803d027a002414c804d02420ec411d83bf1a8a0cf410ac2b5042904869598291169e2cec58287191682048459c429185222de458e8bd30d762ea45548b648523232c148429980560382148cb1b0a5a2ddc54e8ba700fe2d8a147ce6b01c1099e1d88c1c845f08bc01e8009112508be0048112842f0eec6a941dd918a0574424814388920012089ce7d03ba2f2a017c02f0fae002410b822f0e9202f40178625191e1e7c445826702262cdc4658b3482271d2413381130dc62d32089c5b90e92099c844837f0b62167417f829902260af442981bf18e9044e2ce85b106fe1d2413385b921120bfc14c85bb051e138c0a181130d86183a147c59d0b620dfc3a482670b72422417f8299144e1afc148828f18be115a14cc2230e9245644c8896f0ad24634978428f8e92099c2d885b90b760a3c30784e30aee023c2c286f10dd6070435180710aba457a147c22306fe1dd407b88ef050e3912133c5bb195a1b046b184e3000a044c307422f817a00bc312812700122d4c59c87d716423e8c2d88b550b722d645b18673112a102464787750f3e222c544849d03e63bec51488cb11562d946318e8e817b00bc513887d076602f4686804e842f00bc3eb8009005e085c8278b46842f00bc10b904f165d085e017804f017a16c4647904f0eea1e7c5c98b83178a2edc5ae8409093a07cc4659277178e318c8ac40bd8c4a16c42de83b31c2902c65b48b0916ce2c8c8078b6e80af2c6c5cc828f171100be64787ad01621afc3618005017a187401785b10b7216f42dd8a270b3a00243c9879f21120f8451787d5245a0ba402b40b18c3a02c466a83bd111502c663d80b083d321f443c8c34826b04d433a8c13123d02c6004859d005e16c430e888b0762221c2dd82130c1e046c117879f07c200142dc8a2710fa21e4844826700da085c743917b00af050c8ac81e90162115c02b88cb051f2d3459a900f1779015e2ce80571611099e0e186ed0de21664351422f8c3a3f4c30e822f03860baa117c18505d5084e2718577011a11ca017c5bb144e00bc4f9861d0d82358c460822f20fa1614109422f8d8242747b08f8711e5084e307836d111507a65c982131705077644f8bb282db1b4c4624143944e0a3c0b6402f805e275a07ad07d09be3042017ca27079e41f401783bd111617ec66f402f944e1e6c2fe8c5880272c1c58290131611004629090b8801300440178cef1e6e00440178f290026050c14c80090f561e4c3d682670162185c2d8888b06d23a0a058c53716d100be79b80110026050c14c80090f261eb43ba8267005e02c45b78b2316da2dc45b48b6b0dee3af458480f51f5e0774078850883bb010c2638a5915362b5c35484ef1b7a17dc5b988191292265c3fc8bdf1db613da07ac01321962da2058c01302860a6400487930f5a099c0588b8f11462a541ef40b1805e050c14c80090f261eb413390cb01622eac5958bad16862e74020896102d631347548573144a3582058c8a3005e432c0088ebd06a2050c00487930f5a1dd4133847701ea29c45db8ab3165e2c548fb8b47008607cc1cd896712d60fd41808c1910ee02c48a18bdf0dfa3ccc177822e81eb004407880f482cb0c0449740f584ce00243d687930286228c01790cb08ee131c008835105321dd428486a90d2e18a4574888b22b236f4277901120be05ac211405796262c0c0b58b04803b131c6be8d608023050c14c80090f561eb4027879304ce007402b90b702ca143c0088b7f0b022d9a008c05700121eb413387ab009e00740b2850f002242dc07a82990f2607745968b6f16b614945cf8bbf098e12e48ac8be483bb015c00487ad04ce1eac027801d02ca143c00886a50f2642dc07a814305321dd439781e920e2206446085090d5207720f4c05700121eb413387ab009e00740b2850f216e0a644f48ced0a2a015c00487ad04ce1eac027801d02ca143c00886a50f2642dc0a182990d52142446086972209015e07a801d002600243d587ad0eea099c5c88b7b164e2d5437b81e9171a015c6eb8b9b167e0a1c91141e9898e2f9479b8b6881eb004c0048793172642dc3d58b8304ce00743d6804f02ca143c07a81e882cb00742d8869e81eb004c00487931726007414c87ab0f5a013c133850f0a56004200ec01300121e4c07a801d21962e4a00ec0f5219603d400e801302860a6400487ab0f5a099c5c88b7b171e2c9c5aa8b0d16d2461437b838f11460c1c2af817b171a015c24540f58026050c14c80090f561e4c3d6877504ce03d40b290b716f62e3c5938b9316aa2c3459f920f230a1bdc1cd804305fe096c33d894b1c6633b44c880571136) (q (ReplayFast.packedGroup 6 0x1d9c4f4896f176e456409383bb07662a241dc819124921b1c40c90111bbe38a23b3c8a518ca1c7239dc8cb1cf51cbe3978bb90fe229d2397c7ed0fca4bda37dcba30fca2e7a371cb950fca2e4236acb850fca2e0235ac6b50daa2cd41d183950e3a0f745a646d587d61ad41d183950e3a1b361ee86c68d6b1ad41f583a10cf51b1e9778b448d6b2cd41d08b1a8cf72c5c3f28b128cdb045c4634391860e0e4408345918f2a164442f44fb8db6177427d91a48bf70be482444a78ab212d219ace7706e90bae30f8be0842b35fc2e58f3f205d0766253821483a30ec40ec412d87763072058c6b50c6618dc0048b770d8e2da42fd812d16120134077861d16762dac8b08d6d136e25ac19a80b1192e0744175866c866b04b40778b3b0bf62c243638b690c3a2dac6b689b1145226dc4b580090cf62ddc64b81d11156079419a46c78d1a04b235acc7902591a4e1d68da2823f06b408f45fb825a17ec5b4868d8c5231e2301c5cf1a5a04c22fdc68d0ce62db401e8692825b411430180e116da2da40968b7115ae2a6c5b385fb0b7e4b9c5bc8b230a0e00b43c08b7309022c245bb80430ce61e7c6478cff16d62cec6b689ad17da31b434fd13b0d4117ee5a8812d00121e7c2fd873a8c07072c09645078a0e3052234c70f010904b60968029025a1a7c5a887ad0bf5108e21190d51e0904b63018629164604b45a889471f5e251c59d86031d7a2c2434f888b06fe2dc45b7877b007a2db452c8ad7153600243168b7716ce325c0218469044208742ef86a116d616c43608e830ebe18242c98cfc8bbf1dec37b8ce31b3e295c2ef46a1898e169c4cc89bb0bea325407e85408bbf338c6768d9d18623f7c5fe446996122d9c0218b6f16762dc43bd86032286249c4a4848f18da3a0c2ef8cb4825b0d4434f860311160dfc5918b6f16e200243168b7716ce04b40928b3b1fca325c1438a1f183e1f942148c1516e504b634f86030c5a2dc4591888b06fe2dbc3bd8b0916ce010c5b8822306a2236c5b585b10d8217b4304929901ee12f467e909f0bc6252448e80c504ba11a4096469f96f2002448a46038c061a4e2df8b788c0741145b780e116da2da40048b770ce619ec5b3849d0b422dc42eb85cb0fc61f944d68b73189a2634657882f0d4a230c327929f0a3a4074301468d80122dda2e3c1ed0b8e3fb2342c59b0d3112065b980090d0a1a345b5803d16da169c5ba85fd152a03c42cd8b3b23363f942408117107a1a4c5b78699020e2c8a34cc7af1c4d1a4e3d08ed289032a5459d80f11fca2d442cd803d16da169c2fe855d19be2da45b8817f142a120444191810c6a1dd45b786eb0cde280a346c6850d8227cc6b1861b01e2166c141844e8d0b00245ba8685152a2d9c5b98b3b0732358c4f986c1007a2db42fe80f119be3f947b08b710bda1bfc3be8f0716d11a160048b750d0a1a5c53d8c8b115e2a5467a841f030e060c40490b10c561202342c00916ea2a545b5803d16da169c5b985fd16760e64342868d06b23f943e78cdf0bd620d43638b231946041c5728b6e8d1b1b8408b815d20962312342cb6916ce00f45b68b730bfa2dc437f877d1e0e03c46c6466193c6334c6d945fd8cf619842b9c5fd0ae519ee5bb848b007a2a92330c66109722de2330c7f9149e3a6a323c6c10c11181e5138afd0b6e08dc6a146038da61b5484244e9986e39ca240c03d16da2c241d28481167603c45a88fe50c062da434b8a7b191622bc5748cf5083e061c404857316e6060c3b48b6f21622dac50586270b4e041c5b38b2309d217ac5b84603890203c47f28b3b16120e9458480d30b8a03c45a887cf0852180c35286c116d648a48cf4603807a2db42d08cdf11822dc4417857316e61bfc392892f16de334c40485cd0cde22ba2fec03d2325171e436887110ea171a2fdcc8f16d600245bb8351007a2db444390450c5218dc5b38b69161217ec28180ef1646236c5b845fb96763f9436845eb99be1e5c41a897906b21b24360811706d2328c71387150ee2166c83945bf922a002483d45bd8e2a1c5c8e0436f860e23646c2846f08720dba2ddc9651ab516de30f8ee28b031bdc00e413581a204d200cca27003103ce08e80f28a1317a428444ef8dfe13ba143c787050d10f644c843c83c3006c0f0457b85fe400a2bbc293212907461cb81d087ef1bfc1fb42458b7209122b1c31b1a19157e044918a83c70c540f142498b7609222aec6971d6902fe01e80be8a6f16c482e412f863204ba18ecbf301c504762da831c81c70c6c08e408581c6021208cc1190109037e06f808481bb0374042416982d2021218ec5b70109047618e8084814b02940424017802e047208fc017023d14ae5958673164d14960738699095e179a28ac2dd17662d8c7b38b1b20b22e9a18fc31f17a503ce107847f1dad0166079924500b1142e06280f7029914267cb91c90be6358407f8b0a8a0f2114226868c89bf305422484470d19078e10281e289a7451c5c9448b8d2634f45bb41ff83fe46ba18bc61b09a5041e3c29042808f0e4450c8a13008e30b45fc8c4d213e41dc082887110e6407c05b8e5908dd02be43984c70b4226ec4f49209192a17d448687590d5602bc1ab82d1020d054637f817f217d049607483b90c62013c0a88deb141a06842458dd7024a143c18b84b1203636541a5448b941a) (ReplayFast.packedGroup 6 0x12522d2cb63160e2d645aa8b2118ae362459c453781623f941838503164114163a4892f12b6142435288c7103222243ba87ad259a2c9220cc6ff0e92002405888b9058a00f4282841904460c1c497890b12b630b428486a5118e2064444877522dd10660048b6316a62c1c5698a9716b22d543c0867307722fb4896849d08322222282c0b111720b1401e837f049e1d2485e86ff07f611f45a98b0715a6295454b8b5916aa1e0402183b90ce604d45f688df02fe44b4455830f061a29fa136cc15045e22e430e8629058a18cc31b803d16fa2e745c68b0f174625e45d086ff04da19cc0da879f11120dfc22980b118ae2d0414b8cff16522d5c23ec2230325114e625876e84db18740eec009174d00760bc80b10c3a18a45c6803d173a18cc5be822f0ce609b400e8d3b093a44b44d88a2911560ffc0ee426d82f202c431b861d161e18a45c6803d173a0d541bf8c5703bb03bc5a041b5803a1a3a0bcc1dd02f2045a00fcb5b16be06d4117819704da0c4c59086f9160e2a5c569868d16ba232c5b2803d0c5a2d645a981a116ae1ac41dc899119c6237c3948d9f0926007c1e7cc4b10da045c41d81438286231200fca9715a622940588147061e22ac33c801e8773010c1dc41a18c52221c316868d00b217b4360929921b6138c89f845303421d8442986f0877327a434f43138f5a32fa136cb5b0c5a2d4c3bc868d16b906d63168ebd16b62d7c37c8631024e08bc0cb8b53079e0eec1dc8b2115221e1c6a68ff5081202c451488cb1156090c8c688870cde21b4625831304d9065e45288cf0e3a065c36a81b51cce19ea0dac127032e1b5445288cf0e3a1eac0da87e30b3618cc6478869111e09a6134847c87d7169c35580fd0be50b3636985370c460012132c6c31ca5065e452801d0a0904ce3ac82d10ea50076452801d0df604cc7fe8265059a065c2d285a107d516964528e8f0d8e102433d822f036a456441983eb8dc6185c5174197803a1bec30e874b032e0fac0da88a504ca3a3c00e86fb0dc245644658e7b00b202c45f284bd0fa9160e012825a80b3312c7158058832f0b3433d83eb008622941328e8f07161b840998ffd045e06d48ac8d030b061b8c2d08673026a1ad45dc8aaf15d61fb43b28d710aca12440cb85a513d1065e45281331ffa1b8c33986e104ca3a3c1178d030b420b3433d858307d6010c1c581350d6a2bac0da9159155e2ee43f687d3139213ac0c890771b9644ec26287b70e5e193c0cb86548acb15947dd46b58fca1fc424e92db156e2bcc6b885658b960c2418589b317fe342c4a242cd803a1bec31282cd199e1b1a166c6e1036a1d9c3bc801d0df6189445282651d1e13ac8ac8565091e127439386e319ee16c416685e312ce0fac0628c1918e213b4233456588121b840da87670ef2007437d88a504ca3a3c8ac927703e61f5c1f54265803a1bec27581b50aca251c13280bd0d6a3b8c7e78be08d6b159400e86fb09d609940da88a500de12ec35a86c10e7501be03785990ab23fc235ad0db08f6084a2b2c01d0c3a1bea132cebb128e1b1c45281331ffa007437d84eb036a19ec74183970dc6034c6fc80b1119639ec36086ca803b229400e88e28267229446e401d914a007474786e1098e08bc0da91590b4e04cc1f5907711b627a433d899105fe1b32099c5a7114a007474786e1098e08bc0da915915ba19ec6c089bb0a064934363401d82661b1c1d686e1098e17a427581b522b2160c45283dd0052251c33d83eb0d6a064431480430dc6038416e8af91ffa079409a801d0d4e1aac39782211891007633981b522b21b849108d0304ca482400e8bb915d626ec10e87ed100104ce01486e1045e13ac0da9159114a0fac35a8191026600dc110821d0aca19ec02188ef15d6232c73d803d1ffa169c3508991060202c462581170d9523be02184090dc2131c0da91591a061f8c3f281f315e6177c4a5899913d2097c27b8de9121915960da85e90ece3af40da84eb03220fac8ac88a50dc6038416e8e230ce63ff2099c1b509d6064419286e1098e45643ac89e919c623bc099867b1d7a1d9c371849d22c904ce0da84eb0322229435a83eb0dc2131c8ac875913e225447d58325147627bc1e48cd900864054099825d0aca0bbc0cc48ef836a13ac0c888a50dc2456400e85a711c73ff446ec03d0e7522b606f814c8da71b4c4ea48a9a1163ad2453c59b20911b860da86e090eb169c5f3483385fe303c57a41b5914a20cc0da42438c6231e20dac8a50e762294467871d0f2600f47fe82430d1a03bc647886d0dc61b1c7f286fb016219cc1ff904f1b4619ec1bf81b490db312c42ec1171181090e45282430e75160e3f787eb177115f62c1857d0cc9090e3f188a50486141242ac2db0009212635f86c3000921163cb823b0ee120ce41a873a8b2320dc2c848319a6e1baa282c8cf0e3908e611d84d5063a1e5471a90e3035a001438482db1ef608e42828862900b210460546e1976e1f945e042438f261b8441a8cdf12f2217c22685790485181648789ad0c0920065f6809e8fa726c44968309013d1d9e4408637005a22b41f588a50e3a2edc74782231cce229438e8637176e2ee43e98ced0ece0dfc1d983b9231e1b1c1f283311196116c0628e7b0b3a00f47fe874f0b4e2e7c44385e30bc215647db87d58d820cea3e9c8a50e3a))) (q (q (ReplayFast.packedGroup 6 0x2d4c59c8b5b093a0a4482640a79fca08bc0588d391fe62df45ce8b8d014e2e8a0b9c021107e08bc45c861d0c520b143198637007a2c445868b1303123eec339815180122c6a00ec09f004220fc11785f30162004c21488b90c3a18a41628637106a1e4c6d1876d06fe086400e8b071626235c0bd401d8042368c1bf87930012027c2f980b11172187431482c50c6618dc01e801d16aa2d4c59c85a5201e2d6a00ec01300421e4c41a876d05ca1dac25e8da306fe002404f85f31fca20fc11780b1085222e430e8629058a18dc60d844f02a205cc1fa819f003905ce2148edd033e2e9a0a8cb410e3203fc16f409f804217cc009861d0c6618dc1aa8f87077a1c2c3c688351a0e3b0c13091a51a4d00862f980b10c3a18a431b803d00422e745c68b0f02a22d5c04f8b41070a315c0ee409f8c3a00842f981510c6e2c3c3148b8d007a2e743198b7d002610a445c82c503ba210c5ab80b102e62e845538a6515c619cc96d8d3b052e2ca40218781071e088c2ea817b12de25cc3818bed1832027c12d82a704b9054630e8021174218dc5878629171a00f45ce863316fa17cc0588013085222e416285071746029c67f8009174e19cc3cf81b4814f05cc5538a6515c62d0493380d307ea356c4b08969195226346698f6307a217342e786410c8609e413e88fc8043004c010844b089a14da010c5f30162004c21488b90c3a18a416286330c6e00f40a880a7123e25bc4cc89bb13d214240048231060e0a8c14b8d391ece22ec692899b00422a942958ac716221a9c33987310e0212447dd42a391720b141518b25160637cc59742a381620c1c55e8d5684631424352803d16aa2d4c5ac8b0715a629545ae84c70d561a9c2fa80f904622c843c0804309ea12446fb88d30eb508c612782970f4e0a442d240a782a218742f980b1002622e431482c50c6618dc1518b5516a62c1c5ae80a70c462d7a053c03d16b2228c54b8a5515a605fc0538fe504622d8a151c97b02a218742f980b1002610a445c8629058a18cc31b803d060e10645c18bad17262c5445189910a0a2f04521870705462cbc14b8b4707ea067a151c0ff007a2eb44518aef14e22acc1838043071e30944ba8cd912b604c46d682a301a603241b78b4704620fec5e245058c5218742f980b1060e22e4162803d08322eb445189910dea054400987f70a0910660a885f30162004c45c861d0c520b1431986370c460c1c11789910dfe10644098b168c471fdc3868505a2fe045c65741518c3a17cc05888b90c520b14319863702a22e045db8b5b1626131c4098d8082a318742f980b1117218a416286330c6e00f4004867b0dee05445f685050c462d545ac8b63093a24f2311c61d0c5218dc31985f3016219ec0a886f711720b1401e83070c461a3c142450596fe2d4c451926282a3002445c82c5007a25bc4cc89bb13d214243528caf08320544585899b16a505464e985090dee131c3bc85f50266439c64c8ab1033611bc2a088f502a22d542828b6282a3131c18381511b02011233dc009016222e4162803d17062eb45c98b1516ba134c451849d060e3eec33d915913761a3e65786a50a1119ee5c98bed050a44b43ab866f09a63c145a34623938625dc4dd85f3016222e430e8629058a18dc01e83071322228c4cd8b108be7004c22384490a6f045c4e5401388a6004a295cb7f167a2dec62b8b0a8a0b19cc1364419970a2c5c6f98b5e813f19cc04f42df90ee06a44bb84bd1c8509b624e87e5225a332c73940a78ce62fb446f817f061a027c20087ed1155004e058826d182a18cc31b8629007a00244bc801317962f045d78b85172a2c5c33980a70f3e22241bf8c571692140c67f8b3111b62d7a053cbb9032e3fa2009c979016209b431b8629007a004c5d680a7168e140c16f82fd060e2d7467f83ad0bb231fc2828af885bf25e430e86290c6e18cc13680b1007a2eb40538b470012134c5c98b83178a305411788b9058a0fec16f879f19fe22ec8f9896f11be25ec4c8844511550b7e5db86e1093a40f445540a780120c045e28b930da22c52009c009016209b460a822f1172187431482c50c6618dc01e87490dfe004c1a8841905be0dfc1d6852b060249c41fa8961132e0cc431180a70f0214dc5c440a78e92439c05385f31711188e58880d3171d17ce053853796f61b4458540a78dfe242c616913b125e256c64c89d31322131c6b083b903521aac0538c408a572a4c5288acf16862d3459f8b05167a19cc64b878107722fb446f817f11560c343f6809e85bf1d2413686ff0c3a18a431b8633182a08bc0098419049e002405888b9058a00f444487750f3e14ac29b85d9062231fc16f8af88a6f015c5a18b3f167a2d140cb86731fd114ae37f9221049e1d24192830124e2015c4c889db132e492c8738bab16260ee45c04419801202c413686371172187431482c5007a10640148009166a2c9c581852b0a6e49c49324537963e222457c85d9062231fc282c79f05bd10661d683b1163e2cd42138b2b164e1b4458140138dfe1d2400480b111720b1401e84190a6e243c49788770a0a26b44b0891d12b625dc4c0837f110a142401086a5118e20f441d8005031e16940098b031be62c92009c9d3001202c46c48d25032610ac4cd8923044e08947b38b05158e2c44009810324720ff43398c950542) (ReplayFast.packedGroup 6 0x4224139848a854f2e9c58d8c770ead0a462ca84ad0a350a0e5208e1684db16c45088014832f3aa40c941899daa0632085ccbb1e0103ce59b9045171600245e980f30d1a18a45e387810506251c5b2812504462c74021826d071e3bac2d8801f1922222c2e08bbf0dee0a440b984bd0312042c6f78be5068219bc4f489f10162005446f8951032e097423288aa852316641484283a08a2e2c59b80f30d1a2f1c3c0800917a62d3c65f879f177e07cc1418ba9098e0a9c58e802d16ca37bc4f48ced19ed0a9e3468bc71752131c65f879f177e1bdc0f9800917a61e0457f8a811586010c1cd8409054a123c8d68bb505be0cbc18185df13d20a9a16fc4c712ce33b461682a782661a82152c78113c23d4a141cb37169e03cc65f879f177e07cc0048bd30d1a2f1c3149045171616c4445837f05062c747418043091e249c7a9822313ca2d944b58a8d00de02c404e8dfc850703cc2d8868d178e32fc3cf8bbf0dee2cdc0f9904517161e04314800917a600b45b2840908ea49dc4a589e908ce13b46f740f381e631e41528b4f01c215540049089178e03cc8228b3719222efc35d83e103e61bdc7a989db005a0a0c5b242a5973600245e980e1176a19cc2aa9089178e03cc8228b8b166e2bfc5408ac3128e2d941528dd7192232cc58e8bbf0d76010c37b85d7026a15943f78f7e854b03cc4a38b9b00122f4c0708bb50ce615548228b8b166e2f1c3c08ba904da131c58e8cb70f3e1aec6e88dee81e72e6c0048bd3208a2e2c59b861d0c6e2ea41628b1d01e62f1c070878104da2ed433982a5169e33fc1d6879f15f22efc35d81e50dee26ba152c00917a619cc263878100862bfc5618d6d135a2fb43688c6d0d4221cc09940f3966e41145c58637163a010c30e82c517522e6c3c980ef169e0d14069839b0e160d540c68ed5091e180c07f8b6504820d9c079887e84db2d945d487fd17522d9407f84c70446360480b89c310e625dc13642a391b20772148c6951fe10a363198c9085070bfc48740f981fa03e45f7428180122f4a136cba925962d92130c153018508c63529032845b3f0452341d999c62fb42ed872c833b03f40ce406386320cdc2d98dfd1ee6018c0b4812f0cd6397400290830cc507460e881d883df1c7c4408e8b0eee24045e341eb8efe05fc69741c9869607241a741dd8d4e1aac23741c990f60f9c14941b58e2211a20d0c8cf169906262d8861d1f7105ce2d8861d206618343619091227e12d42f1410b9e923ba47d0401f8c3a004c84486b725aa1a0c07040138026324400f8013110e042c46282e91076214c14180048217007c03dc83d022d01061748d5e805f1b0441e883b10a600143788021834627ca00fcd91031200bc009888b076e221c3ba894707ba00840208b2100122d8c0858b55003e00840208013005e251c0048b63007a2d6403d8b5707ba2c1c0c48b5311160edc59080430c2a2a5c52a88870eea21b4058883f16ba230437b84c70d4a370c2f88d93061e0c344dd89bf19c6342c6cf8bfb09ee36142b3813993521632085cb57160e2d4c01e8b59093a19cc6d9826d13662d7c685883f1b522d72020c189005e004c44583b706fe221c4a383dd10da008401e804101de02c4183803d175a2e8458a85a7133625bc6338a250509010605883070eea1d2437b800908561914552804116562c0c594809f8b4e3fca020c3fb154a10ac37b8749060e088c6ab847d12de25cc3588ce312f630645ce8b7d15c62a9c5878d9f07a616b42d7804302ae160a017c09f005e01046c88ba08083004c44387ad007a027c0178bad0b4e029c5ae886d01622d1c1fa91f3004201ec5778a711566004c445888702e60ef4597850d00120f7c4be8bc50dea456491c8caf04ee1a943ed82a510b2301c3379008805f008437b81890026222c1bf8887014e21b4058803d005e2d0c59c8b3d00f61eb458f8be508fa12f4263859d0c8e2d02017c013110e1eb401081890026222c1bf8887014e05cc04f886d016200f41de800902160104360802f0ec208b4657842901ee0a144b78d8b032e34ac779410b807a21b405881a10026222c1bf859d0b42169c08586c10ec208b43049299085204e467e85e3255e1a445aa828716f506865bf8b5916560a1c70e410b96fa472c5ab82871651010637b80090c8a2a943ba80b108ee24b44858991121e115c4be8c27183230b44b78961098e4b340858d9f1476374c0208c73156a04cc0f681f5085607ac7b181571d7223e42498ea708f106260098cd082e721b47f280a795721b2494a8004813f004c63c40218026008404f844b089a045c002802d0b2611ca04fc021051a2312010c02108a621b441d921a804334cc058802100122ef48c78b4516b60e041f2803d175601ec5368aaf15d6004c4438a2f18f21eb40938bb7165a4a3c4b7897111be33b44bd87cb131233dc0f792391ec6072475c815702b2056c33b8d8511b222ac49989570fd606ec14082ef08d501ee11788a309be17f2010c7cf085200245de801311160edc596837f128e2d6c1ee8b13007a31e48228bb71702088c46d8b9f00b2068436080b10e9e32bc183807b1771007618a89ec80270084077802100260074225844d022e0574002401d813e17cc7f28021107e02c400984291172187431482c50c6618dc01e801d0dea05cc0538b5716aa)) (q (ReplayFast.packedGroup 6 0x14c02a807500ee01e4028809525ee00ec10c845b15a60ef446688cf15fe2bec04c8adb080e2b7c53d8f3707e62b5c141809681330264565807900ee01d402a805100a61ebc2cd8e27022e337c23a8de0812b026456587a30076116c46688cf15fe2bec4048f3708aa07ec2f5884d049900ee01d8adf119a0f8c2d08aff08b62b4c1de8099159601e403b807500aa014402983cf15ae0c1c1b488cf159e2bec1fa85eb012e12e46f083e1130d00ee1f2840908ee2b6c04c8acb00761df45778835224100ee204847715b60ef404a809b099e00ec10b44cf88b62b8c8598613119e137c34b8afa8813133c20444df900e1782267c47715b6014c02a807500ee01e402892f70f06116c56983bd226e1a5c79b8ae721822b5c53a8573060e1be443a8ae30ed2201c1f244b78e2e037a256c593000900ee04c8acb097a131c01d8aee88ef0264565847515de1e744668aff0b3620d4713885c88eb23341f18aff08b62b4c1de8099159601e403b807500aa014402987af0b360f3c7138ad7022e0da44678acf15f60fd42ae84b9012e2b7c53a89850b421442234c7211e8d119e0da85e488b723340788afe883328548c04407877a025404d849d0f0613e444143e78f06220a1f2c8cd15fd09761dd825c877b0da41cc8ace87772bc40fe811c84bb03a457882071281026604c83bd08b502661de8af707762b3c57f83e515f601d403b805300f2014402a825d1bc21dfc0788f3715a62b5c04c8cdb1c390eee1de83ba813301d403b805300f2014402a825d1bc2026404a83831b910976029805500ea01dc03c805108324bdc12e8af70f0a0f9c567839d080e133a1f3c25d07770da457b425d84ba014c02a807500ee01e4028841925ee0eec0f28e1b07ce1e1c0158ada87cf014c03c805500ee014403a8a751e46252c6718c6b07cd106620c8465877a2bda20cc3a308322b6c3c483bb03ca32147914419883200ac3858e85106a2bfc22dc8cd15ed106620c802b15ed106638584191bea102220cc4d10e160eec228878f049e233c57d88090e7e06bc20c8aad00e5106603692f287770ef457b83bb0813233c57d43bb87762b3c1de8af7073a014c03c805500ee014403a8dbf25ee07cc3c28f23080f306450c8380877b0ef41f3c00915f50eee1b480ef15ed0e063c2888286d3233c54a8afa84bb09741f28afa85af20b43ed425d84ba093c389882d0ff21f6c43086cf05ae0bea12ec25d0f260e8c57b425d84ba1e4c57b42818562302204bc099012e10ac235425d8eea026404a88e914323064685825d04321dd43898095013620b43ca87731eca2b6a138c4a30bc5085e64384f683bf2ecc72b8ba683672f4c8d0892082c306cc319816081e703cc0d987b10c6625545a741b3836603cc71f81b301e64b9c5b287a70e862c740ef88870c3a2ea407f800917a62e6c5c5837f076e2d3c17f82168367077c5cd80f30d7606cc3cd827106fe0edc1dd888707622d3c58e861d16ca0bfc5d4900708120a02138c0f31aa606ce0d98ba90c3a05820d9c1df01c215545da8bbf178e1bdc5c587790d762e6c07984c700122b743d6850317a60b7c58e804d169e19cc0d98757135e26b40f28c6d0a5e09c20d9c0f307760ec458e81b316c9085e2048d8682bb47746b7408982ba0224898415d807a022446f889707fe0da43f188ab0cde057410b84530b4e0f9c144cd910c26213c78d423f919e2aea10bc8df07fe225c1b487e3115600f404488cf107105761b488cf078e0c0404488df07fe225c3f188ab070200f441c8d910832085c364815c842f2f0c10b8bc913221fdc37b8bba82bb08fc362815c847f02240028d991666116c144823f080e1dac08e88c70dbe13ea22dc08919da1e2c5dd839515190e06337803d105e20d441d883d109e045c00286ef037a30341424369807a02241808369070220d44678bc3042e116c01e8bb1107616845cb85ed008227ca10bc21708a5115e55d8a7917dd114e4678bb087cf233c5d2438186d2022444b8301078e364405388cf007a2ec45d285a708b626445e186f912f22eec46083590362328c5724369807a02241b4882f1b22233c5d88ba50b4e029c044897b112e0c045b0899108561bd4867923886d3233c5e442b38e1a300a10bcba51786169c22d40898026022446581df8c520582044c8cb0112004c0b0c98b01e5022604481df11962fb40098bb5173615543398d6b0b962c7431c86ba8113077c4658ced07fe00f407982170f360acc1b488871736074c0b082350111058601e80f3056612dc3cd8381017220b47018b650afa2bd48838b1d1ed2058431c85330bfd0da6465803d01e6085c3cd838119da0ffc18085b30c520f9a10bc1df119600f45df838119da338c1ff8301178e038437b85b30c52177456683e683bf232c0ef803d01e6324467683ff060218a40708b9b042e49ea165c2cb06d1077e4658c9100262fb45da86290c3a18dc5cd867303bd106637a899087cf22342f0837f1c990f9646783bd15ed0f860bf8a74877b004c4658afe870b15242a388aa870300f41c08b6501e619bc3d6868301c203bc4438637007a2d3c0048bd304e62de41ff85c301e61eb44438b1d070a18742ba4381807a00a4079436788f62b021a5c0890abe39e433543458dfa0d06186890e82cf1a0c0b386bd1a95037e06f85e285bf) (ReplayFast.packedGroup 6 0x64416e88cb178a2cd45de8b8900a2088c2c040158026002419280f31bae1874445894706fe0d0c19f814501b2005405888cb178a2ecc59a8bbd1732088c37b85a1032d025e00d820501de004c0fe82010012411404d832501e6079404b8dd70c3a222c4a3837f0686051406c80df09a6232c59a8bbd17122c6c5cc822300863fac49340dfa2b206444658bb3177a2e642d08feb135d03668458fa0812f006c10280ef002607f4004904501360c9407981d500d6025a04dc0e1246e46b4314806f0969025e89a91590322025c09288cb178a2ecc5c491a10a522e6204bd13501271ac446590bc80d731f42ec802d023d01665ba8b3323ea2d8201bd1c316e900d683e837480674394039402b852621f431780e904e1002e0158abb01b200ac55d8037152e0e34019803500b200cc34b800b1e222a6a005c0330d2e22bc4b78ced00162a544048a9314d62aba005c02b157600dc0058ab3151e233456183cf0bd5016638d892315262a6c20a8a7a807318ac645869714f6121c2ee8a0f1a92107a01bc037049900ce0198ac3006f00ac4668aba806700cc553800b19c22aca019caa300562aec0788a97071a17a403589c312ee002c5598037006a29cc1b0402b80162acc019802b153d00ce019800b0d1a2aca019c093154e00cc01c8aa300b22a2c04b8aaf093a026c4df8d0b09ea1e1c56e8a8e812f016454580930016069c559405980b20dfc0058da3156501660498aa71546002c5598097155e01642cf8033006a034c098891d189a274a04bc093154e2a8c2cf8033006a127430180d31526002c0778ab28127002c63d8ab280b33d04549400b8126002c5538059012e2abc3bc877b153e271c547409780162a9c04980590eea3bac5518037006600d43d28889110e2a7c1bf86250f022a2c54792e7052e2a5c54982ff20d901660058aa70126016437b89b5155d016601b80331ba627c44a880df155e016404b80591ba6037c55789f112ee27bc1e4809300162a9c0198039045a26546e78aa31e6a2a7a116c37f07621c6a02ccdd301be2abc4f783c900162a9c049803300722a4c02c89c7076e2a7c4ca8f35154501660498a931ba6037c55789e919c627c40058aa70e922a3c02c8a97075a251c11f89950c4207945518c69153d01660058aa70126375c5458977006e00d41c7805881bf27c44bb895100162a9c0498749006e00cc01a80df15260a5c547822d04b6079411f8a9700b30d7c1b08307016210d402c8ac2847f375c1d6899515f108b6049837f1925037e4f8897713de336404980df154608b454b871b06fe0e0c71f8a8e845b024c0058aa7006600d479492e7151648d454740df8126002c7678aa6812708b45458abb00162a9c4668ac3006e00d401c86c1222e0f3c54b8a9b0856024c11f8973157e30b406f422d9576233456183cf04aa2a6c54b842b0459095655d88cd049b03c4561422d806a2aec4668ac3074a00dc1b08973185a002c55380390d8208fc55f80df918212e440c8ab70dfe1d7202ac3af0ac5002e005805500262b0a005cabb001603664678abe8017037c3bb8aaf0efe2a3c3be8a9f00aa2b0c00585e9006e00e440488af20ea1bd406c8aa300d626fc616875d1032230476988c310c21b242bc885481b33d2c1048c3280ab037c06c8aab0b4e00dc01a80390d5217e44df8c2d198a2adc1168abb0efa1ddc54f8aaf1192015455f422d807200dc06c8aab0b4e00d435485f9137e30b46628ab7001608b43ae86f711960934557422d807200dc06c8aab0b4e00d435485f9137e30b46628ab701be002c2f487491032085c55787790ef62a7c54786330b362b74447826910cd085e38687f71eee217c2c988570fb1037e06c8aab0b4e002c01b8033006a00e410b8abb01be17e44df8d0b185a32d43ac875b155e1bd437f8819156e1fdc39f848f10be162c2cd84f3153d085e06c8aab0b4e002c2f48217154601ac91089bb0dfe1bdc5f68ab7155e08b4126c4e7157d08b63398d0f1b65085e06c8aab0b4e00dc01a8039042e2b0c35488c90bf22afc4df869715d230b46628ab6842f036455585a70e9200dc10b8abf10a21a5c54a80f110123cdc5748a9717aa2a6c2b99159032508ae404880f04ae38140c190b0842f220411f40d981b22aec01e88cd158503660058749197e0382005c03700721dd40058abb01b22abc37b8cb513d227bc671895b01362a8c10b8aab159a46b210bc00b157600e401b877501b22abc65a89ef12b600d42d385f901bf1aa4009816081b3002c3cf8aba813717a40354097a2862a3a005c00b15261d2444080d91556169c3ba8037006a00e480b80970dee0e7455787a3151d002e3a4888101b22aac2d38775006e00d401c90170dfe1bdc55b8aaf001608fc55f40998e221c3c06f4097910635444e940958f2a34d416d897880f30c4411d90f9075243d473b85bd069101de2fe8aa511462eca02ac70d20e9014e466859f0b8a03fc1c58ad9097e319c4dd89c3137a21bc43982ff06120c2c2df8ce317da263c4bb8a350b9632e41b088bd006e014c02a807504e62a545a5407580122ec202ac03b05a200dc327856b0a7a11c446c8d85134211bc4a18527036e206c3db822d0456094412a80430e561282029c8cd179e4af413980ef17662f143278825103614f42388ea080a321ac5d3403b88ca))))) (q (q (q (ReplayFast.packedGroup 6 0x144238402d936a2e9c009809300ea169c5e9828d178a48bc5c481df13762fb4973802d0f3e072c59a8cff0f02465c27784a0812703848d680930b6612a40318f6f0695128624784a08a6f4b0c36e4315985a0c52123c9e9124107560ea8246862b12f467840a1862a0282299c42907a1144e06680d508690d4e0d489e906a632d20d2ca1514261f2c5fc8442821f043c0a641418d2e061c15f80731412155c37581a50ab617742da90f70dd606940c3807301d2050420f851310da316c73f45178d2e43fa255c8cd17150266257873510f20262251c7af0b2e146a119c049075e12ac03985170946416c119923b115912ae255858f0a3514be5d888cd01e22ed2295c795106a025487e43dd875a03bc27d83dd15f1149e3c9882d10c1140e7a4850313b901d60b080751ebd143e440850f0137004c04d45119bfe0b2c7684075910201d2287c075176514360ed88288453080465882288a130e3c60f44ef898e13ba282c80f116d004613d82790021140e7578ec089f718a44a344f98b623e2a27ac0850bc10eee43e83ba88ef03a41da820b039108d611a811c867b12c423b4235846a0cf215ac06d1c6e0ad453144f38c261d7a276c879218e0472273cd090e1240c400244df81e60f4226dc7a11e950d2e0b4834a89a71c3c38880dc88ef202c3a341b3978a48bc0d9437786f20ddc10c8476899f00dc48744cd8fda1fac0a243639d3a2ccc1b18b60896b284c6268a19185a4a242fa44a19eee2f2a24fc24d040112565d68d6116fd121e45d8ba088ef10a40ee4435847e05120a8c45f11960542029c38b01fe10d444d86a9148e12fc4dd89c3137a232c439830919c62fb44bb8a3500a632e41b088bd0ce219d43a6847703ee00245c4447780122ef20fbc49d18d21ca415481f688eb079c0a244718f0236f222bc6b1098e115c2b7928d0dfe2c5a22bc4c716062cc407f86ff03510776543863a807700ec22b400b801600ec0ee40f9801600ec07c42158076002c10a436f801600ec1b740118076002c00840af801600ec057433980760ce2237c00b0076253a232c00b007635da231c00b007640b20ccc00b007606620fbc03b03ed116e01d800b1bc9115601d8764888700ec39844398076310220ac00b1299102601d87f284a7002c1294407801644a21f2c03b0016127a1f1c03b0cfd0f8601d800b25090ef601d800b0a810ee601d800b21a50ede01d800b08710da6005803b1d710d7e005803b20cd055601d800b02a90d0e005803b1d110cfe0058eec85a300ec00585f6804b002c01d8024854700ec0058ff6852f00ec266428380163bd2138c00b00761252135c00b00762462134c00b1b09096e01d800b1d910956005803b1d99093600588d8847f002c5ff422d801600ec5f54201801600ec23741e78076002c48141db801600ec231407d801600ec03e41d7807623820d3c03b11fd017e01d805e832f00ec47d4191807623e20a2c03b1ae1047e01d8df681e7002c01d8d4e81bf00ec61540bf8f02243204dc8cb02c1024e34180be80d71ba47728b2c806b31ac5de8b990a5a3fac396402f81262eea00ac1db0402075410281d703fa0c5400d8015006a2a54720809b00d629dc06f811f01e620d441e814525e600bc30d87b2828b0f3c36086e50b36138c3078f6113e503ce01a8015152a364472040df811e20ec2c9915e813700f44178eb1024501ae01a8015152a390436081db0402075410281fd03ca0c5404d80df0b16166c2cc859300e6047c03586ed037a358c002406b9c820f3c01e86130c3e03cc0c8806b21e62af44418a1317f2233c6c5411f9a5241f400280f5907a1d82035c07700d503ce30f86131c8200f441a876d0ee61d843ba84bd01ea2af4079811f17622eec5e78b971072016c135411f9106233c50c8bbd17322e24685906481e714b44678f7481bf3c6c979861b0f6620d43b0886522ee0bea04dc015152a390401a83cf0d8208040ea820503fa0c541448817203216648ab8f1b0dde187c0e1926b1a52420201ac015006a2a5472040978746110a035cbcf10722f3c5ba83fb00d500d601a803d198e076c706409397861bdc02c406b96662eec5e78bc90e3a2f0c47b92dc80b301645e14035952a00d2023c5a709b500d6100908b002a076c0ea820503ae006c720803d006a1d8c31388a90b361bcc73f81170d8a20f409188c322ee205c80c84ab0a263fc40a085e6806b005472081db03aa006c01a88350ee632b42704035802a081472081fd0322025c01a806b21e626744678b8916c6011c5d3406b807a2ec45dd8ba5179e2f0c44a85a70dee0f3c02c403583fa00540f2820503aa390404b8191007a0d4428383cf22b200d40498bc9174a2e1c0358bc281270054720850703fa025c87988cf17122f2c0498ba6812f2ccc4678b34812700ec005803d0a0e044c1029159079e0d440fe819103aa07940e2803500d62674467888317662ef45bb8a151432284c2d3887519c630646168c4d061e295c0f382a3230d01ae005803b098e044c5d88bbb179e1c745ba85a725ba276c4f28ce318da314c626890f12a20ee40f383f71ac217d418786ab188100d618a837f195a00d2023c03b0016131c1c680471105005610081d5040a07f400d8325002603cc0778009208a013c04d8097002a44d4035814501be143c04940dfa26a) (q (ReplayFast.packedGroup 6 0xecc0168bbd00a22cd43c3804f1796004c03180750b423fac5e98f89006a276c4f18637012331346698a470a16173a028c053003a2ddc18c802d07620144048826703d2438c8ad813f027902460288053076200745bb8319005a14b4009806300ea2e2400f82df17322ef45e98bc523421de42948ba7017a024431281151dc61a941bb4091971200b45de8bc50ef2004c5e991a100a22d3402983b1003e2e6403180750b423fac58d804d01a6173c4d689b30f5a31b4613863b14a63dc2028c053003a2ddc1d8802d0a5a007c5cc801300c601d42d08feb17120b7c5de8bd300de2f148d087790a522e9c3eb81d913d228cc678863b097a0864943814b085207f445e8a2704610076016852d00c6014c00f8b9917122ef40098bd301222e9c028801d0d262f148d087791381007600f8b990122004c5e9806300a2007459a802d0a5a2f2c03a85a100a63fac5a689d124e226ec4d69187232e18dc1334091803a2cd41e3801f1732004c03180750b42014c5c4802d177a2f4c0488b4d017a0c0404e83bf0c4a2f845e291a1050a12f43bc8246813b014c016801f17323fac58d81d101a600a2048c01d166a18743a5401d80a62e240168bbd049e1e1c00e8f890122024e6778ba681232f2c00f8b990026018c03a85a100a62e245e984ef0d262f1200ec02d177a2e243c3824f0026018c5e5801f173201d42d080531fd600d44ed89e318da334c04882fd06022d341d68cef0366007469885ce812300b45de8b890f0e007c5cc801300c601d42d082df025d018e0298b890026007c16f8b99005a2ef407082730162018c5a6830101222cd47c4878701262f2c01a89e512d602741df8b1b0736373204eca9d025d024e0168bbd1712004c00f805301222cd43c380631f1209cc0588b4d060203845cc8feb05be2f4c389916b072a0fd45358efb12ce25f461383d11c5e09dc3f182d681230384472812080df1a4c029406380a6007c34980e080a7018c31b802d177a2e240298b3500c62d8c00f8b99163602445a6861d174e2a7422f80ef1789014e029879b00de018c5b1802d003e2e647f5801317a618740498bb3024209cc1228713016221fc1838b1b174e03fc54e8b991fd60e2c49184bf12de25d43528bed12b6369c8cb8d8109764afc149409396362d8c5d380ff003e004c5e98a4713762fb4735919680a701bc0318b63003e2f14070861d00a62e9a037c63700c7018c049806f025a2cd2037c09300262d8c016801f17323fac5c482df177a1e1c03782ff03e60274097879303a60864054412f977a2f2c2968fad006902a60168bbd03e60e0c17f801317a6007c16f856912de25cc6718991183238bc29682590fc60bb4293409d805a2ef40f9801f173221c42d0872d17662794139896b14d602c2037c06f0127018c0498add1669024e00f8b99005a018c7f5824f199e4572031cb63005a007c5cc8feb17122ef40098b1b063e0e2c0318bc501c21bdc3bc80750b42027418580930086088c49380a9026a009433885cb0bae26cc2a292d681532514260899718da41da049c02d003e2e647f58b631636018c0498b4d0e962cd204ec02d003e2e647f58b890126004c07080750b422ef45e287790dee0e2c5e982df14fa00a44c892db121e03444b7867113b615a4284822503ed024e00f8b9901a60bfc0144053803e2e6400980750b422e2458d8bd3005a3fac2f484c702a21aa4153805280c7018c037c0ef1699018e5b18b1b1712007c5cc802d177a02441478b348053004c00f82df173200b45de8bc501c21bdc03a85a11f79007e346862d171200a400f806280532e240318617110e1eb40168b8900c6024c30b801300521a34281869502e612f4445831f110e2f145de877916c61bdc58d8bd3166a0e3c111806f03120c1c5bb826d20ee46844f881dd12ee1a94778836080df00a45b1868d178a088c0498b1b071e2e240318503005a2ef437b801317a615a434a897302e630b425e907680c700a45b1802d177a1a345e286f701262c6c5d383130cb62cd2014c02d177a1a345e286f70026024c58d8bd314fa018c27d904500522d347c48b891a462cd4021806f174e48bc152848f0926126c8d6807500a2169c1688dc31b7a265c1818305104a13dc134813880df00a459a802d177a1a3482284fb1f122d343148093178a16c4741848f00de3d4c04e89e512d629ac6fe8b7680c708bc45f90870632018c0b385b3066e02a434582bd1ee6301c14581690fba04bc2988004824b0d7c0a240938cba3af4121809303121eac0924189966a2d8c5e2822300262f4c0168bbd169a2bb43d582871711024e3188886805b072c1468b89136a2e64016870b0f1a004c5e980ef209e2d3458d8093085245ac18f83db166a063476a848f232e26dc49284611f4d024e016835506fe413c58d80ef169a2e64385878d136a2e9c146809304e602c41fa8301033e401c5b1848f25ce0622049c02d209e03bc14689b500260b7c385878d17a601d428a92e7031a090476a820f091e11ec8cb8ec3135a20646618fe0805b004c5e989b5051a00b418f8c91039618dc54e80e1009a42f49748514805b072c049801317a600b48b5848b051a26d45e2922f01c201d40ef89bd146a1e7c10b88191fc1024e0098bd3178a26d45d3828d17122f2c8d086ff03964b9c54e80e1166a) (ReplayFast.packedGroup 6 0x143c5d8818d0d82111c5ce8b6d03662eac0228b7f0b361a6404a886516562eb43f18d2b119e2d0c54a8bb2808b143c5d8807b033e06343608b9d03662eac2238b6d08962d64183838d05b60b0c21486a514d213ac3c18883142a28645098ce31a1630b45fc8c4d1c2e266c4918f83020a040c02281cf16561e5c5d6849520e2131c2218225082a159c04041cf8a1e2db450a8ced14d62d0c09fca95039501167c1886110ce1f8c2c5813f047e09344788201098617c427b8871008a094439541b38a1e112c5ac844716da0b9416d8ae521ba2eb45d786ff03662dfc2638be516561e8c43088090397114c5d941b38b361e84433419f822e06362878bb1031323345da407b82d201ea0b9cb2b0a1e2ec43ba87890f0a1dfc5bf8bab175a166c4048dbf155a4bca0b4c50f119a2ec203dc07b1769059e17481b10b0e00120a8c59b0f42217a0a7c3810f0a07cc46a414d896a220a032c62f0f5e019201fc7a9041602443a2803e82974a4c97941478a1e2ec44678f371765050e219822c827f23ac184835a827b231461c80c082731e3c38582cb19bd04c63848ae482570dcc73b4013823a13d2001c627007a2d640098b5f113e22e40018b6116a618ac3098b0716ae18540958819026232a462683eb027a04fc0a1807d989a02dc636807d13fe20ac3be84c702721d620a1c2c310b904fe5ab803d0c2a02dc40c8b59113e295437a88730df21c1c38286ff0f822d6c5ae878b079e1dac5a884bd0bea03e4169814707a104f601e8b59113e1a5c0889025121e1be45ad4139921e073c1148d6f04fe0662095c61316ae18ac5a9801316be000c5b0812b137e3134616813902322d72095c03d0c2618545ab862b160e2d4c0098b5f16b2000c5b08a5507d604f409f812b02de04c46368ca9131a04645ae8835079e2d440a18b6304ae21420a1c157113e19e420186550ca2148c29086a5118e10a41e983b9061e0c3413d849e827f00f430a8b57160e2d4c5ac889f00062d8428f813f142604e45ae86ff227a046459c89e9152a27d45b187eb0f8904fe01e8b590a3e227c52a8c53131a0f3c5a8813f16c619dc3f5864f0caa1e643e286a702b609f413d8705093d04fe01e8b59113e214434b90250fc6396c5ad413d807a18545ab8b5316b2227c0018b61026231b46298ca902322d7441a83cf16a209e409e8b6314f604443e783f30a6504f613c889f0fda10043e3879910e61be41eb8b5b0c9226e47084131960e2d4c0018b61142604e45ae913d16722a54097412b807a2d643158b0700062d843098b570c2a2d4c52a805f135604c4509899702722d743be84c71be232542c684f70256220a09cc961025e0f3c0018b6110a229ec08890cb10120fcc1c985eb0a0104c652a81d7139e00f4309861516ae2d4c5ac801316be227c2e2800316c231b4654898d02322d741e78b51025e337c3e788a514f6044435284290d020fcc26f412f800604b65b08121919e2d8a08cc77d1bc5044686590b71fc9004e31580131642000c5b0862716a604643be81108233004c590811902232d743cb811082332c1c0018b610c260e945ab803d16b204645b18851085a1ffc2118b511fca2d6c45186f710e9046600188cf16c1004e0098b5b105e1c343fb87db11821b7c89941118e261442009c6130c4e004c3158b0680272d4c5ab800316c21e1401e8b591ade28645098d0b185a31341f580130d4a1a9c6ff8b5d0dee131c0998198802700f430a8b5723fe17c476883cf1bfe12f40d883590e79000e001801319d10266317809881cb227c07240ef914629e45a583ff115628a4511892d195216b42d783d32472056413e836e81cb24b412d40e19df24a9206ec8091b7e1e2c106821e817b2e5c2d0817e815322ac898803d10710276113843106b5024e30d809281370e9c781409389ae1e545f48249144e0464306409189a6449a03ac09b0005012e3d084af0c4e166c037851b0412012a037c7a1095e189c2cd908b08d20daa032c23314de0012031c0e509a6298a02bc51f0ce2193a029c5af01bd014638b871501ba35ea027c0050d7e11ca01ac1bf0222053a016c49d0f0e39ca014cc4b1c561b4c0a140098f0e388a001c0090005007e1ae8da102610076629890f0f8a1f1c18680158a46147c13c84348007411400a801d00a6000c0168bbd009e3e247948ba71712007c5cc805300060ecc009806300ea00b47f58bd30c6e00a444787931ee100a62d089db0122278a00ecadd0007000c00f8b990026018c03a85a100a600b47f58b89177a2f4c53e8b1b009a00545a68057201e034c2e789ad136626dc6368c2711da00745e280291ee21bdc3bc8303060a07940fa8329064e00d410c8cb50eaa1304413826908ca257c0db843705e500d61d88600803b310c18d813c802b014c349801300c601d45e98b89003e2e645e28053005a2ef43bc83ad1fd6168437b81d9137601940494003803e2e64009806300ea1684029802d17122ef400e8b770632014401a8bc500de015c1d6800315f2104400a821080df007c5cc802d0a5a004c0318075177a2e240288b350f0e00d45e28bd3234214a45d3804f00a600745bb83190766189408a8f571bce1b741bc814d088206040ea83dd147900d6028801f1732004c03180750b42014c016806f00ae00d41df8ba6806b2e2400f8b9900a6))) (q (ReplayFast.packedGroup 6 0xb6e343804485af16e402242d38b6601120a6c77902990b46450836e8023227c00842cd88b63f9a0a0c14114f504d62d08134833b1aac0ce42c191420e42136c26d0a010af623d84fc85671e8c67d40578b42015a04dc789013504ae1b8812a8047008c289415d90f212da07cc78902b9000600080f8804f009c231413f852604fa11ac5b104690a9e2d882cc80ab015430342a58c5e14920ffc71103fd0a7e44f83f682cf0ebc0b3403f876a00fa147c83515c90a3625581f6851713ac40241ef83de05820f1c71103c5094601e825082e31c2c0b84289a3a20582143cf4503f90a167458160835f11ec0d74167822a01545138166846f19a402241678476438c1bd887b01c6137488881670c2102a608a8055144e16dc1758849046e0ccc05482e105d221ec07184830fc100d63d78a6f006909fe5a6839903f902a608a83af06f101d603a80a884ef01d47a640e180ea0382077c07501dd028603a80a0817b01d405e427380ea2342136c07506c5099e03a84ce806f01d401b403b80ea00ea12dc0751ee9096603a899284a301d4480405b80ea016a124c0750e39091e03a92a4848b01d4784424380ea47ba119c0751f2108c603a8a48845f01d46ed422b80ea390210fc0750789085e03a8b32842301d453c420f80ea2f22100c07516c107f603a8bce83ef01d45c341e980ea2e920ddc075172d06c603a8b4a834b01d458c412d80ea2f0a090c0751775029e06f843106c1016608e80850026129c2f1402f80ea00ba01ec82f014e141c6c884b902420f3c4bc81230cda01dc01e804500b206945bb8ba716c62ef421585a7071a1bdc096847d0b361a6459a41a5919e016603a882f014e141c6c884b902420f3c4bc81230cda01dc01e804516c22e945ba8bbb0b4e10ac37b812d0d0a0162091c075034904861e78075024220bc2838f87024606968798bc2824700f43898dff0362045c65182e10ada0c842418122824301d4214882f1b22141c053803d008a1d2434489d9097201dc096859b02422d8401b8ba516ea2eec2d386f7132201644b7899b034a2c62090c68913b212e495b882f09723644862882f014e141c214868913b212e40968d91007a01142d381bb024107763d78a0083770c1c2cd80770e920e344678bbd0dee11f47f98b35163606963d780490c6a3f62096cd910f6a04b20a6c6f70b4e21d426381dc825f055c0a2412d80ea00f402281a5024e01dc096812f029a29e401b8ba5170e2dd45e78bbb0b4e1de41fd86f702f6073c4c8890f125a089c11281050206261c4ed897d1b3e0f441e9815703d224c40a281bb053e11aa0f4c953047e3f0c52b414d825e21040f4814d0b4e43120f4c6f703bf233c5de414d80ee43140a688cf17110536263814c825b01d4096838d00ea00f40228077006e2e945c38bbb0b4e131c3bc86f703bb26441a941a5834a075e03a90d90cbe2d820d2c1d700ee04bc03a816d034a1fec5dd41d780ea169c8628ba4834b01d40b68bbb14da11645b78b9f11061a9c18381a482db01d437b816d1426281401b8ba51fe62c620b6cbf9189a243c8058843060e0d5c6f88b66822701d45d28b87172e3fa45dd40a78e1a20bc3fb87d9014e00f4899859310ae305486e800508924aa2053c7f7056501de03b8113007a224a03bc0a7211220bc053807710da4222053c075007a390203ec89b0cad003603a803d008a22e45e7835116360e941e7807703aa141c5e28bcb00fa166c0b680a70d3220ec006416d889a3bba08ccb631c322d8c03280c11076029a032c76102da20f4002403580921ebc1d7803d0b3618d408b80350de21bac28d81850ab2019435140a7814e2d8a03ecba70b4e1bfc5c4922f0efa220c50c8a13185a313408c813307d601f20eac835014d074e03a8a7916ea2f240ad81570311074611d831d0e160cd20e7c307201a248a0e5c03d008900463e380110f89014643d8050836705641ea419f83da06220c6c30102b224b496440b181622dd20b0c16117a10626291851f086905ce1cc832282d30be4160415f836a1ce48fd413f8e221c2c269923b075614da088c7171c1d02ee5098bf9142a0bfc93a899101ee13c2022c50f008a14bc5ac407b8b36186c2394045808a2d0c287813e808b143c5d8838d00f6011453488cf119a2ecc5da8cdf175a3cdc5b684b9175e15cc37f80bb008a337c5d6850f17620e3444190e902e61df45d58b7f1012166c2fd81fa817710ac1fa82ff142a284c676897b17f2267c6da8e17066201a41e980cd032a057c4c889290b46093203dc50f03962e3c0b48bb514f6322c42886970a1e06245a1807b16fe011478880f119be409408890c104ae0a248f3822b16b22eb42b98183173a18ac377804d0782115c42d80ba83132e3c2878bb1119e432c5d94147927207e2050c34d06920284105811d078501ee2878b8f00f6072a040c59b0a5501ee2ae80458a1e2ec40c4850f176206345ac838d033e2dfc02288830f121df45958bad028e17aa022c50f142631340e58081173a067c5bf818d16b201143528979175a1254930807b1621067e0c68b590a1e2ec41c681170b361a6404a8b2b175a088c0cf8a1317f2385c1e78b6c833f143c5d881170b3602545d6869916561dfc0c6890716b10636287852e8103143c5d886c1031101ee2ce803905b901160cf82db00f6) (q (ReplayFast.packedGroup 6 0x1b94432410d821a004a0aac70b02a905be0098697021905563c584e681eb030407a410d8456039606088c481bb14642c28fd881b71e8c10b40a58b260b7c37740138026029479b81fc818703547f340a5814a229411540a5879e004a042c4831ef1017e2d0805f0cea055c020897d13920f643df865480831684787892d0e0e1ef43dd83690219007e4be8a350081004e00f8273036202c400981bb041e021412481fd0456072c2d0808912de1fb438f83f5040210ac1088e2904320a3c09682470dfe0894938812b12c2035419a8cf6810b1f8c04280a185b622ba042c0b1003e06c41fa8273040210ac01b8573002606ec10782110fc6168404280a1025a1bfc05e8267031a04ac49681cf02f627a44b080c501aa25f407b8227044a339c11883d103ca0aa40a987b9014a1f9c3918023028a1d4c26481e6814b04843d1831f0e8221e443d870f01850286042824f002606ec2d080b1003e06c41fa8273040210ac01b8573041e08443a4831d02c202844e89271125a05ec519896112fa339c1e882a9038e1f9c02040a18162007c0d883f5040210ac01b8573041e096c3de8dbf07a2079473a897c810b004c0dd85a10162007c0d883f5040210ac01b8573041e085c026806f025a36fc0f28ce712c232a4222927080df1bfc8fa404d842e06ec2d080b107ea15cc100812104b60f7a00fc01f152a0922020c3d307a205640ab87b904f6051445e86ad03cd007e10080b1085600dc2b980130376083c10887e3003e3bfc096804d0dfe085c3d183cb152a0c7c3a3887910f61c3c0fe848f07f608ac0e583590ce616840728267125a1a944d6897d118a23042e883d30082082200fc20b042e02c42b980130376083c00f804d840204b437f91f50b42072c54a822a803f082c06e801f03ee0204115401f8026082c00f87e3052a1e2c2758cc8803f1f8c0f040138402083c10887e30b8a0ccc0fb832910a207f4037832500261c2c4fe878b1dfe05c415989832526081410b8239052602140b7811d014a0364050894108aa07a47cd81a5122603fc05880370086036c215801e802701bc194833303ee08043f1812d009a0bf401b815f042e05541068205211604747ee81a511b607a43098f43002505560af822f1f3610442098695096233e42768466809b083c09686ff00de1f8c100832910a207f43f587ed00ee0ccc0fb8211039202c41fd842b04461e8c1e5847704160acc19e831f036a069402681d7034e02940aa821904de0be403980d902de07a426684151fe5055621586ff1c2e25bc4b9897b185a0f4c1e887b904f61d7426284c102a9088e100842b025a085c11c82470f02088c4b78ce512f646e20e4c12d03ee08040af821704721e0411183cf025a08041078161048609dc67241a788560714112827d010a0f440e4897d06fe25c470b406f841e1f8c100832910a207f43f587ed00ee1c7c10881b1046609cc17f88cb02c2072c1e780b1084210ac044896f066e33dc0f28eff025a091c70b8217044a1e8c03781f9067a01cc49f816f034d0cde058821112c232a41e983d102ae1ef413e8455067e099a19ac1f9127611520d4c6ff098e06a2194c7e306510cce3f1804b065321441244327891e3eea0f0c70b0f16078439f432398ae0692190c8b904b10c7e3888c3e85671c3c254873e854b1c2c3c892e2853716c476c415f8f46082c1e5815f0e8d06e61e780b080bf017c0dc426184f609f401d4209818a09820aac24d02a907ee01b902883430f441ec8339034106ce44c882110461edc329815902ae11d20d0c159045905a644c87b903660d7a098c89f131e04c4291864e8263263c4c88fc5061a0da2028c7170e2a0c441d5923b21c60142029c0530362072c01e8835079e15cc6708cad0f9e03c4364831d168209cc7f2813101021c64035887480a700f418f81cb02d207ec0298b3d16922d145a381b11e6e03c47f281a102fe10620d0c1cb117216742d082af039a2cfa029c053185a28640fd81b1168e05a48c08b4480a707ec0b48b45064206840d88b4716921ddc04c91811676072c44f8b4714a228545098bf904122d0414d8b391fca385c0bf87cb00a50a6e09e91d50da508260d88b4702d22d143bb92a7039621d40788fe4834306840fdc0f104e506860b48b45031e072c5a4889f03622d1c3bb92a701e23f9443a8b4113e6358c2274169968e06c419081fb0341026637f881d193d01be3d182f9109a2184037820902d101be171829a8097012c1528c0d0131012e025806f101a136a0fdcb3b007a2d2437f81cb113e03c44048ca7204a07ec59c885119ea1a7415b82bb167e16848fa8b1f0f46229c15987470e1e12ca190cf37063f06840d8423997ae08041c4821683a307a410080b104b6169c0bd4131994604c2095c3011e790146385805080f31e5418881d106f20dd426a812b035a1c2c38a85bd000a15dc1a48441047201e4407915683a31c5c120833480f30ea447281d1047242640398817083a01e2114c62b05a60732003c759026608a4003843882830504428431d81e217aa0dbd11709e506760db819c80af227c02b412b86da04aa0aec71502b904fe387813e863718f436b43138c7a1a8a179c63d0a750bb631e853885d718f429a40458cd60112174c66500890b96333804485c31af402242df8d72011216ec6b70089) (ReplayFast.packedGroup 6 0xa7434b81bb0d360b6c337886910be206441b82ed02160bd4424801a8217084408581e8825f302440886970d360b6c33786db0b36164c09782ed003607a2056c115025a3024408869b0e161e2c679404d822a04b460488110d2e01346df870b0f160a9414a8203015a06bc7df404d832e045409682db0d2e3024408889902aa06ec2d080370f6a096c4878961125a27dc090820101620024108832502d209cc1fe804d10321c240c78010809b204443082f90099065e61e8c0882d31dd43cb83cd042d045640d86ff05b61a5c0dd85a118120a7433788990f6a00241088169125a25f44fb87c504c6148c79b80b1085e017c13e86af022905be3bc88e682d330244088f37181202c4180815594ba06c20a5c1f702421de444c881b0f6a002437f92cd1fde07a4247805b0b62491a098c8af11660afc17482e5188a4b02097c009041e07dc09081bb00b61984016411f8a9e0bca08ac0b1041e00243e3827b0f8a0844008852103a60fe47cc803a820b41fc6064103820a040c01d40cb8422079c01d80cb028904361e78b7682171aa402f406d811a023c2c9883b0dde219442f81c30f4601b417d40bf8742010c3c084c70b4e1bfc05f8dbd13de27c44f586ab0d4e0f244a8819904f60b1c177822105a9038e1e5859b0f42052a059c5b704ca43dc37640138b36219442f82b70f5e0bea004c7e30012004c07888af0455022e046811b0d86329430882bd0dd9007e385878b003e022c66082fb10c1007e3848cc1206200142c980b310c500663c5870b0e1238448188d1d1f8d002600987e30cde00642c9810d0d2e0b6c60481bb0b42007c41b810b0b222194090825b03ee0be410b800900832a540d8401f821a0b6c34b81bb0b42302410780e302c2226400c85930ac219bc00987e3025a09dc37f8041022a1aa435781e9003e07dc79b80b1085e047c1f9841b056e06c4434830113a21dd449689e912fa1d4c7b183d10982056c130411f80260064086812d041e1bfc02080e302c20b6c3378c090d2e06ec13b81150d5207a400f8f3701621abc2d08899023e329c090411f83ee06ec2b08211093a1de471085cb1f7607944d68301061e31b40d887530eaa473c260811f042d045637f829d0422017c79b80b080bf168444c842f117a28cc4c7805702610106107812d0dfe038c0b08277021a0b6c34b81bb0b42302414e8899003219bc00987e30d4a481c35f8041055a0adc02f82fd02421f9c08a8a33117a10a421783e9016104562d08211131e04c47e280b102a60fba086c0e30455042e04788370e161e2c6b48863056a0bea072c6a92411007e0468317022a01ea00cc7e3003e1b6c00c8697211608ac7318116815b1e2c5568efe8033007c36d86d90d4a19bc009820f04221f8c0dd80ad05ba1b0442486c3113e16840b091770456302434d829d05ea219443488190e120b8c173812d0dfe010417e837d06ea045400c81210fce039200cc7a30f42069c10f8019036902b600980f1041e004c00f86a50216227c05681bb03d2167c36d866f04221f8c0b0831b031e0c84604805f053a048412d87e700823cdc058842f061e0c3409889bb146622f440c88231042217c01d87951f0607da056c01f0db619bc056810b83960b6c12c40ad841e04b437f81bb03d2167c35282110fc6227c0718161063609dc056885f0eea14a40fb87a1049204843f387e901cb3cdc058842f0262408a071c0f10025007e009801f01ca058206bc341080d01c6038806d0625007e0b7801f01ae0c8402fc71f037607a42cf866f0026083c10888a501e20b6c604841702c2227c14e80b10d5210bc54a81b107ea0c0402f804100ae1ef44e6898107a1035e0b781bb003e07a42cf866f0026083c10882490242096c07882db18121f9c3f48161113e1aa40208f37016210bc0988301061e0c3451988bd0f72208c41081b3139227344d8898101ae0f540b4812e81af167c1fc8339032e009c11689130ba2067406b4041913e24b44e486510c9e054c3db9027085210bc05883191ffd007e0b781bb0cde004c10782110fc6042c124812101e20b6c3f387e902c2227c79b8a95116202c40d883f3085e0c04020801e803706ec16d85a118120484337809303ee016c1f8801b01c605542db810d034a001438485cb05ea26cc43288611a16162c3ba87971e02085a0aac879144e22c412082bb23b1043608d809303ee06ec33785b704ca18440d286e5097a172c4d98d0b021a085c17c8d16821b1e1c7b6401b80361c5426e8a270919042e0b780130fc60434604810b02aa1e2c0498295054a285c69f4155800a046c60480f1109605440aa88650dca09940b8c60f090a138a0aac2b7194d042e00980f102c2105c058842f18120a740dd82db0b42083c44f869b114a1c7c33787e301160b0c17a8155025a09dc37f81710dca186c30f81c710d207dc0d288bd0eea1e8c35686af042e076c4fd87f50a8a152408585ca82e303c40458155025a0b0c0b0869b18120b6c33787e3039216dc08a887d144e05c43078815035e45da0e4c417016210bc14e81bb0b42229438f821108e6166c0fb81c7117a1ab435781db13f61fd429f85491f76172c187830d1366119423c803a838f06ec51a8a33136224b44e885cd05fa06c406281b59a8e39b20d3c1e303fe087a0b8c37d047a0b9c16c8a270c16)))) (q (q (ReplayFast.packedGroup 6 0x26444878877125a25bc4b0898113ee2a540d8827307ea0ff47b181c91ab600440ad882104d501f601b80b1113208042cf8991121e21dc497896f12c226044ae807d152a06c413983f517b62bb41fe8a6b1ec60f440348f5504f6174c494407d8b3e00dc058889904221aa402f80571042208c0d082790f8603cc03e867502b20492043c003010e050454a827302f605b403088cd17362d945e38b4f177e168417f86f71e6e2de44518991142a061a030ca950ff23cdc386832d115e051c67a8061181105ee0a081638ff220b438987db028f2ba414081628283021c2f480031e6e3adc2b9814102da23345cd8b65179a2de45e3838d0b420c1c03786ff02fe243c43b817b039e28544b08981044a061c38f8a95169e0fd46bc81c91ab604ac1e88f8d04f2051c48b4187a3022efa0b6c2db02630b5c16e813082833cdc2b98eb7010e000c04288cd17362d945e68b790b420e341838141177e20246df8295152a0794247816c82830c1c1c686f91322073c0bd8a1501ee08641f38b8b0f2a135c44886c30531021654a82db05ae0b7400982e5030602140a08608830733d428241418c22187c6b9408782821fe454a81831e6e1c3419688af19ea302416d82b100c30aec04387df00c20baa0c1c141152a09cc3da8003114a3cdc75b8fe5119a2a045cd8bbf058a2ea45b28b79169e0fd40f7857b110628546718ced059a267c0b98a6b166e09445e386f707c24964204418185b62ba20a0c0030282202479b8eb70ae606040c188cd058a2ea45b28bcd16f22f1c37f830723ea3fcc4c88b37163a28543d188830efa0a342cd8151009218d406e4183952a09ca0c0c14102fb20243c5870b09120a520b6cb4f07ea35e4802896112d232a44878cd307a21c1c38285cb04f219c40114141800605048ac8f370ae623345df82c516ca2de45e3838d060e35620a0c1410b36000c3ca8f371d6e15cc4668bbf058a2ea45b28bcd16f21be41c6830705823fcc59b8b1d0c6a01242a9851b097a134487d8d371fb505a65ca86f91721029616d88b3115e095c0c180a50dde0b840d541418006229454a8273051a23345408b9b177e1aec1628ba916ca2f345a787830df222d417f8883142a338c6768991100636944cf889f07c504de2a4854b1b65039e0d280d3072e4012023cce317da26441958c68808b22742fe40398b423a8a009c2dd05b60b5c1744003a182000c00990cb0d2e29ec6458627038e05042f387c9083e166c0c186f28027432c79b859b030e1a5c3138013053613e437980e7026e145c12b8db9191213fc4344003926a011486580030d2e29ec0e383f301e205a413982010072070a001d0cb008a014c1cc81c7008e45640788f3702d23f942b98039022a26442ce8002822b25bc50a824b2302121a001c045038e05a401c8f370ae6120486580f11fca011c34b88af0fc6014c1cc81cb039a1794001848f085604545c08b8316fa169c0b64115a2b20a2c43a8883173e13a45d14047808a29ec1f981c72196014c1cc81cb12f210a402384810ae60c040788169063a00e40358883142a284c6768bf9065e09b412592c503e61be40be404793b2211c43640458d2e409479b8573051a011c8ac8115041e0584096827710a21a5c86581b11e6e02c4180814b0b3a04843bc8257008a1acc0d781e8822b0a34023828b22b2432c79b8573119a2d3c1448bcd16f2170c08a83f510a22efc34b87e304ae011443a8ba90ed2184c06285dd0662123c9098966808f432c79b8573051a069c0d88121001202c412d8d4d0602085c4288797046a058479b80b1085e095c02281810c56184c0f480470d52169c8138dc303a7206425e88448303095c34b8c4f0bba060452d86f308f6213c56041a790a2095c3f190cb1e6e15cc14688cd169e0a245df8bcd16f21e0c37c81151a9a2cdc05c8045035e069a022c697008a29ea0e4c8a302b2458a047c8a312f627d44c8829f011d06ce6a681f6811f09547494013845218ac34b855d0b361bcc0e081bf04ae0c6c1b2808f0b0e004a0c3c6970c4e06ca0becb29084e21d20b4c697116638144284045830e05f42f28f93008900e634b88af0c5605a401c41c78b62184c36081548387072c107889f03d2169c02982ff03ee08440d280ff038642ec240899b0856319c1f6896f12ea1a9c4bd895b07a60f447f1815b04fa0b420e1c0ff0396083c44f85a700a60bfc12d81a91fe629cc09641b5914617f20d9c59b1fe21bcc0c188b2835f16c430981cc808f08040b081a50162011c0f441a7919a2efc5bc8bcd16ca2ea43c186f9060e21d20cbc4c30d4e39520c7c55105e505a62f3847f14b505563058f0b0c11050e2d88618825f0e8c59b411582c242cc169822b1e6e170c43a410b8862050a00ac89f0f6a002410887c5002a1f1a056c1bb0b42227c3da80090422242c496902713f2272421f87c7002219d4079405f840207ec058404d8036052c21e86a5249d00b62178899117a017c519827913ea098a00dc7b5001219bc16d86970376168408a812d015a048400d87970f2a085c0fb805b1aaa00b200dc7b5015a096c02681970162045409682db0d2e06ec2d08c0910221a6c33780090422042c36d859b0b2604bc02d82ed042e006c17c81e910c21aa440c8343135a172a085c7b5015a096c0268197016204540968c091022) (q (ReplayFast.packedGroup 6 0x72c0188a1511061dd43be877f00722e145988c090b3617ea01cc5a1113e1bfc7dd8877091e25ac61d8746806300b401180110396168400a90250cde329c1f98809152a014c6768ce703ca105c0da8030805b2a5479b8fe4803f00440e585a1002a329c812818b0cde202401e801f152a014c1cc800317822d7444f82ff082e30246dc82bb00622854441877514c621a43a3870f0b3634fa011c0150022329c812818b07e6202401e801f152a014c1cc871f00062e4c5ca916d16aa105c60484811b720a748e2802312de2854957807f1105008e17f81cb113e298445c8ced12f61f2c0bf833119ce0f447b1859d058a16bc13e827b02ae1b041b4823f011e055448889370a8a152415780ab03f203e45bd401f82fa005600880f1002200f400881cb003e083c44f825b00122a54029820105fe09cc00181bb0b4204841088015025a02f4487892f121625bc4d6896112ba27e404e807d00720a7c011814503220a8c0f3810b032a04040cd835b0cae08940c4402383ea10146734015803e2a5413980110396000c0dd805312f205e421480b107ea3384058820f113e096c10082ff0b42048410881e903a215ec4c8890f12160634095896f137626b44b089f901aa00e44f38069002a07d472c80b708e9007e00880f1002200f400f8a950022014c1cc81cb0006456401186c113e636446b18429103201047f28573089e068c01685a113222854441864b185100b68ac8b5517222e4c3bb90e914320c540164041802200a4011402d972a2d5444f80ba8047007c8ac8a950022014c1cc88b900060b1479b8fe50ae6264450a811511061dd48568c29009218d42cd8e2701ba0774336808d089d007e0088ce10022072c00f85a1107e05e42b98a951fca25e47c38053073220d466f831d0d921a940408ca300d6220c50a8a131322313478c89b90a99007e0088179152a3f9445c8003003e3384162401f80062e44008883f172a05e42b98a9500a60e64083831d164d006e3628117018243ba00cc5710a19004e0288cc08023000c008808702c206ec00c87f900c22a5409081b102c604b437b8f370162011418083f50036004c2d0816b10ee085c4b580a91ab60692009c2db0142004c16e82d7116e186c05182e51e62184200dca95036202c4180842f008a04b437b87f903d209142cf8a3513a205ac4dd8217009a060200cc08702c2083c44c801b0012000c0dd821100223cdc0588019025a09dc00f80230d4a1aa40f4924f03ee00b48128120805b168437f877902de12742eb8729061e19d400e89da8047168410786ff085e22640048211005a409c45e8675061a0c3c51989f50029007e107812d0dfe09dc44c801b00122a540d8830107ea007c00982dd05ae14742db87c5034a16ec4fb401f860204b437f842f113207a4122859f12fa27dc8138f630f8a1a940a9851d046d00660438f3701620584107801b000606ec008805f0b4201041928183003e024c0118121101236fc14a8019116e0aec04581bd083d008e04981f707ea0c04059849d042e059c073401f810e0fd41808003037616840b0842f1132006c00881e90d5202e409088091b7e0a5445b82bb091e007c40c80ad117a1c1c3828a35146626c44bd898f0b9e0f4402b8279004502e61808161085e226437c80b3191a409c0e982168083021c020405f810e02c40b0820f003604c40438161041e006c812812104b62a540d88003037600440f4805f0b3e04a410b40b38df204a2043c087119a01845df81ef152a2d3c144800317362a043fc87b5002222944418a1517da33b479b8b790b860fd41fe8a6b24f605cc59b80b901522f1c5d480b3026e1022059c6f719da338c395872907c211bc1f283050cde3b2a050c2db05ae0b7405988b680c31fe40304087800623345cd8087101202842d08f3716f215cc5e68011152a0a242e18b4f07ea03945e386ff02fe07ac487812b142a2cdc4b080c511061e8c18f8d7924f61df40f283af17161d1c2cd8151094a18d4024810f01b903960be8086814b1684021813501ca03e42e589450a860292072c4990922029606b8144810f000c4668b9b179a2efc0438bc71e6e15cc54a80a4804b28843bb8da50b421be4070872d0b9e172c0ba86f9004a0624265890881c3125c013824d06d219d40058fc4814b2de43bb86f915020a242e18b4f230228546718ced1322171c6d2880307fa0a0c0a24087919a2efc00880b9050a04bc59b8883142a33b479b8b7914d62a545a7408583e6227c2d086f91106041c50a8303060a338c5f688030e5a01f4013407f8efa229c5bd407d8b4219d48a7405f84761e5c16d88af014a166c427885b19821dc438a80ec8023021c0b0824300221fe402f8061915e018416d405f84022a540d882ff04e61fe43da8003037604840b1812d0dee3cdc058804507ea038410b81810b42059449688770326073c419818d12b625f451a896b044e08c41e8804d13ce056c0848fc312b2246a026c89b0d52039445e81f71032166c3d7885e8023021c0b0820f00364094043820f0402000c0dd816104b6004409682771e6e02c401b805f03d205b42d080bd1466013202fc0370162226400d82010b3e01fc02f814b034a1a942cd8ee08023021c090825b02c2083c44c80090402090c00181bb04221d2479b80b1006e01f40f480850b42) (ReplayFast.packedGroup 6 0x2360e3803880e73034730807280ff1df40834065812601a45118ca9145627e40588201042204b437f829f024603bc2d785ad076e09a413e807f0c9a02aa011c0650c26008a003c1b1000e02c2023c19900860884164875a804702343618265023605c2007c6c30c361bc2003c1bb0646024a002c047024206c40498007007200f412d8009000a0f3c058808912de003c10b80810365003e1e780b1106a1e5c0ea82011c2e248c10c80f71a0e1dc42f6871503d20d64270899b009a0692002c047012608cc01c803d0012096c10781b1008a072c0908211000e04b4063821700461dd43bc81f70b36189c34c81170dd61bc4454866f053a0be44338d211032001400781bf0349008e02380390372011c0498233007200f4004825b041e06c402281cb0242001c044896f017608046da842b01ee17b40f4809f0b4e069401180cd025618ac511848f018a179c33780688177011c04981b1011227a40908039007a096c004812d018e085c119820f008a072c00380cf03ee02640e381e90b4e131c01180cd025602ec01881331446043c249898103ea07b40e480ca819f00f400481cb01261ebc2cd86271c4e06dc08b81e90dd6169c3378023144601a2063c0450396024c0f98a1f0ef600c41ff85a7016200a40f4400f80d2003c5148a2b018e033c4b289f9065e067c62a404f895a013a018cf27018500b6018802c814b00c4052402580620092070c03101c1035e01880d680df00c40374071806206a2001c00300e100d60018034826b00c40e8413180060c4a017c031005d04be0019166825300c40a6400d8006003208cc0030231049601881ce80eb00c403a409f8062027a00ec0310039048e0188266822b00c41a2410f80620e12086c003245d042e01891f48213000c84d4107806221d205ac003016904060018fea81f3000c29640f380063d9a076c03104c5039e001864481cb000c6c540dd8062094a06dc031048903560019186819b00c47f740c38062242a05ec031125902ee0188876817300c448740b780622642059c0311b8502b60018a7c815700c43e640a980620f4a051c003179502860018b628127000c0fe408f80062c6a045c0031731021e0018bc4810b000c5c4408380062e9a03fc03107ad01f6001842480ef000c5de406b80621f12034c0311155019e0018b3480c3000c5bb40478006011c0ef405f80060c040864047919e011a028c0c10b2606da023c039000e011c0298051038e000c01e86f703962e9c2d38057230101460018122808f000c0ef8003008e00f41154047919e000c01c852d00be00c400181cb000e0f3c0ea80511fca17a42d38047132225bc373916704323d9c683862b009a1cdc0ae405f800614b401c8053050e00c400181cb079e2ddc180887519c22e9a02bc00300ae2f2a02dc6c11b61015e50992710219014600181c7174d011e01880030f2e20d40e58861008e217c17b8b890b2619b43c18875000a06b42f68ba6808f166c3ca885e804700c412d8045121d003e018833119ba22aa003c0070242003c09681bb004607dc01c800303fa072c01e85a10ce600242eb4023800600c40038121001e04b437b81bb036207f401c81cb007a19cc0048045004609cc1e780b107fe010445580d31452069488b82448047000c018803d008a00240fe81cb0ce616842cd812d0dee008c02880d3008e06943ba877b0c6a085c02483270a3501460018031008a072c2d0860503f9011e01881cb0b4204b437b80cd1f5a0f82022c30103710106018813a8047103c33e80c2800f001c00185ee800f000c0ef800f0072008c029803d119e00c40018c2922b2072c2d08b891fd62f145e5838700ce01045b18b1b137627a450a9117230e02648c08ba7245e1aac1ce80071be1008e46780030b3600e40e585a1007a014c0078bc517961ddc02380450d82186c92786f10cde06146ae831300462c6c2ac8b350092128a022c031000600e4023803d1796166c0079159039616840298ba71106011450a8a130d322644938811705fe2ddc3658b62808f000c13f40418062011a007c0030062010400781fd036206ec02881cb007a0f3c02686730b420024058805b07fe3804455405180060964007c031008200e40e58053007a0f3c41a8399009a003c5bd8b9102d22da43c1830110ea36445c6400f808200e4026805307320f3c01e81cb0b42233c0018bcb177a14b45bb800f1711013641a803d0f2a18d42cd809510ce217c08b82b914ee1baa022c00300622ef453e8287166a3e244418085029e041c50a87e70fd20c0c6718bed19da085439683e30b9205dc32c4041800600c401c81cb00a600f41e7804103fa06ec0d28009016219cc06983ff010622aa020c003007217bc0e585a1079e00f402988cf000600c45de852d16362ddc1cf80d306021c9201cc003045500c60018076805b42b48ac8be680471e14042401f8b4207aa00ac6ab000d00462d08e5e8007004454a8053003e008c10082ff039600f4107889f002a40943378ca707e6202400181bb0b42105c60480b1057636fc096806f01b600e200fc01f004703c4008401f802a0044812866f1012329c01e8a9500a60e640e580230b42007c016803116be302444f86ff03d60aec7dd8b21091e4182018c02d0046007c00a8011204a19bc65383f3101200f454a80530732))) (q (q (ReplayFast.packedGroup 6 0xbe0008039000a0804096803d041e1bfc0e5802903d2169c01781d7034a03fc09281b8805f00040128039039600a40f485a7025a00f410786ff001203c41e78123005e02c4511804307f601a43378034805300940008039005202c41fd812d007a083c37f8009039602340dd80750b42288c0788122805b000410840258002024a001c0130f46000c19e8c0d004a00b2029c1cb0071000e0af800280a3050c001404f80b2000a023c0630005011623b800280870eec001403f9462000a01acfdd000500b62bf800280570524001402581d6000a011c0e9000500861888002803f0d3c00140198692000a00ac2070005004e105800280230ea4001400f876a000a000c001079e00e2006c003076a082c04880648003233c0068001074a023a006c00d012e0002006c003002211dc000837f0416024401c81cb001a1e8c1e5800f14c62f643f18347091e0fcc009867300d240d45144013a3320002008c001012e000400888cf001d004600180550622097400c8039039600441a8824f024e00041bf803d0026456461488cf00ee022c0428083010e040426381d9137627a406a8197002a17d200cc0350071004e00188350025003e1c680a0801b000c188813f00c9000601c88cf001e020c0008061106a003404280190e161e2c02b4019807a072c03b80f90f06041c18381d50141003601e81cb0b4e0084040804d01f2003404780510141003e01c8ce100010036001823b075201e2000c039039600f4467808700c2028c37f800d00ce1dfc015808f004a003c0428019000203940738973185a013a000c08f010a010c043877f007a028c0e580230106043405f8819103e20740008997077a06744e183ea8003000c0e580830b4e021c0868311011e02143bf803d01461bfc6368c4d0eb203546f88219043a1a9407b800106fa11b406084e50b26162408f818f00d90066021877f0dfe02b40458d6f0b42285450c8a1317da27d460c8d0b185a029404c805d04f20bc402280ed013602ac3a8852309ee035c8db400f811e019c3bf803d01461bfc05681cb1172166c00787a10096020c162801f0032220c17e830d061e028450c8a13143a30b4626819d22760a5c3ac87530bea086440c80f706fa112c87e4025919e00ac0478087001a019c3bf8039007a028c37f8061015a072c03b8025010a35bc50a8a19142628745f68c191a1630b41558bf901320294072808b0046020c086819d008d009603b808f010e019c3bf803d01461bfc05681cb1172166c00780830b4e0064016918101420bf4186830f142a28645098a1b143a338c5f6898f185a31340ce913b004a0a5c0458cb50bea3954313821901ee1a941be844d08e500ae4678087001a019c3bf8039007a028c37f8061039603c405080e5021625cc2d085a7185a022c041802b00a500364678087007200f405186ff00c2072c01f800d0f46006c050812f060e01c4042877d00e601ac083808280d71b0494c806a80e7022c039888280e3023c0e5800f013e020a006c08f007a028c05681cb00ee1ddc006800f02320214183842b1106285450c8a1302fe36bc6168bf90b5e0264038400d80ee1ddc047803d01461bfc05688b90106003400c80a0807f000c4678087007200f405186ff03960ed403f803f04161e8c23b801b010a0244031834f14c6022c05080b500f501fe4678087007200f405186ff00c2072c03b80f101420c1c02480850252020c029808b00f7168467580b91425012600183b50b361ebc31a855300921a6428d847b04ea045c454883080e716843e84071860e3a641ae80fb01bd007e00f808a80a303fc092401b8006006c09e402380a2008a035c0030b62184c19d85c1181a382a032d12b000500ce00186350b361e84188813f0756038c2289293020a3df401981090de5003e360800e804b44ec0124053800603c431586c102920cec94c8cfc8057000c015859b01d216c489182a701b2014c4959176809f16c436086130bda0cec0298213035a136489f80f5009d014e36086130ec23774304404585e20aa412f4019860e03fc4418a151432284c05b8c2d17f231342d585a9184a3464167843b044a037c14b87531d22207400c40078172288a001c00304e600160788038800700e400280730006024c1198039007a00241078053008a08440e58005025a1bfc00381e90b4e05fc05c80bd018625bc511896113ee01d4034832f06620a7c33786770cf2031402581f7098e019431580710166069407e863f00d602ac40f82a108e901960e585a7007a083c37f85e10bce03c408e848f079e08040e280b1013a248c081852308f1001e01c81cb000601941e7808d000d019601c8003012608cc01e8009041e014c02281cb079e445c058820100ca0224215867312de2f6c39981ba800700e4002800300e71c2c3c5805f906a015e4bc82cb1181008641a859b027202543364003800600e4029803d0396001446780830146017c04385a70dfe05fc03f80b912de02144b0859b0096022c0f580670d32045c010808f001a356c22e80f28043012c3d0859b0c6a012468f86eb05220704098400380721b0466f803900a6233c014806107ea017c01e80a30d82072c00280870dfe023404585a100ae49c40958ceb12c2034c042832f011e1e849278d1f03ca000c0e08072801f166c03d8021001d) (ReplayFast.packedGroup 4 0x9c401d82790a4602aa005c0010072072c01481e90b4e04b401e820f00220804005821700de06e2005c001004a000c0dd800b005204b401c803d041e1bfc004800d0f46004c00782fd008e007c06d83f3145201d2008c001004a049c00181bb001600e40e5802903d2169c096803d041e1bfc00483cf003602c4019821707f607dc3c080751452237c05780bc8007000400282010016012c0fb8039039600a40f485a7025a00f410786ff002206940eb80ff08be049410b80030161004600080050402002c01c81cb005207a42d3812d007a083c37f83cf008a02c4085821680170094000802d0072072c01481e90b4e04b401e820f0dfe0024090802f037619cc089803500920694008820103ae03fc00a830b0612006451489b112e226f406e85cb15b236b464a800b092e029a00cc001005a00940dd86730b4e01d4205840d08ba06240138f8f135a314c5fc8c4d18aa4bb41b04015800200940dd81e901b6027c514845d00e900460008025007200bc014803d001204b40e581bb0ce6044c0f48121006a1ebc2cd8e27022e00841e7801101620fec02080c5007e006400a8109243e01f201ac001039606ec096820f0012085c0dc8025005a1dec33985a70dfe0fec0348a291456288c4ef89eb017a0aac4c681151ce6369489d830f01c1)) (q (ReplayFast.packedGroup 3 0x6b400b400d800200141008039007a096c00188350396002c0d281d7079e02c401b842b013e07a402d86130bda1d848d3804e801700e41e78001004a00b401c803d04b600240e58121000602c41fd804d01e207dc10080370856002c10b82390f0e00340f481350b4e086c01880bd019a07c44be8a29021e124c1b480a8801b18ac36085b100a200ac30486951ce1002e31580030072013441a80230f2e0444021804f06ce178a001c001025a00e40e5803d041e002401481e90006002c0d281b9004a00b400081bb0ce6169c37f83fb00ea01045148a2b144628b406880c9136226f405e89f9003a067464a830d103e) (ReplayFast.packedGroup 2 0x1800d004a000400581bb00a616840028039007a0f3c004825b016200dc1fd800700e9002e001800b001b1c2c3c5805f0071002e00080030016069401c81cb106a00f412d8005040200340888217071e0f3c05880370856027c0f485ed0ec2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2785,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z876,Z3825,Z876,Z876⟩,Z1490,Z2203⟩,⟨⟨(R u71 Z302 71),Z3052,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3937,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1676 65),(R Z2355 u48 48)⟩,⟨⟨Z486,Z3380,Z486,Z486⟩,⟨(R u57 Z1223 57),Z4014,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1829,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z670 70),Z3596,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u32 Z1376 32),Z4106,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u71 Z2000 71),Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2820,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3868,Z905,Z905⟩,(R Z1529 u96 96),Z2257⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3123 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3956,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2374⟩,⟨⟨Z524,Z3436,Z524,Z524⟩,⟨(R u121 Z1261 121),Z4033,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,Z2553⟩,⟨⟨(R u71 Z717 71),Z3665,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1392 32),Z4126,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u57 Z2070 57),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2845,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3899,Z939,Z939⟩,Z1571,Z2280⟩,⟨⟨(R u65 Z412 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z3976,Z1105,Z1105⟩,Z1749,(R u112 Z2414 112)⟩,⟨⟨Z564,Z3498,Z564,Z564⟩,⟨Z1307,Z4053,Z1307,Z1307⟩,(R u6 Z1918 6),(R Z2589 u122 122)⟩,⟨⟨(R u112 Z778 112),Z3722,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨(R Z1424 u96 96),Z4153,(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R u121 Z2109 121),Z2713⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R u120 Z2907 120) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z3917,Z979,Z979⟩,(R u64 (R u32 Z1597 32) 64),Z2313⟩,⟨⟨Z454,Z3327,Z454,Z454⟩,⟨(R u71 Z1150 71),Z3994,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1794,(R u112 Z2468 112)⟩,⟨⟨Z610,Z3563,Z610,Z610⟩,⟨(R Z1347 u59 59),Z4074,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1958,Z2626⟩,⟨⟨(R u65 Z834 65),Z3780,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,(R Z2166 u122 122),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2790 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3837,Z884,Z884⟩,(R u32 Z1494 32),(R Z2217 u123 123)⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3942,Z1037,Z1037⟩,(R u65 Z1684 65),(R u112 Z2359 112)⟩,⟨⟨Z496,Z3386,Z496,Z496⟩,⟨(R u57 Z1231 57),Z4018,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1834,Z2511⟩,⟨⟨(R u70 Z677 70),Z3616,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u32 Z1380 32),Z4111,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2005,Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2830 u56 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3876,Z919,Z919⟩,Z1534,(R u112 Z2261 112)⟩,⟨⟨(R u1 Z373 1),(R u64 Z3173 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z3960,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2394⟩,⟨⟨Z533,Z3445,Z533,Z533⟩,⟨Z1274,Z4038,Z1274,Z1274⟩,Z1880,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3690,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1403,Z4131,Z1403,Z1403⟩,(R u57 Z2078 57),Z2689⟩⟩,⟨⟨⟨Z187,Z2850,Z187,Z187⟩,⟨Z948,Z3903,Z948,Z948⟩,Z1576,Z2291⟩,⟨⟨Z425,(R u64 Z3265 64),Z425,Z425⟩,⟨(R u7 Z1120 7),Z3980,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,Z2419⟩,⟨⟨Z574,Z3508,Z574,Z574⟩,⟨(R Z1318 u122 122),Z4058,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1924 6),Z2594⟩,⟨⟨(R u1 Z798 1),Z3737,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1436,Z4159,Z1436,Z1436⟩,Z2135,Z2723⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R u120 Z2911 120) u128 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z994,Z3921,Z994,Z994⟩,(R u64 (R u32 Z1607 32) 64),(R Z2326 u125 125)⟩,⟨⟨Z463,Z3335,Z463,Z463⟩,⟨(R u71 Z1156 71),Z3998,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1798,(R u112 Z2479 112)⟩,⟨⟨Z625,Z3569,Z625,Z625⟩,⟨Z1351,Z4079,Z1351,Z1351⟩,(R u7 Z1971 7),Z2633⟩,⟨⟨Z849,Z3786,Z849,Z849⟩,(R Z1476 u125 125),Z2170,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2794 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z3854,Z894,Z894⟩,Z1512,(R Z2222 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3106 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3946,Z1045,Z1045⟩,Z1695,Z2363⟩,⟨⟨Z506,Z3412,Z506,Z506⟩,⟨(R u121 Z1246 121),Z4023,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1842,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z691 7),Z3629,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1384,Z4116,Z1384,Z1384⟩,(R u120 Z2043 120),Z2677⟩⟩,⟨⟨⟨Z88,(R u120 Z2835 120),Z88,Z88⟩,⟨Z925,Z3881,Z925,Z925⟩,(R u32 Z1539 32),Z2265⟩,⟨⟨Z391,(R (R (R Z3206 u122 122) u125 125) u128 128),Z391,Z391⟩,⟨(R u70 Z1091 70),Z3966,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,Z2399⟩,⟨⟨(R Z551 u44 44),Z3469,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1292 u58 58),Z4043,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1892,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3710,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1410,Z4137,Z1410,Z1410⟩,(R u121 Z2093 121),Z2693⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2889 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3907,Z954,Z954⟩,(R Z1582 u96 96),Z2299⟩,⟨⟨Z434,Z3317,Z434,Z434⟩,⟨(R u7 Z1129 7),Z3984,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,Z2424⟩,⟨⟨Z579,Z3515,Z579,Z579⟩,⟨Z1322,Z4063,Z1322,Z1322⟩,(R u70 Z1941 70),Z2613⟩,⟨⟨(R u1 Z809 1),Z3749,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1450,Z4166,Z1450,Z1450⟩,(R Z2142 u58 58),Z2736⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2926 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z3927,Z1001,Z1001⟩,(R u1 Z1647 1),Z2334⟩,⟨⟨Z471,Z3351,Z471,Z471⟩,⟨(R u32 Z1174 32),Z4004,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1821 u44 44),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u6 Z638 6),Z3575,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1360,Z4084,Z1360,Z1360⟩,(R u7 Z1978 7),(R Z2645 u123 123)⟩,⟨⟨Z858,Z3792,Z858,Z858⟩,(R Z1480 u125 125),(R (R Z2191 u44 44) u59 59),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3862,Z898,Z898⟩,Z1517,Z2253⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3116 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3950,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1704,(R u112 Z2368 112)⟩,⟨⟨Z516,Z3425,Z516,Z516⟩,⟨(R u121 Z1255 121),Z4029,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1850,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z703 7),Z3653,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1388 32),Z4121,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u120 (R u112 Z2051 112) 120),Z2681⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2839 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3895,Z931,Z931⟩,Z1545,Z2269⟩,⟨⟨(R u65 Z405 65),Z3211,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z3970,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1744,(R u112 Z2410 112)⟩,⟨⟨Z556,Z3489,Z556,Z556⟩,⟨Z1297,Z4048,Z1297,Z1297⟩,(R Z1902 u69 69),Z2577⟩,⟨⟨(R u32 Z751 32),Z3716,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1417,Z4148,Z1417,Z1417⟩,(R u121 Z2102 121),Z2704⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2897 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z973,Z3911,Z973,Z973⟩,(R u32 Z1589 32),Z2303⟩,⟨⟨Z443,Z3321,Z443,Z443⟩,⟨(R u71 Z1142 71),Z3988,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,(R u112 Z2462 112)⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,⟨Z1339,Z4068,Z1339,Z1339⟩,(R u70 Z1949 70),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z826 65),Z3774,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1454,Z2156,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2942 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z3933,Z1013,Z1013⟩,Z1661,Z2339⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨(R u120 Z1202 120),Z4010,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1825 u44 44),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3589,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1372 u123 123),Z4089,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1993 71),Z2650⟩,⟨⟨Z868,Z3806,Z868,Z868⟩,(R u32 Z1484 32),(R Z2196 u59 59),(R u120 Z2781 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z3830,Z878,Z878⟩,Z1491,Z2209⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3938,Z1032,Z1032⟩,(R u65 Z1679 65),(R u112 Z2356 112)⟩,⟨⟨Z490,Z3382,Z490,Z490⟩,⟨(R u57 Z1225 57),Z4015,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1831,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z673 70),Z3613,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1377,Z4107,Z1377,Z1377⟩,(R u71 Z2002 71),Z2661⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2821,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3873,Z907,Z907⟩,(R Z1530 u96 96),Z2258⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3124 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3957,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1721,Z2380⟩,⟨⟨Z525,Z3437,Z525,Z525⟩,⟨Z1263,Z4034,Z1263,Z1263⟩,Z1869,Z2554⟩,⟨⟨(R u71 Z720 71),Z3666,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1393 32),Z4127,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2072 57),(R u120 Z2686 120)⟩⟩,⟨⟨⟨Z161,Z2846,Z161,Z161⟩,⟨Z942,Z3900,Z942,Z942⟩,Z1572,Z2285⟩,⟨⟨Z417,(R (R (R Z3259 u123 123) u125 125) u128 128),Z417,Z417⟩,⟨Z1110,Z3977,Z1110,Z1110⟩,Z1751,(R u112 Z2415 112)⟩,⟨⟨Z565,Z3500,Z565,Z565⟩,⟨Z1309,Z4054,Z1309,Z1309⟩,(R u6 Z1920 6),(R Z2591 u122 122)⟩,⟨⟨(R Z786 u96 96),Z3724,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R Z1426 u96 96),Z4155,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2112,Z2716⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2908 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,Z3918,Z982,Z982⟩,(R u32 Z1601 32),Z2317⟩,⟨⟨Z457,Z3328,Z457,Z457⟩,⟨(R u71 Z1152 71),Z3995,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1795,(R u112 Z2470 112)⟩,⟨⟨Z616,Z3564,Z616,Z616⟩,⟨(R Z1348 u59 59),Z4075,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1965 7),Z2627⟩,⟨⟨Z840,Z3782,Z840,Z840⟩,Z1465,(R Z2167 u122 122),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2791 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z3839,Z886,Z886⟩,(R u32 Z1496 32),(R Z2219 u123 123)⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3943,Z1039,Z1039⟩,(R u65 Z1685 65),Z2360⟩,⟨⟨Z500,Z3388,Z500,Z500⟩,⟨(R u57 Z1232 57),Z4020,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1836,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z679 70),Z3619,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u32 Z1381 32),Z4112,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2011,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2831 u56 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3877,Z921,Z921⟩,(R u32 Z1535 32),(R u112 Z2262 112)⟩,⟨⟨(R u1 Z377 1),(R Z3183 u58 58),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1079,Z3961,Z1079,Z1079⟩,Z1730,Z2395⟩,⟨⟨Z535,Z3446,Z535,Z535⟩,⟨Z1277,Z4039,Z1277,Z1277⟩,Z1883,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3696,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1404,Z4133,Z1404,Z1404⟩,(R u57 Z2080 57),(R u120 Z2690 120)⟩⟩,⟨⟨⟨Z188,Z2858,Z188,Z188⟩,⟨Z949,Z3904,Z949,Z949⟩,Z1578,Z2292⟩,⟨⟨Z427,(R u64 (R u32 Z3268 32) 64),Z427,Z427⟩,⟨(R u7 Z1122 7),Z3981,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,Z2420⟩,⟨⟨Z575,Z3509,Z575,Z575⟩,⟨(R Z1319 u122 122),Z4060,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1925 6),Z2598⟩,⟨⟨(R u1 Z800 1),Z3739,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1442,Z4160,Z1442,Z1442⟩,(R (R Z2138 u44 44) u58 58),Z2724⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2923 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z3922,Z998,Z998⟩,(R u32 Z1608 32),(R Z2327 u125 125)⟩,⟨⟨Z466,Z3337,Z466,Z466⟩,⟨Z1158,Z4001,Z1158,Z1158⟩,Z1799,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z627 u69 69),Z3570,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1353,Z4080,Z1353,Z1353⟩,(R u7 Z1974 7),(R Z2641 u123 123)⟩,⟨⟨Z850,Z3787,Z850,Z850⟩,(R Z1477 u125 125),Z2181,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2796,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z3858,Z895,Z895⟩,Z1513,(R u112 Z2250 112)⟩,⟨⟨Z315,(R u57 Z3110 57),Z315,Z315⟩,⟨Z1048,Z3947,Z1048,Z1048⟩,Z1696,Z2365⟩,⟨⟨Z507,Z3415,Z507,Z507⟩,⟨(R u121 Z1249 121),Z4025,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1847,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z695 7),Z3641,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1385,Z4117,Z1385,Z1385⟩,(R u120 (R u112 Z2045 112) 120),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2836 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3882,Z926,Z926⟩,(R u32 Z1540 32),(R u112 Z2266 112)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3967,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1741,Z2401⟩,⟨⟨(R Z552 u44 44),Z3470,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1293 u58 58),Z4045,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1895,Z2570⟩,⟨⟨Z735,Z3712,Z735,Z735⟩,⟨Z1411,Z4138,Z1411,Z1411⟩,(R u121 Z2096 121),Z2697⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2891 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z955,Z3908,Z955,Z955⟩,(R Z1583 u96 96),Z2300⟩,⟨⟨Z437,Z3318,Z437,Z437⟩,⟨(R u7 Z1130 7),Z3985,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2425⟩,⟨⟨Z580,Z3517,Z580,Z580⟩,⟨Z1330,Z4065,Z1330,Z1330⟩,(R u70 Z1944 70),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z811 1),Z3754,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1451,Z4167,Z1451,Z1451⟩,(R (R Z2143 u44 44) u58 58),Z2738⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2927 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z3928,Z1002,Z1002⟩,(R u1 Z1649 1),Z2335⟩,⟨⟨Z472,Z3352,Z472,Z472⟩,⟨(R Z1186 u56 56),Z4005,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1822,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u6 Z642 6),Z3577,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4085,Z1365,Z1365⟩,Z1979,(R Z2646 u123 123)⟩,⟨⟨Z860,Z3801,Z860,Z860⟩,Z1481,(R (R Z2193 u44 44) u59 59),(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2817,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3863,Z900,Z900⟩,Z1525,(R u112 Z2254 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3117 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),Z3951,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1705,(R u112 Z2369 112)⟩,⟨⟨Z519,Z3427,Z519,Z519⟩,⟨(R u121 Z1257 121),Z4030,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1851,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z704 7),Z3656,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4122,Z1389,Z1389⟩,(R u120 (R u112 Z2054 112) 120),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2840 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3896,Z933,Z933⟩,Z1546,Z2273⟩,⟨⟨(R u65 Z408 65),(R u64 Z3219 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z3973,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1745,(R u112 Z2411 112)⟩,⟨⟨Z557,Z3491,Z557,Z557⟩,⟨Z1300,Z4049,Z1300,Z1300⟩,(R Z1903 u69 69),Z2579⟩,⟨⟨(R Z761 u48 48),Z3718,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1421,Z4150,Z1421,Z1421⟩,(R u121 Z2104 121),Z2706⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2901 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z975,Z3912,Z975,Z975⟩,(R u32 Z1590 32),Z2307⟩,⟨⟨Z446,Z3322,Z446,Z446⟩,⟨(R u71 Z1144 71),Z3991,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,(R u112 Z2463 112)⟩,⟨⟨Z599,Z3531,Z599,Z599⟩,⟨(R Z1344 u59 59),Z4070,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1950 70),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z828 65),Z3775,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1455,Z2158,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z2943 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z3934,Z1019,Z1019⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨Z480,Z3375,Z480,Z480⟩,⟨(R Z1210 u96 96),Z4011,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1826,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3591,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),Z4102,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1994 71),Z2651⟩,⟨⟨Z872,Z3817,Z872,Z872⟩,(R u32 Z1485 32),Z2197,(R u120 Z2782 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z880,Z3833,Z880,Z880⟩,(R u32 Z1492 32),Z2211⟩,⟨⟨(R u71 Z308 71),Z3098,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3940,Z1034,Z1034⟩,(R u65 Z1681 65),(R u112 Z2357 112)⟩,⟨⟨Z493,Z3384,Z493,Z493⟩,⟨(R u57 Z1226 57),Z4016,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1832,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z674 70),Z3614,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1378,Z4108,Z1378,Z1378⟩,(R u71 Z2003 71),Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z3874,Z913,Z913⟩,(R Z1531 u96 96),Z2259⟩,⟨⟨Z368,Z3158,Z368,Z368⟩,⟨(R u6 Z1067 6),Z3958,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,Z2382⟩,⟨⟨Z526,Z3439,Z526,Z526⟩,⟨Z1269,Z4036,Z1269,Z1269⟩,(R Z1874 u5 5),Z2557⟩,⟨⟨(R u71 Z721 71),Z3682,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1394 32),Z4129,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2074 57),Z2687⟩⟩,⟨⟨⟨Z162,Z2847,Z162,Z162⟩,⟨Z945,Z3901,Z945,Z945⟩,Z1573,Z2287⟩,⟨⟨Z421,(R (R (R Z3260 u123 123) u125 125) u128 128),Z421,Z421⟩,⟨(R u7 Z1116 7),Z3978,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,(R u112 Z2416 112)⟩,⟨⟨Z569,Z3501,Z569,Z569⟩,⟨Z1312,Z4056,Z1312,Z1312⟩,(R u6 Z1921 6),(R Z2592 u122 122)⟩,⟨⟨Z792,Z3733,Z792,Z792⟩,⟨(R Z1427 u96 96),Z4156,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2117,Z2721⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R u120 Z2909 120) u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z3919,Z986,Z986⟩,(R u64 (R u32 Z1602 32) 64),(R Z2323 u125 125)⟩,⟨⟨Z459,Z3331,Z459,Z459⟩,⟨(R u71 Z1153 71),Z3996,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1796,(R u112 Z2472 112)⟩,⟨⟨Z619,Z3566,Z619,Z619⟩,⟨Z1349,Z4076,Z1349,Z1349⟩,(R u7 Z1967 7),Z2630⟩,⟨⟨Z845,Z3783,Z845,Z845⟩,Z1466,(R Z2168 u122 122),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2792 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z3840,Z889,Z889⟩,(R u32 Z1497 32),(R Z2220 u123 123)⟩,⟨⟨(R u71 Z312 71),(R (R Z3102 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3944,Z1041,Z1041⟩,Z1687,Z2361⟩,⟨⟨Z503,Z3390,Z503,Z503⟩,⟨(R u57 Z1234 57),Z4021,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1837,(R u121 Z2519 121)⟩,⟨⟨Z682,Z3620,Z682,Z682⟩,⟨(R u32 Z1382 32),Z4113,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R (R Z2035 u48 48) u56 56),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2833 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z922,Z3879,Z922,Z922⟩,(R u32 Z1537 32),Z2263⟩,⟨⟨(R u1 Z379 1),Z3204,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3962,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2396⟩,⟨⟨Z548,Z3462,Z548,Z548⟩,⟨Z1290,Z4041,Z1290,Z1290⟩,Z1886,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3707,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1405,Z4134,Z1405,Z1405⟩,(R u57 Z2081 57),(R u120 Z2691 120)⟩⟩,⟨⟨⟨Z189,(R u120 Z2886 120),Z189,Z189⟩,⟨Z950,Z3905,Z950,Z950⟩,Z1579,Z2294⟩,⟨⟨Z431,(R u64 (R u32 Z3271 32) 64),Z431,Z431⟩,⟨(R u7 Z1126 7),Z3982,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,Z2421⟩,⟨⟨Z577,Z3512,Z577,Z577⟩,⟨(R Z1320 u122 122),Z4061,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),Z2601⟩,⟨⟨(R u1 Z804 1),Z3741,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1445,Z4161,Z1445,Z1445⟩,(R (R Z2140 u44 44) u58 58),Z2725⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2924 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z3925,Z999,Z999⟩,Z1640,(R Z2328 u125 125)⟩,⟨⟨Z468,Z3339,Z468,Z468⟩,⟨Z1163,Z4002,Z1163,Z1163⟩,Z1803,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z628 u69 69),Z3572,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1354,Z4081,Z1354,Z1354⟩,(R u7 Z1976 7),(R Z2642 u123 123)⟩,⟨⟨Z854,Z3789,Z854,Z854⟩,(R Z1478 u125 125),Z2183,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2797,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3859,Z896,Z896⟩,Z1514,Z2251⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3111 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3948,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1698,(R u112 Z2366 112)⟩,⟨⟨Z510,Z3417,Z510,Z510⟩,⟨(R u121 Z1251 121),Z4026,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1848,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z697 7),Z3645,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u32 Z1386 32),Z4118,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u112 Z2048 112),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2837 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3883,Z928,Z928⟩,(R u32 Z1541 32),(R u112 Z2267 112)⟩,⟨⟨(R u65 Z399 65),(R (R Z3209 u122 122) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3968,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,(R Z2404 u48 48)⟩,⟨⟨(R Z553 u44 44),Z3471,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1295 u58 58),Z4046,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),Z2571⟩,⟨⟨Z739,Z3713,Z739,Z739⟩,⟨Z1415,Z4139,Z1415,Z1415⟩,(R u121 Z2098 121),Z2700⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2892 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z961,Z3909,Z961,Z961⟩,(R Z1584 u96 96),Z2301⟩,⟨⟨Z440,Z3319,Z440,Z440⟩,⟨Z1132,Z3986,Z1132,Z1132⟩,Z1778,Z2427⟩,⟨⟨Z583,Z3519,Z583,Z583⟩,⟨Z1334,Z4066,Z1334,Z1334⟩,(R u70 Z1946 70),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3756,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1452,Z2147,Z2742⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2928 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z3929,Z1003,Z1003⟩,(R u1 Z1655 1),Z2336⟩,⟨⟨Z473,Z3353,Z473,Z473⟩,⟨(R u120 Z1193 120),Z4006,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1823 u44 44),Z2488⟩,⟨⟨(R u6 Z651 6),Z3578,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1370 u123 123),Z4087,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1988 71),Z2647⟩,⟨⟨Z863,Z3803,Z863,Z863⟩,(R u32 Z1482 32),(R (R Z2194 u44 44) u59 59),(R Z2779 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2818,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3864,Z902,Z902⟩,Z1526,(R u112 Z2255 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3118 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3952,Z1057,Z1057⟩,Z1707,(R u112 Z2371 112)⟩,⟨⟨Z521,Z3432,Z521,Z521⟩,⟨(R u121 Z1258 121),Z4031,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1852,Z2537⟩,⟨⟨Z709,Z3658,Z709,Z709⟩,⟨Z1390,Z4123,Z1390,Z1390⟩,Z2064,Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2841 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3897,Z935,Z935⟩,Z1547,Z2276⟩,⟨⟨(R u65 Z409 65),(R Z3237 u59 59),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),Z3974,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,(R u112 Z2412 112)⟩,⟨⟨Z559,Z3493,Z559,Z559⟩,⟨Z1301,Z4051,Z1301,Z1301⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨(R u112 Z769 112),Z3719,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R Z1422 u96 96),Z4151,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R u121 Z2106 121),Z2707⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2904 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z976,Z3915,Z976,Z976⟩,(R u64 (R u32 Z1591 32) 64),Z2309⟩,⟨⟨Z450,Z3323,Z450,Z450⟩,⟨(R u71 Z1146 71),Z3992,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1786,(R u112 Z2465 112)⟩,⟨⟨(R Z601 u5 5),Z3539,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1345 u59 59),Z4071,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1951 70),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3776,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1456,(R Z2164 u122 122),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2944 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3935,Z1022,Z1022⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨Z481,Z3376,Z481,Z481⟩,⟨Z1216,Z4012,Z1216,Z1216⟩,Z1827,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3593,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1374 u123 123),Z4103,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1997 71),Z2655⟩,⟨⟨Z873,Z3823,Z873,Z873⟩,Z1487,Z2198,(R u120 Z2783 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2788,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3835,Z882,Z882⟩,(R u32 Z1493 32),Z2214⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3941,Z1035,Z1035⟩,(R u65 Z1682 65),(R u112 Z2358 112)⟩,⟨⟨Z495,Z3385,Z495,Z495⟩,⟨(R u57 Z1229 57),Z4017,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1833,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3615,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1379,Z4110,Z1379,Z1379⟩,(R u71 Z2004 71),Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2824,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z3875,Z916,Z916⟩,(R Z1533 u96 96),(R u112 Z2260 112)⟩,⟨⟨(R u1 Z370 1),(R u64 Z3172 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3959,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2393⟩,⟨⟨Z527,Z3443,Z527,Z527⟩,⟨Z1271,Z4037,Z1271,Z1271⟩,(R Z1875 u5 5),Z2560⟩,⟨⟨(R u71 Z723 71),Z3689,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1395,Z4130,Z1395,Z1395⟩,(R u57 Z2076 57),Z2688⟩⟩,⟨⟨⟨Z163,Z2849,Z163,Z163⟩,⟨Z947,Z3902,Z947,Z947⟩,Z1575,Z2289⟩,⟨⟨Z424,(R (R Z3262 u123 123) u128 128),Z424,Z424⟩,⟨(R u7 Z1118 7),Z3979,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,(R u112 Z2418 112)⟩,⟨⟨Z570,Z3503,Z570,Z570⟩,⟨(R Z1317 u122 122),Z4057,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1923 6),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3735,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1428,Z4157,Z1428,Z1428⟩,Z2126,Z2722⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R u120 Z2910 120) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z988,Z3920,Z988,Z988⟩,(R u64 (R u32 Z1603 32) 64),(R Z2325 u125 125)⟩,⟨⟨Z460,Z3333,Z460,Z460⟩,⟨(R u71 Z1155 71),Z3997,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1797,(R u112 Z2474 112)⟩,⟨⟨Z622,Z3568,Z622,Z622⟩,⟨Z1350,Z4078,Z1350,Z1350⟩,(R u7 Z1968 7),Z2632⟩,⟨⟨Z847,Z3784,Z847,Z847⟩,Z1468,(R Z2169 u122 122),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2793 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3841,Z892,Z892⟩,Z1500,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z313 71),(R (R Z3104 u122 122) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3945,Z1043,Z1043⟩,Z1693,Z2362⟩,⟨⟨Z504,Z3408,Z504,Z504⟩,⟨(R u57 Z1235 57),Z4022,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1839,(R u121 Z2522 121)⟩,⟨⟨Z686,Z3627,Z686,Z686⟩,⟨Z1383,Z4114,Z1383,Z1383⟩,Z2038,Z2676⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2834 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3880,Z924,Z924⟩,(R u32 Z1538 32),Z2264⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z3965,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2398⟩,⟨⟨(R Z550 u44 44),Z3467,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1291 u58 58),Z4042,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3708,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1409,Z4135,Z1409,Z1409⟩,(R u57 Z2083 57),(R u120 Z2692 120)⟩⟩,⟨⟨⟨Z190,(R u120 Z2888 120),Z190,Z190⟩,⟨Z951,Z3906,Z951,Z951⟩,(R Z1581 u96 96),Z2297⟩,⟨⟨Z433,(R u64 (R u32 Z3277 32) 64),Z433,Z433⟩,⟨(R u7 Z1127 7),Z3983,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,Z2422⟩,⟨⟨Z578,Z3514,Z578,Z578⟩,⟨(R Z1321 u122 122),Z4062,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),Z2604⟩,⟨⟨(R u1 Z806 1),Z3746,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1448,Z4165,Z1448,Z1448⟩,(R (R Z2141 u44 44) u58 58),Z2726⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2925 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3926,Z1000,Z1000⟩,(R u1 Z1644 1),Z2329⟩,⟨⟨Z469,Z3341,Z469,Z469⟩,⟨(R u32 Z1168 32),Z4003,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1820 u44 44),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z633,Z3574,Z633,Z633⟩,⟨Z1359,Z4083,Z1359,Z1359⟩,(R u7 Z1977 7),(R Z2644 u123 123)⟩,⟨⟨Z856,Z3791,Z856,Z856⟩,(R Z1479 u125 125),Z2185,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2804,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3861,Z897,Z897⟩,Z1516,Z2252⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3112 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3949,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1701,(R u112 Z2367 112)⟩,⟨⟨Z512,Z3424,Z512,Z512⟩,⟨(R u121 Z1252 121),Z4027,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1849,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z701 7),Z3652,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1387 32),Z4120,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u120 Z2049 120),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2838 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3885,Z929,Z929⟩,(R u32 Z1544 32),(R u112 Z2268 112)⟩,⟨⟨(R u65 Z403 65),(R (R Z3210 u122 122) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1097 70),Z3969,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1743,(R u112 Z2409 112)⟩,⟨⟨Z554,Z3488,Z554,Z554⟩,⟨Z1296,Z4047,Z1296,Z1296⟩,(R Z1901 u69 69),Z2573⟩,⟨⟨(R u32 Z745 32),Z3715,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1416,Z4147,Z1416,Z1416⟩,(R u121 Z2100 121),Z2703⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2895 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,Z3910,Z972,Z972⟩,(R Z1585 u96 96),Z2302⟩,⟨⟨Z442,Z3320,Z442,Z442⟩,⟨(R u71 Z1139 71),Z3987,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1780,Z2434⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,⟨Z1336,Z4067,Z1336,Z1336⟩,(R u70 Z1947 70),Z2617⟩,⟨⟨(R u65 Z824 65),Z3763,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1453,Z2154,Z2745⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3930,Z1004,Z1004⟩,(R u1 Z1659 1),Z2337⟩,⟨⟨Z474,Z3372,Z474,Z474⟩,⟨(R u120 Z1196 120),Z4009,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1824 u44 44),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3579,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1371 u123 123),Z4088,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1991 71),Z2649⟩,⟨⟨Z866,Z3805,Z866,Z866⟩,(R u32 Z1483 32),(R (R Z2195 u44 44) u59 59),(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2819,Z35,Z35⟩,⟨Z903,Z3866,Z903,Z903⟩,(R Z1528 u96 96),(R u112 Z2256 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3122 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3955,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1710,Z2372⟩,⟨⟨Z522,Z3433,Z522,Z522⟩,⟨(R u121 Z1260 121),Z4032,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1860,Z2541⟩,⟨⟨(R u71 Z714 71),Z3663,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1391,Z4125,Z1391,Z1391⟩,(R u57 Z2067 57),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2843,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3898,Z937,Z937⟩,Z1550,Z2278⟩,⟨⟨(R u65 Z411 65),Z3257,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z3975,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1748,(R u112 Z2413 112)⟩,⟨⟨Z562,Z3495,Z562,Z562⟩,⟨Z1306,Z4052,Z1306,Z1306⟩,(R u6 Z1915 6),(R Z2588 u122 122)⟩,⟨⟨(R u112 Z772 112),Z3721,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨(R Z1423 u96 96),Z4152,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R u121 Z2107 121),Z2710⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R u120 Z2906 120) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z977,Z3916,Z977,Z977⟩,(R u32 Z1595 32),Z2311⟩,⟨⟨Z451,Z3324,Z451,Z451⟩,⟨(R u71 Z1148 71),Z3993,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1789,(R u112 Z2466 112)⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1346 u59 59),Z4072,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1952,Z2623⟩,⟨⟨(R u65 Z832 65),Z3778,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1457,Z2165,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3936,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1675 65),(R Z2353 u48 48)⟩,⟨⟨Z484,Z3378,Z484,Z484⟩,⟨(R u57 Z1220 57),Z4013,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1828,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z668 70),Z3595,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4104,Z1375,Z1375⟩,(R u71 Z1999 71),Z2656⟩,⟨⟨Z875,Z3824,Z875,Z875⟩,Z1488,Z2201,Z2784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
