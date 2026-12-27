import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (lf 4094009387) (lf 129206375243971) (lf 15772442819)) (node (node (lf 954862087519273109) (lf 3506553) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550824099) (lf 5839151123) (lf 59930565189709)) (node (node (lf 6241624093) (lf 125358553464916) (lf 6241624093) (lf 6241624093)) (lf 102816351084699) (lf 52232909905947) (lf 16712130775)) (node (lf 55528357437477) (lf 103366442483872) (lf 69825498701903) (lf 3178765))) (node (node (node (lf 13691617436) (lf 3539285) (lf 13691617436) (lf 13691617436)) (lf 15906349229) (lf 7315628109) (lf 128108474425541)) (node (node (lf 117658348609682) (lf 92369177608216) (lf 117658348609682) (lf 117658348609682)) (lf 846777897163571364) (lf 46734814781461) (lf 16980484325)) (node (node (lf 6375612447) (lf 1785946) (lf 6375612447) (lf 6375612447)) (lf 12685107381) (lf 999919527894007962) (lf 136905708208312)) (node (lf 810742502202319010) (lf 15235375299) (lf 123710025162911) (lf 3211543))) (node (node (node (lf 5570256915) (lf 3408225) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 7449747535) (lf 66527500738601)) (node (node (lf 6789122479188201341064) (lf 117659019165736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639513) (lf 1540282755446358086) (lf 17114718383)) (node (node (lf 14966841503) (lf 1917034) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 68725718556749) (lf 1720445434923434078)) (node (lf 89464347826477860678565896) (lf 116561924366530) (lf 1843297) (lf 3227941))) (node (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (lf 11879686313) (lf 8781650092566125297862) (lf 13355938164705535475754)) (node (node (lf 120409073885339) (lf 128654940913716) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 119311441764505) (lf 1071986469257216176)) (node (lf 6644080675) (lf 1144019321196232862) (lf 139103322218701) (lf 70926889590881)) (node (lf 96218878664867) (lf 7047012361) (lf 123709622460577) (lf 3506485)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 129207314800843) (lf 59930430972003)) (node (node (lf 47830836387863) (lf 3375485) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834789) (lf 14430150867) (lf 68726792429645)) (node (node (lf 14832345243) (lf 138552693194836) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 12765561280206010400794) (lf 206716776947816)) (node (lf 10773348923201055662114) (lf 5570601027) (lf 52232909938719) (lf 3293453))) (node (node (node (lf 1433759) (lf 3490135) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 15906480331) (lf 125909316706469)) (node (node (lf 10330428896601853558792) (lf 117657945423896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 846777897163456660) (lf 1531274456545656852) (lf 16980484269)) (node (node (lf 4228112407) (lf 139652607492186) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 68725987057755) (lf 68726792364093)) (node (lf 1026919682631073957) (lf 6778560579) (lf 140202699612375) (lf 3490073))) (node (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 7449731143) (lf 15638241449)) (node (node (lf 7969822190145161576584) (lf 1376296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 122610110881991) (lf 16040960233)) (node (node (lf 1297054836638056472) (lf 136355146301546) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 8523341883) (lf 123709890978005) (lf 140204310388959)) (node (lf 128105521160329) (lf 125358554316997) (lf 12987084341976450695248) (lf 3244331))) (node (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 1513262256791076940) (lf 130307900334251)) (node (node (lf 120409073868947) (lf 116560715481146) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051498) (lf 136904298930389) (lf 811091)) (node (lf 11476967587) (lf 12819308721) (lf 9298167940976811344076) (lf 3219847)) (node (lf 129204227498147) (lf 1477237857751449608) (lf 1013431976714698912) (lf 3424567)))) (node (node (node (node (lf 145138219417609) (lf 3342673) (lf 145138219417609) (lf 145138219417609)) (lf 11611234469) (lf 1679437) (lf 55531981545509)) (node (node (lf 5838725143) (lf 3506557) (lf 5838725143) (lf 5838725143)) (lf 11363464596172608782356) (lf 14698602707) (lf 16980484331)) (node (node (lf 12684861589) (lf 125358687682646) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 122610379350171) (lf 1693423836756508728)) (node (lf 125905424130211) (lf 5570650179) (lf 69825364418591) (lf 3244303))) (node (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 14832738501) (lf 130307497435301)) (node (node (lf 119307280507029) (lf 1245208) (lf 119307280507029) (lf 119307280507029)) (lf 1396149973103820822) (lf 119311307415701) (lf 1957999)) (node (node (lf 10805829783) (lf 136354475212896) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 51133398294557) (lf 1711436585126035516)) (node (lf 1324083581899038754) (lf 6778626117) (lf 140202699579599) (lf 3244315))) (node (node (node (lf 14161240211) (lf 3506533) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 14966989007) (lf 1925227)) (node (node (lf 50031738740763) (lf 139649252048936) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 9076798002144061571270) (lf 16040927409)) (node (node (lf 10805829785) (lf 139654620758136) (lf 10805829785) (lf 10805829785)) (lf 8523341855) (lf 121510733455565) (lf 140204243271902)) (node (lf 8560118009301034123400) (lf 1468220762757849154) (lf 12987084341976316379168) (lf 3178801))) (node (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 123159329751244) (lf 129207851638955)) (node (node (lf 2214830107) (lf 1523770) (lf 2214830107) (lf 2214830107)) (lf 105016045559979) (lf 1117015867454570708) (lf 2023651)) (node (lf 15235080355) (lf 12685090977) (lf 9298154428528259072156) (lf 3350935)) (node (lf 129205167055019) (lf 58829979639883) (lf 7181475939) (lf 3359035)))) (node (node (node (node (lf 147339658756124) (lf 3391829) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 5436448837) (lf 13134568226422340206660)) (node (node (lf 118208171548823) (lf 3408255) (lf 118208171548823) (lf 118208171548823)) (lf 99517816152213) (lf 14698569875) (lf 130307900350669)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 999920078253867210) (lf 136905775325369)) (node (lf 99517413531813) (lf 15235326147) (lf 140202833862875) (lf 3178773))) (node (node (node (lf 5570207763) (lf 3244383) (lf 5570207763) (lf 5570207763)) (lf 91277957943850287122169894) (lf 1695823) (lf 1062975421309026468)) (node (node (lf 88520954912905) (lf 139648178307096) (lf 88520954912905) (lf 88520954912905)) (lf 3825639449) (lf 972894631594852500) (lf 17114718443)) (node (node (lf 12819095707) (lf 128658162139236) (lf 12819095707) (lf 12819095707)) (lf 16980091053) (lf 68725987057749) (lf 16980345020)) (node (lf 11678310562) (lf 117111747289283) (lf 9371954918371161194654) (lf 3277089))) (node (node (node (lf 46730922074131) (lf 3441003) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 16040714443) (lf 59930565173291)) (node (node (lf 102815008792731) (lf 119858847760436) (lf 102815008792731) (lf 102815008792731)) (lf 16711622825) (lf 9076798002144061472918) (lf 15906513073)) (node (lf 15100813469) (lf 17114325167) (lf 139103053766813) (lf 1148553160883421374)) (node (lf 58827831894059) (lf 14362984647) (lf 123710025113761) (lf 3375413))) (node (node (node (lf 117110136348821) (lf 3408249) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 5704933443) (lf 1062978719843958954)) (node (node (lf 2214830101) (lf 139650460008506) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 1117015867454554264) (lf 1859763)) (node (lf 29139809902627) (lf 104466222612656) (lf 69825498701915) (lf 3514795)) (node (lf 1053944579064430763) (lf 113813212455107) (lf 7181459491) (lf 3350935))))) (node (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (lf 7315234859) (lf 129207314784459) (lf 15772442787)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 6107586627) (lf 59930565189677)) (node (node (lf 10805813403) (lf 1736788) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 12765570287955625001034) (lf 17114783959)) (node (lf 55528894308389) (lf 1597507) (lf 69825498701855) (lf 3195149))) (node (node (node (lf 385055) (lf 3359063) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 14027432139) (lf 128108474425509)) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 1531274456545771588) (lf 15906676941)) (node (node (lf 2080595991) (lf 128657491050586) (lf 2080595991) (lf 2080595991)) (lf 12685107373) (lf 1810525) (lf 1121531562716496056)) (node (lf 1026915284316102818) (lf 8338874188302428700867) (lf 140202833862863) (lf 3227927))) (node (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 5302214727) (lf 7047258153)) (node (node (lf 7969714099905612644488) (lf 119858042454056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 1540282755446358038) (lf 140203773485263)) (node (node (lf 8191210140627843104918) (lf 2031736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 68725718556701) (lf 1720445434923434046)) (node (lf 128105521160359) (lf 125358017388738) (lf 53332690051153) (lf 3211559))) (node (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 11879686313) (lf 1712209) (lf 13355929156955920744490)) (node (node (lf 102815008776339) (lf 136351522422836) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399003) (lf 136904298930391) (lf 130857723101360)) (node (lf 6644129827) (lf 12819341497) (lf 139103322218653) (lf 3162371)) (node (lf 102816082665643) (lf 5436383241) (lf 1013431976714764496) (lf 3522869)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (lf 7315365933) (lf 129207314768067) (lf 57731139264549)) (node (node (lf 5838675991) (lf 3391869) (lf 5838675991) (lf 5838675991)) (lf 29140480991253) (lf 14698586323) (lf 68726792429613)) (node (node (lf 10805813397) (lf 139652204838996) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 12765570287405265141786) (lf 1693423836756508728)) (node (lf 10773348927599370608674) (lf 6644342851) (lf 69825364451407) (lf 3326221))) (node (node (node (lf 1695903) (lf 3539287) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 14027432133) (lf 130307766132933)) (node (node (lf 10330428900450345598984) (lf 119856968712216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4228325399) (lf 117112149942421) (lf 139104127590605)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 53332555816989) (lf 1711438235534458972)) (node (lf 25841275035683) (lf 46734412128323) (lf 122610245099679) (lf 3522841))) (node (node (node (lf 12013723795) (lf 3391845) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 7449862223) (lf 136904835899561)) (node (node (lf 7969822190145161560200) (lf 128654135607336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622761) (lf 135804653084887) (lf 16040960209)) (node (node (lf 1297089471455674396) (lf 138554169589866) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 69823216705583) (lf 123709890977997) (lf 140204310388927)) (node (lf 6789194545579406164104) (lf 1630279) (lf 12987084341976450695200) (lf 3309867))) (node (node (node (lf 117108257235091) (lf 3391859) (lf 117108257235091) (lf 117108257235091)) (lf 434227) (lf 14027448525) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 117660227125306) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051482) (lf 123709622493337) (lf 811059)) (node (lf 15235063971) (lf 12819308705) (lf 8265136760400524181660) (lf 3227907)) (node (lf 129205167038635) (lf 1477237857751433224) (lf 1013431976446263456) (lf 3473719)))) (node (node (node (node (lf 1245321) (lf 3162451) (lf 1245321) (lf 1245321)) (lf 12684992683) (lf 5436448843) (lf 59930430971973)) (node (node (lf 10256777031044749778962) (lf 3539325) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11363446580124630417428) (lf 14430134467) (lf 15906726093)) (node (node (lf 14832345237) (lf 1753174) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 121510733373595) (lf 1693423836756508728)) (node (lf 99517413499043) (lf 6644392003) (lf 105784551419033653416149022) (lf 3260687))) (node (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 15906480325) (lf 1062977070778040516)) (node (node (lf 101715631349911) (lf 128653061865496) (lf 101715631349911) (lf 101715631349911)) (lf 1396146674166186006) (lf 121510330671253) (lf 69826438324303)) (node (node (lf 12819112095) (lf 138553498501216) (lf 12819112095) (lf 12819112095)) (lf 12685058221) (lf 68725718605901) (lf 139104127525053)) (node (lf 96218610196643) (lf 6778691653) (lf 140202699579551) (lf 3277083))) (node (node (node (lf 7748434236364146507923) (lf 3539301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941189365801) (lf 16040730831) (lf 61030211084363)) (node (node (lf 50031738707987) (lf 102266661453876) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 8191327264458147414166) (lf 16040730801)) (node (node (lf 15100813471) (lf 139654889193596) (lf 15100813471) (lf 15100813471)) (lf 12819325103) (lf 139103053766869) (lf 140204243271870)) (node (lf 8560118009301034107016) (lf 118211393151171) (lf 123710025212113) (lf 3211569))) (node (node (node (lf 99516339658901) (lf 3539315) (lf 99516339658901) (lf 99516339658901)) (lf 483379) (lf 1728595) (lf 1071986469458690250)) (node (node (lf 1946378261) (lf 128655343566906) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 1008925627905638552) (lf 2023635)) (node (lf 15235113123) (lf 12685025441) (lf 9298167940976408625308) (lf 3416479)) (node (lf 129205167022243) (lf 58829979607107) (lf 6778806339) (lf 3391803)))) (node (node (node (node (lf 1417373) (lf 3424597) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 7315529805) (lf 13134568226422340206628)) (node (node (lf 86871620378770) (lf 3441023) (lf 86871620378770) (lf 86871620378770)) (lf 103916265447589) (lf 1744981) (lf 130307900350637)) (node (node (lf 2214846491) (lf 139652339056726) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 999920078253867162) (lf 136904835801273)) (node (lf 125905692598437) (lf 13624729795) (lf 123710025195679) (lf 3195157))) (node (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 101715631349909) (lf 98967321215016) (lf 101715631349909) (lf 101715631349909)) (lf 8120639541) (lf 990909030104334484) (lf 16040943823)) (node (node (lf 14966579355) (lf 136354743648356) (lf 14966579355) (lf 14966579355)) (lf 16980091037) (lf 53332555767837) (lf 139104060407996)) (node (lf 1384489) (lf 125907840311491) (lf 9371954918371161129118) (lf 3391779))) (node (node (node (lf 46732801122323) (lf 3309933) (lf 46732801122323) (lf 46732801122323)) (lf 11879702697) (lf 14966972615) (lf 61030076801099)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (lf 16711622809) (lf 9076798001593970114710) (lf 15638077617)) (node (lf 15100813465) (lf 17114325151) (lf 123709890928845) (lf 70927023841401)) (node (lf 58827831861283) (lf 5436399685) (lf 123709890961617) (lf 3391797))) (node (node (node (lf 810733705035423890) (lf 3424633) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550840499) (lf 5704933395) (lf 1071985919098699946)) (node (node (lf 4093911069) (lf 117661971955796) (lf 4093911069) (lf 4093911069)) (lf 105015911276715) (lf 1794139) (lf 1728691)) (node (lf 55528088969251) (lf 104466222612640) (lf 53332690034719) (lf 3547567)) (node (lf 1053944579064422562) (lf 120410416455883) (lf 15772459235) (lf 3547567))))) (node (node (node (node (node (lf 141841429446674) (lf 3457353) (lf 141841429446674) (lf 141841429446674)) (lf 4094042157) (lf 120410416439491) (lf 1053967672365564066)) (node (node (lf 1677910035) (lf 3187075) (lf 1677910035) (lf 1677910035)) (lf 837768498751226002) (lf 6107586579) (lf 68726792478797)) (node (node (lf 10537361557) (lf 128657088397396) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 12765570287955625000986) (lf 139654621749462)) (node (lf 55528894341157) (lf 4765294659) (lf 52232909938767) (lf 3244301))) (node (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (lf 1433647) (lf 13758980293) (lf 130307497681093)) (node (node (lf 18143619768341) (lf 102264782405656) (lf 18143619768341) (lf 18143619768341)) (lf 828761849185206420) (lf 1531274456545771540) (lf 15906676909)) (node (node (lf 4228112411) (lf 136354072559706) (lf 4228112411) (lf 4228112411)) (lf 12685107357) (lf 53332555817045) (lf 136904768684216)) (node (lf 1026919682362613922) (lf 1613893) (lf 140202833862815) (lf 3408153))) (node (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 7449731147) (lf 8121032745)) (node (node (lf 7969822190145161576596) (lf 123156577386536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 1540278906820018198) (lf 140203773485231)) (node (node (lf 1318945) (lf 2064508) (lf 1318945) (lf 1318945)) (lf 4228341807) (lf 105180088500219139439820828) (lf 1720445434923302974)) (node (lf 128105521160357) (lf 125358554259650) (lf 53332690051105) (lf 3457321))) (node (node (node (lf 10182836931263069331474) (lf 3309935) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1450157) (lf 6510223439) (lf 131407546245323)) (node (node (lf 120407194820755) (lf 138550545711156) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487963) (lf 123709622509721) (lf 130857454665904)) (node (lf 87650737709102135901454371) (lf 12819341489) (lf 139103053717709) (lf 3187075)) (node (lf 129204361732267) (lf 1477237857751449668) (lf 8302034753247350751392) (lf 3359031)))) (node (node (node (node (lf 13020446866) (lf 3178833) (lf 13020446866) (lf 13020446866)) (lf 90673421238059478307651620) (lf 981897982156300482) (lf 59930162520133)) (node (node (lf 2080563219) (lf 3416479) (lf 2080563219) (lf 2080563219)) (lf 33538661720085) (lf 14295916739) (lf 13429720636300764741676)) (node (node (lf 12684894365) (lf 119861129461846) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 122610379350227) (lf 206716776947768)) (node (lf 95119098552483) (lf 5033746499) (lf 69825364451359) (lf 3162383))) (node (node (node (lf 1695919) (lf 3359067) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 14832771277) (lf 130307766132901)) (node (node (lf 10330428900450345582600) (lf 123155503644696) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4228276247) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 6375858207) (lf 1835104) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 51133398294605) (lf 1711438235534458940)) (node (lf 2751782947) (lf 55531042021443) (lf 140202699612367) (lf 3162395))) (node (node (node (lf 14161207443) (lf 3424613) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 14027448523) (lf 16712016041)) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (lf 12416622745) (lf 122610110881943) (lf 16040960177)) (node (node (lf 10805829789) (lf 139653681234026) (lf 10805829789) (lf 10805829789)) (lf 69823216705567) (lf 139103322218715) (lf 140204310257855)) (node (lf 8560118009301034123428) (lf 5839052867) (lf 106390194929471084095471648) (lf 3522861))) (node (node (node (lf 99516339626131) (lf 3424627) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 15101206735) (lf 131407411962027)) (node (node (lf 981871590655615122) (lf 123157785346106) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 136903762026649) (lf 679987)) (node (lf 11476983971) (lf 12819243169) (lf 9298167940976811344028) (lf 3260675)) (node (lf 102816082649251) (lf 1663051) (lf 1013430876934635680) (lf 3506487)))) (node (node (node (node (lf 1376393) (lf 3277139) (lf 1376393) (lf 1376393)) (lf 15906218155) (lf 5167996997) (lf 59930430971941)) (node (node (lf 87421443301523) (lf 3359103) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 14430134419) (lf 15906726061)) (node (node (lf 14832607389) (lf 128657222615126) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 122610245001371) (lf 136905775456473)) (node (lf 125905692565667) (lf 13356277955) (lf 123710025195735) (lf 3293455))) (node (node (node (lf 1812111379) (lf 3277149) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 15906611405) (lf 1062977070778040484)) (node (node (lf 119307817394327) (lf 136349643374616) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 990910679573217476) (lf 69826438324271)) (node (node (lf 14966595743) (lf 139653010145376) (lf 14966595743) (lf 14966595743)) (lf 12685058205) (lf 68725718605853) (lf 16980476124)) (node (lf 11275657378) (lf 55531042086981) (lf 9371954918371161194702) (lf 3178785))) (node (node (node (lf 1220629) (lf 3359083) (lf 1220629) (lf 1220629)) (lf 167129056133164) (lf 13893198023) (lf 61030211084331)) (node (node (lf 10404224882845128286226) (lf 116560312827956) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 9076798002144061571222) (lf 15906709713)) (node (lf 10805813401) (lf 12819325087) (lf 121510733455517) (lf 140204243140798)) (node (lf 1400875) (lf 13826056386) (lf 123710025179345) (lf 3244337))) (node (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (lf 417827) (lf 5839167571) (lf 1071986469458690218)) (node (node (lf 4093878299) (lf 136351925076026) (lf 4093878299) (lf 4093878299)) (lf 103916399648939) (lf 1117012018962530456) (lf 2023603)) (node (lf 8338730055520019054755) (lf 12416589985) (lf 1826911) (lf 3449251)) (node (lf 837765199746654370) (lf 12175256455500821782594) (lf 6778806307) (lf 3440955)))) (node (node (node (node (lf 1679517) (lf 3473749) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 6241755205) (lf 13134550210374361710628)) (node (node (lf 117657945956498) (lf 3506559) (lf 117657945956498) (lf 117657945956498)) (lf 103916265447573) (lf 51132995625029) (lf 139104127639757)) (node (node (lf 2214846487) (lf 123159932829786) (lf 2214846487) (lf 2214846487)) (lf 11658617006051033448476) (lf 999920078253801626) (lf 136905708339416)) (node (lf 125906229469349) (lf 15235342531) (lf 123710025162959) (lf 3227925))) (node (node (node (lf 3422740499) (lf 3342687) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 5436465223) (lf 1908841)) (node (node (lf 119307817394325) (lf 102265856147496) (lf 119307817394325) (lf 119307817394325)) (lf 3825541145) (lf 990910679573102740) (lf 16040943791)) (node (node (lf 12819095703) (lf 138553766936676) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 68725987057741) (lf 139104060407996)) (node (lf 89464347826477860678582308) (lf 125908377182403) (lf 9371954918370892693662) (lf 3522851))) (node (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 16040714439) (lf 61030076801067)) (node (node (lf 102814874558611) (lf 125356405981236) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 123709622509781) (lf 130857723298000)) (node (lf 1008894837821505688) (lf 140200551866543) (lf 139103322218709) (lf 70927023841377)) (node (lf 10994520702001000833058) (lf 4765294601) (lf 123709890961569) (lf 3424565))) (node (node (node (lf 954848893111279762) (lf 3449251) (lf 954848893111279762) (lf 954848893111279762)) (lf 12148170915) (lf 6107619411) (lf 1941613)) (node (node (lf 4093878293) (lf 119860995244116) (lf 4093878293) (lf 4093878293)) (lf 105015911276699) (lf 51133398278171) (lf 135255098540210)) (node (lf 55528894275619) (lf 104466222547104) (lf 69825498701911) (lf 3383707)) (node (lf 1417261) (lf 129206509478091) (lf 15369789635) (lf 3178821))))) (node (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 129206509461699) (lf 1876069)) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 102157552558725185994768402) (lf 68726792478765)) (node (node (lf 12684861595) (lf 136353669906516) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 12765570287955624935450) (lf 2039929)) (node (lf 10773132750418941878306) (lf 5033730115) (lf 69825364451415) (lf 3260685))) (node (node (node (lf 148439304618014) (lf 3424599) (lf 148439304618014) (lf 148439304618014)) (lf 3288719399) (lf 14832738507) (lf 130307497681061)) (node (node (lf 10330428900450345598996) (lf 116558433779736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 846776247694688404) (lf 1531270608053633044) (lf 16980484301)) (node (node (lf 6375596059) (lf 138553095848026) (lf 6375596059) (lf 6375596059)) (lf 16980091067) (lf 53332555817037) (lf 2072701)) (node (lf 1026919682631049378) (lf 5704818755) (lf 122610245099727) (lf 3424537))) (node (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 6375989319) (lf 16712016101)) (node (node (lf 7969822186296669536392) (lf 125355600674856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 1540282755446259734) (lf 1144045712696787118)) (node (node (lf 53328528793625) (lf 2080894) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 105181121531399715726917660) (lf 1720444884026638398)) (node (lf 128105521225897) (lf 1026937276964839618) (lf 53332555735073) (lf 3162411))) (node (node (node (lf 10182981046451145187346) (lf 3482023) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1450153) (lf 6510223437) (lf 131407546245291)) (node (node (lf 120409073901723) (lf 139650057355316) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 136903762043033) (lf 129757943038128)) (node (lf 11208532131) (lf 12819341473) (lf 139103053717661) (lf 3195139)) (node (lf 102815948431523) (lf 1477237857080344584) (lf 1013431976714764448) (lf 3408183)))) (node (node (node (node (lf 2751668233) (lf 3211601) (lf 2751668233) (lf 2751668233)) (lf 11879686315) (lf 1053955576194228418) (lf 59930162520101)) (node (node (lf 5838659603) (lf 3441021) (lf 5838659603) (lf 5838659603)) (lf 11363464596172608782372) (lf 14295916691) (lf 15906726117)) (node (node (lf 14832378013) (lf 123159664394326) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 122610379350219) (lf 206716307046456)) (node (lf 99517145063587) (lf 6644359235) (lf 69825364418639) (lf 3211535))) (node (node (node (lf 13825851550) (lf 3391835) (lf 13825851550) (lf 13825851550)) (lf 4228243499) (lf 15906513101) (lf 128108474179749)) (node (node (lf 101715094462613) (lf 125354526933016) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973103820838) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 10805829787) (lf 128657893703776) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 68725718605909) (lf 1711438235534327868)) (node (lf 3154452519) (lf 5704884293) (lf 140202699612319) (lf 3195163))) (node (node (node (lf 12013756563) (lf 3457381) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715651750) (lf 14027448519) (lf 136355080077480)) (node (node (lf 50031738724379) (lf 138549740404776) (lf 50031738724379) (lf 50031738724379)) (lf 16711622837) (lf 135804653068487) (lf 16040927441)) (node (node (lf 123705863954589) (lf 138555109113976) (lf 123705863954589) (lf 123705863954589)) (lf 8523341871) (lf 123709890977949) (lf 140203773386943)) (node (lf 8560081976655523119240) (lf 5839118407) (lf 12987084341976450596896) (lf 3440943))) (node (node (node (lf 117108525670547) (lf 3473779) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 15101206733) (lf 131407411765419)) (node (node (lf 1286173) (lf 125356808634426) (lf 1286173) (lf 1286173)) (lf 11584834533905444192282) (lf 136904298930329) (lf 203416228479026)) (node (lf 12013854883) (lf 12685090993) (lf 9298167940976811278492) (lf 3326211)) (node (lf 129204361715875) (lf 58829979623499) (lf 1859683) (lf 3522871)))) (node (node (node (node (lf 630813) (lf 3375445) (lf 630813) (lf 630813)) (lf 11879686309) (lf 7315497035) (lf 59930162274341)) (node (node (lf 118207768879251) (lf 3383707) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608667668) (lf 14698569923) (lf 139104127639781)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 120410684874907) (lf 136905775456441)) (node (lf 125906229436579) (lf 13624713411) (lf 123710025195727) (lf 3326223))) (node (node (node (lf 3422724115) (lf 3342685) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 8707854109071898132676) (lf 1044961022799544484)) (node (node (lf 119309428007063) (lf 138548666662936) (lf 119309428007063) (lf 119309428007063)) (lf 3825639465) (lf 990910679573217428) (lf 1648378493627121710)) (node (node (lf 10671579287) (lf 1867876) (lf 10671579287) (lf 10671579287)) (lf 16980091061) (lf 53332555767885) (lf 16980476092)) (node (lf 11678318759) (lf 11953940565911115702338) (lf 8265145767599913156766) (lf 3211553))) (node (node (node (lf 29138736029715) (lf 3391851) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 14966972619) (lf 59930565173323)) (node (node (lf 10404368998033204142098) (lf 117659824472116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416524441) (lf 9076770979996205891734) (lf 15906709681)) (node (lf 123705863938201) (lf 17114325179) (lf 139103053766861) (lf 140203706269886)) (node (lf 58827831877675) (lf 14362927298) (lf 123710025179297) (lf 3309873))) (node (node (node (lf 117110136316053) (lf 3375481) (lf 117110136316053) (lf 117110136316053)) (lf 417811) (lf 6107603027) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 138550948364346) (lf 6241361947) (lf 6241361947)) (lf 103916399648923) (lf 1117015867454570648) (lf 1859795)) (node (lf 1351717) (lf 855787295642878112) (lf 53332690034775) (lf 3482023)) (node (lf 1053937981860438178) (lf 12175328513094859710530) (lf 7181459523) (lf 3277117)))) (node (node (node (node (lf 1679533) (lf 3490133) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 7315497029) (lf 13134568226422339960868)) (node (node (lf 117658348617879) (lf 3539327) (lf 117658348617879) (lf 117658348617879)) (lf 103915996881045) (lf 51132995624981) (lf 139104127639725)) (node (node (lf 4228128799) (lf 125358956118106) (lf 4228128799) (lf 4228128799)) (lf 11658900734477227884572) (lf 990912328639266970) (lf 136905708339384)) (node (lf 125906229502117) (lf 14161633475) (lf 140202833862871) (lf 3277077))) (node (node (node (lf 5570224147) (lf 3375457) (lf 5570224147) (lf 5570224147)) (lf 12819243183) (lf 6376005711) (lf 8121032805)) (node (node (lf 119309428007061) (lf 116559507521576) (lf 119309428007061) (lf 119309428007061)) (lf 8120639529) (lf 1761367) (lf 17114718415)) (node (node (lf 14966579351) (lf 139653278580836) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 68725987057693) (lf 2089087)) (node (lf 89464347826474012186542088) (lf 125908377247941) (lf 9371950412022486253726) (lf 3178789))) (node (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (lf 1450159) (lf 16040845519) (lf 13355938164705535475786)) (node (node (lf 120407060603027) (lf 1474612) (lf 120407060603027) (lf 120407060603027)) (lf 1116994424494424216) (lf 136903762043093) (lf 130857723297968)) (node (lf 2885984291) (lf 140200551866527) (lf 123709890928797) (lf 70927023808609)) (node (lf 10994736874783114616866) (lf 5436399625) (lf 123709890896033) (lf 3473717))) (node (node (node (lf 954862087250813074) (lf 3473785) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170899) (lf 5839151171) (lf 68726792478821)) (node (node (lf 6241361941) (lf 123159530176596) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 52232909905995) (lf 17114800375)) (node (lf 29140078370853) (lf 104465954111648) (lf 53332690001951) (lf 3178761)) (node (lf 3020251173) (lf 120410282221763) (lf 15369789603) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p2440934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd24139874515f60ac2591c96b0e192116423884495b300240748ad896431bec20589710602148258fc47d10452c76186872e96370c4c3974b198e9219ca58bc6730df20c1258ac63d0e11286e3808a1a962709ec1824b1180ee032a587ca790e5d2c3650e884096170d0c3a94b0780aa2c1a584c071054d2c1e1d284b8960b2bd437e4b038cda0c2a580c4e714f92bfe33e861895fb01841494afb91361fa643e87e895f3018455b870e95ef20a442387ec95eb001c004860495e72094446886a94a31c342e58a5110f52bc61648aec95df29cc43b4aed8c8a1c3a411c08b09851de641487790e1d1df640b808b0efa208c2614ae795ce0a42575c6b10dc12ba623a84a295cf29cc3ec4ae58d621b8a571c2d30e3d2b8623a84a495bf21e43874add950e186a56dc99b0c35256e377895b0e1d2b66207852093bb1c0c4ee4ad78afa1d024aec95d10992b561d8861895a711fc3b14ad18cfe1cb2567c47908f625ba566c5f10d020ed430c4acb8aa61cd2564c2730ddd0f7626283dd01511d9e443876692e725cc0134ac781161312562c05d05211f1603087c48f031e0400c4ac38aea17a2560c183137d2afe163870c92bf257c43d4abd88ea2aee03084a4957318fc1d986188ecb21e438447638eca1d8a55bc88113f212923bac88f0eea21ec3864ab58c32213c2514a2d892228b2559c0270d6e1e5441d886483b7075c0ed85050a06033c0698ab187e60fbc4b74807910a201a557c397084a0f1a556c48b0a35289e55589fd0d4e289a555c7390e6e2aa62b38a56954f1cbc444877d112a2592552c293052a0ad4186838094b311bc52c49fd867627f2551c42f085618ca355c5610d561cd2550c7510eaa0d6c4d44a9f886a00842b186ae953b10c41e04a9b88620f1a54cc6bf005d2a5654886ab0d5a2a5254bca910d521a9c54ac85500422a4e19d873895231cd439b833910a92a3e161800f01592a3632188c892fb04c409e837c90ab15644be465f88b2113437244ff8e6222243be885510d2197c27f86ee9433138450c499993321c3a545c59d0bc52a260ad8a0a8d3f043c21a869e950f266c384486784960742402c89b147e1c223edc86710091dce3b987da950b21dc3854a8386922952540c9ef10f11de63bc888094ff08740104a7d85aa1c8253dc2d50e3d29e64f0888894ef1ae44d34a7590fa209a539c897104529c6354833d0e6d29262fd86fc887f10fc5244a6f8596288a536c2cb1415289613d8321054120f61658a248f2f20f43b8c0270ee21e5a535c31305d529a637c8674948712445214a678dda129a532c39507a9298e135829294c31a8c0104a5f866e1ce252ec9e11091296e4fb89be94b31a8c3734a578d4e1a7a52ac57d0e8928063a98a010ea9294e124802e94a31dd4421497f92fe2252527c58b0d661d1a526c59f0ea9292e3af85810b9e29262208740948f0b3c3904a45911a1f6a521c59509a9212e446884a948322043d4c8470f5126d638089b4947f1dd443d47ad910a1eb251ec74508961d0a51dc02701ae1e3c3d7c8870f5d28e626084490e8128de3be88950e8928d635f846d0dc528ce2d1899c9463191c38e4a2f877e00823e2c475094d1dde3bb87c4945b169c204852094570ee425a4a118e062842514c26706f9289e2b28734944b099c1bb4a2384ce0dfa510c72f143f21e450ec88d1115286e26f87209433122426b4a1785b219344f64a1586ae259a509c75f0af21d12508c48909ba167c26a49c9939206fa507c5ab09b5283619687369417099c1c04a078916281a3b9c773141321e43864a078a92146a3f1c2930ef71dec3f149d985b22762502c4e30e39280e16c871e940316cc4ffc6c1005d27f619c802093f721e444687db052527e63bc881e93ef129c427c84f10ce20724fac29313e7207c4f8c8470fc127be446881893db1c0438f49eb931a1f7a4f4c4e313cf1c0438e49e5859606740e649e390ee278644b889493bf266c38749dd8b52136a4edc5290e5d276613381d093af22543be88770e192756323871e93a70ba43f8c77d0fe127463508736939327243e249cf8d2e1cda4e6c82710fa226a4e5c2cf0e3d200643a880093931ddc43f870e938f26643ed49c5866e1cda4e1c26d06260a3a4e0c75b0e1526fe1d9861c937b0efc25889bb854e26e619a8333004126de23b86ee9343109c4d049b58912137c26a49b38c6e18d421986a5004126c631b863508660f024d4c45d135126be0f9867a935b1d6c3a149ab8be219fc32f49a9849a00ba4d3c6ff0ea1269635387349347130c04588ac934310a439a499f8df60bdc28d499d8d7e1d424cdc84b1333223443c499792c600124cac0550949264e0bb863893230c140a0851a931f03a428d498d8eee213a4c5c08b056126261d984a2930f10d43394985860a1bd43a949838ee61f6c14849818de219ca4bfc77d102d25b6002818512d925f62ab802092f70cc434e49798cea19ec1108977885200824bac6b90ce925ce3c7876980321da43c147638ec600124b8c601081619e24b7c00512db00643b188850f0125ae43b87e5912e1f9234fc6a900411a7634f869d004125a620485ad0a31259e13d8321060925961a4874292c7009c3b388870f1d25863c7802692bf1cac4aec775111d256e4348959912e21da4abc399072e19ca4aac0770971) (ReplayFast.packedGroup 6 0x30d639a873906761a72078c34b01e130ce4f08ad68f471e8c3c84c3195ae30b64148898983f11dc2928c2d104a210426185c90b96047415b818308ee30c42f985f51312205c41087fb0ef614142818b51019e034c2098c1e9863060c23b826d0f7a1f34377883113f21dec282850315c22d44067841300c20c3c617c1490ede1ee2616c52508ee27bc4c44c2b84da27bc522882905262d442f985f500c6016c18787630f0230a629b8c27876a128a612c3f70ed62022611c8d90aee235a610c921122615dc4964c1f861e25ba60ec5050b9600d4079806118371d8c06887b5029103c623b85250b92172c21f87870f72052407880f90a0a129440d883098331ebc4b04c178676295a60ac52510f222044f788151052211425285050a0617cc2fa85c9006a10ec4cb4c138e1a304615f82bb1175303e6078c11123a161c4874c118af215f44864c0f926a246c2bb8928981b09cc1574c0b83ca19da604c4b9072a135a603c9310a522492602c5b10b6716cc0174c03801a0e7426b4c0183e625e25ffc079066a0a8a5fec08b098d2fee16082bf11412fe637984b3072e147a5fbc2c9001e07025fac13502b92fce5308021077e18e25f8c247049605d25f7c1f3176a19d25f6cbb50ce52fae016845717d319ec41781f497cf116c22b83a297cb04fc04f4be197c2253433f893e97c704ec0754be1929a2f7449f4bdf95e619fc30c4bdd8be2186256bc3490e89225e01485bc8b73180c13e86fc8b6b16e401585b4911b123430086fc910f0a8c154827d034522164958529123d21f604588aa90eb21cc2b784b490e712e408984b490e309fc24786fc90d315444344863800e09fc431486f803a03aa436c639105b05a4416486b8306270a434c50f0aaa20bc010486380e2211e15282a3043a068a41dc48b0816100c28783c3096920ce20583a2905f19cc10a867a905b08440d047f98eba2b5a00cc7f9003100163fc8004804f20ec013478790c61e1a3b7c8630edd1db6431876c8ed721d43b547c190ea1f023d1c8750f451e7643a879c8f37221c3cd4793910a1e4a3e3c8850f8d1ef643e87bc905322344354165911a059240ac88d105d1fce44687f28f77225c3dd47fb912e20b2106c7fb04191e2e3fd878a8f571fec3d54813908e20ca3e7c84710511bbe43986ee8f9b21c437747bd90da1bba3ddc8690ddd1e5643786ee890f205424347939026121a11cc7cf047108363e6820c82cb1eec0b2478b8f7a0592013c795004d1e1e3c9802680331e2c00c47858f0a00623b7c787003100163b780048edb1db4002476b8ed600124d7c603135d2f6e2f889b697b31c344984051809e014257cc2c715f12b6624c8ad89407192c5014bd7859e28925c4c2cb17112d5e2128b5697ab192c3914bd3881214625e8c01303a2074c0b381b8979f17a42f1815b09e92f36348873697970c9c34f8380979310243394bc782aa0e025e2c45f08a21b925e1c6df08a61b9a5e0c2b91315222e445870c977f19ac28f47dd90fa1f7242bc88d10ad2eb6081837a8f1f1bfc3a9478397621acc013878f110e1e0c5d686870d0a00625dec1e3049d222e4458878977704ec1824bb988fa23ea5dbc46f0bd11a7e39b869f0e712ed6349869500412ece0f58302949b03fc397478d8f1a009a1dbc70314990e161f483eb070a0eda5d8c53f175f0c6c3974bad8e5a1cac18d83190a7a00625d5c237046a0aba5d4c351174f160c3a2405d80ba0c6c1484ba581fe0a423c4c01910761e225d1c52911f92e862f086e6973f1b7c21786e4973b1bfc38f4b9b82b20df23b3c767000929a65348302973301541484b97864e1cda413c87d104e130a0b7c16f02da0c0a5cac6f90bf617fc0fb8302972714a43954b918116229a445c88d11161cb25c7c21106052d062bc8b40971b07cc18144d38de6134a5c5c7010e452e260ce8a24970f0c841bd4b85825e040c0ae4b83880e0e8a582c47d11f925e61858303020e25e2530c6a514c101460288b04970309cc1a482ea96ff14641108b7d820e26840104b49911e210c29f8b490e5d2dee1a885910e892de612381f696ef271c1474b758ace15940104b738ac2158c0104b71854a0a84088807c96cf10bc2384ae38c9a2b8a500c70116ce28041ac8b70956b11dc55a486b90d61bba5b8c70116ce2dbe1ad802e96db064431a4b6b8d820d743a94b698c9a280a5b3c5b113392d9623b898896c7191c31d4b618922146a5afc48909be12da4dbc3b3136e18644c6886e96bb10b439a4b5b885a1b8a5acc6ff0e06245a1cfc51b0a3a0e7c2074af38be22502564cac915e6208a3c6c8850f192d5e1cb840e96ab044452b4b538dde2bcc260485f910a217a5a8c26d051d2d3e37f871c969b19fc395481b90fa206a426c87d10991e9e43e87a696971dd43954b4981f6172a43dc87b10fa226c3a147ef8ff61fba5a3c67106152d1602780ea96871ac433a4b418ebe2cf24f1c9e30e812cfe14286fc967b20143a04b3b943e1c2a59cc30d14412cde13d8a488c47188c37e4b358e122cce54084a2966309fc37e49f18912134240fc81f13e20a42597c3a50945266638187509033266440c4b2d8be2186a3c8c791004d258e4af870892b3287c3844895800a06bc4b14711912a25643884b2b88fa15dc4114b298c8a1c4a593c0270f26218c3dc8148964b)) (q (ReplayFast.packedGroup 6 0x34c1c9841312dd076e380826d0306094c63c88b8800b316c07888c9000a0b140ed85790b06160447e8927107e247c386887910ee22044f78a4513c221141f789610f221e343da889f183614dc55d84a3094a018c3b48419883231aa29bc53b0a6e1da260dc2c513eb09b461e489f91fa0b14136847908f61dac0bc829316a2018c030849f061e05243b484670ba120fe162870d10f22914425870704da060c3208c4710170a4c250c6e9094218720edc83f119100160ed8909124e253c2bc800515ad17362738720800b1c042bc852508ee09b444d8899113a206c3de8815108a2aec2818505116e033c06980d109ce0014518893c83b7076c6378ad68b8b1c042738a3087df0d2c3a186b10d6a31a449142538586083603089f51575076e44e88451132205444d881b04da0b842e28907124a11dc29285790f7a2aec28285030bde033c06980d107da001449d81db129231a434b87370e6a19e408a8213048e15ac0fa843102d218e20edc3931132205444f81db0bf20fbc1f886570ece1d8c3c08961061e05fc129820c800b0e4c2f885f50ece00143db880b02921734209843b07ed171644d8c1b0af223f4639891f0c8e1c043ee87a7103609b438e871f09ce0ad4455806105260a44547817902fe0c442e28abb095231f463fc3af0f01306e60d892098fb11e423d876298f714dc6334c738e02226c40d8c730dd217c44918c350a462aec4558c7989ce3102639c18311362134632c643137d306e380889b103631cc60d8c7b08ee149455d8c7909ce22cc63288ae98f331e43904c7b92022414632c64718c9306e44d881b113209b4636889d108a205448184770a4a1ef42828abb0b9617e406780d3183531e616d88b098e71c0444d881b18e60ad4161872109ce229c61dc477187531ce0c1889b0fba2d441868c790c8631ca63cc6e9113230ac4814c7391362134639861a98ef11dc4814c75890a1daa639c67d0e6d279e26f89e698e309943714b079096291430e8b07052531be2bc892098db17dc241882898d705242e847fd828e1e343fe49e393c61c2a293c52718cf119c2e44c458c6e18cc10f81a0987f2a8c2384c3d861e05fc14741ab89be1c0451840f1981e06ac62d80f11212249c499891918ce254a60ecad716a711d461f40f1981e30740788951126a234448d890b125230f447340f1983a303c5a988fb122e230448688d7121e11dc29282c50e1a21e443b888113de20544f08845094a14143a2806101a203c25a9cc1d181e2d4c45d88e315ae226c51f82bf0e192d4e6078c1d16a631144628931058a14ac5ec4b5396a6230a622cad708fa226c44e881b14ea28fc42284c118d61c341628c45117d31ae4838c458a4a3112634c5fb0d2e19cc39a8c5d8e6e26846314c1d928e303c62e88fb121a235c487847704da14943238c65122a2b5c44d8899113a206c3de8815108a12942fb85f91839319e23a8525187e2b5a62ec92118ba24b2632c5fb0d2e1cd439b86330862318e08a856a98bb303c62e87cf113a2b5a630c2db09e5317623e84c11206149462e8ad6939b27343a04c5f80c214942524c5d9136227440d88451889316e513894498ab13b46284c538c8e18d2628c2db0e49313e1a482b098671a843194c1f891a0ef41d14b53924a20fe16288138e1a14ae6198876835724dc17081ab183d0b8e1a6834b12e506ae24d8c0f0356246c48c88c1121a235c487818304da313448a85f115ae226c44e87dd0fd21ef4422848509060d2415b82af05622d4414981ad06220c3c3b587630f0a1e642938067014a172a0d5c49b035624a446188d9124e060c1368c4d124617c456b889b0fba1fa43de847f09020d2415b82af05622d4414981ad01160c44033876d0f3d06ae23e8c4f035625141a1847d0a56239c52a82e3071914ae1a1847d04da3154414889908871d144a341ab88fa06ac47388e505c60d2452a838d913609cc3de42e38be23134470423981a625ba0d5c1ab144e233a0d5c26d08fa060c171852b0356254c52a889b08861ef20d5c26d08fa31443dd87cd10521ef45a9883f0f9e204c3f388990fea17242e584c30a0a140c3a2843d0826051408e80cf01a60e3462981db05d20c34187837b06fa1e0415a82510f1a1d8c5d581ab047131460c185f108861d1462944438be217d42f9847d113622644268a75102a110a295c26d08fa126c62887bb0f9a1f643e7852b0985314629189450be231440c18a5511361f7439c830d18b5315e2768c4085c709b423e849b18ae1eec3e687d90f9e204c261852b030611f428282e318b70adc5a8452b830609b423e852b0a4e0adc411808f16a20a4c033830f18b31e743c24c5798ae0d244a94c578be20d246294c55989a2bca629cc4d1299314661a894c989f24d449988db04da313449785f11861313661a85670aca1a74610c9fd0e6d307e4788c21183d312e3dd8817131131264968577124130f616284750a4a1c3443c8877110227bc5398c3c988b31142e44c47918624940c182c50e1a30ac43c4c1f983e24da622c3db0945307e4818913124224b446f8c1f1191310e23a8988901309b441444438a0a140c069876b1012110c2604c4185b61c8261fc89b113a206c53a8c3d908a128c26083db0b9130ee292898898731bfc3aa4c378ed61ec2221c44307ee190c1d884170c3d) (ReplayFast.packedGroup 6 0x1a3c3194c258a723092649c639192320b433c4c7f929217c449d4c4f8c061bf25d2c13b0a3d2e8e082804500f52b1608284ba93a709b41888ba4912709b41888ac48f0f0c54396820305d110661398c4e800b001446f434b8e8a0d2c1a6872f0e5617245bf8315083625ca1c9c42308e100164a38393000a1e1c15b841890b714e45d144198726001420c8787918a230c1a48c728833106449645c58c8a270220cc393000a0d2420c8c7319221c3449285c50fb21dec4f0889310b61d122e2cc7308321e1c24d886b123e17144558c930e8a226450e89d28b8b31cc63f888913c229542e2890c98ff31cc24d89d28fe3122425c478784da0c4c1a48c7311fa14e458d88890fe2278417487430e8a28f411885830f0d31ce2948579163629e43a24123824600ec06b4c258eea2c6a1c9c393128d1f7e094811f01550e4e1c9892c8b8715143b7883487971dcc148439398e613ec136800506260d2463f88bf09160e4c15a83cb0e8a226c44c87dd147e28743f98b1b17621cb417582e90a4614f406681d504061e143ce87c10b8623343ef8bf9857222823efc48b09da1c8425b84b50de21bd43808bf900aa01ac556851f001a325c14a45c3858e1c2410187df00ce0a540af85c28fbf000401a82950b8718540c443cb856a15f44608c11143623321c9c26d062610641c98745113622643ee8a1d0fe62d441488b1b05d60ba40ff815f006a14f43c287890ede1f043e587b30312035c568802303bd0e4e20c826d0626160c2c083cb111e22243ee87f113c20a4417582e90e8600d41c943cb8afa23042c085830aea1064136831316361cb4291853d0b86309438688cd0e02137c5af89e7096a27c402a863d074a0f2c14887df0fb60f92612c26d10f221dc52287f313c22d4417487430412309263fc2b718fd325e22b81770b7a05d401481b698ff106463f49d393a610661368313083131fe27d826d062631fc44788890fba1fc44f0829105d61d1401a858301ae1ec43ce8c9300cd31fe27d89d384da0c4c58d872d0a7a274c42d8745113622643d387dd0fe60a44175876f006a31fc3cf81230236019c64ac00f015510665d8888f11121f743f88418992716042c1826d0626216c44788890fba1fc44f0829105d60ba43a180570725216e2c0858304da0c4c58d872d0a7a274c3b4878912c2216c6498743113622643ee87f318fe0baa649c26d06261ad411882e90d1a1fd43ee886a93a709b44e94c5998b2019a648c26d062621e443b8a1d148a1fcc4f08b1b17620bac3a2853d0b0631fa633c53d18cd323e01984810985323626f84ed1151322e32c81de9913100c2384c878fc21ea405449f596a227d4642c17912dd320e1de84b498ff09b44fa82910ede00d43d980d680070004001848698e70014639893511a20adc63f4c81823e172a63fc5391636223c51f87dd103609b4189870d16a215ec4fa829110d625440bc805b00c224fc45c85c5123611d457487bd07161d8c63f4c73800a0d24640892c8f0f09b418987870f1a1ecc6398b1b0e5a15042a1878113a727d410189d30fb131ce136888f11121f743f88c7305d5197632e81de990314e458d888913c21d142c085830e860c4c13687f105d208c4175888f0fba206c27d8c6f0f0e25843d980d700c60a54252815f185531e6031829498e709b42bd829100b6035a637c47b00b6129251cc58f14712dfe2c08b7e98d717c447046ad8e721cdc356885498d317d42f9876698b715f43b64c2b88f211ec3b34a918fc21ea44fc87df0fb62634030800f076630ac54785c707d528ee51d869d1521311e23a891a987b207c5704c338f76212430d4c2f819a146a615c3b30c86128c37489be845708ac11a81bc984b08c44b94c15871620a21d5c4790756128a3d1c2b117561e8c0494c13894617bc1d2863896ff10fc2e44ab78be2245251dc5591525173616d87010b9926c642a8734913f30bc2e5483f88f217dc3de48218c0607a433a476d88ea130a2bdc26d0622018c148443b826a0df220cc29101e60baa20acbab1565104e00783ea87ef060c30f4005800a0fbe54b8944872708c451d42e78e721cd45bf851a84a71a7439b40d188ae2d5a002cc5b000a239c46a88bb11b6239446c825311c6034446e8c1311aa236c46c852508ee15e443c8877102a278428285030e8a1d0417386b1105231a432d88e081a3149423b85790c821c2443c8877102a2784282874501a20d2c1738c1484a7235446d88d90a4a11dc12988dd07de09cc1c943ef91b623642bc8ad68727226c40d87bd094617bc1d286471865094e139857915ae149423b889b1132227440d87bd102a211425185f30bea17c428285030b920ed4069843b1849076e55b870c81e314b46134005925a09b462d80f1000a23444a9890b125211dc29281db12a20b143868879110227bc52288151052211455d84a50946306c2f7806300b60e2c129857b072624fc1f78b51061a273c4a685f90eda1d8c3dc84190f010fbe1d281770d4218e21c9c1831855094e1c585030b92105421d8781100e1d8c2fc83f683b7242c292847711a209b438081db127e171445c82c300c2083455d825302ee205c41085750f761eac2f7800f0152020c32386371362124c1ca84da84a7149423b826d041a2aec0bc817f102e27bc3fd87bb1082141428185c9019e))) (q (q (ReplayFast.packedGroup 6 0x2d326ffc167034537f638a84b49bf70e6c1ea4df9800e03aa6fbc7451beb04a42614df388ea2cd26f8c5430e5d37be2a083af094537b602a8083018537ae281872b07da19f43394de982d20a9a6f3c4970df928e653989e11471263e24c898e9bcb065c1534de384f60a9a6f0c40b0a31377e31f83b31bb5299e1638cd700c2299a0a3c1470b9537761ce83d49bb71c244cd861c9bb303a41844dd78cfe186a040c0bf010129365228a1d0636293414b4dd58372072a329c5030ca61d0259dcb3b0e55374e297872a878f0e641e34dd181d2147a6e7c399078537361cc8d94985b20a43f3898a809b11f46168d708097013402586fc9b9712346414dc98192032c02180a09b8f01dc25b4dc584ce1b7a651c9571945370e0898a9d001201f26e0c1f30cf136e615282a1022236e26dfc27b054236f6194832b004136ee13e85ff054a0a8431a8637022210cc6dcc221004136de1ae81f10d8a1d646dac6f10ce936ce0f88303049a19d26d8c6f5060a0c2c08a8213004136b62448dac9b5f17fc31c4dad89be12d263ac435022a0082241c48318e936ae6d3856316e6295c6d4c32f0e6d369e39c87350662295a6d2c47712b50cfe34e833f0e712b563448ad488cb319c2e485cb08ca03ec4b94d218e0234826d1c2670dcd2cb62a48b2c9b43006442e868c9b3f183c6814cb7891632dc5564d9d808e01fa6cdc11100f5366648982b1011622c25b8c2a5008e2dc26cbc11502120c1a6cac4330785364e1e184ba9b23161c3a04d8f884a10326c6c10701d5362e2ae87349b1308440fa4d87866e043c39c4d8582160df25bbc10f02b925b615d826b16ee1c2a1d6c3b5075a25b2223c4c5088e130a0bdc18102f625ba6c1c17d04de0a4a6c0c08b014d2a0654084a69aff11d44fbc06113ed35f632687249af71b2c2f449f78c860ecc4fb8cbe9af302242c4876c9aef16343a24d7388fa35ca65fc183197e1bac4df4d75875217cc30e4d738b0e130a6b8c5870e8935be23e8577098535b629c8ae89ad719043844d698a32048622f8672823f047c09087449acf01846af427784ee11ec4144d65887a11a26b1c3a712dd3476045876c8fd7003c3f387eb0fda27bc3ed87a90f9e2ba420980ab1a3a1db26b0c52f0e5d357e23b852f09491fc627087f0990b07c433d47e183e20d74185417f82fe32122c7c58f079e13021eec06108ea207c14887d90fc229cc3d483dc8efb11dc55e85870ef92a460308a909aa3209453a8a1d102a226c397830d1aa1357622a84da997f060c3218cbe9ab71acc3c64d59888a142a095c351056204ac3a243f78d120fdc20e872a9aaf00d406a4d5586a2021c1584d53891612ea6a8c5790e8a14141a180cd06090c7e18f876f0fed353e210861e879b0f344cb4d4d818e05440504ceb89de33aa6a5c2a506c60a9a612c761057630926a4c25f06f933f623b8cfc9a8f1bcc3a84d458afe32026a1c091098535063b787f7063934fe2d785189a7b16943aa4cfd80c233f269dc35b0ea934e63dd88769a6f0c841814ba7869a2e9a69ac10101fa2b82699c2d717e9096e12d824e9a6316643aa4d2f869e2eac3a14d2d83e219d2306ca1d0c1a1caa694c6411a5118364f788290c1a128a695c47d0a0534a616281830be2277e4ef861a9a4f056c1bf4adb8c82060c56d870a9a4b050409d83069a471b041ac87529a43138c5234d1f8be617d43b14a9183062a441494cbf876626fc14986e9197d2a8637a86fb0b3e2a82667cccf0151347623185750a4605142f44c87990e0a4a573c47500c22b9c4114d1b86ae1d5268cc3b5075a25ba68bc7bb111134560a285ca996f115c28f4b2d89ba32da34dc18516591a6634d86990041344e03b82a29a23007400d86ae867b0cf419f80209a1f1cdc39a8635022a29fa686c47718bd342e070851e903f11d4030881f094d342608483089307260c3f34d07860a084c1854d05909a1f7430d8d038dd60a3a41dc48b198a15245d1851b1076147a65cccb90c3125b60be896c9a030c64345872c99ff17d4137882895432a842684cfd862614bc4f9c29113e6129267dc2cd144933e609b809a99ef0ac411982b299eb11fc1e684c499e7015c138829099e312dc25c8115145d33be316862f086d2fa637c8be899db19043854ceb82b6032a674c17713852a2e2368a8a99cf135c22d8a6499cb191c3194ce38c862f6a670c5871221337e23785ec99bb1a8439a4cdb84ca0df266cc4770a09335e0308abf138f271c14841ff82be07fc0ef4cd582c20622669c47509862bbc38646558fea226c32a4cd18156333e3d5882a8cab0ba432a8742999b27e43e64ccb82b6179a664cb5f0972156c663c395078531a66348960998b122c2a484b68f2f1e5c2c94cc3861a2d42634cc690f7533062fc876a997f27cc2534cbd8f6e052a65dc4e90e4132d661a8563196932e64c68794951f01845474cb7891212da65acc3504a632ce19c8b72838307040df822704a931e6136831118f110fe0a9837c87d310fc22383e8996314fc657c3170e5d32b64218b4918ce1e02586cb0d0e5532ae18a872c99531a1c3964ca7896a32961cb8ca3884a0f0a650c4770945322e1e68ca082c7058c6454ca188fe130264fcb1b161a172264ec4e71715326e23a84c087a3003c20983e9074e0f4264ccbe30a3d2e965d28518992f) (ReplayFast.packedGroup 6 0x2f827b6cf55126e376c4a14f6b80163cf47acc3fb07853d060058f410c8e0f127a0c00b074a18f47b485ff0c5e19241e0801d1e823d642d385970e6a0a040168007036e1c140ba86fd05e211cc7af8f651ea13d8e7b187451136206c51f8709120e24c429c84a29ea325444a9890b126a1d847a84f599ed2002c1e084250c9218bc2ff8281005a3d6428e4f4f8e12250a7a0c5ad0d7e3d3c7a04f6980160f127b3c02d1ead3d9675589449e7b16b479e4f638eb63d863ae89309d5724b44a1890311be3aac4894f5f854e33ec03e4f5d92a624642be89329e8f3d1c4884f5b925a15f44894f5985fe3d5e0db81749eab2bcc49b4f53923624d46b6890a9ea314e459a4f4f8016124428c8f4d87f60f027a5c9170afa24c27a4c8050e893d1e2be892a9e8b14e44954f4385420a9c168807c9e83002c1e0842508563cfe1eb84609e7b146479dc48b07893ce6070811106113cde20d8ebc9e6b16ac0174f338042100c5f64e879b7a3a1a798c13700920282797c9450a5e2482796c01d003e0d026f0c4971bc10d1e1a2834712c13cae0ce82cb05513ca621584310bd93c9e2458cb716ae147a792ceff054d0f2e25d805507953c8e3788bed176a328a790cae9094611dc48644d9804226e426c4f1f8df20a9278ececd09c2371a78dc199055108e603b87f0819f033c11c4f1993de128a78bc7ad01a93c5636087529e27004c0e54f11897221cc03d4f0f847e1b8a786c4630dc93c2e3e087849e13102c74c4d6587ce35941f54f0780420efc25a4a41943a2e4a389c2c9001e1c4c52080a89e0b13ac74e84b69e07065c1524f01802a0322744c59b1d113bfe13f827d00193bf621a8efd06fa0de408782db004208541838303170a04bc141854d01d93bf621a821b004204246cb830504760a0434881f69df719dc339817303e9356e35a8d5a9df30d6c3a94ef78ebe393226cc0730545134e26984d88a1314bc2844ef588ee14940ed4ef396be36b40888ef188660082776ceed0a353bbe2458aad1ddb14640708eeb88060082774c497093200324f8c70109be27c2773c1d50ce93b960c782a09dc7065c31c4edf8de63b7c36086bf1dc300bc69ec35b1a7907be0f7802e9dbf1bcc6a387531dbb05042d18e7c9db71d4c3aa86bf1db316940174ed78d6a25ca76ac353005d3b4e192832300413b46198832f00413b3e1978b749d9b12244894ecb8e8628f45594ec983ce0c0a763c6bb1d8b1af40174ec39d861804301800c9d8719cc33c82470d7600ba760c9370c82232275fc93d0c82233a75ec20b1a813aee23a8d390e193ae62aa855100413ade03b810d021e344c37d84b69baf17c46eb4eb5843a069a759c5ad0b5e00ba758c5750aee2d643aa4eaf8442087c1544ead80e60b344434eab8ebe1c24440884510ee278443c8a1d0afa11d429c87f91762172c57c8b7f0e8a047c11b8b269d5314e45a64ea78d3a19d2752c75d1c113a8e248852113ba1464750c1090b193a7e5dd84d50912125403e4bbb8086026a3fec14117750e161c287fd0b9d3a762ad855f00413a6e2a8851e9d3319e4339824703e93a4e3398e930ced3a5e378874b0ce53a5635c8bed0cee1d4c749c6031d2309140fa433d8aae156419e8252867f0cfc39a4e8f82260a8a746c6ff0e4135f616c8d7c9d17002c20381f69d13100c010854f01b6146a72cc283106b0a04006458d826e39621f2c63f07660f922a2c5f115a219fc5a686b50c362b5408082070ede1da441a89610b0616342a24e8781c20c22742c15b0bd53a0e3e387809aaf142428181271aad3a062f8895a9cff0d6c73ec359005d39ee13283809cf31b7c36e826508de2dcc73bc9fd0e7939d609e8052961b1b9436f84630cfa2c342e44e73889a0e4a738c1530bcd39be00288d29cdb17640ac8e6b976a1b8a734c4e309a1399e44c87469ccb27843fd87450e82140c11b84451565398e13988d29cc3109c2074e5f88ea345c3954e5d8a42146408480ea9cb7006c2b94e59809203aa42dc85b11fe14bc48e4e57955e148428c8109086215ca72ac5b11ca71b0c3a84e518d8a1d4a4c1c9831315393e125802e95230b0c5484cd7858e335a639c75d18e539361438e4c95cf09ac5734bdf8ca22f7a34dc6830d35300e3788c028adb041401045698ad200742b64cbf8c8632fa548c6431521393639f800499fb09b467e4adb858a2b6a573c2b915cd30262468c0897d7117c5f54bf78c8a2fda601c6f7180537063018dc09c971bfc4a341638406058a60fc5fd183d37ee22a8dfa9b9b18946e64d8982d2362267cc04919f1392651087129c8f068431c4c0d86923032722c0550951390e14086fc9c831cbc2e5820b1c7f047c2324e3d8af214a42e44e3b96ae146253dca7b09e538e641683029c6f191c4e54e358eba1caa719c647169d2d2e3b08539169538c603082b9052138be03b8e2d85a20a92715c07709ed38a64478a3f157d389e189872c9c4b0b2c1504e238dfe315a710c1690345387e0f986749c3b256439649dd8922277270dc6b91c330d5c3a94e1784d60aca043c0870155385614083029c2712ec25e848909ed3846193873c96732ce43844bc184d62f02707cc57148e01ea706c00900f5382e2e6809a961f2c3c3a14e098a721caa703c42108361742702c67f0be22b4430d8e03861a05dc1504e018a52)) (q (ReplayFast.packedGroup 6 0x3f7e21883c89f3319fc49b4f41801238ee29083c7821204e4075404f9e82013c1e38fe70c4218bc7c88e3b077a3e647fa8fdf00193fd67778aad03d60bcc33a8ff18da2088a71dce3b02820f1c0278fe70c423e447ed8ff09c770f1c0278fdb1c753fce6de82a69fcf3f9c1e38ff31fea013c7cc8ca51fe13fd61e3804f049a32947f54ff39f523f9e1e3804f1e822abc7c68dd11c763f9c7f8cfeb1fdf117c0174feb8ce619dc37b82ff0a3d3f9e1268957001938ee28c851d0dee0bfc33c43c7878e38ec7a08f99009e18847c88fe71fd53fb610786e29fd73e445568bd301d6006c74886750d720d8271dc04f078e18847c88f411c763fa60a08fe797d600ba71dc04f078e18847a08de119452f4e24c8bd3005d328e7ed8e3b07810f1e6518f41009e0f1c7cc83611e82013c1e38f991946122c7f0c969005d328e027824d1946302a7e6c2c1115d0f1e5578f8d181600bc774851917d6117c1e3801f1d2538ee00f8e98981709346058e92809f3d0471d862f009e3f847e68fe51fbe3ebc00684970776147c17f82f301c2008413282229fcb263c7f1849700193f8e4c78faf0a313f860168245047e3ba45ab8dd10a3e003417980e107763f4a7efc02f08ae374624c8dd0809f1cd40274fa593722c2613f8b08888723c413683130caa389a027ce3b0c8e013a142c4db09a2139c67c404f809e3f341b0802d16ae3d047748e3b0c5e0d0c14286f50a32147c7d58d4b1f490a160278e3b1e820d0c14284431f4b15d431e86491fba1d2a7b4cfc512851d2e4a389431f4a1d12221cf411c760a140278fcd06c200b45ab8f411dd238ec31783430c7a3da43a582b508863f764a18fd9928a3e163ad89468e970aa47d5851e850b3ba43108f84809f38ec7a08fd909160efc793804f0e961d3428c8b57089a3ebc06f8fce809f3f347d58e3b0c5e18847a08f850dfa16b43a78599009e3ed414289b91ee60aa27ecc3590c423ba47ec874d0a323f6e212839707813f667e68f851faf16b40174fd591ea238c13682ea9fa7088c01044438aea250c385887713c2110a7e6c02b16ae3e327c2c6fd0a3614640278fae9c773d047c2848b1f3238ec79380e901c23ebc28c835306ae3f2c7e68fd18b7a003422f845107723f3e63880209f8f3f1c7e6c597005d3f1e2ba8fc69f97169c0174fc98b2a3ef27e3c3a51eed3ebe1cb800c9c773e147cc8faf1c760d827e2c75b12893f0e15d88e69f8300b4126823f1f793dde7c18f6f0e8a226c4268a3f1eed38ee126823f1c7600b47de8fa11e4e3eac6624fbf9f563c9a71dcf85091600b471d4fbd9f6a1b8a7d7cf851e4e04e47d78fbb8b5a1d3c2cc8fb99f6a3c3c0174fb785a20a8a7dac42b08e13ebe7c28fa98916329428c4f858e6a3e127c7c1a504453e167a08fa91f1e3ebc1ab8aaf1f1a0d0c1d2863d0c9a0f141e48497005e007c28c8597034615d47c24faf86ae2abc7c68343074a18f47da8faf005d3ed65578519092e0f127d9c99b17bd3e3e126823f1f161b8a7bacf8f1f2e1d1444d8a3f0e163dd27d4cf411f522abc7c68361155e00bc7d8c5ad1dd214627d7c5750b2e3dbc7b087451136226451f8a1d0e12241c49d8949129e3aa44984fad9b1a1cea7d4caaf1e823ba47d4851e9f5701147a64fa9805221ba7d1c72106d617b27cbcbe112a521be1e283c9001221ba7c5c42b07913da611f824d1f3626e27a0cf411ed23e640178f8b1f4617fc3178f969f4f064c1114fa5913628fc7bd4fa39e823da47cc802f047e093400583c31f3710ac3714f8b9e823da47cc802f048a09342458f8b0bfe0efc33a8f9b16ae1464017824d047e3e7c7d0c5d50dc53e7e23886e29f33050409c8aac9f173e2c7cc4f9b8916001c7cd4f9d89d216f27cdc4b71e9a3c9a7ccc0291ed2002c00383c3003a03ac7934f8b8c063e427b4cf4100163e2c7b485ff0c5e3e5c01780e7028214745ab840307813e5e14082491f2b07b40ba4f9386ba0d7c0174f8b9e823e2a7c8c24d048a19d27c7c849131a278443f87450e1625427c5c00b078a0f042ff862f003a10947c58f8d828204e428e4f8b800e00bc52980eb048a147c37d81749e9b04140754f4180563d040168f4d06c13e0e7b089511f06254a7c4cbe11ef21d744954f5991b61d744734f4d9e9a122c7a0802d0056001c2d689690a3232dc1fd845901d6006c0fc8f5894d709b45354f5980160f0c31785ff0c923d5c37a87509e9b002c7a68f5895032a043844f8791d611d44744f5980563d040168f5906c13e0e3b089349eb33d04015800b000e3d64075801d07813d167a289009eb316b428e4f41805a0a047a08cb705fe3d642ff862f0c923d5a7accf41196e0bcc39d848b00160d0c1d2863d1eb20f0c2128dc11e7a14642ba85971f0e05dc4a389451f063d54426861d126d3e1e24585190b2e15d46e0864d196e0bcc39d83430c7a3e165eb8945128e3dfc7c1c89b0e8a3e063ae892c9eff21347bec9371ef33d547b5c61d17be23840c188ca9eb33d0465b82f30e763d6422b8dc10c7a0e947b585971ede3d842ba83430e8a226c4268a3f1ef13dee608870a9ef31cec31e83a51b823dbc7b08f778e123dd64a4893b17be253a7b9c3690dc53d867b98f61129d3dce3ad875f12653dc61668d129eb33d04245800b1eb214627b7c95112a624d43b087091336) (q (ReplayFast.packedGroup 6 0x1ae47fe86750dc6099412f81f4975b041c5d65053834a1d2c2458f270c42013c82985ad1f6a41743a486e320bf097c017505d8dfa2d14083810306fa1b443a950538916415428c474b809e414c379905d0b5a1d2a4d1c70910ee29cc4818a81166a015482c85390186268a82ec6f30ea936160888d84a0b7037c0065059921e14e447d4b199632146282bc37906fa0b5c5c2505596ae3cec2d68756a0a73f6c1e08519085616b4828c02f1f971b047e541879e16061a4e3c9c70e15347648d890b1a3a22e2827c5391259413616582a49ec73d2c1a48f62a09719cc1238678a0932594477504795ae23c2822c919121223943e288b6a0871b140f28674a0830394006503f83320a8281ec2a3038a0a9a65cc47519713ea67d48f27153612da79dc45916ad069679d81a4a017402c44d4fa780f201c44dc80211f4e003281dcf83000940e618982eca06f135c81ac043001940ce25b902508123ff47f690309ffb180c0f78674834b3ff40d24fbd8c0607a433c41a5834a193c80a801d003e10941e28fd10a3e40945d28be3000e3b1c33b81f5096e00b412e8fa11f793dd606d80e51eea0082818c02100df01bc00650258a322a6c28f4f7590420032731c26b1cc5069679d81a4953704ec7d541a5834a2a6c39a41a5834a3f442ba83a50c7a251c7b4902494bb23d449d8949129e19fc56b8a5d17b935367ba870b1ffe21e44258d4ca0570afc465502592861c2443c8877109627844a28d4d0e89408e4a1870910f2212c49b894517be25027ffc34911ed35361a48ffe90c7032c4318d4c9f2f24fc4a689531f2e25745a6502191ee253c48c88b704e60d243848bfb12d6262a7ffcfff11dd2eae1398349170225940958787147a0c5c5d58972950f25445438f969fff2f7c4794fe7869223c27e8cca5078610c428c41a59e76069254dc55315353f2e12f86e29f832e141be474f8a922a6a3a5cf15005d069665283c30c9e10ac2188f3d1a7e00bc360825d0dc5013e3a586470e9e1d2c7ff804f1fce3ae4259800b0c9a0c8c7e08f6d034a3f1e16782a29f83013c7f38eb90e9e1d2c7ff84971fde3fdc1cb83951f8e15247e08fcb0aaa002c0048fd120553f1e1ae90231f8e269c229802e9fff1d2c02784311b513f2e7e589f09edb09ec8124da98c8e0f0a3a5c74f009e1d2c6d48854847f091411f82228e973db4317874f1ffe125c7f78ff7072a0e5c02784310e96153c01090212057125c29082ff05e6088c36d902a8e973db402784310e9e3ffc1cb8395092e3fbc7fb83bd2062192431783430c7a15cc7c180e1022614847f485750e9540c624b835d204600bc228846d0a4204242b94fef87320e5c24b86791f22255c17f85211faf05047f74fc786ba3f5a7b6cfff07320e5c3a7804f1fce3ae48168fff1fce013c75c855307320e5c24b874f06860e9431e8ff706ae193c13183531eda3f1c382852105fa1bf27b6ceb906460d4c2a985491f063f2c29082ff044605dc7b6502f85762372816c1eb0cf140ae1118f0f0da21184017502386ba0d7c01785ad0d7e11827ffc04f08623ffc80ac64907853fde0a08ff6956f2adc4884fff809e40542a9854920463e0c75c81fd09661d3c2188523068618f47ff862f1fd20c8c132822303d6251c4a190299ef621e443b8a1d13c225143a18745147a1cac39788df063625048148583125940a63428ed6a04f33e4269502585020692811c3570e9d3fce48c88e5178222da7f4c27b1fe53d0603088b098170b7c1c046ad90aa0cbe19786ac8e9f013c60586211e823e447f486470e9d3fa60058fe91c7540660a0802e8e9f013c3a7848b15391d3e02790150a921d3a7e4c4ad15391d3e3a78f4118161884317804f153a12cc2a98fc90c9240627e4cfb90dea352a3a7cf41181618840278fc90a1e1d3c3394fc99e82013c71d8fc9203f152454e4fc9809e3d0471d90151d723d0460586210d7219cc33a8409041e3ef271dc4971c753ee637e85b91f7138ee004840b1c753eee00288f89e833eec7a0804f1f92407a810c5970ba63c3c017501f82823fe41b085bd049a08fc2e986e29f933d040a085a7005e08fc1268fc8a03b153c0104fbb9e8205047dd4fb984fe00327a0cfb9092e0e5c7a0804ea03724246f98918a00f044c08a82a69ff300ac8034fb99ff2013c80a85530966302c2a4848b0c5e10c4324864720323e946a583c704fa3ee280ccf83200300144784ff9809e302c80a848b1fee154c75c84b30aaa152431785230c7a19243238ff91f6a114c36d802d089a1d4429086f501d6352c00381fb04460c344a18c112002405e49687611289400680089449ff33ae424583591ff63fe280aca9d009d404e1b585eaa023206457450018e5e402c4474fb99f5e1482605c04f1f7240040a0850f18163ffc7f78956a01728fc804c70b12853ee60278fe70a923ae47dc90090282402c807c5bd08a2117c638500d93720a8a805d0090b4e05040278fe7005e09342a48fb518e23ae2787c24d1e1d40267f38fb9091640247fb8360a013013c7f3848b005a2d5c7a08ffea00f00b41b0500589a616342904fb9809e3f9c2a4900102821d3c2d68fb8a0072a1c5ee50019fce122c0278fff00120e5c71d4fff809e3ff621883c29ff71afc6384ff9805e3fde015813916ae14827fac709120e2ba448b4fe7809e) (ReplayFast.packedGroup 6 0x327afc1e702e92e3e24583c50c8e122c1e2862f09322e3c006805109163f6c7af83c10856124437d86f720b22f3a5c7c499001a124424581a50e6a0e9431e8b8f1eca328a5c7c48b078210ac31786fb0de61bdc028804f1a7e1d542d6823c838f07cc18541a580a2013c13d81a5038e10c42598eb91b7a2e3c7f441c7834a122c028827b038e41cc83a84b10e361c541e182a50dfa007c0b5864d034541d60d2848b096e01c400681c700a20694245907320ea371c02784b71fa201e45fa907702d62f5a83bc27b0dfa1c5c5c35075834a071c027848b00a241cc65283c31fa22e9400f859720ea19340d18bd6a0eb09ec01781ed1a6d41ce13d86210c5e0efc37e87171b7d3dc613d83211ee141c66e0800c838f069402881c7096241c413d8ca51ba2193c006818f209941c6317829d877e3fa20e3c1a5091612dc038800d00a20694245804f1b8e12dc03c807120e241cc21285190026193c5d2842b04f6063c14e845f06420a840e386e2a0e709ec839507184f6188431783bf17e636f4838429d84f6063c01781ed03660974181829d039541ce6de802120e30c0c837c1e70019069654e81a4a0b3165c11e504f8de614620d2c1a507893eee29c89049f2b2f7c4ae8ad0847b00bc7928bf1047a1b8a7afc0e70b361472792cf95005d0696028804f034a18bc1e0801d1ba22abe13d83211ebd1d3e35c8f32834b09ec2128aaf1b7a18bc1818b131fd203a42b681e71f5d01463a781a51e4a122c76b8fbb1b52329400e801f0862407c26f87150a32147c5d28be30b7a001c028802d0d76413a44bc02d112d413e0fa8676a03f122c81284b6a0171bd438b900b043a0a8a3a7c1a51e4a13a46628ed70e9e122c6529024a0171bd438b82a49fb3122c8128f2716ae00ac7d54fbb809e069437f87551eaf1d4c2d785ad13fd3c961e28ed78c8e0692698c22f12052f6682c8918845f413c4a241f9854e0a8416a807c83df1bfc69841a583de06942a98a9c834b07bc0fc81a5203e3e0a0d2c1f903de10c40d2862f0c922a742598549045e4002596cd4508c908be4dc8f2483f307bc21881a50c5e188402781f9153a122c2aa84b31d72192423386c10d721afc117905504263acc3aa85210dea00bc7ab9040845f09941be8379045e104c507c15105bd119e638875708a23ed2209c6c1153108be4dd82cd0dea2fd43aa41f9a03e07be39a822f034a18f40f781f90c922f644a183a50916283c59689471f0612fc8008f1d17f623c44a28941119224b44588709069209cc43c887f10ee28743f987db13c21f946588787082625940958a3d08ce3b5a507c9471f763d8450789429f77250c7ec89471f7640cc7bd8879147e287447889450887250446f834908853eee4a38bfb0e1221dc3f288f1122622c4693c08b08312f660d28649045e18bc31e8d2712862f647ed906d1f0612447dd85750a313eee4649047057e402a5ecc3a51fb641b47c189511f763bfc5ec506d8922165428c4d27845e0e9431e89471a4e3d848184a0f8e1221dc4f08a0e9a4f250c11789471f8a18f411781a50c92251c1e0842b03f2013c5e785750b2e00bc12f86e30d62278c15a8d2717f52f664a9890b126a14e4384887913de28742548bd90e5d419e36d837ea06713ac6e350319e9e21e44f789451226240c6b6892ca043252c48a892f1ada24127dfc87915d93d4622d83d4965b3efc5964bd9861a01541534049809200320fcc1ef045e069431786210c7a00ac5ab864903f2122c5d24a0f9eb6411a0fcc02b16ae2f641ea8f4b141e00a41d283c1003e07e40db8f51001a039428e85750b363e0c65189431fa71c2443b8fb993c2411a7a8c1750df62e92507c491141d3d2e3798ba49d8b23dc476853911d1328e50c8f5097b304fc5ec4c479e9625425ecc1370a392866623890a83df08bc0d2862f0c42013c32481ef09160efc6b48a191d8a19d47fe8bd9155a328c7da848b1ad216f47c18ec50cea40cc26586fd1dfe400250cc1a50c4207bc24583bf045e1924317804f17563e0c50c8f75155a16ac3828fb9200128665d58f83005206dc2458ba51ad20f5431e86b10da219bc50c8aad0aea04d41be837f13720ad4002906711e928667c180e5026e04bc7e9800d06fe26e40ba82b505be001437a8a1911ea23b447c88eb0afa278a651cca318e2084c1328f638bb20df2651c1f52062097c7d084b697b3416c5f981e5005d2eae2cd8aad1eea04bc4d1c6cf0bd107be0d28649045e188402783a50c7a3f6c1e08ca30ce619e421586b10da21aec0f7906d20de2e9423984911ea23e0c208830d1e5a268c28e8575026a1d041bf889b11320ad41668a3f143a40844818bd90a721cba4d1cf5109e23e0c00a80cd026e04bc1bf82b5059a40847b189a30e1221e443b8a1d0fe627843f2872f20b215f45d54fd39eea036c3378fd2a0df0df409a812f0a3941b62cd851d025e17a2835c0751e0935a62048d68a0d3079412bc2570445048620481209ec73d8c47a4bab975623b2833c9e3128d41964e985c2a0c7041c5a250618812165c28c50538a36147c2d68b568e97244c175c823116108be69f874a83bf0bb4175822f03bd34fe2d7802b009e1d543798d3f0a3610945ab86b91ee91d2e027874b0916414c2cc85190b32415482ec6b90ead414e3a5848b20a625a47da81a50c42))))) (q (q (q (ReplayFast.packedGroup 6 0x341a707c28103ce0c2a0d2c8350fc501ee03d81a5072e125c28c4d8d89d2179a59ecf55167935fe2d38f349a9b165c2cd802e99333eec4974be384f60c841678a5c967b213430c893694bb0c0c11d83788e2f232c48a88e1120a35fc45942578c5e0eec11eced304ae00820d9c6ff1ead06960d9804f00f6002424b8397034a191c11e83c9003a326211ed01f0e36147c5d68be2834b1cd411e81b30c9a191c03d8399072e125c02783a50c7a147c5d281a91eaa069438b8b3d0e361c5437e826904f60bdc4a28a5d1f1221243dd8f811a9a286252ec9450e3618f452e8d4d89ce2e141bd4b3d836601ec1cb8497174a06944a38b3d047a405259ec23d0366191c03d8397073206a438b8497174a193400583c9003e068c1ca8009074a18f45eb8b3d0e02382c26b4b3d928a29767aa8f7f111e24dc4818f6b10a227e48108ea912591c5e03d81b3092e0e5c5d281a50a3e038411e83b900421c5c26f900e8e2f01ec1cb84970a3e03841dc81b30012013c38b84b690df0bdc7b682228e2f008476982651c1e1c5c1bc423d8e6a01ec0d9823d072e125c2cd864714ba21bc28f4a5d89d2407a11ec07b072e0e642cd8597005e412c2ca804f036607bc3268647092e002c1d2863d0a3e038452e85d7047a0f2400f81a30bb215d412f8bd70dc61ac44a38f55128a3dfc44d8747167a24dc7b58903109229cc6a68912967b3d5449b8f6b10921eec4818475122508f611e800907722cf425b4d4d855a1db259eced31c1e1bd41814a5d872e125c28f80e10b36165c0178647073229747c585ed0e2a1bf417b8d4c94bb193400584e9077217b401081b50db61b3c5de41b380f60e5c24b851900f60e5c24b80090366297428f8ba51f59297652e81b300f60e5c24b8009009e147c5d28be31b1a2cf40818d4d1f053b0e1d290229ba315d44a18fd3128d297652e85990b5a3ed403d8497072e2e948284a5d874a013c03d81b3092e0e5c5d283990352147c0048d8d17c6040c6e885751a9a0dec31e8a5c9a9b165c69f4a5d856a3dbc6a68a5c9ba30ef40048397092e147c5f18103174a36341d2863d20f234fe6a4802e8367369c0d94b8f91aa060c45f41b380f60e5c24b8ba503663f7459ec5ad0b322cf20d9c07b092e0e5c0d98599174a16b459ec02f10a73ed47e543c59b7a0c0a12ecf6d0605095e0f18256847b08ec42941b3878a01ec1cb84970a3e2e941cc81a9036603842ba83a50c7a193c7b7823d061a3d9c5c7802f1f6a097459e4b8f874a41e454383b904c6008211ec63d074a06cc32780e1009e08f401083b920f200bc12e9056847b098c543802f03c608f41114a8788a2117c37143c580f60e5c24b851f174a06cc2ba8597005e01ec1cb83990352125c28f80e1009e0e9431e864f04ba0f144298303061a3d9c7be8b3d08563b4a429c1e3048e3e6c01043c58c9e09741d2863d05ee0c04543823d044600842158b3d128508f60e28378836703841d2863d0c5e0ef41dd802120f200bc0f182590646088a0d4c497174a35a4825802e80f72e3c0d98ec300a206cc5c78d3f01a22e9403d81a58b5a214a03dc051171e06cc0d2823d0e6a34fc0688dd1001a0a0428f80e1174a191c3268da9078a007c21581a91fc601ea80acf8112893f8e2cb8f9d928a3b267c08946847b1cd411e485384b600ba3f1c6210df9096e37f8b6a847b40540d281b304b60c341d2863d0c8e19344a28f7f111e41ea03dc23d0de2315c03d84b716be3e7212dd01503662e3c02881a5009e1cec12d8fe320ea0a04764425b81a20e9431e86470c9a0f1482c8281060605cc37e8715096e015446488df126e096c0c1885304d60adc3f1501583662e3c69f8ec38a3210946d44d3f809e01447618d3e9e7b0c0433c4d3f8366191c0288ca520b12fc64c7800c8367013c02881b317e234fc761cdc10a2a071a5a3c6f90a2a2d1a69fcd3f202a109482c4b8d85022e3269fc64f0c5e18845f881b3171e01440278d3f1d860a040f9816f02e93b0e76185151eee0c12761cdd1174a3b0a69fc62117e206cc5c78051009e34fc2128515038e3cf47bbc28300193cf669f8515061607ac19280209a7f147c17c8678838f0a040e34bf1971e146421290151a7e06cc0288b8f1dda07ac28d80e70a3210240278bf1060629a47b68ff097e3263c4cf821d001a180c6008bf1005d34fe02881b3171e3bb40f586210cea18bc7f881b300a22e3c1918eec83671cd469f81b31fb934fe69f8f3d144e0f1279ecb8f00a23cf40688ba50aea06cc83982811a7e013c1d2863d20ee0c0c0f6802f0b4e165c7b78f77128a250c384907d165b3d54384887910ee220442589e1108a24dc3a0861917be08dc3458729122a2cb44975077a0ee40542158d3f03663cf42ba83a50c7a0c341338f67167a3df283ec879143a41ee3969053926e3e5633f8940967b1b8c3588b3c9efb24fc4a68f9512a53cf669f8b8f1fa1096e7be8944836741cc69f8b8f00a2013c82980e720ee329479e802f0d8207b40d9825aa0ef34fc3274f679292253c7ca893a9a7f188431790730c9234fc0288b8f05021bf47b380d1174a1c14140906d0b4e41da83cc5a70b2e40c269fc051171e0a0469f8f670b5a166483bcfb504793d9e140851920ea2d5c0f38f66a0eb146428d842501c20082839cb8f00a23f8c06890599ba2) (ReplayFast.packedGroup 6 0x129425485d108f211ec1f180ad116233ec0bb81bf035a225205ac947128612440d28f830c92013c31e816f131e146428d8dfb016a2cfc55740b589221bd417e899f09a2136c27c80b5016e0dea557c63d034a3e0c3248491009e2abc37e4e0b880a0032557cd31155d37ce202802e82df148c3848879143a2514397872b061a082c814834302de1be459f80e9060905be605816f0502391a605c01f1cb505be291870910f228744a2872b0e5e082c8148343061a0c140848573003e10441a18f7b10f22874291872f061a0c0c416830501ce1cac105887713c2302c0b78f250872237c496831b175235761a7897298173dec43c8a1d0e561cbc1058881108a21dc4f081f7044a237c496831b17522dfc4b94aaf8de21bd431c8f7b105a21e450e89450e5e1cac186820b06060d0c81446238a42109c6de81e796260c2412281f6834b3f740f3898f0c9218f43118bcf08de11b41cf80e1004206940cf8aae8c47079c4c78649009e18f4248906d0a3603846f98d5d04f6302c3118aae9abb41b46fd84910a36357467c84da9abb1bc437a8639128635744a34df389ca332a6aec4910a36039c070906d1ef621dc4f08d5d06860d4c3a186b1005e11b41fd8fce9abb20b40bb8303061a25b446f4d33947225ca605c6f10c72067c0cb802115b30ffc00641e79fba152c2a780210c9218f40f381a504f6067c6df8cfb155e13d40748ad91a0e30262369012834b06941a1835306aa250c4a38c110e1621dc4f087430d6231c4236802e83cf152c2a780210c92013c24881e7181209ec0cf89bb155e03a456c80431aba1482604c4910a96153c0108649181213446fd852101d22cfc37e82fd034930262a5854f0042099476985dd09ca302a0f3c4910a963b4c2a780210de21bd431c8195033e20b40d2830906a603a4289800d18120e8a0f1c4910a4203a40f381e3001a30261e9807a977b08741834b3f8bfa17fc0064b2d859e211a03dc497005e039c2904051920637cc489404f80a2013c7ef807a8c431c0426d404f809e01ec2188051079108f61098736809f2a5c02741218a9e177466d8020809f08f476b839702420e543108ea3092e1484004807b021203ac09780510a46013c1d2863d0eae1b441bf82b51286244c80889028c4308f476b8397092e0484290800900f60424075812f00a210c40108395001618bc310804f165a255c4b886d104260df2596c521021203ac014802b086200840fd86c7165a099411189b9167d2cb621881090ae600842c684d31443176c638432f8e0239a212cc5df06f908f6028812100f610c402786470c9208f41e08755001636c423381b50212039c01780210d8209645de423d80a2048403d84311fb60f040048497072a1484084802114420cbc11e4a218c5e3fa413d8dbf00fa02fc3f180af09a61c1211ec05100f610c47ed81210782125c29081090ae60084324804f034b0994769837d06f2056c16f40518242013c0288c3900a2048403d84310c8e36a40048ca50a923ae42aa848b009e14840d2823d01d600ac0148fb50d8e31c21e2cfe904f608441e2423d84ca3b4c1be837905b62e120d2c0510c8e329424581210a4201ec2188dcf1b523ae4027895712e2412c35d86d1042600bc097837c80a3069403d80510aa6152475c84b30aaa122c0908523009e1d5437a823d00120e5c290864f165a03ac0978c09144206648264a218c9e098c1d2863d06fe0df415a830d144225144a187610e1e24ac7d9892e944328847b34c098d72255a596c04f024201ec2188051047a0e5c75c864f091614842a48d3288cf1afc3ab423d80f610c41e1805180f60ef42a4804f034a01443178eb90aaa048421887551b62039c233823d1531069603d85491d721554256848b024210c40278b2d034a331c60483970a4240143278d3384c63b4c82b4b2d80f6154c0d285491f063ae424581210a46013c1d2863d18120e5c290864f1a663e5c4a289430e1221e443b8a1d13c21cac49b867f125e24542be8b2d14a934ce13289710426415a604c07b1d7210c402780511da63964182830301d241ba0d2c07b1d7210c4027862f077a01440d2885384ca3b4c11141a5877a3ae4245843103ce06946d881b381d200320d2c1a505061f8a090c07b086204840d983c98c8e0f220d9c12100f610c425684b303661c042d58da90012382c60441b38242013c0d9807b0a923ae42878431009e214c44b82651b9e2a1c7da85bd18e204d4363837d042619e2429c07b0a22013c1de8eb91c1e014212bc37d1a660de2090ca9704ae214c6bf807b086204842b98115021e013c6a44dd18476091c37148538242095c4298f83074a18f4818425780f610c4090825707912cfe3828b3e84af166431e82571fba374212bc07b0a9e3cd412b8d4c8243048403d85531e6a15244298ec29ecf238c4a788f506263d9a761c3bd0c7a3e0c7614f579da60c1a429c5ad10a63aca510c70914422512596cf831ede25144a18b2d1947288438441219e6a0e64005807b0a1e10c41d2863d12ae25c4090904b0d6235346bf802f1eae328c74c801b04261cdc2b94ca38b5e15d429181eb10aa3e0c65187411136206c51f8ff49ed7406c4a74f579e6a01ec28783992096048401789711d72083c1098135009e0df279ac07b009e014421883c10a223ae4707ce0f1eee)) (q (ReplayFast.packedGroup 6 0xc8c10a8302816b02d4316867d0c7a1a3c32486a50d46298436b86d501c23b4c0b781a504f63fa44b387fd00f20d4c01785970b4e3e0c4a388951285069676980e11bb205041a981a51d7232dc01741a58aea18f40d28595070a251a0d2cf83034905be76980e102de09ec7f48dbf200e259c08582b50a360d0c2f484911f06251c4a18a37150905be0708db31c56146c2488bcf02dd38ae291810f15b20e047c182b52012383e43c8a1d1c171cac4a24dd986f20df40aa82de834b15d431e81a5128d36ce75c8aac9a5b0d5c37887550b5a16bc6d94ca9809e18e46548197033e34b405a832104f6079c07480e11bb20084774800d0dfa0ffc1d1870307b132a602786390c9202d465481a1105a0d5c0b382810616039c704802f0b5a119a704c6c104be093a654c649016a085c10e819506ae32a26ecce0b1f6132a641680b7060632a409d86f5150e36ce5b5802e9abb16b44ce4405805e0bf420285209a8b1afc3714d2d809e18e405a8d2d033e065c1908d449a93039c20987569a8b09ec0f3851106ae0c0c3ab86c103ed34b632480b5105a34b46a281a10502352408a802106ae10b41858fcb0a222a660738a990ead3526140835706053516324882d016a085c10e8195181632046a2835d06be003401786bf080a1b8c2278c1e9a8b20b405b8511195134b6324882d0b322b6410e835719530c0c37a8754816b02d4356c6ad0e6928de7ad8a3699030a0c6ec4bbd9d7212ea589c4970a36146407083ff004121ee29183ed0a311436074898f1a0e0c142908eb915b20454195c4270ae502d605a8946816f20b45de81a0816b02dc05a85fb0c92013c43d827b0c72067c58985ab0ffa0cac6de8f3308061b3c21b87050a1a1bf243dc5fb167e0f2c43689710cf214540178141038e3ddc18540b7928602d42fd804f0c7a02dc31c819f032e21ec7c18ad9131e3784006487b84f621ec774870514912c4e2fd8b3f079600ba43dc4910e1221e450e8b13128902de7e280b50bf62cfc1e58649009e18f405b43e386861ac443d40b78bf61c2431c882d0cea19e4358887b068600bc05b80e70df60c2a05bc403105a00bc07380b70a360f8c6cb8572967f1af46964b139dda148c13d85fb07961cbc1868db3005e039c1aa8b1295b3152c80e4aaf89ca3a123efcdfb09b50f2e20486bb0ce502de0738bbd1d1102d64a380b5009e18f405b87df12863da41e5471386a635221e5c575112a122c4a2870910f221dc4408a1d13c22114389892d0796267a44ac27b050e15d417088950b2e166c4a289411206244c7a7802f08ea21e443b8225147227bc50e89e114e637bc3a087450eda0d0c0948d5b0f322abc05180330a8625cc343872d061a0b3452e403395c21cbc07e803300c92abe48984750e951f7e05b80b512863f14027863d0aea0e1424589450e1221e443b88811282237c50e89e1108a1d043a2823706861c4c49687830796046425a84bb0b7a13dc05f845108ae02f421b8ed306f51c4e2ba870910ee27843a086b1091615242cb859b096a00bc12f8fa0870b3da44a1870910f221dc4f78a1d13c229cc3a087451282251448188df122608dc35984750eda37bc09483850a8625cc2e3c31919510e16570872f00c60c644b940b7816a15d4324804f0c7a16542d385ab1f061c4c13d8aaf128608e424d8595092215d4303870910f221fc43b8881147e28743ed89e10f5221143a08745046e02dc3598945119224b44588b4918ce0b2400783cb0fbe0e1425d897300aa1a1c05685c70e5502de2ca85750922252c49783cb096a12ec2658071016d2abe31e804f0c9202d42ba85950b4e16ac7c18713050e0b844a188958e1221e44408a3f143a21144a28903125a2d241178e0918f61fc675e872e8e27250c0d28491128a23244a088df125a00bc16282250e1e278c43c8877110228744f088450f061d141e58129096a12ec27080550e2622c2311c3190e5d0f2e3a28741046e148c75c872f0b9607f471f41a592861c2443c8877110228744f088450e821d1411b88df034a2514481892d0f0608bc64041a58e8a1d0411b894b120a24bc29c8e411c1102d64a381a5016a122c324804f0fe20f2c3118895133f12d471584ba8797250c31e8f83128a122c384887910ee220450e89e114e62114464894111be3d6c489892d058a28dc3a083430d6a1e0c0948d450986148c37684b509760f2c27b80bf061a02f41bd47f1816a013c3f8899f0c4709ec245800701d2263c03886230aa2067c7f4499f89162254556851909762cfc31c819f032e2b642b648959d72067c4cf47f1928602d40d28f830c92013c31e8c111ef621e452288df04d62abc556898f0fe22252557cf7b10ee27844968ba9128a21e450e88df1762250444088450a463ae43958b7f03fa1a146ae90288fe31fc402a829302ee267e59f8638912b18f47c18f7b128a21e450e848b009e0b7c5d18b850976148c75c872f03fa0c34814834306f513e66838eb887c72ab418381bf843a3ae20d2c0b50916013c2a48a07131e12d425d84eb09ba2e8c13d8705016f2cfc37e40b58c9218f40d280b5016e05be7b28946816b0694324863d016a02de4a38f8312861c2444088450f5221dc4f0887f0eee21e450e89ef050e0b844a288c91282240c496822f1c120afc5d4872f16fe1a1475e80fd01f6) (q (ReplayFast.packedGroup 6 0x21e450e81e911ba2c6c7138df10a8236820f4c1e504c6007c4be89b91bc629b20c5c9450aea06940c5804f1ece07a4556851d0b1a01146a9458d955a3784131801b009e03ac0068139025e06341bf82d71b36354a28ec48b0a323784131801f166219bc7d38d5283d315d40d2818b1ece18f429181e90a3a1c22250c8ed1636236a0f4c01f033226e458480b503ca122c131801f137207a42058e3b20ae14820f2c48b003e15245038de117563eac6c9418b834a15d40c589450c7a3d9c384887713c221e450e8c0b1bc2006c24e84a1001a126428d85190b1a03946fd8ec717a6079433a86f109b63aaa250c26310420634358830d0e5e2594762449d981637847b38263003e07a424c851b0a3203942048ec71f3d07a600f89b9031a00320c5c63d128a256425081a51ece18f43848f7d003615d431e84fb10f221dc4258a450fe607a47c484990a36146483080cd0b1a03940178dfb1d8e079433a85ef0de2136c73187bb1f0e062c1868b80831717040fe906902ee187430d841f093a23540c590649f1315d46f0800d0c0620841e586cf0d7a3cd42f441e99bc2098c00d872f061a063400684990a361464830858d01ca37ec0178ec703ca41a433a8e6302ee17bc37887bb09b63e1c58d8ddf11a906360c681e904453df62ba897d8332098c00d801f059626e41f1898f20d20aa45e9807c894306947b3863d094225144ac852304c615d431e872f061a1c2443c887713c225f4300840b1c760f2c825837d1e6b054c017497d84c6378c4f782630a461cbc186898f0aea0df41c08343038a26b483483611ff21ac44be83d50dc6176c26989131ceb240c46f8abd1161378e0a985df16733b1c371498f85ae20d60ad83808a2f1804205882e89433d9c0cc8263003e26e428b82230c0207941e584a08a2f0664131801f0aea26e411181e903ca003424c828d0a421024250c02f07c7054c536428d84fe3cd20d2c5750c7a0a3434a8bb501c21c2443c8a1d128a19f4395872d0a460c340d2428d8aea02d47b3863d1f160a3449e83e309163bbc3848879143a378c25043e3816a0a3449e8f670aea3e2c027863d0e1221e450e83e31e8a3d1c3978491061a1284776851703e607c40068e7501d215cc20185208a2f20d46408f890ae5128600f81eb09410f8e43b89e110f2287449e8f8b1d46145c56c83e30041145e7c581eb0a2e1284291898f0a36418400680e71ef90a362ba8f8b1ece18f4146848b1dde07ac4a2870910f2287459c8de38a46263c5568519001a039c2048f7c9673007c250c72f061a214c640818d00190a3631e8b390e1221e442589ef143a240c4a2822f07661cbc25184a9061a01542508177051a378c46f45178df61bdc33a86790d62145c4d68343061539d608980e10a421024006850d8506143473a802e906b038408a8309190220d27c5c60108160f2c59f807a9d1f3a3c0104f89880641c27bfc0e10a413a1e13d8e8700412ce602785751ece18f4751870916722b640108de107c7263c77680e1001a1bdc1f14b39920625141d98ea303d6098c4b88b39131e00340c68852967307ac384887913de148c25186e916710f8e0f981c707c619d27bec603167e00ba59ccb39044605dc6ef4ea388de3a8a7bdc32904c607ac0cc82229eef124407482830a1a28b418585ab1eeb07c40174c018c060a046004f6f850614327b6c35306aa00ba7b3c0b50c9d3bbe75c8eee9ecb2d0c0104f4d8a463ae439781eb061a29a2598caad1bc22cc46a98f751e993d3e65882e29e6b01141534ec3976a3f3a119cdbd04f608ae182830301c23b0a114c22b135a08a411981bc9e4b1a4c0278ea2906718044194ed788421862761c1eb00413a8e34984031d0b152c21b4df1863637c257fc63d074a2bfc0274e69842238823f8cea50a722d241a587f09cb7150c69a872e8fef0ed43448618863b1dbc3fb87410e8a1acc171831c9c8f212c50e8e049357060c6eb487b90ae28745a6887b1355390626e84b49c7f11bc0104b3180e2354a542c2b5150a2fea1cfc02b0b360e7a05aca9701692a1603982a892ab122c4aa4993821214823e8ca45143a389c4e1867d1325110e43c8a1d147e0c4c713867d0fa1062e15d88d4816b251c4a18e2b0886062c34785fb0c72067c05a81970c923a64205863d150a1c145984bbd91061c3a598cee9166200325a1c48b16852a1674c840b080600844788491150a0034139834904fe037c036870900a621dc04180970fca2fec1584b4380f22ef2542c4911f062b642ca800d0feb037c28d44438886250a3e8c7f511360ba43a181d51685110e05a818b0d1e1924715863d1f8a110a3dfc31304da0ba232ac2c50592228a221cf7b10ee278447885fb12ca1ac4436867483173f744a38945088602d432486070c7a250c384828710f221dc51f8a1d0fe627843f288f11192250413982bf069204ac4b282af0f0e356c0d687bf03161f4432a872c8fa3250443b89e112ca09cc46482bf0fca04ac6ad87d10d6a21e43f98a1d06921e1c43f8777062e0954542878117ee383c2a088b10a4614f4481892d091640ca715c62b009d2a164a0868504e604ac4b28d5b0f01110e31e80b50c923f744a3894512863dec43c8a3f143a110c47848958d0a27d228ec879143a0e1639788f10626237a0d2ceed0a3a1bec335830882df) (ReplayFast.packedGroup 6 0x1d4c6ae8e7c8e9b1bcc37a89bb020a36143a6851a8e9f148c705428d8dea01cc7db41e59aba00ba0e4c5a9133106960d280b50d72072441081e50c9e099c371828d003a11c47748968851b1ae4410874f07c60ccc146815d14d920861ad85af0ead125e24b88328e9f0d5c70d82330de21bcc2018b1887c71d3c1f18020851b1ae441081991baa0f2c33a86732086084c205828d0019375616886011e3e366e034800c851b1264146802f0b5e146a287c6b90e9e008437884031fd61d4a0e4c1a5016a0cf435c8c0b1b36375408a810f14da072433a86730a1e1d5c748835b03c93756605874f07c615ca6cdc3570eae14444b34097812e00321f1c6f108063a520e4c6f90c06068c80341a5816a1ae42cc897d0eae1d4437886f5034a0f2c7c8867506ae26e46c4864f054207241f14d9380b60eb2685d0251aa525ee4bd873884872e8c793416d848605b40dc4bbf81c22efc743433d867a0cfa41bceaf1d71151e00c88370a8d332e0f98174995f042c08682a287271b8c1c98676995b1cf41c0815514ad02d605a894699570b0445c4c7b85023d7a5efc281061110ee0a0843a97b33db41824bab848a0c125aac26d0f752cc61918ed315b22eda57ac25f0d7a39b21f1c26712fa2eac53683e314a605640e580209557154c5558c350e6a295c5aa81071e4e354a565c4eb1995217e5d18d52816b2a5c7b480b490171aa419c873c8fe33b4c1a9837c8883212c522880b1051072e165819903950f9657a82830df90a2e1458a80816b2a5c05a43858d222b2a18ec12f005d062e2a682e6816b250c05a8937128a18f405a818b07ca11041c28f55128223c433f870910f221dc4258a1d13c22b543f88ad11c4e0c5c18e4441928a24dc7aa8941122619fc3848add10f221dc4258a1d13c229cc56a87f1169a2b446458101063a1e040be82890ec612043dd438587ca062c05a863d070a24dc31e80b5088225141708f5509f62504496867f15ba1c2443c8877147e212c50e885713c22d2456a8bdf0fe22b443a0831d075232b435a86b302fa1f1c40381dd07ea198a3f8c68b15ba081c3964385870a24da1f2c9430c7a20141f2818b208d11262a4848b096a354c03c8bb500422cc41318fa0888315248368ca510bd0f9631e8805128a11241f2848b031602d47b3863d0e821d1435883430e1221e450e8bd90fe232ac245826718f6110427b82d71da60ddc05e8d5299571d043588745068628745ec8c011eee0034300840b1bc232146bf4c7b8d26100c74d867705f2415a5ecceb90d2a3d32224c3e5031602d47b3863d100a112242fc54909163902224c48b0a921fc44be87410e8a1ac41a1844908811fc60278ca51a162ed2224c2671da60df42f081591d85110624584b487cb250c328818b016a18f43f889371206251446f870910f221fc43b884b13de28743ed89e11a0237c43a08745046e2f4c3c0885f0d6e112422083e497a72b543748dee92b30a2c25347f1928a25640c580b51ece18f43f8890311e21c2443c8877110228744f088450a8a1d043a28343046e0d345d5822f125a119439747f1850e18f4480870910f221dc4408a3f143a2784422874506862eac4958c7b0fe12eae4be8ace96c315147a74b098a8632ba567c267059626e41bc497d88de3c924acc9451ece07140c580b50c7a256448183b30e1221dc4f087410e8a1ac41a18c01046600743498f33009e1804751800d045e3ddc0284959850e18f4480870910f221dc4408a3f143a27844228745068608cc2088693009e3a8c3f8892a8317062c4a147f58a7a1a2439541a58daa1a540d28bb48a3b12a42518063159d071634a8f7a831702d449b8945038a062c31e851d0e110ca6194819904f60a822a2c68b1955147631e887912822874425848b093615d443d86b30a89071605a8937031602d47aa8b15038a25121c2c9450e123d540e2c90310f2212c7ca8ab88317062c5da86950daa19f42ba80b50c7a07142458eb91b66146408281e9994a354a0e2c575034a1c2443c8a1d128a147439541a595b2178c2f4815702062d8427a418b8316013c2ba81c5034a25120e2c48b1d7236cc28c84030ada354a0d2c63d0e1206940c58879143a07140f483850a3b24b424ec5391205110e680878083d3163402785751d462b64010849d11e2003430188df04da0d2422141c5831606942ba8f6703d2071428e84990a36146406f8eea8a3b16342ba892d0afa14745ec800d0922079428d8519027204bc20189b91079147643c8a1d0b1a1cbc186800d031e09f471241e58c060f2c0f2802e838b3d9c0d2818b10f228742c685750a461474397827f061a1fd420180210226071480347f584fe12642908045207907160e282a28b1b002c3008f088a3b21e450e85230e5e3d9c186800d031e09f4803827d031e3d0a0f4c04f0aea3a8c56c802103d2127624c87f483d315d456c8de1009e3a8c01081e9001a127436785e30bd2055c27a449d8c060f2c13e818f1ffa053c2f384f500e638b20f4cad90922146c083810314d9079635e8ffc8317013c0d286510aea02d47b3863d03fa098c0c5893d11de07944958f470e1221e450e8cb103d2127446e8b1b1c4e14f46d0449d8472004c0cc801f1372063483482cb1ba907a605a88ef127a3d1424e8b1b11b9079647781fd0ca218f40f289010e12)))) (q (q (ReplayFast.packedGroup 6 0x2f22356c409105d19ae1268b6e8ba304cc09e80c888930b2c0c782a8887f0b2c806432b8806261a019c0331285069636083590ead00ce0d280b50066112421f85ad0b5e17441958ca90d46298436480e1005e0d7476989848ba30a3401744498d421ab221fc1a5006602d421f832b19521b2422444f18d7e11261ab8756887f17ec35c868f1b6e3e2c33a805103e600bc209c35f001a0f2e24c8f6e865734b405a40518bf60f2a019c1a5016a00cc2d685af0b32014435087350e6e21542ab82190825014605a80330b3206942d785ad0aea38ac31e832b128a1c2443c8a1d00a239f40178d3104be1cbc395830d0cfa0df41bc8fcb059a11c400e815c80a31c24440884510f22874698805087c717ec35c868f07c62c6433a8ffd18e23f2c0fa432b928a122c2cc85a90b5e16b42ba870910f2220450e88450656267c19e8eb90aa22984132841388e2104c371432b891639f402885231aa612d427b80bf017a01d40fdc37f06f609941a040518e561124017867d08c63f2a019c1a5152a06943248e2b016a18f401987550de21bcc38187570d921b3c36086d10d7e18e40fd89450eae1afc36086f30656128456c8051043a10fa250c51b063a17a2195c1770de61c2443c8a1d09420cac186829b0e5e0dfc291831d0a350cae1be8379059a2e1428d8521021e0caa250c70910f2291450e8e63182224b4250872f051e14e446a44a1861a12820fdc3c7128a18e40fd870910f228742788aad1aa612d47d58ba3025e1f82278c523163a1286017837d141e0de21e3c549140e354c2f481fd825e3eaa0fdc19f1d72267a019c945016a069471581fd03f60724019835b06b23b7c06fc051179e1464237846d0cd5014656c86a504ca28d4017403383f602d40e48343034a192431e84f1078e0d6c1ac81e50de61bd4019851b0a323eac6f98d4b033e065c00680df005e0fec01040338dea1bcc143870910f228742918c0b0e5e0c3401982b517f61d3426c8fab084e1482019c70910f22874395872f041621dc3f2891313de240c02888f11a6a107c13982b113161e143ce8032878f18f40e486491c561c2443c8343078e30442508ec5168e237a250c70912260d641ad8879143a27bc00a872b0cfa00bc35f8d47094214621e3c70910f228744f780150a46302c395867d06b60d64489802f0d7e35746a386f10c72068400383c70a42128622686e31ee60db46e48e74847f3d0446f41fd8d721a3c58a41fb834a38ac24d848b167e15242aa8eb9128a02d40d28e2b14c230bc29181c90c9218f438488791102287452288450e5e0c340fe819f0c7208fc37885ff0ea207ec7f841fd8a461cbc186872b14c230bc0fe84a104ca0d6c1ac8e63122600bc6ae8ffb0de2118c22686390892174429081770afe051407d83c7070200c416f80a302921edc3cd876900ce1a1455288e0985f1ae458a4b478fe61f4453586f7185d2cfe5568d5302723eaa58ac5fb1f2219d44c9cd890c7121ee05e87e1817e0dfa146c28d176a03843f0428d83e21b041ae8b3f051a19da3efc4090fbe264c4b4423d8d721a4411e8750834b06944a147df976a0f2a12bc1391361069649b8257016a07240d2887b152e25042cc863d0e1221e450e87df0a462f3c367846f08da351c41087570a320d64335487b952e02d412b863d0e1221e450e81c9034a250431e8903045e1f7a12bc937168e02d424582570b3215245038519194a21ec57fc3571a9121ee05a8aab162a21e443d894484af193c5a380b51556122c0e481a51eaa18f4133870910f2212c50e8aff04ae0d5c4a28b4d15a2148c1868379096a0b5c27b42579556251405a81a51eaa18f4384887910962bfc50e8267168e2d345688523061a21ec2d685af005e27fc1ac8c8904ad21ee50e8b4d0a46122c43d86b1104226c25a3c1a512811446162886a89f3144427c49a39932252a3efcb4d12120ecc7b5466b9be6103a0e4c4910391143e2458549140e146465284bb1f5604e409789a30ead07262d48703039235743aa86c1005e16a409e81390a421c0c3ef41a5816a1ae40d2850f0dae1a443358bb4968705642f4466b816a208433e863d168616b45a3802f06b21d4c379870910f22874335830d0e5a2512335c37906fa376408181c30a3e19ac1274c89891602d40e48d85096e13dc3278155177f0b5c1bf4b47821e045473f837c968720846a3875706b23f840848521081200ba3f0c7e10dea2daa4d8c48b0a363eac25d450f816a1ae4327850f04ce1b8c1f189b116332c642d6847087c7007400f83e296331ae43a887570de23a5c1e58c8893631ae42cc8a350e9f39fc3ab423d847a26c20d4c601081606a2287c64f016a1ae413383571c361b8c3ab86f10b5a1664644867288931724250423d80361ae4378823d1d4d0a363788b470ea9069605a86b9034a122c2248bb50d2a1a4c0e4855500f20cf45df84b71b9a32941e1864f0cf6147c28c800b1d22041c2cc8753051a13da224c0b5034a1ae4027864f067a20842248eb90a1e0f8a224c2cb067a007c0e281990666112453682a900ee057219ec01b1685069605a86b90c7a069433e86d7176a1a54349870910f228744108335067a0b2c536837902160d640f2874d8dea0a8a19ec6b910420cf43a7874d1bfe068c0b58e210cf61024017883386b238223a6c8210e9a) (ReplayFast.packedGroup 6 0xf8e02883e28a1b03a42864dd9859a3762654cca907b929761a98a5c83cf09ec0f341218a960482399c7331df9388600d8eac97c70d4c5f14a85950a3042429c01f10a50f1600f83c49bc312cc7ec42858e020a126eac75d1c79072e13081ca9b871aa46384dbb84da40e26dbce3b1bc1363e1108ef298eb12fc78e4c1d89163a6a5f7c60317dd2f2613e8f02972300b47454b2d8966370a17bc2f720c52b4e1cb8d8e940b088463a411b8236035a028c68f00a127b601a81de930701840ed48f79eaa20a2302c3a10c0923966db893e916f1b9c5e1847081d72a5c07541ef972223ea075c0df01d61c0450281ef01d6151c6ea47e191fe1d7448545478e02266461c8d5d0d822cb20f7c9ed01d703ac06f81ef059e30741ee89cb0de21bcc37a85471372152c28c8fdb085218ca2a3c2a10546067c03e87e089031204569441d832e36ea188c4310c6507be06f84fb1cc630742e083dd03de23dc484891911ca22dc15c808b1792254c7ff841913061f9c187831113de2af4822841d0a8d07be48988f101be0f740f789471cc6240c46f88b106260d244c1c0610572260a0f7c6ff1c4207ba60ec945179223c44818d31125a244c4a3857d0eba3072712c24d0d8d38866ae8e7e9c1313bc7044e0b89de0b543924c918bf61a3c31986351fb63242704c2dd0e4937fe352863298a317ec34786330c6a3f6c0cf81971d3127a68258d890cf119ae087814281d703ac4a243dd89de3142075c0eb01be19ac15a8903059e0b6416d89e91cc627dc477891111ba22bc045831307b927de48988df119227dc458466b8cd623c24fbc4750fd70b0c4fb41d18e4a138c3f541a784ce07440e981671d6a069c1c0821f174119ae07580df0e4a138c33587eb89de004c6f988c9120624dc4a3864306920ecc3f54df384ce07440e981670372092c12486e50bc20dfa335c6ff0cd607ba075cbc901d52cb6248802f027204f4310852081d703ac6f98b2d125a03ac4f680df1be623c44a28903128e24dc69888df154e244c7ad826d08ea1d74133860d161a226435887f893db037c4f64df381be272c16786f30e021c9428d851909e637644dc84030852108c1fd86dd0dce0904363407d808a041403e4dd98e9a02f47d5813906f5265613486ed132a0a8a68bc2731a2d03ae0758dd5859e2cb616c8aa681d7037c075826703f237cc2b941f9886a3752075caa701be1c7c37a86f303f213642b98435084e10b429086dd0dce0904363802b1f5603ac0038b2c83f3037c0fc826705b237646f9c115021e0e026eccbb50ae6375621686e683f307e4553c8f11a9225120fcc0df059e07e439244d9866a044c3a641f981be272c38086f50de20b3c605852309e6136400e8693084e0cac74c86790d62001c71081f9061a23c44a28947125a1d745534db791ce234454888b881bf2a5c06f4d93999a128a6a5ca7110aa297a58cc08b07b9290e38084910a3614646fd828492bb09240dc46219bf6188240fd049127d1636245854909d212d20fec9b9195e0dea06fc0df0c8e193400a895d14ee23c44648947128a16340fe8b19125a3d6c3ae8d4910c6411c1a482731162226c15e87e91b3116364a280df12ba29dc478864d0b1a207c5218d48903f23c446f831304da037c323893712060ecc32688c91226352440f8ca91161207e161881e9a93251c696c92d0eba00122c6c0df0c8e24dc48183b312ba29dc4a3864d119223c431e858d14860d2465487eb91e209cc48988b1057a022c3f58d988b1b25144ae80df0c9a191c2c6890301be24b453b89470eba191c49b83b31eb6244c6b68fb9102d218e03b82d509da218a58cc70109be2c62682c7cf0f9932a6326801505b6056c27780c90bd6372409e9066985f056c27780c91b9204f41bd4a5b87660a8c150805502ee296a58cc491195213522c6c4910e020b3c2dc8b191bf6148428c810918162ed40d1858d1d3200340228f1e9633124438085b91cae188414284971632146c81a8403181615cc08a888692bb30bc06f86471eaa193431e8d2d12ba23c44648937125a251c4a089450eba19fc6828f5b1226411c139889b11321ef44268a1d08fe12046eb8ad5196205ea682c75d0e02137c39082b5059e237c18981831c4e3414447495d9a5a30bc06f86470c7a24dc49689471282240c4a2875d0cfe0ecc754895d17b9351e1d98f789a6b002404d4d2d81be191c31e8a43103207f62458549140e13a46c681fd096d32e61a488e894871c042718491148632a62688dfb163130be06f8bc98dfe30e4335cd5d0cd61d4240ccf5511e225045e489448fbf085c10e837c8e9f1bc43a840df816a037c35c8d470a1f1d4437887df0e9d0f1e40c8ae085cf1ae4410802e8393122c2a982e681bf2a5c06f80b50066250c287864f1c56405c4c286cf078d037e4a18033128a1d8449680b51286143c3278e2b039223c4464890312260afc23a8273034a037c57686d10d9e1afc3648879179e00bc4148ad906b6054c2f7837d043a18e206fc1a51a8e208406f450f985e192405a80331286143c80b4985930a1d5a617c94111e225143248f55016a072431e8bc9926e240c489867f076609cc65c4b4788de26e259fc2b711c52c6628c8ea10a412c560318d92954b14e472f4a0f833e18e24c3c41d1dad26162a48b3e8fc32b6428d479b8d86)) (q (ReplayFast.packedGroup 6 0x1b1a1e4c6f31b62146a1ccc39907810e761ee82db02b613bc6e4864b00290e4e16d815b16cd0bde0858380850b0b6c61742818bf607ac34c867882e337fc4bb863281d309ac718409595b23bb203dc07b01ce0f2c0e3800c80f700a40158c3080a3014403d85a90a8d01ee04a807b01d615d454b80e9128a3b244a289471a6224dc4a0904714f22d32074c0510e022da454b807b1c6e2a9a04aca3b00a201ec07585ab0b4e1c04248809516d2173455382cf0b72272c52384c9005e03a437c827f001a102c24b904b08660f22074c97d108e1af412f800d00da2ed45fa8393048a0dfa04ac07b00a21c045b48b1d0c8e324203dc07b00a202545f18d7e812b014450b8a97073a01ec2ba85cd0b56124438080e907ca026c2d38945125a0bdc0b881b51afe0d4c12f8281049e27e404a8b770fe210d45ad409586a61c04248809505ea0c041bc851f0e3637ec26b409589221c041f286fd012a300c38d8a5c85030d4c3588247050a0c347e0830682e30a0401786fd06a6097c0f68171049e0c0c358830d05090bde7ac87e10eba09ac4724285928e2eac3a040e980a2285c03d85cd0b56169c38084911576191c71b871f0e3a1334040800d1afe17f41a9825f188a30fc37283bb048e1fc45c28f5681030a0c074802f00a60e84088808080f72a5c0288a4318160e7450b87010922173451683e500f60a0437e816b17ae240c49689371192237c54888b080f717343808491001a0a1437e807b06aa0d4c202407b89221c04006807b16ee026c31084db0a420f4c17b8d3e945b01442e68a430e021244323871f18a20da41aa835303f200bc2b9865f1efd0e7654b8051092228b41ce8c4f0e022a940064c4f8b56169c76a8f76945b01443808491145a2a9462786931f160032627c0510922313c5214a17942e014262dc2b915f9314602884910e022aec60583cb00f6026c31084db0a4200340708285072a15cc21a863280f700ac01480e7001a01ec0fb84271ead28b67bb80e906aa0d4c516802e989f15cc0708521081600324bfc64d12fd2eae53c89a2957717fc72143a197560c221cec601081635fc35e8c84850b0e841ce8284952309ac54849a38e5e1cb44d1867f1e890a1624882850a412a961408c4e8e67124426884d51bf61cca54aca610c6525fe16e8c9c907f1484730851a8e6733e4290460d892213446fd851880a3014448946058de61c7a20acccd15750146383822f00a2105413d8bd7064218141ab82f91cd20c0a302c415059e1c1c117827b06420a8c02a8a97120624b44a389451a623d6c3ae8ae1107e27bc1a188411a2a0dea20ac707045e31440288a97082a3d54481892d11be24dc4a38941128a1d7433f826b154910560288a970ca2240c49688df126e251c4a28d3108ea1d74135860d0fce2094420889918b62dfc3fc8ba914aa0aac20a423386ae01a63998da680a31c1c1178a950c0a2f5c19082cf032e067c3238e370de22f8c02881e71d1603a4351863307760032028c19f032e01446b6868f04660034034802e907f14e42be874512fe2b823fec4091dd2147a302c707045e314454a8605120624b423a89450a72237c4a389411eb609ac3ae8b530ff22dec35986b50f061e44447881b0f7a20fc6378cc08c0b191c2fd80510d1e324432382670a1b30fc373423387763fbc11942f98dfe2b8a04ac2f91dd2147c30286fc80d303a424c827b005601a404a829f19021ff4747409581d212640298be50a1901a6034809500a53a3e074849904f63bb41e5852105e2100c7474ccb8bf609ec0cb8cca9d2b006c0cf89b29d1736f401080e103cd36fe13d8dbd1b7e0a8c0cf80730041397e31c804f0c69379e68381f69adb191c1c64d4b8b5e325e1af875498a31bfc12d8d5d1f2600bc2d78c3888270d7c07381c7005216bc2098c31881601ea58ac7450e820d0c3588c0092fb18046f34819962a0a3a0fec0eb0b36165c16785990c8e1c9462885d70baa07f412f837f049a1b920fec6c706c207f20e8cd4b01d6166c2cb8599059e00bc4be88190c7a07424bec25f0d7a2bd41c089b912fa2e7a5b3c4ef1b9108be117894287df09cc618438d8bf6325a117c3ef01d615d41c685ef0dd21bac5b3892d1206244c11789451d16251c3ae8e5f13de28743068d6d1d4a24dc1d2867d19c9397e44c9046963b191c628438d81d615d449689031226237c23a8d4b128a3a2c4a3875d11e20e3482341fd8c8e0b3c4e586dd0dea1a8c0fe8a6095cf27bc50e8829163a26521f7c94307b7397c1ed859b0aea0fbc481891311e20c4c3e68ae71161327e725871c8f9b0f740ad82db09de193400a8dc8834f0b640d38d7c87b7397c3e68b671226240c49688f10dd215d411789451d16251c3ae8c9f1636223c40d8a751ada0f6c2604b67952a28ec7aa49f98dca2d9c36f47cd9cbe15d44968903122623c423a826d1d16251c40487bd0f9a210444c888f13f2395454b822f06962512745c5ad0b5e3a1e73e802e9ca30d647284e7d8dfe348a73ac2190dc5397e07589429caf004c0e94e5580c614ec2524e4180c612921a5c75d06951e0e35a87829c5b122c7164e3d8b823bda399c733172d388619a8e208a1311dc2844d8f940a363a71dc7031ca929c65388b7314bd1aae4e886ab13f92d863ae8b608f071d743c14b0d8eba2c32716cfa90969) (q (ReplayFast.packedGroup 6 0x1bc437986ad0cf6101400381f48b5b035c0af82ec86570d6c82e422b8e2e2dbc11784d520b901ee1ab822f10a61bc437986f500f61b0c3cd8969140a0cac115407b8b5a1354117871700f600ba429c4d5045e208635c87588b5b135411e822f806616b4429822e8b5b244c26a885301be2a5c38b885f08ea25142d6894110421c3449688f1184a0afc46f88591191208643c8a1d125a14e4397853908ea23c418e882110b21c8a2d6cf5511e2345c2d6485f8066240a42cc2670596279420e81b890a70d5c38b84d50eaa1d5c37986bf005e039c1e4883f07fe1482410c2730e1a3aec43c88770bee17e450e87e514e61cbc3958cb10afe0c54342830f8f0a1e043b58821011e33da0ebc7630ed61e043d881d7061e035c1764837842207da419c19d05a20a82410c78d0ec6023c223476590521d923e6c3b315011cce47f83b312551c8e15f88c88e2f13540d246db9366066c010457f8afe350a21ec53910f221dc4408a3f13de29cc4228b4915c2326c3b685c90b9610f436d434186f20dfc76989b9044204341a046db823a029459345af8c7e24da2d6c941125a251475489368b53099436f450f92561d8449e40bb86fa02ec1bc44559d821c2a1e5c3cb0a41101601584091cb90f8e15d82c111450f2e22a839b107d0e760cb8dae863b0f2c478428d929617c449e42858c6a1b8411d8d8883930d64362875680670724019848b0d72143a141c0eb1ddd095e2fd8dfe83f7122c42f851a83933acc01982830d7216642d785ad051a0d641f1840504be39443788869050a32245da41c3994a0f0c33b842b04761b82019c1c30066122c2a48519140e06940e480df03f507260d28a0706ae2a62019c2831286070c01981c9202d00ce12b848b0386152428c8a07050600cc0d28aff03f70e7435f8f3b063a12844d8846f0da6036c1ad802106fa0ccc0fd439d8916152428c89850eae04845ab42578506250c1ce82570aa226e42a985a90386037c75c85230916069413288b70cfa087c7d286db0d7e00bc1ad8379056a383c38646db8dca27e4410844d1cb9197e131819903a518362318aea873b095c2a985a90386037c2a88eb90aaa148c1328945116e19f4530872b111e28fc1ce87088b530a0c12b85511d72070c1ab803304ca1d5c3aa86bf0dea11c40b786e684af070c24585190a3637ec2d482830066183424581c30a36146436d8f3104ae37845ab90550cbe12dc1b4826706da13dc383c0150181095e24581c30a360a0c4cf825703f72aac245851b0eae1afc18e89b11aa612d406d8ba3017e07ea36dc48b03862bfc28d46218bfe065431a460d838606922d4c7030c1a136c2708cf883870a0c2d685990b52155475c855108e23acc132840506b23f2c5028a61042a0de432781c3106516a67598599050618842d685a90d82101412f8359050a1b6c7158a611b0a354a36dc48b0c9e322471684f705ae0dfc1bc80bd04423bc425d46219d662aac2cc83570b5a16a42028b6b0c421bd4027816f086638ac357462186ae0a0c245825f1aa612d443d84f689ab16bc2d68283006600bc202c6c104be27e21edc9b91bb10f2e46f831312890396072883e873b1c3431f902e873301ac25c437589da122c6e3807705aa20dc27682d512aa013c391432f994a19dc6528dcd0cf50a164fc848b0dc6013c23884bb08464092141c2830dfe357474342838b5e0d6c61c425d8052003414181fd9bce0c2a075c1eb0d2a19d2059c26b11b9014602880b30b3203ac0f1c6ff1a3507463268e088167014403f859501d61c042ca849109c61354197871d0e4218346fd86470c9a2b6429081e30e6602cc2f5846d0daa1b6c6ee886f0df9069e09985ea80ff0144383807f07b6237c0fe81d111e101fe028807f04f62f5c19082cf0546069c12e801300fa0c24734864d0c4109761ee82850c9a00520d3c2cf034e0d541908bd71c6e0e740cb819f0de601f456c81e70a3e3f6c6b641a78642259c1bd815b00f901fe028807f06aa0d4c47280510c8e00bc2368597024211641ba8bc30d4a298456c81591af5048623685970dca09941b68ad90bd101fe090807f00a2020401487cd073101fe12f80510c8e01fc52c82471da61fc418181590dea29845d0871c824301446d589770d6225e40408015128a069c6a683cb005e11b422c86bb02421b24368804f1d0a3b4c1be837902b20ad4010871704ba07544818f55080a21647cc866084bb0974429412180a236ac4bb8979010200540d38d4d079600bc35d8f5508b211b44a286b106ea2f0c33e89f706f20ad438b8a1710b219840ea83030df61bd428c81210e39285e4818405926e2a3420247178e2e24e24fbcb3106e22814827871e92f3014432383dd0026188464886c708da165c22c837514b22f0c7698605973629821bac26515b217a428c83750c0925de028807f11cb020400a81a70733240c4fb8936834f32a42cd8392810319340d38e09002501fe028864707ba004c3108c9100fe11bc76983990dbe0204132882d1c2a06821ccc46f1da61a9453086d915b205640708d85022d02063238b63073218d203fc6e50dba09943518a6115b23b4c0ac80e1022e17a42f6837b073e01fc5dd8d9d0b2e0202310c2d91be635f22a3ca8d126d13363a28a790e59132637a86f103e225e2202c84d1a8e24da1e5c02b00f6) (ReplayFast.packedGroup 6 0x9f46224c81866e1cf2611c8d7184615f401988e695ef022c15e882315ee1062443c14108090bde19b8a570d521b5c17b888698c71cd4631873698b717fc0d0406d80da003262cc5a31db1314622f8404988b09ec13f8faf1d3130fe2fd868f18a529e64d0843114f1222636785ed026a178a3f0ce8917491996348866512891c4613d83088ccb1ae44a386b90d222ed434786650d7a1aec01786930fc204cc0a086cd0d620d0c49b8355070223c415a8889187e29b416788c9128619043ad8711135930fe478867d11be0c7471387310eba148c6bd892c91130ad444788890fba27844d68943059e0b6446f886b11911f8609981410d9a1b24358867d140a3e346bd830d068631144a283351da60d8c39287e116de2a9a3f0c5b7187e1cc43f0888f1036313c23b84a3128e1d743994c4f923a1d744944c459f060c341a189450e5a22244f08743128d30fe587894698631bdc617c67508b219e2612c6750cf610a42064495892a124c0064a0b886212e2063c4ed05aa01dc063456980a215a416c8327172e10d42b5810f141505be182816f02120082609c4e917c612dc641806e9807014448189210efa148c6d38f2e97eb09ac62d415d995e05725f8c4771abe128c6f7805f00b2358a5efc1f317bd2f8e74e8f06945f18d4319819f145d2f4603c8bbf8abe12da5b8c6fb16e12eae37a82a097430d541814b9f8f6a052a3cdc2cb17fe26e43cd465f8026197a5cdc07b1ea5108e2118672970f036c28f4b778d2611bc36e4afd9da60d541be49eb80c2060c15b826b15fa27ac65f4b6f8c9a13b45e84b6789ea179a5adc8a9118223ec3f589108ca721dc4f08879102a194a598c57917522bfc2324b1d8b3e1d5a58cc17d0002360c14780fd18b12c4e31f8708960b14a43748a1d102a38d432bc6570a052c0675c8d0a95ff1d0411b874494470b5c5114aeb9a7a394401785a31ca52b863798e0b206601dc8058e9c8d2f17ec34b8a998e6a18cc2188d0e952f10cc25a4a91896a12dc219856c935719044d54a8d8a821a14395431f85260a3c07e820b063d29e634b85fb1925290e4f78c13105128ee0be8483105128b63c187430e820d3c2c0878c94331a7439d4a1796fe281e59385ca93ef1d8470049cd9ae6161c4e649d98c9a27620abc55d1869030e03a8157018527961ee8ba3059e1c924eec5f10b3111fe23f85f7105126c625c843116bd267e08a8570933710ac21885e8930b242c29c895292f30d0c5c3485d8e022c023b1c6ed058e0a42346c33713a114363808ca88a133b3425b43a7891a0ef425d8a050c710ca6320870f1336375a032c2cb065100de50e89ef08ee358439584a3041603f420f87810ede00643cf885d13de11dc251841f102a0ecc1d3868d0a1a019401b80351052195c284450d93de128c20f8c6f0a1a1d8a4bbce2b0b1925a609f80c892ab13a466249278cfa2e4a0ecc1d905d1239648789190a52243243dc90f0a462464294890d16262fc2437c4bb05321bf242fc90f08ea23fa42dca19006620fe41f83db11f521666af84a710a70ecc49e483f87b62c12410c59f0bc52066395872f082e03d475e47d98b7a2eea3cdd03f00411b0e26f84890e02339c4da45bd805604fc53289f08087122438084b91e22010c00489b51ea2135a1ccc4ed091e0e622dbc85b124e24cc29289088b330aec135863f1b49143667f826f0d1a13c62fc882889ab04fc20244a18df21bec1d144058b6e00cc2de41cb8396008205ac03301690f6e23b847512190f264dc8f1b00410b9e1258b9e85130b1c1388057052509064258dd702fa1a6c50e85f1169a2b444c38289063620a43c284830b8508be229845f0bd5086e1678bfe819701e416a84ed1d6e032a0f2c1e5005a090461f86dc83cb2f0c286412188ee24a204ac427004101ee48583b3127d00ce0198051024201ec2cc81e5005a1b0c04a840483cb01ec2cc812103920b9a0c5c21b04420df204ac4090d8601ec2cc89af1dd202542908517036504864a181e500f616640c580df0d7e04843ab418b89aa01ec2cc818b076e08bc017418b9282244c26a807b005e054c1ad84f109aa217c0f2807b0b32062c06f802f0e4e0d6c1e483db1eaa1284478827304ce216420988df063a2c6445843db91e209cc23a807b02a60d6c3dd87d907b6128657688c887b7099c209837d06fe22c418682cb01d2237a1e4c1e511e21354139885f08ea00cc03d85990316037c77086f3005e1c9c0a9835b02321bc443c887713de291441488f70fca29cc2fb85f9079223243cd8e9515b2146c25085e708de0f6c27a479b91e209cc23a88df183615ec6f7830e89e30ad415f837f04ce23221e4c26710b2104c46f831d01d222c20f2c4d503ca01ec2cc84f083cb0794017439f8d0a1a1c3c2418b831625120f2c07b0b320d7c0738d4b07921bcc2a5851a83170e7c0c584d503c91c5e519802e873f01ec2cc818b0eaa153409c8f8d13420e7a26ac07b0b3206920c5c6f300f616640c5407b8066014403d441382a22efa03dc07b152e405c4a1423d81ce20fa03dc23d00f61c0c26a899c847b01ec38184d50e2e00bc3cd823d104204f42098db707aa277211ec4d5047a1e6e26a807b0e2e1c0c0178755045f124409e813907962772115c9ef148a2064251407b845608bc26a871700f61b0c202c7510812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc16a84ed002a032c58880c702620e6442e80a110c609fc1df8d1314fe0a921ccc0c705aa13b45888131073208e405042538e72159c1294855810635ca012c023004a1ada3f5c57d0eba205c4f7881b13c228e44208b4916f62bfc503479584d6060c619471f86ae0dea364c4ed0e41190e29283b30c862ad216ec64d00a213a4392805105ba0b4c121895486eb193416c8d7d04ce2dbc01689f8837f0b4c245837509da01dc6e386f51f6e06fc15244f3857222b2121c58d0a92090a072c48b01ca14847d78f10893335f404084f281cb1264004802b01c9177618483a103ed15ae12481b6889f167c4cc4415869231ca1f2c5b10d7e2662119c8b1124224b462f88de841b04f4269406980d2289c48140698ad601a43268a9907ca0dbc10680690c9a00542e682db072613bc654813f192108361f2820d0ad6215420a85cd181e08ca20ac3e50ad601a43268a9906dd0f96034864d15321c7a1b7c795126d0bde2ee8c88841b01a43268a99041a0b6c17b86ff1cfa0f94017899d140215d42b5823386de237a106c0690c9a08cc42a86ff1cfa0f9401786bf0ea6126c519844f133a115c4f587eb08a228042b5863d09e61c8452382b506c63dcc73189a90e7219f4291820c87cb01a432682330dfe126c2b5885515323be41ad8d3d0d921b4435c87550fd6271439a81351cc6148c4d4837f1b260b6c20a83e519051fae42a8a990bde3d5461a86910d723174339479591be23243f588b08e3f0b3c17bc33705ee1cda2b5ca2710aa15a663b8920889f007c00d856b101510e66638460879b11f4490436f944e01a413589a90c9a18f454c836f196a3d543ca898d11922b04481436f84d60dbc03485690872193454c89f5089e148c61a88f70799113e54c826b0e3e30d422749f59fce251a4c4ccb912150f361358825125a232415b8913055e0ac44a3857f0b1e13040d781ad011e0f3238fca9900d2193442a826b06de15a4291871f087223c42278c63085a251c481834913120adc4644989979a0c3413580690c9a005448982b1187a020c02a8d9905b603041b9815116711c7e348844f889e240a2b4c85500d2193454c8da7172e148c33e86910dae2f2c15a82db0ad110e64d487e713de10e46d389030ddf148c4c44439935201a43f38a4513de09ac3268a9911ee32d461a8bcd120624b4291830d11e223246378e551852128c40482b7071627d21b7c26b10aa2a6437f8a01144e08cc41f836f0fce23dc65a86910d7229dc5e687531df2101422b83391d250dbe5008855144e20fc034864d046639f437f826b135218f454c836f06860d6c01784390d7e2674519845108ae370c4f586ef056e240c38f88c28ddf20fc1358913055e0ac449680910dde240a4f5c6911d251bbe1358f550dde1e543dd88f10ef6263440b89410af630a434d8973035e23221b7ca0110aa289c41f80690c9a1bfc54c87550ea60dbc22f84050d921b4435c81350e6a3d541bf85230f760b6c40b8b5b1886240a4d4ca99126d215655580508e0f209459543e58e3e27ac46d83e50e0d1c7e46588c50be21c1e2928c4a882b247c46188d9115627ac47e41f9917a09b445d405380a60032034c1f914ae01a4549436f9e2a3b6a034c36f04ce2a640fc86910d522a7c42a806916ea0dbc52b8113021e0424502841513961bd47e344158a4610547aa883f126e312c481441584d2398c1d0830506120da41aa81f70e4a001c050870687cb31ac46e406983f20dbc3548b7510aa2a6434885230cfa1c0438f871d13960ad42738b6906d201a473189030a8e0f9446e88e117b623621f2c5471eaa248423b8415041a22ba1b7c36f16d20f924d3c02f080a1b044d3456586b60df21f2c36f07ca280438e871f03f21aa45ba8a990d222a7c63043e583f21a4454c836f13961c7c3548b7514ae043c42a8a9f140a148c353867d05b60f92227cf550ac90f9638f837d089e3fe438e84f3056a0f92227ce2513f10f961be87f115fa00bc5e28c0308e60f9404d84db089e26a43724c03845615a62a38f55126e08363ca898d0c362e3c10688e11176338c46c420d841a232c45085f1082908360c1820d1156338c45941218242242a2b2cc4b126d0dbe0fc8a570226281437a8fc70aca1b9435881f90d522dd442a870115321a4454f86ff14ae043c50285690dfe0dbc363824d06f915a641f8c0f15323d542b48e630f7a251c44d8fe70e8d15960fc86a916ea215454c8691153e1bfc37a8a570226043c50286a708e23f1c1b785691ff20df21b7c3810e02237c41f82db0dfe392c3808b5b06fa3fe460188b0845709ac46f41f986de1cd439b8c2103f215842ab8565085a271436e86b10e0220fc37f8c0f061a148c54c8b9704ce251c731870111be240c4898937119223c415b8c3d069208ac73347078e0e13ca666c9130b0e2482660cce1123d0dbe39a8737022a1c741b7802104321b9c2ed88b686df1c7c1b781f89533191c3508cc115321bc438f836f0e6d2a6635086471531330635086470dce330435086470dce1bc438e87350bb607e445b4cc19546343a65fc6ff1c3132be21a821f176a29843574c9d84be0d641bf4c9b877a18e20b7c435140a05ba644cc8916e5324e3588b0e9923056c7804c89867239ea642c15b059a0cdc53683811c42099452b8b731901320e1d988a6988b) (ReplayFast.packedGroup 6 0xc4c23b8d610eba20242f7831308ee14bc1368b2f1256291407488af05b6074400a88c719d60adc5cc4b2f943a0c4c398867d13de191c5978632989f28741898727120624844c685690e6219fc344868b0fe62914189826d101233fc2f9860f019e077c63c8e829637313c58d4cd59afa193416c826709da395a60ac60f19a90f9e32283e687130e2460a4dc984be056c41a837f140a3c3a6dbc01f003615c232fc033128d06fe32681bf0cbd36c6446800c9b5f06cc1844d9d8fe200ba6c1c2bf11a135fe7748fe501a2147a6bcca1d1be1353e2fd8d4f1cbd25ee5d284050a3109e62fa82790f75094e4bd8ecf04a525ee4bd8734870f1dbc3c287b30ed60e1c6ab4b879dd204540888b870816014a07dc54901ce166c55640ad81f603f40564d6d80d612e26b1c00b0c0610326aec21d022200826a7c1910336008482d8db29a9736240168ad29a8f396437e4d43877a27e2152c077054902be05786c293e3137c08e80428f8b122426f870113e2135c09f87c4993f191c64f4d3f8cfa1cc2685c06b096d33c60a98afc827304e4003440d8cea19e422c840c985b243c48e88db185a22b2668c00d0545332624484df16be342c25c4cbd902e29cc6b94c3999a235ca616c47d057209ac61649c989d2291a4c8c31301d10e9e1d383a10a36147c22b802e874f039c4c842c98592003c4e442a5854a067c67884b905460ef477f42a5854a0e9c15449ed80ce00044f64b018b0a16243c843a78df20e9c77f47738bfe2c0214bc773052d188e29486229777316464b802e8bbb18dc31d85ff0bfa2984352832501ba17725a7c48909c633223e2cbbb1a6a0f0c25c471782220c1a362c215060d096e29a8784834f1bfc12d8a31034d0b0e0108e9d0bc610ac25a41a78586096c5a786c51872093435f86cf034e00ba362c2c30d823162161c2c30dfe096c523433f88fa30b2161c03311be096c5a7863d0dfe1c8449b82d9119201a416189450d8a2c748298f5512260f343ca42c386b20d6c0178c5904b611b48098e8c84b7138c48982c304b60d0c27184ef0dfe0cfc38b87e71406232447882730dfe366471b8bf08e2f0cfc27182c311e2096c1a1873f09d2216c27786ff04e6240c45888290e2e250423f85f90f8a280c46447c5811600cc49082730b82003c15e898b0fda1ea43e780ab015235e407c80590ece32f238bc4e909c60b0c47882730e7e216c41485ef067e096c3478f9118b229da19fc93709c60b0c27484ef00d223c439f885b0066240c458898d076609cc6c9833f1eaa209453b857505d50cfe48189ef11ee3c843e28523131a0cfc46f42c384b61bfc1ae835f0e2d096e12d82c29a7b237c4908d31920633f44584bf1856e0af445149b78a5e2fc2427c3b30cfe3c844278bdc89330c543438730858723c413986ff09c613a427788f10066248416188df0d8a13a44818033124201a44a286ff139638dc31e8f55126e414c4db42c39162240c0348945050e33f416188c91406126212dc25b18b230e268bc75d111e226c5d487829a2b13a4392408988fa162404484c29a2714bc01b4d0f8a7e3922685c4311b9d0e66027858c818f315432680c6823b1c0426f8a46807b15dc294887910ee220450e8a73108a1cbc105881508fa130c1cc85cb1052141408e803d0f020b9478b4baf8a6a2eba67cc5231c91339e360864f0dbd338e23e895a99c32dac62c87509973054c369846f15f932a6073896683b30f3c04881d8992316742d0802e9913014416e837499071b7c5e186c698ef0b6c5ce4afb9a4e2bec54144f184ca3a7213ac27509e131ce216847098d716446fb4c6393720dec1bc815918c309940104c5f98b21d5a62ec273057e1432625c579102501260248137000d0126024813700112ae60a9856487d70ecc31f86e91bb62ae40c1818502fa31f43bf87810842106c25483eb00c200420a5c11f0295310e3848a1f1be130f615d826b025530ce0ad8a22985313a438e4c138c6a28bc0cf81970929300e2dc800c97b713b47064a7d89de29f25c5c70116b7138c5184b3389d228c2590c4df17152c062fe800c95b313a46be8c57158300540654ab582fa28cc67f4aab8c7e400a0edc54300be076a2b3c70d10f228742a08567083e1caa54fcd4f0945052608f81489533160c08f85ca806f27bc01b8d5e94ff09c402d829294671ba43768440824f049c0968fd481a7034c0ec434782a617a20ecc2730ed61d9c3c8834703b127d627584b71b9601aa4f5c0710df9070e35e81c29353122c5804493892627d224ac07113d50976071825c891f125481b448d84fa26a213fc48b04fd01fe019807e81db2c8472c4071891a03b2006c0710019037606e800c81c7038c006406b80d60032023c047001903b6247800c808b0114006403180620032004c00901d90276004809c800f001c076409b800e026a050c0070141281e2c480910ed927e672c8a48821b04340818bde846708cc48149f5980a1342127c1f1049d16ce37f8e5114ee38ec2d9404b809602724f5c55f182526a60cb81748d8b1bfc61c87530d8a3162438c871111a00324c6cf2f120525a67ff8ff28fc32b643f0485d88ea28e22b3c47516661c32286c6411d0110f643b843d13c22bfa1ccc0fb0202172a1c9c01519d509fe03a8555096d032e38082db02b60e4c4b4850c818f)) (q (ReplayFast.packedGroup 6 0x33c39f814f089e216a0a7ca1d0626034c33e8731019e09b40a7844f01a62874189867d0e6200cc393898d04da034c1f38829019e2874189867d0e62053c2918a451dbe11fc0d2875706b610ca23fc57518b210e412f86e50c7a11fc2f68c9d09d60ad42c4c70f10ee12f6539874a88ff2bd40ac8a611ea910e662c8359085e1b642ea85d9031600846c28edf096d10ce017846d05762d0c1488a6100aa12ec65284330871053e29186b90d7e1b043658c59005e17a40a78a6111ed034e074894301a61afc360802f06b6033c25e83b708fd12f606986bf0d8200bc25e8651019e2914189872704da0a1c47b8153098205dc5a882b506fe099c60844c18d823164367447f80660f3448940d3897a033c227891301d2250c01983cd01a5076674e85e881a709b423f865100661fcc5228313105217bc2fc8f550576270c14881770c6a18f4387887714e607642ba8757068629ac49085890b0a034a0ecc4c1191e076426145b38ea63b743a844bd806603a43f98a45143a0c4c13684bd0b66414c49189390e9e1cc44e185330a6a06143c2838f11ed16ce067803301d21fcc189826d050e1ae42d987ed0ea6417462f865f0de6168c7e5825f056a2b4c2e985d519ce12d416b8d3c8fdb0d0c1ac87bf18b207546da87508cbf1ae482e8c5f15ea327225ec0e9148a0c4c14384bd02ee2d4432f874e8fa317ec4ba474f8576252225ec0cf097a0d6c1ac802f18b228d423686bf04ca0db42f485eb1d3a1f443a786388fa33f247ed839508c112f60678727097a06943ab86cf8d7e00bc3e886cf0a0218d2367c153133600cc36886cf157217a42f584ad133d1f4631c85018de21d5225ec0cf0e7e2914189826d0b3e168c62c86c11f96097c2e985d50bb20dfc15a829100aa1f4431c84bd0bde14023e8c0330fe60c4c1368ad30b6625023e7c727202d033e067892c8cbf17ec35c8675105a13ce3248dc487cf03a44a140cf81d2033c3b0894282ff115c56986388243192413384e70c75033e0198921006603a450e83130e5e301c09088850e4e16dc15d8313143a1cbc29a849b1c4e108433e87f3148a09b44e1829102ee08243c487850f961e741c788290bde1f240b087d10c6a0e9431e870b10fe1f6c1f389ed03be003c0bf80ce87cf1fcc636865909e50e3e27e848302be36ea0bfc38f07cd048601989210c0e20543f98a1d062609b40bf892d0ec214a4398867d20a61ae42d983ed02421d4c7588d2b16b1048613683130fe61ae42d98033068639fc3df83e5080e0ff40ea81210de210322d9c6770ce607543788b0b05d113ce06782ec82ff00cc30380e9148a2874189826d1c4e1cbc68089db20a6108460385350d7214443c288c50cfa29146e2863d057625b46cf8a3a81d303a450e84f302fe0c4c39890530cfa1bfc0d387f30d7216cc09040e982fe197c27981a7110a1bfc0748a451c462da40e189c310d61f3c29488c28f9308247858c1482431f243a840e993de03a40bf865f024228741898727034e16dc39890530b660c4c074817f13de197c0908727034e16dc50e87310cfa414c37f87f314ee1ae43e4c753068605043df840503aa115c33b41219252242c090852f00f6128a32fc0e90cbd1d1e25a8ca5203d13ce074894682ff03a432f817e89cf0efc45b417f924203a44a381a702fe08b6294892c82ff291418980e9128e2874398867d02fe191c5ce8635056a33a20bfc4f3143a0c4c39880e902fe251c3038a4504da17bc2fe85ff0bf600c427381c3138605dc500822d105211f442d8c8d11822454449889489cf13b4273850190b620a2279c0e9128e1bfc501417f81d2327a08dc2d917a903a608d80e909d21fcc522831304da35f456c81c313860a440bb8055198a232443582af123e08b45c0834902fe1efa157c4e90c8e28c437886f3177e26ca116cc6d126e30fc4a0417f948a13a46be8ad903860a4401a80f302f201540bb8a1d02fe1dac20885330f921cc433e868503fe08b411882af0fd2226c3a38501105217bc62984e9198a2b646608b4f0f89070e1438bf117f1046e0748a450626070c08d892b0f9e2d4415b88c50c9a315427947cf82ee060c66a88c48237070c07487f3148a0c4c3238c5513ce22b44878b810692022c15c87bf1782270c4498cf302be1fb40bb87a90f9e33546b98cf5118a1dac00787b1023602aa0e1c0e90eba070c0bb8cd51c99070e0e18647143a0c4c3ae872f0a46389c33e89db01d21cfc522826d16a20a5415a8055164222bc4868c0f18aa21f447e88aa915f354c1df8647116e099c72641c3943a0c4c3ae872f1c4e10845d887f304da414c32881c31b420d243c341c3943a1d7471390530ca20c4c39784211762276c0748d0103861e243b787cb0f3e22bc0bb818319aa230a457c49b0fe62914189826d16a20a5415c89ec838728743ae8e2720a60c4c39785230cfa03a4522826d05c2122c0d488af052a015425d8b5f009e0f0c65281c31fa2007400f897b183a2e9422f8df903ea0cba457ca1d0eba389c189872f0a4603a42458d010ca210845d889db0fe609b40be860f0f121dbc3e587b303be033428d857506920fbc3df8041115d23f615c8b24915f07fc1eec02301ad03a6028873f148a287462780e911fa247c45783dd132222aa1eec64707b922be39385b7163503a66278903143a) (ReplayFast.packedGroup 6 0xa34429861c8b6337042138d62889704ec62842efa08e251a100c67b08ae3092062c15101320312024c3e50b6100ee02484d6804f1fcc139896515ae0d2420c8d2f0256112c3d18027007e00ec3e5882917020bbc100865c8cb305ac6cd85fd034518ae01982cd064209ec50a83570c562eb40a88009000e366c151462b86421c7a30bcaff1692285a2f6c00b1d3110f63af843c8b63069401745ad8ebe201450945118ea626647c88c0488cf348c60241cd8b62119a0cec703064209ec68d8a5d180902e60ce82cb04ce192420e81d3039a1444795895d002602e441e4511859619240ce826703a6107419a89b30bfa3c7c6cd801289fb1d742948b930e5e140c282820b082e03d46d0449f8bfe17f46b6449586b21bcc78a42ad94e61db404789e110ba1d1457f82ad18d111fe774905b00a5110e61188da887307cc0f580e301b21004010443380d2250a1f3cc6f011e32f2074c8f112ca226c44c87e901d225a21eec541184d0e7e32488b685db19243508da316ba308214ac55b19bd096e6708b6b0d7e2eea104c0231411080e3a4816f08fd07fe19386f51b4e05bc39b41df81ba00820e4c52f15d1049e31f870e8247049c0914189866e1a7c53641638a4610d45728b0e82bf192452c41279c5e063c038412380ee38bc0cc8f048243190438740ffa082166c28d40d79dfe1e6a067c2cd106901761658a24808318cc31a83bf0322066c24a802080732984352906a8047033c4a380e91286291450e83130eb61cbc01182bb13a5008e50e875b1c4e0c4c397842101fe08243f9826d0ede1ecc01c8e4d03761f244148163004600040af82e905da0d3406b402381fe2874713820906261cbc21087890f961e143e0876f0f661fcc136818915a2077c02080d7004604940ff403981fe28743ad8e2706261cbc21082090f0200e43f9826d050e17040ad81c90f92080c4148c1114460d0c3df8a6b02be13f463e85c2807303a4393825b1ec2048c72681bb0072058c50e831301d21c9c7b0872f0b6e126c72681bb1c4e108407f82090fe6291413688ab123a0b1c02e8cf3157e1dbc3c2812710ee1ecc3e08ad107cd00e612d80e90e4e3d840918e4d143a0c4c3978e270cfa03fc0bb89ef09f602d401c86070c760e941ee812101d21c9c7b08e4d0376287471383130e5e108407f82090fe6291413688ff114e0a545d882c719e62afc1cf876f10ee1f043d983e793c206245d385ac807313ec0918a1d062603a4393825b1ec21cbc71380ff13de414c32880391e8a185c14a83dd8a72299c4564295948a0c4c45382c719e6049a01cca1d01d21c9c12d8f611c4e414c32884fb024639340dd83130e5e108407f82090fe62914136849b05760a444e9876f0f121f243cf87cb105227b401c8127943a389c189872f084203fc10487f3148a09b4163805d0ede1e242e18da10f661f2c55f817d03be21dc06b89e1174d048e50e80e90e4e096c7b08e2706261cbc21080ff019e09b445a8c07126213ec5d882950f9220a407f8a1d1c4e0c4c397842104121dbc3d980e90fe60a1c1708b810082035c091812711f90a5614381bb2075096e07489430b82291450e83130eb61cbc0e482bb13a6080e13680ff143a0c4c3978e2708421f2441482090b822914148849f02c6170a0e4c0ff143a1d6c713820906261cbc21087f3148a09b42888349058a29ac14889d31b4210e424f820282c703fc50e8e2704120c4c39784210392096a07fc0cf01d20c4c5228b5101fe058c4a1420389fa170a0b1c2870eb63f0a07fca4504da0c4c14a8b510fe62874713872f084203fc0b1860704060f9c3b78da10f661e7c21982c71052196417482ed024a00d41ee80d688672874189872f1c4e1084522826d052a058c30380ff07ce368410180cf01d21fcc21989508873287471387f304da10ce41483490cb21efa1f3ca4506262d4415d8a1d01d209b43f98787019e0d244a84203948a09b41898295143a1cbc07f8e2716a21fcc24f803907ce080c3c382ed024a13f406b87b10f3a10ca1f3c039093e03fc210876f0f3e10ca0b1ca4504da0c4c14a8a1d0e5e03fc5a88163093e00e41f384338572019a1f3ca1d06261cbc7138421019e1fcc13687990f3e1eb43b78d0104061e1c49f82ed069a13f406b4163948a09b41898295143a1cbc07f8e2708422d44074882902c60b1c02b893b1a3e110a0b1c26d143a389c8298651148a0c4c14a8b5101d20a1c0b1902f12750f766b0806682c72874189872f01fe389c21087f304da340467f876f0f121ecc3cf87cb13da077c2978162871f17ec72f4163943a37c4189872f1c4e1fcc136849f00b620a406b81250f7e29ac1ee816283932874189872f0a6a389c21087f304da0e3c0e441ff83fe1efa0e4c7c91051053e2cf81c90e0638ec77040d3889e13743658820819f0f9c0a78a1d0626034c33e87310a46033c01980e90e4e09b414382e10866167c62c86c106b2097c21c86e50c560ad42f6892508fa245a315c3791e5a0d022f6c63d0dd211cc33e8a4510960a4402a84bb074a18ac30c891119c6247a219c3e7029e11cc50e831301a619f43988523019e00cc07487f3148a09b40d2847f0eae0d0c1ad8a6b09fa10cc492447f834a11fa1f3c14f143a0c4c069867d0e62148c067873f10b6167c0d283e708ff1afc79a8d7a87cf))) (q (q (ReplayFast.packedGroup 6 0xb3c23e86ff008201a438080cb181e251c4a28529006e013c42088990b962954177814512f1013e3588069128a14a416786ff00821c040658c0f0dea1bc450e881502ce140c4a0865b169a2b9c49b890304361b3a01bc04f0e82028c0638899006e240a0b3c5290dfe010438080cb181e1bc450e88150a060fb4493867281d3235c23e88d8819701a406586ff008203a44a3870112262484481898d11be1df4458816703a223220b3c1bb1242251c4818913131a1df4458815b05b613bc0b3881714e635cc0418f0082cf06ec16d8945120624846af80550725032e380804101d220fc37f89470dea05c40b38015019606443a482eb104a27bc4908945119222c46af8af700aa23c41908fc683231bfc0208701199a251a0bac831111e226c282850315ae20620b3cd7d0e2a13bc00982cf04ce27640e9816712ba06e41738ace82e303a448140cb89de032a074c0e902e2191c68a82b50dfe010427489470e021bd44898921199a11f41158ad91afa22c4464808b001e35cc61c8af71056051447887ab0fde0a5476980a9131601541a18e39055d05c60b880e982ea232457088b1057a1c04489808b0082248437f89470dea03a47e38055001e333c6b940e989d21bcc5e880410dfe1c044dc8333052a0b0c074815306e62a1c2df41758c9a0b4c68a417195b205c42af855b1d3a1bfc02084e9128e1c043798913126e2484666822b11be22c423e808b057235f413288c90306003c6b98af71872321c41288f1028a01544148afd09723d547638f2282e31c044898ad90de613a425b8ba300aa03fc6be88df0dfe251c0e188b1011605c44158d7282e309ac37f89470dea1dec3f78291056210641868343060a23c207fc041124103a63798e9d152e008203fc0570ed5013e48989211162022c4e64041809e010407486ff128e3e04380807f009e0e144a2404f80d2251407486ff0e02013c34f8ec8809f1c0403f86f301fe12d425b8f2702e2013c39282cf05b62e8a0b8c70100fe1bcc07f84b5096e3784793806901d21bfc4a38a91043e2f5c5d1894515b23e0207fc70100fe03a403484e90dfe3e72074c70100fe1bd437986f101d21a7c4aa858d09d203fc7938de102e22a44110821f042a0c0c2c682dd0ad631ec7f283531a9905c6380807f01d2163434f80ff1e4e13a44aa839913c903fe07480418e0201fc274858d0d3e1bc40b8868f12ee372c1df8c3f0082304c41680fe82e31c0403f84e902e207443268d1505a620ea0b8c65f0e0201fc2c6869f0de613a4378883b194a2f447a58ec717d903a607481710d4a03a43788ce502e203a43788e5f042e007c71588b682e305d4074870100fe1bfc37986f11d7205c40c88e2b1e4e0efc010856d01c2036c25b871903ca0d845d6417181d205d4380807f1d721bcc0b88f27077e2a44010871901c2064c5ab897a83271bfc7fc8bac82e303a40ba81710e0201fc75c86ff0de61bc46a984b50e2a1c64276863703f62e8c44b851f196e00bc2148141026a35741bd41718e0201fc75c86f3032605c428f8f2708523d920b8c70100fe3ae437986f115221c5438c841d032a0cf46a98171008a25ec5f38518832b1bd41df86311b71064e380807f0de2397c0cb81911c563c9c1de905b145d064637986f11bfa18ca0bac0e90e0201fc37a86f30de21a3c1c781751d7206a46b4897b080600840c88079032e11fc82d84d51b650646380807f01d21bcc34786f102ea3ae46b4897b080606a41c7819100421bfc0d090011dde038444381c682eb03a4347838f0dfe1bd40cd819f0422065410e89711b5e4002074c70100fe1bfc37a86f30de21c7c14186bb07b203a400f869508e205d44bd902d0cf23ef447889e90426083c0c98015000a218c1538b2d092e00320c9c64d0dcd05d638f82831d8e1ac403486ff128e1bd4379866f02ea039c185830906860504186851b0a462c3c4a241758e3e0a0c3378ca508161aec074801f08e21a5435e870100fe1bfc37988f103d212e41ba870100fe1bd4378800d032605d40db82d3037d07a637f86f50e2a1c643738263042e0864150800481d31c7c1418ec70d6201a4380807f0dfe251c37a8eb91e96100c652866f03d2008419e80751e7203a446f42838e3e1c0403f86f30de20a0c1d38eb90e9e25ec28c86730a2a26a23a7c6f10e3e0e9c799870100fe1bfc14188f1194a0cf41bac37500090e9e3788695105e19d47398fec85071c0403f86f50de61bc414180eb10d23ccc070851f074e04440f4471f8e921c7c49647498e02244a38fc069128a1c0403f871f0e92151a38fc70100fe1c7c3a4c64d1afa322416c826718aa2dbc00988668e3f1bfc49b9053128e3d5438f88f10e92148c71a874f111d1d2682986ff128e15f47aa86f50e921d143a083430e9e223c396830d060639a45eb88df1a2e25023a7c84d0c3605dc5eb88c90306237a3a4d0531eaa1c0403f86f50de6226c44c884d167a287430d83a50e5a05dc6a984b5061a2f5c2768ba3074d1c7e37f8937128e1bd45418005113622644268a1d059e38144a0437586ea35f416c82670d7a2dba28acbeb001636520c8c6f50de6353c0cd819109aa1454010806f00a503fe38086f30de2103433a869f1d8e03fc31087e08d9f191c5308a2e8d3f152403f465f89de2b0232ec32117410a366eb893d1212) (ReplayFast.packedGroup 6 0x24dc24d8051124214bc0b58d2107b600dc53e83b31e42205c53981a7128e244c66682ea810305ac04084ef05ab00dc62042338b0e244a107c02f08da1674557408182d602041c9892108ee0dba0dbc18317e906d60da81b70ad6092c600416b81ea05ac24d80370466083c719864714f5083e07a816b05f2151c119833d0066248423b892d0a7200dc489893716ca213c40b894114e61fec53b86b905d6140c3a982d507da05044d3831d0cfa19cc33b8a870bde1be4301820f1d220bc452d431d863a17bc7108bec863b24dc32188c882d708cc0b541e3806e2dac60281e28467280407a416b82d60cf407a8033124224b401b88df08ee14e4393893704d62d941d988171036364c3fd888f0bde2bcc28186b91c360fb4339831d1a7d05ae0b580f50c8e31da0b5c8df11620cf407a8033124211dc4968d0d097a205a0a3c829104a0baa07ac49b01ea014449040f584662274422889b1036226423b8399125a14e425186470a72251c50e8e350af211dc40a8503082e1d74397820b0a0a03d433e8607074a1e0427e8b630c661eb4582816b0bfa1ef401882e501aa051c6894233925a11dc27d8399093600dc1d38e37071e0b6c11940f3806a03cc06a43a7928e15e423b875d0a72205c40d87fb111e38d4397820b0a0a03d428184170e8a1d0457f8125088a25ca1ccc393124224b44a3857908ee1d7429c83991136226440d8a1d102a38d40b9872f0a06141420b865101ea082c5b28da0873324b44a3857908ee1d7429c87450e822b5c1a186b111e20e6440b881b0ff6223c28185051c6a05cc39783ed019a19f41868b16873324b429c8b65126d0e4e24d8050871f00dc4ea438b862e0b8a1c2c06912890dde071830486eb323c68f4373921216dc5b2435183f627c200cc01910210c4601b8c5683fb00a41af81fc84fb09f46f240ed8d460c4206fc57514ee251c07688f10e7e303c01b82d30aea037c4e58b69000903b639f8c0f006e15d4076805080b7016c031896e867b24b4489857d0aee0b9e4a382dd80662482076c04109163bbc5528ec70d2a07ac28b80ed0cee36bc7398e7485a73b24489803318910b461ad8412855f0f4c5c142ab8dee127a152c2c5030627ec67642838dee12da0dcc1b902da1af433a4137825e04dc06442638992317a0cec2cf034e00dc50a8d1b033a112c65f425d8dc611b42378cf1005d095e00f826503d6358c7c7423d8eba1fd2109cdad04262d7a115c03716d1087e2fe85ff0dee2984312806f01ba12ec50283048433128472c421784f634da07cc02d00521012055c0a901561e3407c8b9e842b22ac2bb88ac84271f643614211805600a41ea800b037107fe2de86c283f710c466387c483d30ef46d441e585a23c6a0e9c00d096d065603b82a5179201c20c9c0371665064603c8773141e00820b3c6f71dc601c2098c075022d03ee0c7805c81cb04042e140bf8eea05ca020c0410016064407d80e70052122c0198355195206540fe86f5017e2ab46d983cb0a46154c2a883231eae0854107819302a204c407284db06f2051415a81670e3622da0b3cf8303a605cc4478891147e2114386893102ce172a0e9cf83129e3d74528893283270d5407380bf155a15447ab81d31b6502fe0ca83551952010400580e7091604d40f28ba51afe0ffc25d84b503263b4c7ab801b041e383405f837683cb04d41aa80e71d7215447ab81d3841e2bf20e8c681063d06fe7608b3a832b0d5402080e70916102c5d28c1d1d7207ac7ab4173a0a61caa020c0e7008236cc72c83551a0d01060208e590916050409f84f9037e2e92020ce5901ce00ac245823d02820c2c12e8173032a010437e419589163964015823d0282039c185825d02e61bf401985ab0e090646073802b09160d540c88e59032a341c18586f11d7236cc5d2813f037e103c12e842902d2397a0dfc0e7060a341c20181c7170e00820c8c1910d1e25c40d481eb1d7106461de85fd0322039c0df81931b6506fe05a8dfe8327002c014848b1d7207dc5d28d2507fe3b4a0c8c0e70052122c0208abb03223ae46d98ba50282064c25d819507fe102c01081f7022234920cacabb13f209720c9c48b077a27e479341918082039c2458191077a39644fc8ff71a0d064624580411576039c0c88d070df209ec6ff864b016e18e411086c48323122c0a08647005637fc12b85fd047905c634386850f01059e4988917188e15dc019892481ff304459f88cc8197065c67d408f86ae07fa01bc701122601a401b8944809b126c276804d115900de01b80ff08fa1bfc02087010196303c4a386f5125a14a420a875d11e2023c6a88822811f1bfc4a380cb125a03fc0b3849b006e01043808c0f009b1d74294804d104a29d450e884311361cbc3118b30809b09ac294804d0eba11f4645858f1ade15fc0478899113a28744228bb10c46149c44f408f811e1d741358a5515fe013c15587910fba1e743b581611a060a4c18d806682cf00dc07f847d04d61bfc02080690e02032c60789470b6e24b4481875d009a1df41f387eb1caa2ba46f78b53071629545bd8aff009e1f7453a858f1ade1e444b982ab0ed60c640b0828e809f1d744218616809b1d7423e804d10521ef41a88825108222645958616806f010449088df0dfe01a44a38037009e1d744a2404f819624b201bc0cb125a)) (q (ReplayFast.packedGroup 6 0x295c4fe856302b20df42f4835f849a3f5a1aecbb71ced057e133815e86b709ac69741df83e207ac21c802f07fa2e440ef4359885e108a0d2c46d08de00bc4dc81a506b2097c7b1435184ce0b2c1bc4205840a2fda0f2c70d11021ea40568d0e824701dc09186fb1e0a0ccc0f2434b80e228ac0e9429f831e0a7c03884b6867f056c2758295162226e4536801481fb03f46a042f78eb61c3443b8a390ace25ca0e9c07103a506a602081a91cb206cc1858cb71ee9013e51f82f9009d00f643c8815143a14a45c9865700790ae638182b885e33bfc43842b98d1e1ae4288429b86a2084a148c3a90c310946421888f11362d242e4872b0e5e0d2c79b421d8dd217bc50e88151bd507661af835d005e1afc348821d133a115c0ec8676843b1a44378867503b30bc439b41cb8e060f945b5802f180a325a0c5c46d08de2b3c4dc8a6d0266056452981ca829f22d447a8907124a238c15c8cfc8233291443c812081db034c0b7837d182e00cc49080d302de0df450281d90d822c74489847d034a15d424a837f056a062c33e81a71286251410e811901da2bac5da84c91b0a0cd40a788f111be3c1401188250e9508764a2837f056a0df45028a611b0a0c9419a88f111be008c43c870f0c7a1b942ea84b70c8a34f461988c883b331646bd8c5e82df097c3668c5e829f2b7c40a8a1d12422514481898d078e33643988055019a0c3408b40ed928225140698033126e344408c80ed1162056c0c5802119be13ac2728903131a213a076c1a71286034c2e080ed006624841db891308fa1de44114119926e069c31f894281a7069c4a1803306ae0d641ad811911e200bc0ad815906da1afc23682731162351437282c114c22ed431e8f55029e034c2b4895a81a7069c4a180331242034c1cc414f823205641ac835b005e11b41b68d4514ae25140d386bf0dca18f44a1815b11620b040ec836b06ce0d5c4788caf0542237c0118ade82330d5c478827306b20d6c017846d0d7e00cc4908c590686069c4a185e90bd6053c08c8e9d0abe13ac26e8c7114c22ed445889131eaa0b0419f414f86b20d6c0178365140a351208cc35906b600bc35f846d18b217a4148894506ae23c40d38943006604644648a6d04ce263c46f82bb1a790466019835906b600bc2368c590bd21afc1488db7128a07641ab88f1034e250c15f811902ae10d446f857102de401c089814f05461abc1b4862d0dc9076637a85b282df0afc4788273068625142b881570226237c15182cd06d2366437287ef0c7a2ef208cc1a712860afc481835906b600bc2368c590bd617a435f835711e200cc49086e30dba3dcc1b2863d05ee1c3c4a2887902ae27bc46f8d5f00aa1d342d940ed8aea069449681a70066317c82e85010d7e250401781530232096c1e58cb9076e1bd42b485e90bd636dc0ec80ed142a18ac190865d00fa37a45bc40ed919224b412d86f502de069c4a188df057609ac2868937098205dc4168ba1061a3b4c14780ed148a18f456f41d9986613d208cc92d0aea069462f86bf005e054c4a281a7128600cc478811903b215941bf82b5043a11bc4dc88df02ae34f416888c8843b00cc2b488f1034a317c35f802f02a641744a081a7128617a4502899f1e5a0b2c14d88c9098208720ecc0330ad223c462f86bf005e054c2ba905d128214040d3894304a2099c36886cd0da623242f481d906f6267c076821d98ba24da0eccc5f0aea2324019898d0ad2240c82e89410a0225140d38943056a055c46f82cd1162317449b84c10c6605dc1d284a3103a1ddc5fb415780463efa08cc92d18be1afc01781530aea04641be82650da6076208cc92d18be1afc0178153023200cc4908575043a2b2c2f385e9116213742378913137216140ab88de843b0c342ba905d12821ac44a280331242148c74e8a050666087446f84c104da414c7aa84fe87970d5c62f86bf005e054c65c85e91d3a156c163c26515f9055e019892108fa24b40d38943058e055c4a280230f4a1f9c4128879058e1c3c5e0808b158e0d141d3c3e10155055e0d38943006624840ab855d1b16337413580d30b5e3d541cccce312250e4e1358cf6871f251449690171c522e4a1b7c2d7178d0be6440884510ee278454c40b5816a0dbc17c873686df0be403489430d620cdc4fe832711be10b42b088f10dc624b41338e3c816b202c034894306de232405a89fd00421cf433e86a1126e3d541c7892d0ebe2b6c71088de871f0dbc05a89fd0e7a1a8449b867d119225040348943190a34a446f40b580d2250c353873d066e0c9c46f88f11c7a24b40ad80b519bd0dbe13382d7195a26944fe42919b862dca0b0c9ef0dd2240c25184a507120ebc02d85f9128102d635880b516e6176c6e140b589ca289c03489430d620dbc20886a708de1cf473c8c810dc60c34193863d016a237c13388f1107e232413682c50e1e21e4522880916a20a4460d8161120625042fb805a86df01a44a189fd1cee19f435089371eaa16bc64288df063a2324162818313bd0c76133898e804f21dc3f289e110f230340d6802685f301a44a1867d0d42295c55489370ac624b43af894112060ecc555423f8c92099c3028dc482d714f43428e34810302040b5803716b605ac0d38947093600dc0288921146238dc277891307b6161c175882513de08fc6af40818102) (q (ReplayFast.packedGroup 6 0xec25b8e9d021e013404ac6b90b6a050c763404d80760b5404e403b8056011c01b8489154a013401d809501ba03a204ac48909be21cc00d801d006e18041de8397072a1f1482584d709a209fc03a8f050926026422f85ba8077013401b8489154a00ac023803b0042114404a809f01d339645818d46813f00dc244804d0076008422884df111a18041dc840104f60abc8258e0d005e02644da813512fe005416d80c8812b0114446860108023cf2041c6f91cb20e5c816403b806e011c24484df009a0c8c0f58303060e1be472c902d12e20e6c01d404d8912137c01580470cce363c1838bb50036365c548402b808e00dc6008071012a07ac0f8804100561be472c82f5009a137c04f80e3004221cc1ca84d11922020a071c435152d027e3398957080221cc010404d812a00ac18082f51cb209ec37c8037008e3004020892103e207ac0388c4d197e25144a3804d01be16d404184ed0096027c706810b028600bc20386730cfa244c11680e2813f00dc01586f9008e3004038809503d6010472c82f504f6013404184ed009632fc2da830103e2027c25d80e90ce6100420380210cd600ba074c047180201c404f84bb0a4600dc01586f9012a07ac0208e5905ea09ec026808309da32fc626894501be251c490867d1226038e23e82eb104a287471a892c813f011c6008071012a07ac01b804100561be472c82f504f6013404184ed197e16d4626894501be251c180892103e20ee42568397072a255c0108117029a00bc23084630db21b5404f847d05d629d44218dd51259027e43d8b0d121d020e6268037013e0ee44ab8083004212dc087871d0dae0df204fc4b510ea10d42138672810700dc1dc89570042361436b871c809b00dc2748e9d1852315c25a84b71c1a255c36b8d84805700dc0238c01012a01040f88071111a27ac524867101c60c14015843b009a12d425b8dcf085640d410983d7197e04e40418f290b69020e2308143005d013603484e909be251406f8037008e300404a8041124227ac446802b0876038c2f780710106014c6018cbf128e027c48984e901160134451409f89d2137c4a280df01d22482041c4e909be251406f8037008e300404a8041124227ac446802b0876038c2f78083013e04fc3ac896701d303a429488e511b609ac10d402b808e038c1828037180227ac2f78071111a025402081eb0a4604545ba8e9d004200ac100805308a2020c26a875901d3251c4a280df1242011c4b382571eb2235c074882702e9095e1358913043711f468284c2840302540f8802b005e00dc0238c01008207ac0718305022a00842188e9d00e22234601903500d612bc65f81390286010c2da4139806e0dc4390402b806e011c6008095008207ac0718305022a008474e89eb0ce222340158139206a12bc65f846708b611c209cc07108d6014a071c095006e011c60089eb0ce201c4446804103e207ac06e804501c60084017845104023a742168138840300dc0238c0113d601c44468045012a07ac06e802108a207c4071802f0ce2010414184bb09d210ac09cc3d708c21e3c2da404183e207ac0208eef1d7200bc22b8cb720b20c044be4095808e300401b809502722234022830a827304e404a8047180201c437c827b1cb219ec1cb84b509da38345d187168273011c6cb82010271070e7698a68812b02540e18201886a109c33b41c3808e02546cb81399da62ed45344095808e300403880370976350c1974047806e011c17e8139111a06cc0388a4901ba011417f82f31eda3f1c35d8b69176a0cbc12b8677012a12ea09cc037008e0bf444682ff154a180c2458139003a10343328037154a12241ab848b189a251c4a2804702720bf410d8f6d0212043449084730c06223417f80cd068626bc10083ed089a112c607850b106220543f48899162a1d747ac8c5716d222b4487826b0386262a023c037008e2a940f982fb18623db217dc04717be0c945da406f83e628142d8404780e2011c1af8921068600dc6268f6d06aa0d5c4a2894705f6351c03785ef061a3b4c1b186c907fa1c8450d809f09d216d461684670eba14a464942fb9eda00dc4468601080e0bec35d867a80df0d5c1af83551eda01c401b8e5913f2351c18481eb0cd219c4336806f00a60c44664809e88d701c4228809f09da282c21d445189be26c2037c03700de40d4010846708a2116c2358e9d095e11c624785b488d700dc21b84b1091e3e8c2da4467936a11ac79f4047806e09ec44683211f8e2f7c0238c02889713a42f2435f806e122c552848b1eda1ff420485511d72148476981eb06be0c2437c86ac887701c42768d0a887302041c2442f896a2f6c25d44298c06387a14ec7730c520a72211c6e90c222a0220ec5fd19350cc63a989a11301076635c86910e6e07643a98ed106621bc44d08bec86b31ae43a987570dc61bc4543835908e1104e138876a882310142c08960881f160c0128740880b21e443b8a1d13c21e0c3a0408f864e0d5c04787550ea6314421d86cd172d0f9e3398e730dc10f96190827b054e0a8c16581a287c31a1c103888a87b715fc59d888b0a7e081c18743cb8a7a1a1459d43b78d0e0c5444540498e06119c3818d3b00910e9619b8bcc87332e340e3813b020e001a1b5c9e10fca34bc76541fd827607f21b4c0e31d8d0d9636586cd0d4e) (ReplayFast.packedGroup 6 0x2760158906812b00ac471408380561c12037c02b12750146015864e8087035428340338056010c019894280871ae40ec8691186a1cdc19c89fd0662109c7494033813a020c037804300920d5c04a905d0aea237c019892100a2405c4a2893712260aec135870d10f221dc51f8a1d105233fc52087e514e62d2431185f30d1215fc187409f84d634e204ec0431259025635c8e1b0de203ac1ab8c0100de28541f28047020a2ed2041c043125a23c40219017009200cc4908051009200cc4908945013a1ae40378033124214a40418095108218f476085c904ce3c3204ec5771225025601989210e1221e44a28083902a141450e821d13b60b94414404381a61ae42d986f120ba317c57a804301da19ca021c6b918be417457a8c9d0b46010c0378cb50b661bcc227803315a603b401582b504be16942ba80330e7e3f2c36f8fa1034a174c31e864f096a0b5c42d85890056053c4a7406f8d7200cc2fd868f00de19cc04184f3012a417462f84570b4a3f2c56981a510d902560698083810601bc35c868f085217ec33981df00660d5c2798a1520ba02dc0bf4083813a025404080830bf61ae4347867300de00cc490809f0c7a192473980a11b1218e42128fdb20ba31c47b983430ea22fec01086f517fe1c3c43b87e514e6244c23e82eb042a2f0422140a18d1e01bc122823b06b1027e34785fb0c6a352c1c6409d8bf61ae4347867300de39cc14285fb0d721a3c3398e73012a020c0378649002a41747e5832b18e23dcc3718d8903ea0db431c80a101923f6c25880c0812b020c2fd86b90d1e19cc037803308ae03e45698992810717ec15c40818056250a03ac09709b501be34787d080d339641bb40478cea077c339404384c6096a020cb1d039a27fa01bc4a3094a017c68c402b808600cc023894700d2251402080c7006e2b8c08e89c9005623c445888c9125a244c15e875d15f5010e0208047023a2484021805188fa244a021c047008204740218947006e272419e80c715c600ac47888b111922bdc48940439242014423e804280a3011c020811d1225010e01588f1008e0104063811d006e27245718273067a38dc3a588b11192244c412882b057a022c47b87ef05621ae45854041805623c401b8041006601a40288947128a2da402181931a59010e02080690066014401b8b69128a00ac478806f008615246a4406f8082014401b8b6900d200cc4a2802b11e213a46a4404380820144245802b0e8d010621c890300d201bc4a38e2300860104490802b11e2251446f89131162008c383406f8082248401588f100d2251420a88de808700dc62b802b0082170403789471242137c47880370086084c36181ff086234d41e1811b00d2251420a875d1cdd01be26f8e230086084c71981fa808301bc49684391206138c01b8a1b18ae279c02080430ab607a40fd406f925a237c0d38947070a10e4490802b11e200dc0118825122611f42c3890318ae0baa025c2991b61010626f8489096e36b4057821280570104489822b119201d4020806f00d2251419e8081009600ac1708037056e25044818c571162003c04580830066251c04a87a714ea02a45fe8c8b00ae0f3c3f482b704d6385c6aa8393035a265a04ac89b1a2e1fe2041c08b12420f342948b2b104a20ac40a87ab0fde141428180a917820e4c09280f307e2306203ac92d00df00dc1c2808100de240c16c8cba80df01bc02582870056011c27480750486331203ac037070a012c0238c290c7a010401589211226232423e80751eaa414c3ca893680eb00dc599804680df0e14040803718ae240a025c04b11be0e1404080371392240a025c04b00d2251446f819d1d91012e46f803716d201a44a28041005609ec0ce8bd706420b3c5238e371396251c0bb8fc71eaa414c734863d126e186c4248a3706860dec183812f009501360b48836809702f40ae404780d225140408902808301a44a28081120601042e6829a808306ac5c5806903c6251407a890280772c7c487402b80d22514040890304a6012c023804100e2071c2458b8d020e03341cc892108e600ec015894514ee2ed46e0894701be1ac41f6850b102a22647c087408097011c0208071038e122c5c68107000e04bc03783991b1901060158037154a012c1b4804b008e00dc4468601060201d433c83970082365c5624041809600dc44683010c0201d433c839708022a94020827b009a10bc129856e809b012c01b888d0602180403a8679072e09ec274804d097101d65da802b00960364763404b806e00ac02380e9111a09ec0258667060e281403a83b91ead01d625d84b502222f6a025c037008e00ac074888d154a012c03a8083097212ec12984e90129020e1dc80830041025601b80410076223401584ad0ade100404e4075806e011c01580e90096223413d804d86223832020c04112e1012e01b8047005603a43008aa500760134088811300ea042c18381a9009607c4337809f0962025406e802f006e222461440dd88be114c2f2409f806e011c01580e9111a00ec04ec21908ba0f62026c037008e00ac074804d072e19bc6cb84ba809b00ac35c80370076011c01580e90c020134276804b09d22a9433c8041111a0bd482585b5013a045c0a68ec6813b12b4087821902861174017404d806e2a94023802b01d2180433c80410036))))) (q (q (q (ReplayFast.packedGroup 6 0x20413b80b5053616bc5a0892c84ef03bc0f48049086616bc1b28277126a24fc4858c3b13de0fea13bc1e901de0d94219865104ee240a1b2c2ff053509de2d782bb0e1e24b412bc75f080d03be1b282570102240c46f89370b5e0aec387887910963d5414d827701dd0d96348829b04af10cc0f489030b5e11dc12b88de83d3289c65a80810b5e3d540f482bb0e1e21e4425890308ee0d94414867d081a02ca1b2c9ef08ee20a40598e630dde384212cc26706ca320c6d1824d08de27f412c8e76864f24ac47783098ebe312a15cc29b0d52295c15c8a9284c33db41be4257925a240c458852515f108b61de822c843717ec10d81df04ad00ee01d88ac843b23b44778c3b11d108560d380f5047637ec813418d831a0c9c1cd8a19079606a20c6c327043a085434e802103d609840c6830880a72f940294415922611f43a540ff8caa03fa209c47717711036375826b0c320ecc46a43ab88fa14321c3c47713de12942518c6f102a10341d58386881b11dc4f7881518de12943b58ab10f62355a205c9ef01e631bc61b440980b60a4c3058422865b20a443c85af0e1d0ade52f832d04f6283452b900702120ada203c5250af211dc43b82f91cc9100e18683a081e711dc4f780f2830317c4341818081e7205425280f319b106060c0861a811b02343c6426f830611dc2f8870f0a1a21e41378271109627bc34d861d075a3462200c70f202221e42918a4519861cf21d6c4770a623902077c67d14ae186c30c80ef0759017e0ff86c68033017c00c422188d20f420f4c1e9034e07ec11043ff8a5a016a1fdc2bb15bd0fd648285f11201039e073820104750fc62c3881287db11dc62e43e38be6016a1ebc05b05250f3e42589ef105225644df42ad88ea0ab21e6c201005d03c623b80f0812316440488cd2879703845ef43c983e601a217ec1a701e9029e0d482fc80af015c04280a6878709bc209439b8d221cec1cb8ed0873318fc49542918b5e0a421cbc1ab04860d661ac80e71d8d0e566528dcf0cf10e4e0fd81a3194e03d21c6c26b19c50e2e4528b2b11d5034612180d104750e165098d71121d0dde1a5802086e7223460182a686e3056c27582948653060c194412d825a37d21b7c57913c5088639a8739044203d45be823a86db077c07a410d88da002c72c8bef135e07cc086832508ae34242f4436982b20db4735436783ca0bd44dc82650d2a378c1c043638cc6198435983f486bf3bfc772800c86bb1be4301860119a10d6e0d5867885330a8437c86fb0c723f6c14c413b848603d409d8b4486b3038419f8bef03650cfe0e686010ce505460a88c32867b0d9c7fc83610e7a31cc787422f845e0972184c309185e086a184c6f90c0206cc184421b83d640b47b6821b1ead0cee0ef8f6c860f077c12b8dc1060d0cc633980eb03560082197c1a3057a0b2417e432b93c221745bd896086231d0430685c8861f186430f85f5040e061a17fc26705fd05565308155064a0dea06dc0db04750aee46f82bb01010c2e1338dc5178627fa183c2f503520c0e0ef81ff01e90c06191832517c5013e43b89e10af214a40274213835603d20a8c9fd06760c9c52b8cb308de3fe4787901906b904de04c81510ba204dc109814285ff1a9c52b89fd06dd0b1614382c501fd042e0068bd1021607845f142fd836608ea17dcdab11e10bd60f281f500410bce236845916863f3a022c00900890bae0f281f518c22f0c3738f6d04b10356073820102a608ec0d380d485cb11b40ff85e885bf02f41bd406380c627ca16dc64904ce054c52c8afc85b326e42378aae84970c74324826709e6004c641824b039d0b56324826709ce18ca167c6490591091e32486e719061b7c1268247060e0c0c07086f915460492164c5ff16d90af62fe83bd0c650ae610e82b884a315e412842b9842a008215bc71107420132158c029009a2e82157c21303b200ba14dc7370e6a08544fe429981ea2a6c121428d8e1214bc4af402b87c630cc015403d8ec211f443c803d0d0a2902142c63f0f99064e3288192850709bc58c42818afa10f213fc47710b1098e3b083ca808f10a4023408f8092023a12bc01b0501094e27d8570800f13ec003400989f60022121c51f124108ee28d8920836706cc490422da0b62482115c5511241087e2aa8920843b1564490421b8a26248206dc0db12410386070892081cf039c490421987fe248210ac5571241084e2d589208403166c49041ff8b2e24820fdc595124107d62a7892083d3153449041e58a9624820f1c5491241077e204892083b3169c49041d787f624820e6c40b124106ae201892083533ba449041a7892224820d1c48b1241058e2168162833b09b40eb41938c0e0a320bfc2bb06b505d63b081e482d30e342ee415d8e4e268a0a7c23d16c101b677f806c829b13ec1b9413f862a0e2a09cc6f9043d04d63ad8566824b192436d411d8c8a0b22047cdab011d046e166833e822b1804157411384f61972088c6f91889043e16583c8818713ac061410b8bfe1232083c50f00dd041680b8080816f3afc05b40ff9822031a07ac519124103b6290892081d31c3406fc2c1116101b6010806d137610fc0d1402b805603fa06ec02b1c2503660158c7e81ab00ac5b340cd80562f3a063c02b119902f601582de816f00ac4a740af805613da050c02b122d) (ReplayFast.packedGroup 6 0x16e37485f50be60f74204401180220202015c31b0a86018a008c9030032004416e88df006611dc7aa805b127a14bc82980b30f7a223c398831311de0d5c015814680b7004401988df1eaa166416e4011802224da00bc0e1176a0d62008c8df0b8216bc05089470eb60ecc384801110f21ba42fa85f3109627bc50e828517a6340402d40118e12377c43c887f030605f40c2884b13de0f3c3ed86ed07d631f400b877f101a14746b2810119ae0042050c0191289027e3848879143a34044258c430fee1e0463e876504e234641458dda812b0254384409d8e1a02566898878811f0c94130408d8032254c49f88d10652253200cc0a10d5602845388a27014232d400c406f9bc60df200cc01900de036415c809d012a11dc04f80c701420bec0c18b551092319200cc2b9013e006446f82c501e2023446888bf011e11dc0fc819c81e3027c00c88df058a240449f8477011e0742046c09f11be0b14135808d120a11dc0ce408d813e0b140c489028033027c00c88c7119622ec4ee88be80330aec050801911ba24e40598901011a36ac47740ef9eda00bc0a9837a811b027c7608da50bf217dc1a4870f10f221dc4f78a4503de27843f283ad18360ebc5278c0d08321e143c081af011a1daa00cc0a11b560aec7318019120a2384479818308ee1904090887913de291455a880901e2306c1f182928033398c050801902b60aec04f80ef031223a40c181210a1a21e443b8413148a1f942728293083200546f64019814203cc6d5801881e70aec48288e1116604640db4019857602842e080ef0312006445340ef91aa0fb446940198c82027c07f812110f221fc42589ef0fb6060407788d508ee2b341d9800f1aca006425340ef8c82048443c884b030221fc3bb8a450be2060c079861d11260ec407740f38c82048443c884b030221fc3bb8a450be21c9c0c1861d0c3604745fb83b10752089c12a831f07861f52050ca270102028419b809f05720e9407981510e7e271402489d114ae216c7108133118e231446588bd118222842f88577159104ce04f80a105720e94079815100920cdc4e8873f10b6271452b8e2117f604cc0c6827303390636477838b15de0482099c13312550546050868d014203cc1d282b9013e054446388c511a2232c45f88bd0ebe15e42f8847707dd05460a8893f121625341f688f882a30afc0f48641026615e42d68151031a2622099c8ff125e0fb447640f3874a0ada050c081144e237c05081330d422e5c73182b90576027c079804919ba2744209852313fa0ce421888f1043a18f43878879148a20a44648c1b02c108763198c5b0c7503ce49680f3014107be23b89ef148a09d463684a70946306c1ff40a1944e02820f4c327127d028605082b8816b1d7c2c086b313c5028615d809f016a104c050808f00660746731819d9d823d544ad40a1928e067405a82bb013e24ac462890f11b623fc3208121030609bc135887910ee11044978a45156a29cc2f98d0300661a44503830d126a028439e858705c2148c20540b5816a012415d809f03a224fc468890b0242149423b887900f63c620e8c0b50092067615d809f0ebe0014386887913de06743488b970439067615d875f0e1a067412b8904833b0aec3af870d10f2291404f8727031a235448088bf07ea09ac5c781d115b506363af85790e1a21dc4f087410d662bfc43c88150a4a11dc77a8cd90a060be413a803507e6265a05ac0490576027c49588c511b623fc0c4892f0d222e5c05a41898c8209ba079c6a1172e027c0794133813e273c61a8a7913f903ce4a38e3d11e103be3c4800f0fae070205ac9470ca203bc47680b5000903be3af8e3d11de22f447482571ad502d613682c50ebe24ac46288ff0c82060c0908879109627bc5228a3319fe20a41498c1b0af629fc2f98d19153e016a050c947013e02d447688db0142001205ac09f0ebe001446988eb11d20b1407940a184da027c162875f12562314487885f11fe19040c18121080221e41c483b5148a33fc60d83d6813f0bb404f80b5031203bc050891b1222235c16e8a27006623ec55b859881df027c15c80ef08fa0aec0408133011e398c0a3cf55065904ce04082bb013e0ae4077847d127e2534473826b0be220a443c812681df00cc4a3409f813e36ac04f873f01de29c415d80b5031a02047318133122224544758ab711ae22a431f870f10f221dc52288290fca224c20c8d55028e289c2094147807e1fcc4258a2703de2b3455a8479033904ce15c858708fa063404f873f01de398c7aa8146813f0634040873f016a04cc15d82b903d20b845138413120609643af80f30e1a2adc04f88d684b3289c05a82b90826063412c40f38b0e1d7c292870d05f2275c43c887715fe03cc3d7832a83d30ae439f81330576020405a81e9121e0c2447541e98e7e04cc15d808105720c9c731818d08fa161c0a885f1105221e4386875f03d10546497815111e50966495892f0be207a639f813311b609ac15d8081105221e41cc870e8267099c19b82cb14da0d446c38bcb0266295c19e418d81020e9415d8cb5016a289c4818651125a3d6c3af88130e1a23c412b818c82a31d7c40940ef82b6054418e40b584ce01240c480b50d4219246d180ef0d4222dc2168cdc81df192434b86a104b213ca05aca270092251c0f480ef05fe)) (q (ReplayFast.packedGroup 6 0x1ac0d18343015e07bc09c84b5045606ca035c2d70c9205fc38688770106070c13381dd146e068c1a18abb02aa0af40d9806b045612ea06ec003091204c406e894702fe1c341df81c304ce19240d98a6102d2034607080d08367099c1cf416982fe0742068c21f01a103764a3817f000619240f4870d0386099c0f786f90bfa17fc0b481770336189c0e881b301ba087c115802081bb03741978055055e100c14b41ef8e1a21e45228a1d000618cc31b867d02ee1cac29180dd00aa298a0f4c48909c20aac4398a9483bb05fc38681d1806a24b20e1c8f102fe0822098c5fb0d1e0b52061ce9d02b60dc4769802101863cc409841bd805a1aec12e406f9d3a0994191806e836f356c3c6834f0e8506c65d48a2c8007000c04040198032094a0a6c019029906be00c838e832700640c9419d803209fa0c6c01910a5062600c8984830b00641a0418380322a9a082c0190209060600c8c0a82ff00647ce417d80323b1205bc019016d054600c894a828f00644844133803224ca083c01912a503ce00c891881cb00642b940bf803224f2021c019119d00462448043002e3db40ec8010814b006449e892b020e2e4a001c003126d024e0d1801700860cec12140438062005c7698f57060a07ac72c8021039a087c12140358af203ca001c019006a000c16e8105128a24b42948033017d00fe344853d167500c61158693072d009600b830507423db4157801183be03b2001c019014200d47ce89471412275c01886ed00062c8c69740038022126c01a88df01ca12fc50e8d01125a08f45d8876f006229143c280250c7a3b0413380430006008c3208781100e1f1c3b488610f86215c0d881dd0126103c01f870c81271ba433f866307220d8a01fc881108a21dc3f288f10ed21e843b786ed08223b2c4b989410686005c159803f0126121c1c18a4b1cb20294182830d0ec5010e2bc8483050603cc55f4025897e270443b89e10fca05fc50e8d01047a2ec43b7881500461da443087810f5a009400189c110ee278440387c710ae212c37481dd0086103c33f829106c5010e50e8d01047a2ec43b7881500461da443087810f5a0094001884b0f8604cc0d889c11102211443b87e513c21e8437686e912e60acc01f8093090e0e245bf8a4b0c32029439489c6804b270443b89e10af20dbc4fb84850a522bfc35b8445004a010a099c9c11102211443b89e110fe1ddc374818313562b6c4b68229081e25cc3948b7e8063004424d803511be039449684890b5e270443c8877143a008c4f087e5047a2ec468088f10ed21e04430813304d620a42f78f550be2347c00b840f006216040bf89728063278c58a86b10062073433d80ed03e20aba099c9e10af227dc294840f1cc903964968f5b12261c3443c8877147e28744f08b49047a340457f812d0c7e1bb43868879148a28fc5a48a1d1a0208f43c0848102fa0a3c23e878910ca21dc4f08aff1102211442580e51bae103c3948464825b29cc4f08c6b1a65047615780ec806b00d446f80331eaa0b7402489130b5e0e3202dc6e304ba11bc0f881c280af1a2c39682070c3500d608e803504ce028400888df128e1d6c38688790046015c47881a303c6039c00b8ec70476090c73681ff0356367202bc0a1128e237c08e8035002216bc01188f1024222c43ad8a1d175e340452286510b821c2c43b888113c21ea402d89131d9a137409681330e5614cc3b787810f72347c0a5805682671a2430787810512347a096c84b15aa1e141358829090605f4583411d81423e1408e4121863a0dc4769411d8142004424d88df12821c3443c85c10b5e090206dc4dd03c607ec5658214806b02847c28035128d02360288066806b028446f808d006a0042033cec70dba1b7c236905e806b019c26e8ec108aa21dc4f0887f0eee23240c18229006a0472033cec108aa21e443b89e110fe1ddc50e8d010046212c24d88c911e2244c0c183f7045200d40d181e301ce3b1c6ba8a4d01ca1da43c2867d0fa61e741e18429067e0954152803117ee019a01ac0db006904760f18392823316a4010408d81421704008849b11be04643ad808c8233414c7aa8ec108aa2b6c43c8241119503fe0e6867a81cb18fc3868879143a1cb439581011a0221dc53987e5148a212c07287810f0a15f464583c301fe186c1ba829281ff05f424083da815b003c05640f39102211443b89e110f228745c985290cfa0c42034c069005d018653989e108fa01840968d7081e339c40174035967614d438588790a66287468087810ed221dc3f289e110fe1ddc40a8a4503062b6c11486e91a3e30f45318961006a162c6ac89e281b71a2c3858879143a2ebc34487890fae09543c287690cfe21dc3f289e110fe1ddc0c181bd12da30f40d6872912c2120c2c58e6481b3080406d406382b2023a030c9e100b6356c6c8405b94e6278423e8d711b2231ac2c7823715650046040890305760064008805b127a041c7a2892b11ba1c3443c8877110227bc50e8d7913c21f9442281730e5e1cac32880330632368449f83af1c0e0be45bf84a900c205fc593405b91be016c16e803308ee09ac0a3405b8032004446f8f9d0b5e2514386887913de291450e8d0100c61bac02d40c7803224cc4a989e11f3a2ea47ae82ad123102ce3b48d2f12c1027e168830a80c71c3443c8ab5013d) (q (ReplayFast.packedGroup 6 0xe469888f08073034c619401180c2001446f803305ba00e44a08011122622c4464826b01162bc4322800f19c621dc44085f90bee1f9453987a919ee1054054807f1601004601c805b0006018446f801111e2055c464403980b6000c2e08061000a237c16e803900d2398c47889131162008c23e808b0f4a1f9c4128879098a33dc2238089074e1c3a034c15f0c920d5c12d82db1da61bd41858203047d00e613386491dbe00e404f405b8142001416e88df00c2016c2098903020a14bc4c1809c80b702840018607000a0b7401988df00c201a402d808f00de024c33e81af1161024e324835700660b5418582cf0df207f4280408f9192244c082892d007a2ca2037c3570c92099c16b82d102aa0c2a034c92f122a14a43b0857708fa1c3443c8a3f143a20545208b490c46140c20b8da080c30124002403d8aee00f202dc0d90f9e1c32023c52f143a09d41c383190e6100c65308118803336444b288ea800b001404040118242023c00a805a800b251c46f80dd00d2001400c80a10eb600443868879008e02843ad800305b61c3443c8a1d175e21dc4f0801500b601841aa82db02a61a3c018806f01762b0a02dc15306e20b1c061401180d20064050875b00221c3443c80479206011c489401180d2006405080dd000a000c00880030eb61c3443c8877143a27845d7805b00c3244c4a080610b8e024a02dc5fb0d1e3b1c018805b01d619cc2ba8e9d07fa0bca008c15f0022099c76980af0abe05643f880a6815f057c53080210336092a053c2670c92057c01780af08da2f145a1408f89d604840ad8371002a3b4c06187130d4a0994117802e803303740348005011e0d5404b801901421d6c05340bb86aa054c2378ed305bd00662d0815309ca026455785e7028611bc0848018812f16840a984dd052a179c2788afc811f028406e8069000a000c3ad808f012e029e386887913de22c46b3890280b73b1c0178f6d04be018c530805a812f13940ad820f04be1c4c3f8830d14b2337c31e8cf8811f12fc00280031d9a137418080bd0176157c74e809714c2099431e89c110ee278407380a70bbe1b8c35889ad0686023a073c15b106a1c4c1be802f1922302205dc4bf1d9a13741808a8b0a1200bc7b6825f0176023a05ec4bf1d9a137418086490242025c5458dcb0a123db472c8ba3060902be5308649024a17ec641409789ba3a74132855f14c202bc37386df1786320c04b85df1c9e0934009837f0fbe073c05e40979d3a07a431082bd0dce2f0c04b85d314ca134a053c0bd0701023e05e837880d302044a388df01ba029c002800300d2023c05089411192240c3ad80e7122611d409a870d10f221dc50e89e114e621746f885c718d606dc3c040e781421d6c48180691282170408e88b10b8a191443c88771102310c50e89e10f522a342e3812880d317ec3478017060e3db403481c71d8e06a407381e504360bd2094ca8f0ed21edc0a5408f82be19240478ed303ea2984175411d83f6056c55784e50bce11bc23682f51da63db466d40dd928e020446f80a10eb60372070c1e309ba07ec10a40a7814e0202068c2011d8d029e0508f85000a000c06880a701ba237a053c0db03c6068c07380e1005e097c0318f6d14c2020c55d89f5017a0dfc1bc83011da617842eb83bf086e086405340e183c6068c23681ff168603d453081d705e5037606c870c81a300140f1800301a21c3404780d911bd023e133815f1da6091c530815905ca023a06cc879004623c2068c64902be078c0d185fb015e036409240af8d1e019a049c1710f0214cc3954005800a020201ac1a7002e00d41928ed3066206ac35e811c806b069c057806b04be0aba002c947125a02840bf8005006a240c38680031696060c46f8879143a14e4397830d041627bc440884510ee27843038bb10126037201ac035010102be0d3801700d62f7c0ec82af03723db435e824e806b00d44a340938ca2368420d841f0b92128c2ba847308ee01aa01ac0351259011e4f7852f157a344a01ac17f000a00d438680471206099c00186490126028414080e111ad024e0bf870d10f22204422887713c22874328868f04ae028400b85390e5e0c44186857517be06a4035403582fe011c0028903006a24b2034c017038e19d43398331067e07c40ef832500d100d600186490e1a0284440884510ee278443c8a1d04ce00d47528539034e19f43978311061a15d403580e111bd01ae00b80ed039a077c72c8bd8808f237c0bf88f104120282002c005010100c634785fb0e82011c3a24011810602ba002c947014205fc0358005002224b4001870d11e221dc4f08031146e237c3868879143a2ec4440884510ee29cc4f0887f0eee3d6c489894111922bfc63385c7080a19143c08769025a047c09484810fa6173c263817907be0702018c68f01a2068c04980310436087c010401191be251c0bf806b000a0284496870d11e20044070c87910ee28744f080dd976225042e3816b03621e02008c011125a000c4eb80d18af21a3c2fd8a130e82011e58a83430d6203ac02381a1083a2fcc72c8325060902be324868f015e0af472c406b91be028413380030c92070c06e808300d60efc1de8e59015e251c0d981dd14c2068c06840af8c921a3c52482c900e101ae0bf80dd0e1a21dc00181c304ce19244a381dd146e) (ReplayFast.packedGroup 6 0xdfc6318c5918be05bc4cd85010da218ca011c0a30066250416e892d020a1c3401e88791226344c0578902803b025445340198b5e006400880331eaa0b74478890308ee09cc4ad401b8092004200cc5af002200cc4a0893711e23d5482982dd0036232400e827300320eac489401989ba006200ec92d020a14a459d401b802200cc4a088f105ba1c3c1398879143a20a44fb847d125a244c06980928033000c76f8bd102361c0c2cf8a1115420b0c1998265157206940208e9f0136404c42340118142251c05488f10eb6009c303801100360074209870d10f221dc4f78a1d13c2018400c89030a5e2c246e98d6109460c5420f8da10d6602f200ec003004e1c3443b89e1010600643588023003a0cd403c855f04fa01c425d83bd1dfe26ec31486fc8047000c01183bf077a00c477f862f137612ac3f14023800629840b380230ee612ec25c8a211d39008e0018a6102ce18e40cf8e9d10dd006e3ad870d10ee27841a483848023000c01380b90176000c01380a911e21d6c4e0887910ee28744f08083007e170401b802312062c2423a80110bf6017c347801d003603841ce81a91d321bf40e68efe80bf000c2fd8a6100be002c1ce8fdb078210ac218867301a2033202fc0030bf606a407286fd004209a477f819f14860734291813a802311d43ad80111282038c1db86b505ed008e00181e3004603ac53080b300160e740cb85ff1dfe0efc5f989bd1372099411181e100be11b401782011ce1017e638805f0bc502ce00181a303c603ac0738a61016612ec3b980f08167000c1df83bd0c5e02ca078c00303c6068c31c84bb03220034237821919dd03ae00181e30346056419a8079022e12ec13e822c81cf000c5308a2f057a1be42ff877303a612ec31489bc8047000c0f181a30bf616e418182f107b2008a071c75b12c900fe05489c110ee27843ad803e8153000c0548027017202ea05ec3150f02368409f8d5b135902ee32288c88153000c05480bb138221fc3ed8879143a12fc478875b004e181c05c80bd0b82240c584852f1ac2374c23b8315166a025420f8da10ed2194c3ff880f1192162c11040a9938221dc3ad84bf01c6170405440e5803e17ec34c81ab1d31038e05d89c110ee1f944f08879143a23c43ad892d12060bbc6588ba71696160413989651a5e1e340b88ab281c33f6c2f683c081bb000c00f81a70bf606ac8258e99055e002c1ce8a9d01e9036600189b9004203940cf800305320aa205dc9c1004e02ec05e80c38006122426e8bd117c6007c199819f14c2099420e82231dfe05b44dd810b032232442598a8b01e102f651f875b125a021e03780868177270443b89e111e21d6c01380af01c224b45d38879143a32c43f287f305de1604139834912ca34bc3c38ab304c625ca059ceff001a26ea057c003059a13840ca402781423e1449b8947015e009c47889131206024413983490e1a3aec43b85f106d502be01380af11e20fc448940af8006009c0d180af03c640cc478891311621c344b58d26815f009c386805990ee278401fcf5b05dd009e0508f850142009c49b4037869209cc4f087e500b22b5a013c947007e170401384bf11e2240c386887910ee27bc50e80a90a8a00dc68940a991e20d2413989e10fca0bbc02ccd2f147a0162053c00320a60b2c133818b06ce0d1c042407f80de358407e8d5e807f24dc4a3870d1102211443b87e513c221e450e802711e224b4481807f0a8a14e46588ba9007e2dfc13980b280b304ac3cb403788ee14bc6af827900b200da042c67d1672414a03fc70d1102211443b89e110f228744f7888311e224b44818545169614e46588ba716fe08f43b487810c2618543048961029e128c3a186ed18fa08c411a878a804f02847c28947014e3b04385887910ee1f944f0807f097e036c478806111920bbc013827312ca303420c858b1a5e2acc0d6808512c231b43b340a7800601fc26e848917a2027c165811b04ce024c7fc8f130492294c64882110419027e0018199031e3a741bb40938006099c08d82cb09ba1224567835114de11bc2ad80e3053e054c54586e31c9e3c4a03fc0a100fe23c44a38ec102fe115443c88770fca278449b8a1d02fe151449682ef007e32c45d38273014d01fe478807f0b5e05fc385887713c2251c0bf892d0af20bba03fc5af00060b2c0dd817f091212fc385887910ee000404f86f10dea1e6c00f822b0356024c00282432096132c5484001943a05fc8298f5502e624dc0378a1d02fe1cb418a83171096126c03f86190c36261c1348389030e1e043dd80010f25027e00182cb128e24dc001865102fe1c2c43b87e513c221e450e849b0a8a027c186831706ba1bf4134892d05de00fc5d380a78b0202ca04fc17f0e1621e450e854510ee1f944f087f31c921cb4210809f19621e2417788650b0209cc69786b712c9027e2e180f717010276001807718ea087c115810e812708ac1578004811f01bc0bf893f1256021e294825080ff000c0bf8e47128101be143800280d30c8c5d94061869a35da02dc11f010d011e1f489e280572e4c395852f11fd008e0e68c1e802316441a68744800b069c1094003857602040508061000a237c008800305ba104c019894112062324297826b00562bb432288791b4a008c0b08687008d000e008805b000a237c16e800300d2)))) (q (q (ReplayFast.packedGroup 6 0x56c067871306f60d5410780f30016007202cc003028e0004190817f0266053401f815103262b340bb82a900aa0a14254847908f614ec0bd403f80020044063402380060004012862b1ee20b3419080a3002a3b04387887910ee28fc4f789e10032056c067871306f60d0c1aa820f003a008c3ad80951ae223ea00cca1d13de212c00082e1007e0064002c17f012a0014485403f80de05fc0b9815d1e8a040464c85f100ae2b546a04025800600047b882cd0642028c5448903007205fc012870d020e02fc099818d10f221dc31f884b13de2784063814d175200440a880b517ba2b340c98683036e05dc3c082a90a76391201cc00304ce0c8450a835720ad009648181bb0b5e05fc386887913de009404a8018804b01bc0bf870d10f22874425815d20a605cc5a58f450a861504399830e8033000c000817f0642005c008896717be2e6c1a181a91e9215d403540118006069c190827b0049000600887230022037c001803f000200cc01c80b9014216bc00082dd20a6041400c8708807f000c05c8011007e037a027c0031c3a380c56e403f814200fc08280010066414c2d7803f05ba1c2443c8a1d172624b2020c2bf117d00fe091800280630afc021400b90f221dc4f78a7310aa00fa002cd13010e23fa000c0a100060044000800b000a2fec6c180a3023602ec013c75b012a240a002c003001600140008011056a2fec6c1815b0eb6005405d801d106a0dfc18689b90686058c2378ac31e910076001811b04be099400982f500622d1c066401383fe0f32005c01101be000c00580b9000a0004051811b186616bc1a189470eb63d2404a858711f5002e00180010172002c00e801119561d6c13382b50b5e004c384818b10f2212c50e872d061a29b41a881531ff20d84529824d1e260da40bb8f550c3624da00ec00304ce004c0c580a704020212005c0030172099c002800100220ad408d8c3315120d0c18689b903ca11bc0668575040202144a3875b09990016001800100220ad40028bfb1b0613940ad875b002a032404c820f04be0e041bf830d13720d0c0b18cde800b000c0008011056a02e4013800519561d6c00585af05820072005c003000a099c24484dd17a2027c0498f131ff22574529800b02a60a5406b4005800613940ad8c33151200140a08361137211bc6e48cde804f000c05c800100220ad40fd800501b6004c0538cab00060004009818b017216bc1338011056a1d6c3848879143a1cac3968523061a17a41a881531ff20d84529824d1e260da40bb8f551206377c49b400580060b6454440018002009c0bf80111b0602ec00240278006000405c894702fe16bc002c70902fe0162000c17f002200045fd80a301761c246c18027009e0012013c2bf118900160bf800100222fec05d870910f20ad450e804111e232c4002860710ee27845d3852b0aea1604013849d0e56017c342902a80bf1cac05e872e804f000c0088bfb056a1a3c2fd80dd01b226e45428073032e27a43a68074800b24b4001800100222fec05d817f0e1221e402882b5143a01040d3887713c223c44a3852b0aea1604013805f0d62001437880891c4206ac0108bb504ca0f9a02fc81f00f61d0a002c1a7000a017c00583d509b602647fe867d1d4a240a02fc1a700ea018404440418006069c00a80af09c2371c11c8e21026e148c1158ca51b9e00840b98ec7105d0006001817f002202e406f80a3000216bc3848879143a025402089471312017a020c003097e004415a8ecd008213846e3807704721be429180c5194a05cc3958ec7105e19f4088403d858222b2000c92d000605fc05c85af0e1221dc4f08879143a000447889470a561604013800302fe23c400080b90b5e1c2443c8a1d128e14ac2ba887713c21fcc0d38011056a026c378809d031e2eac1868335176a00f204ec0030dea1bc404e80f509b206045da8e98813b000c0d581cd1b3610fa04dc003017216bc0bf870910f221dc4f08a1d000223c429585750b02026c04e86b1103e053c3a1409d8006180c00581a7000a02241ea81ab09a2136c4dc80b10891026e00181a702fe01d407680f50a460604084872f176a0c3474c86f90c02366c7db4075834e07346fd8074811303b407a810917d901863008ddd00e900160d3802d03b2077c076836d030204245da8efa8003000c0d380b9037623c425f817f00220ad404e80e9195621e443b89e10b5e000400286f50b720184358896480f716040a7406180063bfc0e686f904ce2fa407f8673048a1a4c0c2400580061e6c11580050aea2b5a02fc5ad11fd010600184e10f36371c2188238804f414c0bf8cb102e61cb40c48c990a7a0c545d38026807f000c08d815b028e030402a819c804f1e041718026807b1cbc0be8965069209cc3588ee705d100de1a187451a3900c600182cd019e056c12f826505ca0dec017813d0402030406680731c7d00ae03d8be0804f356c3a14023921601ec0e4891a8037000c0d4818f16e1006650f802a802302840018019017202ec00180190172004401982dd11e2250446480231162006c2e0827315e2003c43c887711021f9453987a9004e240c06189131b3210540458089068a16140554027943a27bc297847704ea12644db401b802200cc4a082dd125a0414385803d0036244a011c003059a008c0ad80d3193a) (ReplayFast.packedGroup 6 0x8cc20a40178346020c05e80b70132009425d40138006004c48180c3125a005600589470e16000c000805f10ee278443f8777119225040078263016a2ea40ba81b702e21e0444583e10409004e48180030026030c00a40138002017c009401580061c2c4a3892d0bf61a3c000805f147e021c01a80138106007a005c0051161000e050800b0032000c00080050062009c049835700fa028c734803e80170064001800b00663d5482980010062009c1ab80a31cd200fc021800106ae028c0ea8093000a00cc5fd82dd03961c3c43b8a7300260054358875718be16940f68044802b21e442b86611281004e3b0800505a600ea005c003006600640028bfb001624da001c003003200145fd89371f0a002e3878879109628747aa90530032000417081bf1c3a015c4c3810100dd000e001800b128e1d6c00a400b8002002c0d48017004e015403580410aea004c1a1817f1e92251a00ac0151205000e7c28005003200045fd8055004e00c422a887714e6006c041888d00523b1c0178021037e19f42148071001a000c03080ab1cd201a433b844d1ee5008600080550062020c4468029005e3b1c010852900460144033810d16ee1a540364029804e026c1aa83c88047001401d890f0b0e24d2010c0010062223401380050346005c005806b015e014a00dc019000a00045fd8011003606fc724867d004200145fd8455147e008c00082e1037e023c344807511021ea40148087128d00a605688ac8047234404388c48037000400885230a52006c26e892c8043025c046401b891212fc00084b50a12010c5da801b17de07cc04d8ec6803702cc01081eb0729006601480190002001401880270046024c03e8038803300a448180191f0a3d54829800105c21c2470e8879109628740b985430a82017200cc0230002009c02a804f00520064481870910ee2784539801b002b1c2443c8a1d0a5e0054395401b8002001401180270036005c03580410aea00da00cc029000a012c00c875b19561c3c43c884b0055006602590530052240c14680291206012c03290530052258c0d380011206008c01380050062148c29c803d00b207ec00c80d514ba056411d802f00fa075c04240659eaa414c00082e10e162cec43c85430a82212c50e872d00bb01bc02b89368097008c000802700aa012c027c17f00b2099c0778159176a06f2025c0291206013c146804a80ab0d4c0f880a2809f00a4481804b002b11dc297800105c21c246518b3510f2082c20f8014809700440004029800200c40138023014e0174039809f017201dc02582dd01260d5c00480a300520132025c0771eaa0004053809f00aa01740bb802700ca012c002804f0eb6016449f88b91236051430d8cab10a21ea46c0404f8046012c03b8f55000200c4027893680ef000401880270046029c04f80b900ca2234019808280cb00040e58001006201940bf802300ba01cc03f4065809600140008031004e008c053808900ba027c0bb80b900ee3d54032807b15ba3f3203dcb3b0e16148c43c80b31096287426e861b0149019600080650062022405380270912001406d822b043201ec5c280f5145207647b6404ba0a600cc025409f80ca02aa03fc4dd013d012e0589053000201fc053805d0156020c02540b1a0a601de244800100fe00c40138023014e022405580b9077204547b680b0804b08ac10f8077004a008205ec03103461bf2001c373000502e61af800280db01b4001404b8096000a05bc29d000502ce1a5800281630d4400140af9806000a055c3e5000502a60d28002814f03ec00140a3842e000a04ec27d0005017602e80028137044c00140998ee6000a049ca1500050036006800281131e6c001406580ca000a042c10f000501be0378d4080ff0714001407b83ce000a03cc3c5000501de7f4800280eb01bc75e407397fe000a030c8470005017e5c4800280b329b4001404380f2000a020c967000500fe153800280730a8c001403184f6000a013c321000500960cf800280470b2c001401d8106007200fc00304f617ec0da8ccb10e10076001800b03522cda00cc1fb05f9002e001801703e62f7c3018dbd0d260d6a002c003000218ac050800300160b340008dbf04f60c8415180cb1b360eec02a88331ee2028c35180bb003200140ad846f0e260dec077835507f2083c21b80270a46246c4858d83078d00160bf870910f228fc00240198006002c000832104f620cc1668dbf0546032c6cd83bb003e0a8432c8f710352086437e83a30106004426783d3056203d47b6802f0a46085c11281d5023a000c00080bb04f60c841518055054205dc0bf870910f227bc4818995094a0b9c3748881108a21dc4f08879125a0be45bf8961185605940d688c8802b27bc50e807e8017002c011803100060004011862b00160b347b8832101460054760801902b6033c389837b1b0601041aa875b041e025400e4023800600047b882cd0642028c5448903007205fc0118107017e0634099863f162621e443b8881109627bc4f08845029a00fc0a88bdd03261a0c566817705520154254853b0a6e1e043db81491752292c0db40238006000419082cd151200e47b880a30b5e00660bf870910f228fc00c400b800600047b882cd064200943158023020e010c05f80b7028e00540c6812710f221dc42589ef00b2)) (q (ReplayFast.packedGroup 3 0xfc0218bf2801702847c2800b00060014000805f17f5002e4a3870b0006000402f8013002222043d4800b001e00542e0887713c221e450e89ef119225044898e5b10ba024404581b70f6a052c64a4015925a251c1408912801f0004009800300be004400584bf002a17044a380170e1622043d4887713c221fc3ed8879143a23244a0800f151a016c00c86b3008d006643b89e110fe1f6c0db880d08d20f4440188010ee220e42c98afe802b24b400a80118026000400180170022007200bc70b10f228744f7800105c214bc23b8d61012a2cec65081db083e01d2009c00300021c2c4818013002e251c43b8a73000a) (q (ReplayFast.packedGroup 2 0x6002805f000100162d780038002002c1ab80a30126009c0018005006200cc024800700fa027401f807916f201343ab802d04be1c4c07c85d900c629847e54007801600cc00083570146024c16e8003000a003c081812f170a29840038009015237440fb800d00f1003e013803106fa1c4c1328b95009a) (ReplayFast.packedGroup 0 0x20400080bb0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440934 : (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) p2440934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h32 h44 h51 h58 h59 h61 h91 h96 h100 h115 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u27 := (R (R (R Z4071 u51 51) u91 91) u115 115)
  have u36 := (R (R (R Z4107 u51 51) u100 100) u115 115)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1065 6),Z1884,(R u121 Z2531 121)⟩,⟨⟨(R Z473 u66 66),Z3863,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1260 121),(R u57 Z2080 57),Z2759⟩,⟨⟨(R u6 Z653 6),Z4116,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1471,Z2289,(R u121 Z3028 121)⟩,⟨Z858,(R (R u96 Z1639 96) u128 128),Z2390,Z3372⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3715,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1103 70),(R u6 Z1925 6),Z2570⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4015,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R Z1317 u122 122),Z2126,(R u120 Z2790 120)⟩,⟨⟨(R u7 Z695 7),(R (R Z4134 u51 51) u115 115),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1508 96),(R Z2328 u125 125),(R (R Z3101 u122 122) u128 128)⟩,⟨(R Z892 u66 66),(R u65 Z1685 65),Z2415,Z3424⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3759,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1146 71),(R u7 Z1968 7),Z2662⟩,⟨⟨Z574,Z4038,Z574,Z574⟩,(R u27 Z1385 27),(R (R Z2191 u44 44) u59 59),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z732 71),(R (R Z4153 u51 51) u115 115),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2346,(R (R Z3232 u59 59) u61 61)⟩,⟨Z977,(R (R Z1741 u66 66) u100 100),Z2435,Z3491⟩⟩,⟨⟨⟨Z437,Z3820,Z437,Z437⟩,(R u96 Z1200 96),Z2005,(R Z2722 u61 61)⟩,⟨⟨Z616,Z4058,Z616,Z616⟩,Z1428,Z2253,(R u120 Z2908 120)⟩,⟨(R u1 Z802 1),(R Z1586 u91 91),Z2369,Z3276⟩,⟨Z1031,(R u36 Z1809 36),Z2479,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1076 6),Z1892,Z2542⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,Z1274,(R u121 Z2093 121),Z2770⟩,⟨⟨(R u70 Z668 70),Z4121,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),(R Z2301 u61 61),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨(R Z868 u2 2),(R u1 Z1649 1),Z2395,Z3378⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3722,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R u70 Z1941 70),Z2577⟩,⟨⟨(R Z551 u44 44),Z4022,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1321 u122 122),(R (R Z2143 u44 44) u58 58),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z703 7),Z4139,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,Z2332,Z3178⟩,⟨(R Z897 u66 66),(R u36 Z1696 36),Z2420,Z3437⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3775,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R u7 Z1977 7),(R u120 Z2686 120)⟩,⟨⟨Z578,(R (R Z4042 u51 51) u115 115),Z578,Z578⟩,Z1395,Z2201,(R u120 Z2886 120)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4159,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u27 Z1547 27),Z2356,Z3254⟩,⟨Z997,(R (R Z1745 u66 66) u100 100),(R Z2456 u44 44),Z3521⟩⟩,⟨⟨⟨Z450,Z3833,Z450,Z450⟩,Z1216,(R (R Z2035 u8 8) u56 56),Z2733⟩,⟨⟨Z625,Z4079,Z625,Z625⟩,(R Z1450 u61 61),Z2261,(R u57 Z2926 57)⟩,⟨(R u65 Z824 65),(R u96 Z1618 96),Z2376,Z3320⟩,⟨Z1037,(R (R u36 Z1824 36) u44 44),(R Z2485 u128 128),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3696,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1089 70),Z1905,Z2551⟩,⟨⟨(R u27 Z493 27),Z3878,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1292 u58 58),(R u121 Z2102 121),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z676 70),Z4125,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2306,(R (R Z3077 u44 44) u59 59)⟩,⟨Z875,(R u1 Z1658 1),Z2401,Z3385⟩⟩,⟨⟨⟨Z368,Z3737,Z368,Z368⟩,(R u7 Z1126 7),(R u70 Z1949 70),Z2586⟩,⟨⟨Z557,(R (R Z4026 u51 51) u115 115),Z557,Z557⟩,(R (R u27 Z1345 27) u59 59),Z2158,Z2806⟩,⟨⟨(R u71 Z717 71),Z4144,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1517,Z2336,(R (R Z3183 u58 58) u61 61)⟩,⟨(R (R Z921 u3 3) u51 51),(R u36 Z1705 36),Z2425,Z3445⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3782,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1163,(R u71 Z1993 71),Z2700⟩,⟨⟨Z596,Z4047,Z596,Z596⟩,Z1415,Z2217,(R u120 Z2892 120)⟩,⟨⟨(R u96 Z771 96),Z4166,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u27 Z1553 27),Z2360,(R (R Z3258 u125 125) u128 128)⟩,⟨Z1002,(R (R Z1772 u3 3) u51 51),(R Z2461 u44 44),Z3545⟩⟩,⟨⟨⟨Z457,Z3840,Z457,Z457⟩,(R u57 Z1226 57),(R (R Z2059 u72 72) u100 100),Z2745⟩,⟨⟨(R u6 Z635 6),(R (R Z4084 u51 51) u115 115),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1456,(R Z2270 u100 100),(R u121 Z2936 121)⟩,⟨(R u65 Z834 65),(R u96 Z1625 96),Z2380,Z3328⟩,⟨Z1045,Z1866,(R u57 Z2493 57),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3708,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),(R u6 Z1918 6),(R Z2562 u58 58)⟩,⟨⟨Z507,Z3882,Z507,Z507⟩,Z1303,(R u121 Z2109 121),Z2785⟩,⟨⟨Z686,Z4130,Z686,Z686⟩,Z1499,(R Z2323 u125 125),Z3088⟩,⟨Z882,(R u65 Z1676 65),Z2411,Z3412⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3753,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1132,Z1958,(R Z2592 u122 122)⟩,⟨⟨Z564,Z4031,Z564,Z564⟩,(R u27 Z1378 27),(R Z2167 u122 122),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z726 71),Z4148,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1522 96),Z2341,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1724,Z2431,Z3472⟩⟩,⟨⟨⟨Z425,Z3805,Z425,Z425⟩,(R u120 Z1193 120),(R u71 Z2000 71),Z2707⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,(R u96 Z1419 96),Z2221,(R u120 Z2901 120)⟩,⟨(R u96 Z781 96),(R u96 Z1569 96),Z2365,(R Z3263 u125 125)⟩,⟨Z1019,(R (R (R Z1797 u67 67) u100 100) u115 115),Z2470,Z3563⟩⟩,⟨⟨⟨Z466,Z3859,Z466,Z466⟩,(R u57 Z1234 57),(R u57 Z2072 57),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z644 6),Z4089,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,(R Z2275 u100 100),(R u121 Z2943 121)⟩,⟨Z847,(R (R u96 Z1635 96) u128 128),Z2385,Z3337⟩,⟨(R Z1054 u69 69),Z1879,(R u57 Z2506 57),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1067 6),Z1886,(R u121 Z2532 121)⟩,⟨⟨Z474,Z3864,Z474,Z474⟩,(R u121 Z1261 121),(R u57 Z2081 57),Z2760⟩,⟨⟨(R u70 Z661 70),(R (R Z4117 u51 51) u115 115),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),(R Z2297 u61 61),(R u121 Z3037 121)⟩,⟨Z860,Z1640,Z2392,Z3373⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3716,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,(R u70 Z1935 70),Z2571⟩,⟨⟨Z527,Z4016,Z527,Z527⟩,(R Z1318 u122 122),(R (R Z2138 u44 44) u58 58),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z697 7),Z4135,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1509 96),Z2329,(R Z3102 u122 122)⟩,⟨(R Z894 u66 66),Z1687,Z2416,Z3425⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3760,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),(R u7 Z1971 7),(R u36 Z2663 36)⟩,⟨⟨Z575,Z4039,Z575,Z575⟩,Z1389,(R (R Z2193 u44 44) u59 59),Z2846⟩,⟨⟨Z735,(R (R Z4155 u51 51) u115 115),Z735,Z735⟩,Z1534,Z2348,(R (R Z3233 u59 59) u61 61)⟩,⟨Z986,(R (R Z1742 u66 66) u100 100),Z2437,Z3500⟩⟩,⟨⟨⟨Z440,Z3823,Z440,Z440⟩,(R u120 Z1202 120),Z2011,(R Z2725 u61 61)⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,Z1431,Z2255,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u1 Z811 1),(R u96 Z1614 96),Z2371,Z3317⟩,⟨Z1032,(R u36 Z1812 36),(R Z2482 u128 128),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1077 6),Z1895,Z2545⟩,⟨⟨(R u27 Z484 27),Z3874,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1277,(R u121 Z2096 121),Z2771⟩,⟨⟨(R u70 Z670 70),Z4122,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),(R Z2302 u61 61),(R (R Z3074 u58 58) u59 59)⟩,⟨(R Z870 u2 2),(R u1 Z1650 1),Z2396,Z3380⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3724,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R u70 Z1944 70),Z2579⟩,⟨⟨(R Z552 u44 44),Z4023,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1328 27),Z2152,Z2796⟩,⟨⟨(R u7 Z704 7),Z4140,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,Z2333,(R (R Z3179 u58 58) u61 61)⟩,⟨Z899,Z1698,Z2421,Z3439⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3776,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1155 71),(R u7 Z1978 7),Z2688⟩,⟨⟨Z579,Z4043,Z579,Z579⟩,(R u96 Z1412 96),Z2202,(R u120 Z2888 120)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4160,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1549,Z2357,Z3255⟩,⟨Z998,Z1746,(R Z2458 u44 44),Z3524⟩⟩,⟨⟨⟨Z451,Z3835,Z451,Z451⟩,(R u57 (R u27 Z1220 27) 57),(R u120 Z2040 120),Z2736⟩,⟨⟨(R Z627 u69 69),Z4080,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u61 61),Z2262,(R u57 Z2927 57)⟩,⟨(R u65 Z828 65),(R u96 Z1619 96),Z2377,Z3321⟩,⟨Z1039,(R (R u36 Z1825 36) u44 44),(R Z2486 u128 128),Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3697,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u70 Z1091 70),(R u6 Z1909 6),Z2553⟩,⟨⟨(R Z496 u3 3),Z3879,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1293 u58 58),(R u121 Z2104 121),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z677 70),(R (R Z4126 u51 51) u115 115),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2311,(R (R Z3078 u44 44) u58 58)⟩,⟨Z876,(R u1 Z1659 1),Z2404,Z3386⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3739,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),(R u70 Z1950 70),(R Z2588 u122 122)⟩,⟨⟨Z559,Z4027,Z559,Z559⟩,(R (R u27 Z1346 27) u59 59),Z2161,Z2820⟩,⟨⟨(R u71 Z720 71),Z4145,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1518 96),Z2337,Z3204⟩,⟨Z925,(R u36 Z1707 36),Z2427,Z3446⟩⟩,⟨⟨⟨Z417,Z3783,Z417,Z417⟩,Z1164,(R u71 Z1994 71),Z2703⟩,⟨⟨Z599,Z4049,Z599,Z599⟩,Z1416,Z2218,(R u120 Z2895 120)⟩,⟨⟨(R u96 Z775 96),Z4167,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1562 96),Z2361,(R (R Z3259 u125 125) u128 128)⟩,⟨Z1003,Z1783,Z2463,Z3546⟩⟩,⟨⟨⟨Z459,Z3841,Z459,Z459⟩,(R u57 (R u27 Z1229 27) 57),Z2064,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z638 6),Z4085,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,(R Z2271 u100 100),(R u121 Z2937 121)⟩,⟨(R u65 Z837 65),(R u96 Z1627 96),Z2381,Z3331⟩,⟨Z1048,Z1869,(R u57 Z2496 57),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3710,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),(R u6 Z1921 6),(R Z2563 u58 58)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3883,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1306,Z2117,Z2786⟩,⟨⟨(R u7 Z688 7),Z4131,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,(R Z2325 u125 125),Z3098⟩,⟨Z884,(R u65 Z1679 65),Z2412,Z3413⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3756,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1139 71),(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨Z565,Z4032,Z565,Z565⟩,(R u27 Z1379 27),(R Z2168 u122 122),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z727 71),Z4150,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1523 96),Z2342,(R (R Z3209 u122 122) u125 125)⟩,⟨Z951,Z1725,Z2432,Z3479⟩⟩,⟨⟨⟨Z431,Z3816,Z431,Z431⟩,(R u96 Z1194 96),(R u71 Z2002 71),Z2712⟩,⟨⟨Z610,Z4055,Z610,Z610⟩,(R u96 Z1420 96),Z2222,(R u120 Z2904 120)⟩,⟨(R u96 Z784 96),(R u96 Z1570 96),Z2366,Z3265⟩,⟨Z1022,(R u36 Z1800 36),Z2472,Z3564⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3860,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1249 121),(R u57 Z2074 57),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z647 6),Z4113,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1465,Z2276,(R u121 Z2944 121)⟩,⟨Z849,(R (R u96 Z1636 96) u128 128),Z2386,Z3339⟩,⟨(R Z1056 u69 69),Z1880,(R u121 Z2519 121),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3656,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1071 6),Z1889,(R Z2537 u115 115)⟩,⟨⟨(R u27 Z477 27),Z3866,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1263 u91 91),(R u57 Z2083 57),Z2761⟩,⟨⟨(R u70 Z664 70),Z4118,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),(R Z2299 u61 61),(R (R Z3050 u91 91) u115 115)⟩,⟨Z863,(R u1 Z1644 1),Z2393,Z3375⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3718,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R u70 Z1938 70),Z2573⟩,⟨⟨Z528,Z4018,Z528,Z528⟩,(R Z1319 u122 122),(R (R Z2140 u44 44) u58 58),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z700 7),Z4137,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1510 96),Z2330,(R (R Z3104 u122 122) u128 128)⟩,⟨(R Z895 u66 66),Z1693,Z2418,Z3433⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3762,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u7 Z1974 7),(R u36 Z2667 36)⟩,⟨⟨Z576,Z4040,Z576,Z576⟩,Z1390,(R (R Z2194 u44 44) u59 59),Z2847⟩,⟨⟨Z739,(R (R Z4156 u51 51) u115 115),Z739,Z739⟩,(R u27 Z1545 27),Z2351,(R (R Z3234 u59 59) u61 61)⟩,⟨Z992,(R (R Z1743 u66 66) u100 100),Z2439,Z3512⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3824,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u120 (R u96 Z1204 96) 120),(R u36 Z2016 36),Z2729⟩,⟨⟨Z619,Z4061,Z619,Z619⟩,Z1434,Z2256,(R (R u120 Z2910 120) u128 128)⟩,⟨Z814,(R u96 Z1615 96),Z2372,Z3318⟩,⟨Z1034,(R (R u36 Z1820 36) u44 44),Z2483,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3689,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1079,(R Z1900 u69 69),Z2547⟩,⟨⟨(R u27 Z486 27),Z3875,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1286,(R u121 Z2098 121),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z673 70),Z4123,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2303,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨Z872,(R u1 Z1653 1),Z2398,Z3382⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3733,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),(R u70 Z1946 70),Z2580⟩,⟨⟨(R Z553 u44 44),Z4024,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1334 27),Z2154,Z2797⟩,⟨⟨(R u7 Z706 7),(R (R Z4141 u51 51) u115 115),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,Z2334,(R (R Z3180 u58 58) u61 61)⟩,⟨(R u27 Z900 27),Z1701,Z2422,Z3441⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3778,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R u120 Z2691 120)⟩,⟨⟨Z580,Z4045,Z580,Z580⟩,(R u96 Z1413 96),Z2203,(R u120 Z2889 120)⟩,⟨⟨(R u96 Z768 96),Z4161,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1550,Z2358,Z3256⟩,⟨Z999,(R u36 Z1748 36),Z2459,Z3534⟩⟩,⟨⟨⟨Z453,Z3837,Z453,Z453⟩,(R u57 Z1223 57),(R u120 Z2045 120),Z2739⟩,⟨⟨(R Z628 u69 69),Z4082,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),Z2265,(R u57 Z2928 57)⟩,⟨(R u65 Z830 65),(R u96 Z1621 96),Z2378,Z3323⟩,⟨Z1041,Z1852,(R Z2487 u128 128),Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3703,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u70 Z1093 70),(R u6 Z1912 6),Z2554⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,(R Z1294 u58 58),(R u121 Z2106 121),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z679 70),Z4127,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2317,Z3086⟩,⟨Z878,(R u65 Z1670 65),Z2409,Z3388⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3746,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),(R u70 Z1951 70),(R Z2589 u122 122)⟩,⟨⟨Z560,Z4029,Z560,Z560⟩,Z1375,(R Z2164 u122 122),Z2821⟩,⟨⟨(R u71 Z721 71),Z4146,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1519 96),Z2339,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1710,Z2429,Z3469⟩⟩,⟨⟨⟨Z421,Z3801,Z421,Z421⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u71 Z1997 71),Z2704⟩,⟨⟨(R Z601 u5 5),Z4052,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,Z2219,(R u120 Z2897 120)⟩,⟨(R u96 Z777 96),(R u96 Z1563 96),Z2362,(R (R Z3260 u125 125) u128 128)⟩,⟨Z1004,(R (R (R Z1795 u67 67) u100 100) u115 115),Z2466,Z3547⟩⟩,⟨⟨⟨Z460,Z3854,Z460,Z460⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2067 57),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z641 6),Z4087,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1459,(R Z2273 u100 100),(R u121 Z2938 121)⟩,⟨Z840,(R u96 Z1630 96),Z2382,Z3333⟩,⟨(R Z1051 u69 69),(R Z1874 u5 5),(R u57 Z2497 57),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3712,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R u6 Z1923 6),(R Z2565 u58 58)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3885,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1307,Z2122,Z2787⟩,⟨⟨(R u7 Z691 7),Z4132,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1502 u32 32),(R Z2326 u125 125),(R (R Z3099 u122 122) u128 128)⟩,⟨Z886,(R u65 Z1682 65),Z2413,Z3415⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3757,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1142 71),(R u7 Z1965 7),Z2647⟩,⟨⟨Z566,Z4034,Z566,Z566⟩,(R u27 Z1383 27),(R Z2169 u122 122),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z729 71),Z4151,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,Z2343,(R (R Z3210 u122 122) u128 128)⟩,⟨Z973,Z1727,Z2433,Z3486⟩⟩,⟨⟨⟨Z433,Z3817,Z433,Z433⟩,(R u120 Z1196 120),(R u71 Z2003 71),Z2713⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,Z1421,Z2250,(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z787 u72 72),Z1575,Z2367,Z3267⟩,⟨(R Z1025 u5 5),(R u36 Z1803 36),Z2474,Z3566⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3861,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1251 121),(R u57 Z2076 57),Z2753⟩,⟨⟨(R u6 Z650 6),Z4114,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1466,Z2283,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z854,(R (R u96 Z1637 96) u128 128),Z2388,Z3341⟩,⟨Z1057,Z1881,(R u121 Z2522 121),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1074 6),Z1890,Z2541⟩,⟨⟨(R u27 Z480 27),Z3868,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1269,Z2086,Z2762⟩,⟨⟨(R u70 Z667 70),Z4120,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R Z2300 u61 61),Z3052⟩,⟨(R Z866 u2 2),(R u1 Z1647 1),Z2394,Z3376⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3719,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1116 7),(R u70 Z1940 70),Z2574⟩,⟨⟨(R Z550 u44 44),Z4021,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1320 u122 122),(R (R Z2141 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z701 7),Z4138,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1511 96),Z2331,Z3158⟩,⟨(R Z896 u66 66),(R u36 Z1695 36),Z2419,Z3434⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3763,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1152 71),(R u7 Z1976 7),(R u120 Z2684 120)⟩,⟨⟨Z577,Z4041,Z577,Z577⟩,Z1391,(R (R Z2195 u44 44) u59 59),(R Z2858 u115 115)⟩,⟨⟨Z746,(R (R Z4157 u51 51) u115 115),Z746,Z746⟩,(R u27 Z1546 27),Z2353,(R (R Z3237 u59 59) u61 61)⟩,⟨Z995,(R Z1744 u66 66),Z2450,Z3517⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3830,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u120 (R u96 Z1207 96) 120),(R u36 Z2022 36),Z2730⟩,⟨⟨Z622,Z4062,Z622,Z622⟩,Z1440,Z2259,(R (R u120 Z2911 120) u128 128)⟩,⟨(R u65 Z821 65),(R u96 Z1616 96),Z2374,Z3319⟩,⟨Z1035,(R (R u36 Z1823 36) u44 44),(R Z2484 u128 128),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3690,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u70 Z1086 70),(R Z1901 u69 69),Z2548⟩,⟨⟨(R u27 Z490 27),Z3876,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1291 u58 58),(R u121 Z2100 121),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z674 70),Z4124,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2304,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z873,(R u1 Z1656 1),Z2399,Z3384⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3735,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1124 7),(R u70 Z1947 70),Z2583⟩,⟨⟨Z556,Z4025,Z556,Z556⟩,(R (R u27 Z1344 27) u59 59),Z2156,Z2804⟩,⟨⟨(R u71 Z714 71),Z4142,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1516,Z2335,(R (R Z3181 u58 58) u61 61)⟩,⟨(R u27 Z903 27),(R u36 Z1704 36),Z2424,Z3443⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3780,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1158,(R u71 Z1991 71),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z590,Z4046,Z590,Z590⟩,(R u96 Z1414 96),Z2213,(R u120 Z2891 120)⟩,⟨⟨Z769,Z4165,Z769,Z769⟩,(R u27 Z1552 27),Z2359,Z3257⟩,⟨Z1000,(R u36 Z1751 36),(R Z2460 u44 44),Z3539⟩⟩,⟨⟨⟨Z454,Z3839,Z454,Z454⟩,(R u57 Z1225 57),(R u120 Z2051 120),Z2742⟩,⟨⟨Z633,Z4083,Z633,Z633⟩,(R Z1454 u61 61),Z2268,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u65 Z832 65),(R u96 Z1624 96),Z2379,Z3327⟩,⟨Z1043,Z1860,Z2488,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3707,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1095 70),(R u6 Z1915 6),Z2560⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,(R Z1295 u58 58),(R u121 Z2107 121),Z2784⟩,⟨⟨Z682,Z4129,Z682,Z682⟩,Z1491,Z2320,Z3087⟩,⟨Z880,(R u65 Z1673 65),Z2410,Z3390⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3749,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),Z1952,(R Z2591 u122 122)⟩,⟨⟨Z563,Z4030,Z563,Z563⟩,(R u27 Z1377 27),(R Z2166 u122 122),(R (R Z2829 u51 51) u56 56)⟩,⟨⟨(R u71 Z723 71),(R (R Z4147 u51 51) u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1520 96),Z2340,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R Z1718 u2 2),Z2430,Z3470⟩⟩,⟨⟨⟨Z424,Z3803,Z424,Z424⟩,(R u96 Z1191 96),(R u71 Z1999 71),Z2706⟩,⟨⟨(R Z602 u5 5),Z4053,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1418 96),Z2220,(R u120 Z2898 120)⟩,⟨Z778,(R u96 Z1564 96),Z2363,(R (R Z3261 u125 125) u128 128)⟩,⟨Z1013,(R (R (R Z1796 u67 67) u100 100) u115 115),Z2468,Z3550⟩⟩,⟨⟨⟨Z463,Z3858,Z463,Z463⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2070 57),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z642 6),Z4088,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1460,(R Z2274 u100 100),(R u121 Z2942 121)⟩,⟨Z845,(R u96 Z1634 96),Z2383,Z3335⟩,⟨(R Z1053 u69 69),(R Z1875 u5 5),(R u57 Z2505 57),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3713,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R u6 Z1924 6),(R Z2567 u58 58)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3886,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1312,Z2124,Z2788⟩,⟨⟨(R u7 Z694 7),Z4133,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1505 u32 32),(R Z2327 u125 125),(R (R Z3100 u122 122) u128 128)⟩,⟨Z889,(R u65 Z1684 65),Z2414,Z3417⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3758,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R u36 Z2661 36)⟩,⟨⟨Z569,Z4037,Z569,Z569⟩,(R u27 Z1384 27),Z2170,(R u120 Z2840 120)⟩,⟨⟨(R u71 Z730 71),Z4152,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2345,Z3211⟩,⟨Z975,Z1736,Z2434,Z3488⟩⟩,⟨⟨⟨Z434,Z3818,Z434,Z434⟩,(R u120 (R u96 Z1198 96) 120),(R u71 Z2004 71),(R Z2721 u61 61)⟩,⟨⟨Z613,(R (R Z4057 u51 51) u115 115),Z613,Z613⟩,(R Z1425 u91 91),Z2252,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u1 Z798 1),Z1576,Z2368,Z3270⟩,⟨(R Z1027 u5 5),(R u36 Z1806 36),Z2476,Z3568⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3862,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 Z1252 121),(R u57 Z2078 57),Z2758⟩,⟨⟨(R u6 Z651 6),Z4115,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,Z2287,(R u121 Z3026 121)⟩,⟨Z856,(R (R u96 Z1638 96) u128 128),Z2389,Z3351⟩,⟨(R u6 Z1063 6),Z1883,(R u121 Z2523 121),Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440934 ok2440934)
