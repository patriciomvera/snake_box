import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 128105521160359) (lf 131956831289446) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 122610245099679)) (node (node (lf 86321931657363) (lf 3440961) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 3375473) (lf 120409073868947) (lf 120409073868947)) (lf 12416622745) (lf 14698586323) (lf 16175194287)) (node (node (lf 2886000675) (lf 117659824472116) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 1117012018962530504) (lf 8523833403))) (node (node (node (lf 13423149193) (lf 3375385) (lf 13423149193) (lf 13423149193)) (lf 11745452195) (lf 118211393151171) (lf 1876069)) (node (node (lf 47830836387863) (lf 3342667) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 14832771277) (lf 16040681643)) (node (node (lf 6241624093) (lf 3473785) (lf 6241624093) (lf 6241624093)) (lf 94905178124558541550600218) (lf 1531270608053633044) (lf 62129856946225)) (node (node (lf 55528357437477) (lf 131953878499386) (lf 55528357437477) (lf 55528357437477)) (lf 4228358177) (lf 122610379350171) (lf 140754468700348))) (node (node (node (lf 13825851550) (lf 3227941) (lf 13825851550) (lf 13825851550)) (lf 11611234469) (lf 114912455614661) (lf 127558718357668)) (node (node (lf 1261021641035644936) (lf 3359067) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33538661834773) (lf 14027448519) (lf 13429788191944442740780)) (node (node (lf 2080595991) (lf 3473791) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 990909030104334484) (lf 8892402629997261095088)) (node (node (lf 1026915284316102818) (lf 1736788) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13624713411) (lf 51133398294557) (lf 140754603065566))) (node (node (node (lf 14161207443) (lf 3309873) (lf 14161207443) (lf 14161207443)) (lf 4228243499) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 32437539397651) (lf 3457381) (lf 32437539397651) (lf 32437539397651)) (lf 12819308723) (lf 132505178579145) (lf 139104127590573)) (node (node (lf 14966841503) (lf 98967321215016) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 122609976533143) (lf 3080313)) (node (node (lf 15503515811) (lf 125358956118106) (lf 15503515811) (lf 15503515811)) (lf 11953940561512800755778) (lf 995415378645057692) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 136355548954736) (lf 128104447385737) (lf 128104447385737)) (lf 56630151028807) (lf 140202699579551)) (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (lf 3288703017) (lf 7315497035) (lf 136905372803241)) (node (node (lf 981886983818403986) (lf 3482023) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711622809) (lf 14430134467) (lf 140203907735759)) (node (node (lf 11208532131) (lf 126455917625396) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 1117012018828214424) (lf 68726792364093))) (node (node (node (lf 147339658756124) (lf 3522841) (lf 147339658756124) (lf 147339658756124)) (lf 1417261) (lf 963883583378350274) (lf 59930162274341)) (node (node (lf 10268893331) (lf 3375445) (lf 10268893331) (lf 10268893331)) (lf 3959840787) (lf 15906611405) (lf 15839346858)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 119311307530389) (lf 1657386792661942320)) (node (node (lf 10773348923201055662114) (lf 116561655005256) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 175926021685280) (lf 122610245066955) (lf 69827243532351))) (node (node (node (lf 3422724115) (lf 3309863) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 128107132035271) (lf 61029808365639)) (node (node (lf 119307280507017) (lf 3178845) (lf 119307280507017) (lf 119307280507017)) (lf 1387137825643986964) (lf 14966972619) (lf 16175177901)) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (lf 4094124061) (lf 1540282755446358086) (lf 1007715)) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (lf 14161633475) (lf 68725718556701) (lf 141304359002361))) (node (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 50033081294923) (lf 136904835916005)) (node (node (lf 50031738707987) (lf 3424615) (lf 50031738707987) (lf 50031738707987)) (lf 12819308695) (lf 131955422757064) (lf 62129856897103)) (node (node (lf 2214846489) (lf 117659019165736) (lf 2214846489) (lf 2214846489)) (lf 139100906021045) (lf 999917878962077846) (lf 141303956185273)) (node (node (lf 26940786663461) (lf 139652607492186) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 1826911) (lf 3416479)))) (node (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 139654620758136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12027664488512367419458) (lf 1144036915530023070)) (node (node (lf 117110136316053) (lf 3162439) (lf 117110136316053) (lf 117110136316053)) (lf 11216124826914795126824) (lf 6241755205) (lf 9150666052579048063144)) (node (node (lf 1946378261) (lf 3473779) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 8043744303020015894674) (lf 16040911023)) (node (node (lf 12013854883) (lf 139650057355316) (lf 12013854883) (lf 12013854883)) (lf 12819325087) (lf 52232909905947) (lf 14020088513050138345532))) (node (node (node (lf 13691617436) (lf 3277083) (lf 13691617436) (lf 13691617436)) (lf 3288703013) (lf 1035945575865442498) (lf 13134568224772871192612)) (node (node (lf 10671546515) (lf 3490133) (lf 10671546515) (lf 10671546515)) (lf 12148170899) (lf 6376005711) (lf 62129722662989)) (node (node (lf 14832345237) (lf 3441021) (lf 14832345237) (lf 14832345237)) (lf 105015911276715) (lf 121510599237829) (lf 141303419363537)) (node (node (lf 99517413499043) (lf 125357748158536) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 999920078253867210) (lf 1720444884831944766))) (node (node (node (lf 5570256915) (lf 3457321) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 128107668906181) (lf 1612345298024710182)) (node (node (lf 6789122479188201341064) (lf 3211615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 16040845519) (lf 16980484301)) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 12617996332616565440534) (lf 811059)) (node (node (lf 1324114368627269666) (lf 1753174) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 55530236715075) (lf 121510733455565) (lf 141304291885304))) (node (node (node (lf 46732801122323) (lf 3391803) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 13893214411) (lf 132506789404873)) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (lf 12013854871) (lf 5704933443) (lf 69826438291535)) (node (node (lf 10805821596) (lf 126455112319016) (lf 10805821596) (lf 10805821596)) (lf 139100905971869) (lf 119311441764505) (lf 140754200363192)) (node (node (lf 1333091880732508168) (lf 2031736) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 125907840344261) (lf 69825364451407) (lf 3547567)))) (node (node (node (node (lf 145140367032329) (lf 3277077) (lf 145140367032329) (lf 145140367032329)) (lf 102815948431523) (lf 127007083520195) (lf 6778806307)) (node (node (lf 954862087250813074) (lf 3457353) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318457409704) (lf 13758980293) (lf 9150666052578913616040)) (node (node (lf 4093911069) (lf 3375481) (lf 4093911069) (lf 4093911069)) (lf 34638576050203) (lf 46734814781461) (lf 140203773452463)) (node (node (lf 29139809902627) (lf 119859250413626) (lf 29139809902627) (lf 29139809902627)) (lf 17114325167) (lf 104576584816600607743361050) (lf 141304224653501))) (node (node (node (lf 148439304618014) (lf 3244321) (lf 148439304618014) (lf 148439304618014)) (lf 7315234853) (lf 1477224663142154308) (lf 128108474179749)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 6375989319) (lf 68726792429645)) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (lf 855787295844221098) (lf 990910679573217476) (lf 141303419314385)) (node (node (lf 125905692598437) (lf 138551887888456) (lf 125905692598437) (lf 125905692598437)) (lf 5570617411) (lf 999919527894007962) (lf 141304358887647))) (node (node (node (lf 12013707411) (lf 3309867) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 119311039013001) (lf 128108608413863)) (node (node (lf 7969822190145161576584) (lf 3309923) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571348) (lf 1513254010252525640) (lf 132507057823917)) (node (node (lf 12819095707) (lf 131951596797976) (lf 12819095707) (lf 12819095707)) (lf 4094074909) (lf 122610110881943) (lf 1720498)) (node (node (lf 127005338443943) (lf 136353804124246) (lf 127005338443943) (lf 127005338443943)) (lf 55530505183301) (lf 139103053766813) (lf 3162371))) (node (node (node (lf 46732801187861) (lf 3309887) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 120410416439491) (lf 128108608430249)) (node (node (lf 120409073885339) (lf 3211631) (lf 120409073885339) (lf 120409073885339)) (lf 101167016493206) (lf 5839151123) (lf 13503584176538181550126)) (node (node (lf 2617548835) (lf 139649252048936) (lf 2617548835) (lf 2617548835)) (lf 1135011022429847708) (lf 136903762026697) (lf 8523849851)) (node (node (lf 128104447402149) (lf 131956697071716) (lf 128104447402149) (lf 128104447402149)) (lf 1026932878649893058) (lf 12913148743045081579550) (lf 3227913))))) (node (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 128104447402121) (lf 136354877866086) (lf 128104447402121) (lf 128104447402121)) (lf 47833655337027) (lf 140202699612367)) (node (node (lf 99516071190675) (lf 3522881) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 1679437) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 3408241) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 14295916739) (lf 140203907735783)) (node (node (lf 3422871587) (lf 119858847760436) (lf 3422871587) (lf 3422871587)) (lf 8523341883) (lf 977398781112287384) (lf 8255135803))) (node (node (node (lf 368669) (lf 3408153) (lf 368669) (lf 368669)) (lf 12550791339) (lf 127007486173379) (lf 59930162520133)) (node (node (lf 47830836371475) (lf 3178833) (lf 47830836371475) (lf 47830836371475)) (lf 3557187619) (lf 15906513101) (lf 15973843146)) (node (node (lf 10537361557) (lf 3506553) (lf 10537361557) (lf 10537361557)) (lf 94905178115550791936065562) (lf 12544200348022960848916) (lf 1657386792662171728)) (node (node (lf 55528894308389) (lf 136351925076026) (lf 55528894308389) (lf 55528894308389)) (lf 4228259873) (lf 121510733439179) (lf 1153060608667254972))) (node (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 1261025489527685128) (lf 3391835) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 29140480991253) (lf 14966989007) (lf 16175177957)) (node (node (lf 4228112411) (lf 3506559) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 990910679573102740) (lf 9445818464107209818288)) (node (node (lf 1026919682362613922) (lf 125358553464916) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14161584323) (lf 68725718605901) (lf 140754603065534))) (node (node (node (lf 12013756563) (lf 3375413) (lf 12013756563) (lf 12013756563)) (lf 7449468971) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 50031738724379) (lf 3506533) (lf 50031738724379) (lf 50031738724379)) (lf 12416606375) (lf 114912791199944) (lf 9298240007367613317292)) (node (node (lf 8191210140627843104918) (lf 102265856147496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 999917878962176198) (lf 3080313)) (node (node (lf 15503581351) (lf 126458467762266) (lf 15503581351) (lf 15503581351)) (lf 112713432342723) (lf 1135028616763703452) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 138554572243056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 1144036915530088654)) (node (node (lf 117110136283283) (lf 3195205) (lf 117110136283283) (lf 117110136283283)) (lf 62125695672361) (lf 5436448837) (lf 132506789159081)) (node (node (lf 981886983952621714) (lf 3359091) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973658265) (lf 14430134419) (lf 140203907735727)) (node (node (lf 11476967587) (lf 131953475846196) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 1794139) (lf 1711436586065690716))) (node (node (node (lf 1417373) (lf 3162395) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 1035941177416278210) (lf 1603340847750594628)) (node (node (lf 118207768879251) (lf 3391829) (lf 118207768879251) (lf 118207768879251)) (lf 1482931) (lf 8707854109071898132676) (lf 15973564586)) (node (node (lf 12684894365) (lf 3375485) (lf 12684894365) (lf 12684894365)) (lf 103916399648939) (lf 121510330785989) (lf 1657386792527724592)) (node (node (lf 95119098552483) (lf 117661166649416) (lf 95119098552483) (lf 95119098552483)) (lf 1441185969645944864) (lf 122610245066907) (lf 69826438225983))) (node (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 101715094446217) (lf 3195229) (lf 101715094446217) (lf 101715094446217)) (lf 11363464594523139899412) (lf 16040714443) (lf 16980484325)) (node (node (lf 6375858207) (lf 109961363914776) (lf 6375858207) (lf 6375858207)) (lf 8389107771) (lf 1540282755446358038) (lf 1007699)) (node (node (lf 56627600613411) (lf 138552693194836) (lf 56627600613411) (lf 56627600613411)) (lf 945866985711370435) (lf 12839352759550854397980) (lf 141304359002353))) (node (node (node (lf 29138736029715) (lf 3506485) (lf 29138736029715) (lf 29138736029715)) (lf 91277957943850287122169894) (lf 1486230763086635074) (lf 128108608659657)) (node (node (lf 10404224882845128286226) (lf 3457383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416508055) (lf 1728595) (lf 62129856897071)) (node (node (lf 2214830105) (lf 119858042454056) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 999917328870719638) (lf 141303956054201)) (node (node (lf 26940786647049) (lf 1867876) (lf 26940786647049) (lf 26940786647049)) (lf 125907840311491) (lf 52232909938767) (lf 3449251)))) (node (node (node (node (lf 40134926082057) (lf 3490067) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 12027736546106405347394) (lf 1144036915261587614)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 7315497029) (lf 8855486620552901755048)) (node (node (lf 4093878299) (lf 3506547) (lf 4093878299) (lf 4093878299)) (lf 1116994424494424216) (lf 1744981) (lf 17114718415)) (node (node (lf 12013887651) (lf 109963645616186) (lf 12013887651) (lf 12013887651)) (lf 17114325179) (lf 104576584825608357357961290) (lf 14020088513050138345532))) (node (node (node (lf 385055) (lf 3490079) (lf 385055) (lf 385055)) (lf 4094042157) (lf 1646665) (lf 1603340847750348836)) (node (node (lf 14429642899) (lf 3539285) (lf 14429642899) (lf 14429642899)) (lf 1532083) (lf 7449747535) (lf 62129722662957)) (node (node (lf 14832607389) (lf 3473789) (lf 14832607389) (lf 14832607389)) (lf 105015911276699) (lf 121510599237781) (lf 141303419347177)) (node (node (lf 125905692565667) (lf 126457259802696) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 999920078253867162) (lf 14093884496544365527102))) (node (node (node (lf 82814444134824463330082835) (lf 3162411) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486564) (lf 119310502109321) (lf 1612349146650951718)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 8781650092566125297862) (lf 16980484269)) (node (node (lf 12819112095) (lf 1245208) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 119311441748167) (lf 679987)) (node (node (lf 11342766243) (lf 125358687682646) (lf 11342766243) (lf 11342766243)) (lf 55530505150531) (lf 139103053766869) (lf 141304291885296))) (node (node (node (lf 29139004497941) (lf 3440955) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (lf 12819161239) (lf 5704933395) (lf 69826438291503)) (node (node (lf 10805821592) (lf 131952670539816) (lf 10805821592) (lf 10805821592)) (lf 851282596235411612) (lf 136903762043081) (lf 140754200232120)) (node (node (lf 1333091880732491784) (lf 2064508) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 125908377215173) (lf 69825364451359) (lf 3383707)))) (node (node (node (node (lf 110512261243017) (lf 3162391) (lf 110512261243017) (lf 110512261243017)) (lf 11611234467) (lf 118211393167559) (lf 6913024067)) (node (node (lf 954862087519248530) (lf 3162443) (lf 954862087519248530) (lf 954862087519248530)) (lf 131953275027628) (lf 14832738507) (lf 16040960203)) (node (node (lf 6241394717) (lf 3408249) (lf 6241394717) (lf 6241394717)) (lf 94902964506261946789871642) (lf 51132995510293) (lf 9372026984762097385646)) (node (node (lf 55528088969251) (lf 1523770) (lf 55528088969251) (lf 55528088969251)) (lf 17114325151) (lf 104576584825607806998102042) (lf 141304224522429))) (node (node (node (lf 1433759) (lf 3277089) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 1477220814650114056) (lf 130307497435301)) (node (node (lf 13745439023113) (lf 3473751) (lf 13745439023113) (lf 13745439023113)) (lf 12550824083) (lf 7449731143) (lf 68726792429613)) (node (node (lf 2214846487) (lf 3383707) (lf 2214846487) (lf 2214846487)) (lf 855787295844221082) (lf 8117540287063797563540) (lf 141303419314353)) (node (node (lf 125906229469349) (lf 139651399532616) (lf 125906229469349) (lf 125906229469349)) (lf 6644359235) (lf 1810525) (lf 141304358887615))) (node (node (node (lf 14161191059) (lf 3391789) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 7969822190145161560200) (lf 3375461) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828761849185206420) (lf 1513271052884099148) (lf 139104396091597)) (node (node (lf 14966579355) (lf 136349643374616) (lf 14966579355) (lf 14966579355)) (lf 8389107765) (lf 122609976631495) (lf 2039929)) (node (node (lf 15503532199) (lf 138552827412566) (lf 15503532199) (lf 15503532199)) (lf 55531042054213) (lf 139103053717709) (lf 3187075))) (node (node (node (lf 10182836931263069331474) (lf 3350935) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819226791) (lf 13893198019) (lf 136905372803301)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 104465954029718) (lf 6107586627) (lf 16175194343)) (node (node (lf 2885984291) (lf 102266661453876) (lf 2885984291) (lf 2885984291)) (lf 1135011022027194524) (lf 119311307448473) (lf 8389615707)) (node (node (lf 101716705222823) (lf 136354743648356) (lf 101716705222823) (lf 101716705222823)) (lf 1026937276696404162) (lf 12913288357382577569822) (lf 3178765))))) (node (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 138553901154406) (lf 128104984289445) (lf 128104984289445)) (lf 56629748359235) (lf 140202699612319)) (node (node (lf 117108257235091) (lf 3547567) (lf 117108257235091) (lf 117108257235091)) (lf 3288719401) (lf 5167996997) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 3441009) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 14295916691) (lf 132507192058063)) (node (node (lf 3422904355) (lf 1474612) (lf 3422904355) (lf 3422904355)) (lf 8523341871) (lf 1117012018962530456) (lf 2072701))) (node (node (node (lf 630813) (lf 3424537) (lf 630813) (lf 630813)) (lf 12550758563) (lf 127008023044291) (lf 59930162520101)) (node (node (lf 1252017190694215698) (lf 3211601) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 3557187603) (lf 14832738501) (lf 15973843114)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 94905178124557991190806554) (lf 1531274456545656852) (lf 1657386792662171696)) (node (node (lf 55528894341157) (lf 138550948364346) (lf 55528894341157) (lf 55528894341157)) (lf 4094042145) (lf 121510733439131) (lf 139104060407996))) (node (node (node (lf 1543675923) (lf 3211559) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 1261025489527668744) (lf 3440987) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125476) (lf 16040730831) (lf 16980517101)) (node (node (lf 6375596059) (lf 3539327) (lf 6375596059) (lf 6375596059)) (lf 4094124085) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 1026919682631049378) (lf 126458065109076) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 13624729795) (lf 68725718605853) (lf 140754602934462))) (node (node (node (lf 14161240211) (lf 3391797) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 8560262142083443753096) (lf 130857387475110)) (node (node (lf 50029859659795) (lf 3359079) (lf 50029859659795) (lf 50029859659795)) (lf 12416606359) (lf 131955422773452) (lf 1957999)) (node (node (lf 1318945) (lf 109962437656616) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 999917878962176150) (lf 3080313)) (node (node (lf 1035923583082487970) (lf 131956025983066) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 117111478853827) (lf 1135028616763637916) (lf 3326211)))) (node (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687883331) (lf 1004422578034032798)) (node (node (lf 99516339658901) (lf 3227973) (lf 99516339658901) (lf 99516339658901)) (lf 7583703085) (lf 6241787981) (lf 136904835670185)) (node (node (lf 1286173) (lf 3391859) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 14698569923) (lf 17114718439)) (node (node (lf 12013838499) (lf 136351522422836) (lf 12013838499) (lf 12013838499)) (lf 11732696719070832476190) (lf 52233044189211) (lf 1711436586065690684))) (node (node (node (lf 1679517) (lf 3195163) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 1035945575462789314) (lf 1603340847750594596)) (node (node (lf 10671562903) (lf 3424597) (lf 10671562903) (lf 10671562903)) (lf 12550840499) (lf 1695823) (lf 1941613)) (node (node (lf 14832378013) (lf 3391869) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 121510330785941) (lf 132507192107217)) (node (node (lf 99517145063587) (lf 119860189937736) (lf 99517145063587) (lf 99517145063587)) (lf 175926021586976) (lf 122610245001371) (lf 1720444884832075870))) (node (node (node (lf 3422740499) (lf 3408169) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 128106595147913) (lf 1612349146651181126)) (node (node (lf 119307280490633) (lf 3277149) (lf 119307280490633) (lf 119307280490633)) (lf 1387141674136010772) (lf 14966972615) (lf 15906676941)) (node (node (lf 86441664369572614550798358) (lf 116558433779736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504365) (lf 1540278906820018198) (lf 1007667)) (node (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 12839492372788972978204) (lf 141304358969585))) (node (node (node (lf 46730922074131) (lf 3522869) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 1486237360290627659) (lf 128108608659625)) (node (node (lf 10404368998033204142098) (lf 3506535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819259559) (lf 5839167571) (lf 69826572574799)) (node (node (lf 1297054836638056472) (lf 1376296) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 139100906021021) (lf 119311441764553) (lf 136904835801273)) (node (node (lf 1333091880732508196) (lf 1884262) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 125908377182403) (lf 69825364451415) (lf 3482023)))) (node (node (node (node (lf 145138219417609) (lf 3522835) (lf 145138219417609) (lf 145138219417609)) (lf 1342097980676988962) (lf 113812943986883) (lf 6913040483)) (node (node (lf 810733705035423890) (lf 3342663) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030849705) (lf 7315628109) (lf 9150634525732254580904)) (node (node (lf 6241361947) (lf 3539315) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 51132995625029) (lf 17114718383)) (node (node (lf 801734203301724323) (lf 116560715481146) (lf 801734203301724323) (lf 801734203301724323)) (lf 140200551866543) (lf 104575551798932480008470554) (lf 1711436585126035516))) (node (node (node (lf 647199) (lf 3178785) (lf 647199) (lf 647199)) (lf 7315267629) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 14429708439) (lf 3359063) (lf 14429708439) (lf 14429708439)) (lf 1466531) (lf 6375989323) (lf 68727060930637)) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 119311307415701) (lf 141303419347153)) (node (node (lf 125906229436579) (lf 131954818023496) (lf 125906229436579) (lf 125906229436579)) (lf 5033730115) (lf 999920078253801626) (lf 1720444884026638398))) (node (node (node (lf 10134659219) (lf 3195179) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 128106595131529) (lf 131407277777095)) (node (node (lf 7969822190145161576596) (lf 3342687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 1712209) (lf 139104396091621)) (node (node (lf 14966595743) (lf 125354526933016) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 119311441748119) (lf 1666398938913718322)) (node (node (lf 127004935774371) (lf 126458199326806) (lf 127004935774371) (lf 127004935774371)) (lf 55531042021443) (lf 121510733455517) (lf 141304291852528))) (node (node (node (lf 46731190542357) (lf 3522875) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 13758980291) (lf 136904835915977)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (lf 104465954128038) (lf 6107619411) (lf 13503521126143398363182)) (node (node (lf 10805805208) (lf 136350717116456) (lf 10805805208) (lf 10805805208)) (lf 1135011022429913260) (lf 119311441666201) (lf 136904768684216)) (node (node (lf 97318121824421) (lf 2080894) (lf 97318121824421) (lf 97318121824421)) (lf 125908377247941) (lf 69825364418639) (lf 3178761)))) (node (node (node (node (lf 11275534473) (lf 3211543) (lf 11275534473) (lf 11275534473)) (lf 12550774955) (lf 127007486189767) (lf 6913024035)) (node (node (lf 1237015) (lf 3195211) (lf 1237015) (lf 1237015)) (lf 131953275027624) (lf 15906480331) (lf 16040960171)) (node (node (lf 4093878293) (lf 3424633) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 1531274456545771588) (lf 1974385)) (node (node (lf 55528894275619) (lf 125356808634426) (lf 55528894275619) (lf 55528894275619)) (lf 1144019321196232862) (lf 122610379350227) (lf 140754468831452))) (node (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651620) (lf 1477224663142154248) (lf 129757943210180)) (node (node (lf 18143619768329) (lf 3490135) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 7449862223) (lf 13429734148748914294828)) (node (node (lf 4228128799) (lf 3408255) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 990910679573217428) (lf 9445818464107210014928)) (node (node (lf 125906229502117) (lf 117661971955796) (lf 125906229502117) (lf 125906229502117)) (lf 97322144410151951708749891) (lf 51133398294605) (lf 141304358756543))) (node (node (node (lf 10403111059) (lf 3457325) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 7969930299079227113608) (lf 130857454854342)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 114912858317001) (lf 139104396091565)) (node (node (lf 12819095703) (lf 138548666662936) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 122609976631447) (lf 3080313)) (node (node (lf 11745419427) (lf 139652339056726) (lf 11745419427) (lf 11745419427)) (lf 55531042086981) (lf 139103053717661) (lf 3195139))) (node (node (node (lf 10182981046451145187346) (lf 3375425) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452263) (lf 14698537163) (lf 132506789388489)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 104465551376534) (lf 6107586579) (lf 17114734831)) (node (node (lf 3422855203) (lf 109963242962996) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 136903762026649) (lf 8389615675)) (node (node (lf 97318121824393) (lf 138553766936676) (lf 97318121824393) (lf 97318121824393)) (lf 1026937276964839618) (lf 122610245099727) (lf 3195149))))) (node (node (node (node (node (lf 141841429446674) (lf 3162383) (lf 141841429446674) (lf 141841429446674)) (node (lf 128105521160357) (lf 139653412798566) (lf 128105521160357) (lf 128105521160357)) (lf 47834058006599) (lf 140202699579599)) (node (node (lf 99516339626131) (lf 3490115) (lf 99516339626131) (lf 99516339626131)) (lf 7583703087) (lf 6241755211) (lf 136905372803273)) (node (node (lf 981886983952629915) (lf 3457393) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622825) (lf 14698602707) (lf 132507192058031)) (node (node (lf 6644129827) (lf 125356405981236) (lf 6644129827) (lf 6644129827)) (lf 8523341855) (lf 1117012018962432152) (lf 68727732019261))) (node (node (node (lf 630829) (lf 3490073) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 127008023109831) (lf 55531981545509)) (node (node (lf 87421443301523) (lf 3342673) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 15906480325) (lf 130857723052202)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 119311307530437) (lf 13577312605488510795824)) (node (node (lf 10773132750418941878306) (lf 139650460008506) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 175926021685296) (lf 121510733373595) (lf 2089087))) (node (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 119311039013063) (lf 1892455)) (node (node (lf 119307280507029) (lf 3490139) (lf 119307280507029) (lf 119307280507029)) (lf 1387141674136125460) (lf 13893198023) (lf 16175177933)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 52232641470535) (lf 9445818463007429755056)) (node (node (lf 1026919682631073957) (lf 131955623329876) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14161600707) (lf 68725718556749) (lf 140203706269886))) (node (node (node (lf 7748434236364146507923) (lf 3424565) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 1663051) (lf 132506789404901)) (node (node (lf 50031738740763) (lf 3408231) (lf 50031738740763) (lf 50031738740763)) (lf 12819308711) (lf 131955422773448) (lf 69826572574823)) (node (node (lf 2214846493) (lf 116559507521576) (lf 2214846493) (lf 2214846493)) (lf 103916399665309) (lf 972895731106496662) (lf 141303956185305)) (node (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 1135028616360984732) (lf 3350935)))) (node (node (node (node (lf 13020446866) (lf 3293455) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034123400) (lf 138555109113976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687948871) (lf 1144036915530088606)) (node (node (lf 117108525703317) (lf 3342661) (lf 117108525703317) (lf 117108525703317)) (lf 7583703081) (lf 7315529805) (lf 9150666052579048063176)) (node (node (lf 2214830107) (lf 3424627) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 14698569875) (lf 16040911055)) (node (node (lf 11476983971) (lf 138550545711156) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 51133398278171) (lf 1711436586065559612))) (node (node (node (lf 1679533) (lf 3244315) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 1035945575865450695) (lf 1603336999258325028)) (node (node (lf 14429659287) (lf 3473749) (lf 14429659287) (lf 14429659287)) (lf 12148170915) (lf 5436465223) (lf 68727060930661)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 117112149942421) (lf 141303419363561)) (node (node (lf 125905424130211) (lf 1638472) (lf 125905424130211) (lf 125905424130211)) (lf 175925887369248) (lf 120410684874907) (lf 1720444884832075838))) (node (node (node (lf 3422773267) (lf 3424553) (lf 3422773267) (lf 3422773267)) (lf 15906218149) (lf 128107132035269) (lf 1612349146651181094)) (node (node (lf 119309428007061) (lf 3342685) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740197) (lf 16040714439) (lf 15906676909)) (node (node (lf 10805829787) (lf 117657945423896) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 1540282755446259734) (lf 811091)) (node (node (lf 1324083581899038754) (lf 119861129461846) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 46734143692867) (lf 12839492372788570325020) (lf 141304224751857))) (node (node (node (lf 46731190509587) (lf 3359035) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 113813212455107) (lf 136905372803303)) (node (node (lf 87421711769747) (lf 3178861) (lf 87421711769747) (lf 87421711769747)) (lf 12819259543) (lf 6107603027) (lf 69826572574767)) (node (node (lf 88521357631641) (lf 125355600674856) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971885) (lf 136903762043093) (lf 140754200363224)) (node (node (lf 1333088032240467976) (lf 1966192) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 117111747322053) (lf 52232909938719) (lf 3514795)))) (node (node (node (node (lf 145140366901257) (lf 3227925) (lf 145140366901257) (lf 145140366901257)) (lf 11745468587) (lf 118210990497987) (lf 6778806339)) (node (node (lf 954848893111279762) (lf 3424585) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030833321) (lf 14027432139) (lf 9150666052579047833768)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (lf 34638710399003) (lf 51132995624981) (lf 140203773452495)) (node (node (lf 1351717) (lf 117660227125306) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 104576584825608357357961242) (lf 141304224653533))) (node (node (node (lf 647215) (lf 3211553) (lf 647215) (lf 647215)) (lf 4094009381) (lf 44535120437257) (lf 130307766132901)) (node (node (lf 963857191877664914) (lf 3408215) (lf 963857191877664914) (lf 963857191877664914)) (lf 1466515) (lf 7449731147) (lf 68727060930605)) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 121510330671253) (lf 141303419347121)) (node (node (lf 99517413531813) (lf 136352864600136) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 990912328639266970) (lf 14093884496544365527102))) (node (node (node (lf 10403094675) (lf 3244331) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 128107668971721) (lf 131407277777063)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571364) (lf 62127843418185) (lf 132507057823949)) (node (node (lf 10671579287) (lf 126454038577176) (lf 10671579287) (lf 10671579287)) (lf 4094074925) (lf 122610110881991) (lf 1728691)) (node (node (lf 11745435815) (lf 131955757547606) (lf 11745435815) (lf 11745435815)) (lf 46734412161093) (lf 139103053766861) (lf 141304157634800))) (node (node (node (lf 46732801155093) (lf 3277119) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 14698520779) (lf 136904835915945)) (node (node (lf 120407060603027) (lf 3162479) (lf 120407060603027) (lf 120407060603027)) (lf 104465954128022) (lf 5839151171) (lf 13503584177088541343790)) (node (node (lf 1335331) (lf 138549740404776) (lf 1335331) (lf 1335331)) (lf 1135011022429913244) (lf 136903762043033) (lf 1153058409375531192)) (node (node (lf 101716168335525) (lf 126459138850916) (lf 101716168335525) (lf 101716168335525)) (lf 954875284611965122) (lf 69825364418591) (lf 3211529)))) (node (node (node (node (lf 13423018121) (lf 3277079) (lf 13423018121) (lf 13423018121)) (lf 102816082649251) (lf 127008023060679) (lf 13060754226330580041762)) (node (node (lf 47830433718291) (lf 3244363) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 14027432133) (lf 15906463915)) (node (node (lf 6241361941) (lf 3449251) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 1531274456545771540) (lf 62129856946257)) (node (node (lf 29140078370853) (lf 126456320278586) (lf 29140078370853) (lf 29140078370853)) (lf 4228358193) (lf 122610379350219) (lf 140754468831420))) (node (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 1477224663142137864) (lf 129757943210148)) (node (node (lf 1261025489527685140) (lf 3539287) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661834789) (lf 14027448523) (lf 13429788193594314162220)) (node (node (lf 6375612447) (lf 3441023) (lf 6375612447) (lf 6375612447)) (lf 846779546229620890) (lf 972894631594852500) (lf 9445818464107210014896)) (node (node (lf 810742502202319010) (lf 119860995244116) (lf 810742502202319010) (lf 810742502202319010)) (lf 13356277955) (lf 68725718605909) (lf 140203773386943))) (node (node (node (lf 12013723795) (lf 3522863) (lf 12013723795) (lf 12013723795)) (lf 3154468903) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 50029859676187) (lf 3424613) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163456660) (lf 132505178595529) (lf 139104127590605)) (node (node (lf 14966579351) (lf 139648178307096) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 118211661586583) (lf 3080313)) (node (node (lf 127005338427555) (lf 1785946) (lf 127005338427555) (lf 127005338427555)) (lf 11953868503918762827842) (lf 1135028616763703500) (lf 3219847))) (node (node (node (lf 10182981059645553156114) (lf 3408193) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16040583343) (lf 14698504387) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 3342703) (lf 120409073901723) (lf 120409073901723)) (lf 12416622761) (lf 14430150867) (lf 16175194319)) (node (node (lf 6644080675) (lf 116560312827956) (lf 6644080675) (lf 6644080675)) (lf 4228341807) (lf 136903761928345) (lf 8523833435)) (node (node (lf 101716168335497) (lf 139653278580836) (lf 101716168335497) (lf 101716168335497)) (lf 1026937276964864197) (lf 140202699612375) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87454889f30b2a0db40188471008204dc24d8483044a29ac007804306d2261419383430d421d343a587a30f8e1f242f489f10ec2246448d87f30fd222d4432854b058e0b1403c8077034a00a43fd87db103602922caca9113e62914051869f0f4a0e4c52280a3152227cc10e849b0062049c2ec89df021a29cc2dd86a108ce088c109874b062a1f0c19d87c70f921f2c15685e9099227c44f789850082147c28e8761026e01c41ee891912361fcc3f488c110b61654075882b0fb61fec01486b306ae0694146823c9523028c5228223044a08743bc877b13ea277c23f847d08ee29bc007804100622a4408082bb072e04cc19d4a73948a028c3508223043a126c01885d913be1dfc4fa8a950f861f041cb8a72952b22ac3f4891b0ec21f244f84a93867605842d94a918146291411182250ef21dec4fa89df08fe29f40078a75820216ca3d1ca4501461a8434f822314ea27cc3d1832714a61f0c4fa4a758ef21dec4fa89df14fa1f02539c4c90081028e522822514ea29cc3ab8a6f13be1dfc4fa80a3151f0e4c19d4a8d8fda238253dc74b14c30f6c28e47fd950a22d2051ca45044a29cc53789df0ef627cc53d86a30d8a27bc36589eb146e0434356877f13ea28744e8875714ea088c3a58749066a019407881230f8e003c53080410bd20ec428189f1095a27043b08919123624743f987e90fd622d446e89050a92152c315862d07b60f740cb82dd130a06740d280290ff61ff43ed87df0fb2201c44888a5000e104c26c80a30e461bac01c4a7b948a08945398a6f13be1dec4f9877f13ea1d5c53a87490dca1a74526870d0f3e0e5c4f687c9067627c40ab8a7a951712a43514a73948a29cc540c3370eb129ce5458a4514ea29cc2dc89df0efe27d43bd89f315022a343cb87c0951b1a8c545ca4514ea29cc2dc89df0efe27d43bd89f3150216ec112821d0e961d24372869d149a1c341cb89ed06760aec3cf800f0f9227c43ae891912361fcc3f488e51156193420083cb079a129401885dd151314744e04a8194ee1e9434e87c694e729d45228223044a087453989df0efe1dec4fa89f315122a0454587bd0f412a2e522821d044a088c53989df0ef627cc53a877f13ea2a2435186cb13d61ab42f4874b0e920cec3e182bb0f92003c4f8875f1232246c3f987e9116a237431583cd0796100426680410c1215244e84a898d3a1ee43cf4a818d461e5c3e18a7786621d62539c5b714fa27d43bc89f314e617640184a75948a088c112832f14ea27d453b89f30ef6277c53785b914fb181453cc603008129de53a89f5148a0c9c1958343044a08741b6836914da00c43ac8483130a287435189d10dca293438689ed14ee1e743e285bb0bb612942f4815f138229e453e89f094ff1fa4455851e94f326143a48a8313d629fc4d78a8114f2218a543c0710a3d29fe3a5840b07b629fc28e8a858fe622a2541c6430c7a1a0c0df4a818e9a0b14163819700ee190c4a989eb0afe068c3b9831112d929fe3a588b50a9129f63a48a7b8ec2246453cc7f311ca193c0e482fc94ef28744e8874d0e921f244f887611232246c3f987e911ca2194327864d058a0b1c0e4840d02f229dc007806105f929de0cb850307862704321807900e227ac51dc007034a28ea53aca45065e089410e87790efe27cc4ef836d006229ce2eb8a718b6e29be2878a5f8a1a003a527c5d7006129165228a4f13ea29bc52686ab14e20cfc19e82b90576297c0074a71949e27d45378a4d0d561a945228a6d14d627cc3bd89df08fa01041ca8a67068129be52789f5148a0e5c19e83410eae0ae415d800f14d61aa453689f30ef6277c30285b894db0db451b4a6b88fe11d44ef877b13e629a61b6836b0061293e52287790efe27cc4ef8a4f08fe294c19f8a678572298e15d800e94a71de44f9836d14a5293e3548a3706da176419f87570b6d29165278125148a03fc52c8a4d13ea1de452989f3146e1aa252cc6a50d56094452bc49d00612916527812513be295c3bd8a44949f293c08082bb01ea277c19c877b14b227cc52eca370d49293e53180ff01f2293c00782b90672296435286ab146e11f44f980410ef22972531c9df0efe27d4531800f057229961c9833894c7298c159833914b2297c3554a6393be1dfc4fa839705660ce2527c0ff01f2290423f8a370d5627cc3bc8a4e94c3277c082877f0ef6049c4fa89f30f921e8252fc47f08f6277c020877f14bb0e544fa4a5982b209fc0208713099627d435487790efe27cc4ef80f9146d295e4ef877b13e61dfc4fa86a906860ca4092832d06d60da4018898508ea11c452b80fb02b6003c35286e50e1a27b452c89f114b71f243e24a598e9a1d243af891912361fcc3f488e510ca193c16281c9032e065252bc9df0efe27d40208a558e2a1a92529c7790efe27cc4ef836b14a311dc0184a4f93ea293638a8a4b8e260102524c809148f00a43ef87fc948b28dc4f94a438fb2001a520c47f0d5128fe03c8a3d800e28ee01487d9124e1fea51cc807124e228a51bc6d30da200c251ac47d0c0616c2519c6af14630d6c3c64a2f883e158a516c479079528ae00380390fba24a44044a29901200e2513c78b144b1fac4984a23921624ec48c4a2187821a8a50fc30501b12876284850b001d286e05785669433076c3314a17812214fa50ac1230061) (ReplayFast.packedGroup 6 0x15cc3ba4c2b80ee0b22614c64f184f24fc474c91f11d13096455851e984722dc497890c8ffb13b420583db0a921ff428e4c2185561d6260fc3430f1d1fbe3f788b1180130765c88c009837068c1664c1983462b4260bc28f03e1305638687c2981f13b46074c13916a2462608c8ab1801303e2a58b4d969a22f2606c28f0e49302e276851c9813143c0814c078dca1f02602c30705f1300e1868770980313b428f4bff95ae18b2511c75514461d8a5fec1e10cc92fee0f0866297f31f2c3cf4bf78f961e72441c3a90fe31fc44414bf585560b6a512ca2511bd2fce18182ab05ad2fc6205865097df0f643154bed8d5a1e925f5c66f0f9e1dc25f4c007108a1f7649487dc9493292401c4be7846e08c41d74be580da0302039c073058d2ca603b8b2897c714cc16e4be185420d141624a27832e1ab455647fb8ff600a248eca2712392f7e2768bdd80ee147a521c3db0c551f6e3ed8a4297b7102c2a44bd98eba01dc4918af30a3d2f5e1ad878e97ab01dc1634bd387b618ac470851c964b141c59246f580721bd440788d311f91ece1c187b29137249c44d4377878212641fe437586ee00ac1ba4bd18a0216ca5e7c7a10f3e17745a14bcd83b6083a5e5c4a3093e18f25e4c70703be197a5e3ca7309012eae2138baa978b12941fb4bc3935e2f062b989d0977f12941fe4bbd8e0e1d125ddc0130189293e2ec8a4e9773107432e4b0b8ae22c2a5dbc6fb0cb92ed6338865e97670f9c3204bb183a60be25d7c75705ed2eb63f5875c9133242444c4bab8e0a19725d4c6ad0c792e9e1568758974b078417c4ba3849a00c25d0c3090ee52e7e1878772973b0c3c3b84b9b83920be25cccadf12552e5e2bb877495ff1b9c57f48658dfa2a623f4c7e910ca2ad25cacabf0a912e4e48f88b897231ff42a448b5927622d25c7cab311b52e36362879c9717102c3264b898a021d625c3c1bb0cfe2e16361863e969712c45a5481191aa1f9e01c87e710212e0e1a8831e97031d4c2904b7f877e10aa5bec3030ee92dee1b487a496f304041a04b778dae00c25bac6f10f59213e48f884e96e7058413d839c96e32dac3c747358e6a19125b7caf1155d2db61f9863c96871b6c5a14b6b944a219a5b4ca2511592d9e3738b658c2a19325b1c6150ca12d8630a8b5f8dce193a5aec1db0cbd2a3e1598a8e96b7181c5acc7170f812d5e20f865c95eb076c57a4b5584f60102542ca8512712d4e337876e96a30c0c3b94b4f969221fa5a6c7ef12461d825a5c4b30f592d264978864968f2be43d64b45925e23725a1c6dd0061209e46b8826967f2cfc3af4b4187de14e23f5c7eb123920ae493882a967f247448f888095d31a345744b3d8f6212f43d74b3b855a0cea404c03901da2024416c92910592ce63578aac8fe71fcc4314b3788fe16da59ac76115c21ec2599c54909761eb2598c6ed0f591fce3f989390f612cbe1b4833a965b1c4c3e04b2b87ea00c2594c4ed0a412c9e155830305ed21461a5878e8fdb1fb44284b258bfa2c8e23e85b896430fa429c4b1f8dc200c258ec7030f852c6e212856a96331d8c3c78b1792362c56497892c96271fa4496878e96232b7c4314b0f8ade1dd2586c56f0ee52a465488938961713fc2b34b098c0215aa583cab905892c1637e87c0960711fc2dc486d8fe221b2580c52111572bf44554aff8fe624e43d74afd8fd22bee48d876095f32b843b04af78ec6246c497886505912bd615582ff05f12bce3f788b095e31484470c8e1121222ba577c8b115db235c4354aeb925e22aa574c30d0ee92b9e3178ae5951a21a2571c6e70eca1ebc570c91915bf24ec49c4add8802198a56dc64d1566246256cc62f15af29143b14ad5923a247c4824ad38bfe15aa568c6150c5d2b3e44c89091241211e48b8846959b0d1418e4acb8df6197a564c31d10df1fcc4374ac78fe624643b14ac58cd21dba561c6cb0f3d2b062078549097a193255fc8b9123e24fa55ec41f0cc5224e48b88928fbf00e43ef8808957713d42f58855881e15223efc7df10aa085255cc76311d723ac4324ab785560c0c17c4ab585420d441624ab392762392558c4a500612abe1ed862e955b18543164aab8266179424d84a90d5129ce24d8a72955313fc2b78564954f190431f84a70db200c2552c6410c7e129c1fb4aa3899e2a6a550c719099e010254fc2250d552a760cb82dc953709fc0204a998f9a1f0254ac1c903292a4e24e85b6952324ec4254a73893a1e72196c757065a16ca535c7090f961f02522c8dd11d724bc48d485b92a601dc4c247a3921223aa2cac0690a3d028e3d189f5148a088c5498041072e2a444f9885b1382028c53989d10b2a27ac350869f0e9a1f1c3e18a7d0f9227c43b0891b0fd2219454a87a5068629ac1b48481130a12641628a97832e190a54ac7a313ea29141118a9300820e5c05186a10f8e2a444f987c302b61e6c159833a95272a444f987a313ea29140518225043a11c423d8031001e0db407a82bb151d29ce3508223044a28745298041098e11ec264856b001e017c3ac4a53872e18243e3485b952227cc0518a45043a216c24d85dd0061216e54889f3148a028c34f82250f4a29ac195800f103714143ac47a3952227cc0518a450446089410e877f14a6277c23f847d08ee29bc00780410062040415d85d91525165652282230146)) (q (ReplayFast.packedGroup 6 0x360628083ed08fe150435188cb0b6e1b3450a4d7f801a064c24086aa9af335b46bc899a9afb14fc098853890370ac440d49138ba2244a6bdc0b305ed35e63c68351130935b63bd877d133124ee11f86a4925f0f041f4891e92230024158891092531df4627878b0d5e261a493c3510efa1abc48a8b6b0f19247e35188cb0dc5245e32188c78316231a48ac1a31569244e2cf85d5119600c2488c08b121f0b6c16c824d03812436280847f08ee167c1fc8538921715e4484c6750ee923ee15081a3058923c628083ed11b311fc1e548d78af2234e340877491971a8c12286aa918f09040df48c383422ab243dc26d1ad900a643d8028800f21ec003403991a600e23f1c8d30fc5200647d88008fcb23ec3f247e1922e1f82420c9171081205e48b88168ff3245c3fc48c1925223c245ec92911952276494889c907f24a441f4853924e214a409c91f1025221e497890c910b24bc4614871925e21c2407c93b101d21d649d88c084d722141354053910a014a42fc88510e920a64428828877b235c1de414d91ae0532402c8d71009217646b88c69067235c45e423d921208f23aac9150ea9205648987549027243c3aa480f92161d52406c9110ea9187e46c861e877b221c1de426b90be09aa11ec85d04790536419814c80a7205402948059026014a01cc80f0071200640680388053201401447ff8ffe00a23f2c8010051001e3f280068fc71f8c00347e18fc2001a5c7c615171d35de3b089f08f671e043d94cef8cd633ba67ac2b519e9347e1888d1e965f0ab45974d758ef228c26b9c7790f5d35c63408c2c9a4b09046924d6f8d061dd23ecc6150c36187400381a90fb2249c41e4d6d847e0a6a6b5c2b319ed35a609985e71acf00bc1bd4d6588fa16c26b1c4270cc9358623e86a29abf1cfc26287469abb10d43914d5b88fa1c3c3514d5988fa134a6abc5070ac535366a6876095bb072456e4d558d3a18fa6a9c69f0b6d219e48f88669aa306e431f464587e219126a7c6cd0d46126431e4d4d925a246a6a5c127067535260ad833a9a8f13d44de4d458d8e1b240184d43946e1e7a6a0c21d0671201e40380389a7f11c43514d038816340a69ec4a50c8534ee11c82c49a730d8c3c74d37843a094a69ac11f058d200e01488d3100534ce2f68d3189ea1522697c74f0c5534b635686429a572c5445b4cff99fe1c8a694c7790f19349e30a89c28fbb1f74003488d922e2232445c929111534960c581c49a47006c06841918322063c19c4d218802197268fc01b0afe0362496c92f125a1e3268ec57f0ee9346e38687c69a331b9432e4a39947200e268bc225067134561a181970589344e1f3863c9a23105c2b14d0f8bfe1f1a681cd030c993436341877098931abc68048e598922392685c68d1859342634687749a0f11ec1e54d0589ea26fa681c74f0a9934063928cff8f1a2c544814cfd87e218f267dc3410672049452c4b778d961a9236cc6d916ed2246493889099f318b4319861707bd33de0ed82f499eb078417e4cf38a02174c3d08bd119e316c4128812514e600c2677c41d0cc533b60ae8161155133ae205875d1826153a674c5f70f61339e3a68751193e1eba672c96d19c727bc4fa899b19c30a3c1c183a699bf03044b68013135d33761c88aa2960f1d345834cdb8bba176c0184cd9805a00bc1b94cd782c20e7266ac2db05ae04bc04b4cd38946138a5e9c61517a533463448c02921b24343aa4ccf835e18fa666c70b072a1f0a665c4ef14c133261248372998f0e640204cc589fe15bc29e4cc3873618243e24cbd834632f461a4cc182ba15aa65fc1250b6d201e4938806997b2b941624b8f8c9a2e3c3154c238eaa308c2a44cbb87261f1a65cc7d70f8123de49388f6996f067c1ab82a30589207e01c80a5101a23ec40f48dd925e237265ac2a10589238628e88e10c5d32ce3e487c099631f343b74caf8ef21e2a656c28f0e5532ae14787288fdf214403b87ef126932a62d18758994f1abc1ed878b194b2da428e48ad923e22b2651c7c918c9237e48f88de904b247c4124c9f993e250244bc91f112d317e2b68c5e9943141c6104adb8eba185456d4c9f8f46193264ec0630205326e2838758993318543578a42992f1b94352452587b6149264ac29f0eb1324e3d188ba958f2b1c4724c9196ce309c3d84c8f917224c2646c92f125a2f5a645c37d05e93226334865e990f2bf44284c8588022e5245cc91f11721522483c909120d320e1e68c7699030ac43ac4c7f8cfa2db263ec4ff0ac52bb60dd866d0c8122c64588aed058d31ee1c187ae98f30f6c63bc8ab0a3931d62058b6498e71b9c2058c71972a1eb2637c36915851446004800d0a2131b6336863c9017202c01c4c6b88161532634cadb0eb9319e333863c98cb1c343e04c638f962c12630c3b708d5317e27f8a2e98bb2bf45eb43378eae11fc52083370b71316e112834098b31abc3154c578dfa1f5a62ac4eb0eb1314e356863e98a3140c3ac48518efa2142627c77d17ad31361c987c298971b9c3d6491d8ebe1abc48e49399272312649d8900988f1c6c3514c4597321e3a621c91d0ebd2bf657e892c98831b9c5a34c3f85661d6261ec30901b1237646e8aac98770ad43ac4c3981ba165a61bc08b05b92c2e0578b0a986b068c5564c338aee2e7a618c1e90e4930be356862a985b) (q (ReplayFast.packedGroup 6 0xa841a886ef0de6098c4f789ed063a19bc439885f10ce24dc65a89150f1a065c62989ea9cef25b42c582a106a239d459e8a87927e24f44338b1510e238dc1a68c4f063e171c543882b0ff539d615083511002201c4188e75189e1e342e385c90ff62b261a6822f1592218a73ac2a1126224ac433886f150e0c7a6bbc2a106a235dc48d8919162a21c456f878d063a1ebc3568e738426325a738c5070aee383a543c2a11c6e0b1c03880ec89e713cc5434e6f8f462032599c5f5166539b625d85489cd717d45ca8b748c3f187c4c24e6993161b9c4c44e6780ea0312732c7a10f3e1b845274deb8ce22d5a441c6190c2e1f7230fc61f062a27d44f987811106270428085d3197e33c44f885e91b6d220e4fa878112da162c18a8383068a220c72488fb196a27ac0cb8e650f5e25143f88deb19c939967148e609c930d141c187810542218c4358b4910de2b7c579887f063e0c743d787b107520e9c0a28263097a043c144880714521f9c41a87fb105a23540b680ed0bf201dc27c8c0109221482441c9f115f225b44fa89f10f020e0c1a28e0713d60c543d787b11aee220c49286d50fe23392441c4bd068a1d847248925027e220a278c4f109e61f72731c18f044d320e2dd8c829cc31b2c31f4e418afe390272fc4ed13b939764588c009cb70ad472cc2b7001d394e0578e529caf141c728856b1cab17f40204e538aea107c2b34e51884e0102727c0dd0b65393612e826703d939262c58e489c97098c1924e498ec2246c5a48e3710e20a843cf879d068616ec18f831d19e6391e2798071184939161ed86329c8715cc6e94e418d021dba71fc6cb0f3938f610d86a49c7713b42a54e3989da204a71bc2a1069e38d603c82c69c67004c0f84e038c8218f40c48e029c571b0c7154e318d9e190a717c013087d38ae333863e9c37068c30a8c350de6386a703c1a3157232d268ac1a30c6533ce131880899e31e843ce8cf10b6532fe2e9879d0d96174c3d0879d04a214046798cbf025e00c453985b700ae363a65fc2510a02174c29e85410af2129c1fc8031078232fa30fc9851c0e27cc30f89f11572371c71589df138225b471289eb09de0a843b0891b15d614741e686cb158634543214e2b8b761d8418a89250fe238aa712c4ef0542068c3af891b15d62d24443834d0592185c30c807900e21f6c3fd8bdd8b7a36f230fce071382277c27789f30c3e371c18a8bdd13d638b44a980771c4a21ac5a48af310fe147c2dd8e2a9c4b0a847124e2d8aee2e826e1c85f12892f764b682a1062a23ec431886b1692203c579887f0c2a27b471585bb17ba254c2bb8b531b8538ae3d0879d06861b146724e298cd219ec713c9ed0dce27ba712c2c706862b0a711c6cb0c850d36150834c9c430b2428cc74f0a3218ba70fc4f109e61f6a703cdc71c0e27cc4f58985054225b44fa8315070623ec1a28863169221bc56f887f063a1ebc67282130dca1b143524e1d89fa1f8270dc62f1c3328a42498a469c2f177451b4e158d7e00a447a4e138ade1dba708c4ff0ae2383e05785649c1b13ec4434e0b839a072c5154e09868a0b1a703cbc713e53816320863d1c07093c0df4bcb9796138a700c0af05ed0d361a68dff833e0b126fec1f303e205e40e84bc78d962f1c6f8ccdb0f39370e1a28ce4978f1b843cf824d0486190c35286a907da132c5e3461f9b86187c4f989f51be236cc6e389f10eba246456f87ad0dca1b2c351879d1bf71e7c5398df49be327d44e88db31b8e37c46fb4df9879a065c3204df78d961e743cf863d094a37d609985e09be31a04334867b1be226fc4d689e513c613b46394df3957e1eb26f8c6810cd219ec27a89ef13da37b663989ae8c3f370c30f8ded13e537be3f889449bdb27d44c28db31b8e0c541c183450f6224fc4a288670fe232d467281971bd71b546f04de9851e0e9a6f3c4cf0851378633d863e8fc719a432e461f9b8636cc6e3861f141e36dc509461f930a18846d98dc705423784508897913ba27a427a8761123624645a48887116a15242a583bb068a2f841638197033201143f1861f0d96102c32183f3137537962bd845a9bc336cc6e68de09bc7140c1f683ca9bc3371c6c84ddf87160e245244ddd957223ea6edc66f0ee137662be8ba09baf027417b481d81d228f2052c7dd103a02926eac5791ba719d43b74dd1861215fc3b94dcf87c2001c4474891877612bc28f851d00e210d424588909b9b24fc3f58d769b970a844434dbb9b7603aa6e4c3090ee1370e6e38dc31309371e3c0878313d1370e6e189ea91230f8444488910fb618742094dc39b8625b26e2c2b503c9370e6d987f313e937062dd86ad0f3936fe150875510da23ea6dec3dd0a391fce1c187f311f536ee4168a289b7313d42a54db78ec2246456f8d9091f70d1447d4db58f021dfc4cc4db393ea277c2f689d09b63085c3534daf8c0e36b630480409b57130c26684629b530d2c1d34da7844a33ea6d2c01303e5368e1fa86429b4309e413e81949b3f077c3324d9d844a35143524d9b9a8a1a8a6ccc03f0992365e35588cb044d3656338865c9b2713342184d9187061ec26c7c15b020536064898d809b1b182c26886110076057c38d86550acd362e268871b0c1f00ec309460b8c1e00f43054d898e5e1ccc3514d878efa1de44d34d8582be02da6c1c2af0eb1) (ReplayFast.packedGroup 6 0x204622283bf07f117e640885f89e0f0f1426384289deb23a45c98ef49e0b2bbc2904f03881626a2406ca8d10193c060d181ee9dff1bbc3d74b1f8dbe2c7a77ec3d708713bee26c8029114d3be62cd859301d2038c2de8a3c9def23ec4f04ef588163bce326874f0a913bc633787749aef0ad46bb4eef86a63bb635b878c98632d843578c31155907c612e826703e13bae11c878c9bc337844c24ee98d621caa0e5c61d0396193a5f6c6cb0cd62fb43524e918a7239ee1e0849907f139e64458a471ceb068467c4e4b8b66392647585409bc301cc4fa4d79881610e269ecd3d0c8618fc397867d14420fda564c4ef0a39202610980dd06451f7e0348e8a8807100c76e461f89fe15b429c41eb8c2a281a0ccc5710a7904e628085d30a7901ce150861f0f0201cc4b687df13e60d4477483830332270409c87b1167a1ebc73c8e7503d624c4495893710ce21bc3f88e37063e0ea40a28e4b02d907ae3c08351189e1e342df86ad1c9223ec55a89eb032e378209cc351054224fc49e894510ce2c5443887f11c6e313c18f83a90b7e171c09c8e7a83330e0c1a887810542144c0cc85e9193e20242c58db30ade31f47488401189e24c449b8867112e1fc447d82c7156a0e9c4f5806903d614fc1e683f3087626ba0ccc51307060d443c082a10f621fcc49f893d13d6219c58a82c7156a0d345648069032e06642c58d789dd3187c03987df0fa539d61a882a117aa218c436886f126e0c7c62781450b7e39d20c3c18704293a4615085bb0b1a331418f80691d213b9e43382c699cb15fc46947df92da1e0415083150f9e0e0c1a28ce5110221fc43e886710e22b7c1a68cb5063e0c743d88b3d0f5e06640a282630fbd3b9631f86430d020fda771cb6b189d3b865b582c6993f13fc2808db288131bc42048c9f16e93b7e1f9853e9dbb13dc2a44edb85161adc3924ed991e61af276bc56f1dab19a43ba4ed381ae036409481709da313b42a449098afe242261ec0af0aee30f2767c6a31d9b1e5c2d84a2f8ae628ba765c3831d930d146f44ec788ca18f423084a309821392756cead0b6101ce30f80730f0a1f42762c67d1b9b1b0c31e40739b9a01ca761c6431c37231c3544bed918e18fa1c4c50f056e1d6218bc6670daa18fa039c31713e625b44f88ea30bd201cc4a983891c2236ca1c4c2a10bd227cc3b0891b10e214042e985b301ba1e041c440738bd22fb46d985e917da277c2f985f113e23b0c4f6875f12362d24039834d10e22d143c082a107061ebc57186e51c3627bc4f586d50d4a0d14109831c9d8713fc3ac82b7056a003c212856b016a0bc4760c6651d7f1c3c75ec71100812fb605c89f10a02174c2d885b311d614f42a083cd07821d8448d8921168a22645f689eb07e626bc2c38013087610042b580b31d7730ec0074bed9c0e34541a18bec890f165c243859a9d7314042e98eb78eb216c415b82b51d6b11fc0074eb3802610ea758c8eb0b6d3ab60ad85b69c97200441d4e2583c619926c8c4670d4535de0ee82f491d7048c02b809487130e0c754434f85420d3a18bc78113e627c46c889c112da1e041508ead13be17c42f98e2513d623ac6bb8761062e246c2de858d10e2291c1c48a291c961eba757c66b16ad2ebe0578baf1c1d0c5e27787810ec2246c5758b49110a14741e686cb0c86065c4638cb50d521a9423386e50b320c5c3d74ead93821e042c588eb0ec2246c5a4887107061ebc59e834519e70a84163831f063a01c40a28cf29a6b1b2c3d2434f869e34d2755c495148d3aa61a2831e9d4f1d8403b891b16923822039c2a1069e01ca752c9210f46194a751c7811b2123ae3b088eb1c6d187e30f89849d430d4c3c6822f06390e261c5838914513a7e35d88c29cef022409a4a87892e138a30fc9f512da2a1c150861f06a20c546c389df070639dc431886d10de2b7c49b831f0f6216346274e7787063a7c73b89c105420d4418a8d87196a0d341638915032e066403489eb1af224ac56f87af0f6238a47098db29af3277c1508351062a361c6bc8c4f0d5a12542dd85c50ffe33146d989d10f6213d449f893d102621c418f863f01d219a43f0861b13d939de4ef82a106a20c546c385bf189e24c4495886715be0b1c3d880771cee36ca74fc9df062a361c4f88afd06a20a846278761123624644388adf063e16343d848b9881622e274ec4ff0a7d3a6e09680da9d332e643d84e9788d600a44504a87950e27d274ac141009603b2749c147027a030a744c26104292a1e543858b062a187c6c3896d0706202615083511d1227c456489311256219c4378adf058e0c7c3d787b1167a04440238e79028a2022564c2a106a2313c3c6849515923a3c08a811f063e3a46163886710e53a3e2e588cd8fca2332744cafd06a20a84627878d1d123a3608f8e8b95720b1a744c4950b96233c6bb802895930a84564422d82f608b410a4e87944a1e32742c04509f2152a741c3f30a713a0665a834d033228f273fc4f90096152a73ec3ed0a7139ee150834d058e1f94023883101d935de55c834c950f27d430f83151b0e0e0c6bb8a8705420d4473d87b1127e24f44338b93162a21c41638c4f063e01dc28b814112a6152c71689d09cf70a841a881450bee0c7c4e8887310ce0b1c03b8e779c5a254a543cd7712da162c73b82a106a239e454387ae9cf3)))) (q (q (ReplayFast.packedGroup 6 0x15bc29c4e1d895204cc01844fb89f63872832c2ad1ec9418e442877f0b263c6c3d884b70286011c08882691002202c51488310fc2220c07582a7110d41861b5879e9b77166c2c98143022a36ea82fc7a10f3a0db45a1505d946e0dc43d0505b83b2197a5f7c6b917dd41663d78b3d2006097451450558cbe415432e50578ce21bec5db865f20ab10640f0800ea0a718947a0505180c23612827c75705ea0be40ae80b69ebf11947af8460a09b016c04c504b88a22f12824c2db00b63352823c28d1491408e0d290229dbb0ecc76e50458266049c19e5043894e0fe2820c77f0bda1eb281fc49909013e9e1218fa6a07b092414d503b824a040a81cc2430d5140de1208226a06b049c0824f2b89623caa818c2d905ba0c340e04a3b8bee0e1c3da446d87ba0f5451d43bd9582103423683bc83371854817819b1c9a40c2819c54d0972152a0cdcaad1186066a818ce0b145207b411a8a469c9b0734726864ea05f06840cdc19b147940b60ce82a305912bc603b8af0a05702d417b4ee39dc62ad2814c7111f39409e3e587c29fcf004c7f38e2ea04b1e343a4862ca04723941b08b069e0b055c05b4af187b62bc4782502186ae0694166501f813a0bf280ec0a10bde38ea80dc289034207b280cc345054232f280bc5f30f61405605a82fca02717d45ba501189ea4042782c1a31e0a1d4455743d187a2185c3174b9b813a2e6a808c5ed0a95403e1c38a48a01b1dfc2f687b0a0171f2c3e24f298cee3ca2804c5b1200f134435150058e26180c3e35003827a04fc3d850018e1a19927eac1e504fa3f527ffc7c70e5e1f127fec7f111653fee13d81e49ff31b9c7fbc28f06b634027fac30305b53fce1d3878d1fe32c5443f4fef920e30327f6c2a5110d3fae1328259074d3fa621f8fe7887612bc26d4f7f87b63dfc5214fe58bd221927f1c36905b93f862df877b0f1d3f7e27785bf0a3d37fe1ab8dfe9fbb08c41d34e9d8ae23a727edc6730cbd3f6642081a89faf12e43264c8d991a21fa7eac2750d493f4e111839506813a663bc85bf0bda3a647cc4fd186b60e9a71ac3591c693f3e2fa84070a913f3637285e90f813f2e33b87749f931ec459e85f89f8f1f747964fc586b63c5a7e1c223068122c603b88b117bd3f0635787949e0b068c7824ee19dc21e327dfc4f114512d2e5a584d89f7b22243fa801700ee0f7a7ddc04701d53bb61b08eec9f73135c5244c138ec2304c2a64fb78ba63ed628085409f6717a43e34e0980ee38227d8c3ad02320e9a7d7c48b091a302a7d6cfab0752046c08b8c009f57048408e8c009f531b943da4fa78656089a638c5f518e13e961a5878c9f470d446a64fa180e20b1a7cfc1a506ae0b127cec2230d4931ee3c08c7a8c472c54311878a9bd71bec6f5462395d6221c311851c9f3704f45244f998ef22f5a7cbc1a317fd3e560b0815b06793e4e2f48e3a967f2cfc1d44f919c3e20f40d34f8f8c2e18643ed4f8d841a0844137829a9e0b0f6c55782c90e9e3c127c5c5771f130c443b94f87851e07b27a8c6af1ea13e161478f838ef21b9c6804f8186b61e527bfc74f0a413df61a28f569ef7036c06b8f7982a205c27bbc6c50d453dd632880a11c153dce1ee83d514793dc6407892a9edf1c543e14f6d82aa05c27b5c6bb06ba1e527b4c6cf0d9a00c27b3c30f1ecb024416c4f638a9a324e64986509ec31a1c2324f5f878e13042184f5d881a103c5154f5b86de0dc40184ab18f3e1e741b7837115612e8e3cf879d0c7e04cc5d14f5981f216da7abc4ed00ee22c42904f55877e10c27a9c33b04860d027a8c35b19793d3e0dd863e9e9b0d6c0d18f449e9730345a289029cf3136473c88a49e930d7c0b583ae9e8f1e343c5835f06ba123477d4f4591be219c7a1c62d1e831d441624f3f86062adc17a8055072202da79ec0a30f06266a406c80d0c553cee0dd8f398d9e1b3416b82db1e6f04bc0184f358efa3cce051899a9e63186415188129477067451d4c318392322a472c3610d761e3221ac6190546221a1cfc7790d5e18543738c310f5e10d432688e711d22c54482878d073e1c9221ac6e70ef230c43d788e50f5a18543578435120a240c46f8b15155a18ac3c5878d0922048411b8f309abb0c0c17a44358ef21b9c61887ad097210d43d788e5029618543578723100e228c6ae862b151a24cc3c5848d09b1357625c848b09b130c637386150ef21abc49f893d1282237c4748b15120e2ab43158b6118621e2c3c6823702f212440908803108635d40d344358dce18543bc86af086a1eb449f894111be241c6ae862a886b10d437386150ef21abc48289031202237c58a8adf155a18ac3c5878d0f5e08dc1ec812111ca3cc65238f2c886b1b9c30a87790d5e1c8c39284d7086a18ac46d8a8d15be24cc3d7878b0f1a239479681210466291a472c6e70d5e099412d8b6111ca1c92577c3510b7e0b1c577851e9e5f181c38b87c69e5b12e4795c14b14513ca60ed830704193c9e03582a5058d3c9629e853f02662caa791c01b08c1187e1f7861e9e4317c45ba4f1f8ace13345bf4f1d899e2dfa78dc4ef0b2d3c6602a80949e2f01dc7454c718dda101c6384f1582fe06a2629c19718a5030603b80c09e2701c43f04e73863a39cc3d74f11892a3b664018ed89e1f24ac43a85929e1b217c49b4f0b95e62052784c287074d) (q (ReplayFast.packedGroup 6 0xb12909c41d0cc1484636286a6a41f17542e88030a41b1d5c281850505b606b4007520b812204ac0968f650eae14f2904c2a11445481e1a08125020948161828e00a407093c16e52018c0a010265bc7dd196e291a8ffc1bb1e9e1904253906ca3fb2be480651fb849a47e60998378a3ef094412782dea3eb19d422f845b0afe0072194c36d06d60ca40188a4f08ee16d28bac2f90cc645d432f51f3899647c628385b915a616c48f7c127231535260b08d48a2431b9c8908b60a3db17442db51eb94de27a68f58a130ef627a28f5c7790efe279a8f2c0a323ca266a8f4c6a90d4609e411351e784ee089a8f2c78323c741744ef91e18bae17647ad8d42a0bb41743ce51df82620b628eec3f31d0618f43208d7d09520386127803080df131c1e2848080a7291c3ee806f01c2014a55ec6791579476e05982fca3b306bc6d051d7801602da8eac7190f8d462e0ab918aa3a716e48e8c3350d51473e0cb8252a39b185452151cb84fe09dc35251c982c246e28e3c6670cbd47162df8caea3870f6c21c51c18cd6197a8dfc0f9067d46f610e86a4a377106c2b151b982b216ca8dbc39b198d46d626b83d908713eee2cc8593028a3eea8d9c7090f8146c62009000a35f084c12951ad8392445a8d5c4c90d4546a649888ad1815469e0ae8066a34b12fc54340a7814e003a8d1c23f0531013e02780eaa34331ec5cc8fa4a33f078c32f4185830a08528cecfa523372e64751519988fe10a25c7c40b171d465e7b8878aa32b26740d18962a32716e42d881270205464601585e6a31f2684357899ca31b1e2c3be8f8112f5462e02e8102a3131f148ba87c0a30f18543155185938216fc4ef5183899e1a8a8c0c4bf092e13928bfc3770b7216c409384a50bcd45f60eb82f4a2f704bc1bd517991f62d3c7644f6f87323dba596c607165945de2308463093e0ff28bac15d154545ce10986aa9ea3274c4eb8f5112d1452613e80409df31e0c77c48918e9e22426bdc1e721052bbe2778aee80e70af403945e3856e35ea2efc5df005a178a77cc4ef1df1420e3d38de08fe71e043f94aef85422bba750c77d1d4134f63618d3c80e71e9c039446f88de420a79fc2b31e7d3bbe3be8eee9b3313446cc4f218efa4522532c77f1e4108be1598a64830f08bc0c34e6384ea398a883c4c7220d3e9e0c98fa6a06f062c81b517189921aaa5dccbb900813c1602e8f04a2df0c24672516da03e15328b5c009036a33528b4c3c309fe0fda8b3c2b90eb1459627f8758a2c72bac605516180d60b22583c35b160d457e1e48480a2bb0acc1c982f4960f2c1c3c7515b855602bc18082f8a2b3002404a515785563354858800920f5455646386a49f471df47d151538efa0d4477051518d06451a8a7c76112362c54518514d8122452e18582daa2930d443c651478afa45161888774a2870aec3ac5141878a365a89fc77d146544f60c581c0a27715ec29e513980d20b7a89bc2250d4944d63a4862aa2670d0c6a64ad38a0e2b4a812c35b03463d344988ad7204934be5758b451a5d44c60e982f4a25f2d145a48f4284b70ea41d7825b052144b6004818919a934be697851ca25718640bc862c91ff23fc37c512980d23ed25f4cbe9039d2ed63818bb4a24f1bcc6b98265222d449635c8a48a247002c04a5121984e1ed288fc76b05ed074642281d0a23b15f4778511b846a08ec1d7511984660a4288bc6150c9d44560e38194a2270aac6ae511183120702887c2b31935443635987faa21724fc5c98e3aa213084410781890389441e1e2842aa20b142c3ac509389da424c2a44a978d5a2a5a881c11b07513bd677a893ea203140461f50ff89fe30fa87ec4f50bda2f6a87dc10117a124be1f6892ea1f31ec487bc1470a9543d61af90f38b921e3a878c5c707ae1472877c3090ee943b606e8b3aa08f0a1c82350eb83b64002874c6b7051a1c926e2c2f71b8a0bea455c8ab1815439e31e8643040e1a5a872c6ad0d45438e18190e18cd21dc286fc62307c143763378bb6a1b714343ac50d9a0b20ea286bc35d0d6e353286ac0770599434e05085f70a9539b625e8e6c966722d456f8b3294eb143c53a50d1836a0b725d4c3cd1751433e5b48fdea19b16fc56450cb8b7e310a7d2c77d1f4943261478da4a18f0d741d350c5896212f439150c3832e2ab2860c47f0b6142fe3368a18a17b0a3c1d750bb8a221d6285cc3c30eb142de41a816ca16b0f6c56c50b384723852858c2db00aa33525c0cf1700ee2e02857c235074d42b617e820105ed42ae0b483a8a153040419f50a7902e01ea852c351058d428e0428586a12f1abc84b862aa14323a4326509f8e9a28ca84ec1010b6d426e61387aea13322d45ed5097951a24cc3c5509589da304a849c401176d424645a8adf1f9e1bb43a587ac9cfb140c73e508f88521972846c6ad0e81422e048853ca11318bc3a882c8a10f0f1435150858072212642481cea1071b341f586a3099e0f2a840c68920ff0c1c3b8507d86d20ab419c507b85f23fec17b50798016025a83bc2250d5141b616d82d7025e41b283ac2ad05ae41ce1b28367006141c6157906f85b60b5c31f8641025e129c836c251006123fe3f388fe9dff096c77f506b8f161e3c35a83550ff53dd655988b51de615242a786f10e9e13dc27c8f749de72acc45a8ef2a0d3189435e506789fe) (ReplayFast.packedGroup 6 0x29d40075353a0e60b728e8d35326164d449ad91cb267e36a48e883e5001d47462808e7b23a216da9add35326a24d665e8833317114d4e9a8837726a64d5e94d86a2a6ab1a1c33a871aa6a747442da5351a39636a49a5934f82c23664020534d82c201029a5d1cb1b5243046b2d34b001e143c6b28040a69705649a4c00f0a1e16ca9a0d33726820fda9a3ca3500814d1628085b10b6639ec98e934388a214f298cc9fb1422283c98c8a02a68300bc8f4533f8082132484ec50f213930de1588c36a67b1d7c99c533b89d2134a99cc9a3142235ec4ba5331a662269299bc49907820fda99aca13140a283c5718a0aa667267c37389a0a66335ec4bb532f93462634150831ea65b265c03989809d530a84754532b95f24c3a753c2a11d4d4ca63e887430d1d46568ca897aa64f0c1c3b95325877e10a2991c05d016d4c8618582d8a63f180c53785b0a63b015c97e531b944a3e9298cc39f14114c5e016802f06f14bb61ad89869b534bb46d4930b2396010298ac55708514c2e0b0815917a136a6976800d1b524c2c31c9313262a010407f81610b6a11dc11283f70d4a19ac33e871aa62b0ae413d821f03294c4e1ca9303872e01026d4d2ed26064c2c33586850d0219f48db837d0faa1e744fa9311261e24fc4a287eb0fe21d9450489751346283c1478da8a623361c3c089a4a61f389c3d7530d8dce27b2985d2ed06ee4c14984c041260f09fc3515303801a0fec1fb8639005a1264981930582c205642da5303801201045aa810304ee16dc3ab8194a5db4bb4280847d0d464a6c2d852ffa5fe4c066f089a4a5ff37844d3899d133e0e7c4d052fd8246040a803c4c9200d2fc64ee8a0717e226ea5c1c2a117054bb623e92ec81b3035c06c812901354be64e384ed13ad4bb6976803d007e4be41ce52fb932e13b44ca52f9a5da00f400680090c064bdc081802d07ee1114227871309a54bde30185b4a5eb1d7450152f385321f443a1524f861a493a978c30d05ad4bbe500840b13694bb623e9076a5d71f543ce52e986da00c2973c49f07ed3a0e91b8e82a5cb123474752e3806211dc6cd52e1855a1a943638d45237f41cc8df52df82ba055c1a052dd940a16fc4f152db81b635bc0104ac7958e445a860c50d21814b661b786dd0f3d3f8e1568fe28fbf1f7c2a04e3f8ba638fa96bc7430e7a09b411f867f05314b56605851d09de273a969cafd14654b46154880ea59f1c345ab52cd8cda06bc55252cba46e15c484552c98ae24b1c048853d094a336c7ad81b705bd21e643c838ca58f024474e481d8cda197a071c0e31039041e0928106a5871f2c36d52a981520c4a953c02911ea1b0294cc0ad062549de93b928d8c12181c66387bd0f7201043048607251a078c94c82b5254d4a660f182fd255215846cf528d856e01040f191da998f49dc30386090e1a331c3e15277a51a49dc961528da5324a341cc839b1ca14a3694c82b70f8e196c8ed5277a51a1f1c8ea927919ea4aac93b800ea51b0e641cd87bb251a394400792b1258b0bcc33252c396b646dc3e252c1856a003a813c70b204d46ee2b691baa57f218412d52bd83ae0bf295dc39b00814ae629f8d7d01294ade6d792b583ae0bea959c67908322862956c30525594ac6020842124ed4abe1cd80b105f9484e38b9212a55b0e6c05682fa9fb71c0c7ed4ee180ee3b82955c425001d49e605a9278a55340548ed9279254f4a74007501587364052952c42725470e3c1c88040a54319b4331529f8e0a1c1e3838040a53b1094332529b89a2058454d4e6782d6399a94cc0b30a1615aa94bc7450e7a092c14c529590821ffa949c47f23d14a4615582ff19ed4a3e1478d00a51b078402087171ac54a2e0f18e510ad54a263eb87c4a50f083c106824705354a1638987c6a507335404b92818056070293fc1e3177149f60da82daa4f7078c1cc82f4a4f31c5c38c8040a4ef36bc284856aa4eb0ac4157800e9dfb3ebc77e5273999a1f0c3848040a4e3076c17c526f8b7e1662936c73b0e66094a7e8cfd10b6549ae2808bd11fa316c407c8a509d570d6c3bc8881126224fc7e883a91aea2f5c11a905902363aaa934c6ab1196398a933c50f001d2e7e5ce8b9f0afe1a4a5a7c3a7169e0b12932c309060e007263ec56f18f935061b58d40a4c71a342bc9261860e1dd292fc2ff055641b292ed04f03a6003a36dcbcf0db6496292dc5790d0e32c292cc79f0f3a176c7ad5257835e190292ac6cd0cd21f8c32f806f031e1aaa929c6690c79494624c86a8a49f06b416b524d8f421e7436dc6db1eb5379e32f8de70cc5492e0da8642a493007422e422184420102923c60d0f8d491655c8be0a4831c643e14da383c2074c34b452d8a5a0dbc1b88da28a5b1d5c16e92410a5a2c7c3d25243867e056408252418eae024c16e523f8c860fd4295923d94d21e9291dc7a10f3a0db458f4da380622c7c6d152338f9648cc5e7836b19b548e61a0815705f948de27f89d0a46b089400752338f96417a918c225032948be3d78b3d0de942be11d90ae9fbb08dc7ee522d820a00c40ac836b04320ce2915ca370f4948a65708c7aa44f1f0c3e28279244b134402052238dfe48863808040a43f1a8c35482790dfe010290ec0852275486e19f8339206b056481a521989da288a90bc2c5059218bc08e84930ffd48560d28aad0476))) (q (ReplayFast.packedGroup 6 0x4f5c8f68699268a114422293d927b6184a0f5d395053a0f340f585010a1e2efc1fe83fb06ee00b401786a30d52113c8f4818f18b200f48c7871b0c0a4a228c7c5070eae1c3433c933d275a44d69df85b498b3040c11084d10b69113e35182790d5107ae9ca83cd27c247b43478451088a44d422793f318b200f401d871b231e003c98c89f30bd24e5c29e808b03d5463e1f785e9079a38f49cb8031263227cc29e809303d71d7448d8919168a2c5456f81eb1d4625ec8c78d7498b34e549f091ed226a113c62c8d8b1ac2184a62cd39527c247b43479135089e4c648f685fd0082114422293f307de0f3462c853d241e167c10b86a898b317f402093f50bd2085c35286e50ebe246c5a293f903d727fc0f58c58a7f34c445a353f58062022475d53f3977e0ff41bb802d005e16dc756918b1b1e00242b38d8b0c26489e353803f044d113e9f091ed272a1a3c22291350c0a113c6ac829d244e4fcc9fa920ea7e74e549f091ed0d1e114489a8445089e356414e922707de18149f953f78e2a36c29f9c53d27e600c49fad3e700814fce04480410e2a4fae9e3800ea44f18141bb80410e2a1a9c3eb9226a7c7276c4e5898f1652257289ad39527c247b49f193190d1e45fc1f78451079a4ed42dd8537241e44d493a93eaa26b4c6489a89f2a7e306ac0ca53ef934a31ec50953b58b6211f429e9345276a4fb601d871aa26b1d7448d8b45162a44d29f5c1b705ba0d0c3af891b162a27cc9f4c7950f1e1df48c75135a7d224a44ce86af226a24729f4c9a1189e262a9f3c715042e1a929f2c0fd001d4f8e9ca829d251147b633c8d5b27ae39ec1fc93a50d4647b4388815b00814f869ca829d079a1a64348844527ae4f849edd3db1a354f8699e93df9b064f7640d800ea7b7356c60a86050f724004352827500814cf699e93011bc2246c8c7899d232a2d1431953d99ab6158c30080411d7e1a9433282171cc54f5e6ad8bbf07fa0ddc01786a91d5a08848f453d58082075c17a82fd060a4c8a9e9c71903b219929e7c1b705ad4ef67908984a7330b6410382dca72b4e5491293cf277a4e64016849927a316dc7568c9d0eb14f3e2808b8d06ee36229ded3b9272a48945fb8b8d0f4a1cbc9de83ef279b3d6c9b35395879a4d443ab85010a1e0ff41fd8377005e19c434586a30d5247a437e818b272a4dde016931726ed4f2e4d38a131322361c9e4c35106454f1e11086a4a78b086c35453c381e603f49e0d3b300614efe0ab80fd05fa063c00752a985fa0bd4954800ea77b0ddc35153959bc2268c4ce9195272a267a9ddc5b1275616da9dcce7b0d2a1bec35153b7853a3ffa9dac5b3142a015c9d9ce3d001d4ec698e82dca75f0ddc02086a70b6e09d48c582fca75b1d5c17e82f5060241429d5c15b26391ede61387b6a75317f430085e3008235dc00753a7870626729d2ce7b07f212942d853a3870626929d0c1a3131d48962e98bbe9cab395463e504b8cf61a1c1fc429da096489414e539f84ee09c4129539d8b72049c2f352258782143435491cb14420cd42dc816124494e6e10e86a898b327fc5068c5914254e6633f868b07f10a76825910105394e5630a8ad8a71701046acc6030e2635629c3c21d26a71bf43524da98bfe355a53bc2ad26a50a766d4904b177e2f14335867d053a29da9c2d1cb043a4d8635286a908fa1c6a53bca770a1e168c8e9d077001d29de8e5939714ee11f48e94a77a39629da9a7c15d008134de3ea8ab08653293c1b58e64853b36a45df8bc50cfa1a1431c904b094a0e5414e87bf06524d3c2d1907714dd0ca652783291a6d4d3e1cb83950bce03e49c751d18bfe4e12825cda9094a474431c91cb269e4e54825534f801a4d3c985504ba716474431c8da9094a0f3482593610a0216749c38bc4a6c336a49c591cb27324d840b0891309a2395430953999b52412c9c591d1239616ec1e68bc5088a19ac342867d272e355c6109338a72f167c35184d10e35412e298904aa6c34e2c8e88da9272e14dc9b053978c7212941e68bc520964e1e22286850cfa16ec6ab933905564dd43ea9386a71736a43df938aa72b4d9477253939fe21e3a3dfc59f0f7e1a8a9c8c9a3189e26329c5cda926164e2a9c7cb2300814e362808c20a6171434985538ba39636a49a885a30d464e2638992baa70f47842f3537b8eb2360c9bd530b801611fc9855385978a412c2228d56a70737844d35381939613b44ed537f8bce4df693a9374a6f70ac40075379932a2734039897ea6ef0b7416b8301012d4dd6098813305b94dce17f8bf4a6e309fc3e04d79935e35e44f6536f993a16e299cd3391bc24bee4ca92fb18ed4dae63b89c0a60f0c045fa51d19b5247442cf930726d54db63be9096a6d705841ce8603236d4d869b09369a3960e729b3cde113354d8661d815d02b2003c15b8066a3a336a48e8936107ca4d962809350a6c7360c007536186ee2efc005850d26154d7e428899ca3a312941ff8e7b07f214042ea85b9001647429aec7d316a14d660ed8664a6af1d7448d8b150f1e27ca985d30b0b714d4672d8758a6971d744e48c0b13b14c2e09391d182b2040a6d4cda926a247448e5934b07da4c2c9ac933f001d29de38d8a770d49494669a836b06da0c9c9288030a69747448e593511b524d2c0b0933f26ae0f9c0075357a6964cdc9ab535ba182) (q (ReplayFast.packedGroup 6 0x50fe0af8066a87b181415d81011fa64cfaa1dc1d305ea081c0ca543981fe0d029dac671276950de1b587a4a7a34f4461f81eaa86b1334268866483f307e414053a1a74225daa19c02f280f00b491353d18a1e003c0f5829d277341dc3ab85af18b54ed633993b8a44f1bf497152258d46113c38d4c478b6a2efe19786a883d70a740f5939528162efc912879d0f4a1d9c3b487cf188e33641fe83f90a0204e43468675277604bc9da84c900624ea46c586131c7a396c0af907a988f07ac5df940b244a1e743b387a51eb612646238501277604e2623cbbf281648940f587a506e23d6c24c836f272a311c1fd4bbfa81607ac5df92270cea39ec9e883f8a6ab501c05b522783d62efc280940b272a489c343904b1cf600b401784a526fe15bc2d885b71d5a363c3098009007e1bfca19460f807e183a913c1eb177e502c9ca93551cf60fe4016802f094a14049bf856f0b6216dc7568d8b1b1e184c0049226a867089c353537f8a024eec29e535583d61a349ca940b25fe4e540f5845126b931660f182f4977f502c9ca81eb07f61a1c3468675177e4bfa623c6750d0e113c62386a323d21aa42879355007a31625dfc1eb28160fec3468bbf06ee4dfc1fe540ba6ca502a623c44f2012311aa05c1eb0d0219a433d9395178a502a9cac1eb28664e5433486751cf60fe41fd93d1805a129428093d0a86707ac3e48cbf0f3a1e7c2528bbf149e0934772543183463b8aa12c9f712e223ec4c45395a6ca07ac9ca8bbf07fa0fec1bb86870d1a266c9bf9424a85f259c4bf86af20315096a1289ee95cf18540d18ae711f550964f989eb12da249c4c2537f805a111401787590a1e4dfc0e0818b0d514e564cd81eb0c723b94016829d0d061a045e29337088a1d64287937f0136141c24f89c1272a1d9c3b6800f0f8a35dc53e5395804210b499b8bc5079a27cc4e8898506960a847ab89531ab24e54184940701ad4dfe0169317193b0b7416b830f012d11163ab85b71d5a32720f5c44503d6293c9a8850f0b4647469e2800e83d727c48e881eb26fe11143358bc50cda16ec9c69424a6ff474422281eb0c724dfc33e867f178a14dca1789f0a337466c428542f8b7650942dd927505ba0d0c3af891b162a27cca16cd870f1d4dfe8e8844526fe280c5088a090dce283c4d185bb285150ae4d1942990a22e6463d537fa3a211142dd81eb0c724dfc5e286970a6e4dcc3ae891b12322c5456f9423134a284c5028a0b284f1b9c63d537f8c720fcc34285bb26fe50963af891b162a4c04a11cd870f1e0d2c4d38f9912f54dfe252937ea843321c97d51d1888a07ac9b291d0a83b1e3c1a58bd712f54df61a5835b12f5474625285bb0c720f342f391d1283a283c4e489d9181622b4498937d272150762dd92fb0eba4efc48d8b15189e4df44c251a9a35221429e6c0ad00814efe4e588ab13b537be6f78c7aa683004c0b64445a79a07ac22293410f3a50749df53cd83d611149a0879d279a19fc3ea48499716194c01c861d1091507e3728c7aa79b1e743d2941d0d2e362424c93cca83b19f43ea541b8706264aa0cc11b075d38be266842a959f2b3c71754178a1e44d2a0ac9a100e6262a02ec05d001d2c262838b08a8270e0c4cf540782be055c2da4e5f9cbe27329a0d3652681501696b86a4a6ef31ec4cd4ea59422281c4dd89dd0eba102c752534183d6501433f867d088a18e499b83f726821aa4004819326ee4d9a804c47d20115016a039405277f0a749b28d5b266e4d049ca86a9056a33d49df815f0b6950461728758a81f0aac17f82d6a80b11140f5866b280950361a78e8ea8174cdc1fb93410d461aa4227802d0012316401e871aa81316cc03385e9013a1eb42a589dca80f1114a02c9f113ea4c443b2891915be4c3ca01c3831335500618e814301d911162229350a7c31d247544da193da2e2c4d74445888a368289ac04127c2003a6d0c1eb0c720a748028da10d4616a43e34da19b420102222c1eb088a1404287875717ee0a74302800f0f8e44d428385010f4a0d0c14e83cd0d0a0fc47ad93fb0d5216bc4f88765124a1fc49ff80ad02c6059485ec96d217a27ba9ffc76512362bac9dbc9c113a226145948952888b0a742228605276e4a22744c3231d120c7a89ad337226a1aa29fec74917154fee350821b0b6a03cc01853c98efa4f229dbc605276d4fd602080f727e74f9c0184445888a0a743eb87c50f861c5453e44458dfa11142808a351cb34f1c72c8758888b0a74222900500821c549e38a6ea7c31d5c9edc1dd05f936863ab8da114dd4f5e07b800e888b07ac51a84450fae4f5a9ecc07716014f5e51a829d0f861c540205395a66e463e2278040888b19f437e93c7268107ae9ca81eb244a1e743ea918f03d6111428083770d5248943ab829d0c0a44d29d7d295034d47b6580811f18ed25be392828f12dd463e222850107fa00bc01683770a1e07ac91286a30d5231648f44a1f8082367c007444583d648949ca879d0faa07ac91284451d5a0ddc73d8451027211dc3d284551eb620449ca829d0c0a4f6c2d98691029e055c50f88ea888b07ac9129395053a463c3478451088a47b43d283ef02721e749a28f5b025e1f541b987b9267b090c52e531980aa003a8f6d22507fa0ddc01685b10b6e32749f9860300821c549d7518f83d648949ca829d1ab6) (ReplayFast.packedGroup 6 0x93419e40d38136167414e8d1b0136034c33a93d1094a3bd428086691cf616742dc814f07f21d6414f80dd0ba619bc2dd8a2114821b9410989ef13e6361ca2d9457127a2c543c586af26bd053e04d80d327a2129477a85010cd219d473d859d1501034e04d859d053a346c06940d58a1a010407f85b881a7026c9e880d30ba612940a783ff0cf219c406a81eb077e1764286859d078216e48c5800b02062c2499c414fa7a2034c2e9809b01aa07ac1df85d90a1a16741e085b92316002c0818b090b760f34333866d1a6d03569e880d30ba6293c7e093d101a6293c2e9809b0cd63c32069c09b0b3a4f442dd829d01a603540f5850d14424ed4372917f07ca1a64948942281ab4f4414e80d5241e053c1e093f6829f03549e8939b241d035694480d3a7a20a74a28809b0cd616749e884a50b760f3499b83f7001614341df85b9024e1e1c8c581031612463a04dc59d053a4bec04d8a5b26d5026e06a8d3d06ee4f4425283fd0a1a167497d85b9149e176400583ff08aa114440883cd26d636a49cd918b0206053c9ca86911482090c1208759053e503c04d80d327fe27244c689d912b63df44d15395a7de0ff29b5c0d51a7a0ddc9e884a507fa14342ce92fb0b721764005936b020600f491280d51a7a0ddc9e884a507fa4bec5278a410486514a9b5c0d51a7a0ddc9e892fb2736293a944d3d1094a4a2297dd3d1094a035469e928987fa14342ce917e9f830ddc9cd4d8b86b6263269ec59d053a34f47e08a5b1b153f067e0940b0782143406a859d27a212949ce504ba87e07926c5d3d1094a167406a8fc1281614341e08d3d1b16002c2dc812728b134f67e0940b077e0f0428680d50b3a4f442dd83cd0b72037469e91f10eb20a7c5208213184227c497d875d123621c44c2834506461d2c9b54d3d9f82502c00593d1209617641e0850d0b3a16e4081803d244a03549e8904b1f82502c31c8a4f1a7a29048d4c2430f3d412e7e0940b077e0f0406a859d27a216ec82591f1079a463e9df94211392268c8d489d8a0973f04a0583c10a1a16742dc93d101aa0efc2dd83cd14421b9482593bf284250ac508504b824e462c2b545a58eae16947a94fc18b3a4f44252829d1f8200c407c813306761d5c15c82bb1d6a16e27e0d3d1053a3f041f3934a9f830354786d33727351e1e9cd803081ab16749e885bb053a0f3428085310baa14dc90785d32512412c3e28fff0f8e1da43729455231e4e5400583c107ca16e43ac869301ba462c081829f029e0354520801f0426090c11f824105be082c0e489f328ba1e1c5008989133e0d6c7868fc08f0f185488b88e7168a2c5431593e90f0e5072a2ec987133a4d7c786cf0d27912a0654085b8a09716749e8904b0baa14048c781eb00160f042dc9459820600f4912518fa7a20a74907918f043a2902825d2890cf61a1c73d93d1094a1a2482585d3241e14c42dd8a21273636243728b5128b1515e9bb9456a8b7361ca16892b15be21bc9bb8323134d516698093831b0e50745cc9376a89b276c4dc8b8b14094fbe37e8a20a5134fbc9e8859d053a51342e99288a89b0a749f7859d1ffd4d2e9a5939aa7df4f442e9920f0b7651341e08a2127361b944f8875f1236246458a8adf27de4ddc6c3878f28af0d2c4d3542393e21d7448d8919162a2b7ca1193eea89b4f4414e944ca7ef08749fb5455a7a20a74a28c3ed289b07ac8c7d18f27ef483c354934b8b4e51328c7c21d241d3bd6334867507fd39564e889851eae254a6c5c67b0d0e0ffa2ced34b27a2167c77a8d8b0bfe17f42ce8675244916762ce8d8b0bfa17fc9a58ef527a2167c25283ff0cd248922ced3d12696362c2cf84a50b3a204472a45a192e6282c4fc89a12862262a2ced3d1241e16842ce829d0eb20fb40f5945114c5362e9e88d8b0c0a180c2cf918ea72f483c30286030b3e4fdc0204d8b9dea4d2c9e884a528aa174c3078d8b272d515677a934b27a212946c5860f28aa4e5e1ff8675272d51569e8920f28aa17a42dd8a41043a513c4fa5455a7a2168414e94549b173bd49a593d10b3e19a46c586a2a8ab07aca26d45114c63d4a77ad34b27a2167c252829d0cf61a1c40883ff289a3bd472ac601089e3952a26c7cd28993bd69e8934b0cf6129434383ff241e1a24825866f0b3a17a45108a410dca08746108ef4a89f27cca25d19b13353bd69c18de126ee264c4cb8ef5133d50fe13a944aa7f33d34498534ba87e00349e8859f094a0f345108a41200e113c372944f008218149fc934b23d200ac12185e728a64894a2a83ff0cf24ce62dd83cd1a6f34dc99c54558faa2b0aa29cd890f3d4d2e30285e90b76087452789f5277e1de43d6893f115a1fac9a553bfa77e283a9fcd43f27a2167c22790070082181451086e5148217a42dd920f0ba6087462882ab28a6283c9fc8a12a8a7361ca11893112561fac56f875d0f5a2842a28c2b904320d02a1fd3d1053a07aca1f8a630b3a1d62a27c5fd0c020102a26c6030c0a1f0c9d8c70b008140ee81d93b0a7a34f441e09008a7a74f4c34c544b84de094aa24c1d70501511e2768bdaa01314347569009231d51163e68ccc95032a04354543fa0ee16b462d4d178572345a5dfcbbf0b5a316c5318341043a088c018812f001e50fc99f5443a44a16b4531833aa88304bc0334bbf977e16da62dc2b918b5))))) (q (q (q (ReplayFast.packedGroup 6 0x12aa144c289218d3cee1b190f29e5b0f34617809a9e57090489e4f13a1ea403a752c5f71452291c477c5c91f561e3a2a3c3dd0d7218aa208c4b90a8e0ee420846bf83461d7c48d8b450c5e0f547cb849312421e8c3f68e4d124a1fc448c8adf16923a9437888ef070e42bc78986bf0e9a23cc71a880291df201c47786bf00464854152819a9e2742bc35f88ef11e6201c401900306b20ea2752c1a30ebe246c5a2862f07aa24843d187ed1c9a2d247cb81cb1d4a1d346ff92171e260b22752c75f12421e8c0e5864d0c9e246456f891b168e1ebc25c814b1e5a382c2788fec97370d64166488b8ebe246456f89210f462d1c3268d731e5a0ecc44583de94b702cc20b800e90ab022c7da479594b62e6a194c7a90f2a1b2c321832910a92e6e0de8a4f1a6921563658855049a293c9754a5b849a1b2c0da8f5b08ee47a2508ca4f0f4921563ea8e6486531e543d486d50652215432181bd036a293c8f48d3508ee3d6a42ac7950f521b5432190a90f3a39941268a4e8f2b1ea442a8f3b245221543428a130f2a269c3be8a5b141a284450387a913220a84795875d1236248448c8b1510e21e8c7778f21189e1ab435a90e7177e396c5cd86e50dd61ba435282132796136c0a1811514912e6e45a89bb140e27747528b9b1a053cae3ca8a5b245228444c88a1315fa141c4d387a91e421ab45df935090ab48a45098795134e1df452d8a0d1422281c4bc938310aa1b9437586e91e560c043af895f123624941a5828f162a1fc43c68f49074e435c35a838114913cae65089dd05561ea479c8bbf0c864bec35286a3037a06d481b91e708ee00ec537936105f600c4991809d26323e143b082d9139a246409988b51f2616ca42acca113ba25e44d3877d141a281c2c5939d06021d7c4af891b12422464492834b051e4a3c48387a3116a1fc47a483a70e521ad40e58b1506fe0e0477788510ff6291c74788071c3e3cac42a539d99420aac3d48f39177e190c0de81b523d2003c23b850f00623e1404380f71cbe0b643ae813312322b7c45a9408a6d717242e387faa4531ea49b592291e770aac79d5229a452280c52d8a090dce1e544d18a0f0f52263463d8a9712794e562dc81271ed14dae3ca92291346283c52d8a0912ea4dac4a287f1069633829b5d22914b61e544d18a03284e2822947c34b251d4cfe2bd8a169e770bfc0dd8f3b0c8548a699f879514b648a43ae5361977e190c97d81b505f64d2e054800ea4534c4448c8adf24523a8c3d5930ea67f1e544cd4f398c6e3ce299cc08d05bd4cae30d864c942f140450b52fb9faa27640ee9360a5eb15ac2258564a267049c2dc4a9796922c547908a9715693f0648d8b150fd60d447908a958d5a2a52724d289241e392252dc7a914b61b0c32181b51f7329bc6104f9b94de32040074f858a02024c7e04f838eb2231c0c682b71ce72904007443d8fce229c21e4d8b823e3c4254ac873127e39ca52dc7950cfe4d9a4ecc18f1fa9136e1a882a1063910f621d843d0916136a4dbc16b14911ea631a809a8f2b0ca4356863725f61b347b486cf021a03e49b582b30f521a144db934d06861e545018a091422283c7c289748f2b1d9448d8921124a2c545a489070fe227645038a1312f2264450687950f1a32b41478de9091a1d3439283af1bfe09a43748f9a93b32484483891b162a34a4502897714160a3c3738724936f16ec4db876525ea28245088a0f12ea362c7c249b792362c5499c934a8f53443c159936b021a1ab499f87a9140628245088a0f136e26344ec8d8b0dce1de46ba8f83126624ac1468287120e2b7c3918a3b20263ee23d4d36b01f21ab43d48a07142626ec4c889dd06b61d7c6a6892112321d2c3d188b5152a17a45ed47a9a26628144dc8a0b13b61b9c3ae840b1232296c77985e90f524caa899c0f90d5a1de4899934ca65703e42da869b0d3e33ec1be932aa67f4cfc4f8536b81f20ab48399375269b0cfc34f909d0b6e1d5c2869235067d2fc67e885b50eae1a7c19f4a958e923f442da87570a0e47ac34f8a9517e14cfe3af891b162a16ec99f934b94263e044c8533f8ebe4ce648d8b15195e27ca97dc6c306514a269078bd0a3a74cfc53a51918c0646ca8c7c9b90816276a540c33308f216e2194c0d31502190c69e832921522efc8c58a4f1a6a0db40188477213a474a8c5c24d270a4d2c69a50a98cfe1cbc8aa432986521e72803c2bb215134f65bd81bd149d2efe286918a950334f45409007177e472c9a64bbfa00e489423f85ad0b52167c23b8c5b177e510a540cd3d1502143428791d308fa16bc537822518b61a948e5871a9503034c69e864323162a048e9918f08ee11f411281b30d4a3f44018871b23964112540c2bb02023c3453a85b9270a472c23b847d00622a04020518f81a6003c8c5c47f07961a8c26792249f83483c2a04f7d882e0f2a239c50d0b6616c407c847300613c360808a751ea60cec2dc920f0266126c2f3414f918e053c0df4d3d8cfe034c69e8f0c950305745404f0d88a21e1c020864301fe231c5208f0d037e0e4462d4f0d849a06cc531833e9a7b190c0da8d37855a2c265378758950304c40334a5b92322b7c49087a30f5e35cc3a4944c8f0f1c047ce459da20e15aa228c47d0dfe1a8a1fec5390a8202442c34377805e464214ec6430a1a07ae0da800e829f) (ReplayFast.packedGroup 6 0x387c63b41ab8e024f1a07ec32913d627cc2f48bf101fa034c148868b15b62f4412981ab00ae3ed20d5d0c1052e003c1ba81aa84a714042d88297005e4bcc0db83fd0dca1a847da92c70eba094c169801f1242246410587a315be10fa56dcbf101fa4c4414885bb15b64ffe3ae891b162a4ca64cd8c4f13092b6e2dd81b70eba246c58a8c1f186e16ec28082970056034c9ff847f0796366c20086e515b64c8a07ecbf10bd21d7448c8adf06ee43041488297005e0ca4345941f0a1e16cc2d880fd08fa488c994541f9336003ca0f8e3ca7ff307c00781ab8356086c129443f839235cc88b9412802b005421f53f188fe232a991c851133d499e42889929e1b0ac49914bf18bd20ca4148868b1e1a1ab43648d451b6e03e43ae891b168a2c545f8926713f92fc63568caf1a5216ec1a18bf0a4cf28144dc91cd13953c361948f0d13d546b623b90769e1b17a4148868b235a14046db94091e1a28144c487790eba246c58a8bd70b762f442d880ff08fa4ffa786c5e91b6e0874a1185e91b6e0a5c0178501287e003c08082bb1e1a16e423e87d109c61d0c1c89222a35b0a442f4875d12421e8c8d6891915be50fc9338a751fa227cc91a87570d4a1aa437285af1ae60df41a052678bd250fc9f882250446499ca2685e708ee16e4a28c101001d513609880f90b7211f400791a785763c348d38040a7e317a4a1f944d27e2179aa26c0f902660cfca21d0070572003aa1fc47f08a21e1c06a532989c64ca2a15d1bf27e311dc35451bf855a46fc01851ad86ee430453a89ed043a003c15c8e3d27e21b948d6542383560ae471e81950dca072456354218b464e6aa05c253200e06ac007540986ca0a5c10e81b704a54d36156907326994ffe3c38040a7ef141c08082bb1e1a2c941a0860127a3088c02053b58572369a9a1c2bb1e1949ae3bc89311d563c4e1c28f12a1f71bc4207864c85230a444f84f7d9d3e289422b4185968a21c474f8803148e216451481450642061418f429186520a444f54db7a41e49aa208c47f1ef90a46194869505224bf420885d30d8a034c3d2939d1f6a04bc018836b26cd1046194869505224bf420890fb0d5a1b246a291291b6e25c45029025131144a690785011f0a024c9a150fb88220ca434a829125fa034c9da8971140a1de49e88de11312267c0d1875f168e246c3728b4921f60d6c89482cca7a328143bc875f12322b7c3d8837d2766504a9dac29108220ca434a92fd1b6f25b47998db70eca2d1c48d89190de21bcc56f87b1070e28a44f98b49162a2d148738e9f148e0d7c4c2878f0346047c1664db79e661d7448c8adf0f620df49d98db713354ece156907327691046194869505224bf420889eca5fb1b1c23b84e107de17442554411852217a420886c9241e4a2450a8ad70c2a3cb47da4411882246f63bc89f2882325b457c875d01a60a4420891bd0f564dda8dec7eb0f5e1b948de8de126023aac4bd51bd8bd24bcc2dd91bca5e72f4486088551f6a4f0c97e51bd923627cc445cb150d7f21444cd441192421e8c9b0861512362d1448c83290d2a0a4428984330d7e0df43d5814b0c9a12e440588930822203c14f93b520e627cc873888b15a2068c4c246bf852217a43d786e50d7e43ee8de920e8d7f430487d93b324d50a464f6829106521a5497986bf13d54efe6f0899c8d7f25b436280d31e661afa752c4af0c991afe75286bf0ebe36dc48c899515be1ec41be93be8d7f1d7c48c8adf0d7d3a96362847709c2175c25546bf8f62185436287850e3a1afc75253cb88ee138425553bf85664ba69da8d4125d14e767ad87a4a5e70ca44f5829125e625dc4b387790ebe2d1c48d89190de21bcc58a8adf08ae11243d8532380ae0b72979c29106521a544e08f330fa21d7c38e8b4726461b9401786c708ee1384979874304da1a9a991c61512362d1448c8adf0f624e7474f9322a76b0cec19c80f922054e7649087a326c2185448d891915be2dd43d8844926474c8c35f898e88932c548738f12852342a414889ed12da1d7c22489c0a4530df41c189950566350480744498d8a1c74224891b168a230c30a89250fe21e1435f90af1d4b3a944c244498d8a1c74799861512362d143c286bf130a11241ee862b1942125445589d09e671e0479944499d4a246456f8b3d08913a961be838313360ab45bd8d41149d112649087a326c2246c49287f115d6328491489d0852327b4854844912ee259c38e858b0ebe246456f89210f46449c49287f11236439c58a877921ea115c8638803148e2cf44308a29052204fc1d644578d760d7469444498eba42a419486950fa227cc48d8b451d3e439c3bc89210f464d8448c8adf162a2bac2f4858b1382431c9ce8b3d0892115c7528d5713a14e7648d8b451d3e439c3bc89210f464d8449287f112322b7c58a8aeb0bd2162c87a8a47218e35cc59e86e514523a9409f89d1075a0ea4283828306961d0c4cd86ad0d9232bc2dd8fd0a6c307343799116a6470df49d182ad20e60ce468b833b043a070450a82dca45317dc7d68a48a42f12543155103843a00c2879c9250fe2246c58a835f22061e3a873cb15168a1ae48c38491195d431e30a891b168a151c48c8adf12421e8c8938b1515d61eac0a5864d09721de475285f8a1530ca44f5500f949e3f427f6c6f31f570e143d74f9388ee)) (q (ReplayFast.packedGroup 6 0x18a4290409b813627d2194c07108d906069dd8fb481370604194809b283e27dc4fc86e713f61f543ae891915be31ec4ce946117d24baa0c0d0d91406026ca1f941f06521a440f38180a8bb1854a2e5461946e1764a2fca6d0f415176556846d0c55436686c89ec919f1d7c48d8aeb168a2ffc31581a5119d516e475853ca1b30ca404d868f0866507ca1f90d90d5a28dc086898528b6026c4f7545b8eba1b9c48d8921168a241c3d18aad230e1c8c5b381a50916516a467c3dd08da00a446784f2a8b712bc77d545797be254a997d18109ca13143514dcb843a401a5f4c5d714d21e7a1dcc7811b95097e2bd853883032824a2b83430faa0604536945a83031b9c30a898d13461e041c182a118f624fc49e88e9102621c45b08b6707724cbc18e80510302097c5f4545b94d251662eb879ca8af026ca0f87d528ae28dc2ec87a0a8af1e7ca0f513b8a0244ea86cc09b0faa43643ce941ea8ab18545ff50d9a87e507c04d85d3149e51541a1836b0ebe246456f9377261a28044c589c7134218543ae878107060a8448d8919124a05e44438adf0fe2067427890d91429515604d941f0faa17646a154538a0e49726a9c0f91aa646faa1fd41f013650fa100d0c1005a4e741b882d705ba08040438123001e16d434f8194a89b1e94990808d146d50fe3ea91e1a3c24172a15c8cb1b6d507ea0f89f4a84f47dc9075423858618baa10c029119f233c2e6525d8a1a143c92e541f865227ac04d89ed13e6502e1cf89eea81338d452453999416509c4d2534d825204ac16c4d119a2249d2979c9c7073e272a968c743150e1a9a28ac57b21150ef630a8887054e0aa45a285470b921fec44d8515077a1f6a95fce1f25a21f6a949c40116c546b636391aca45307040c5942a8a2b0f5428a888705520a9c3ed409b813627d28d4cd4503553efe15c833e9c4309b43a14db184ee0cea604c2a1101d1fde2d88c090b690cae2e98b8c852335143808db082f32d145a48e21110d00563fb8014813727c40bc809b06560a42350ca4f0b3e4e6a195d1c30d421d7448c8adf1e661b1406987ad0f621b941be832b25d211dc25587390f390cae352832b0f491a863628a4f0b3e1d7448c8adf27363efa148c17901360a4479986a1235147361618b00a3531d7448c8adf0f5a1b943d8837d2352470e3ae891915be3efa8d4d0c114ea42ce9da800e8d431d7448c8adf0d423efe751899a82f327c4194809b052205e44f54a15868a0e9a0bcc5e902f21b1406985010ba62f442d887a521821e747da84770e5e28549e1836b263905e634586c501a642cc4f68f330c2a1d7448d86c50d1605e47df84eb0f3a1e94443872f1b121a9423b8243273a00c41b690b593360a844c24fbf8eba24843d18fbf135e31d44e841798d8a1a2c52781790b4636248d486a882f316ec0bc89af13820f6c45546a1949e1b14a1086a0a16717a436285072166174c5e885b10a723ed423b8571273a23aa859c9ed0bd21d7448d8aeb168a141c3c2871d0c2a1a848e1874b0f02264c4ca83db216a29ec52191ed092a42ca8e1c5070c2a1d7449087a312322b7c2a2858b02f23efc3d7864d222e052c13284b90bf13efe2f485b108ee1b149ce85b301ba1d74350891b10e21eac4cd8ea9130905e63ae89af0bd2185435089210f46246456f85bb23861ebc32691170296099425c922907b642d463b81791f7d470e52782970b761854362858b0f5612f4379875d123621c44cd89c10bf20f6c85a814518ee065c3a9831f064a0d0c8d7513181ba3aa2350c6c5287e403c1b582970d412fc608d825a8137026c4f84449856a44c207ec2130645026e19489eb15f2026c98880fd08920a4438e875d0f62144c0f3858b28264e8c9c6891b21ce2dd449287f1162a1eb43d8826917e23a8c4bd409b95f227cc04d844901fa0a440f3875d123624943f889ed0ef21eb43d88b1504d2144c38e858b16ea439c5f889848137112414882ad14a2026c90786c708ee41dc84e913998a2003a04dca51241e4ecc8df8031066a3e149a6809a889311244f850c783ae0102854c93d1d453f0625d84b323853e465f7874f21e12fc6472835b17ae0e1c747803902364afa224c9f3065227ac4f680fd17e227043bc861508121d7448d892112322d143d18adf1486449c3d886bb08912fc6148868b135d2b6e88b82650f5d03f607e89f094a31b24a0446a1843a502a1a9c5010a71094e35d83531a5103f619489eb01fa351436486ad0bd20ca4148868b04a6140490792890b62048c73d8fb484a71d7448d8b45135e27b48e689c081fb03f485442078356003a07ec0fd01a617a4129820713e5094e280920f251216c423b8a151f69081e3ae8bf101fa0b4c98885e905221a2c0f3891b162a081c99485bb1336294448d8b150b1627b44e08253054223948638fc0840f03f45f885e90522081c3508a518a1e16cc2d880f714a11a8634582bd12360b4c0f38252835711440d5804084a72d144f689af1382003c30a90e707b605dc5218aaf0d76069c7c8884323da200a103c29117e24c4407e891b162a0b4c2f485bb04a61e3c15883430d4211dc0188131040e4dd2350c2b10a1e16e402b9398840f081c16c443f832e44e2169c00d2525094e5f8931112362c542dd878f05221a2c657899b06aa1ae411d89af1382003c1ed87fb02ee) (q (ReplayFast.packedGroup 6 0x4f1c9fa800ea85700fc23e94070d561a8c11381930d9a00342748d59193610b2a0fc5d5241e3da471882410d49501e23e88caa80b3da493953d1837238c2908c09b24224f449ffc7130f8a09fc95d53d183f232e404d53cb88fa247a9d9c7c50f824e2613f9388a15b010405682ab21594e7e52c824306f14d0e3578fa4a44f1df43c54a8b88ee2a2a908c1f90fad3ffe01684a90fed36a64e589db17be263a0fcc9f1013607e49088da903f13c0e1cb800f0b53143c9a141f9813607e433e85a917ef1bf4361943317ee50122d4c09b1ffe07e433e867f0f521ccc39785ff0c0a180c35286a3278e11fc2d4859f273e1d7448c8041116a085c9138f03122d4e7e1fe8916a72f06f490783fc9fff026c7ff81f90f52026c9c3c6fd0d8649ca26dc77d09b54d165e88fb502b24c72939d1cb0d4a49b681b86428dbb293c36e9060a42329f43c38733199942868508930a26711f48049133146944f623e942aa25309dc908859f171940266a2845083f307e44f84fd1836e243a786c39324e539ce3728cba995332a44d84d539f6a243c16d81b1241d32a64fb89c3288e274a604c9a9135625f42768c08960b141c2ff8f0d23223ffc38580410f7f17fc0ae81590b724bd42ce473b872a42ca0fcc1f91ce6026a29dc91b162a3e944c98919116a246c58a899f12f6265c8048a3088974d1410343bd9ede0102103c5010b664c742a041f9877a07e4195820701361efc1de81f908961cec302860328661bf40698b050d1601040d581c306ea3594280800f195214ec9134ca986ea1bf49cf87c2960b1a542718743052a010239dc6fd1225112e04d8b0503f30ef406987bf01361bf43e58739040e0dd422586951952180c30287bd03564e5c6b28f930082003c0fc803101123ed20fcc73b1aa6085c0fc4ca9840e1ce41de850101a6026c37e8fd1218216cc7c98ca89fa3026c3e589f30f7e081c2dd93fe8897026c3e587bf040e0dd41de80d30dfa1a2c22586030c0a06ac0e189131aca010497e8501001e354c018853b81ee022429d81350af605ca6a9c21724d9112e1de92fd040e1404069809b0dfa112c86085b319534f0c98e8fb48897026c7ff83bd241e026c3e587bf040e0dd434586fd1c7a070c93682170e724c2c00792bb0a02034c6ac847d089616e402b853e840f0ef4280809b1aa6483c7e8943d1aca18141034bf7960a180c27143bd81361bf41de8bf70d162c14301860500820a543a192d109c6085ca0343bda2522fdc34587bf0136162c3e5875d1236248448c8923162a1e8c45a89af19523ffc2f485ff13a24e1c89e899b13d60d2c97586bb077a27029c3ca05288e272a89ed323283a40263a58bda9acb11fc8044ca9813632a41cd81aa9953026c3de91290f9632a48e58d6499531bf41bb8ca92279450e287914297ef026c3df912917ee0b4c1c4800f035618141cd8ffea6131d9448d8b1513e650743be9195160e25ea654c6a50d46064c654513da3ce1a92894c09b0dfa36a4301860527a21a926d4c09b07263ffa5fbc09b0dfa36a43e591910f821f0c30293090b3e2fda6d4c09b1aa61bf471e81c306ea36a48c887c10f8618149cf80409b53026c1bb8d5306ea1bf471e81c324da085c53e8d65a18235947ff4d53a70e026a3dfc09b0dfa36a428087bf0e66351436486c70baa3e148948d531cf60fe4355800d22791efe6d480d30f7e4ecc7c2c02b1f094ece04d93b3005e51a29d9c0310dfa4e2c1218a58a71706dca0747bf9b521a5497e87bf225200c23dfc09b1b521a5406992fd0dfa38f49d993cb27161f0c3df87c0a79714042a0885527954e2e39c809b0dfa38f4069938b12263ffa9c5c6950a02026c3de8ffb2616003c045853f05624abc1cc844b27154ece1c993b2a7973ad49dd4da9813636a4739c7331ce54bae3c6877d133546fe7d2899aa27b479c3e14f0d8bfe1f02739c6fd1ede1f0c8c892ba91b3143446c4da9a87e026ca3286fd0b1639cc786802d00560b4c228913d0d1610ac3ae8919116a46fc2c48da91e060abc0d681ab0c0a4f0c2d984eb1ffe0df44e0875d12362c5449287f115d62d14a0f806905ba0d0c97589ed0a3627ac8c390af2795507e29093e7935e0f6c4f54f03801e021c78151bf80560b4c0468f03055e06b48a54f03a7ae003c53782b10b66019c2f485ff013a274471d854f1e06271289ec09b0dfa1a942288e731e1a00ac16980d3227a46fc0d58605283d46fe00e86950056479c8df513d9e1a00ac04d86fd0d4a44f4046930691171d7c445891aa7971d744918919116a24843d1891b162a2bac97589d1077a27ca975d26726ae29eca3151bf81363ffc3e18d0f1b261ce49754f0da87e026c8df92270dfa38f40db84510d4a1a8c9f382431e1946fe04d86fd01a650fc34a93cb006238f422886a50d464f9c12182411e1b11fc007850f1e1a010430285b2877b13b44f589ed13363cd41de4e73a87e026c37e82ad1ce600b401580f9276646fc7e983970d4608948e98eb49ce7026ca348a511ce551a637e803128cf11dc3514e73a87e034c34a93cb0062026c37e8e3d043a0d946e58e72a8cb1f2c8f05463a6be27f2933d267137102ae055800ea87f026c37e84510d46167ca0fd1b71ffd4bae2c2845ca277023c89d42598f46241c375911704b21c9286cc6b10ff640b4164846d9c3e) (ReplayFast.packedGroup 6 0x2a543d481850f7f1404908418593e6266c04d8a950d0625b404d818515162a543408683197a1efc4c2877d13de1ea49d98e6f0ed2375c37287150f761c4c6e28041085e4e5405888d9209e003c0c486430d5a3fda737c09b0d060c246eb87150f761c4c9e68dc49baf026c34087c7285646da65eca8b01362a543419366981339bc5c54b23853e1d44673837d1bae3d8a54acb2323122a52591c9f313d6026c0c28a8b18124c742bc868d25fe4f943578b2312c625ec1ad8f4d197a24c484f4b2381361abc30a868d0af214047d289311266237c4838f2d0a7e2c8c61a896c9647258460686e50f8e0e6c59191b6a7cb26844b9898b0346140480c93e51dc54c764f9931d13d54f962dd86ad01a614e298ed3e5030a1a4c54593ed13a12c8e98e8b22a7db266c27bc6af0c2a079c3be8fa5126224cc49588df11d209644378b39130a0a840ce81a5102613dc27c87e10fba215c42281cf0ca2193c25d821510160e0426d53e5830a27ba604ca9501362a2c0c28c092313026c28387bf25ea15cc05980b50ac6106c20b91890082003c3b483991aed1efe28387bf0135302660489f313d61a349f289ef13361abc3468fa50efa24c49f68f5193020a847a853ed8c2a13b485a8812a7cb271ca178994981327cc4f589c113de266c35786151f4a1df4498892b11be32646044a95830a27cc54a89f4a7ab01cc4c3536994161b9c509531b807a4fb2988c4a90dc538c60de8e30a2d72364081842e95174e3404d829d15153e6e157916a977f1b9c8d04a9b8c862efc0da8f9a853b1ea418182ab18423ce4287829c8f7f47bc3b387c50f821efc5968a9aa5f74c64487524993de0e7c4fa4d118d26141c04d85731a221d625c7c4ed07b631d45c788e70d661ac4924528f964e02747b1525d85564bec55b8d5d02ba4da2545c9f3030a026c545868d133627ac4e089ef0d5e26bc98d8c989517266c4f5818524ba27d4610877d13de1abc4b6928f0dca1f1c545839b236e11f49e5802d0fed49760c28a95a81627aa406c781101a204c54a418593da026c43289f513e6026c43281850a021a245f7c99b16df30846f049d98ade47ba21fc3db11da0a7c40788db11522abc21f852091db0f6c16c82d700d2065c5b748dd8312003a0c2c09b10ca1a1c0c287690ece1ccc39791ef0d12266c6f08c210a1e143422886a5001e4f1c4ec8ab7015a413a0c2c09b10ca1a244cd8de101361a1c92e93d5133621949888689135e2d44610858309d6143c28680c785560c0c4b689d11382003c205818516c6072455b809d018e02b42a682db035622dc0cb86ad11b906162058e6b07060d2c30a88e711da2d1458a888710662fbc87a8ce717b61bcc0c253d581362194344934999424d9a8f7c50723de159292ec09b0cf627aa924caeb2492302a7b1cf630a9a072445b82f5053e221a924d2490a4147be2b1910723dd1b7e36f9458a493047ca1051ef8b6247bc2dc5211a87a4d428e8c04509da0d2c3be878f126222b449582a117be203c30e80a4a15b43049f285b2865301e4194409b813627c2545c5a31516247a7c1c2870dd631220d9c6e10366190a2d7cb1f0f4a190c126837288f306ec9b9444b8ba6081a100c3990f8d040e01e800b08f2040c2dc409ba42207e410086910d96026c3d486430f2a231c35484770d4a1c545208d610d2e460422585010a0e16bc2d184311a6a1e74924824d0f7600c4020812b015a058a75bcd350b66202612681250061112e90881f904021a4436587a90c861e547c14201a42208043d486cb27a2190c52782d3037606bc69a8373024a4d22100c09b04021c543899211089620248f087bb0a0e0bfc856925c9013026c90882010896141c347850f0a1a1d5c3898809146e1a6c2da80f3024a4f543dd87a090131c54389879d0f4a1eec66c8041001e4feca1d468f8a1e143452785a30da64742225ceb72422112ca3191e088970804a1f9211149e1b4c06985d303f21a3c3ac829f056a0adca32844b28de1d7448d8871053e0d1472d847f148220242dc5465801e1044a32543f84021d24225d2110eba24843d186e50eb2293c36980d31cb62364200864d13d90c6e05a80408403026c908844b287e1d5c286850f0f821f1ca34831b242e28dc00781ad0401485ea33939ca2e7124490b431ba8d21d7448d8b4506fa141c1cc839b28d61ab451b8799021a45cca36875d124a1fc448d90b510e213ac443831b28df261c30a8988a8db26744cf899512f6265c30a945d054a48628b9c99b0e9a1d7448d89250fe221c44c2831b868a0ea4745816500d204d406e85af22e60c6aa35c7a50d4a35841108243044d51a652785a3119550fe04d9211287e4784a3194690f8d51964ce899f132a265c30a9218a87f026c9088763124a1fc448d943f0f821f1ca329469946a46daa32c37d10e22d2452787970f36266c4c291af85422f841a28a15032e0c7414191aea87f026c9088c21287d518e527938b8f364e2aa1fc7c707360e644cd93470f8e0df43e08797236e246c438874d08fa16e435380dd04260c6c1a28984889714042e985b3089643042d880f308ee28dc9e14d618e2635828f9c4cf23e549262c29248a72b1d6472d90c106ee4e52a1ec501272a1b3c7189433848229028dcd41d0f8a16ec8dc4d2d837634b43c5539588fe43049ca82d2a7eb)))) (q (q (ReplayFast.packedGroup 6 0x1492964cce525b535ee15e8d7aa267180c899527d8a1a505a937c00d2599497627f92c8a49f1dec93751f18bfe47c28a9c2a122a5395e0f18e569bef2f1c6fb513b8baa44ea148c02b05211cee38a873a88231434208524d85424f2290ed30b21812e0e3be8b82a3df0abc92751df8a0a48728ddc4ff237541462a292ca9ca3078c72843538ba60d4a81fc4cd26293fae157927c8abb15748284fd1878240fa70ec2511c393b9e3758feb0c9d3b863748a2896231b543ce44518d86114254ac0471d11031e0638ca1133627b48ef809b018e2a548f78577249a27bc37389c1130a42d44a9834518f62c445ea4a958a0e15cc2b2877505ca326a063d1df018e493454a858b01361e1454d89ef13da344668889ea95371b2c31e8ee10c7d2a5604d8fd11dce3f4406391e115360c0c1558dd7152a518c2d985b100ae11dc7ad82d89fa32a6c06391df013649747e892d98d9618f41f8932f0d9618f41f88ba30c7e0f9c1c488dd25821d648279265060e1dac463846316ee133c7aa4fd19fa24d9a92ed24d23be27b44f789eb13361b9c30a89c1130a38e63c082a11c71493654d89f4a4931b2c3ca863e9b870e0c63d8dc31d514846287850d242206bc00752118a1a2a92322c7990c8a3d6a52dc5730aca296c2b14e3998f638e44e851df9536031c3e78a8b21024d9a8e8c7cf23a1357e3a38d5f09c52a6e54d80c6a3a31b7c36a8ba28b3b1f043e291910e1616720f5c5070aca1b0c3ac863f00be063400740c7818e07ac2839394a3130e2475d51258376503a838c1b520e10b2e1658f56a03301dc4568867165237e41664f578d8618f431f8e6fa66e386a3bbc3110eed20361c1880c83d727cc0f589ec97531f4c73842cb8d8618f431f9337037206bc8f441eb9cde031c04d82cb1842143c28681eb15490b2e4cd809b018e39bc4e0877d0696274485a8985135e2ea465285bb21822a940cb9019014b102c27688671726204c16594470a9a186c30e807102920292652c40b09da1df4a0e8ca512620f3c4568b931802511c2a6814923a12ea603b8f571752454a861cdc90b05427e0da8aa4a03324c451886ad0c7a3b8699b8371889e0dc2737c09b1cde3b9c73783030556375c4048ee10b653b9e2bf8ee69cdf266c737809b1bc23e4c7e8c57f22893e4e4e08953216a33561a5898519aa27d2737c99b10ca031c04d8e6f069645bc9ca850f0a1a3e4c46e904f24ca4ecc3b58f5f07e218ec9978d610862118a7c9c6410c7e0f3435692eb12623d8e45693b69cdf0c0c6728e6e994b3294a0e4f4d826a054c0b94f0b86223392773c30f0ee939c61818770901b0d2c150880c936727544c4897112ae26cc2768af099ab0e0c40640c793e639c418189eb1ce2026c3ba80c71382266c4f68f3513de18543578fa51262237c64c8b39135e2f0c0cb857f09da204c14f880905ae0b6c66a9317010e143c2f385b29dc316e41bb849b23f2477c2f34e71818e27b47738e7113d63b844e04ee793823b9c4f54ee193363cd44f790b5130a254c1a586af1dc13b9e79a89ef216a27444c2861509da3dc4519459d8a0e15cc020815902ba16742dc40c790ca031c6df4e399c7224fa6dfc9f313d649244f64ce7a5e6270a063c0c713e627044cd89f507060d2c1818985216a3784406831112a5031e4f989c1133627d41a58383018e32844c290b5101a39c44a9480d80ee3b9c75540c793da27d44f5861513e63cd44cd89c113a213b40638985216a0ee4409893d12624ddc8098ea3146243d422b86f30bee4492063c09b1cde1dd44f989eb138227b44fa8f3513a213b430a8dbf0afe26bc21f90c1018e16cc09283791b06003c15880831fa20b6a063c9ed0c2a27cc79a89c113a213b42bf89af087e0f6c205899b07060d2c3ab850f101a003c67380c70dca06b49cf812f05b5202602b82d905b64c5c4044e6f9842375e155850f0a1a413c46e8cd480af015c09180969b7f0ddc8fc85bb0b1627b44f989eb1382266c4fa8f35289e1afc30a834b070650a425e893112561bcc456886f1aba42d418185949abb0c7c409814509da17e265fc5772289165614f87530b2a0b621b8d0370d51061630a83db11d9026e04d818506e2140465f85d30ece14f45e88539024628dc0694cf193a222c44a9437186e2061404d8a9b99661f249ff497d8f9247821b8c1850136139c1b84525816641ea273c68326ce19ec3d486cb15350dc604d84e70d1a25f41b881851aba141c73891ef0ece33c42dd89eb13ea27b437389c1133626bc4c2895300ee31ec54285249abb27ac04d84e70d1a25f44f681850f0a162c4fa8d118dce270465ec9af171e27424bec09b09ce1a244f748ed9e1614723fbc6151b7d139e1b8936687f7259480c897c86e327b41b88cbd0136061434691e128c643041fd89eb030a026c34689f5133618548f0946305562a2c3738c7b127e237c474864f03922adc6ae815d073a00fc27387f70d5a1b44861925e8fef3e4c9ce4371997a1fdc04d830d0d1a0614545837113f11fde04d868d030a47bc3b391e086e3185404d81851516271c4d08a0d0f0226d415592f913ae4bbc476928f1eb60dc42eb8477260a1fda65ec09b030a2a2c68891e10ed22a568f08a8b05563084287850d24ba003c3688a370f3241b416c8189011a413a545c7cf25b2293c926418593da) (q (ReplayFast.packedGroup 6 0x204c7988ad103e60a941ea87db0ff63ef45cd40198f0a162c3738cbd171e028c3468019127e1eb498785e906fa0acc83f83070eea0bdc2bf94531e0a0cec3cd85b280331a340f380a30c2a13b441288e910263cc45b38b61054a10340e487db0fea0c1c94780190eea02742bf80c112a54a3e1598c04a46b29844f743df8dce3d2c35986b1051e185446f884f11d218bc7268b6721f6072c1d983df1112223c40387db00520e1c1528359169d3d2e7a58c34a44345ec3ad81f523a71f245f4d46117d21e728c8d027225145ee530917b1b7d44a60208397225145ee530875b03ea409c8a2d31322523f4e020873b8e760aec0808fd2a25303fc62d8f02a2173cd45184f038076181406a8f02a16315fc346914481ab11fc06a473b8e2a088c39d908d88fe1aaa813c603200a11f43898a9f14de4c7c2dc837726220cd43534f9398b6003a71cc377262129863ad81f514c21b763e786dd20bd29864c289f313a238e44fa8f93138227ac3bc803f007a1d6c0fa82b314c216ec8e9847d0dfe436c54f800e9f271d6c0fa8e391f26183c309815b02be05847dc4f53857635247a9917b00cd3ee662d82b305ee0bf418381e49f2726144f989d1138238e44fa89eb0eb607d43bc82b321b629842dd8a75001e08949518341276a03fc9104d118f621eb41be86e5276929862768bd7126222b45ef89530612344453089ae9c731d6c0fa94450f9a464490088649bdb00ec07f85b30b72126c6b485e7067e04c48d38d1f88fe48d2673cce7139934763418f4e98531df43c08a12983f1ca435884d883eb07d44f844e78d961e5492487a90c850b2e456851e83eb27b40fa8615059630a460f89851a3a139c4f54d1d8c2a1f4c4f5829d1ce1335630a89ea985318540638cd50c1e335c4c289eb0cf60c0c155911320e247fc0f241f593da266c06385e9059627040fa8c1f0c1e335c68e898113ba275c8898ea30dce07246144d1d983e031c3078cd70bd22614593809d13ea442c75144e789ce492260fc0c70c0a180c4c2830300820e646bb8fb895172bac58a8887183e16520fac0c719aa07d4545912883eb183c66b85e9130a2c9c0af8041098613444f98b2722260aac181877d13a213b40fa89af08164a3a0fac4ed013a1a1c3ba857f0a9642c445b8189162a07947d281f5211934463438d1c99ab031c30286030082334e1cc8c2e85970b2c4f848d5860a4ad23f7c70b0f96409a3bbc6890eed1c9e346876e85974abc46a89ed1336274439382bd059637843a4874f0c2a17a42c587ef0f0a334c68f8cd50d062a6a66ac9ff1a2227e2669c2bd1bc227d44f589ef0d0631cc96c89ae8fdf0af46f087490e9e27042f487ef1a3e27bc652cded13e91fbe3a882bd13e633544a942cb8e4e185415e82cb177e1f3c84093be85970af46f086890fde347c16589ea8fdf0af47c989f28e4f181430187270c2a1f2402089eb0d961c548e587c28e4f334c4e0899b13a2162c3f789f30c2a0af42c589ef13d645bc4d787270b9232923f7c9f313a227bc4a987270b921fba669c6050c06185471c47458e8a334c39f4e39808227ac9688c2e91ab23544f64b6996d21e2a6d5d0811bc130be3e6870b0f8523564cd8c2f1382235471c4d1f8afe006c3468dab0c26057c0aa8d1e9c7327d44f786e71c71235695788d50c0a180c4f987c907794bae1888d0ca0ff1a3483f4c2f985e266a968c6c3239530be95788d5185e0af44f991299bc240ce3e79080985f4abc46a8c2f177e27ca617d2af11aa27048198aff0bd223544e086030c0a1f3461787cd171a175c2ec8a4f09c62d0c5fc824927621d0a617c9db008227f44dc870b07b6511c3e188b704e209dc5a28c2f25a140ce81989f2a04f44a481350338f9a40ca8e8c5bb171940ce1a282a1171a16ec6784fa184921d0a5dfc67b23a12bfe343857f196123564cd88d50bd2270457f8bbf13a21df415084ed110e22dca23916f135d2efe5df877d0542203c4f789eb125628ca251c4a309c92fde02082b5236e4f6a46ac99b0bd20a843be88d5138227442768813127e2f5675189f491ab180c30289c10f9a1bf43e18aff11aa2efc3be82a1101e24ac431804113d628c447d82710d5a25b4344873e95ff2bfc5dfc4ed13a12bfe1a5877d0542203c431882c91ab39045fb482d97aa254a393c61d0c361df42768aff0d6e0a347778931126624ac5c9890710de3e842a685490e4e2efc4164727897a12c4393482d829217ec46888d5105a1f9c74a837f1d513e8632490e895ff1df41a282a125d6171c7d0903310c60e0c57f52eb8efa0d1415084ed17ae24c449588ad172621bc27987e1105e215c7448e9501da05142a550338efa0d1415084ed1f421f943fd886310ce20c442987db10de22d44988e891d2a39fc81992ea9f431fec7d087daa5d70d143be878d10a2125415092eb028a4bce1c08ea8a5d717ec46888d5148e1f9c1bf8ea0a5b701e428f52cd8d66069455652af818e27c2831c4ef20c541ae777906a9aaf4ea46ab52518d964942916c0092459375e2838dd68a4b0024292525d86164972927c4ef249d476e15b92aea1b30adc8ed4bc79c7e2f1a789c6b321b133ce25e8cf289e31de4789405389e2014a835c77d20d54b2e2809396a34f04048d3522da45a0422848c5f5212139ae2078e6a9b871e046e14525856e) (ReplayFast.packedGroup 6 0x1c1432e84232165031e00c866f018e0ae437d81de818f1b740638018945b0f1400740c78b52031c6a2800f01f229bc5814473884628b2196c32d08e6006453a8d5b0b4a38e253ac32d14ea00624c8c9cd137626444bc895f15e227fa53aca750e1e4304859432d88e60cb46238e390032031e0638ebda0520102623c32d0b52006406390c1001e3af49da41df8cbe077c0c7943900810cb62d2832d0eae4ba43688477188e1e92196c759201e0cb4861c6d30f4939be33191490cb911ce88780190cd211cc3e98e6f007a00fc6a88f578e1e2ee2737c4730fa6354472080c71ead368620c83e711b1354600c866921862b122d3c4cb098e19722d2c5a5149d133e32f84cf0cc511ce00c866908e6354436f8be90d9639846d0879b118e169c3544d519aa236863658d350c7a0fc45344473803219a423986df0d963984737863c88e70064334926f1aa229d400784730dc2368284ec3071b9d42364988a32873f0e7c4ae4d29a88636c25bcc2bb16f12e663bc87b1173234a27decf05068116962d28c3e9f270a6411f824906713d660068e049eaf16a461f80b724f93cc610e8f690d51295e1998a570c790e7e4ab8959073e2552582c35b1321167680183a886671904127863c818f030407f85a91f25030601d803d01a9006600c87a90bfe03043e68b050b3a1dba060c0190f5217fc06380c123a6409c00c87a90bfe031c8e99144818300643d485ff018e141c06091670e760ccc781cf0300810cce2838759200a0ccc5924f2d941a1abc4ff4efd805a00ac3714d5784fa1aaa681c0af0612340c7004bbf852a075c10747a98f52328400c47a980322efc06387a91aae2efc9b34d578c0217f434483071aae1dd26d8cdb1067d39763a3873d04e60a62231c46308c2127c2724b97861e2e5a704c99b1382254c704898495071a3465f47a980321ea45df93488f531ea43e98019177e031c30085fd060e01040eb8a830ab21dca5f7cab716aa2c9a3d4c0190a0e1ea42b98dff177e2fba6ffc3071a111ea65df80190a0e2fbc00c8bbf018e18042fe83070f52355e2ac90c715070be417d82b5056e0e7413b827f211a003a3d4c30700322efc3d480c70bd21dd44f589f513de27b479985070dce18543d6893f11be23a4796864d080223642b3875905de355a3d4c0c70bfa141c61086cb1536326c91287a9056a167c3218a83049a34d26f6c3071a19373e159838f22f912ae3d284ab14d1368631e87a507d629a26a8c5d9149e2c7c6a84d3d849a071a1bdc25106f52a4e1288a92976302bc5d843ff894e0ffa393c5730e4d347e3cd8a6908ee4272681cb5505f11a8628382b90576003c23f86a1146e1e5c7ac46a19aca1a8419b4bbfa21e0062538c47d14e125f60dd92f0853b1f3466840198eb607d400c829d177e0ab4112897d25c21bfc02080ff067e46b48394cfda37a1eb2678c39101622c9a60ec4ed183925f6380822325c10a7614e875b03ea0064678873b12fa4642673cce7138933c63ad81f500320a745df8dbf044a0024156836920fa47bc19f80f9146e32749c29228977f1d6c0fa8d3700312a4e371931115251b5e36b8cfc853b1d6c0fa829d00312d2e15681b524610a76181829d20e22d2a5cdc02b037a2a9a5a5ca6f187d2c8e187878694231a0c18691fe8f0f0ab4839907505b206f404680308dbf1b2c69e85cd8c86034c31f4019803227422d3c5a7067900664f680190eb607d42e686df0f0e27d437282b307260e2486d90b28f0f1b943738e2913de1b0c228863f0f0e1a8c3528041048203fc68f92e30a1e0aec6f68d4902be510236fc6e5177e1b2c36f86a30d4a4cdc10e822515051b7e36580c10d02398431e83e707e2462c5348a108b9b1b7c49f8931120a22044e08019130a1d6c0fa80a30b9a27d406089f31e6228c22e6c75b03ea028c51d87ad0f5e404c2f4837d070a28a415985cd13e616a47cc8d7521ea16ec24a86ad148e08a4239800f27721d622e6ca3b0eb607d405190130f5e0e1440388a3106a28a445e858b0f0a2efc4f78b9b12da30341478729091e2d2c219840b0b9a2c8c1ab8359148d2c8e1d78b2319e2515c3a888a915663682591c4ed01720c240b68b2300f239722e6c5cd06b250625cdc683173529863568f80912f0acc17a46df930a270453088e91726225c43388ad09da00645c789f50dbe25b40e58d030816511c5c58fcf1dfa194c2fb8751039a37fca044d038c4226bc8b78867115a254c9db8bdf0922373c1f082a5111e37fc71a80288dbf23a45c9875b03ea1b7c2058d030ca602740e4928e8dbf1d6c0fa89af22de1b7a5c7c40d265529864c2875b03ea006406089f3171e1d6c0fa80191382030479880a314c23d2e7fb896c9e631ab439d8d6122512986474868314c20c4478589af0816194c0e4915c97370c1c6b786df0afe2e6a5c7c985171e270400c89ef0cf62efc4f9835b1e6245bc7ab4f31a032254a732c67b1b992e3e4c280190d061d6c0fa8b8f22de2e6e9088c3e971f270400c868313de2efc4f98a6192a60d6c80c48258c0a0e5c3e246df987e0c1ca2940c18f92399436f8a68803326144f589d113da48d44e084ed14c248848bd87850eb607d42c580a313ea1b9c5c7801912da0a3c7a586b10d660304482893f0e5228ec987901309b20e1451c40c18346185446f884f10ce))) (q (ReplayFast.packedGroup 6 0x2a0489e8a53008107664fe898f1f2e25da06ac70d1526076406a85d5283e311c80493251b01035606a81d91a3648743868501146a4d142148d819c9219720ecc5010eb21c343018605122607646c08429143e392402c8fb4952703542808a931a3648749d28d51226610a4800839b16a9354668d9345188f1c343e081c30ba61f5a549c70d0c06181453e8a93233e1c34623847f085240045aa8275182a1ccc3524c479792362413b8c149527180c3028a930e1a244c53e80d5038614047a884291aa2002c23f8c470b6e00b46c74f51a7a639ba6a8c429077e35441a94f03941630344bb4e498c6a034a3dfc7cb065507663018605152607641f687be9bb74ef44cd4d518a0240fc1df83c527763eda52dd0a30a712766271874083b3181430181c30666190473792cb037e29f455081d9103918c6318899c930f23ec4b44631a32a18c206ac5010eb2459c39d82bb0526003c53e80d48f7f180c3028d508b430f1432e42e18f9a376a140c7031531070e0e1850118761c341c48c3f001e11fc6cb88cb1ede334c90787c9125e060210bc1db250d070e28081c30bfe085c61d8a5a842f070c2ff8501187e27620e1c2e10f9a1f2428081c30af2498c3df8f0318420a043b49265042e0f347248a35200a11f42dd837d0b423d4430185b901ba261a7a8c97713fa26948bc898e930f261c1ad93e9125621bc5c1899a9c933d54231421785020c240e18501184215e410b428185c2070c2808c21187615e43ba82810c0a1ef43dc81711c923d441f2917c9ea314fc95c82b700aa0bda724ce4907ca1154007808501b5392628089130a711efe340905a87f73c1417e4281987e026a0e1c1c305c21f244f941c383860e242808c3b05c20a043dc8d81001d0a061708501071230ec3e48f030f7e075e1f6800e8387140417087c91e06070c3b581d70f722434489937e83af0b843e483030a020c1c3e6876b03ae3c0c1408217079a4e9473d8c51125e43042dc829f0dca16ec06e85a107f6261e4bd946f26da261a1fdc22906b64fa4498892b11be219c43782c5232a1df4a128ea9249a0dfc109817b045a1aa442b86ad10823fdc8c381a8842f14041c492b88387075c2808c3b05c21f2478187cd042e1dd472485e90c061ef43dc9143085e30840e18e7b0a6224bc2db800f1e0a0adc83d41c386ea070c46c800f056e41ec17a809d00aa3ed42dd920f20961ab48c6893113362e4c43394251ea2153c20583fb1361392617087cd0a021f2478181d7042e1dd461d917b18423924015916b22fb0e24007517b8a024e9429890c0842f1a4c8a1809a83af140417087c91e061f342be83090eea1a4c04d86030c0a1ef43dc890d00824dfc0eb8217241d3c0e1c9873b22ce40147814e498a0239228a1c6030c0a1ef402081d705f60bd415b8d848527180c389913c82e305c4094812d0a790a062809289241e516a10bc21705260a0250bc57d0a02422c048830f284e15f41878a1701a61dd2863c6af13d5416e2808ae98af2477253cc57915d120964f586af13dd0b867b782e1104a0e4c802804085c314047b782e10f8a401490042e19ede29e404d877105c21d6253cc39b14f13e2646c8855001d3d4e73d86aa9deb15f47c44eb5a84a267a6d0c71120b5367e38793ca9aa310a47374cfd83b60c1c8ba8cf6988b169c1e28e6e8cab006432a80d297d34a0c4874bc98e221aaa081c5b90b62049c081421f8032031c10f8605072e346a549c00d008210a438c8d9e8dbb0c3c484421f818e087c3018fd288e71c6400784190cb9087e063801915022a4c36e821f08e52de69a6817088e700643348a930032031c5408041018e006438b8a6f001e11cc659917e952700640638a810a1e04049c74a81872a475236ec6dd00822a0400c46dd818e1b7400c4a5f8942139236ec00f0d420cb48ea80408d431c5c2d6c4230cb916ae3bc8c450f59087e5408040818f031c00c821f0cde16942d58bc9152601022d5c019018e087c33785a50dba29bc5d386fb1ace4b8c07c85ab1d6a003c23f8ead1ad20acc6a445ab865a2de402045a5899a134432e421f818e006486385a5001a0ae43ac8c9b0b56087a2d2d14314be16b48a190c7018e1a8407f8161001e169459b46a18eb2031c5f486a10c2519562538ef48b5b431c06380190b5a1d5c28685070b5633f410fc6550082087c1a0832d04fe19d42148d9e99fb29bc2d6d1670b592a4e07f865582c2316a2d6c019174e431c0638cfd0cd216b402080ff1d6a003c23f8ead1c721a8c069865511b116b6814871104461aac2d6847f152634a267ed0c7018e00643e98cfd0eb20aec0078f530c0236846a84f538c264aac7374cfda18e031c00c8cfd0c2639bc19693f7255533f65d380c701fe3ad4007847f1d5a38e435186e519f93ad60af81611ea533f62f4847f1d5a16ec4f789f319fa3ad43bc89f49d6b1e2c3c786af25d933f64958adf19fa27d25bcc71104461aac5bc8eb4a28b09d413c865ea18f031c00c9435187e42ce0f08a6e936b262c4e392f913f225644b98af11369359e10e86c90d49311e007847f123d16a60168d66818f16a400c80c7150311f43878a9e94eb132c2638bfc8433086419f40c7818e16a453791430eb22a0400745a9a546031a196ce6f16aa2a8c32f41df9b62469a063c32d0dba16a400c866f018e) (q (ReplayFast.packedGroup 6 0x35453e805904bf483c2cf829083ff1cdc13686a480b3181403180d500b20f9412f81730f7e314c1ba8501052607fc75d429380c6035497e8d4527e5097e8ef913b2352003a0ffc0f71ced07e60ed9212836f15ec79141b18ce207e20d5c39903ba0ad417e4103852a512206ac38900c603541f285011d75035603181c30a02016412f920f0ba2174c62380d5267e06c400582b1011614fc2b681ff01360ccc14981b702061c4c0d5410389ca10c408141b7811606dc9b942939c3a480a0ffc5010e760a4c8d341b181aa018c28081b108224d8a0d8c06301aa4cfc02c825f188e174c2e8920f0b76070c280892901362a1c19984e503621b944bd845b0a6607fa4bdc40112f628244d189fb141e280c3be86af0c2a42843c5497b8eba246c4908b150f4625ea0ffc33311b2117c081800f036e0abc10d82db03fe06524bdc97b14b633543264a5b93ee28043578a5a92f727f45b28a048363483c2ea93f1001e10c415781b10436116c52c8be29253174c39d897a9227065c53b40d58712016412f8c47241e244c04d833304be140402c89130386311c2e985bb160e1b9406a840111b23aea06ac0d50eba27ec5078a032722185485040d59236248458a87a301aa193430a89f9133a24a44fe4b078386097c2e980591971244e02c825f1226174c4bd4a87807a11f48c9497b852644a2489c5d303861c5465c425f80b21404860897b00b2097c031405980b229f438a8912949700b4015891f0dc611fc9f54a358d0a495a02ccc530a023ed49dd847f0eb2016475d49d987324af24bdc85526c5135602c800e889719ac199425f8a02097c5254207878a364a06ac0d51409040e348801d08bd018e0e1806313e103565008989133e44fc4fb406380c603540e1844b0dfa07e408184d5040e1b0c2288dcd1736353c9f793f525111356280803d052e175490785d11a8a38f42718741047e09241238a41186e003a103c44b1af21bf403182070baa483c6a28a87035738f401f847d1b2d040e2258d7901aa070c0fc86fd00c606ac0818d0f243a25ec21584d502ba2b4a4bdc6fd0a0228d423e85d5241e47c46a284c11219135603186fd1a1e2764020410388961bf403181030f8d0a5e86085b10b6611dc0798d452785040e22586fd01aa070c0fc8d790356040c01e806318c614040ac85b3052e16ec98441ab8d8611445e5863f0d4a1d0481b8295118d040e6c080630896318c6bc80d50a0206ac3ae891b12422c5444c8a87146a11f408185bb085a356426a941d24ce4d7c3be897b132e102c583918d0c5210e2543c44b1af203540e181f900821bf403189d90f8d081e28090c1274a081a4ecc501243a09c49d293450baa17446a289d8835736040e18063089635e406a85011312267c3ae891b162a313c79085bb0d5a43049d281aa852f14042dc9289150e1b2414b87409b03018c2258c6313e535e603186fd1ace36da225d38d0895354686085b30856055c5694a4b8a02392a4d8c9d118ea27aa225c1c300c6354422587d70eba246c58a89b10a02292c4cd877d2371292e6a8844b13e526c64d88a4b1af12a0658a8b49150135e66a8844b03861f5c03187c088970354031809b0a02174c2258c3b215935460318db71aa226c46bc8713225135e60318db71aa2070c65c4d518ba61b4ca1b4a5b933e489c50249b183860354031873b01361c5401d8cb9089714042e9844b21824e941fa8eb71cc114ee3a9831e80c7070c03189f083d739ec1fc86a7093e26c2031c501184207ac1e6806301aa1efc2ff85e90a26314c4f9858b0eba14ec3ae89211132246c5a48b1513a2266c4c293291af22f84246834f04723a3a0f5c60300c61bf406a81c303f2296c3df85ff0c0a17a428083fd1fa607aa52dc5d5241e17442cf8d4509c62436353823f0e8107ae3ae842f11b214040f5853b0d5a06ae0d5890d001d26c61368740921b140452d8fb480c7070c03189f08c63222c4f943bd8d7e27ca031c1c300c6180c30287d70779018e28085d300c638fc3ce87a1146e049409785b71cf63eda031c5d3038617fc06a85e90a021ef43dc8c5300c60ff41e686311cf627b49bf85870eba246c5a2890d136243948c3490d93a233ac04e82ab11e30c0417b46319c924922031cc530f721ef42e986030bfe17a406a81c300c611dc318858706a604e44868d351c9204bc5224631838603542f485ff0c0618143de87b918a6018c23b847f0a0218c473d86cb1cb118c67db8085011e28dc9e040638ba64dfc2c389af13da10bc4e8850118761d7448c88b512421e8c44c891b10e22d1405c85d327763edc1e685b701ba102c6758bdb08723bcc04e874b0e9e1d4c27c84b30ca2072413382fd05f6207c031800f060a051c35186ab11e21ab410983250c61314e39d8a7c952700840684a819f4a314c55a41eb931e07ac4d24a45963e00c43d2824d0c7d25d63ae8a45230d1f7e18591fe83d70a841a287de81ab03542ff8d1b1502487454989751aa2199c9c3853103d525d606a8a930a0244cc2ff8c631a362a0490e870d03864e946c085bb0baa483c2e88d4509c61a9471e823f001e1d0440d8673261227ec5078975134650c44c64d81a68a346a549c0d5150217fc5498c471aa3346c2808a350b664d140ac8e4906592a4e06a85ff1a362a0490e8501274a3542540c70d0bfe) (ReplayFast.packedGroup 6 0x221c21a82cd054a1f6c1ac87fa950f3e3c35e4a7d9c3a496253dc6770ee129de7b380910f363d6c1f7854294b719dc67e4a4f9f96076c938867701924a1a4dbc3a707520a144db4a099cc6355a20ac15f0c190f8e1f18041082a2822306c60d0022184a525c4a90bc1291627784ed139d282626e845e94071abc7438b3893f70a948b049d98cd618f24d1c5030a0a003a4bdc093061e15f490580da92530c447e540e1855a0b6483a809301c124362b88a1a91e30d6c1478c8d074d22c61ad85bf116123564d19153131923463dc87bb02c5233e00886ab0326365c8f3803f0076491a42ac5630ace181c304805f001e010438a8d7e903b3da432181bd036a47a424d803085a750cc16947ef8d9224ec39f4737837a18fa38ccd1b073220722cfc66d1e9d0a5e7d784d883630e4c3e240f39e8e32b202cc7190f81004602c81b1052e004400c870d01e61f8c40e8059003210742cf40f3802206c402c8019050203cc10f82971a3620741cd847d1ab63ffc6cf46059fe21e422cfc059003219a435084cf154a0e261c488dc88a319dc601440fa6ea327219ac3c5085103ce02c8011003206c4651401193e2004428381b101e6167c19a91f3081e32e219ac59f01e606c419a871308a232e22fdc6670cb90cd62cf80f300220164389847d164a40148138a9f01f2040419a800f1a8a29022cfc0f30022141c0d8910f23e61f0423e8ece81e70a5c0d8804101e60e6c3df40f3852e01041cd81b1052e0044079859f0136141c02c8d0f0f8a18142fd8a9b0c7a326c1f38e5a8bf7004468786e50b3e0a5c02080b515a610043ae89210f4617ec20b8e5b05fa072432989ec8bf706c414b801101e6167c68786e50a0e010405a8ad30802159402c875d12421e8c2fd891b16921f14302842b1aa2162416985bb08e608a44f689850e6e27ac6348e4703461f62302c69b1d9917ee4e28b651385167e0d88297002203cc283804100b2346c3868cc706fa48740ae91c915a616ec52785d70f361e5c20f83f726f649cc3b0891b124a2bac5a488710fe227044cd898513d626bc53d91ae81e7141c80786d3043a0dac8038a412606345c007401193e2167c00880f31ac21ab4273c76112362c548df89f2881f11f43898a870b7203dc6cd40f383620a5c07942079dde4dac83540f380224aec3df4011802203cc3658d6081e7167c008805901e627044e8899b0eba246c5a481b1052e081c63187850b1627b44f789eb0e6e261430a81a51c6e233c3588629284222aa103c7130f8e487472d847d0e2600f4a0386ab0712293c81b903b25ed03ce02c80110e2606c42cf847d0f8e1f0490e8e5b06fa00f43c282970b16356c3558ecf0d5a28dc3cb90370a1e043497b903b01ba266c20789c0802327440d8859f00b20a5c40e809b10aa00443658a9b0c7a0fc45d187bb00b22074273809b1cc2065c10386cb153618f41f8838907ce23741e688ab0b7634d45228eb7008203cc095875722fa058c17a81af2531081e4ca924512fd004614b92bb00b206c414b881d0eba24843d1859f10aa1b9410388d5171e13b44918827123222d404d87850f4e162c30289eb008232f430a9117026e193456081c90802476c3f7800f1cb605dc17e809d015a38ec2c289530bf645dc468801117ca1f7246ac1b1052e20744f6485583620a5c95d87c6903b4aec68d47efa182320c46c459f8b3e06c43f7871308fa32e454f8a6f22651fbe3f78397052e01023f7c59f03621efe3e38c570f89167e2cf8713052e4c0c0d882970f8a010406080ff18b6003c287900f1a3e372a2cfc1b10b3e0a5c3e0804108fa2a7c537931f201e1e5c10e86a68e77020c23c473793362f844c2460593de01041cd900a8c0706ec18582d68bff1c943918faf208d167e1cb87c688e70aac23944e5a17e076c26f92ad1541137e0ed881c88e702b4478444f87b62c02222d3e7138110462dd851e881f1d7c48d887113d626149f088ce86672a9c0dc8030852f06c4100c71504010a4e8238a47068e0e9a12fc347148d06c63028603008206c402c801904be30543e48c2f0e2a1cec30286030bfe078c712865f0cd219d43b48429071249ec23f93f11496113c9888444852319dc6d0425f80b2006438a86050c0617fc13d8277065a40043558675233109565a68ed0836317fc4e880590bfe097c39d81f50ec217a439d825f0362081c4cd891b12322c5445a8e3b013a06ac1cc873b13e61afc7d285bb0d5a359400782b713b23f5417e41b18fde081c12f8293052201642f4873b0bfe07d40d889d10732016439d875d123222d471d809d124a1fc448d8b4904aa27b44c290b5081e0d147048e8b1e2e235474290bd0276207a14ac6cb1cc2392432142938e76266a148c3990bfe0aac148838921b6077400741b183621d8212fc9f10ec2081c2ff825f13a10a469d68c2084bf246445a87150bd23b442008e24840f01644e041c3935e2f6c4f641b1923222d476889d081ab27b44e089af288e2742031c9c11802274202cc0d50dfa0164031839b0f8d018e0e1806301aa06c4103825f0dfa483c2ea8d450082137c23e890c84bf140402c80d50dfa0a5c9a3820781aa016437e820080b31814301804101aa097c280805900c6070c06a81b11b06081c1f293dc840f14046c1873b0bfe018c2a088551f124eec239820680b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15a221ec013087931a63658ec298c72d346354c61833a13ec4434c5784960a6a464c8c9092a1fec2e5823921a9314e27a85ed1b7631842a4486b8da2519a402c2a109ea03a404f806b1e4e20144354c4ba02217b46f94c4789ea1dfc2f68c72970b19ec5c24c378056087452e487b8ee61dd434487d28417349443d820a8e8b0aac8ff44158e8a105494b4c038ac2057c7374b798efe418c3d64153861e0aac61e8e0102a62de2307c6770c1d2fae00e8464950f42fc21281db0cda133c26f90d9001e0ad467a91d9063528b625282dd26ea14dc2f04911a46e14f2410c3071add202670e81330c8612941e09039006116b628183ed0a823874321407b962a2bac3bd84ef1fc21e2c28e823b023a124c3fd87e50052206444788f50b5a202403d82c1150e221a404c0030092437a2d6caeb09de147424983db0d7915663bd8003008e493c78d84b5896a11aa2a9c4a50bc9138e1818262882b138c0178298856300ac2f242638ab205bc3378ef105c22fac2d682b10aa6098a12fc34904bd098e2f489f513e63cd44e086bf133624c4495834b115a2b7c43788210b16098c4e88063181601a463d84450dca1b741558bf51bae202416c824d23f210542da890f001228b2131c8ad070627042b987070e9e1d4c63d8b3d063a098c6ae4821938236cc4ef857309de1c1a2a9c2b10b5a0b84778821f0aa636ca158c2b117d60b842ac89f313ea2744a258ef10aa719bc5db8553174d0ac60b78beb0b5a19bc2ac88210dba24444e582b1181622a445a9092922305bc2ac82e10b5a208436e891097df458c45b49118a8a27ac4fa8f3513820fa4222919b1816266c45488ad043e2b7c43a8b331262277c3d88593195e3dac24484f0904315140b78beb0b5a19bc77882e10ab2160c4f989f513820aac8cd899b1042244449888ad1726018c71d8069013a2bd4487491185c227d43378559195e1ab481486fb20ae33c45dc482183c245d444b45ad95263bc42b7866f17d60b842ac816f0b5a27a46d989f513e627444ef84f52336266c41088b717262c54442893f0f1e165c806834301ba0df459d482189ea0aac48890110a9202742008b2717f60e44007890f0a06311429a83ca8b5b3bc488e866f02de16b437d850112224d8c280856f0cba0efc2118f85104218345c482ad26dd2086488856f055620842998d528b5b3bc42b7890b0cde1bec2d0c5a10b4e423a2acc2ab0ab22e242d64a2d8cbe19740f08a2c90434d549828b268b5b0c0c0b78559152624442d6866f16fa15bc485911d17d60b8415589e91b6627444fa882122ea0e440f0800f121e024c5db86fb1a8a0f143538f2b1cc6090c16b482185560c0c8898b2703c2027448780690e0a208456f88b50f5a153c3728d208e0b337c4a945ad860605bc2ac8a93122219bc5be856f223a0aac05b8bef05f21c140f085ad001d2a4e337860f855633f22acc30317d619bc5be8ad30ab215dc36e8c210a1a29bc0f08de68ab30c0c5f58ad3043e0b84155866f16fa16ec0b788091bae1054549860f0ab2180472b82f8952716ec18182ab17d62b4c10f88091bae16ca02ac90f00aa2fa2307c2ab0606183c66b9113164e078497d800b1b09105693885b30b6e15642648414948b1434287800f03aa379a486c00d1bcd20464538fe88e0f2704222851c87d3274427689c086a7397c00882f186a629144de42b193720f6c4fe416f82de06d4715416f8cde0ac400582f116fa0c0c1558cfd0df61f8c8e39055084a0efc21181e30b06008431e804102de1b621a9ca451a090bc615883ed1cc90ac63378e7105e219bc00782b114222e6c3e787591036016c03083530db200c431e83f105622df4181858305b22044678837886a743743e7866f001e206c15887590a1e0bc4032806100b628441f483530cb620443838ff490230c3c36e8b7915251c1e2ef8173026a0b4476a927f0b050fa620087cf0cde003c40d82b10eb2143c56982f10f9a36cc8f5806100b613ac01e842916fa0c0c593844305b20df44ec83430d5a27d43d8893f127a2e4c58a85490f22276a1a9c65f099e1c1a178c00f0a1632020b7c0ad02de023406840958ade498461b87c90ade13fc34687690cee02540578e11121a2aa42668d7d06a63db43088c3d19da080c17d42198572086204ac09520ce336c33b856f0d1a2f949c58c36812b30dc3b4809505560bc466d879b279d0bc62b784ff186e1f24341868d0ed219dc55480b3016a0bc42b182ab198a024c1f48f5b279e00c21f4c4a707d2034c5bd800f0c22112401f8cd685e320441df8b7f001e176c253803f08922dec1ce40958d1a19dc554868301660bc463e8811005a176c04a8cc485e313fc2b786830d1a39ec6238677155202d461b87690f92300c6c68611007e0bc429e85db0f2e28841fc42f18166007c04a802d00560fe414d800d038a082c1788758988f04e42e98eb0955315bc27f8aa8986f15bc9934aa99e3e2aa2617c03d02be2dfc63e4c038d121f3c7094be589fe14fc95c805500162aa4717856681b71e7c70b87a081af15f406d80d70a8604b47bc4be38d6244325e5c0af01b12af60a88172955b076c55e423183461abc7a241e9955a1c94895823103d24eba592c9ef13da277c79e8c4b13e92c1e3ab850911ba0b5a569d18513e51ef63de92b6889b11340104aa79692) (ReplayFast.packedGroup 6 0x363e50e8ba690131b2c561879d026600c412688091dc936063548371118e29a41048d349aff19dc65f4d798da21e74694ca73094a31a2531cd291b62064c5314d6f899a057c0204d63835e190429388209ac318f431f8371118e35767e884cb0d492dce68b812518b50aee8b387591c0a0aec0eb40c38eea1dcc34387d280ff030c062804500fd133e26786631bce4c947ac4aa7834618545a28b49186a18bc81082c909260f543a68753154d080e15583091c02456c5b9820299ab0dc43214b818ec2246c5a48aeb00ee1acc6ae8b0117021d4c66a4d5d80ee40b431489fb059a04847b947239e1e1e2a374c6e91d4a1c8a1e9c7dd07a6291a652c2ad067d2f0e35284cb0d512ebe3878d6296bf14242838b258d4a1aac24e8480950728743ac4a4f89fe3082476c35b21a91c9e1c78fc2880b023c099853c859729a43e785db20bd07a60c186150b7a17040f487ff1ee6211c31793af057e0b2a0f4d2cd0d6607a2165c1831dce073a161c2bb2209082610f85df012e2614527821f0bbe1c9c3e487cf0b7627044ef8f3d09de08242f482c312a601dc16589c10b76087c2ef87270f9e1f2452789df1e7a13bc10485e90586254c03b88ed080a3ff428f48ed8a8a26bc5e18dfe880b27042dd821f0bbe1c9c3e787c9149e277c79e84ef041217a4161895300ee27d43cd8797012e10cc00f851f115222bc4598ab3151a21b4159909d11da10141e684450d0618f2476c3070566087c3a88c3f185614242858197178a003c90d864303a6082a202c30713de23b420289eb0d06323494389ed03922d7a202c2a3054a27bc55782bf14b627b43738b671dce1ebc2028fc6858727d44f78311150615dc4d78d6f1f9627ac22289ed0dce1854161893f0f5e0df45d742099382087c4ef84ef0bbe1c9c3e48f3d149e1f3c2dd820906222a0c2bb89af1ade3f2c4f5844513da1854592893f0587237c4568813155e0b0c29142099382254c03b821f13be13bc2ef87270f9227d479e879b0f9e16ec159851f11522b7c43a859701ba0cec1be820914b627b2527c21f0bbe1c9c3e487cf012e16ec5278985138236cc4e8895305662f7c4548adf14b62c92527c21f05e2177c39387c90f9e0acc84e90b1149e329410f85df0e4e1f3c4f74a4f8622293a652cdb313da27444ef8f3d194930c637390408e4f087c2ef9033043e177c6bc89c10e4e30c404b85bb13be261427783071aba29ec3b988a915be35841c98b249af3270461885bb13a241fc1838ded135e29ec4f587fd13d9359615c90ba96b72d6c3e292411b59358615982f70aaa30fa618c9c10bd206c44fa821f13be13bc3bf8c309abb147c28e8077088a4bac4a94c31843e36cc39385bb21020acc1838ded13de29ec4f5870713da22a43738adf15661ebc6189116811302240074d5b860641c40dd8d57055641ec5be80b70aaa30826acd0cf2389355e155830320f600ec0ae81e52225354e155906e960719a421981e70042213c147815305560c0c4a98da5032e45948ab450d8a1a2c0a6a8c2251f7d350e30d8e0c946b1414281800f07e628d20a8cf05016e054409a445b87ca116a601c5671806158a595c63f0c7a06f4595424f849e0702692c757209134863868c9d2001341624e806f1a091b8e12786e29a3f35b43c64d0f8b7e273a2c4d2ab0cca33045aa45658ad6159420f8588998305846604b9589ea2e52682c69b0cb933f62a1854109fe161a678c6fb005a1b1c3a084971b3533b62df89cc99ab04847894cc583b619cc5654cbd883a365265cc94f12d226ac4de8af113a5328e1808e00957f403455f9010972b17b45ca900c83f30e641cd81f90081327673186aa991b137c54381db217e2a8c0ae82f9084a396a0c0d20f0301320e3d682690f6132063428b6c981313d46044add8fda226460b8add08752e8e365879d0c7a12945d14b079dee25aa254c10b02e604d2122c3db129508263da84a90f61025e1b482ad012e0c0c16c805b0eb1031e18182d8812f09143e787c904120ab41b480c7043e025c18182d705b2015c19f8b3b044a3cac1be800f187e142479f81c903b627b46d989f513de44844f544a98efe1b9c4f2440f927e2e4c06a4097812e1b2c5bd40c7812e2dec1b483031901025e12287c904120ab41b48797018e486c04b8241843a336a04bc40f031609040078097026212a416c876912fb42e431e4097812e00c416c9031094a1da431e424586d21e844be82450022031e2e980c692fb0da43d08c6f055a00246a184a9805604c4818424586d21e7c3d084a918de0ab490d824519b600c42078131031640c2104c2ad06d20c3c83282d705b2087c0468083160e090401882090f3e12a43d0444d855a14243ac42098f9227d41568369061e0b6404682d720ca087c0418b07048200c40c5800f0f9208246d9844d12fa3cac51b944d08ea1a8c3728c8316760df43da4c83a06a11cc0824b07855a0da4641497d855a0da418782d901060234832821f05ae1e1c4be81b5163e003c5bd83eb093618f4334907b015a041459d837d1f521a8a226c30f06d2419415682d705b2020c104808d00d2113449f88ad00c511362dd8a3716f508265cb8577061e054c8ad80af04121134583856685970b2c49f4c83a48641f2640c6d101c131ce6f383c70cc5080e5cb857702a6456c0578203089a)) (q (ReplayFast.packedGroup 6 0xb541b94755862229ea02cc7c516b2016498146e1a476336c3709060858719a416142458cf632c2105c20b143a1d5c122831117610916010820b0612091236dc7c9198d0916105857709fe142c5e5423194660d6c11889308417261412284ff0a0e13ac4fa89531382277c4d78f3300ee1d1c4f9820b12da2bc416589ea8417141c27f86db048a27044ef89f51e66254c03b874713e6007c50e875709d607dc4f584450a4222bc4598a8d10da422418381d3032e082c0ca4747a30a433c5eb46db848a13fc283814113d22b4c4c289531382277c4f98bd700ee433a2d7c75714b50e7e1cf895e8657399c2e08a7f104509162758a1d0a16141c27f904d06560914661456385961a4a2adc60723650f061e089f2848b1f243dd8ad3048a24c44c289f30782089453086a4878335b4a0e42458f92177c56987bb115a0e4c1cd8375021605cc09a89851382147c28e8077079a0914a028954844328741108b5e8657142c284832b0c12181c2ae913486571d5c3e3832b202a2932195c7c506561f1c38985090eae10ac8a480b5223e15a2195c32b16b63cbc68d850b0a12156c30487b9143d0cae50e8cc70f760b3e8db842717f90b2e0fb81410d960a1433482cb00320b3c40487c90ece0f041958a1d0a12142c2b193371c46231c5e186a509021c6c016849b007609fc0828c5b0b5d158e2848a1d0d9631a483b9169178a336469a43c18d96441c6348f1d0d450cae2b1856702be36348d58610859f0b2c1428ab10ed23e6c50e8c2085970a14334856f09fe1d64165906717ca35f404b881c859719a41f68aa900be4b02142c6cb03ee398414282c30ade13fc3ba8759059e063426a8a6702723582161c6cb0c7a398454d9337012e386a142c6cb0c7a39841f683eb07822a6c04b8d8083ef025434181f7041e1b2c730863d07d60f046c0420f8d060c343a241f7841e1a0c04a8e6103ee237468582c31535083e3418cbf02820c1c685801f041e4a1c1388d7721b2003a124c1971cc1074660a870d18ca05843068d99099a2ff20a0c1410f9e07441248b510ade2702124c2850f9e07447168141135a0cac12486870cde1a2460182cb0ade13fc72542cb979e2652142c141050907460a081d1050b0b2c4e041d1933605044e087f3135a0cac124866f0d12300c36d81d113c225ac4f18983139e2c1c43187f7116a371c7f28bda83a31e0c3f986db0f9e37644d682490cde1a2460189d30e8e27dc4b88957284a262400981a310d221b41a282a10fda1d544028f011b4a1864441828503a11d1e60182490d1219bc4d687830fe61b6c4e987cf13221d1c3858a6b0bd22f6c41989eb0c2a26141508814932309243448de10db71f3c36d49658816324c5ed48e385ee0bd46c2800903c905060a0851306561f3c5c686c50dfa37ec35147f384921a1c4d7414184921a1c4d7851302820924337868918061f3c4b287f306062d4415591570a4a2fa40c48ab70aaa1d623f9c1410fe60cac124866f0f9e238a4b2c1410fe60cac124866f0f9e30cc471cdb313da27443fe85bb20b91fce60189ea8283300c4f587cf028238b44d6832b049219bc34488e30fe625ac4c18af112a1238e4c4897115e2255a3f9c2490d1225b460182490d0e26b434485130f9e050471689910efe26141ed8af103461fdc568894911c6417c57985bb199505064d6832b049219bc3448c030fe605044fa47f393c2273c4b589e313060f6c0d18ad111b636cc84c4141849219bc4d6832b0d0e1a2460187cf0fe6417c6d985bb13d60f6c28e88a9115e22d45468965155e1ff40a080b913652abe4ea8c19130105063bf83db0a3a22a443a8f1b116a2b7c7e790111cfe050472447f38efe092433789ad0d12300c3e789d30bda4efc6af89890fe625c24d6c32b1bae13ac4d68c2119a126b61958dd70f9e0bc47168e5704921a1c4d68c031cba1a2472c87530e9e068c72f8aaf15ca30aa72fcdd7138126b64d684ef135139764f084ef138539664b584ef12cd395e4a684ef12a1375e6eb856f09d61f3c124866f0d0e37645a88e4b97ca1dcca088aa89baf0cac4e884f513bd25964b2896917b625c23f9c7f3133d2f3e4df8783179d357e8e887fc93a7274c4cb898112d21fdc4ea4bcf938626544b389c50fee25fa195c2490cde1f3c19580188e8f1bf43a342cb8f9e0b2c5e74cd1930613bc4bf4cb999722602124c6c50491019e033800e8e8f1f0c0b087c08e170104306870b153102c6058800e84931f3c3ce879f02661dbc668803104921d1c6af8579088e375c0088bb70f5133463e78133005e176c2508e5d041233441b94c038cf61f3c5d14a2f8ae619d420f8a2f09a2300a36bc67d0dad3926641881e9c83187444381830ca10916122894c945b17b475142958d96388c14a8a2c9c7f30841008a1d275935e63728a5894971e84525879e99872cb47b78cc3008120266bc88089c2f1f24720424b861a06ec2cf82110496385a71ec7d30ee102360468e9a9c2f06ec7c6497d801a427a054c0a912fa003a706c3710b4e3f426fac1bb0b3e2c7c3cc93389be714446c14a91952243226ebc79d1bea1e7a6e5c1f7254136c614c874098df023418082d8945b28b43d245e180221782558cc6f0d9641745618ab102662072043c087001d36b637087369b4311049734d9f89a218326c9c67b1ce1) (q (ReplayFast.packedGroup 6 0x5444c589831cd225844bf91c51fde24ca0a8c10101ae028c36186ad02a245bc0ca8525085e256417289e48a4b278c1728956885f028c7b4810d0d961ab4039842f0dce45bc4f48d7506b63fdc498892b1a0233fc4b58947115a2b7c2df80770a4629943d7848b070e411a217c4eb09de30fc4cc42e580ee35620cac1010d96028c06b89e90d861ab40ca415182021b2c05180d713d21b0c3568151032b271c4e28ff912cd054636186cb0146035c356815082cb082c61f415193d22b4c3c58931115a054403b8fdf13bd05464f48ad30f16254c0a887d3174105464988b930aee36cc06a410193ea035e36580a301ae177c2378f6902a205948b786810ae6075c70283e7001e0adc3ac904d00ca018483d876b1ede079417e91db072605cc080416582a21b2c05180d70bbe11bc7b48165198615dc105876b187e14941ba819482cb035c23780a30d961b0c35689ef15a6277c79e898513e625b446a878b0dca24c44788b9306fa3ecc06a41518d96028c06b846f0d861ab40a8830913e627bc56989df1e7a26144b689c10f160d6c3a3828f126e01a43f892c902ca0eba0a8c0d702a21b2c0518ad308de1ab44e889f3130a3e0449888ad28ae27020ebc5111875054606b846f01463da436586c302a2082c50e916f0d02075c1c98b7283af142c04c801d09d62b4c2ef86ad06ea12a401e84a308ca0f344f98791126222b4544415199861b2c05180d70bbe11bc7b48c3f0eb230ec1ba82b7001e054470286810ed203640cac099095200ec1cd80b51b89054631a83bf0eea0b942b340d79ed2035c8b284ff0ade054206bc46f01463da436586c30d5a035c2be81950eae14142818527001e075c21787670eda238c3e087c3209e02dc5fb84c9072649a2217c00f08de028c7b486cd0d961ab432081970316217c4f941d792b627ca0cac0d7103611bc3678c3f0eb230ec15b800f07da38143b381950e261a6c2178de2832b233c3e1847b236d035e7b480d70eb2054661d8d7d056e075a06bc6c30d9611bc0518f690d5a1d5c2828503001e035c31a852b0a5e1dd418489f312b605441c98da682a30dd40a88195073612a20cac7570f8e0bf493484c91fa1035e40d80211ed20654047830901ad065628185050eae1b0c40d846f01463da436586ad12e218dc2818505001e1d5c4f989ef12b6238c05b81ab131a0df41c98d6d13921dcc1738195042626144cd90b50f2527261c98769209e07244b689af12a6376c0098931109e305a4c6c7c30ed23712471c03b07361f0c3e3876911c5256e37287150e2646dc020895b01e2316a4b8c00f0d8611bc0518f690d9a1b2c356876f0c82065c0c4818b13e6217c37287150e261eec02082fd25be256e6b688d593de3d2c4c2485f8d56120401e84c902e632ec1ba810b10be16ec09a8069130a454c4cd485f93e62614771899a903745bc340857907e600747af8ae88f2335b49be87908f5328c44c2479389b60d44439885f10ce24dc163879300d216ec2a1446f855611ba34fc1b50329184e40d913888df11bc3ac8a110d9e1b341818f3920da41c46ab907b00c2356c0078b230792184c1cc8a091c7d184e11380410e261aaa287c56f09fe384c31a8d7c88df0aac36586c306063ce45d44131a5ba2712051c6cf0022028c07b846f0c26143c3d440d182620342309c0f708de19a400886cb0d862ea2237c6cb13e6028c35689f1067b1d8448d8b15237d03de05186cf01ee140419e918881ef1ab436580a301ee266c4c289f312a6270403b915281ef0044051936708de03dc36580110d8627c43e9875488df261436589f30146266c3568fa281ef1b2c36180a30d5a03dc309875b0022284c23793a32669184e4cd8fa3130903de36189ef1ed203dc309801913e1184e28089710afa27c207bc0f70d96028c35680191392283c4c6895b00ee235207bc6cb01461b3c7b486ad241e0cf44f6801113ea004423789f30dce03dc49e8b151bb503de28087ad0bd22f4407b8eba8a1f0cf428093de88df30a46c389a4867b140423f83ed030104061ba81348147028c287821e814727c44d9846f02023da435680a301f20d0c6a880110d5a0cf40b0869f14e2184c0208507166e298a34fc5bb0022273a19ec34300221ab419e833b0d3e1d5c2db85bb139f1d8448d8b15195e2c12051cafd01461e32287cf6901f21b3c28749b38d9627ca287c501241e16dc23f81df94ce1d62080cf6901f2040462d8d51026616d423e92a282033da407c850d14ce1b3c365935b0202003c70e81310a1e077a237cf6901f21b348398d511a6d04069ad8a6f08fa16e40938101006211bc00749ad89da2cca4c8cf57008110462088d3493131d4420584ef116e239ca238abb0a9a2e2c32885ef009a099c40f40d9815e0c24010852502a603624b8c08f0baa14f24aac5030bb6336c36993c504362f0c240492f81224c1a494ce7b125e410c351486d944e0652434c0db06d629b46f848638cd237222f1c7c90edd16265b882c48ac30c2405785610eae2e9450e4561861215dc7078a1b0b12178c2b045898aee286c2138e0f02c2340c55182b5056e16222b0d2ab0ac233d2419c1610659207633a8815883e2fec50e8246900b02447bd47f38af2030a3e7c57d1251091e5178b56838b19dc1838d0b1876007c7948bcd048e07123dcc12f049a) (ReplayFast.packedGroup 6 0xacc0578e0120f6089495181ab253645c2105c56f13de236435789eb0416277c283821f0caa2822105c5770ade27042b985370416261442d8c3f15de266a29bc56f13de236435789eb13ea14dc3c2857706063e6c50e8c3f133650a418189f51c5238f246cc9f50ade270479a85370f0a15dc2b9878b126222b44338a1f11b2277c2778d590e0e216c3e98e291ce1236646c89c0943f3cd429b878b1266241c4f78c0d12d9236610f899b194242d44c2885b214914de2b785770a6e461410f93488cab141c2b780190caa462421288d88a6f461400c85070389114654987d308a10d8637d86a4838b287c0e242df86c23bac7a041bd80fa06f4792853f05b20fb493a407d85b614dc16f400180fa000454a4b8b9862309c5b0446187e61a042bc846508c213042514b758cf22d725b9cb89043d2c7e3bf86ed0be22d1a2d6d14523461d02063c2ab018d14de2d6927486df336c1b785dd19b62c7c0de853705ba49d45b8c3ed0c8514de66d81bd0bba2c7c29b864295732ae41664b6b8f821f0c1ca8dae96bf378410f899a96b749d48b241238246002a5acc5c50ffd2d5e3758ee084ff09fc9a74b378eb2243c692805b250241e2404cab110112cc61ed840b18ea10e438f862a92c350544cd87a726024f543578fa5133650540398961126e1fc49be8ce0962f19dc5ae4b05856630fc81489a320ee089453a92a300824b7c67a4af3981a24e649c904095d34c0c3e2454b89ea17bc050854a95cb16fc03d445b8616201220bc41708b52b8632882670c9916761c3859c95bb0c047b24aaf8ade0c241818be4954713bc5454a898b8a34e253fc4f5144529f63b08ae12081198694f8b550cc129c62b7926080bb17dc87c400b8016055c254400b80ba055c00546f196ea1bc47eb448da2ea0bd200ac027092a12341e98d150029298e0be81a694c31d7458b8f3a948b17cc1c387b0857f18545a28b15110e2ce415f878c945f0d6c7f0490986122422513c0770e8d183e3e98dd2838b183c0e24a1f860e323250dc7c903a3331c0e84a0981464624169863e93cf0c0c15582f5156e05748eb49e586060aac0f082f5156e278e0ae80b693c3360c0074285850a133a2d2d189218211fc2d28ead0c1906fe0c481be93a719a454d42478cea141c12349cf8116296a4e4c0130fda2b746fc90c8933317d459840d98aee03624c6c1971709262e3408b6c93133d045c5497181662aa2251c4a316d925ae06d8a7d20b9256e183887a92af13fc9a849558afa1dd24a3d3f9146105e60ce8179086912f625e825d100d240693a82dc83431acc0d08e44806b13bc3bd85970b261564075803508d514b629681b51345238e2e48075184923763b0891b162a171c4558493195d235687391271491234e3598357034a3d0a467c38719d1217e3778faa80f72bac03d8fde90ab34543178e150476414a40dc2a500e20b220bcc74b0e9e1d4c0bc43d3910618b4315819d07a51e4e2f6919a81df02c407780668f231f243e1473b83c21c9e4d187588dd338dc67940d98ac20362195c07506551a7e00888548d1f396c95446378c2a1ba20f5c70103d5060628081808c6b42d47044589a4ea4bea2bac507148909ce3868bb883ff09cc0ff4567856a2ec22aac2af0d3d149634789548a1f0aac637450b8df6366a19bc33714cd1416159872682130aac65141058e1a1a8a045d2b31cb5003e045800e81eb03d400740ef81de003a07dc0fb001d02ce059800e810302040074085810a003a041c083001d0196032800e80bf017c007405b80b6003a030c061001d010e021800e8017002c082400980120422254c0090209042e004810a816f002405b419183223082245c94d12a23f844ae43998556064465180af22b60e6c1cc92b11b5e4a2c6c181e50e76003a0d5c41b0aea15a20c8ca1d0eae064417c818f05ee46dc0d58f69178506ae3ab819105ee0e6c285801107260be450e81ab1b5e46dc28488dd031e13fc016850f05ae122c292841b0ad215d482684a90a0a177a292caa507ee368c32187330ab5143e3ab819105f2287417b91b70726142c28488dd031e04bc16d83750a0b1e14217448b9ae2082a217c9b31785064650e850b0eae004405a842f072645740c79207032110be2178a1d09fe02bc7cd899b015e13fc4a989c11d4e2612217c555143a13fc0578f9b13e2234c10543d78fae1f0a172ccbb13490ade27785bd07ae31da100c4ef0b7a122c63b40a5807e00ec306820081331ab436580a308de035c0a88099014a3cf44ef40a593822b4c178868313e61e2c4988b15115a0adc05c8f0b0a3a0f34320819713a2277c4c289ed135e0d6c4c480a4856f0bc442d851e8133054406b868308de028c7b486cf0d961b0c410857315a632fc4f9820b187e35b400f83070bbe0dd44c2937d0eb20a7c15b8099095200ec14d8211032e16220cac56f1041054606b8151187e1a0c23786cb0d5a30ec3ac82b7001e0fb43208197130a27cc4cd8ddb16d62ad20a8c0d70d0614142818d63001d04063d68ea32665035e36186cb1ed2035c0a88101014627a423786ad0fa6143c9b389f31b660acc61f8c510a0a003c688893d162a1ea20a8c1010d96028c06b89e908de3da436186ad02a228144f39369260230fc781890115be41043d789db06fa2dcc50e41518202028c23786c30d5a)))) (q (q (ReplayFast.packedGroup 6 0x79c0508b49162a1df41a8834f0f1d014658a8f210efa0d443c784950fd208e40c3887105420e0c26d8b8302f6045440188f301da221c2c7805081db08e483440518fd22c5479082390efa0d443c78495100621643f2883110e20a84744805101da00cc0a1822c81431df415087e9162a0d443c78f21092a1c2c443823916920b1c28b8e8f0fd22c5479082390efa0d443c7849501422d620c3cb4906a232d40c38871162a0d44000877d1dda1e3c79084950b8a200c42c82610b1e210c15082bd110e18940f38de0830f061c2898b150efa0d443c78f21092a3bb45a4940c830f0c8c58a80011e421abc3be8eed06a21e3c43887e9030e27346bd8207022a4934130817b1fb2215a103cb151e421abc3be83510f1e1254776887105421f94401870b1062210c42c88870352098402883ba830f1fa458a835110e22d2415082071056214c1308187058d0eee0bd9400830f2c543be8f3b06a21e3c79088710542145c038888701da050c26d8b830a9e061a191cb150efa0d44000878f1e4212547768b491fc217144e687ff1af632d4050cb150efa0d443c785c51e42125443882a101420c8a116c22d09b509863be835105420c7c926826104590c8e385888682c3271c35789c28143163c27d817b249900061a88b1506ea1df43c78f21092a17145a48ab504721ffc40b880310b20a84163878500222b4c0b089eb0a2602844f886ad10e200047938a97079a0fd41f683f315de26bc3af821312420c8c44c858f14461c2c7408013077610ea1bac01113bd058600889df162a1df41a88f210f1e239424a85c50ffe2d243be835105422f848298c60814302841ba8b151e4221c420486ad0efa0d443c785bb02c22092385c239252a18920b0c7cd24b6219437e87c306fa058426d82130d4e3d4c26490670e1510263d98b150f0a10221bac3750f670044050c0a113e90dd61ba8b150efa0d443c2878f15a62a5c293c3ed0a4e4d421baca810cf627bc58a877d06a202844fa878f0b761e140088ad31cfa396c79084950d5a0c5415e837510e22d241508eed26a245944d180a502ee1ecc18482c7069e2a5c034880307ea21645778e890426063c10d80dd063a00c41be8135157a0bf23d9c9a31cb600443d98bc315de4aec1fa82f50312190a3d9c213031e322c18e454f806603b2204cad3189d02864388b150efa0a846ba83831f321ab426d8b8304261ecc43e8c8d06c202844e280190c2a309c4df40a185422c547cc8d750d5a21c41c184db04261ecc6468b83022a125475080a10b163a3a050cb151f3235d435688710706136c10987b310fa0d845c180a10c422d243be82a1057a0c545838c6f1d6902863d980a10d1229c2050c7b30d120a8458a8f991aea1ab4438838309b6084c43e83611706045424a8ea10f4e1df46d989d11d4624fc5c988e912aa498c4f689af081643f430a8ae10a9e10244a880a11491323658a83510a263f844ef8361003121f63d9871d162a3e644388383170604546ba849505423a8476c47b3962a3e644388383170604546ba849509b60a847508b490efa0d44163804710061fec4218859105627bc5198cb502f606a47cc811507060af418a81e7282a3b24116887d00661bbc56f80ed0b1a1eca637c615184f163c44346258c4a3c52601c5c516312e4650e8e5295ab0aac8ad8ffb1c012a461a58b189413514419f49e9802227d24c8c75721a228724c1c75d15aa1caa4c0c619054e203a4acd45f0f3920563f287ff10621f841da8fba823331649e682f6818b046408e80c48f272a4463d44d5801a2bba169c24d1e6d04e62e682d326c9034e28080110eb2063426a81390a7e1f4c069876e8d3b03dc5d486751b7d19569b086f3070a426a307c6b90caa151a245ccaf0e4624ac43a85970d5e32bc4958adf126222b43d687b119061bb40a18a29113a122c24283d508d5122e84b8523008e220a07bc68118de03dc40a8c2682571a0406b8c0281ef31bc5af86810256006410f80f7141227645378bfb0886183a095cc6f16be27d4095899b26024de49968073130616fc3c9412b96be27a48b78c6f0d0227d461f82b30a22300c70286ad01323da41e683e701ea010c0308505132204dc1c8834106761a741a1812b0fc6058c20085e905e22e44245898f1302260c2df8a1e89170bc424587ad190625625c8c9cb137a323c3c6495997221e344988b93191a253c4ac85510dda207a646c8ad00ee406468785229723276c4ae8b911651122e49f893d162a1e3424589cb2032276a637c68116be2ea2614d037007e3f42613c68101ae0064601c63f0c7a231c1f883e715dd2d7e3408c0316be306673086cb118e18f46ae86a896bf2d7c601c681012e492404b868117ef398436583710c7a3f441f883e7007e40dc5774bef879a2fa670184ce97a30f347114bcf812206f25e6c069018d2f2e4d183ed03bd2cde18182ab13ca2cda5e2c9a3187d2ec69c68018974b05642544ba185662dca577c6a50d52132c2404a95856630fc62889a320ee08945e184810b522a4a49cc9390e512a4e951833881971a041f98b0f01963a72512c0a1013e28aa0fcc1f9060e022c67b4a1f97de3b42419ccb310661e424aac30912a925ee2668cb2900b0c3c2be897b1009236627f8be520ce35f40cb8bf3262e179232aca25195d14de9b48a048357) (q (ReplayFast.packedGroup 6 0x1643c280110fa61a2404d8501228e498c00f8bbf1876266c00889f50bd21d649a882ab0a1a11fc4c280dd1b2e1b946e1409b802201643c287d3043e140406085e91b6e488c8b386c9043a4fc4353945108fa141402040598bd2016404d88651b66028c4cd821f0ede15e450440a3813601642f488651ce236aa04dc3370bd2026c4fa87c50f82319438a839c81370cdc4cd809b0f4e36cc8d08e270302028c92985cd158a110c8704181866e1e9c6d9809b13361e148d086e51c4e016432f81811f4a24ac437838306960ddc85987a71b6617a472787e886ef38e41bb8e63192d1fa63be8c95063d060609c8dd50fd224a40178477030104e60518138866f2e842f48336813701642f486ad13de1abc4f587710ede18fc31e809b08872dcc008813906e2006499b80f70886372a5b9c5e91b661f041b887131fa1026e04d833796e636ca04dc21f0a020cdc3ac40598bd2026c02c8687180e2a063e287c1072e1c245404c078bd236cc10f8a09818214046db916724461b2410e93f1066e1a9c50491a51f4101663c285e913de01646038db31b7e087c280875902a20cda603c5e916e71f143e083970e262a0202ccf350bd219dc334896d13d608c44c28b7300b236ca5b9c2ad16e5026e79a85e913360d2c6038db313ea026c1c1866f0cee19a44f7896d191627aa603c99b069617a461e8f350bd219bc33b866913de25b44f5828f180e3122436c75718ea102c3728b630d4a072443649b1935e26c44f64cb39b8e36d44d3442b80de460c21544218842341a10cc5db19b6174c534922d0431328e2ed8cdb0ba6086c26a4c9d89ea3cf4443445b8d161384232408d80360c2c046845a9927200c4304af783462bda647c35d22363532138c6710e0609c494b4b5196a239c46ec85790ade2af43494c8d9ba21a4c6e44c8b8d5e0a3c7f94c8986860d9c6bc8d0098e71bb45144c6f8566025c58287270da60784112911498c3082c9ae4bcb9252419a237c4ff0ade419c6be85e484970c3c23786cf0d9a34143868c890f0e3272106c20d003e092c2378d1c835f1a0c3ca81510c7e18f40d78bca861b45bc2bb8821004205c406c426f81ae2a52106c1bb0d060c34106821104de40f45f94c4f996e28a20afc39319a63c340af815b1f7130f60d88c2790ca309a617c4c90c19309e7b787c1073a1f1249acbc712693076361867f0d4612fc39e4c13807e00ec3064bf780da40ba5e7c7cd1b2523ce2f485b51b650e769c4839c856b0ad44794bbd86063faa5d9cfbd164d2e7672d80b320f52b3e0078d5723ad2aa61f98f5f23b9130e6178aa8882b1f3454c841509864a5a53cc2ad044a1c9a53bc57d061e2b3a52dca5b08d50e7698d839c869f29e42bc8141173e0d3c53b40cb812a050423080cb00392e264d18540970b1b9c5794b79849e0b720ccc4ff03312d6601f87091b610ac601782b095bb0aac56e43fb87260fec5474b17801e14f2567c091159e2f3a583c09118420c04567cfeb13452af661089e513452a9638786aa952f29049a84a818c1a01049b887c48367150c29f8cdb0366268a065c0cb08c11456048830b241a1452538c75707c9296e44e8a289483268c27f81e118e5287e048830b037601f250bc6e509bd24360da8b8483ab075448642eb9cb60bac03341bd89fe024418085710379278e92589a2937f15ec2a1497b82423a3a060c97b0a02030423f8ead241e08749cd82511f2925ee5338b888e470be417b81c90e45254622b90f50ff524d66fb86831011217669389c48e470df439147b793f205044fe47238f6e445a278c7791cd617b42df87b1190629143f388a109e230747688a1f116e0f545bc44f18c2a17b42df8779081a183c23587230b261aec42e893509e1247e2058c1c920341dc24d84d48217056408548f385f2278c17a40b7956e444c1cd80b691b71aac2648b248fbf2254209431d801a47a2089c31d064a044c74a448b8b7e13bc3bc86af09150d3e93a87570af602441a747b389ea304a125c30f1daa19a45ce816f0fbe092c5768f4f037637d415680cd266e47dc3d98d210fa521f63e187c1239636ba2b3c3050acd214e52c8225273d09c63388bbd04e22c72421c2ab03b64a4417f917482632814098932281e3089410e80fb01e211d40184833807a2a4a3f7c2fd05ee0c147ea47e98cba4f2c19a891e8f6719041df8aa48f2b1c3458b47458cba25ec419470b805e398a36fc2b314b518962e38dbc8b1f0dbc2a083f507da3d6c48045538d0a06ec16b8bb324e9153e07a80308a2f0bfc20244dba282396a202c6850e890f968a681ad13450eee010880482e313fc2be8e11187a05540b843898606354a1b0c3e50a710d463618360850b39841428dad0d9618f41b88bf709324cdc66d939c850b1b7c3ca40d397461b2c73081410f920d4460c88c7050a290406980f705850d46365863d1cc2025c9248e0c850b1b2c7308c19118e29041c486cb0c7a198c221828484db1a9439f87ef04da0a621a7c3e50a7d0d3669989d68647014457d426184c217142e1880284c31e3c3c5835f0d72200a116ccc51419081e46d892b0c5a1e340cb834325e105ee3ab853e82870c440488f652116285c29f84050aa503b6341874481432b3c3b14051800201440508b4906a20a841638979069a24540c38b150efa3c846c5878e8143) (ReplayFast.packedGroup 6 0x149c4f686690a6624c4456851d079a092c92945338cd21afc591870d1a9d149e2df84ef17b6247c45b8b1515161e3c30e835d0a4d0b5e1878f35172e2c0c498878f0d7e0d0c15682d7036a363a06bc55913ea16fc27789af1e6a14cc65380d713d515662c58f350a2615644c28589144e254a2c4c5bf09de26bc79a85570f0a1e9c38e87d306120c3487085308ab31e143d3871d0fa616fc27789af1e6a1564619820b194e27b443189ea8ab31e143d3871d0fa616fc27789af1e6a329c4f5855913da035c105455989de3cd42df8ca721c627aa2abcca713d514c610589ec8a4f13bc5758b15110a43c428e878f079e04743ff87fb0fc2226c2ac420b935e311c4e840d792a61e1438e80d712da149c0c8c683060e38f206bc9af0a26254c79a871d03ce064433489c91266082c0088531230a035a105c7850fa6082c3b741918a2600644ef81e712a63cd43c2871d144e26140c88c608a6700444ef84ef0a263cd48c289af194e27ac298858300b20c0c0918ed50f1e34ac06a45278022277c2778f350a2646144d78ca713d61c7429989f1041a149a299c9df09de3cd42899185194e27ac3af8c7712360f345ec8b151a5a2612298c9530022277c2898f350a4f289c4c2419186060642094c12902e914363e98e42898718544738903127a1bc49b087ad0be6201c606828f1146307a1cec21f073a1a744b0449d81f60cea237c3dd0b7a302a22ac93d110a24fc45685c10a3e04442cb4443948a320c514441583a648c21d5c9cb15a6332a1cec019060e29ec66287d2871b279c2c443798af23422171c2e30eb10dde33485310a66494c70e80c717d10b6e37d91c6856315fc877415f82be2a02157c011055630841578bf305b609bc097839322ba2c9c0f2800b18b50abe795828122261eec35586a5093a1b8a140c18903c909be155801117e60b6c0979317273e0de483687130486457c354420787264ed20c0c7030502304c20a410f8f9a19bc3818b53021e2a642ad86090aae1982087c7cd1639026e27f856f00221ab404d87130e2a01046d784c318fa419c5f291070562360c5d391e881371ab40088bcb0136030624d86a2813724a42374099855e434202cc059013636cc4ef87cd0ef602644b689ef018224c408789eb04621abc1038984821f060404d89df021e1e144e885eb0bde46142e285c3018224c4440809912da01646d987cd13de0a3c3bd898506b63bb451883a70ff61ab4403837f152a266a0c0c09b13be03044988db30ef60604103c1230f19060604c896d0136043c4e8918514ee277c2f585ef0b8a170c060888100b236cc3e689ef051e1adc3c487fb074e201c1be837f13360aac53c8bb2821f026c4ef877b1b6603044988bd7130a035e091878e8183016404d8db30f9a27bc04c896d13be1dec2f4810f0dca1f1c1be80d711e226140918059013636cc3e689ef013225b44ef877b0bd2043c37287c706fa035c4788985018206044e885eb0bde27b45ab88ad051e081c137802506ee21fc4db83ab12a6045c53b806286ef1dec589426f840e0a3c52383a70d6a1812103c28f0d6e18141d340d7813636cc06080990bd2060406b810f0dca1a9410987c706fa277c4e885ef00b21f344f789ed16ae25b4147877b230a16342e185c5148e0d741d3887f162a21c47768321130a29e44cd410f93a217a404d8db3013203040c089ed01ae277c2f585ef11d225b402c87cd13de0a3c3bd810f230a170c2e2898b135e102c32981cd100e1fec1ae86b71a010606334870d1a361f8c6a7806f0d46232c35592551976479a087c10f0136277c0608db3013225b402c87cd13de0a3c3bd820702460602103cdb30bd20df468d92850f8e035c38a80411842444c6ab81891be62ef42978642821f026c4ef89d10bd617bc060862111d222b404c896d00b236cc3e689ef051e1dec3d387850bd226141ad88f117ae0df4499892b126e346c483886f0fe227b460683af171e1adc35a87290396043c0e68ee706fe194c4cd826f11222702087c80b100e200401c87e10ff621dc42c82a5021e3a241c64181a7260e9a060c09912da026c4ef877b00b236cc3e689ef13d608c44c285e901821b943e3837d0302322a0d7c4550a85060604d81231b65030604d89df013225b43bd80591b661f344f78231130a0a3c0918c48813303040c089eb0d0602644c281bb040d026602c809b1b661f344ef89d113de17ac2f7818113d61dec04c8873126228bc7768bd7138216342e185c5035e1fec4cd880706fe2e0a04cc8ad01362744060818113d61a0c04c8820866f04940054099813218f41e68527230a302c4e04207813218fa0c0c0c113da079c04d89df0ef601646d987cd0c2a06044f789850d5e28cc1ad893112663e0c46f8907167243140ce89d111d213d42f78813210a0a947ae8650830303044f6809b13be1dec02c8db30f9a06040cb8123140627ba091c3430696031c4cd8393151e048c5934181818227b404d89df0ef601646d987cd0bd2274427a85ef0bd627bc35782bd0c2a079c1558bf326e6081c1a1812f101e1e347c189311266202c46f890710822ce45318785045243a473983788183026c3ca8db2814701c451f409b802227d404d899b00b21e143e980a30182138c84140c180222ec46f040a3802201643c287d30146331400c40a3860e))) (q (ReplayFast.packedGroup 6 0x1a9498d84cb2291122e4d185390a7a0fbc04480308857268c58b44098a5a163c29a8642873b00e443c405fa2ca1f1c352833109fe1a9435192730326441c1f6805f0ad50e5630a8b6315c2421219ac3dd07aa2d1455392cd01450cae344914686330e5c1ca80410e121b1453584c90d4e0c9c3cf42d78e422d5c09ec3a7027a0eba167c3510df616b214ec35f283109d60b683ae84e31c546d7426f8f9224d2125c08f1ed1091e8578fdd28a908f62b68e8284571e1415e895b1bc1083e1fa83ed07e613fc00881510eb210ac34f420d84561fea0fcc2251a2e16a426a41ef948a299440341c5a25a0ad20c8c5ed0c2a2acc45a88751eea4d8487d90d30b26103452d41878b4e0cd20c2c6a523461d0a0afcd17044a2e9419f412b999a156c6d78ae881ef0b3c2138a1d258a15aa06fc70d0eb2346c1678a1c81b316bc2b081c481af011c08880ea80c7037c06b80d90a26018c07b87850321048e008812a80c700444ef8063130a035c06f86811e6a144c158885b0e8d018e06f80d70d0203643c28ba90a26035c06f83031ae20fa402c868116fa2f0406c862113de10cc79a801113be46140918fe1126224cc4958937115a21d43f88c0b00c6164c2cb83b5090a01a4023811107c22fd423c8889111e065c4b6882b00520a3c35b8289047a0ebc09e831901d5037e06c89ef01ae3cd4289878513d61abc0af868d0cea25b400c89ed1b7e461406f830302460a3c3c58c4912621b9446f8c211672065c5f9826f06ce3224429915d02df09d40f240df8a26035c0af86750032277c4f589ed230a037a0afc0d913d6144c3c2815f003227b46df89df09de03644f786150a26461435780d71e6a037c1818b7d056230b45e089530f16425c02c812312620f544098f8311be2e4c59c8abb1c7605f451240df81b227bc35780d71e6a261406f908d0ae6261446f8c351bfe25b206fc4ef01b227bc30a86af1e6a0164519835b232e425c15f893112563e0c15182a507aa239c48188df10ea1f84a2e86370b2e037c405415f81b227bc4f586af01ae3cd4289815f230a05bc5e0857f12a606144c28b6917bd061606c89ef13d61abc289815f230a035c0b785730afe3cd43c282ab060627943c58931115a018c034890f03f211420b7c15f13be03644f789eb02de01640c2848b13e906164f580d913de035c79a8b7d03f22614118896c82df036406b8785259e14320afc0d90f0a00444fa8513073a035a06cc0d70a2603640af82470031057e06b80d90ae61a1c658878512b625b46168303130a0c2442d895324ca1dbc28989df230a13bc5178931115a219c29188ed079a065c0d18f610e6a27aa06cc16f13ea1f3428980d90032277c4e880d70d0e2bfc3b889530606057c4c290b5116105be06b8687056203644f6816f13a2144c00c918513be0fa402c8f3512a6466c513899b130a0ab4181818509e2403468889eb06fa1b0c5088fd52225061649f893d17262a2c3248ed082df0364289801901ae05bc4a98513230a277c02c89d11e6a289c2d59041130a0d0c49f88ad179a018a0b7c6870561036606b868701b227d43e68b5302de111c0fc827082df1c0c6ca40d981b2277c28983e900b2274438e8f3509c6261451381ee81b3144c02c8011043e27d4271899b041a261206bcf350a2605bc4c280d712a6216c06c89f5030e087c0c241878a261d1c4ef40d98a2600440c340d782de035c4f7820f0f9a036433d8dc881b3144c0b780d713de083c06c8011230a1f344d789eb049627b43378dc8830319bc0c040d98f9a15dc3bb80d8841f02e4289878513ea083c2bb895b01b1083e0b780d7130a144c4e8805907d207bc10f899b041b102485441ef86b63cd428989df230a1d1c74c8ae50b5601c41c38385116e39b440f9010830f289c4ef4185901a266a0b7c785030a061c0b7866913de08344ef80111751061e0c285130032277c10689ef179e0614289801913be08344f7867b09de46144f689af1e6a27d40c38953060607bc5758b15110a2a2c8788fdf0a3a1e2c87a878f10a21874036823b102907be18182ab0a2600644ef829d12a627b44be89af1046213449e8a65148a083c4b6907b013a1c14009806d060627b40f38389173a065c1d88e0b03dd0a762c18b7c830f144c00c918513be02e45cb84e500f622da0c2c2bd0a26061c00c89ed13be4614106829d13ea27ac4d786150c1e13bc28984451e6a1c1c5e988e1030a22a445686bb02fa2b7c4988a65148a43d44a893af0caa201a14ec9af13d6092c4f784ef0a2611143e6829d12da30cc4a9870700262f4c457832b0d721aec44c80291021092e4e880590ff9061e28981870022277c10689ef0f9a0b840878b53061e160a0c3c51313d627d427189ef041a1abc4ef821f1942266c02c919c81af1c7479a85130f0a26141ad80d713d611141188a330d5e25b449888df10ce092c31587d31b7e1d443aa882c81af261438e85130f0a035c16b89df0022087c4fa87d3133643840c3887f1d960c1c4b640d7930a144c00c89df01ae28bc4988b93061a139602c80d485af15644fa820d130a28bc49888df049622b406b85bf0b161394186866917de4b52125c9af1e6a27ac1188c9912da1e544f6420d8b7e13bc4d78f350aae035c187871d0ab227d42df84ef0b1626bc79a8513041a25b416b89d100b2) (q (ReplayFast.packedGroup 6 0xbd4186865705350576064816501ca0acc3ac806512b219d410f82f1012e02a44ef858319721dcc0ae8c1513ea1dfc186829b0dca195c80f8c4a861b352c525429b94d229b453986a282bb087c17889df06fa0e441c7839305ce01044fa8db30e1e4034642866480cb02a433a8021043e144417880970282277c15987c90ed21d9c4fa8db30c161dfc08c82f905ee195c32c837d07222d5461b8ed3197241340b9900d127a22140328a371a7e00c2032c02d06da13a426984670792164c03285bb026904661598061078e0f240ae80ad1d823afc17986a302321b4499d415d813a1dfc65c8f0523ae312c0ae86e5067629b435140e5828202a410f80c905e2277c15987590a220a6c83d876912b216ec186837d07220e3c1c9804113ea36cc3bf930f127e24f44a089451726221448389ed0b2e2744699840d01ca27ba186c2b305fa3f540f28a370446411214dc21f019214440a0816501521a4c03083c707860a6c13e83090eda49943b491d708ba256401e8a5e8537087c064851100c205940a080a907220a6c64691d684fb02a410f82b304fa225c11181e48537087c4ef87c913ea1dfc0648db30a2201841d8814102ca02a4349843305e2025c159837d07220e3c9878041127e24f44a0894513de12b4442890713da1b9c104896d01ca165c2cd84870b8227444f5846b15e6226c5f140e592da1b9c256837d0efe03741358213064e03942c985bb13a21e943568af284d72f0c536833e81cb23a44b6828f03963034244846b1142227400380e514520734135420992ce25fc4e189bd03460f7a0b2c0c9012e02a410f82b31aca24d460c87590d961da43348fd505f201841e483c318d1032604b80a9043e03241868c190d020b2a064c1650ae6207404b81410152087c0648c3f028216ac50e8225226e4a8c48082790cc21c6a064c6d314da071c61f8a1d0a1208940d98d17254608bc179841b0ad2134446d40a9860e42743648141012e08244ac85310ece02a40fb8d0b197e007c064922b0f4a00ac62b910881930dac81e910881531b243c28209043e25642988767056602a4064829b0eb235944d98d1300c10a6e36480a921620324782809d0412087c33089590a621d9c04b8141213a0c1c4ef82b30db20df42248d4106760a6c8848a6914da114c22c84dd0956010423a80b08db327d455f89d081931b2410486df0cc2087c4ac85310ece277c4fa877f02820c1c1598c0505ee07241be930f127e23a44f680c913d62d844f744dd8f4a0dac534903d221213742388453095503263c280c881531b2410486df0cc2087c6d989590a621d9c4fa80970282427418382b30b0602a436c40c99366494431e40a98f0a0acc064928703a60bcc6a0829b221226cc05445318d92082436f8661043e27d40a089df1bfe059429889ee8db3277c3bf830705ee0df4207930e82cb025c0b2444394ca110a364c9f30d3f018c4e0469d8d3a27d40a085bb0b161a7c3648db31c4e1dfc3d6893f11d226c2364c2b318a213fc833916712e11a7e36f8c6e8d3b16ec330c7c912b10d8666d83608c833cac117463b85560be4896907a8b1f15042c783f50c764e72299d3b5055a33ec36185330d4603c459d46278d861a9463f86a3234a4b5a27ccf5d054a13e21d9c615242a091c0d282a50f562b643ee83b316c90bae05782b31c1e15ac21292a51c020bf467a80cf05d603ec728460f83c2243c50e8b1b010518163a786271601002e15683010726143c547800b05ed17360489320848321a43cb82410d4916be11c891b1692246471a87fb254e18540ce8e1f101d0c6637e87cb06321f0a2d6c2a50fc116ae50e82251785169e1178cbb044636ba10cc5dd043116263658ca3036a4e741fa8e2289a3134498d8610884746dc211866483531d7c49287f112362d2401183591c6a01e455c875305460a945808c2507b60f3c08d87db075e20f414781a88aff0da41558ba7143a07841128baf152515de5e18a928ac344dc50e44a783762bb42cf84a724bd156e40582a90fc115660a3814b1c75149e373891915be24843d193fd0a4d155ea118b008a9f3004810852109220f543fd87e1054a38d2299d07307ea190c0da82d5171114a661f866d1481149e373899908162122291c16b023e2eea245ca7515490d864d18361091514561808b2f00ae3f8a19bc2b315260cdc1a044f989f2221a26ad10315dd03c6111821d01e20104238847b0a9d128e35c8a4688cb268c590842a8673185437888d4811b15ec046851484fb0ce41a0836d001509e6159827904fa141419c833705f9112e39487250472123c523424b8c3a1f820dfc76112321de459988dd149106ce15c9230831b28742b5408b831a06cc0458758831b06cc610866b07e61904702818d0eb206ce51a83f3089619ac32084d5037e470437d87570a4619ac51a84d50366007412585790625092e1f9866b1d8d06ce3ab824b146a0fcc225866b0c8213540df91c10dca33bc4638b6d0af606cc2a185bb1c3a1c345499301193e27d49be85aa849719ac5b6824b0cd62db451a83f30896190426a81bf238214a42938cef003a128c232452787e61b64396808f17d5148e335848d07e6112c335864103b607840df850d93463082278c2f322e91396335841f143a02d405983e7188a0f2a26ac3f3134606d432044cb8d52) (ReplayFast.packedGroup 6 0x43043cc927505b105ee49f894111be241c0d0942102e3135c7744167a01a17b449f845511be22b45c981a108de14843ff8e85214d05964e8806513360e0c4e090e1088a41748f085bb13be4b54542900c829b037406880651435034606e895313da03443e48c3303f10346072895301ba053406889af0032277c4f6896d028227bc032899b13ea1b9c63d820b127e2c0c5cb414d81ca270400c89df09de01944cd878301ba05044f7896d13da254c187828f173e27ac3e4861513ea0e0c3738c7b0caa0aac101893f127a250c4e88db311d2204c4428939170a32443918b8f039643ec154848f0d6602740718ef91eba3a5c0b3814c81cb03744a980e5077629dc36e834e81c3038476540e592a60374032899b1bb21f246f040dd92a601944cd89f300c627042be80dd12da03944f681af130a0c2488e8ed513de249c4f540dd92a627cc03189c10afa01944cd831122a20cac3e7887b13d627bc4f693430d5e24c446f9187079a0594048817b01b9059603189c122a227ac3e789ed00ca266c77a831109ee274470880af0f7903964a989f300c627042be8065133608241848955035e261407289af004205c402c822b0f9a05944f740e580ca266c3be89530d0e33944f790c701c906be4aa857d00ca2014048892f0042031c8fd81ae8413018c6ec89c083f3254c32387c9041222dc47381f91dea4bac85880d51f9a26c2104c7c913a22d145758b4904123bd497590b1138211144f591871b82302a104c7c90282191c0088065133625b449a8b9f13d623ec4c241f98f9205043238dd9101232320b2c9d10816191c00889df09ea261403290b513361e0c4f9806300a2270443f88b70aa202740b2915113d618547b8934282cb01944cd896d1d920c24052837d1b89057e032899b0022277c3c189d113da25b44d7898509ea1fdc4f5815f0bd201644f987c9184d057e205801113be13d4032899b0a9222dc028826f13e503ee010815f02e203ec4c2415f82ba1b2207dc065133615bc5f283cd041e03ea0aec7c91985050e0a089f30d3e050c33d8065133615bc1228b0f02a30c0c6f04143828227cc03189c1149e2614032899b02862c343e68de0828701944cd8aaf079a03ee4f6896d15ce27aa070c6e71bdd03761f2814281a3385c5af40c9844640a46828bc881530e9c147896c812f1a8c51084751afa00c2032c065220201945e280a9012e0e4c03282b30432345c1128aaa8153025c1c982b30cc202a41038d1718b60894526812525be2c9c1bd81f881532f1403240978566019439380a913e60504032800d012e0344112842f01922dda068c08b0cd22a5a04bc0d100ca0acc05489f313be27d43bf8097012a498c1838db305ea3444951893d110a30ec112869d09d630e4135409781a2019415980a913e6086404b81b31a7a430c0e340d1815227cc0a089df13ea1dfc03282b303c2063c0e9875909d6327c0688d11099624f44a086ad14da22144838d171aa20bcc17380dd0b36119c35586e513da1c8c4b787b681a302a44f981e10282019415981510e4e089426540a981521e140688dbf0f0a019407080fb152904b6269804081f7038403289f513be1dfc35687a912562b7c87f8065056627d402c8d110e4d0386032830301f61b1c83980e081f7019453c8bc325460cdc59340d181521e1403282b302a22a54393890d01a102a603282b30152022c3348a410eb102a603282b3015219bc39d8aca81cb26144f5894712d902a6054878500ca0c0c27187d31bb22c3455e40d180ca0acc0a88a790e4e132c2aa40c981f61c6a054c78500ca0acc58287591dfa268c1bd815e80cb1b2410f80c9012e050405489df02ca019406880e5025a0ac40ae879113ea27bc219877f13d626144e0896d13da389c42d8aa70985057605480970866087c0a089df06fa0e4c4fa8db30efe1ec449f893d115a23a44f68e2713de08244b681cb13d6261419a93b6825b050410f89df02ba0df41c9812d13ea27445ca930d25dd05760a080a9012e087c159879113ea36cc71389df13a21dfc62587ad013a24fc17b82fd17260c240e48ca9136a2e2c4f640e5843e03240eb80d100ca050405482b30dca03ec0f280e5025a0bf444b83090b061d642f180612636475a096c21f06fa0e4c4fa8db3081e1ed2072c21f01ca03ee1c7827881cb02a403282b1003a0324372821f03ae034404b81e501ca0df41c8839319ba01044fa8db3098a1ed422f893f079a3d8a072c2b305fa087c13c80a900ca0ac400e80d1019205041598f0518b60cec13e8a690eb201842ae83c307c63d7c98d876b036103460328165043e03244ef82b30eb21444068811913ea182c3bf80e5121203ec372812d013a312c4e8412d80ca0acc3ac821f0192144406881190c1605944fa80e5121203ec38780a9003a050417b82fd0cb6118c3b58959061a29a425084a523e903ee159919f0cba2ee420c80fb00c20cec0b1836d02e90466386874481cb087c28882f1012e050405489df0f4e182c4f580e5061226144e0896d135e2bc44a940e58566046417b40d1843e032403289df06fa0e441c9832d13ea1c3c32e8401172a2742032c165043e03241788097028202a44ef82b301ca1d6433a8511004201944ac815d06120f1c1c8838f072601044fa860b0e1e046414d8a4b025a03421e3c9590566))))) (q (q (q (ReplayFast.packedGroup 6 0x27b402a89f500fa274400f8065133605044f9806300b22704061cea30fe624fc45c89ae812b015400c8065133602544f782631bc10256870866900aa006438e80d30fa501f600c807d1ae2025476b89c100c60b0c4f94095803225b4029807d1ae226bc02a89f500ca266c4f6809513de389c0708c7b0f26261449f819716060e2203ec065133601544fa83830f02014c00c896d13d601f44f68655012a27bc713828f18f624fc4a0894511d2241c3f88b67181a1ca41d68fb117c612bc0b48806812b05040a18573018501f64f58065133601544fa8383003225b403e90b5130a0d140d18b4f051e27bc0a0866f13e62c3c34f407d80a602e400c82ab149e326c6108a1d0a1234948968f2b175e444c55b827f1649015600c896d00ca266c00889df0f06015403e8b0d09fe1f343e489ef13e6025406889ea812b015403e84ff161e00643348d71184203ea03ec05500a600644b680b900ca266c03e82e1121627bc4d78013012a072460b884d169207844d180d921c21f244f98051013503664b68065133627ac47d8abd130902de3348de713ce133a04ac05500fa0b844f780b72362025205bc09d05f60be48db8e5b0e2e108a04ac9d100a6242c4d7801f003225b405c80651336153445b88bb117e2d243f68899105243247598cdf032e0f3403482b517ea268c4c2853f0a8223ec1bb89ea80fb274402a801f003225b402980b913da025446b89af0026102c0af8bcf13de03640e48ab7016e0274567854d00fa22ec0cb87ed2191036660b884b156622d432886531cda153430e861b0dd6289204ac9d113da0154032899b0022277c3c1801f00a600644b680b913d618543fb898501b227cc02c8095039203740ee80e50ee61f3415740e58af225944d740dd8556243c567907a81b300640a087c916a10156032899b0022277c3c1801f003225b402980b91382018c4f987c90ee21dcc06c85830d0219d44f589ed0fee2614155863b038a015206cc0191382018c4f981410f921dcc3b88053017215cc2b189c100c61b6c4f94095956e02dc1c6401f803e27b43a78053003225b4032899b012a27bc14780d913ea0e0c7138c7b127e25044a288e9120e1fc4326864f181a1ca41d383ad039a12bc247825f02d228a206cc01f003225b404a89ef09d61d2c00889df09ea13bc4e889c1161e2c343e489f31842261407d82310d0227aa04ac14113e6018c4e080950022277c3e684f5161a274204ac14113e6018c4e0801f003201944cd8de10fe6050c4e884f51762277a00fc01900ca266c00f826305c2378200fc01912da1d2c4f784eb003e19a44f5809513e60346118809b9842261204ac01909d601944cd80950f922dba04ac01909d601944cd81d116dd007e00c87710eea007c4f987d300c600444ef89c109ea15bc4e8401f89d601944cd811916dd006600f81e701a2026c4fa8307012a342c06c89c100c627cc0a089ef00ca266c3c089eb13da0064713861513be31ec277893f1282251446f88ad11d2204c48387f10e0e2d8415481e8812b02542b7887a8137007c0ae8011060e03444f5801f00a602e4032899b13e6018c1a589c10ade2c3c1bc8fcb0d1227b404d89ef0c2a347c49888df0c562ce41e688d881a3007c0fb89f300c606544e0401f80ca266c06881410d1227cc02c83070ee2007c3e68b8713ea261475180511279007e4f580d1028227cc03189c100b201944cd834b0efa1a244e8801f13da1dc41bc87cd135e27d4205838317323a8c8cd8b950d721aec49f893d1d1e2e4c43881150a762f6a068c9d1003e27b402980b900ca266c4f7830701a200444ef878309ea03744f987c91bda41fc3b989eb135e160c30a840b01ca42d46048fcd184503963e4896a81bb0c1c4e880651336018c02c89c124c626bc5ed88b7162a01449a1898501da27aa068c307003e03446df87d31a19034600f8065133627d43c08383261e24fc4748e270eb603444ef81f50272498c4d840d1803e01944cd89f50f020e0c987893f11d2219c18389ef13da274402980b9188e26bc346926320fe18d455f809d156e07245b089eb0aa606ec322401f8f2a01944cd89f5003e27cc02c8ea3127a01442288984803f273c148814100a602e400f8677060e085a029c0651336254c06e8053216203444e880e50cee1d543e489f50706044c49f900d18f63a8c4ef86e51a3217a42ba81871d9d044e06e895300a642c407287cf0226111406889d10eaa1f244e08677115a302c2dd814d0aea16920a6c9f500ca266c1c1867713be2e542008a18822703744a9805301ca019485887cf13a5039606880dd12a6014c858814100ca266c4f681f913ea1e041c18e27261e24fc47489b10d06454454d40d180a603740a0895300ca266c6bf80951f1607dc4f6801913821f244f589df196627d430a84ef1c4e31ec49f8813040642d2029c0dd00a61f2403289531c5a07e40e889ec80a7014c032936680a7254c06886dd0042054c032899b029a27d406e814112a6034436e830f01ca25b44f789d107d205941618781135e31c41c182bd13820a3c4f5844502ce277c0bd88a9115e22cc56f886f13022a3448388cf18f6217c0d0803910021b945148859106221ac10a8f5b087e1d4430b811302e2014a0bdc9df051e1e1460585210b76047c034817b18f63a8c37285e9242e) (q (ReplayFast.packedGroup 6 0x27ca037c01900f6022481486fd226e04140318011197a2ed43388d9504e610649898fd100de299c06587c719e216a424b80dd1ade05540fe81fb0c26116c2c280831a45012e03d86fd011244dc063810508ce018c01080950022277c3ae891b12322c5444288b5056632ec54780970bd20d0c58c8ad313a217142e189eb0c2613d46dc89af130a1aec2cd804b080610d451e408980f6041437e86a500c6008400880891cc6063c017806f176e19cc02a875d12362c5406082ab0c262b4c1de40c1969200044d289fd12ee23ec4c74001933600044c24089803201ec082806300422ed48008fdb078a131c21489f101121d7448d8b15169203044f5899b12da24544c240c1802249d48b28ad310a24d7c4ca899318aa31e2044c01113be26944fe89b912ee1d9448d8aeb16920eac47d8b5b131d01ee03d86ad00c6139c02a407b8d8e3514356806300421bf400880550112294c0958733019201ec06040c980c627ca044c0551a8a1b1c35680630042004404489f3018302543b0891b168a2c543c587a915a627ac04989ed0c2a244c3164097812a1e2c3d4861315a5022602a86fd0022277c04b865d0802022498987c70bd22d3469889d081131bf400880971a0a2a7c32e840100aa35143568063012a277c3508a6701ea27cc6218ad313a2268c0448067013a1eca04bc6fd0e66313203dc0c917560102031c6c517f21f2c5c6806306321bf4099933d06e5018e36287cb0dfa1e7c82e80c11eb5017e0319050807b2b8437b4021807a025c05c831901c2088c37e86c3226e0154351801113be1c740108397008211ec0ef89a300f5008600c803d012e038437e86c3226e1a8c078805f01ca3734321867d0cfe00840a78b3b05a241cc1b382d509363dec299858081cb1bf436186a300223f442649284812f006437e86c3007a44dc6b3805f01ca31fc4d18587012e077a072c6fd0d861a8c01e831901c244dc07882230022177c07287c7072e0c9c198804102e61d6423d847100b604d426a40e5807a0c640088ad30f4e017c1a9809500aa1bf436186a308ce277c2f48593175a231201ec6fd0d861a8c00880e1020640dc3218fd1007a03ec33e933709324fbc33380e501da015402f821313be29ac0b980950eba246c58a88711cb61f1c3ac837d134614bc29589f30436042c0188113026a1afc1a1858d0642266a081c6fd01c203b413b87c681f71b0c07d40e58dfa1b0c35180e10022039433e80fb8c7e30a46e640e58dfa1b0c351805f01ca469405c805501c21c7496b87cb01f6040c089c75d123222d4087c01113be274427a81c28207084c00889df13e61d7448d8b1510e21afc2c6899b249a02944c29037125d03ee00889df00f72b4c3ae89f3138201ec48d40ed80be1bf436186a301c200442648c131fa249b202fc6fd01da1f1c1c986fd01da1f1c96886c30d46038481b863f0c8638ac33e805f266d03b636186fd10fa1f2c02a86a301c200443048daf0c0e088c0ff82211fa23b148d287410cfe1d7448d8b1501da0af448b40ed81da30844c740ed8d7e2b4c527898481cb17ec333818681c31b0c9a940dd9f261d0206cc3c30c85034e05687ee81a30acc0068397089a308423983c30c8606ec7ea915d05a20fea065ca670939031e35280f10d4502060408066818700641eb40b780321f5c60a4095812a277c3bd89f2812b27cc3bc89e880fb088c1c7810280cb147428f80751ee5018e96384a50b9a453492e907323f501662bd8aa880a7014c3b08055803227c2029c91b162a0f0200fce41072900764688a4c8033007c181801900ca266c6f08065133626141a2801f0032014c05c805913a201544f7896d003a01f404a866900c6118405b8a4105c5018e334801100ca42d44e08e55079a018a04ac01912da01544f7805913a201f4091815e80fb00444ef84f500ca266c3c18985068a42d414789eb034608c45a789f306fa1f2460a87f713d9018e0eb8e0480b301944cd8059130a00644b6805513de018c4f680e113ea00444ef878301f601f44f98231024627aa03ec0630032016402a89ef12da01944cd898513da03840ae89f480c7006402980b900b226144b6805513de01944cd927713ea3b2c440887f10ce014447d863513e627ac06582ca80b30c0c00f4055803e0064032899b028227cc03189c100aa054492d810f0285015600f8303028227cc03189c100b2015449f807d24b600640c0815e80fb01945ea899a80ab05044f980651336007c00c896d10ce0c0c4c288fb156a26344f5401f803201944cd801f00aa27d403e89d1012a27bc0a089f31bc2018c02c84e31382030c4f64095812a27ac02a89f500fa2744032899b07061e04029801912da02e438e828f018e31ec42f8b3d0f62233c98786e51452201c6d980d1110224147658fb1052626145f18cad09ae26bc33a890b0cbe0aac8968b0881a301f402a89f500ca266c3c08383018e1ec402c89f31b6600644b6809513d61c7498785e900a602e443388fb130a3ae459b40c7803202544b68065133601544fa828f13d601f41c18053017224fc4a2884f10ce1fc447d83a7130a0d0c0638bf3032e07b40e48ab713ce0ad498c409580aa27d4032899b07061e0400c896d0c42025406889ef1c4e4c3c1478941128a241c3f88c0d0e520e9c7d890af091e0d2c95340d1812a) (ReplayFast.packedGroup 6 0x11c40189375273903de8db8717251a03da10fc2b500c20be2063c9850d5a1c340008219189a0e4c0638b2f00a5086638686a5020a0004155837503a2014c3ac80df079208648db871903d21c2c9d642198e1a1a9408282ab09924a142388a7523ce4e74309802b0bc1085e38684de842b107c5fd8b90841f18f43218685118d029e053804084170724327420983c21232100c75d12362bac2588faf040217e2101c725091e1ca20ffd15b04f604220fec18103ad007e3a9801e82a3199c0a841fb8dfe3072063d137018d0046296801082670ba409941f980563cc20fbc58b0bc907d62c586108013162c00441ef8b1612a20f5c58b0a2107a62c5848083bb162c30541d98b6e277a0ebc5b113bd072e2d989de838b51444ef41c3a7ae277a0dbc5d113bd06be2ea89de834317644ef40f981f2277a07fc0ff13bd066e2d189de832b174c4ef41938bae277a0c3c60113bd060623e89de82f717f44ef417388fe277a0b8c47713bd059e53789de82cb141c4ef415f8a02277a0aec785012a1e3a0acc785012a24720aac785012a2f5a0a9c77f18a500562488014806b16fc01a401f8e9a007a0a8c6c3059d053e3a482de829b1dfc22141438efe07ba0a0c2b307f504e60ec80628103287404041358cfe0cca008c36f0b1d002e008800a82670bbc27840dfa51a037a077ce5b01dd04c61808ad482571dfc52241238a8a08f208cc2b9082904561598a92822715b420b40e5860a0392087c30b0809042e2ed861e820f0ae410c41038d9e1cda07dc525134503d61df8da081e3479404a40e5815e159c50e80e481db16d44ef40e583b649c417d8e5b084a4a7494d856a81c316e44ef40ab8f021ec2040c0ab0101006600c8cfc81bb00642b240cb80321efa059c01907f9025e00c868e80fb0064189407b80321f52037c0190fa1018e00c8a0e80a700643eb404f8032161a025c0190d2d010e00c8698807b0064348402180321a52000c0190042018c0258053000227c43d3835300222b4c04a89df13e627044f589d113da1d7430a8b191156288c48d892112320d2c1af835d07aa0f7444287a3116a1fec560882b113611ac00fc5930b32051402740018096014c0318021012a00444ef87a70e3a000400683b10a06015401e89d109ea27cc2e285c313d627b430a875d1446246c4908919053e2d1458a87ed0f4622d455d801f12da3a7c13087ff11fa01f415286131309007e37e802100c601ec0258053000201541d8850327de1a8c233803d00220f144f989eb13be27b43ae89250fe2246445a89210f46246c4428871162a274427a80950c2a288c14f85c30b8a00340f3801f008601bc2cd8e7f0c26025c4c286bb054628f2037c8b5002227444ef89530a96079c55d809501b9007e00889df13da274445a8abb09ea025408789af0bde102c00f40438d1606da01ec9f3012a1d74610891b162a2f5c4c24001803227c4037801113be0084031804b00a627b403d80950dfa1c743b0891b124224643d188b50166274455d898513e600444ef84f5162a1e9c2e285c313d600048118615086a44dc3ff87fb00861f8447b803c816701bc031809513e631744c2406f8042018c025805313da01ec04a86fd0e3a49d40378055016602441f285cd229a0d0c0cb875d12362d149ab85bb0a8227ac1e68ad0816700444ef86fd00c6008403d8053009627b438e806f00aa079c04a87a70166274427a89f313d6254c30a875d1446246c4908919124a21c43d188b50fe22b042a580cb01bb17a42c6801113be13d465d87c713360df41a5898105520c841d3839504ae3d72065d2750022277c6dc809d05fe0be417b81d307260e6c4d1800f00ce041c16c40b3812a27cc4f589d112a618543ae84f51632246c49089191522310c1af835d110a1e8c45a899b0d721fec560854b226e20ac44d88f7008603ac01e846b0b3101be00c89f10022277c4f680950f4e1d7448d892112322d1458a87ed0f4622d403789d109ea2aec4f985c50b8627ac4b686151d3e288c13087ff11fa00f403e82a9008644dc4cd403d881a00f45c7407d8fc2066c0e580330ded01be4f99275012a2c641a1888b226e003c32082dc80a701f401080630096014c02a801113be02cc0378ad313e6032c57e935e81970bfc57d8ad3012a2c5409888510c2a2a8c4ca40b393e602260008afa80fb014c37e8cbb00fa36ba037c4ff1b06004417f82ab18a202cc4f0806705ee0b640ac810680a701ec37e80531f3a00640318095011227c403789f28193006450789a513fa37744bb408980c6022400c89f113e603064cd83231309022600c806300222b4c2dd8053007e01ec37e803b278e088402580210556314421589e10ada150434a81ea80df2a444cd40538dfa36bc3e38053236e0064025807b00421bf420d84c709821a543538741047e2d62029c6fd1b5e1f1c029806f262601ec37e86a31ace0222037c0531b5e1bf43e38063002246dc060856b05de01bc8b28ad2818301ec37e8a1d17861a8c10d8089897e2d62037c63100a9014e00c86fd1b5e1f04025807b00c6008439c869500de44dc3529037032600443e391b723762b4c04a8c5500a6270402a8c2500d20b741a1935680df006434a8daf0f8e287497a8cc10082134c23d80b2809701ec37e80892052012c6d78cba8097015403780630096))) (q (ReplayFast.packedGroup 6 0x246456f8869010a01ec047802b0d8a1e94534836d07de13840ba821b0a81000e00183b71b75023e2bd81e50a7a29a4047827c809f0654434807b0d8a1e940978a688033006402789f500aa057c27f89a3246e1d8448c8adf116a0b8c1578d330dca506c200840b17fa504a027c9f500aa00640af877f193e052c4d1401993ea006402a403b83b600ea00cc011187e006402791c280cf30ec26d8758809f1dfc85a89eb133626140b583450ebe246c48c892510e22b7c3f8831f142a0ea4074859120b2220c1dc401980aa00440278c3f032a00642f491c280774a749a840198076072c0eb857111d639ec00c404f93ea015402780670ec2246456f80a782d60aba027c19500ce036c0088b8d0d8a1e9413d83731992090c12680a90a8214e402780cd019e2964397821126cd019e03389f500aa02160ca8af905c61b94120406781b6004436287a514d20db402a812f03ba27d43b0891915be04bc15782e306fa1b949da812d14ce021429e8541009e39ec24f8f530a16088c197842d00ce134c0534085a76a0214094412d88ea1a8a094c04f025223ac8918f190a72058c73d849f1ea6142c111842d025904be0b881d90203098c07f922281b727d403d8101032a336c2ee80db0486015457c82e30dca2972080c29b00f627d400880db0f3a33641288a3704f604bc092877f0a8239ec1fc88f3001a0efc02a89f50ec22d1c48c86e515be3d4c0808e25044d0a6e03d886884f704bc09285411cf6076210dc7a506da29a447585351e321414255847100820e440b1414b95f23442054ce7b0d5100ee0af8e9103ad00ae3bf802b0a7a24444d185ed1a2100ae475802b025e0dac8ac8360805748ac6a8802b06c1004602a803b06860da47ad85db002202a4102905102964b0c4978197043648dc610421b86ea13d43b289250fe224843d1891b168a246479e89eb133626bc4f783d113021b4410c89ed13621854a2a82d714fe0aa43ee414b80763d6c2ed8055015241441b4876112322b7c4b5807b02960b0c0b5d40313e9052e36885db02be05c40eb81d902b6487a054ca4f0076086c961837505563d6c2ed801109060da41a180550a2602a421983ef0eca246c4908919124a09ec5a287a3116a1fc43688c5105360864275923704f2052c4f589ed157618544a989ef12da42f40b58ee7100e22243fd8be31ce909ee01d834304364b0c4f789250fe237a44b6827985fe09ea054c03b04364b0c1ba87a71eb6176c008848306860154027876508ca246c4908919124a05dc5a289070f4622d43f88279008627ac05486d11b060a44275923713da052c55d861512a627bc4d790bd1dce0ae2054c0a913dd09e617f82788437086c01d8f5b0596042c24183690562015210dc03b1eb60b2c1f785db06d2057c10d85408597293c165425d9232249456f87f1074e0ea44fa87b10f5e2cf4801825d0bf10b2e01d8f5b09060da402a804f05e20ac63b08919116a2b7c48d888505960b744fa82e307060ac425d8d33132d0bc62ed815f043614f216ec94f129228b44af42b9900e0e8c0b587fb17c61c9447f840b11860e52158c387070a0e0c5148997113a404404f8152849f1d9448c88b5163e26ec4ee84070bd634c201dc2b900aa1e949158d350d5a1b4404982b105560b7416c8c51032e0bfc795824f007627b4a2a89ea80770dd4386803a85df07a435542e995ae18ca171d04113a109f63d0827d0f490b8648d8919110a2b7c4e882df89ea1dfc15785ed06fa43b42cb42d5a54633d2167c74d0ea61662165c91915be0b0e15789f48573336c3698ca30a190ad64d789eb10da27b2158c7a50d8a01ec4b542afa01a274214dc9e10a810816048820485270aac06f800880771aac53a81e8801300ec004421b82e2086a148c1050e1a168213fcc5113c20b72008c6cb002216241b48f5b0f721024232427d968601ea13cc5db009e09e4232409d82be48dc64f82f9013a2d346dc420587de26fa010c73d0e860814010427b85561d6427f89a314e209e60e982b48297052c87b427783c20ad2139c643032e2ae2137c03119b614f409787a484d705c4354426381f209846ce81c484c305cc351425f8446295212bc6ef18e508fe387823e848b1a8c0b88030847f0604351423d82e2075a02cc0f903b1006e342808b00360162031c095168e018a0c6ccf5031908c662c831b05ed07de0e281ca83df00342128a1d0795049e99b8a5681034b1c1f6927509fe15c4963908b094a07dc9ba8127036a02020c5cb0b1c5e3842098c30120e204c2058c66d199e137c0ed90bf0c7a1c5c1df8aa1236e396c05882fc820f0fb431e40ad86ea0e4c3ac89a3247e041c0c4818b0f4a0bf41a0836d015a07ba115c6e100f6199c5208c3e83c705943ac418782be30fa02bc36920fa2cbc02b82d905ba0bfc795407780ee38d4615902d08da1fea0bdc18702f6010206ec1e1143a078c1798cd701b908861558301021207fc8ad80af19ae183a10dc1d7275607620f2c57b1681063e27d87fe807f26140c7803b807600fc155871504421d620c7c001018e26140c780531985063e3568008803b16ec3cd85948013293c66182ab06ea086c3898a4d0f76405423980b505ee0bfc14081e50a2a00340c786a903d200b40ba80090039086e6d782ab0f8e32ec8db8c211786287435190370436) (q (ReplayFast.packedGroup 6 0x25b455689ae81373ccc56f87af06fa0acc6a087ad0bd20e1c42f89d105c6044c4d6810b021a036c018819301d9021637289ef13d600444e0807b13ea021404d84450eba26bc490801511321c7c21c84010cca039c32e409b834e2dd40e481e112da2874147875f12421fb40f681a3013500563af83db123624846978b4515d62d2444c85bb14863dfc82e874f0ea2186430b811f130a3e7c9ec80a300e20052042c6ef0dda1b944f58f331382191c1f489d10eba233c48c87e71452201c45a8895114e02145f191ed07b60f54209813b1da102163ae8921120e246c5758b45010a26bc5ba896d052e32b2042ca4318f2113c44185bb00e241744c24003901628a44428b49168a1dfc21a8f9f07660e54001808483b313bc2e092da83af004c0f840e9868a1ba205eccab0406042485784d906fe28e2013c6eb0ec2246445a8abb124a1fc449087ed120e246c575828f0236052c40388351146075c013834701d20ebc11c816d03e63e1c05e864b2129075e3fd81d502ee32b20eacfaf1df5074e53e89d682af13bc3bf87610bda310448d891904aa221456f89ad119e1ec442f8156839f1dfc0958a6510be42120d3c41f0cc906561d691190751042e08586b10bfd046e1a483af022e046c608414b8ab203341d6413b84ae20fc2fa86ef100e1eac3ae89250fe22484483891b15d62d147d68be30276201c4518be3029500be51b80db005e4e720a5c0e907ba0804174862b0c32052a084c2030211060e5148807148e2f8c1ee918682ff19e442141778926125460541758ec224843d18b8f12322b7c51d890712362d2457584ed135a217c514880b010a288c71a861d0bfe1f7440d84f3092a16ba0b1c183039d055e3f380030fbd052e4c18cad051a069a03bc6b10d662e0403b875317b1023e156808e82771d7448d8b451692234c48c8adf15d613b437786ed02f2233c12b880b100e153c03c807107a503f645180fc825b492c54141298c2a2cc2089c3db09da42448f6880717c617fa085c5ff208e1acc084cefb0e5103b6388870f008203fc07681710d3648f207ecbe301d103ee2778bdc81d31364823872a81cf076c02140e38f02233a06dca370489033e2b08c3e819b17bc09d8c0e811f042402b404f884e157c16a404d945201c43ee401982ce07da008c0550022261400c804f009a0fcc7118197011d02b638686a5020a0a44783866d2002231c5b88e5b0e75013600c86cb009a00040278011130a0dd485a899b135e27bc1a2875f1d16246c48c8925169221c445a87f1058a00ec015819716e202b44f689571e7a350c4e884f5193a31ac55d861d008a289440f40ad8032065c71183f50d962dc40268375020a07a49a88a751345013e008804d0032013c04586cb19020fcc7118985041e1b840568a4d0f76097c14082b3247102b63659137186e268c66d80cc809f01340088985003226bc3af891b12422d243d1804f13da1b2c05689a3246e03ec91f91370f4a065c3728343131102b69198985019a02b402582ba819b1b2c3d2834314d20fd42a0806904e502b6365837519b6176c10e81f927a22f0c1f681e8809f1d7c49087ed0d96013c0ef83ed16e21c34033cc6d22a9013e4d7923313de1d5c27f89a3247e013c0cb896d219202b44a9404f8cda0752026c04f00ce00640268011019a269c9c1867f0ec6246c5a4824917c103360088019216a266c1a280730ebe19fc48d8b4904920b12027c019009a1b5463f804e810b0a8c2d6404f809e02144fa89ed135e1d7c48c88b521fe029e87e89d0809f057c02740858032013418b819700ce0214047d2451335021600c808b0455019e0088984809b006403d8bc680771e0c07392f280570dfc784401980aa00644f5400782fe1f6400387dd051e23d45ab872504061b0200cc03b002200ac00c898506ea00043af89250fe224843d1891b10e22d2485a8f3d133627b44f78f9f068a23ec5f086151a863b9c904819d09fa13ec3ee8857108a3a240e780e716ae2b1a01dc9eb00320044015803d0ec2246c5a480a50e1a26141ba803b09d613d4033899726b2261a01ec4ff007900ee3868001130a0dd485a8f3d133627bc1a2875f1c0e246c490896d169221c421a88871132076c5ae8f9f0c2e400433c89af009a13fc01d404d88023c1c8da86ab01c603f201ec0df251a03dc72d87c7084a49e42b5402b809a30fc4d184ff0eae00640158225001a48cc0088393040e08bc62d8a4d0e2629a4536815708620fbc83b82fd05ee46040e9807d007a3792026c055187e268c00c92370ebe246c4908b450f46089415a802b8e1a081a00cc9f5003210cc008802b00aa057c3bf8c9f13461d5c91b804d0ec2378448c8adf116a1ec46dc837d03a6407a015c05500220064015808f010a470c3bf85e918be42d44f5899b130a05ac4f686150ebe246c43888870b223aa2047c02b0ec2246456f80a7010b3ccc0088761123600ac48c8adf10e20654042816b0f6102164cd87810bd226144cd81cb070644c2015c9f50056327c18a801908660154026c15f0efe268c0bb84eb246e1d8448d8919110a2b7c45a8b3319061ec43d6805d1a6636e4514880b00061f74449804d08261924443402b93ea015400c802b021629a42b6886900f61b14137821d186e488c39787311066044c533402b809e004400c81dd0ec2) (ReplayFast.packedGroup 6 0xdd427780150012261440d8071032e2f44290400782da2f9c0034057905e00540018009130a0dd41a1834506ae34d407587ff0b7611a42cc403f802a002400180110d961c3401f80b1020a2fb499b403f802a002400186cb0e1a019c711402f82ee4a9c1ab8d3a802b01544f5808f0012000c4c28375002a000400140158ec2246c5a48b4509de27bc4698f3d0ec2246c57581d9168a005421a8a23054a3dcc2ab402d9a86092c44340158ea21d8448d8b4915d603ec7cf84350c2e002e05186050591002602a800306ea004400482ab00021b2c5588759052607ac0528015003a3f540058285009600b431c83f11eb60a52016c2ab0eb2335471883c9044e018435287bb05f9009e4e889ed12da27bc4cd8abb051e009c08d814b017a17fa005c3690016050200ec4790376036402d401585260aac3868219020a32ec1b484c91a921832004c9eb011e000c1ba84ef005a1d7448d8aeb0a3e01a449087a3120e246463c82ab057a005466180df007e00244f694550f322a7200ac00306ea13bc79e80151336260400089ef15d614741ea851f01f622d444289d1003a27b430a8ac1193a4afc15487e1113e11ac2c985990bde044407e401d802a000c00e81d0805b0054155800300020af41ba808f09de1d742e085bd1236248448c892513de3cf44cd89070f4626043f8802f01be00fc4f6863712ea18541ed8887055200b2017c00300020dd404789ef0eba24943f88015133613bc79e8919130222d449087a31132241c48d8aeb168a16f42e085bb20ba0af44e8801d13da18540948ac1193a0aa430a802d230e18bc35981d5275e009c655402d87aa3dcc3ed828d068e04f407e401d8006029400a82ab06ea00443868c21043207ac3cc86d3146e089c35583c900c2021c57a8b78802b0aac001801106d20e4c0058056800701544fa878500220054362801d005a000c3bf876112322b7c48d8b4915d627044c2812b09de07640178e470a3a0f3431e8c670cfa19fc4f689af12da29947f682b7079e313a017c01d0efe246445a8adf123621c401680150d8a00442dd8d3500b21eb43d886e502d63ddc3528a69005e12641078c6701a901662dd802d130a00743bf8015002217b42c689d1005e266c0b58ea8805f34d458886c5187e0db45348a1d0dae367483b872f024d000e3bf876112322b7c48d8b4915d627044c289eb025613bc21a81d90006391c28f851d1ee60ca41ea8f9f17c21f8485a882f005e01e2001c9850efe1d8448c8adf123621c400183831d521634751400393821d8448d8aeb01f626140ec84ef12322b7c095877f124a1fc449087a316922d1438e899b005e320c3d8805913da29940a68a4700060694810851b10a9016648c8adf0f5a320c49088990e3a191c37a89ad1f8227446f589ae805f27043b0891b15d603ec4c281d909de1dfc21a891915be04ac49287f112421e8c5a48b450be217b44e8802f13da3fb40a18a2907661fea017c6fb019d00b602a89f500220054362801d0ec2270448c8adf055600b4558802f050a05ac33e8d89055e4cdc096402f803a13bc3b080150d8a0da45bd85bb184a01a41708991187d00b6008801d0ec2246c57580150d8a2704277891915be04ac49287f110e21dfc4f580fb005a266c0b580ab18f626041578b3d005e147422283d51bd627b430a8fed0ab6288a017c5bb0b8216343d28343074e0c8425e820c805b007427782ab002a1b141b48b7b0b76309403482d91fc60bfc7958576803b0054008801d00b200b40178de100c900be01781e300b21b1433f8ccf1536398431e81670dae0dc40dc83e7026a06040d081c30f4a01cc16980ef0c19019600a8059133500be02c86c51cb609840b987010d520dc47d38e610e5e2b0a016c6c515620a1433e8d8902e24cdc9ce8e3100f5007602a89f5002a01640b5808f13d6004400a8059133602144f68f330d8a1d7459a891b12322d244388adf18f600740748984803b1d7448c8adf18f61b948f1802d03260684018879b1e661d7448c8adf1fda24943f88923104e24843d1891b10e22bac5a28b350c2a091c00e8a2324320fa47e48077028a04fc0a48953064a0eb405f82130506473c28c401d85520a9c00e402da73a00b4017401d8ea616ec00e80650602254a047c0111381021636286fb198a1a8c6f081711842066c9ce40598d8a040402c819302e204bc83b816680b314141598a691aa20cec19f81670722087402080310302068402c407380e6072c03dc1a1006101e62778aeb00f101de0b2807703fe05ea03cc8850a3e035c78d4077a2b602bc0e492930ad5005600a805480e7064c11e401580f601cc0088ab10ebe246456f86cb158600544fa8785138227bc79989ed1c4e261463d8175133627445348a73187e41dc50e4073802a27d4008878500e61d7c48d8b4512322b7c49087a3138227bc79989ed1c4e27ac4c2885f02f218545638ae30de21eb40ba92cd070e17e40c181cf00f22a9a039c07b23c603c400a89f50022389c3ae891915be0b8c63d87af13360df4047404f84c24d4200ac07b13ea00543658ab115862e8c3ce89850cda01cc4cd8d2914d100564fa8f3313de00444e0807b13d61d7c48d892112322bac5a4890715be02143d787ad06fa05ac2f4809b0afe261400a807712a60bac0578a1d009e063200acc0d002a)))) (q (q (ReplayFast.packedGroup 6 0x45e02c86228227016459e411180b2203a085c059110d04160018d688203016457140ff80b21eb207ec0590f5d03ee02c87b080df000c03740538006014a078c003139503be0018a0a81db000c50240eb8006284a074c0031371039e00189da81bf000c2f340db80b21e2a06cc0590f19033600189768137000c4d240258d76128a011c059162a05546ba849500a222145a48919124a1fac56f88b50fe23aac80988cf1fda28a4403889d117a230441a86bd0046446c11c85cb02da27ec0a9400b93d600944f6800313e603344c2800b0a26026c4f740cd8002000c0128dbf004a27b44fa8985000627cc38e80d900b21d7c48d8b4906c62c6401c81a3019903663af891b162a18545a280bf12322b7c49087a30fd601dc1c38eaa81af06dc363812e81ab05ec067c18101c1032602c892c8137016430a875f12362c544728b450d5e056415f8b390f1a45cc0ce8121031e25ea01cc0590ebe246456f89210f46026c48d90e70c2a2d1458a80bf124a1fc401c9003070e43cc64981948073016430a86f1013601dc01c835f10c22fc458c40bf80b21aec3c682370c59025e02c875f12322b7c49087a31236025c1aa8c02812f016458a82530c2a1bc487388d51bbe405a035c0590ebe246456f81430ff60d7c601402593d601644c2809725a60092021c1db22ba0c140a04025812e1d7c49087ed004a002c02190eb00d600f405ac00308021c3448c88b5123621c44c2837513b63c1c3558d31042617a468d837d05ca01641508acc80d71c345ba404380061c744c2897727421c340358f870392400432f8043083a4c4c05b4097804a00044f7402593d601644c2802525a6028a02ec0590d6a170c6214025804a27ba023c23f1d790096662800300b2261401289fd13f2453c001806f012d00960018059004a2614005851300ba282c4b9875f03460d6c812891b16321aec35c8b49008d0176001898500de028c02e80978d5a1bec35286a304da19c48d28e21030901ae00180c880bb01648a74047819a3a3a012c025008e33144fc4047804a08b43b08047004a261448d89190fd62c540288adf116a331402c88e5151226846ba8eab02561ab435c837d070a40a45238a2903b60acc25685f105fa01043d680b509760d32024c059116a2b7c27a85ed20822ccc02e8c830de9011e0128003198a282a012c9eb13ea01644c28025229e000c01289850c8e002c2898a0b12ee4e8409c875f05d21d3c3a886190c2e246c48c8af7168a2d24442912f0686047402380c91f3e1fec3ff82b30fb622340358cf912ba02c44ed923705d62c2c2138d4903e9011e02c8003092212141ec8593137217b46f589da804b261401280590d721aec3af891b123224943f58b15169222140288adf0fe22a244018a470ff6218441b882b06b63aac095837d070a28a425685f1168e12dc023896304b60acc0b680b91e4e01f407582310b3613d44b4404780b2068c60d82c501ae1d4c2cd4025800626140058513141625dc9d0875f0192246c4908925062a2d145a488850fda1fc401280970091009602c802509261254244862f21121d3c30c86171f76166441780470fc1025e00189770d5a08a4857901b038e0df40e481b30df619948438096809301643af891915be04ac49287f1123622145a48b45017e38541ac905318360b1431780490222045c3a982a3059e0ea42cb83b5070a17c451540bf817e033608f8121059902fe46685ce817b01640ac86af0ebe246c58a878d0242246456f8b1f0b8602f43fd885f0256201a05ec75f12421fb4483891b168a08dc14586330e5607cc21b8e788163016445a8adf09ea4034820805d1f9e09a437a40a580b2167204ac343187e059c68b822509164a8a01bc059006e3bfc084407780b20ce2005c055138227ac3b0891b16922c5457589850146408c04a800b00ed028e00189f280ef016403b40958ec2246c3a887530129002e3a786190c2e1894005409b80b21bcc56d409580b22d145758b1502f2221c4728f3b054a3dcca118520811f01642fb8b35028e33aa043c05906c63a3458c408581f23514080407b80b213b451182a505461d7448d84f9103e425203bc75d123605e403b407982ca30fa03bc0590eba246c58a88e5168a29842a387fb1c3e288c1528f73239a2b62033c0670eb901ce02c8761123222d456f805d037d01c611f82610852396c5fe81670eb1019e572891a80b705cc0f740598006025202bc16502f600fe0fe81cb01fe0102016c99d132a290c4c9401584ca38ca008c9d70bda271c0e991fd04aa303c13484bb028e1bd2004c4ef1a8d001e24c81e8800701540018001007e00240018985002a0dd400889c11e7a27b44f7876109de246c490892515d62d244388885120e1fc40ec86cb00b2016c5118d43005a001c09b803b149a266c65d86a304be36bc6174007907218743ed87dd00060dd42778009130a0054310878516ae015c78b80070589015e004898506ae015c3fd8a29050e080a02dc015007e27b40088009000626143b0891b12421e8c4e0837515d61b2c49287f1123222d479e87a7053e1d4485a875904be016c773806713a201942ac80cd0751019e50e85ab040e0104372820b2029019615182a10ea22aec27c880b073a19444238de902c5016e001837509de0054004898506860b0420840598006) (q (ReplayFast.packedGroup 6 0x49ac0cd89d08037008c1ad81850ebe246c58a910b092a2d2449287f112322b7c3f58a0d138e275c0cd8eab014a17249358385003500de0af8036807705943af891b00a204ea01bc1870a260d6c011875f030a246c02880c913421ad435b87591d1e0a7c043402f8046030a001c055000626141ba80230016188401b804501da03bc078875d1236248448c8aeb120e22d44d9808901ce2aec0ec802f06860d141ab809b07260acc0618d170dca29340698137028e067c2ff402f804601140778003130a03b43ae891b15d60dd401b80f1011207640738919116a2aec00589250fe224843d18907169218843d3803b01360e4c06186e5149a04dc2ff802f0ea23b9c02c403b800626143ae89250fe2246c4388b4906ea13bc150813d007600ac0c982c70c3a013201fc03f138d0116001898506b600dc1ba81e3030900de001898500160dd40118037011201ec07680ef0136039c3ae8345054213d4745891b12422464492810b169221c444c88b50fe226cc7a0803b0056065c32183cd07e603a40e48c6308762aec02280bb103d0226001802300a6330a03dc0030016022401bc2b307260dd46288c3f1346081c68b8c5b0e2605ec09281e9029d006e0e78239100e23b485b400380aa27d400180a3130a006c01b80c4802b0a3c00a8f490211006e011800313ea1d8448c8adf029227444f6816b13de30c40c340038006006c4fa80a313da26143b0891915be24843d1891b162a1fac062910b023e1ad44e089531f8a49ac3a881b88037008c4fa801b01da03bc08090ff0289006e4c2832303b9000e4fa801b0006028c03d80c5130a00de01b87611232246c58a87eb13a2442c08f90910d6a49ac4e0407b930a144c0118761124a1fc448c88b51242241c48d8b1513ea274403d80c5011e26bc08f89ed1c4e029c1478cab03020a74972407b80461d8449287f112322b7c4908907086627b44f78e2712da047476d828f03020a740844003803627d400180a3130a25b4011875f123624843f58b15120e442c062811f0d6a389c4e08cab029a12c493540038016008c70885e9015601ec0d180028157384458584cd03162dfc00680aa80f7002c01181230b7605340c2835b1cd1006e00589f503ce01ec04784330036028c01bc985006e2702047c9f5018a27444d789ed0ec2246456f808f033a149a062c02313dd01ee01189f50ebe246c48c8adf00f60acc902837d029101ee011807b02c603b2055c02300963812050c38b015500662f48018802b1d84491882712421fb448d8b1503e2004c00a80c50a46057200ac91915be074400980a103da291c48c8adf12421fb412b8a291ae604a400a41ed8ec2248c41385f703d907c635b828b01b208dc6d240a18d6a135c0e58491014107be25a803483db3a4c0e9418d9d5e063437285e90299079606d81e38b7e27020c6c41f0cd62fec272818c839b19ac10a41bf963e0174524419f89264a9a0a9c6b70e4a08cc06c414f83f200c201bc0230ec2246c58a815312322b7c49089071c4e27444f783e9023e00dc03940238002008a083cafb162a3f840f2897e820b0e4481540c1807e2732032c43d002607340f88652804701544c280a30182008c4e0803f8b7e0602011c02300ca041c01f40c1814626141ad89f5018227043b081810236246c48c89250fd617245a4805115be1fc4755899b014a0e1408289d107d2066c0df8807039e20d4464816c8183008c0af80c11bc204ee61f899a8183019404580a30a52030203dc98500a2266a01fc351118e38aa011c05513ea00fc6f0802300ca188438e89c113da2614051899b12da0d6c3af81851236248448c89250b8e17242df8b1516921e8c56f87f1221606940528ed9020a067c0a789d111da06e403d4105810a059428280d5020900fe02a89f5004601bc0f189ed130a028c1ad8761123224943f58adf0fe23aac0d280a506fa028c4e08985030216fc3b08919116a246c5a48b150b92171c2dd835b02360194310871d010a07ec76c8c5b0a0a04140a7823902ce00fc4e883e90276206c2f4854905463d72082c2b30a0a015c020810507220cea0f2c0f100a226520f1c98501460c8c4cd402380aa27d428980650c421c740f18761123627b44c280a3004627420f1c1071bc2077687f899a820f27d43b0891915be01bc03281e30cfe1b0c0ee810714cd078e9bb81df8dca189a0eec67f0d861d6466789a2815717cc05540cb965a2dac989827101950196005805480b30164032406380b20972001c00300c50206001808083ab016486541d380b22cd2061c003018502de00180b6832301640c841d180b226620e7c059191d072e02c8c428393000c8c741c780b220520e1c05911dd03ce02c80f28373016437841b780b219520d3c00323f5069602c8fec8347000c29b41a180b2233a0cec05910bd066e02c89ac832b000c1cf419380b2350a0c7c0591c81061602c8b188307000c9c0418180b23172065c003019505ee00185a882f3000c99841758006339a0b9c0031b7d05c60018da882c7000c9cc415580b243ca0a9c0591e75053602c8b4682930164987414780064f8a0a2c0032745050e02c922e827f01647dd413d80b2482209dc059243104e602c8dba826b016487a412d80b2435a094c0591dfd049e02c9058823f0164776411d80b2404a08dc0591a99) (ReplayFast.packedGroup 6 0x1c7405c806700b501f603c80a280f7000c18586731ad604cc57a405f8006021402f407993ea006c02c816700e3000c0d6811880b3006c042850500b1017e1128d5120e61b1c135405b800602344e0405980b2000c00d808516760df41c881d3008217a406740598006006c1a19073030a1b1c2dd812e807327344e180391389013e00184a1093e02ca019c05f0005009e01982671c6605b200dc0a3067a002c00d80c7004d01160e1804e804f0cf40018045004e006c356859f0ebe246c58a896d00b21e2435f4059924a1fc4671404f89da01ca022c0270036199c02c83511cc60b6a016c2790005009e03d8001004e00b4022875f0e3a006c323803b1231011600180010036331411089f500021d7c48c8adf12362c5401691bf12a6266c050896d0d7e24943f8891915be246c58a85c30f1205ac4f5811308ae26da01dc9d1135e02c44fa402d80f6009c01d875f12362d145758b1500f201143568d4501b2000c1a1810d0696264c4ca899d005a258c2878f911efe391430b8bf71291011600d86fb008a009c03840458006006c01380790df6059402783ff00b64dea01dccc50035009e00d80270076000c1ba866b0e1a040c6a791c10cba398c20e841905dd00ee00d8027011601f404380090ec2246c48c8b1515be00ec06d86ad13b20f3402240878036009c335841f0cc6022c0e680dd031a27d203ec01b004e000c335802f02ce07840da91c11aaa1552013c02700f501e60af802e80c705fc00140118022283202ccb9b000501163b0891b15d62c5428e942d0696265201dc5bf139a265451689bc804f0004013402b8686046a013c06f00361d8448d8b15237e1ab433886fb198a467c39f893b0531003e00186710df633145658bb7233e078420c92971346003c22384410a7d006e051807900a6009c00d837513da27bc4cd89530eba0174643834b1236246449285c5162a22d43f88eef005601143fd880719862aec4e840278146000c03c807d010e009c025875f12362c54031897d237e1ab408191e90c7a126401d402780f2021c03e801b086602243af891b124224644928aeb120e22d43f8837500b2009c4e0408980060fcc048857b1dbe150c4d189e31c3a0262043c07900f71d7c48d8b1500f501f6001807900360dd43af891b15d62c5403d81bb143e46fc3568643079a43344e0407b933627bc9a189ea80f3000400d405188162aec028406380060c04155892f15ba02440da81a720f6268c2a083ed269501660018301073101462a58064809b019c4a6401b814627d44f6801b0ebe246456f89ef0dce4dda022c3812155006e00d89f4807f2e1c001401b803601bc00187611236246458a8adf237e4ddc35686e5170e1a94351826d25ae19f48d2403d82ca00ba01dd337063a0fda017cc210005008e37381528037028c4fa801b13ee4e9c0808761274e267448d892500462c543f8935f1f4a42bc788401b8036267ca09834b0ec22cfc08d8919124a008c0128adf0fe2049c1d3401b8ebe246456f861512421e8c48d8b45162a02fc00d899b13a2038c03b80238706055200dc0a30ebe27b44f589f50a8a266c04b816b0696018a00cc35f0309005e527800280170af4001c055130a006c01e80f1004600fc0738761124a1fc448c88b512362bac0c180ef0016000c00b80eb06ea076400c80cd051e052c01d802f013500ee3b089250fe2246445a8921120e246c5a48345054200ac5f083af1e2e05b441a8837100e39b42254019842e000a00bc01b007a03c4011803f01ce1d8448c88b515be24843f6890712362bac0c180ef0016000c32381a103a2067401d880b100228a4423883b008a03341478dfd002e06a40098019148e05dc26b8cac80331d8448c8adf034224943f8835704e9005e001800b003600f401f818301ce03c40118761123222d456f803b008a03bc0ce81a103a2202c44687f905660c5448d8aeb0c4203a40ab80170cd602e40b88b2900fa16ec248820907c20ec400c8edc808b0acc26f81db217e3374200916c807f006c001803f24ee03aa01fc01b007a03c401180ef0016000c323875f1236248448c8aeb0fda2b7c0ce803b00b20334147803f163e04ac27788071452202c3fa88471bfa07640228357148e0adc2de8bd9002d0116011875f12362bac01f801b007a03c448c8adf025603bc0ce8b1f100e000c005803b00b2033414789210fda191c40588471bfa076441a89250fe237a41d7837d031a4d04074403f8036002c3af891915be01e401d403d8036002c011800301161d7c48c8adf007a039c01f80eb0e1a02d433280b705da1cea01fc03b030e410480686e506fa4ed45e2403d800600fc01e80ea807f43fc01dc003013605e450b8c7a8037000c00d803b008a00fc060802f87261c34017403f803600ec1ad81068077006c001835b00760acc08d86ad187e31444d1822520ee29d42bb817b03d100ee022803b15f6002c001808b06b6014406489a70d5a02b201dc01b06b6013401d8003030a16fc93b89cc807700fc01d801a80b3137c85f8cdd150d00fe026801b004600fa026c04515f6014487f80030046269c07b80b6808b006c062803b86b61d7c0c2891b123224942e28b1515be1fc408f80a5006f06740df401b806e00ec1ba89f506ea1d7c48d8b150036047c1ad81852216125448c87eb1382))) (q (ReplayFast.packedGroup 6 0x22c05580a90722475c10f8dcf00823c140318ec11d7e50d478390e503ca038200fc0050036026c04581db1b9e04145d78040802f0014007c01b0136459400e8727044a078413b848b0366023c08a40098e3a0014323801d00121d7448d89211232248c58a87ed11322b7c413801700fa00a402689cd1386259c0248457025626f46f589a90026006400780db01b2170c52387ff106e205c00583a1074a03f401381428033171400c400f8d72004c01287ff114a205c7f3800b0c5236941d18126801300143af89190012006c04d91650e3a191c037800f0075005e66280048013006c018801e800b005c0048375000a0074015875f123624844918b45162a241c3d188270066072c06c85c30b8a16fc4e3894d138627144b3835d0c6e461c6568259148e1ffc07984371452205c0b4800a806700a40b0402b80360024002875d12362c5401580d90686190404d83931a2e268c076402b904a005e000800982e6001400e8017005601f400480390eba00a448d8919129a270c4e28967137a439c01981908073007400289cd12f227fc503895f13ba16fc4558c110ebe18541ee83d500ea01b448d8921123240bc5a287ed0f4622d43168e4d203a2aec0128a288057005c002875f1236248448c87a315be00ac01981cb030a08ec01489cd00ce270a019c03319d900ae0b2804a802f006c00b8005003e1c743af89190056011201ac23504723692016c01d12f2257c4ee8051137500ae002875f1236246456f89210f46221400d802b030a27441a180ef13e900ae5a285c513a227ac4b689f503423a7c03b401f8136057c06b8085014202ec79580ec800b00141ba801f005313bc2df801b062a1d740c28c7712360d7c1ae8aeb162a22147ef80db092600a43f288a1106204fc1da81ee803f00b4002800106ea079c00d89c702c2270c42e89c50eba01740ac8bff1236248448c85c5168a2c5448387a304b2036405f863706861fec05c880702fa04dc0888a4d0b4e0022002c173005a00ac0f3871d007201e400e875d123624843d18885162a2bac48c801b062a00242df8fdf1fc20114026813506ba147406d806d0926071c76c80290fca00140c78117114220c401a84b9003d012e02c89f4808f0014235813e80570074025875f1236246456f89210f462c545758195005a05d400d809b011604146e78041095a011c2df84ef1fc2036c56488e304763cb4249812b0ff600ac0ce8806808f022c6e7809b020a01040388a1d008e015c07c81c50842129406f404b80961c7401681e70036026c045875d12362bac58a80391fbe3f8403483430139007e235801e8097006c042804782ca026c04581050a0a0354020404593aa0124503403182be006c00e809b0162035c04280a100620cec04981af1e99007600e80a2806f02f44b3402b93f2280435d88d4804304ac01b401d808a00740f1801b00f6026c3ae818512360d0c575809d00d23f7c4e0401d80360084027804500960074029802b13ea1d7448d8919162a2b7c023811b195e27bc4e8812113820fa40ce835d00e5011e3568046809f0e4405a404b80f6006c04d80a51c0202bc08281e11ca20df41c98a1d0ad627d42f481d2808b034c00d80210096007402980c50132011401580a10686021c0c285bb01ed012e0638c3e808b020c06780a501ca07840e04021809e007400d8053005627d4010875d12322b7c0a4891b15d624844838b1513de389c4e089d1070a054c022402b872606c462680b51b3d008600d807b0106031404c802b009644448ae80208097006c062809706860074044804b01821ab408d402b8106007404688250055013e02780cb003a006c03d80eb0356012a027c0810196006c04d804f01ce023407180c9068602b408d86ad0c864cdc1f5907700fd0206065801d01ba024404480810332012c0d785bb03961ab406040cb803a014c00d80cb004305cc00ec0010041000e00e80028203129c00140f7840a000a078d24b000503be16f800281db09fc00140eb8262000a074d12500050206040800281a3034400140e78c06000a071c10f0005037650f800281a72c1c00140cf837a000a066c517000503263c38002818f29c400140c595ba000a041c92f000501fe04180028017002c03f40c19656000a05dcca5000502e600593ae816b11cc00140b39696000a058ca51000502b68a5800281572bd400140a9a522000a053cf9b000502968ad8002814341cc00140938126000a048c0910005027616c800281370ab4001409986ca000a04bc3670005023e1688002811b06ec001408b85fe000a03dc3010005013e18580028057000c00d82ad00561732010c0a313ea000c03d80210e3a01bc3af891915be013c04081df05c5017e02f800280f7000c00d805f80be059c5d340218042028a033c9c5025601ea019c5bf0b86259c4e189c51efa06dc03540218e3a02e403e80330042019c043c0030122006c1568301125e2b744878f2b068606240c2811b013a16ec35680a90a8101f602d89f480cf27d4033805a80f70d7c03b40678e3a013c001801b15ba0d0c83982050b76061202dc01b00b2017c0b340218042028a027c0b90065008602d806f00fa1c7405c80210067019c4e040218006006c03d82ad14e224bc56e8033068641cc08d804f0eba1ab449080210f461b944d8405b80fa) (q (ReplayFast.packedGroup 4 0xbc0b381e1016500264fa89ed0012002c3af891915be069449287f11242241c48d8b15000a05241c389ef00461b9c00689d103a2004c00a896c8027079c0668527135d003600e895280170014003c01d0036026c87f80070eb21b3450e80a1014e02cc1738d16801327d400580090ebe246c575871d12322b7c58a813500b616fc7f091c5008a29940958ac90476069470c400b9382002400286c3007e1c743af8923104e246445a8adf12421e8c44c87ed1236221458a8621003631fc02f8019008a00b4532812b034a200440c800d002e25a44d5801300ca002c00f8d730742046c0ae80351e21007e3af801f12322b7c0d289250fe224843f6891b162a192c3d58e3305120e9403585c302b9007e48c8adf12421fb407f80fb0c960e8c719401780360c5453e91fd202213d42f686e5013e364409c400d803a253c87e894a80130014361801b000f00f461f8a1d0b560034078800720ed0016051801f003a001400b800906ea1e9c32380290eba00cc4a689c71236248408d835f06ba017458a89070fda291c47c802512ce32b460684b30df2075c079402582360d0c00d804300361c342d3401f8002002600f8009002e009401489cd138600dc4e340258012006c0028825012a046a00fc005002e1d7448d8b15003e076c00d809b003a) (ReplayFast.packedGroup 3 0xaa002400d80030726000405b4003801600241ba8005003a006c61f800703d6000c36680a101d205040b7822e800730fc1c980010136000c7ea80c305fa2934068806080170024000801b00a6026c1c981b1189a1c9c526815b18b50026051801d0ebe0014004891b110a2c54575862100360c54003800d12be277400584f50032003c4e685bf1fc207547ef8ac906ba1ab40bb806d079a1fec76c81c713b220ac44d824f008d002e002800b001100360028009000e191c0058013001a0054008400d8ebe246456f80190019005608086670df605446e680f50cb9004e0078008801b04b4010400b8036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h64 h91 h112 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,Z4154,Z986,Z986⟩,Z1746,Z2421⟩,⟨⟨Z448,Z3616,Z448,Z448⟩,Z1158,(R Z1900 u69 69),Z2687⟩,⟨⟨Z625,Z3826,Z625,Z625⟩,(R u91 Z1404 91),(R u121 Z2096 121),(R u117 Z2836 117)⟩,⟨⟨(R u1 Z804 1),Z4053,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1537 32),(R Z2270 u112 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3432,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u117 Z1043 117),Z1783,Z2541⟩,⟨⟨Z481,Z3670,Z481,Z481⟩,(R u57 Z1223 57),(R u70 Z1946 70),(R u117 Z2742 117)⟩,⟨⟨(R u6 Z653 6),Z3862,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1452,(R (R Z2141 u44 44) u58 58),Z2863⟩,⟨⟨Z858,Z4086,Z858,Z858⟩,(R u32 Z1590 32),Z2306,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3491,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1089 70),Z1826,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3733,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1275,(R u71 Z1991 71),(R Z2778 u53 53)⟩,⟨⟨(R u7 Z697 7),Z3884,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1480 u125 125),(R Z2168 u122 122),Z2908⟩,⟨⟨(R Z894 u66 66),(R (R Z4115 u48 48) u112 112),(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1673 65),Z2336,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3550,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1124 7),Z1849,(R Z2643 u113 113)⟩,⟨⟨Z586,Z3780,Z586,Z586⟩,(R u91 Z1349 91),Z2049,Z2797⟩,⟨⟨(R u71 Z732 71),Z4032,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2214,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z939 91),Z4133,(R u91 Z939 91),(R u91 Z939 91)⟩,(R Z1716 u2 2),(R Z2377 u112 112),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z4162,Z993,Z993⟩,Z1752,Z2427⟩,⟨⟨Z454,Z3632,Z454,Z454⟩,(R u32 Z1174 32),(R u6 Z1915 6),Z2691⟩,⟨⟨(R Z631 u69 69),Z3830,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1411 91),(R u121 Z2104 121),Z2840⟩,⟨⟨(R u65 Z821 65),Z4057,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,(R Z2275 u112 112),Z3178⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3439,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1057,(R Z1794 u67 67),Z2560⟩,⟨⟨(R u91 Z503 91),Z3707,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 Z1235 57),(R u70 Z1951 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,Z2147,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z868 u2 2),Z4102,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2313,Z3227⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3505,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),Z1831,Z2606⟩,⟨⟨Z562,Z3742,Z562,Z562⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z1999 71),(R u117 Z2783 117)⟩,⟨⟨(R u7 Z704 7),Z4018,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1484 32),(R (R Z2191 u44 44) u59 59),(R u57 Z2923 57)⟩,⟨⟨Z898,Z4120,Z898,Z898⟩,(R u65 Z1684 65),Z2348,Z3291⟩⟩,⟨⟨⟨Z421,Z3568,Z421,Z421⟩,(R u7 Z1130 7),Z1854,Z2675⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,(R u91 Z1354 91),(R (R Z2063 u72 72) u112 112),Z2812⟩,⟨⟨(R u32 Z745 32),Z4038,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1514,(R Z2221 u123 123),Z3096⟩,⟨⟨Z952,Z4139,Z952,Z952⟩,Z1724,Z2382,Z3331⟩⟩⟩,⟨⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨Z1003,Z4166,Z1003,Z1003⟩,(R Z1768 u3 3),(R Z2432 u112 112)⟩,⟨⟨Z463,Z3642,Z463,Z463⟩,(R Z1186 u8 8),(R u6 Z1923 6),Z2695⟩,⟨⟨(R u6 Z638 6),Z3839,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,Z2112,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z832 65),Z4062,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1572 91),Z2289,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3446,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1069 6),(R Z1798 u67 67),(R Z2566 u58 58)⟩,⟨⟨(R u91 Z512 91),Z3713,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 Z1252 121),(R u7 Z1967 7),Z2765⟩,⟨⟨(R u70 Z677 70),Z3876,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1465,Z2154,Z2893⟩,⟨⟨Z876,Z4106,Z876,Z876⟩,Z1640,(R Z2323 u125 125),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3512,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1103 70),Z1839,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z574,Z3752,Z574,Z574⟩,Z1306,(R u71 Z2004 71),(R u117 Z2787 117)⟩,⟨⟨(R u71 Z717 71),Z4023,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R Z2196 u59 59),(R u57 Z2927 57)⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4124 u48 48) u112 112),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1696,Z2360,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨Z431,Z3591,Z431,Z431⟩,(R u71 Z1144 71),(R u117 Z1881 117),Z2679⟩,⟨⟨Z609,Z3811,Z609,Z609⟩,(R u91 Z1362 91),(R u57 Z2072 57),Z2823⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4042,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1526,Z2253,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z976 u28 28) u52 52),(R (R Z4144 u48 48) u112 112),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1731,Z2396,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3417,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1035,Z1775,(R u57 Z2497 57)⟩,⟨⟨(R Z471 u66 66),Z3656,(R Z471 u66 66),(R Z471 u66 66)⟩,(R (R Z1210 u72 72) u96 96),(R u70 Z1938 70),Z2699⟩,⟨⟨(R u6 Z647 6),Z3858,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1442,Z2126,Z2850⟩,⟨⟨Z847,Z4081,Z847,Z847⟩,(R u91 Z1578 91),Z2301,Z3199⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3471,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1076 6),(R (R Z1820 u44 44) u52 52),Z2583⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,(R u121 Z1260 121),(R u7 Z1976 7),Z2770⟩,⟨⟨(R u7 Z688 7),Z3880,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1476 u125 125),(R Z2164 u122 122),Z2902⟩,⟨⟨Z884,Z4111,Z884,Z884⟩,(R u1 Z1655 1),(R Z2328 u125 125),Z3245⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3524,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1116 7),Z1843,Z2630⟩,⟨⟨Z578,Z3773,Z578,Z578⟩,(R Z1318 u122 122),(R (R Z2033 u8 8) u48 48),Z2792⟩,⟨⟨(R u71 Z726 71),Z4028,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1493 32),Z2203,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z931,Z4129,Z931,Z931⟩,Z1705,Z2365,Z3317⟩⟩,⟨⟨⟨Z440,Z3611,Z440,Z440⟩,(R u71 Z1152 71),Z1889,Z2683⟩,⟨⟨Z616,Z3820,Z616,Z616⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2080 57),(R Z2832 u53 53)⟩,⟨⟨(R u1 Z795 1),Z4047,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1531 u96 96),Z2263,(R u57 Z3106 57)⟩,⟨⟨Z981,Z4149,Z981,Z981⟩,(R Z1742 u66 66),(R Z2404 u48 48),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z987,Z4155,Z987,Z987⟩,Z1748,Z2422⟩,⟨⟨Z450,Z3619,Z450,Z450⟩,Z1163,Z1905,Z2688⟩,⟨⟨(R Z627 u69 69),Z3827,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1405 91),(R u121 Z2098 121),Z2837⟩,⟨⟨(R u1 Z806 1),Z4054,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1538 32),(R Z2271 u112 112),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3433,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u117 Z1045 117),Z1784,Z2547⟩,⟨⟨Z487,Z3689,Z487,Z487⟩,(R u57 Z1225 57),(R u70 Z1947 70),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3863,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1453,(R Z2142 u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z860,Z4087,Z860,Z860⟩,(R u32 Z1595 32),Z2307,(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z368,Z3495,Z368,Z368⟩,(R u70 Z1091 70),Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3735,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1277,(R u71 Z1993 71),(R u117 Z2780 117)⟩,⟨⟨(R u7 Z700 7),Z3885,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,(R Z2169 u122 122),Z2909⟩,⟨⟨(R Z895 u66 66),Z4116,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u65 Z1675 65),Z2337,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3563,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1126 7),Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z590,Z3782,Z590,Z590⟩,(R u91 Z1350 91),(R (R Z2059 u72 72) u112 112),Z2805⟩,⟨⟨Z735,Z4034,Z735,Z735⟩,Z1500,(R Z2217 u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u91 Z942 91),Z4134,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1720,(R Z2378 u112 112),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4163,Z998,Z998⟩,Z1754,(R Z2429 u112 112)⟩,⟨⟨Z457,Z3633,Z457,Z457⟩,Z1176,(R u6 Z1918 6),Z2692⟩,⟨⟨(R Z632 u69 69),Z3833,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1415,(R u121 Z2106 121),Z2841⟩,⟨⟨(R u65 Z824 65),Z4059,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,Z2276,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3441,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),(R Z1795 u67 67),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z504,Z3708,Z504,Z504⟩,(R u121 (R u91 Z1246 91) 121),Z1952,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3873,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1459,Z2148,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z872,Z4103,Z872,Z872⟩,(R (R u32 Z1611 32) u64 64),Z2315,Z3231⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),Z1833,Z2613⟩,⟨⟨Z567,Z3743,Z567,Z567⟩,(R Z1294 u58 58),(R u71 Z2000 71),(R u117 Z2784 117)⟩,⟨⟨(R u7 Z706 7),Z4020,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1485 32),(R (R Z2193 u44 44) u59 59),(R u57 Z2924 57)⟩,⟨⟨Z902,Z4121,Z902,Z902⟩,(R Z1687 u113 113),(R Z2351 u48 48),Z3292⟩⟩,⟨⟨⟨Z424,Z3569,Z424,Z424⟩,Z1132,(R (R Z1875 u5 5) u53 53),Z2676⟩,⟨⟨(R Z601 u5 5),Z3789,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1356 91),Z2064,Z2813⟩,⟨⟨(R u32 Z751 32),Z4039,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1516,(R Z2222 u123 123),Z3097⟩,⟨⟨Z963,(R (R Z4140 u48 48) u112 112),Z963,Z963⟩,Z1725,Z2393,Z3333⟩⟩⟩,⟨⟨⟨⟨Z161,Z3408,Z161,Z161⟩,⟨Z1004,Z4167,Z1004,Z1004⟩,(R Z1769 u3 3),(R Z2433 u112 112)⟩,⟨⟨Z466,Z3645,Z466,Z466⟩,Z1190,(R u6 Z1924 6),Z2696⟩,⟨⟨(R u6 Z641 6),Z3840,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1427 u96 96),Z2117,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z835 65),Z4078,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u91 Z1573 91),Z2297,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3465,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1071 6),Z1799,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u91 Z516 91),Z3715,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1968 7),Z2766⟩,⟨⟨(R u70 Z679 70),Z3877,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1466,Z2156,Z2896⟩,⟨⟨Z878,Z4107,Z878,Z878⟩,(R u1 Z1644 1),(R Z2325 u125 125),(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z391,Z3517,Z391,Z391⟩,Z1105,Z1840,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,Z1307,Z2005,(R u117 Z2788 117)⟩,⟨⟨(R u71 Z720 71),(R (R Z4024 u48 48) u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2198,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z926 91),Z4125,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1699,Z2361,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨Z433,Z3593,Z433,Z433⟩,(R u71 Z1146 71),Z1883,Z2680⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,(R u91 Z1365 91),(R u57 Z2074 57),Z2824⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4044,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R Z1528 u96 96),Z2257,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z977 u28 28) u52 52),(R (R Z4145 u48 48) u112 112),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1733,Z2398,Z3341⟩⟩⟩,⟨⟨⟨⟨Z187,Z3422,Z187,Z187⟩,(R u117 Z1037 117),Z1777,(R u57 Z2502 57)⟩,⟨⟨(R Z472 u66 66),Z3661,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1213 u72 72) u96 96),(R u70 Z1940 70),(R u117 Z2729 117)⟩,⟨⟨(R u6 Z648 6),Z3859,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1449,Z2135,Z2857⟩,⟨⟨Z849,(R (R Z4082 u48 48) u112 112),Z849,Z849⟩,(R u91 Z1579 91),Z2302,Z3200⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3472,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),(R (R Z1823 u44 44) u52 52),Z2586⟩,⟨⟨Z529,Z3721,Z529,Z529⟩,(R u121 Z1261 121),(R u7 Z1977 7),Z2771⟩,⟨⟨(R u7 Z691 7),Z3881,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1477 u125 125),Z2165,Z2903⟩,⟨⟨Z886,Z4112,Z886,Z886⟩,(R u1 Z1656 1),Z2329,Z3246⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3528,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1118 7),Z1846,Z2639⟩,⟨⟨Z579,Z3775,Z579,Z579⟩,(R Z1319 u122 122),(R (R Z2035 u8 8) u48 48),Z2793⟩,⟨⟨(R u71 Z727 71),Z4029,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1494 32),Z2207,Z3052⟩,⟨⟨(R u91 Z933 91),Z4130,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1707,Z2372,Z3318⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3613,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1153 71),(R u117 Z1890 117),Z2684⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2081 57),(R u117 Z2833 117)⟩,⟨⟨(R u1 Z798 1),Z4049,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1533 u96 96),Z2264,(R u57 Z3111 57)⟩,⟨⟨Z982,Z4150,Z982,Z982⟩,(R Z1743 u66 66),(R Z2406 u48 48),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z990,Z4156,Z990,Z990⟩,Z1749,Z2424⟩,⟨⟨Z451,Z3620,Z451,Z451⟩,(R u32 Z1168 32),(R u6 Z1912 6),Z2689⟩,⟨⟨(R Z628 u69 69),Z3828,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1409 91),(R u121 Z2100 121),Z2838⟩,⟨⟨(R u1 Z809 1),(R (R Z4055 u48 48) u112 112),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1543 32),(R Z2272 u112 112),Z3158⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3434,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u117 Z1048 117),Z1786,Z2548⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3690,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1454,(R (R Z2143 u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z863,Z4088,Z863,Z863⟩,(R u32 Z1601 32),Z2309,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3500,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),Z1828,(R Z2593 u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3737,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1994 71),(R u117 Z2781 117)⟩,⟨⟨(R u7 Z701 7),Z3886,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1482 32),Z2170,Z2910⟩,⟨⟨(R Z896 u66 66),Z4117,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u65 Z1679 65),Z2339,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3564,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1127 7),Z1851,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z593,Z3784,Z593,Z593⟩,(R u91 Z1351 91),(R (R Z2061 u72 72) u112 112),Z2806⟩,⟨⟨Z739,Z4036,Z739,Z739⟩,Z1512,(R Z2219 u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z947 u67 67),Z4136,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1721,(R Z2379 u112 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z4164,Z1001,Z1001⟩,Z1760,(R Z2430 u112 112)⟩,⟨⟨Z459,Z3635,Z459,Z459⟩,(R u32 Z1178 32),(R u6 Z1920 6),Z2693⟩,⟨⟨Z633,Z3835,Z633,Z633⟩,Z1416,(R u121 Z2107 121),(R u117 Z2843 117)⟩,⟨⟨(R u65 Z826 65),Z4060,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1560 u27 27),Z2280,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3443,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),(R Z1796 u67 67),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u91 Z506 91),Z3710,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 Z1249 121),Z1958,Z2753⟩,⟨⟨(R u70 Z674 70),Z3874,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,Z2150,Z2888⟩,⟨⟨Z873,Z4104,Z873,Z873⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2317,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3509,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1100 70),Z1835,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z568,Z3746,Z568,Z568⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z2002 71),(R u117 Z2785 117)⟩,⟨⟨Z709,Z4021,Z709,Z709⟩,Z1486,(R (R Z2194 u44 44) u59 59),(R u57 Z2925 57)⟩,⟨⟨Z905,Z4122,Z905,Z905⟩,Z1693,(R Z2353 u48 48),Z3295⟩⟩,⟨⟨⟨Z425,Z3570,Z425,Z425⟩,(R u71 Z1139 71),(R (R Z1876 u5 5) u53 53),Z2677⟩,⟨⟨(R Z602 u5 5),Z3791,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1359 91),(R u57 Z2067 57),Z2814⟩,⟨⟨(R (R Z761 u8 8) u48 48),(R (R Z4040 u48 48) u112 112),(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1517,Z2251,Z3098⟩,⟨⟨(R (R Z973 u28 28) u52 52),(R (R Z4141 u48 48) u112 112),(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1727,Z2394,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3410,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R (R Z1027 u5 5) u53 53),Z1773,(R u57 Z2490 57)⟩,⟨⟨(R Z468 u66 66),Z3651,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1196,(R u6 Z1925 6),Z2697⟩,⟨⟨(R u6 Z642 6),Z3841,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,Z2122,(R u117 Z2847 117)⟩,⟨⟨(R Z840 u113 113),Z4079,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1575,Z2298,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3469,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1073 6),Z1800,Z2579⟩,⟨⟨(R u91 Z519 91),Z3716,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1973 7),Z2767⟩,⟨⟨Z682,Z3878,Z682,Z682⟩,Z1468,Z2158,Z2899⟩,⟨⟨Z880,Z4109,Z880,Z880⟩,(R u1 Z1647 1),(R Z2326 u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3519,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1110,Z1841,Z2626⟩,⟨⟨Z576,Z3757,Z576,Z576⟩,Z1312,Z2011,Z2790⟩,⟨⟨(R u71 Z721 71),Z4025,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2200,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z928,Z4126,Z928,Z928⟩,Z1701,Z2362,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨Z434,Z3596,Z434,Z434⟩,(R u71 Z1148 71),(R u117 Z1884 117),Z2681⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2076 57),(R Z2829 u53 53)⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4045,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R Z1529 u96 96),Z2258,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z978,(R (R Z4146 u48 48) u112 112),Z978,Z978⟩,Z1736,Z2399,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3424,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u117 Z1039 117),Z1778,(R u57 Z2503 57)⟩,⟨⟨Z474,Z3663,Z474,Z474⟩,(R (R Z1214 u72 72) u96 96),(R u70 Z1941 70),(R u117 Z2730 117)⟩,⟨⟨(R u6 Z650 6),Z3860,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,(R (R Z2138 u44 44) u58 58),Z2859⟩,⟨⟨Z854,Z4083,Z854,Z854⟩,(R Z1584 u96 96),Z2303,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1079,(R (R Z1824 u44 44) u52 52),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z532,Z3722,Z532,Z532⟩,Z1269,(R u7 Z1978 7),(R Z2776 u53 53)⟩,⟨⟨(R u7 Z694 7),Z3882,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),(R Z2166 u122 122),Z2906⟩,⟨⟨Z889,Z4113,Z889,Z889⟩,Z1661,Z2334,Z3247⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3531,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),Z1847,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,(R Z1320 u122 122),Z2038,Z2794⟩,⟨⟨(R u71 Z729 71),Z4030,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1496 32),Z2209,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z935 91),Z4131,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1710,Z2374,Z3319⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3614,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1155 71),(R u117 Z1892 117),Z2685⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2083 57),(R u117 Z2834 117)⟩,⟨⟨(R u1 Z800 1),Z4051,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,Z2265,(R u57 Z3112 57)⟩,⟨⟨Z983,Z4151,Z983,Z983⟩,(R Z1744 u66 66),Z2419,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3382,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z992,Z4157,Z992,Z992⟩,Z1751,Z2425⟩,⟨⟨Z453,Z3629,Z453,Z453⟩,(R u32 Z1172 32),(R u6 Z1914 6),Z2690⟩,⟨⟨(R Z630 u69 69),Z3829,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1410 91),(R u121 Z2102 121),Z2839⟩,⟨⟨(R u1 Z811 1),Z4056,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1544 32),(R Z2274 u112 112),Z3167⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3437,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),Z1789,Z2551⟩,⟨⟨Z501,Z3696,Z501,Z501⟩,(R u57 Z1234 57),(R u70 Z1950 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,Z2145,(R Z2883 u64 64)⟩,⟨⟨(R Z866 u2 2),Z4089,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2311,Z3211⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),Z1830,Z2594⟩,⟨⟨Z557,Z3739,Z557,Z557⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1997 71),(R u117 Z2782 117)⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1483 32),Z2181,Z2911⟩,⟨⟨(R Z897 u66 66),Z4119,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u65 Z1681 65),Z2346,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z417,Z3566,Z417,Z417⟩,(R u7 Z1129 7),Z1852,Z2674⟩,⟨⟨Z596,Z3786,Z596,Z596⟩,(R u91 Z1353 91),(R (R Z2062 u72 72) u112 112),Z2811⟩,⟨⟨(R u32 Z742 32),Z4037,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1513,(R Z2220 u123 123),Z3095⟩,⟨⟨Z951,Z4138,Z951,Z951⟩,Z1722,(R Z2381 u112 112),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3388,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1002,Z4165,Z1002,Z1002⟩,Z1763,(R Z2431 u112 112)⟩,⟨⟨Z460,Z3641,Z460,Z460⟩,(R u32 Z1181 32),(R u6 Z1921 6),Z2694⟩,⟨⟨(R u6 Z635 6),Z3837,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,(R u121 Z2109 121),(R u117 Z2844 117)⟩,⟨⟨(R u65 Z830 65),Z4061,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1571 91),Z2283,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3445,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),(R Z1797 u67 67),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u91 Z510 91),Z3712,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1251 121),(R u7 Z1965 7),Z2764⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,Z2152,Z2890⟩,⟨⟨Z875,(R (R Z4105 u48 48) u112 112),Z875,Z875⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2320,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3510,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1102 70),Z1837,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z569,Z3749,Z569,Z569⟩,Z1297,(R u71 Z2003 71),(R u117 Z2786 117)⟩,⟨⟨(R u71 Z714 71),Z4022,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4123,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1695,(R Z2355 u48 48),Z3301⟩⟩,⟨⟨⟨Z428,Z3589,Z428,Z428⟩,(R u71 Z1142 71),Z1879,Z2678⟩,⟨⟨Z607,Z3810,Z607,Z607⟩,(R u91 Z1360 91),(R u57 Z2070 57),Z2815⟩,⟨⟨Z766,Z4041,Z766,Z766⟩,Z1525,Z2252,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z975 u28 28) u52 52),(R (R Z4143 u48 48) u112 112),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1730,Z2395,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3415,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u117 Z1034 117),Z1774,(R u57 Z2496 57)⟩,⟨⟨(R Z469 u66 66),Z3654,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1202,(R u70 Z1935 70),Z2698⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1431,Z2124,Z2849⟩,⟨⟨Z845,Z4080,Z845,Z845⟩,Z1576,Z2299,Z3198⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3470,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1074 6),Z1812,Z2580⟩,⟨⟨(R Z522 u67 67),Z3718,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1974 7),Z2768⟩,⟨⟨Z686,Z3879,Z686,Z686⟩,Z1471,Z2161,Z2900⟩,⟨⟨Z882,Z4110,Z882,Z882⟩,(R u1 Z1653 1),(R Z2327 u125 125),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3521,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1113 7),Z1842,Z2627⟩,⟨⟨Z577,Z3763,Z577,Z577⟩,(R Z1317 u122 122),Z2023,Z2791⟩,⟨⟨(R u71 Z723 71),Z4026,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1492 32),Z2201,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z929 91),Z4128,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1704,Z2363,(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨Z437,Z3610,Z437,Z437⟩,(R u71 Z1150 71),(R u117 Z1886 117),Z2682⟩,⟨⟨Z613,Z3818,Z613,Z613⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2078 57),(R Z2830 u53 53)⟩,⟨⟨Z792,Z4046,Z792,Z792⟩,(R Z1530 u96 96),Z2259,(R Z3104 u122 122)⟩,⟨⟨Z979,Z4147,Z979,Z979⟩,(R Z1741 u66 66),Z2401,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3427,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1041,Z1780,(R Z2511 u53 53)⟩,⟨⟨Z478,Z3665,Z478,Z478⟩,Z1216,(R u70 Z1944 70),(R u117 Z2736 117)⟩,⟨⟨(R u6 Z651 6),Z3861,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1451,(R (R Z2140 u44 44) u58 58),Z2862⟩,⟨⟨Z856,Z4084,Z856,Z856⟩,(R u32 Z1589 32),Z2304,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),(R (R Z1825 u44 44) u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3724,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1274,(R u71 Z1988 71),(R Z2777 u53 53)⟩,⟨⟨(R u7 Z695 7),Z3883,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1479 u125 125),(R Z2167 u122 122),Z2907⟩,⟨⟨(R Z892 u66 66),Z4114,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1670 65),Z2335,Z3257⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3543,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1122 7),Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z584,Z3778,Z584,Z584⟩,(R Z1321 u122 122),Z2043,Z2796⟩,⟨⟨(R u71 Z730 71),Z4031,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1497 32),Z2211,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z937,(R (R Z4132 u48 48) u112 112),Z937,Z937⟩,(R Z1715 u2 2),(R Z2376 u112 112),Z3320⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3615,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1156 71),(R u117 Z1895 117),Z2686⟩,⟨⟨Z622,Z3825,Z622,Z622⟩,(R u91 Z1403 91),(R u121 Z2093 121),(R u117 Z2835 117)⟩,⟨⟨(R u1 Z802 1),Z4052,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1536 32),Z2269,(R u57 Z3117 57)⟩,⟨⟨Z985,Z4152,Z985,Z985⟩,(R Z1745 u66 66),Z2420,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
