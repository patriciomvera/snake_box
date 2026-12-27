import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2476231 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17181819070) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 120960977551514)) (node (node (lf 9961593105864873607174) (lf 3522841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168319113) (lf 125355600674856) (lf 101716168319113) (lf 101716168319113)) (lf 13624729795) (lf 53332690018385)) (node (node (lf 2080563219) (lf 3195205) (lf 2080563219) (lf 2080563219)) (lf 1450033) (lf 5436448837) (lf 56631493189671)) (node (node (lf 85837127663781805736280084) (lf 3457393) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703145) (lf 12544200348022960848916) (lf 1957999))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 15301927012) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 68725987057693)) (node (node (lf 1187977) (lf 3326245) (lf 1187977) (lf 1187977)) (node (lf 96218878664867) (lf 123157785346106) (lf 96218878664867) (lf 96218878664867)) (lf 15369609413) (lf 141302345490593)) (node (node (lf 88520954929301) (lf 3244369) (lf 88520954929301) (lf 88520954929301)) (lf 1466419) (lf 15906611405) (lf 1044962122311188646)) (node (node (lf 6375612447) (lf 3506553) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 14497136790) (lf 202317522370608))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 12886089792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187619047702560) (lf 139103322218701)) (node (node (lf 12013707411) (lf 3211569) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 14564253893) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3277151) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 14966972619) (lf 7449894987)) (node (node (lf 14966579351) (lf 139269) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 1777817) (lf 25233924184))) (node (node (node (lf 1286289) (lf 3391763) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 98966247473176) (lf 127005338443943) (lf 127005338443943)) (lf 7121298999747529801888) (lf 15101321435)) (node (node (lf 83418980840616371454885892) (lf 3440955) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 1044953874766004360) (lf 13134568224772871192612)) (node (node (lf 102815008776339) (lf 3359079) (lf 102815008776339) (lf 102815008776339)) (lf 101716973625493) (lf 6107603027) (lf 8389501005)) (node (node (lf 123705863954585) (lf 14630469637) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 51133398278171) (lf 1711436585126035516)))) (node (node (node (node (lf 548899) (lf 17249050873) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 53332555817037)) (node (node (lf 1302663) (lf 3277083) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 102266661453876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412128323) (lf 53332287299617)) (node (node (lf 10671562903) (lf 3162439) (lf 10671562903) (lf 10671562903)) (lf 35737416605737) (lf 7315497029) (lf 1612345298024710182)) (node (node (lf 14832345243) (lf 3359091) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 121510330671253) (lf 7449927759))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 88255274414894044026257412) (lf 16644104312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953575611) (lf 123709890978005)) (node (node (lf 1204243) (lf 3375401) (lf 1204243) (lf 1204243)) (node (lf 95669055742114) (lf 138550948364346) (lf 95669055742114) (lf 95669055742114)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 101715631349911) (lf 3375445) (lf 101715631349911) (lf 101715631349911)) (lf 3557187603) (lf 6376005711) (lf 15638257893)) (node (node (lf 4228112407) (lf 3375485) (lf 4228112407) (lf 4228112407)) (lf 94902964506261946789871642) (lf 66526963769429) (lf 202317387923504))) (node (node (node (lf 9740061023700435124228) (lf 3178765) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782947) (lf 14630920282) (lf 2751782947) (lf 2751782947)) (lf 106115691421881) (lf 9298167940976811344076)) (node (node (lf 801725406134829203) (lf 3391797) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 126458467762266) (lf 11879686309) (lf 11879686309)) (lf 15638143175) (lf 15369789635)) (node (node (lf 1269787) (lf 3408225) (lf 1269787) (lf 1269787)) (lf 1387141674136125476) (lf 16040845519) (lf 1630363545496207402)) (node (node (lf 35736342749209) (lf 10200743941) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 123709622493337) (lf 140754200363224))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (node (lf 1035923583015338118) (lf 119856968712216) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933327044768) (lf 15101321423)) (node (node (lf 117108525670547) (lf 3211583) (lf 117108525670547) (lf 117108525670547)) (lf 91277957943850287122169894) (lf 6107553867) (lf 128108474425509)) (node (node (lf 837756402579759250) (lf 3506535) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 6107586579) (lf 7315693613)) (node (node (lf 7084274890716363292816) (lf 15301640197) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 52232909840411) (lf 141304224522429)))) (node (node (node (node (lf 1597573) (lf 17249018049) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 12886007872) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 68725718605909)) (node (node (lf 1695903) (lf 3359007) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 123157382692916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918561476612) (lf 12986944728738600452128)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (lf 91880723694654925561987088) (lf 13758980293) (lf 128108608643271)) (node (node (lf 12684861589) (lf 3506547) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 118761551593620) (lf 16040911055))) (node (node (node (lf 1613957) (lf 3326211) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 12819325087) (lf 121510733455565)) (node (node (lf 5570207763) (lf 3522857) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 125357211287616) (lf 3020251173) (lf 3020251173)) (lf 15503777987) (lf 9445746396616225063072)) (node (node (lf 119309428007063) (lf 3490133) (lf 119309428007063) (lf 119309428007063)) (lf 3959840803) (lf 6375989319) (lf 15638257833)) (node (node (lf 10805829787) (lf 3473789) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 15101272277) (lf 203416228479026))) (node (node (node (lf 368657) (lf 3293453) (lf 368657) (lf 368657)) (node (lf 6912548903) (lf 15302008932) (lf 6912548903) (lf 6912548903)) (lf 141300197744817) (lf 9298154428528259072156)) (node (node (lf 46731190509587) (lf 3522869) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 126458870415456) (lf 15906218149) (lf 15906218149)) (lf 15638143173) (lf 1035953273856082082)) (node (node (lf 50029725442067) (lf 3514795) (lf 50029725442067) (lf 50029725442067)) (lf 103916265447603) (lf 5436465229) (lf 1941613)) (node (node (lf 53328528777241) (lf 12080021509) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504365) (lf 16711950553) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3162391) (lf 1679533) (lf 1679533)) (node (lf 1333091880732508196) (lf 136349643374616) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 5033730115) (lf 14967070879)) (node (node (lf 117110136316053) (lf 3375425) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 1286173) (lf 3441003) (lf 1286173) (lf 1286173)) (lf 4228276247) (lf 51132995625029) (lf 68726792429613)) (node (node (lf 2617548835) (lf 16643981317) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 12765570287955625000986) (lf 140754468700348)))) (node (node (node (node (lf 1335443) (lf 141304224555201) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 14630838362) (lf 55528357404707) (lf 55528357404707)) (lf 35738356244527) (lf 53332555767885)) (node (node (lf 139273) (lf 3178789) (lf 139273) (lf 139273)) (node (lf 32438747488291) (lf 138550545711156) (lf 32438747488291) (lf 32438747488291)) (lf 15369543875) (lf 141302345490653)) (node (node (lf 10330573015638421454868) (lf 3342667) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751766697) (lf 14832771277) (lf 131407143526599)) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (lf 1116998273120764056) (lf 14966907031) (lf 7449976881))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 12080783412) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260897) (lf 139103053766813)) (node (node (lf 3422773267) (lf 3309867) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 119860995244116) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 6778806339)) (node (node (lf 101715094446217) (lf 3440987) (lf 101715094446217) (lf 101715094446217)) (lf 12148170899) (lf 14027448519) (lf 16712016041)) (node (node (lf 10671579287) (lf 57349) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 1843417) (lf 25233924184))) (node (node (node (lf 368669) (lf 3244303) (lf 368669) (lf 368669)) (node (lf 6912598055) (lf 16644186232) (lf 6912598055) (lf 6912598055)) (lf 141300197728433) (lf 53332690034719)) (node (node (lf 46732801155093) (lf 3473719) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (lf 972891882010476680) (lf 59930162274341)) (node (node (lf 10404224882845128286226) (lf 3424613) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995733) (lf 14027448525) (lf 892973)) (node (node (lf 87046200935750735069642768) (lf 12885426181) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860061) (lf 1794139) (lf 208915598770268))) (node (node (node (lf 647185) (lf 3408153) (lf 647185) (lf 647185)) (node (lf 1333091880732491784) (lf 105564391079976) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 5570617411) (lf 1826975)) (node (node (lf 7822230220957683957892) (lf 3506497) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 119860459299010) (lf 1044961022799544484)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (lf 170428463464486) (lf 51132995510293) (lf 138554371768492)) (node (node (lf 2886000675) (lf 1187847) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 122610379350219) (lf 17248936127))))) (node (node (node (node (node (lf 286725) (lf 17181687998) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 122060489179290)) (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 126455112319016) (lf 128105521160357) (lf 128105521160357)) (lf 15235342531) (lf 53332690018337)) (node (node (lf 10256524826167014998022) (lf 3227973) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3288719405) (lf 6241787981) (lf 1612349146651181126)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 12544200349672429617172) (lf 909415))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 15435874311) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 68725718556749)) (node (node (lf 1319057) (lf 3211559) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 125356808634426) (lf 102816082665643) (lf 102816082665643)) (lf 15369674949) (lf 141302345474265)) (node (node (lf 84122774184073) (lf 3342673) (lf 84122774184073) (lf 84122774184073)) (lf 434227) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3539321) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 122060287819926) (lf 1657385143260282928))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 14227767313) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806208975238779502624) (lf 139103322218653)) (node (node (lf 10403111059) (lf 3244337) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 15637995717) (lf 811075)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834789) (lf 16040714443) (lf 7449894955)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 16711884953) (lf 141303956185273))) (node (node (node (lf 1417361) (lf 3424531) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 102264782405656) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545776) (lf 15101321423)) (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 1663051) (lf 1603340847750348836)) (node (node (lf 120407194820755) (lf 3408231) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 5704933443) (lf 8389500973)) (node (node (lf 123708011454623) (lf 14630821978) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 51133398212635) (lf 1711436585126035516)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 12482723847) (lf 12013854883) (lf 12013854883)) (lf 139100905971869) (lf 68725987057755)) (node (node (lf 1433735) (lf 3375389) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 105565196386356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505150531) (lf 12986944728738600517712)) (node (node (lf 10671546515) (lf 3211591) (lf 10671546515) (lf 10671546515)) (lf 3288703017) (lf 7315628109) (lf 1612349146650951718)) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 120960776315076) (lf 7449927727))) (node (node (node (lf 1122437) (lf 3260675) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 16912449543) (lf 95119098552483) (lf 95119098552483)) (lf 12953575599) (lf 123709890977997)) (node (node (lf 1543675923) (lf 3408169) (lf 1543675923) (lf 1543675923)) (node (lf 102266125508770) (lf 116561118134336) (lf 102266125508770) (lf 102266125508770)) (lf 1468216364241534982) (lf 9445746397716005191840)) (node (node (lf 119307817394327) (lf 3391829) (lf 119307817394327) (lf 119307817394327)) (lf 483379) (lf 7449747535) (lf 128108608659625)) (node (node (lf 6375596055) (lf 3391869) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 53332287332377) (lf 811091))) (node (node (node (lf 11342651529) (lf 3195149) (lf 11342651529) (lf 11342651529)) (node (lf 56627600613411) (lf 15033171985) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421857) (lf 8265136760400524181660)) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 136354072559706) (lf 12685025453) (lf 12685025453)) (lf 14564253833) (lf 15369789603)) (node (node (lf 32437673631771) (lf 3440993) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136125460) (lf 8781650092566125297862) (lf 1630363545496010794)) (node (node (lf 53328528793625) (lf 10201636888) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 16711885013) (lf 140754200363192))) (node (node (node (lf 1679493) (lf 3195157) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (lf 9445602263833815416992) (lf 15101321375)) (node (node (lf 117110136283283) (lf 3277119) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 6107521091) (lf 130307497681093)) (node (node (lf 981871590655615122) (lf 3539303) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 12470404363979179180050) (lf 8389501005)) (node (node (lf 8264866511433774596240) (lf 15301910628) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714816837451367415836) (lf 50033349713947) (lf 139104127525053)))) (node (node (node (node (lf 1204359) (lf 17248821441) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 14227767303) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 51133398294557)) (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 11953940561512599404548) (lf 12986944728738332016672)) (node (node (lf 13745439023113) (lf 3195211) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 14832738507) (lf 128108608643239)) (node (node (lf 14832345237) (lf 3539315) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 120960574849172) (lf 16040911023))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 11274616849) (lf 125905692565667) (lf 125905692565667)) (lf 864796144299262110) (lf 139103053766869)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 126456722931776) (lf 3288703013) (lf 3288703013)) (lf 1695943) (lf 1859683)) (node (node (lf 88520954912905) (lf 3539285) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 7449731143) (lf 16712016101)) (node (node (lf 10805829783) (lf 3506557) (lf 10805829783) (lf 10805829783)) (lf 105016045559987) (lf 1777877) (lf 1859763))) (node (node (node (lf 630801) (lf 3326221) (lf 630801) (lf 630801)) (node (lf 3154436131) (lf 15435874321) (lf 3154436131) (lf 3154436131)) (lf 141300197744801) (lf 9298167940976408625308)) (node (node (lf 46732801122323) (lf 3359031) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 15637979273) (lf 1876069)) (node (node (lf 50031738724379) (lf 3539297) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 6510223439) (lf 893029)) (node (node (lf 53330676293661) (lf 12080685108) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 15101272217) (lf 1153058409375531192))) (node (node (node (lf 918828892453732484) (lf 3211543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920688686960707141640) (lf 138548666662936) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5570601027) (lf 14967070927)) (node (node (lf 117110136348821) (lf 3408193) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 120410416439491) (lf 1062977070778040516)) (node (node (lf 1946378261) (lf 3457387) (lf 1946378261) (lf 1946378261)) (lf 3422871575) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 2885984291) (lf 16644087928) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 12765570287955624935450) (lf 139104060407996)))) (node (node (node (node (lf 1597587) (lf 141303956119745) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 15033171975) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 68725987057749)) (node (node (lf 270353) (lf 3195173) (lf 270353) (lf 270353)) (node (lf 3959808043) (lf 105565599039546) (lf 3959808043) (lf 3959808043)) (lf 125907840311491) (lf 123710025212065)) (node (node (lf 10330573011789929414664) (lf 3391821) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 797232803100295312) (lf 15906513101) (lf 127008828350631)) (node (node (lf 2214846491) (lf 3424633) (lf 2214846491) (lf 2214846491)) (lf 1116994424494424216) (lf 14899937478) (lf 7449747505))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 12482723857) (lf 125906229469349) (lf 125906229469349)) (lf 35738356162593) (lf 123709890928845)) (node (node (lf 82814444134824463330082835) (lf 3391789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 123159530176596) (lf 7315234853) (lf 7315234853)) (lf 15503777987) (lf 6778806307)) (node (node (lf 119309428007061) (lf 3490139) (lf 119309428007061) (lf 119309428007061)) (lf 12550824099) (lf 14966989007) (lf 1117020816129425576)) (node (node (lf 12819095707) (lf 1105925) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 16711950553) (lf 3080313))) (node (node (node (lf 630813) (lf 3260687) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 16912449553) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197728417) (lf 1576312652513787934)) (node (node (lf 46732801187861) (lf 3522871) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 138553766936676) (lf 3288719399) (lf 3288719399)) (lf 1044949476048404616) (lf 1603340847750594628)) (node (node (lf 10404368998033204142098) (lf 3457381) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 15101206735) (lf 8389501029)) (node (node (lf 87046201075363972919820304) (lf 12885991488) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221977645) (lf 52233044189267) (lf 208915598770236))) (node (node (node (lf 385055) (lf 3424537) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 1843297)) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 1679437) (lf 1062975421309026468)) (node (node (lf 4093878293) (lf 3375473) (lf 4093878293) (lf 4093878293)) (lf 170428463464470) (lf 12544200349672429731908) (lf 130307430383788)) (node (node (lf 3422871587) (lf 1105937) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 121510733373595) (lf 17248805055))))) (node (node (node (node (node (lf 548869) (lf 140753462083774) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 11275395112) (lf 12013838499) (lf 12013838499)) (lf 139101174472877) (lf 1810525)) (node (node (lf 1433745) (lf 3195163) (lf 1433745) (lf 1433745)) (node (lf 128105521160329) (lf 136350717116456) (lf 128105521160329) (lf 128105521160329)) (lf 1017924579749298371) (lf 53332689952801)) (node (node (lf 87421443301523) (lf 3293509) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622121) (lf 7315529805) (lf 1612349146651181094)) (node (node (lf 10537361557) (lf 3506545) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 121510599237829) (lf 909391))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 15436144742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11732417495893935505438) (lf 68725718556701)) (node (node (lf 1450129) (lf 3227943) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 141302345474257)) (node (node (lf 101715094462613) (lf 3195219) (lf 101715094462613) (lf 101715094462613)) (lf 3959857203) (lf 5436465227) (lf 1071983720075411622)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (lf 33539064422427) (lf 14899789974) (lf 1657385143260282928))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 14228267092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187619047604256) (lf 139103053717709)) (node (node (lf 12013723795) (lf 3309873) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 123159932829786) (lf 12684992683) (lf 12684992683)) (lf 13356277897) (lf 811043)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834773) (lf 14966972615) (lf 6644391979)) (node (node (lf 8191210140627843104918) (lf 1089553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855786745484361882) (lf 15101272277) (lf 141303956054201))) (node (node (node (lf 1679505) (lf 3490067) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 105563317338136) (lf 783718705347707014) (lf 783718705347707014)) (lf 9445602264933595545760) (lf 1843423)) (node (node (lf 117108257235091) (lf 3244349) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 50032947060803) (lf 130307766132963)) (node (node (lf 120409073901723) (lf 3424615) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 5704933395) (lf 8389501029)) (node (node (lf 106113677893785) (lf 15033171973) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 52232909905995) (lf 141304224653533)))) (node (node (node (node (lf 1204357) (lf 17249050817) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 12483354682) (lf 15235113123) (lf 15235113123)) (lf 7084401006900703232156) (lf 53332555816989)) (node (node (lf 1695879) (lf 3391773) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 116560312827956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042021443) (lf 106389051217826615441096736)) (node (node (lf 711652314142883974) (lf 3227975) (lf 711652314142883974) (lf 711652314142883974)) (lf 4362477613) (lf 100344827939109294114947140) (lf 13208364209366475784230)) (node (node (lf 12684894365) (lf 3424627) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 990910679573102740) (lf 7449927759))) (node (node (node (lf 1220741) (lf 3293443) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 12953575583) (lf 139103322218715)) (node (node (lf 1812111379) (lf 3424553) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (lf 13893165251) (lf 9445746397716005126304)) (node (node (lf 101715094462601) (lf 3424597) (lf 101715094462601) (lf 101715094462601)) (lf 417827) (lf 6375989323) (lf 16712016103)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 66526426865689) (lf 811059))) (node (node (node (lf 6198790635083801870468) (lf 3244301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154452519) (lf 15033573472) (lf 3154452519) (lf 3154452519)) (lf 141300197744829) (lf 9298167940976811344028)) (node (node (lf 29138736029715) (lf 3473717) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 138553095848026) (lf 15906250925) (lf 15906250925)) (lf 15637995657) (lf 15504007363)) (node (node (lf 50029859676187) (lf 3473761) (lf 50029859676187) (lf 50029859676187)) (lf 1387137825643986964) (lf 1712209) (lf 1630362445313294378)) (node (node (lf 53330676293663) (lf 11274616837) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 14564368537) (lf 140754200232120))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 125354526933016) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 14967070927)) (node (node (lf 99516339658901) (lf 3309887) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 12175256455500821782594) (lf 130307497681061)) (node (node (lf 981886983952629915) (lf 3359083) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163456660) (lf 1744981) (lf 8389500973)) (node (node (lf 8265006124671624773776) (lf 15435874309) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187765) (lf 12765570287955625001034) (lf 140754468831452)))) (node (node (node (node (lf 1335431) (lf 141304224751841) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 14228185172) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154485291) (lf 126455917625396) (lf 3154485291) (lf 3154485291)) (lf 13758931139) (lf 12986944727638820388896)) (node (node (lf 48930482233367) (lf 3244363) (lf 48930482233367) (lf 48930482233367)) (lf 106114751783085) (lf 15906480331) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3252619) (lf 14832607389) (lf 14832607389)) (lf 864792845361676440) (lf 990910679573102740) (lf 131407076245678))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 11275477032) (lf 125906229436579) (lf 125906229436579)) (lf 1581121) (lf 121510733455517)) (node (node (lf 3422740499) (lf 3195179) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 136352327729216) (lf 4094042157) (lf 4094042157)) (lf 15503843527) (lf 6913040483)) (node (node (lf 101715631349909) (lf 3359067) (lf 101715631349909) (lf 101715631349909)) (lf 12550840499) (lf 7449862223) (lf 136904835899561)) (node (node (lf 12819112095) (lf 3539325) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 16711885013) (lf 1851570))) (node (node (node (lf 237573) (lf 3162383) (lf 237573) (lf 237573)) (node (lf 56628003266595) (lf 15436226662) (lf 56628003266595) (lf 56628003266595)) (lf 106115557171361) (lf 1826911)) (node (node (lf 29139004497941) (lf 3408183) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 138553498501216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638143113) (lf 59930162520101)) (node (node (lf 50031738740763) (lf 3375461) (lf 50031738740763) (lf 50031738740763)) (lf 101716973740181) (lf 6510223437) (lf 1024109)) (node (node (lf 53330676293657) (lf 12482723845) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860085) (lf 136904298930329) (lf 2072701))) (node (node (node (lf 253969) (lf 3227927) (lf 253969) (lf 253969)) (node (lf 1333088032240467976) (lf 98967321215016) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 6644342851) (lf 14967070879)) (node (node (lf 6641530511650192507012) (lf 3440961) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 113263389532354) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3506539) (lf 2214830101) (lf 2214830101)) (lf 4228177943) (lf 51133264076821) (lf 139104127590573)) (node (node (lf 3422855203) (lf 16912449541) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 12765561280206010400794) (lf 1153060608667254972)))) (node (node (node (node (lf 1597603) (lf 1157563659344150720) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 15033491552) (lf 29140078370853) (lf 29140078370853)) (lf 4362592303) (lf 53332555767837)) (node (node (lf 401425) (lf 3227941) (lf 401425) (lf 401425)) (node (lf 3959775267) (lf 116560715481146) (lf 3959775267) (lf 3959775267)) (lf 125908377182403) (lf 141302345490649)) (node (node (lf 10330573015638421454856) (lf 3440973) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 864788446912544912) (lf 14832738501) (lf 1071984270166999238)) (node (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (lf 1116998273120665752) (lf 122060287819926) (lf 7315529777))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 12483436602) (lf 125906229502117) (lf 125906229502117)) (lf 35738221944865) (lf 139103322218709)) (node (node (lf 10134659219) (lf 3440943) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 15503843527) (lf 843875)) (node (node (lf 6789122479188201341064) (lf 3539291) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824083) (lf 16040730831) (lf 7449976931)) (node (node (lf 14966579355) (lf 1089543) (lf 14966579355) (lf 14966579355)) (lf 855787295844221098) (lf 15101272217) (lf 25233924184))) (node (node (node (lf 630829) (lf 3293455) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 16912621692) (lf 96218610196643) (lf 96218610196643)) (lf 141300197695665) (lf 1576312102422429726)) (node (node (lf 83417800140907063963435012) (lf 3359035) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (lf 1044953874094915720) (lf 1603340847750594596)) (node (node (lf 120407060603027) (lf 3506533) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447589) (lf 15101206733) (lf 7315693645)) (node (node (lf 123705863954589) (lf 14227767301) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 52233044189259) (lf 208915598639164))) (node (node (node (lf 647199) (lf 3473689) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 1677910035) (lf 3547567) (lf 1677910035) (lf 1677910035)) (lf 16040583343) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3408241) (lf 6241361941) (lf 6241361941)) (lf 170427658059798) (lf 12544200349672429731860) (lf 138554371571884)) (node (node (lf 6644097059) (lf 1187975) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 122060556427466) (lf 16040845503))))) (node (node (node (node (node (lf 548883) (lf 15973728446) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 12080021511) (lf 15235063971) (lf 15235063971)) (lf 139101174472861) (lf 53332555817045)) (node (node (lf 1695889) (lf 3244315) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 138549740404776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 53332555735073)) (node (node (lf 10268893331) (lf 3342661) (lf 10268893331) (lf 10268893331)) (lf 4362477615) (lf 6241755205) (lf 13208364209366475784230)) (node (node (lf 12684861595) (lf 3539313) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 121510599237781) (lf 909359))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 16643981319) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405487) (lf 105180088500219139439820828)) (node (node (lf 1712273) (lf 3309863) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 136351925076026) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 9445746397716005191888)) (node (node (lf 88520954929289) (lf 3342675) (lf 88520954929289) (lf 88520954929289)) (lf 3557187619) (lf 5436465223) (lf 136904835916005)) (node (node (lf 6375596059) (lf 3219847) (lf 6375596059) (lf 6375596059)) (lf 32439015923739) (lf 1777753) (lf 202317522141232))) (node (node (node (lf 9739988966106397196292) (lf 3293449) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 1441187618913386528) (lf 139103053717661)) (node (node (lf 12013756563) (lf 3375413) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 125358956118106) (lf 15906218155) (lf 15906218155)) (lf 15638077639) (lf 15504023779)) (node (node (lf 7969822190145161560200) (lf 3375457) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140480991253) (lf 16040714439) (lf 1630363545496207434)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 136904298930389) (lf 136904835801273))) (node (node (node (lf 1286277) (lf 3522835) (lf 1286277) (lf 1286277)) (node (lf 1035923583082487942) (lf 116558433779736) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933595480224) (lf 15101321375)) (node (node (lf 99516339626131) (lf 3277117) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 6107537483) (lf 128108474425541)) (node (node (lf 120409073868947) (lf 3457383) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 6107586627) (lf 7315693645)) (node (node (lf 123708011454617) (lf 15033475168) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 52232909905947) (lf 141304224653501)))) (node (node (node (node (lf 1335429) (lf 17249018081) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 12885426183) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401632412) (lf 51133398294605)) (node (node (lf 1433759) (lf 3490077) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 119858847760436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 12986944728738600517664)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (lf 4362477609) (lf 14027432139) (lf 131407277777123)) (node (node (lf 14832378013) (lf 3473779) (lf 14832378013) (lf 14832378013)) (lf 136902151184553) (lf 120960776315028) (lf 7449927727))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 10200743953) (lf 125905424130211) (lf 125905424130211)) (lf 12819325103) (lf 123709890977949)) (node (node (lf 3422724115) (lf 3457321) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 123158187999296) (lf 3288703019) (lf 3288703019)) (lf 1630403) (lf 9445746397715736690848)) (node (node (lf 119307280507017) (lf 3473749) (lf 119307280507017) (lf 119307280507017)) (lf 417811) (lf 7449731147) (lf 136904835915945)) (node (node (lf 86441664369572614550798358) (lf 3441021) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584825526706189451290) (lf 66526963769369) (lf 679987))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 56628003282983) (lf 15301640209) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744825) (lf 9298167940976811278492)) (node (node (lf 46730922074131) (lf 3506485) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 125359358771296) (lf 12684992677) (lf 12684992677)) (lf 15638077637) (lf 15504007331)) (node (node (lf 32437539397651) (lf 3490145) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136010772) (lf 53331750412365) (lf 1630363544824922154)) (node (node (lf 35736342732825) (lf 11275378728) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 136903762026649) (lf 136904768684216))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 126454038577176) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 1827035)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 120410416455883) (lf 125909316706469)) (node (node (lf 981886983952621714) (lf 3391851) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228276263) (lf 48933972369477) (lf 68726792429645)) (node (node (lf 1335331) (lf 15436128358) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 104575551798932480008470554) (lf 140754468831420)))) (node (node (node (node (lf 1597575) (lf 141304224751809) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 14630469639) (lf 29140078338083) (lf 29140078338083)) (lf 4362592315) (lf 68725718605853)) (node (node (lf 1187857) (lf 3522851) (lf 1187857) (lf 1187857)) (node (lf 3959791659) (lf 136351522422836) (lf 3959791659) (lf 3959791659)) (lf 14295802051) (lf 123710025212121)) (node (node (lf 10330320810210796666888) (lf 3293515) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751783081) (lf 14027432133) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3375481) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120764072) (lf 14967054535) (lf 7449976913))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 12080021521) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260913) (lf 139103053766861)) (node (node (lf 5570224147) (lf 3244331) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 138551351017536) (lf 7315267629) (lf 7315267629)) (lf 1892551) (lf 827491)) (node (node (lf 119307817394325) (lf 3391835) (lf 119307817394325) (lf 119307817394325)) (lf 12148170915) (lf 14027448523) (lf 15638241449)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 14564368537) (lf 2039929))) (node (node (node (lf 368645) (lf 3211535) (lf 368645) (lf 368645)) (node (lf 6912532515) (lf 16643981329) (lf 6912532515) (lf 6912532515)) (lf 141300197728441) (lf 53332690034767)) (node (node (lf 46731190542357) (lf 3424567) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (lf 1044953874766020804) (lf 55531981545509)) (node (node (lf 50031738707987) (lf 3391845) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995749) (lf 12396644407632502292496) (lf 893005)) (node (node (lf 87045020344130017658339344) (lf 12483338298) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860077) (lf 16711884953) (lf 68726792364093))) (node (node (node (lf 385041) (lf 3375385) (lf 385041) (lf 385041)) (node (lf 1333091880732508168) (lf 102265856147496) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 5033746499) (lf 1827023)) (node (node (lf 7822122132367603810436) (lf 3473729) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 119860593524939) (lf 8707908163813707907236)) (node (node (lf 4093911069) (lf 3539307) (lf 4093911069) (lf 4093911069)) (lf 1396149972701069334) (lf 48933972254741) (lf 138554371768524)) (node (node (lf 6644080675) (lf 16912523388) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 12765570287405265141786) (lf 17248936159)))) (node (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 15301640199) (lf 55528357437477) (lf 55528357437477)) (lf 4362592287) (lf 68725987057741)) (node (node (lf 663569) (lf 3309861) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 119859250413626) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14295867589) (lf 141302345490641)) (node (node (lf 10330573015638421438472) (lf 3211601) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 864788446912512144) (lf 15906480325) (lf 1071984270166999206)) (node (node (lf 4228128799) (lf 3473785) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 14899937430) (lf 202317522370640))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 12885426193) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187619047702576) (lf 123709890928797)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 126458065109076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14027382981) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3277149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 837768498751226002) (lf 13893198023) (lf 7315677259)) (node (node (lf 12819095703) (lf 1106053) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 2040025) (lf 25233924184))) (node (node (node (lf 9887797121271134814212) (lf 3326223) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 92369177608216) (lf 127004935774371) (lf 127004935774371)) (lf 141300197630113) (lf 15101321435)) (node (node (lf 83418980732527781374738436) (lf 3391803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 1044953874766020744) (lf 1603336999258325028)) (node (node (lf 120409073885339) (lf 3539301) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 1008921229322190992) (lf 7315693613)) (node (node (lf 106113677910169) (lf 14228168788) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 51133398278219) (lf 1711436585126035516))) (node (node (node (lf 647215) (lf 3490073) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 123156577386536) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 53332690051105)) (node (node (lf 2080579607) (lf 3178821) (lf 2080579607) (lf 2080579607)) (lf 8781505959783715651750) (lf 5167996997) (lf 1892455)) (node (node (lf 6241624093) (lf 3441009) (lf 6241624093) (lf 6241624093)) (lf 170428463366166) (lf 12544182333624451366932) (lf 1135037413527748780)) (node (node (lf 87650737709102135901454371) (lf 10200743943) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 122060556427418) (lf 17181819102))))))
set_option maxRecDepth 524288 in
private def p2476231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200440187810caa199433c86770cde279404a89e10f2627b435e84450d261a3c3ce85e30e8d30a64048c278f7a27c2612c76516c9308e1fc83be984309d44e64c1f907223da60ec6bd1837267c5958704983312940394c17879e1f7260ac839115d304e3d888c7136e26225ddc7330f910e8e4e18021101a1fc43f786450c8e07163ba807280072eec0e283a300052f4625785a08007000c08a80fb06e22f42608c61b0b05303e1c787ca97a327640a48027004a008c4088c0d13c22bcc4e68bd113a20d344648835115609d25e8c811004e008c1c287cd0b6a09d44ee88b116fe20f44994af3871e2f6a1d1c1c701f607545fa89e4838b2eec08a800313e22f8c4e680fb03462bcc1b889f1004e00945e889d913e20e040e28415029230344f08ba907462bfc4ea4c0d8cde302e2ff86030b4a1204289853f09e92ea61c081c7180611942018ba898131f043ee8c07933230164d689aa980720345d4c7bd13ea26640edc60b106a26ac3ee41c593b210540e38149138626ec02a89c1000226e44f281db1126208442a888302b2108404086651026148c0e28469062e0252579c1c7004e00940ea843913ca1ef44cc883511920d3c4e8814900aa270400089b9082e10744ea8159066a2ea4442852315e530062dd8bdf90361f225ddcbdf13e2000c08a814901f62eea5ffc5b50f9d2ff62da87cc97eb16ec40786650d5e168c26387c896ff00a40128b7e97772eec4e68bf513a2270c4dd8029004a2ff445488ab107e20d4469892b06f21ebc195857f13aa27745af8be10cee279459c81d515fe27625fec027004609d25fdc3850f952fe62df87c897ef16fc5df4bf5804e0094191834d06f22c0c4634bf3871e2fc639c8bc097df10a457f4bed92ae1c145f5c83512c52fa639c8bbe97cf1ce43e44bdf8006045407d8bde97cb16e42cf4bdf97be27345f1c02700462dee5bd8274974b2e9445746718ce216925efcbdf06421eb43d78323065627445d9c9d517c627641c083ed176627a411d836497c707544f287bd005200944cc8835125615fc4ee8be18b622d825efc37916032c044694bdd8cee19e404a4bdb8e721f2a5ecc6290bfd234641e88d097af19bc4014bd58afe2f4e5e6892a97a327445e7c34d11922f3641a8bcb93321ef25e4c40500e52f1e4cc8b8f935a23241a64003971e273408a81a301f60dcc1ba800313e22eee39c8bba926320ec498495b92b6260c4974bc5869a233e4988951119d2eee5dd89d9071e2f025e1c9ad12552f062df87ce977f0e243e74bbd964223325ddc1d513ca2ede2dd8b71901e1f22001cb7100052ea64e189bb0cca2ce41e281c5100e0bdc04a4b7183aa27942dc8b618cca167a001c9d9139a091c0138025000627545b08b7113da1efc5dc899913d220d4464834d13a20e041f68bb6800727644e68247004e00940018ba916e227b43df8997133220fc41a88dd11920eac1a683c713a20e045dc8bb713d12ee635a8bb2976f26ec010823b06ca1ecc19c83370df2126400f4ba9939a2d861238ba8914b1d944f440039382001400189b905c22d84040885910522294486825b0d7a1e0c25587c10e062ed65b38996976700a40138bb18dbe2ebe59a87be971b266c4ce897e96c32c044b08b8d16c2278435e878d0e0612a45d6c66f0b492eae30587dc97532dc44f68029004e1efc4cc883512ae1cdc4f48ba78d6a1b7a5d2c983133d2d863c686bd12c2262438184a916fa2d844ee4ba38f962e861c28b9f869a27425cec83f11b92e6e40687ec97330c945cbc027004a0d325cac4b716f92dee457883916f52e4e2548b7c971b091c5c64b918e4e1f225c7c0fb022a091c1288b8d96e227b25bdc99f0f7d2dc60148027004a2dc425b899916fa20d44ee892b12ae15fc3d586df16f52e2e2e587c8971312dc3904b87932a24325c2c6bd0f612e0e2548702970318142f64b7f8ac215fa5bec5b30b412dee4f48b798d8e1ca43904b77902616e433286ae96672ccc4644b75901a2dce20187ee96e31efc4f88b6f896e16fc2d04b6d864a0f541a44b6b864609441a68b698e12231c5b3c9b712c12d9635a86dc96c7203c2ea87cc96c315843d84b3f8a262cfa5afc5b50b3d2d76088837a96b70b6414f4b599222269447f4b4b8a8e2d2a5abc7930a8e02525aac6b70ea61d225a9c25f0e5e1c825a8c6b70eb61d1a5a7c9a9169b26dc4b64b4b85fa02525a4c6cf003d2cee3648b3a968f1e0c5684b4584e22d0e4b08b41936e22a259fc5150fd92cf61db85fe96771b2c00f4b39886210bc04a4b378d961ed259ac957166726b44cc4b3194d603645484b2f86f21c14596c8d91657260c4b34b2984ae096457acaf500152c9e2188679100d2c960ca83be9647059c2ff4b219072256a58fc25106f12c7637d86f30e6a08fa584c00b04462c2258dc63700e52c6619d833d003d2c5e2e085a0962b215c589c05f162320944254b0f8f061c12586c81f00152c2e0058b0980be207c4d28848960f0de4582c997160726dc4694b01907e265c3dc4aff866a0fb41df4afd8eca2bee1ef87da95f312dc2cd44ad895a2bde279848495eb020441189a710ad2bce4128af190ae0202577c7d915db20dc4d74aeb931226dc4cb4ae989be137428b855e86b708d419c835b003e12742c84ae781e21642572c4a30b152b8e0b4800d00e5) (q (ReplayFast.packedGroup 6 0x16cc5d94c0d805200946084bb3937600845dc89e9174227341c0823b17662f8c4ea83ad078e0d9419c83370b4212bc00f4be3866a0fb41b24bb39742273419087ad0f5e0cac5d94ba184a22f8a42fc839000a03ec4f8802500461ef44d0883b10fe047c0ea89e50b722e82419c0811066217a5d0c023004a27c43de89a1107621fc08f81d513ca266441a892b173f2f8462d89dc93830f541d649b98b062772458c92b135a252241cc5bf107122be3d7857e907322c407d89b913b2317c4e88323115e20e44668ba0937322c400280fb0052009401189b913ba270420a8b9f13ca075408f8879106a24ac2c1860717eb2f5c4f049c1937227745cf89c113c92e7e4e189bb0cca168c40187ff169606d45fa49c18052009401181d5023e21e443d8835106e24ac47a85830882181430d83c70fe227d24dcc025004622bc41c887d023e075460648af8f9222bc61b8c20916322c400280fb00520094011880f101227944fa81d5023e21e443d8835106e24ac4a589b916be30444ee49b98caa19bc347860b13c122c640889d8800b001445889f0921b100c3f848b181f630ca456c83d116100162d3800513b2204462f89d1064622b41ba8c61115620d44648ba0915b169c07d881118ae3142414c99d115909ce39c87ce800b169c07d8005105210541ba8c53100627b433289e50b56277435e8b7d09521f241398c6e9053045407d8c3b1871001607f81150b4e03ec4dd89c1004e009401080051372307c1ba8417083a27546248c53101e2e7c04089ed13ca27d442c85ab105227744868b7d16be12ac257866f163227843da860b0d6609cc4e68be913a20f7c63bc34f168731c43ee4273804e008c187827316861c2260fc5a7004e00946298b9f13da27d460f89cd17d227441ef844100aa0d3a60fc0270046094460f4c758052009c5d34c7389461bca638caed119531be39c89cc98db2bb44964c6b8d6a1c0a634c6b50e11319e35e870498cb31544554c638cee313e3c887fe971f12dc38e485785f202522f1c8371295015644288f28007000c07d8025004601544ec85e306ea0dc442b8b8f189d2e8e00f80eb01912e3e4ec802500462e3c08f887910fa20d441c88c9115e30845d14b8f93b2009c01285a718be27446308b8f115531862d387c91843009c01187391841317e1c287cc90af00940118856989f27c46198c4e98bb21fc41d8c2793421ef25e3cbc70f7522164d688c88bc7000c07d8025004622142f18c57023e21fc41d89a1186e309a5d1c027004a2e8a62dcb7f13c2316632f859e9743009c0128ba10f9930de2df8c3698af30cc61d89f098a7169c61445e3800605242f18c5298ab26b44ab4c53804a008c08f8877107e234c1bc8323065627445f789d48bc7221407d85a70bc6314601380230f9a0e141c789d1139a0c8c13a8379160622a242bc85718a12216001802500462214628c81113e2313e3de8c4d823e312e4d08c2f92a221fa5eec5b517d1221607d88579022178e61989f080ab000c0d1814901f6270c4dd80551382008400089b90bc62f746178415083a105c4ea8159110a209442b80810a46312440088030cca19e44f280950b560bdc4ee83c516fa12bc58c4c49986627c44dd8021173e203c4fa89e50b56154c4ee8b7d16be12a425b84af0caa19bc4f68b1913c21e243da860b0d661a443868b67128d30be6178c39986627c42d3802700461f2439c89cd183f09d418788af183e1112617cc39029230cc4f88b9f13ea30bc407844113ca23cc2d5883513ba26ac5af866f17562782623c49f0b1530d646989b711e12f762f185a70006068c07d8375186a30e45ee8c3713e130ee2d38c378f922dbc61b4bdd987627d46218bdc988b20dc4cd4c4391ea310641b899b0f75220e4d288829873169c3fd859e986b30d461c4c3f932e1eea61ec99b133a23d261dc5a7138600842d685af13ba279431e858b0b1e127c3f887ed03220b4c0394c39986627c42d389c31376200440187c90a9219e404a8793186f27b439c8251139930d60a485a7004e00945cf89f5185e1104479883511920d3c4e88c3313e22dbc4f6825117d22732619c5ad0b5e2774606cbe113c92e7e405880913ca16bc4f845e3800603ec0128023023e21dc43c887f107e20d441d88d3125626842f18b9f0f7a27c420a8379138626ec01480250f5e0cac6064c29896e1682606c57f13aa277459c867716bd2e7e20a887b106e23d40d18373173e27d45eec415138626ec02a89c1000226e42208445079e0b6c4ea8159110a209442b80810a462ce25cfc87f1076268443d883711ea21e441a892b0052009461487bd13e22e7c2da89dd0b06110430283c70fe1178e43f883b134221ec41b894b11ea21e441a88c910ee20fc4b681490bc627d4606887b106e23d443c88351192270c4dd8027004a30bc1a789d10882105c4ea83351002200c1e282f717b930c633b8094981b068c0a480fb00aa270400089b9185e110420e841702b22214412885701021ef44f8880f13ca154c60686930cae27822f1cc290292270c4dd8027004a178c4008803082e19e433b89d5012a0bdc1e083c707f20d3c4e84c2f878e0f7c1e789d113aa30b619a83be9857269c4424b9f90fa20e44578879106a232401380250f9a30ac4e68389173d30ae0138023061e09e22f1c9c31376) (ReplayFast.packedGroup 6 0x18c4e38205047d335e66b8379131626b446a4d13932e0c8c4c4c83f13121ec2688c01900361b42629cc5312552d264fe89c70d9a2d222f1c1d50f7a1a3c2f1899a9a1f0f1c3ee4d0d861e09da685c4871a0d34260ea868e9a0f12a426c4d058f9a112404280831a070fe42194d0187120e1451a8a4119ff0c3c3d04cfd87121f2a67dcb350db92bae3d88aeb0f7d33e62d98a44997332e467bc5a7175e33be3a9887f19bf1adc36e4cbb89ea180a5e6cbaf0db923ee36887b4907b20f447d4aed878e032c1af834f1471226e41d8cda90ff17e465c484986560dea41dcaed12b117e62d38bcd0bf12096136843e9043105c1bd45f98b8226ac2d98a450bf229743ad85b9149a186c3ec45f992ae209451a8221043e08542df887f0b6629145188a59147224ac2d3808700ca01844e385f901960d7c07b801b015202fc27a889b19c627e44e180970f82266c41b894b10761234005881f1042212402f861d03a215f42b08a491976180a41dc6b70db6337c3a886050fe517e64ab85bf14b2209451a8221043e08542d98a4519c628c451c892b0da6169c03289c70b7229342fc8487094e337c236860519b220ec67645f98b7e209451a822110fe16cc51c86d30bf233bc676c06500c6339a2fcc5a7104a28d41108a390b7e296443f87c10cf6255c5228ce31462085410f892b04221adc043808313fa019403086050c9633b466f85f909ea12042468cd910760dac64785a499eb1814679c4870b2533c63a887f299db28d44cb883f12c233b41b58cef88060e72676c9fd138e1ecc19b8339003e121425484bb14aa3386128870890ff209451a8221147226ac108887f14ba1d6c2d985c1148a33841e387e10b72186c526487f90fe17045184ceb8ac615945854ce9960a0dea43fc825146a16fc52c82211472255c10886d30b4e21fc2d88a4d19d20f1c20183f9148228f40ea87c1133620dc20b88f5088133a6032806306da161c673c77b0fe520ee1e384031076290243fc10f044228e410a821f0422169c5228ce1078e100c5208ce310fe27f44e380cb19b20da42368ce5866e0ce400f4ce38d6e1d7424786da90ff226c41dc1d50f82266c4d08837107623d443f844704de047a670c061138e0d941b6833901ed337e35b86db0b0615ec3ae856319b1337646989b710ed336e3ad87da99b327e44e18097019e035c5854cd786561ec266ac3c706c9334e40487ec99a312a426d4825904a255c667c6b719971d4c36d4825904a121c6658a54999b269c4114ccb814e028439884b709b533260ea8446998f2c540404cbb8caa1a3a44dc5b9149920be15c82b3088d209635b87530f0609ac4ab82110b4e27e44e180a50142025c36d85bf14b21ee44cb899b134220fc41b883b12c225fc43f87050e061e7c3d0824703e211bc280852705660a1c6638a39044a0e1c44c889b113e28c44108825105e32ec40f8843120a002c0248491019e046a663c92b119227e44e180970f72265c4cd883f106e25844bf87030f3e11bc2808527198e2094411884b1202002c02f8491065203442b2834b02fe15f2663c9f9121612aa662c32306f5330e0e6841f088933061c48290997f03541a54cbd8792110265dc9f91386025c07e80ff165132e62df8a58996f09443824cb5864a0f241a44cb38e620a2a658c251146932be398871c995b212402f4cab803a13d2604c3df181132a660387bc994f1ef4652c75519472bbc4cd4ca18852119a64fc0d90af932762d387b8961b20845864c9b8eb61f6264cc7b901b22684498857c992f0f7c3ee4c9581b20d2a649c297053a17c42f6815302ae13ac2738b0a922326944884c9188fa14442534c8f818a04325e4c4071791323628d85170de532266448c8b8c821dcc3f64c89838a1fb43f786431791321e3ff8803085a2d2a3bfc52100e6190c3bf4c858a3a129a640cc7d0ee61dd46404c838d8e1be2640cb1b00e631fe20387f098fb1fb43f78405163531ee30185fd0b4a030c31c8168963718e458d496d8fc226a441f896d13121d1c2f287b098f3100c1b34c75896a1c72637c5b70b4131864cf87ba98b7126437c4c5785f60a3a629c83512921a3a628c9990f75312612e828c987731143dc4c39889a0d9a61bc7510de530ce025814498232f0c4cc4c03859e01ca5fac38b0f992f3e399872d11b92ee63a887a497671ccc3e74ba9977a0d3a5d0c9b712a91f4e2eb87d2973f175c3e649b98bae1f3a475cb6712a923764f68c7513d1217e42d897911d520e61e780058eaa1f6a001c003107227c400283a3804e00941918bce800703ec002883913e2274442f8c0313b2000c46e89f508061fc430283a3005200943de8999106a24ac60889b88747100c01480250f7e2ee44cc89e9106a0e8c49589b891bb23744f287bd133220d44958b9e91bb008c0128c0313b2317408f81c70f7a265c4cc883f106a23744958c0d13ba30445d08bb3139a10541c08465078e2ea45fa4c21896e137a60fc4b70b49300e01280230f7a26644d08835107624ac43f811f03aa27945cfc5b9173d217e42f89d9180620344fa4c11972a27b2601c9d9107227c44e8800501f6270c4dd802500461ef44cc89a1106a20ec495887f023e071c40989e5181a27742d98b7d0966167c25b87fb0cde19e44f689e1012a2e8460189cd078e0e0418b84609767))) (q (ReplayFast.packedGroup 6 0x28c03080650c9e1abc6cd880f14b1366e59b8a5114ba18146a74b379a162cdc03080650ca229743028c2114b2366665287ba9b2f2e8c60b4c218e66364a59bcc210fca342c1ad80a70146028403089c713fa01946c7864b0946136425184af0b3e164405e801f0d962cdc10286fa984330841ad87fe9b2b260c4c04d938946029c05084e09b1b021404386c70f29308668580a70142363452a8729184130463dc8c110af5364639486f29b1f202c3574d8d810e021437f87949a1716e46854d8b8d8e08ec39586f89b131d4c66f45f98ea617e466f485990b20202651cca30f7135c606580fb027935b61878a349a17018403285b30c951f1e3e3846896771cdc51a494f814a028c20a841708d2290241fc951129d20d641a89ab16b91c561ad8605010e01946b786b313fa271c5a48a550e2a20de59d8a508e2b1e0c3aa80a701421f644d489af107e20dc4b089590e06172c68543b786b6021c042806500c601841db8715101220444078a5d100e290432786530efa1e546b887b31ada0efa6b8c7550c0a02144fe8063138e1ed41908b1906760cd41548a3907820f7c2fd87e3135e20dc465834b0692032c6b88a5110fe361e24b85909b0b2d3c3a44d7f86ce0dac6bcc23b07391c561db835b010a020c0318061100e1c541de83bf1ada05ac00c82a89adb059c6b687b48e2b0d6c4038a59076e1814043808513fa019403189c70f662c6419d833d1af2202c52e8d7f0f2a1df415483c11a9e17ec38a8a509b07301c3f14d7f810a020c03180611b0535e652c833d06760d6c40383b7010a020c0318061149a35e43f28d7f1b0705ac6c0c2a9078135fe19d89fd138e2c643d98087010a018c3198a450b521ef44cc883512ae1e5415483c10bf61c545288ccf090e35f625884848e2b126438a4d7b81f60dea6bcc06500c2194c3278a5d067627f44e38b190f661814043808500ca018c3ca877d05520f046a785fb14a235c624e87158de61c5424243b786b61814043808513fa01940318061138e1fa452e8d710f662c6419d8335076e201c209881110262964327860308fa1e543be8d4f14a21bec379872b047d35de1e38d769ae31fa41e38d71101e297452c8d778c0a35d65d187dc9ae71d9436d4d718fd20d6c043806500c2193c40387b51ada35be00d8167197535b6043808516921e526b5c2a9077934d605180a10b960e2c69a4d698f02359e3aa87a09a17342c36d4d65870a357a6b1c6050fb935864cd8837135e35626afc0a5014611843fd846a9abb17340a34d5b87aa1f726acc60516b9355e41a89ab192d355641a89ab0fb1354e4248a3c9aa309441be4d4f8f761d946514d4d96ce26a26a5c7dd044226d446883489a9326dc4bd4d4386760aa269ac0f1028d2e8e62089ae96bb1d543ec4b418d1e1f74602894886b7018403286650cde193c5268d350caa181405280a3168229641ad8ba3146235042d78a41101a11ac23483c70806105451c87bd0646265c4cc899b107e20d441b88d31192252c3478b5d06952e8e69a85b3014e028c0508d4286b70d6c5d14d018f061af43814ba38cca29343028d3500c20194337864f1682296432a80a7014602842d984e109be121c25185890952166425b8a51027e29543dd86b51462265c4cc899b0b5e20fc41a883712c2255c4a587030db62c563cb868a86b734d42d986050caa19945268d3500c20194337864f168229643dd899b106e252c4cc883512ae23244cb883f12c234045188d410b5e2904345868f0aa615540e881cb1a9212a42cc84c3096e16440658b150e6e0e6c201835b06aa2e8a58aca5513f2270c04b8a510e761ad41c0870914720964191834d0102088c58a4d49814e02846a44d018cca34d403080650cde193c5a08a590f76266441a8957014e02846808d4989b2121c2518ccf14a1340652c87bb133220d44648997107e258446980a5014602842548599096e04fc52a80cb01e228e4191834b078e340439b8a351a7a09444068467082a0de2680ca5514a21ad45d0c7830e052d0640485b50f92348440485b50f9219945268d2f1a3e295440487cd0d6a340451c82211a9220045d08a41061e2d025d0c6b5101211243f7825106461d446a38ba11a6d352604380850f29341619183489683094419182711682351a680c6b50da620243e68bf518be28c452081d504a20c3c68288010f021c144b0883f11e225ec2238d01078e1d443f74d05901201940318d050ef61fba69dc0cb1a75351e469896106f21c1420a8d458f0220025d1c9fd138e1ed459b86c90dda007c2cbc0eb06d50d6e03080650cca19bc3278d350cde021c041806500c213dc1ad8ba302da0fe46a287fb0fdd0d6e4fe89c70f660ce419b801f093a1bec242859706b52e8e4fe89c70f6a2cdc3648ba29a8b02140318335077a2cdc1544d43828a051c2cc858909b135062d785e29a7f0ca42b487b09a7b0e5c078839c9a77121c2c84d399a221ed269bc22116c934d603280610cca19bc3254d338b862fd2698ca551a5f029c0508d2d896e1cb42df84de9a5716a43dc4d298f762962693c5ab1a11349606c834c9a471ccc39c8a51146a1ad465b4d218e7228d25f5c2510f621c145f5898a91af267446b4d1f8e6629424b2c99d12c9347639687c89a372f4c2be4c998b5a326268cc5ad0f79345e1e483ac9a2b) (q (ReplayFast.packedGroup 6 0x265c4db88d31aa604340dc83bf0f660c84390824706f92ba650a8a450b82012c08484df012a14ec2cd48bf8e622f0222dcabd08be2afc39884b7142a2914408880d15822b0c3b288bf0f7626644d689ab08b6382c3d9871d0fee169222dc80d15861d9450a845b1bf2118245fc731096e1704025828f04c230c43fb859a88bf28545228ae9117e1cdc22f86f69193095c36087048def20044018e0f0cee012c59c831718ad117e39b8bc115821eec4cf89831302117c50a8a45101a38343aa8ac288bf1cdc7028a8d06462f0456087bb133226b4464845f14ce1cdc5e08ac11c0a2a343dd8997136e234c4cf898312ce26644d688c913560c8c21a839f142a290c5098a4513be20344098ac316320f1c1f883ef1b4e0d240398247042212841be837901fe217c38286b30fb61d4437b485f8f121e2c040885f08492c6670484610f662c646fe8499095e0f043798485058e14543be445f8b82012c0a181450196117c1a682110521383e40088030a9219e43328b39062e118c23483f103d5383618083170f421e04618cb271862201a705c80d1586204c5228df91c130efc6fe846095d32ba445f4e0784220d22574c737142a29145748801100619e4332867716720c5c17d846308d20a3c1f8812703d52ba67028a8d06461cdc07d86ff142a2044409880d15822b0c3dd8999133e265c4d68983136e23244c088d306fa091c574845b1b4e354c230810d062e02443ca8b269b4f0f1c22c8da695d329142e0804b15d20a3c40383011ad1381611d8be295d319dc2cc8ae89b4f0d24108828888b706cc22d8da69aa70cf46a948bf917e2af24abc4af0b3522fe5f88ac1142a291445f88011006199433b866f15762ce455c82f108c60fcc6ff8ac2917f2fc456086b5086a203456187650f7626644cf89ad1306255c4c089670dba084470087810f421c1418082db048e22fc1444e019c02201a701c66f100d38064068ac310262aec3378ab91bff182c6a74dfd8362060c0f54c4b989604726fdc4870a9a13626fcc3c70fb535263b28df492c335244b047d18e721f426fbc8070f02319a6fac7a11be71f6c6f8cc0512f937be25086f29bdb0fb423047798ea21ea23bbc77700e21de26f5cde90fe522fe555880d15861e045218a131bd629ec3988737157e2af435a87650dba1b6c381879f0f4211bc29382b3062212ac45f8909934a24226f5c78104a22afc3948abd0eca1adc3d0826d0db937a6037806d0ef5379e31987f11bcb17fc2fe82d3030e2cfc0394de3837e070c5af4de185ee0aa26efcb3306913776323864500e50a0e320864300e50a06141828109c1376e0378071081937663dd8bb50e11375e01886f89a07100c6814dd58656374e20b83789ba3262c3d84dcf8d7a2cba6e6c22f0de936861288da10e05215e02088569b9700b401885909b9316d42c74b39812a2ce46e3c679100537161108dc51a6d21564d288549b8b2ef41a44dc388fa13d26e0c5cb159523ae38188eb0db536fe01680310b2536f640387ff085220726ddc75b194536d619283489b432cb41bc4d9b90121ffa672c75115df0c3c3d449598db62bbc4ac4cab938e27f46724c218b963082636c7d918da15ea496c99d125921ee4ce8958876f0d4c52c85bf010a0edc1a98a5910120d6c6d04715933a21ea1dbc3b706a6296403080650b6a16ec32943b7966e0d6c0418061010e01942cf8d9b0e2a03141db8169067e32ac3014db390221f321dbcb3706b6166c4e389fd1632120430183b9076d1c5659b835314b229741ad859f1b6a166c0418061010e01946dd81070f6a36cc38a81689b6736cc3da4dbb8b3e020c4fe808700ca0434685859e9b372cdc6da835314b20d6c2cf808313fa021c0328d351b3536e62208c3506f536de0ea830f088936d61ad835314b2029c051806100ca194c40786ae92570c8c4958c969b67120c65d4dab8b662be26bdc4151af524ae4d788d706f5236e07583668e3323f446d45f981f616921a9c92b0b662cdc6d5892b0b4e0d6c0428083010e01941a987b9133226b44ab8db30bf2006c6b784f5086631ec40687ff0e321e522fcc9c713fa17e26d9c92b0b4e0d4c3dc8999135a255c1ad88071b1a33bc528435386a61ed41ad85a51256020c4fe85c1191d0ede1ad83b71005253e4a78417101a29021a9c4b706a536c604180611b5f031c0b44353966e36ac3168a4d148a24ac1ad86051a56267c4c189670f6a12bc52a84a90f6e17042648a3106a61eac64c8dad9ac228e21a9c0a501421c24381824704a21e0451a828f05161ffc4068353073120de06c85828bf317e441b4dab9256018403285b90ca536a600d84bb021a16926b0c9c713fa33943da492b925629746b087ba9b4f04346478d5381860efa495c60506b62cdc3168a4d0c6629142d48d2b132e26dc4698999135a24ac2cd859f01f6369c0838d53148236a41bd8415082e200c1db8a3c9b53271c4fe83210f5e0c8c195857d147228f406583f90f6a0dac2418207003d354e4068803082a10a46a94da7810627f404380651b370434685c01b018632ea59bc35b1a162cdc57c8a54966f0d6c6858b3714a2366c52c859b0952369635a87bb1b47267c4c189671741366e685835b1b3602146d0c0870ffe1f2439687949b3f365447b4d9b9012366a6cec72d0f9d366e1ad80a71a16) (ReplayFast.packedGroup 6 0x1d944fe8a0d98e21f6a504c06f02d12816017802d06d9280602180410e4926de10189b693fb08845b649fb86d20d9c1678240934b26943ec49f78b9636724f1c32504420d224dfc417087d26ee2e58bb2936f0b0c11f49ad8656105c1288379134f30d421f49a59542182c54f499d843e2d924c0c69113021ea24cac3231c35264e40c8c88803f277c00f498f93b6263a4c6c9f7131925e64f3897892a327cc4a8494393a6250a49dc9cb127524de4f78936926b27ac49a4927939e249a492c9d7124924764f1891c812b271c04a491b938e246a48bc9c5122d00f6015803c806726f401948ef804223ba4c8c02f1aa50136015804c808f0264023404981320122023c035008d012601a8048812b26fc04a4017802e025200ac0150129004e0098094803f285400f498f9422007a4c6ca2d003d25e650e801e92a328a400f49439412007a49dca01003d24de512801e926b288400f4927940a007a492ca0d003d247650c801e923727f400f491793f6007a045c08b003d0226044801e8087010c00f40418082007a01ec03d003d00ce019801e91df26ec00f408d811a007a01fc03f003d017e477805e801723bc00548a191de2282040c943010120b64a1882c9227250c48b48479286211a427c979109d20c64bc8830905725e44154827932a209a44ec995113921d64ca887490db26544364845932a21122b5c9a70ad523f64d38912916b269c45a486b934e21aa459c9a5116521c64d28870911b2674446485d933a2172471c9ad1ba114364d6850c857f26b415f4863935a218a05dc9ad0175237e4d68936917b26b446f41af936e06ba45dc9b7126907fe47e81fe90b723f442d489791fa238a440c8fd110121864a8886090a72544429489192a224ea3d8c9930f61223e4c887b0911b26343d8488b931e1ec22b5c9250ad5219e493856a8a1b246c2864865923a1432174c8bd05d10afe45d82be83ff225c0ff41af912206ba0c0c88b0301218e446818090c3223c0c040bb90c202ea42ec8630175216e43380ba90a7219405d408190ba0202427c85b0101017e429805e909b213402f4831909e017a005c831001520b6416800a905720ac0054827904e002a475c6b511d52ca601c8b289c47031c69c4da9802e36a2643c043190d207e013881e9bb31ad46ec4da78726369a607c735181d308e19a8c2296af010c5ab4103806e040a0ebc09b03ad076604d81d881bf009406f40e1804a0382188c09d062108a60138228844b009c1124227804e089a12dc03904b512ae01d84aa892700a42494491805212422abc09f0aad2d4e3678b52808f008c02340498046012206ec02501b938863998bc09aa70b0c6a94e1f902e382270ec38517c538161c08e04990b00c46424c8f807e323a2afc0a70abd03d601680f481ef00b407b40f9805a03e218dc0a506350c7e052831e83d3028c0f4404d807a01325adc2af16b507ae05181ea9697010c5a5410d807e0432133c04104cd09960208264863b029418e41ed814607b2134c04104d1129e01884a6848b00bc1224241805e0902121c02f048508fe017823e9bfb028c6fe4dc38a22370a648c0311921207e35a86bf0d82002c113881f134a226270dc7ad065a089436e4e1983aa110270bc1950ca6260e038841288b310a422c4973930625ca70ac7551a89384e2dc859a9c2316bc6544e0f8096051a465c99d119537ce11c86f492df26b44b74d4789421bf26a2c7bd0def1bdc4cc4d3f819a04622a5c4bd0a95215642a8080999b0b1c1544b858cca200a59cc621162b0f9c3ee42e585ce0b941bc4b1181aa0f9c1a549ab988225fa428c05f128621424cdc1930d51262e3058ab8930326044c1894c904737cc3cf445b81f60df222cc45907022a341c78ac104d610d41c68a6708b6208a4b3c6b515792416666800a9097250c48248238646351450a8a4313ba284c52288011006199433b866f15762ce455c85af05ae1e4c3df8abf1332267c4cb86bd135a260c4db8d47131626044b38257170a34fc38185670016209c4118995134e230c48584ab0aa61e7c3d382b70621116e22c838f15820e345338381151a1eec4cc89ad1356266c4ce894b10962af458a832304d6116c5888abe983b19542d24b11886a20344098ac316222aea22dc737096e1b1c390824704c2116a588c7bb133e260c4c08999135a26ac60e82590eaa290c4ee8b109c03182c5ae4c1d983a1eea58ac781101a204c4038ac31576195433785af1572182c58a87d896231e843cf87db0aaa0f9c1f288c18622017c58888c09207017c248884d11a72654481484b88b20e3c5608381151a1eec4cb89b711a6267c4c18981133226b44d58323086a09ac52189dd101a204c5618abb0eca38043c087db0f421e7c1f383e50aaa017c42589a711820c44706c2dd05b60de2705c3c7077924064d389009c130fcc3f74da78e721f4a6a9c2030489315e025813c98630b0c1544b198f661b2c6b54ae98c161f6245fc6050d1d1bde4d689ab0fb5117e3c0880688b32854522845f157e12dc39884590d8e38145e08721151a2b04123826106461bdc22dca15148a1eec4cb89b711a60df407d88be88b3285422f8abf0e62291437b8a1508be2afc25b8a4508b60c5c22c88bf8b4a1fdc618445988b6116418b845f157e1cc425b8a1501f622fc5608ae90f76)))) (q (q (ReplayFast.packedGroup 6 0x3f64039851b0d4e1ac422a8fdb836e07a27ecc1911f093f5e27f84909fab3e3c36d4fd3949a005400989789613086c5844fd187ca1dc43ed4fcf8d760c9c4714fcd88de12aa7e5cc870b353f261a588cf0af93f1e1c18be29f8b19dc3c888069f8720445cf4fc190262e127dfc1b902193ef62988fbb835a2bc27dcc37b05c60df27dbc0cd06520d2a60cc58f0b22065460c4fb58e6e012c26e4b0f8d7a2c3a7d9c49f1ea93ec600a8017007d3ebe01680310b293eb62b085f09f5702f407a4575869615d43de4fa98b5a03647d3c7bd16672ccc1a54fa583ee089a7d1c6bf11193e863b2879e9f3f26a445d85ec9f3b225c4da4f9b9262223a7ccc307087d3e5e6c48ab09f2b0b4c2064f938c52163a7c8c6430fe13a3674688e29f1f2c844454f8d9b2a1e7a7c5c0350072287c11082749f13027c04e87a69f0f028c05383b70d5907163b981c49f033b341108a4e86b73e0405180a706b61ac27c2c63d0b1d3e0e4be879e9f03028c05386ae9b1308846c44f7f9082011a491c55700be248a7bec5f70bda055c0a9860f16153dee24787671d3d3de6307857a9eef36ac5594f758b7218f45724af98b722be27b9cf6f1ee232b430f876b0fb13dc631083d90fb93dbe1eb8f6d8eda1f6a7b5c33307593ab6756837a9ed307542224f678d82092c382430b86163d963ac87a09cd71ca47354f63908a21327b0c1d501bd3d7e2aa85090f3d3d7636188269eb7121c6674f598196164a7abc6051eab16cc2c54f538156040a7a8c5b70b1d3d3e2e685909e9b18cc2c74f4b88462bc27a4c5b315c93d1e2eb8bb298e331c46ad4f45980a00127a1cc7106953d061ea80049e7f027c71f4f3d828605140c581ec9e770e4479b4f39921612aa79bc5d71b393cd62df8af89e6722ec4a34f318a72157a797c5cb15c93cb643680de9e57186c6958c071ab53c863068f209e531adc56c4f2787923862792c0fb17293c8e1e38cf09e43054c2f84f138d8e3c4a44ac1d7109e225278fcdc30c013c7629184f49e37061405f80f49e3322f44794b0584a21eec5828e469e2f061405f81691e2b11f4288809109e93c4e3948b8e997f0c941e98cbe9e2312bc2d24ed3864a3b4a583c251160e1eea787c3cf1c313c3651c8013002e00544a14f0b95e21d84589498b8c36262a784c18f028d24fe2e58ef28c4f189c418893e9e0f032c782c5a71de53c0e00a89269e03130c2cd4eff802a254277ec8bd07593bee2d787bc9df320fc3474ef790761f6a001c0250046000c08d4ef589461bf2779c4a30b213bbe77787bd133222141a58ef181963a8a777c5a715c93bb624e858a9dd71594069857c9dd32cac4454ee190aa3b845784ee78fe21fbc3ba8b1a9dcb07545304ee381560dea770ccad0912241276fc6bb0d72241276ece99193e3b6e2b1856512093b662df859e9daf21545788859104e32b474c84889dab011c13a4ed387923ad25ddc5d717753b4618789be9d9f26244aa86dc985317046144ecd8132027413c4ecb829217fa763c5a90f7a26645e18ec69d9311d44714ec790aa21645788cad1d3212244138ec58aca034c68d44898ac612242bd4e5786f60b9472b81029d8717042cf4c7f8c7231fa760c0d91d7f2e7c4e54ebd879239ba5cfc391173d3aee2aa86909d731ccc37e47d387221f4a75bc5bf09c13ad606c8e1900aa0d2a759c48109e93ac62df8d1c9d5f0f240e684409d5b03ec5b74eab864a0f4c754c0db06953a9e0db84669d4b005c00980409d47128c2c94ea18ece15543cf4e9f84421b8a715c8cb188a0d2c3de80cb0b4e163a6f3cb0306f537963f88de50fd92cfe31987f10fda0b4c6df8de71d3e06440398b3f0c0202fc7154e9f8c66372274ec9a30f75394e72987ba9d37105c72483c9110a23cc7374e998c3a186458943d1864a0f4274bc20104c933ae109821d19d53a564678582978b03645e28c9e9d2716fc3e64e918b7e2eea747c5630aca2c32746c6df0ae60d3264fc5ab193d1d7636f875d09213a2e2b488269d13294c5118cc69d0f23fc2484e85844234ee62a88850dbe34ec1a64e838d863a062b388e29cff16dc2c54e7d8df21bcc168823e87a30f4473dc21d069139e61878cc89cef16d45dd4e758ad2159c0aa8af49ce7238449c8c93075539c60ca864a9cdf0c3c21f4e6d8d8e1c9c38e4e6b8d8e31ca734c0df105621ba733c1571615396e2e78e5a9ccb0c8c4714a499492005c00980151239394e72989989cc70c3c4d64e618d7a2b5a72fc4930016241a72ec71906f1396e1c887cc9cb322ec5a68c930e91395e43a88589cab2cfc242851f0a3a1fb2729c6b711c5394630c8e4f891e15ea726c6bd11c5392e41389149c930f244f14e4786560de2722c6770cf2005a721c53b0a8a137a720c417079e10fa71fc5550aa6331a71ec7830e9138ee079840106cd38e60de816a9c6f06dc0f54e3585ee0bec107426384c61c92719c5450a821212718c043007e1682717c1d50d2138b63c187469c5706f40b44e298d6e35ca713c9351c4b1adc36d4dd7805e375a70dc3370f69374624b84d89aa71b3438e4c89866e1ed41038364945b0d9c1b68337048128a6006800f067d287656785af14d926964d28a1d0fb128962c881930b15288619c87b4943b1f6c1ea8a910c162a3a50cc91d0c1625e250acd5b0fb21d945494a1187aa) (q (ReplayFast.packedGroup 6 0x372a1a8c85301fa272c05580b701f61a841a885bd16c10d46008800f001a2da44a8904d133222141908067005a00ac4f390451a361814303861b123a26343f883c7067e0d2c80689d306a204f2350c011001e00345b4895110a603f44e580ab016e03ec35089e7208a346c303891d0cde3b0a429c32110a6279c50289df1a7e2cf48274d3fa09a0c844cb8b0306f610544298b8513cd2816008800f001a2da44a88031005a372c2c985a70c0a18f4811898c90a70044007800d20920044007800d16d225444298321208a40ac4cb8b0306f626645e185651a7e3b142be89d3066a275c20b898f2022281419f898c9a7f0044007800d208a40ac4cf8d9513322214302861b131a1fc43f6833f0ea234fc4ed501f8022003c00687290e6e407c49b4d3f8022003c00684150642105c4928801066a1e044a187a101a610dc1a54b3d8022003c006904d1332221419088131016276c4c68417124a0cd44a183df01a60d2a429cd3f13be15941908011001e0034826899716060dec4d0905120a6181c30d891d131a19bc40685ff13b6052420b8853124a034c810467d882a195440387810022003c0068b6912a2181c30d867d123a26344d5880d0ea2276c3f98417167a2492829d0451a7e277c1908011001e00345b48951209a265c581837b1d8a40444e9898d066a20344eb841713b54146822867b13be0044007800d16d22544033806b0c0a194c762880d13a6276c19a841713ad34fe1908011001e0034826899716060dec4d08c2f006200b46e585930b4e181435189e72022263440689db082e249419a89430b6e24ec0ea8d3ea02341344cc8c0520221f62827d04f06f51a86016802b01f603f44e585bd0b3e1a8409f504f8e32268c82650118f6600c40179010a09b0044007800d16d2412e3dd8950a093409400f4a0581a6033c4e989cb07062812823c22307b60d22822c011001e00345b48951208700c401685a70b5241062c8801ea07f0044007800d0c0a186c81ecdbf003d40ee2db89ca822b071c07d802d0056169c08a813f13950ece1a883b3081940e66eb87fea06f19dc04a4e2793d6301462a8011001e00343ad86b70fb2389c2b888e28af315e41a6503183a21a52815c011001e00345b487bd12a140962d98dcaa0471ecc018802f0f7a266460290110fb1401642180469d7f088467dccfb0f7536e6016802b028e050c0e380fb1b712da675f8011001e00345b4898f10223a4a5b4cebf086a2da44e7873920613b067478ead913208925b4cb6913a63afc502833513ae105c1e38321061e10fc4d688f513de235c7564ebf8b7e3afc8158b6913a60e144ed8011001e00341c489271d7e1f0c19a89d7082e0e2c49d832104a20de446c8b2b0e6627ac35a8ec10e0a26343c090050ffd3b061e7830f135a39044f788f31722301466d89ea9d7f1f24407902296d30044007800d16d2263475f8817102a3b044e585c3204a40d6033802d0056409a819c6b90d762c32760c5bf001a003c0088b69131a3afc40a90232006277c06c800d001e00445b4898d1d7e205c4ed83210e661ce439689eb124e24dc110830f069a233460a8ec0a06301a4015802f051a0a44176831c9d7f3afc5fc502f87261f3275fc00d001e00445b4898d06421ccc39c872d13d6249c49b82211d7e257c69b87510fde0f1c1a4833f119a09444ed8c1520270c3c1384ebfa006277c19088ad11a20d3406c8ebf13b60c3c760c25104e12da680189df06420044007800d16d21ccc39c872d13d6249c49b82210eca2d946e2895f07be23444c7834d10223b026ebc80116d719e433b842b01292da63d98dd713d6400c4ef8321006200ac008800f001a16fc26e87cf095212dc49b86b516d603644e583930722249c4ed822107be09445b4834896d71ad4008800f001a404c493822116d5404e80189df06420044007800d07260e3c4ed83df0696232c4d790130c0a184430d891d13ce197c2ff8fbf18b12836506834aa05b17443e4502b8e5a27ba814cd1d13dd409e0a38143036607b2812c7c3204700c4015806b1e63137479884e0a0430cd44e9501f84a2249a80ec72d0e3d406e0488794a03310a44088802919f233c2bd5017891e12345855015861e249a809c011001e003460b8925066a325c4a150118ea21d9437d89eaa01f26244d4500d83da06c40db85fea017150430050098bae04fa803c9d3066a249219fc00f001a0cfa802c6551012019c008800f00d6003433786650cf219dc48e89e7012a400c4ef864b0c0e16ac3f887ed078e40144c7833f88060fcc19f500580d200ac035802f03aa1a3c4a9883d0882111c20a8301061e20044e782fb05161cd43bd50038b6a372a0dbc1b703d940062d8858e99bf088c66f4fff87163ff607883669ff71024205807298071fbc3f686f5032a300a7fccb3f0c661fc43f683fb07fa147c0394ff78ac2181c64f4ff591c623527f9c3bf058a0f127f8c3230d6a34dc6e2825112aa0f7c5b38b030e0a0df41bc81a910bd3fbe1e78e62935726ac3cf4bed84a22fb27f6c2e103f20a7a666cc2d07860bd46664feb84761bd27f4c30f0f4d3f9e1ef82211fb93f9667f8c5512f93e3e35b8f8f1b113f8e1f181cf088d3f861bd8fb9083e21527efc7db0fb20f8c1f0850312453f7643d88cb1fb31b743d6834888ab18f43f687f105a6) (ReplayFast.packedGroup 6 0x20444018c1b127e007a7e5d00d002200340078937005600bc7e590250dca0a2c5b48926a04b4034008800d001e24dc018802f20493f2e008800d001e24dc8068031005e3f2c37c50218ff21e4c008800f0da20cfc3da4c1b8022003c00685612041275e1288c1b0f751fe63c080690022003c00680950a92151c2a18791126e0aa44eb8eaf0022003c00689370ff24034008800d001e24dc35e88030f020044007800d082a2cbc4e78c0f12a21ec4471871913320dec3df80fb0b4e168a597c251165d40e6214903787e60ef2815c40306d54036008800f001a0cac806842912491fe6034803100d600bc40687f90efa4034812c6fd1f972da439b89ce9d5f1af4008800f001a01a4018806b005e3abc409880d131a1df479186fd16ba26bc4b2901f0e093abe033800d1d5d2b8e214880293af0254007879104d2004400689370a86151c2a4806715c627cc40889d71d5f200c757842902d1275e40888030852275c195802b005e2da44e7838f0e720a32571c09513d6150c2a48ae31f95408e1958cb2a01b0cfc008800f001a0cac191892513a6401e1f683bc9f970044007800d1006204c406898d1a9e3c8e008800f001a18142fe8a1895c7025403580690f220044007800d126e150c2a38549138e019c21487f913ae2b8c1958cb31d5f271c008800f001a180c48e8561003e3f2c2d285b7021932ce35e8c3f931230fa5b4c7830d7a2faa514c7370df12816178831a917f106c757467d8022003c00686050c5a24741a8c5610af90cfe1908011001e00348268997160619f41bd89c7140a0cfc1a8898f01f61694429c80d190d05de2228177087d1ff640587fe86a30cfc190904d132e2c0c33e837b06a2279c07d8be486a3214c21a8321209a265c581867d06f603ec1bc833f137a00841a887fd117e3cfc07f8ec3139522fe33e8011001e003482689a3107a074c22083cd07ba401a3fec24700d200ac01782d7049a096418e89cf196627ba1a8c67d209a268c41e899f1b2a281445f860506a21ea4791843e86a322fc82689a1107e1ff44ef89c50042214c74c8873208a265c58183210cfa0dec1a88e0d14521a4c0e681d5020528a645f86050022003c0068b6912a241344d0883f0ffa277c4e2802110a63a641908997160619f41bd89a3107a28144de81ab0cfe2bc42208535078e33c44d548bf8022003c0068b6912a241344d0883f0ffa277c82288530642265c581867d06f603ec1bc8999110a2f0c1a887b3138a26f4018802d0056008401786950d16071c0d081d503a6272c09e8a291c1a0c3c21e89cf070e250c1a481f11dc214d44d581030ea222fc4394a29a09a265c581899f1b2a0c843d989c5137a00c4010802f0f4e1ea417285350ea22bc445fc6fb16261d9c4f548538cfa41344d1883d061a40ac21f47fda08a00c40168dcb0b26181434a81d5207519f6007800d0022281419f8415100620344ed8417124a0cd44a1841f083a202c4f388070f0241344cf8d951332221462a89970f6600c4017902513be19f42a987fd13d61be437d87370ea233fc493467d940a0cfc20a88031016279c822880d13b6201c3c0904d134220fc4cf8d950f4e214c21d86050cfa1a4a3fec9c5137a2bc442a87fc90a7268441f899f1b2a1e9c21d86948ffb0d4419089c5137a00843fe8edf0ed21d9c4c48cad1db6036c10d834c8ffb0d4419089bd00423b7c4c486dd04363b6a2f1c38d1c6d0cfe3d98031005e0cfc3a886fb0ea627aa1d9c80d0fdd0cfe5028321138a26f4010904d133e265c4d18d95160620f4806833f082a1ff41bd903913b60ecc80887a10f52111421f852b033a0f1c0bb902b10aa1fc479f88930c0a178c0ec43b38ffa40e44ed904d132e2c0c190841506f2091c502806900ce00ac0178301061e273c14388530c0a0ecc3f84853805600bc826899716060c8420a8379048e0c0418789cf050e070c2f189cb070e28a421790368bc71954008800f001a2da44a888530bc619944f3433fa01a0044007800d209a268441f899f1b2a195450288010f021e843cf83010cca279c822903d2046263c19f90410fe2071c45f5023a09a265c58183211c1a0c348115041a082281281eca050022003c006903d038e074c4c79041867e119a81ec011001e0034822903ca01b0044007800d209a268441f8655140a203440589db13ce411480681d3207b1a3c302861d207940361908011001e0034826899f1b2a265c5818a05101a276c808880b13ce41144d1883d1332237c4428bc30caa0d444e289bd0042403418687a90aa640ac21f8447082e1a1c49283350cde107c0ea8943123a2bc442c834b069230ac43580df042e05642b088270bde11c42bd502b8022003c00683cb07b6401a806c3210022003c006904d133e36544cb8b03140a20344ed90111016279c82289a1107e1954811900d0d15408e8228011001e003482689a1107e19544de80211e7e0734347900da01a4086337891ca0230c1c17287a0a01b0044007800d0c0a181c81e4a05801a003c008898d140a279c8268e279332301481f8b5c940b28144ef8011001e00344c6904d13320c843d98069006201ac017877d0df6389a69fc66110052d863c98094967b20643f848538022003c0068b6912a200c401685a70b5a41021a8c011001e003442980fd13960d4400f86a18b6e))) (q (ReplayFast.packedGroup 6 0x3c4f58c59123927ae2b086110af9272e01089d30ff2276c19f802d0022003c006802f138f0da41b58389078e39bc49349c5878e0daa350c3db1cf5175621783bc836f0f6c1a48095856610fa034c0d310b500864f589cb0b821fe44f589cb012a00840848067005600b4018c13f036e167a010c9eb1396170419f89eb13961fe404a806703da1ed4018802d005604fc2c880fb13be0034008800f004219bc48e809513ce181c60d86b3001a004400783230ff2276c03489af192e1ec4471898d0e3226641bd904f209501a6359888c804327ac4e580690ff2025403381ed138e00841e385d50d4227cc2e188091b36200c4decb4b0b351a864f589cb0d42277c04a89e713d6272c191802d005616a43de899716062d841bd492b913a089a010c0690ff2025403381ed13ce27ac4e5832313b60d044de8011001e00840068d57082a107420f904f0baa200c40389510fd21e0449589370f7626644cf88851b2a2cac1a4834b1192170481a8faf072e277c1358ea901a627143d087a705763cfa4e2c5a90f76268441f899f165627144de802108760c3471f8ec7103e1a4c29887029aaf02544f589cb06461fe46dc8d5706f536e64f389db0022003c00688d70e3223d44d1843f1b72254482187bc9b73276c008800f001a170c81a83932029355e4f589cb005a00ac5b0c0fb104b170409f40698ff2025403381ed13d6272c1a080690022003c006898d082617542e087f9012a279c4f589cb064600b40158011001e003481a813f01f620944a8837b0e32268c6958dcb003d20963fc89db07be02544f389eb13960044007800d20060e4c4ef89270c36325c2bac323135e26d446588d7107a0d244128376812b01a403383410ff2025420986650baa15d2495c79116c117563fc89db067e01a4008800f001a105420b89251bc20ef22bac3230ff2276c006800f002202544c683df13d6272c2de8db90cca175407d812906f624ac46a87190c0a22144d18faf0d56277c407857512a117561ef85bd005a00ac008800f001a04fc5f08c59038e277c48e84410c22168e6ab88f2812b27ac4e5800d0022003c2de83230cca202c3ff8803165e0bf42ea89511bae168c0948109012a1aba2d1c5bd138e00b4015813f0b4607845a54dd793d6272c2de8323005a00ac0a180fb06f62d8e38c8e9c8bab202c008800f001a2d8c1c989271bae1752597c7f913b60cfc0338011001e003420a84171006200449286690cd6198471c45d58baa203c3ff8781165e40a2754c3dd1d5132f620b8cbc9bc337844034dbf8e5e1f3a4f5cdbf13ce3c74302800d0022003c3fc89db064627ac4a8904d131a4114824504d801a004400789eb12a236fc4f38f1d0c0a41341e3905390161fc2826c3230022003c0068fa92093007c2e28fae9e3b0044007800d13d6254478e89df01b216b4824891d0ac2346a824cdbf13ce003400780110ff2276c19189eb12a23c744ef9045131a18b4087865f0bfe3efc2dc8c58a08b0f7c7d44f1d9b7e279c2d88dca812b14f404a4dbf8022003c00689eb12a20d043fc810f07320c8c4ed802b005e16bc0ea87bd132e268c581883d1b7e0de4222824706020a1c80a4dbf801a003c00890490ff2276c20e89c5137a107c008800f001a27ac4a88dbf1a8216bc0ea87bd134220fc34a8529109e25044cc8bc3193e158432e4dbf801a003c00887f913b6107c20e89eb12a20c8c4e289bd004201ac3028dbf13be3ea430386190c3a0f6c48e8b130cde3c7457849eb86461fe44ed8011001e00344f589e7209a2634822905187be036430d9052a09b16fc40487f9021e4132827c7f913b60cfc0338011001e003420a8417124a202440088030cde19dc33c8e399c72025417b83c493d716ec6e589df20a2181406c810f06461fe44ed834120aa0d2c82789eb101e415e3e687c90e6a0e5282ac011001e00341e383df131a20543f8504f8b760d043fc89db0022003c00688cb135e413c57e898ca09f043c3fc904ea0a31fe44ed800d001e0044828898d07be0c8c06c90538696232c4d78c96a09b0d0482650518b76043c3fc8341209f2054826c7cd0f921ce41ca5045a006007a66ec11b19ba0df278ecf1d0bf941063b78e9f0a0e1f6281fc0ad02b140f635b8ebe9edb0f947b6503ba07e279a810c5b30b21239e41888e69c4f1cac6414dd78d6e1af44f58b9113dd2dae31187d88ff3389c5b587f89b8f0da4224836a9a1f11c427647f9801a003c0088dd7131a389c3fc833f00ce40ec4a8903d1026371c4a187bb133230148108925208238e450c8d0f077d41063378e26a07b1fe4400503b902220026ebc7f91c4e20346eb4e278ff21ffc007800d0022204c406881113ce26344a88e270f7540864f38011001e00347958d5b003e18146df4f238c3636ea1f4c83111ce0fa26e3c33f005a00bc1b4845706d51fe6008800f001a1fe46e38951085a02447e08679100620344c687bb13323014008806b09ea3c8c5ae501b8c362d72806c5cd027d3f2e35988e29b8f10b44088dc69d5f343c1b549cf811e406a3fcc7810ff2024c17b842b0f260bc417d90211f960044006800f126e1af4806895100d613d44e78eaf09524096381901f965631824e7c02b0022003c006802f1836007c6e585a70f7e267c59589d70e0a273c80f828aa01b00b4008800f001a) (q (ReplayFast.packedGroup 6 0x1c3c57d8a408e1f02940518ca086b7419c52e87cd0f9227e404b80850106018c030808706b620043c0870f1b1a295452887651a463c342098411071e0e7c7f88a349a4729541c28389148228d467f89611a450d6e52e835b149a1f341db806300c210542248a4108260e241c5835f146a28c42c7830f148a3da430d883511e5419e3e483b700c601943f686e50ef53e1e3328f86a0cb11a42148410a0c7018c36786c7010a0aa41db83c700ca418c6738a5ca0c71ecc1e383df07aa290451e8429077941861ef8a0ca0bf1aa4526505d81e2163a82dc6df0f5a0d326f6c0a5014637b282cc3f9066a0ef278cc7530e8d26fe20b832b137e3c641d5504b86d20d940c8904aa0ab0cd41b2904f87ea0fdc039504d866e1b2c1b483650dea1be40c8851f20970b4c039504987120e2c02650458d961bea821c5b50b1540ee290819500e53a2e2b38e8aa06b0fec3f7502d85361d3a814c42d10054056406900b8f2610ac40050039b562e540e0810c9ba72adc6e98aa89ff700a401386e29ff312c40214fbb805a0cb44134b358f762cd46674fb181d603cc0b54fafa01617fa49dca31002a005c009893a9f1b0c8c1bc4f1d83a618743474ef9832203d2773ca75152a2a2c7318a889dbb0c346634ec79972162a006c00d1ff13abe0068ffa9d4b00347d841c5801a0712601c00d180530660068c1888ab003422a4de5801a379274ec00d1dcd31f60068c7c9cf70034752408b801a022a044c00d011100fe006803e811b00340464041801a0102718c00d1c61010e0068042940300345004ddd801a3772141c00d05051dfe006877e990300346404993801a264a5e4c00d17912c6e0068b1a963b003458e4073801a01ca421c0d903aa279c47c811f1dba210c0244e398f021d1a70acb650e6229526fcc19503120f02481cc0511c61f6459c84730c3e186c4814de19f1a267a6efc5cd01e931fe006803f00862df24bccc3b11e9061e0c38168924f1af4446491d8326192c2c4858709b11a6e406800d0806022c34d891d07020c6c16687ee923b003434d84030116246c48687ef059a148418d80730ef6064c11d836c8d37100c3f8800d08061a6c235891b123a02243f781c50a421dec168836d124e04dc718492783d618f407b469b801a100c48d891d0d361054019891711de0e141c0838312a2249c49d87ef0ea2071449a8429124a0cac35b87bb1332267c4cb8c5511c6365458186dd0db611cc723837b04da085412680ff016e1e84413878510b12476006869b082a100c48d8033122e23bc0368c7f123a375c235838507020e0c4a889271276243430282831bba25e400f85af0ac234ac2148d1b1332265c4d08925019e2c0c41f832b1c8e0dec741824d049203fc08888270d1e1a5429488589baf100c6eb469b8806118c23383830d36375e0c787f08d37003404481eb121a1a6c4014dcb8316119a6dcc18f03d5355e0c4816a98e30c8c6ef87ba96df14a47dd4b6186ce0dac1c48240965f202c3f64b0987be1f8a4f9c48f091a2c224f7c21f042a2c2a4f3c21b064e0d324efc5d11a39276e3328daa93a731c45b649cb933231546c449c5902a40b247cc3db04460d3a3fcc3c9064a3712263c7530f510cfe0ea811885c71ebc64f40678a8613d2017c30f07be37d2015cc0511e500863c187a0801f0b8c007401183f607c41a4400f85b610fa006c011001e00340338951098e00ac2d387f913b61ef44d1883d0042110401587f913b60044007800d0b8216e449d81d513cd00b6197856511c5008601089d3067e00b401789c4898f00844e9833f005a00bc4e28011001e003403389510ff2276c01585a70042274c20b8925139638544c6406b9df223e2033c5bf005700ac006800f002200844e9832b124a272c4c684c70c0a3ebc4ef861b13ce184448e89f3078e019c3fc8661165e25443dd89a3107a27bc0354b2f901e2fd440186ab086207a2035c0110cc21fe44ed806b0882071c35485fd0a6e13d24f9c02113a60cfc016802f06d5272e19f802d005e271e1fc836a898f00844e9833f005a00bc4e38eaf13ce26bc4da8c45107a1eec4f984c71395271e0068011001e00844e987f913b60cfc016802f138e26bc4da8c45107a1eec4f9836906d60e241c583c7165d271e01089d3067e00b40178eae805700844e987f913b60cfc0168011001e0034017802b082e24944e3836b078e0fe44c6903b0fba271c01089d3001a004400787f913b60cfc016802f06d6279c1e38369135e26d4622883d0f7627cc1c4838b165f249c73c893a938f00ac0068011001e271c405898d13df1d54008800f001a131c4a887bb1332301401089d3067e00b40178df906d5271e0158415170919f67268998898f203c597402b8042274c3fc89db067e00b4008800f001a00bc01588d70e3223d44d187bb138e27ca015c011001e003401588f5188a412c1bc837b01f600844e9833f005a0044007800d005e0da41c4892704a22dbc4f741158c221f72015c02b139627ca015c7b706f60de412380fb0042274c3fc89db067e00b40158011001e0034017836906d60f1c220843f038e0454180813f0f8224ec1ce8999022207541458bc313ce372c4ef8b61131a19f46e589df13320cfc008800f001a131c48e856111c6306e35987b4898f197c2ce84c70d512d864f3800d0022) (ReplayFast.packedGroup 6 0xd6e1ad8a590dca33dc52841ad8a6206b43328a4c90ff3ea406c88ae835b0d6c52c86eb148a1b945288d2b134620f44d0883f133e2cac4cc8885178616a429881ad00ca41bc5d78a5d076e1acc05380a50142136425485990e061c24123887f0fda1fcc1e38aed1676094451a828704222f34638879914720f1c5d78a5d07f2100c51e8a41129e10fa59dca31078e2ebc52e835b08ae29040ea8441082e28f41fc839895db0f1c1ad8a590dd629142d486e514a227e405180a1012e021404180611386021c0a2813f08ae032c576835f14823c3407c8f1d069602a43d789f30afd21fe372806300ca1dea298c6b306b629642cd84a90dd6291405183b7014e1aa45268da31a5506b63758a45076e0d6c52c80a7014619540d685a70b52417a0d6c35b14b21ee44cf8b2b035a1e0c32a86e514a21acc38184a910fe166a0d6c6e514a20d6c52c86eb148a1ee44d0883f133e2cac32a86b317622f34247848d035a1c2438284a90a6212ac2cd8b3b121506b637286b306b629645288bcd0ea21bac5228bb1091a1ee44d1883d133e2cac4fc809718da1c0c29884ab170e06b412c8858835b2ebc52e83b70fe60f1c3f681ad034220342208a4098db1e045d78a5d076e1d443f983c70fda19544068807148210543cc843e967717042dc8a31149a1bac52286e514a2025c4e187970ed23a648188b12966f0adc21f46eb8dd6121c3728a5106b62cd452c46eb8dca0edc7638a508dcf18cc59b46e58d8e29545d78a5d16761e0c6c68083010a021c03286c909ea31b430286e50bfa29241ad8a590d66029c0508d73149a181c52287ff101a1eec520899f1bb22cac3f987030dd63342372c6e5148231b430286e712fe0d6c52c86c714aa2ebc52e86b3014a02840428083010e2cec3c18d73149a19bc5248607148a1eec4cf8b2b0e0a091c6ec87f30ea21bb43d0828b1ad9376635986c714aa0d6c52c87830f76267c5958705048e26644428c6d0c0a1b9c4bf88f5078e376451a8fe9061e1a1c2234dd9814a0284147828b04221bbc57685928dcb31b43028baf14ba37643728b9a9bb331b430286e712fe0d6c52c86c714aa1b2c042806305522ebc52e87b30d6602940508083010e36343c1880d20721eec3f687f11002243451e8999133e1d4437683c708923c344428b2b0f4236d4148870504da28d2636c6e712e223841ad8a590d8e2954365808500c60aa45d78a5d0f661acc04180871b1a1e0c1db8c6d1482203448690390f761ffc3f687f110023c3451e89990cde1d441e38415064629243a388e30bd60eb2636cb3b1ae629341ad8a59014e02840428083010e376432a866f1a82292451885c11b261384522848718d937663638a5516761e0c1ad8a590d961b2448d86b31bb2166c2cf84a9020e1c0c6c98a31165629144cf8d189bb31b9c5d78a5d0d8e2cec1db8d73149a3634403841514aa1e0c47a835b14b21acc05380a10b4e17043dc8a31133e075459584410e060f1c25487f30dd6136a6b9cbaf14ba202c7c34b3b96761acc3638a5506b6296466ac78313ad1b9e1ad8a590d8e295435980a7014225946228cd50dce1ee42d38cf99742136266acc4512ca0d6c52c86c714aa1acc05380a10f72169c26f8ba189522e825d7c3b7175d32c60b383c2975f0d6c52c80a7014a028c0508cd519f21aa45269069175e16a42d78a4514622b946d5859b0b3e3d540728a5114aa12a424184c3024a246c1038dd9052232c25d7c35b14b22ebc67c906d148a162c5728a51090e1acc6b9506da0d233e466a906d0d921b2c48d80bd0b3d41b61ad8a5919aa028c0538cf90d52293430d906ca0eb1d6c36e506986b6296466a80a3014e33e43548a4d0b1e29142d48bcb19aa33e42cd84830b3e028c05386a9149a163c522861b06b629642d480850106021c60290691236030c2ff9075149141a63658c9b14a133e60418085010e335403290690d9213d42fe8a490b4e41d467c50778e6e0a4283ac61106b6329c52c506994a2169c1ad8a590d6621fc3ad8bcc99ab33548345073810a020c043866f0cca29243058a4ca0e318445ae50699eaa19945229069149941b66dd8a50a0d3186c1ad8a5920c732946954cd5810a020c04384870cde19945248a4d0c1633542d385b3148a15845d44cd58c16121c1ad8a590d66256452886e71b262914636c5a90ac230424acc76512b12ea63aa8c6c969318443ec471b92ca1c0a1adc5bf076e029c05280a1010a020c031808719aa29142c780cb20d229441ad86cf16921cb407584df1e1a091438d9063051628d46c4822117510d6e8348a5114aa0edc66a8a450b16121c1ad87530f0620444048a4114ba38a45908c55136225f457e8cff14722fa451a5069876e33547978a44a0cf00ac2204cd5a0da01942b6906720de29441ad80a70142138426c87c30e721c442548a3514aa20244078a5d149a186c66a89630f0641a266ac7b30d66315460286dd1a6e1f8c1088cd4a0df11fc253506da0ce1d4c528506786b6419c4078a4ca0cf419c52e87330d8e29543c180a70142186c5ae89af09be25942549068a0d709a414550698d661c0a833c80906b5335666a8a3899431dec3f6435b8f921ccc8338a5d0f9a1f24528876506b628e43968a550f06348a1adca5106b6419c52e87c91a421d943598a11044228f436e8b211362))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c2be87af0aca395a122c6f714b211ec3dd89971606266462a894f147a0914123899106f23e341908ce7147208441fc83649323253c51e847b0dee10544c88a3907f20cd46768364932309141238a5908f61eec4cb8b031332315413f8a3101460284191837d01f633bc0a24245929e28f423d8a590f76266462a86d3014a0284042808300c6021c143821119ce2cec20a8ced1e1a09144c88c710676382a676c6f7010a018c11682a920b1339e37b83b70f5a0c8c36e835b147133961fc87f296770284052847b050e0844147894f147a1bdc52c87bb132e2c0c4cc888518aa0edc13f8a3101460dec07d813d01960d3451c83f91675253e4fe86f7101a290452c847b0f76265c5818999110a31541db827f1462029405180a1129e0cac1bc837b048e03ec1478287027a084465a8a3906c62cee3f987511c2911ee52c89fd0dee203452087bb132e2c0c4cc8885076e09fc51880a301420214041808708f628f4195841706f20dec07d8b3b146a0e1c78683c90696032c676813e9677268c41e899f1b2a29045d78a4d13f2025c4e18ed1061e09341e383cb079a330c3f98e3f19c911ee37b86d3076e018c032847b14720fe467348e791ce0faa23dca5913fa1bdc40687bb133e2cac4cc8c550da6029c0508341072e2cec676847b0e62295435a87530db6121c67c447b814e0284032847a99db33dc52c4b3b864629643dd8999110a31541db827f14622cec1e38db119de163a59dc6f70da60edc67646f793fa296413f8a31175e0214041808714ba1d9440e8b3b1e1a1bdc1c6903d14691bde4fe8baf103a29743b280a50146340c2148461078e1bdc6944d03810e02140418b3b1e1a29743b28a59147a0f546814b3b93fa2ebc40e8a5d0eca296413f8a31149a021404180871eb60e0c3dc8999180a36ec3ed86050c160f1c5248d5f167537b62148dec9def03c42c949fd94b209fc51880a50146328452e875b13fa3d6c77b838308d60f1c6a24ef784fe28c47ad8a411dee1f027adcbaf149a169c2d483b720ba291277bc75b133230145768a3d066a37160d687b49b5b03c41b54d6581f62eb24feca5d0eb6021404180871e1a27f452083df1a071bdc3dd49fd810e02140418f0d14ba09fc5188d03071a28d44fe8c509a070294051806300c2419423549fd910a30143ad89fd1a061f6a697c01901f1328636983b700c601946504ba1882e212213fcf5b1a5e29743ad8baf149a09fc590899f1df629644d880850106021c6e283c70fb2182c5248d651e1a0f7c1ea8ba1148135960d687b5076e36b459d8d65148137166978a5d0eb63bdc13f4d2f876e3d6c13f8b21133e257c41e8baf149a3bec52c87f1078e34bc52081d5088237141fc8417147937167ad8baf149a09fc590899f1df629641db87f1078e021404180871e1a09fc4af88d106460d2c06580d91b922912697cf5b076e1fb43f883c70ea234bc52a80850106021c2018f0d064637145798a349eb709fc590899f175e29347ad88091df629627adc27f164226c44cf8baf149a0214041808714ba3bec52c881114821d947ad8afd1e193d6e4088a41035a1ed46d6cbaf149a075419a8a3d079e105c83387da9a4710a44004bdb890e3d524d6c3cf135909fe6978a5517b629745d78765184a1ad436d827f1a46207424381ad014e02842df84d909c212bc39c8a35044236b2691c27f17b629745d78a4d102229642d787b91332301464d8d2f14aa1ad45ed8a5d0eca1b6c2438baf149a043c0428083010e181430d860b148a29242c981ad00c219bc3da8b3b018203d25d0c70f147909fe6978a5504fe2e8452c4d03947a0f1c387427f9a5e29545ed8a5d0eca309410880850106021c6818f0d1a6e09fc51a4d039a5e295435a8bdb14ba1d9436d8487175e293405380a11a0629048458a35061e3a4c12885bf09c2136469184a90f021c24400896b082a20f47b44d038b7e317a5edc3b71eb6296440487ed17b642246818a4097b71d446978a55010a020c0438f0d1a6e2d9451a821104ff2f6c13f80a501421ce4145427f84fe2fe2681cbaf149a07541db88090fda1fc41e38751010a020c1fc8a3d1a06105c40084410f0223dc6ca8cff146a422e1c48bdaa11320344864f5b9a5e29545d0c6b5014e02845d087530db6121c8444ba1975e29346978a550b5e1ee44cf8b2b0d6a2e82697cbaf149a34bc52c8efb1332315425b8f5b014e0284844ccef09b1421e00e84a688f711ec270508586460df2841c80d0865420635d81f10db914c635b8530a0ff241c2484f4d8b663d3283ec4870db541ee25b84d8a0f3266435a8c550db541be00d80f488f7137c23d84a6856f0adc15e84468a0b142c2828694a0db19546d5500596264012834c6b50e09417e303868ea0631d6c35b8cdb0dba0f1c7c3c21106c93b763058c9a9d8f08041204e998ed232b26ecc0a501420a44100828e82f305e42204db181960d2c0788a389b470f7c191834a9b1b0f8c6b9c6250fb935b605180a100c2051c0a280bd01f133c61838edc99a31db418687a098db08d41b54baf876e029c05185b90cca1aa259dc1ad0bfe1ed419a8db095db0f3c3ed48af87c210fa29ac5290a6a1e7a375c30f088d1b9606c8a3086b70fe467841ad86b606b452a80650dca1bac83780a70142138438884d88a631d4c5e641ad835a) (q (ReplayFast.packedGroup 6 0x9145288087010a020c1a98f0d0e5229543dd899716062664442826b0f6e290405280a301420e6c128832306fa0de407d8415012e29744068467078e0d2c0658824812f09145288087010a020c1a98f0d0e5229545d78a4d0f76265c581832304a20df41bc81a9133e2cac4cc8885180a27e404b89c300ca1db409e876b10be275c38586bf1672017c589890f11d212ac03f8424827b021c042808306a63c34192824514a22ebc52683d51ab63cac1a586051de22912031ca41048a2944043808501060d4c786872914aa1eec4cb8b03133222144fc80a50146028404b806300c2270c128832306fa0de407d84150352118423483c7101a0d2c1a48a5d0822032c055821d042601941cf813d0ed6217c51889d716221afc58549fd910a2f0c043808501060d4c7868baf149a27e404b89c30afe160c3d786190c3a33ac1a64353848a29446768a4113fa33b45208cf9048a294405180a114b232ac39b8729146a29543e08997160634841a98a45211229741288cd9146217041c181451bda03ec51e8d3586560df266cc0650eda1dac5d78a4d0c361f044d0883f133e2cac69a8f6713ae1eac35f8cd91a3534d6032876d175e293430d89f9012e270c3c4878b0f2e1a2c34a81a103a23c2a694c607182134861db82451e92294268fc32b1c9933b667c824514a2347c52c83b719da297465587370e521f0451a8a55133e268c1878d95107a00846904cab835a029c0508cab09b612bc6b04cab848a32ac5284d218fe60f1c1fc8ed11479347e1228a510e66029c05085bf09c232ae24c8cab1b8933e61228a51175e293467c8a59184229142d58a311a070e2c7104cf9975e29342d78f5b146100863a8802099ef0f7c6824cef86761ed2669c3b719a533b63aa806499cf006407a470f901a0fcc38749fd870a3882062cbaf1a562932032cdc500ca29145d78a4d0c36031452c85a9194511ee1ea8a0c818b0c840328a45175e293430d80850106021c23d80c1067a031419c8a3d1e1a0f543f089af119627f464a8a3093fb028c050900888f709145288733175e29340328a450c3611ec19a8a3d0fb226d441e89fd146a32845208cb9870a20443e54ca1879e3b422bac38b137111ee4fe8baf149a0194522861b048a29440d680850106021c7868d1508f628c42d580d90aea1be42438e95035a27f468a824514a211ec5188065148a021c04280831e1a15d437c8321192a0f5451e8b3b8676126448d4575848a347a23dc06500c203e44fe8087010a020c7868a35148a2ebc526861b0146028423d839114820f7c5849009048a294405380a101f604c42ba8417147a0cec48d8499095e13624fec065148a2ebc526861b048a294405280a1010a020c043873513fa3c346508a41071e0a4410887d9135e232c65c8b3b146132e61908d249943021c042808313fa3c341228a510e6a0c840328a45175e29341ef8afb135e232c650839320a228c2650c321014a02847038290967727f41c9847b8b8635b2032c24514a2019423d4a39848a294405280a1045e082c14549fd848a294439a80a5014227f2032cbaf149a02140418061010e32e47868065146216bc3de8999180a28e407a8f1b01821f6c4c88afb078e28f45208429077d28e60328a31048a294459d8ea280cb3284032824514a2339c117891b01ca28e2673c087010a020c65c8f0d00ca091452880a50142339c83b838d14821eec1ef8323133222146d84ce780ca28e6673838d1482021c042808319723c3419183df147226bc1db8e2a947309145288a391d45339e05180a11ab93306078838706d132e61228a51094609145288065047606b45144ca1848a294424e83b71ea92cee5d78a4d1c2228e630287d893fb08ec660499187aa1f6a23dcc2114b1019623d8a5900ca295451a87bb132e2c0c4cf8b2b1332301412881ad0fb21ed41908379082a1af4382878120e6201a032c7d5048a294403180650efa39aa4a7c7290e3d11ee1228c2114a109fe4088e5a848b0214041808704fe28c41228753129e20244088a5d148227f469a8f0d08f626bc4c88245197209fc5188a2d872609ca23dc087010a020c13f8a31048a27f469a8f0d129e204423d8a4093fb091465c827f146227f41c587cf1a4209144fe894f101229745d78a4d148a186c3a98a2d1aaa25f2516c245129e20445208cb904fe28c41c587cf0ea633fc396878314a927f6122894f101229745d78a4d148a186c65c881114821d4c13f8a31010a020c0438f0d1ada2c241c989af13233f9c51a494f810e0214041894f1e1a328452e8753048a0edc13f8a311972264472d858f14820c8c06590609323328452e82451972021c0428083129e3c343a9827f14622ebc5268a451ada186c1c88393148228d41ef8b0904423f744d7494f848a09fc6998a308def2ef46da447b90122bf452e424588f627f437b880d14821b4c0318245129e105420b8a3d132228e41fc9059066a0d944e5c203048126461228a3514b2272c3dd494f848a28d452c847b0f76265c5818999110a09fc51880a3014202140418087129e3c34191822106f635c41a6494f93fa1bdc4068a4114b21eec4d1883d048a28d4187843f078e11145d78a4d198611ec4cb8b03133e36544cc8bc30da60edc13f8a3113f2025c0318f5b145a1fcc06580f10ea229145778cff0a56) (ReplayFast.packedGroup 6 0x17f4752c18918413a8e2cf8e95817a0432744c42f077a0bdc4034e7b8f661c846a98e5785f6099271fc0210c7618fc0394e2b804200540098017124921ae435887290b700842518ae50de61be4512852105a201ca0a7cb13120a03440a7885a97131cc45c44943867a0cec4a14e158f26201a610c1b91841382e259859a9c0f0f3c08a4ded8096136a6ecc5530f3d371626c8db1895234026c9c25104ae08926bdc3e1061a10fa6b8c1e70d5d35b64cc8c051071358639f86e711c5357e2fa85ed034e40fa6aec6b715d53556216842b1e1934c61958aea8217042c0444d258726383a690c1cd1e7d3456149874899f3097c14648fd8b76166a430c61b193626c44b98b5516a226a445d8d95135e21ec4d9875b0d6e256467186dd0f3e1e8424681f30562154c16c8f3f15e222d447e8edb120a2d6c276815701a23c841ec868510c133b61958a8899d7403c3ec4cdf954629dc5528a3b1416220266ccaa3044229da669ca8b15120f3c7734cab837e10ca648c6030bfa06240b44c7580da194a62bc7651545314e06c847a9843030c0b449c38042200c4e187fe975f2a2c5308a891723105c7874b6f8042004c7524b3b8f2a201a52ec6b50db529663c18a949317262c55d86111589295608380f9028d294628984f4949b291430185fd031214643294a458a6e143c2af4a419922180c2fe81890a3a194a51ecee91a0128e62d581d518a6327a51ac0d9067d28c60c8841293fb0bf43ca49f98042005400b8013131927ce26e84df0a2e129a4f7c2ef051d270e0df8b4a9237012c14848e985f601860108060912b262c3ec48818eca3fc243fc75f19bd1936010818500e51926324806f0c99215e2b08f7c8dcf1eb47dd46e5804e27ba208c02713e50ede04d8894872f27b474443538d6e3c62131c09f16dd091601d8fbc835b1b3c131413d8b623e12053c4711fad02960618fbe8147137429c84e08143008400a8013002e24da043c021002a004c00b898e810b31d4032408380421e445ab80630e4101960108013002e005450040638042215a030c0151cf50086031824514a206b403087330e6e1ca452c8a3514aa0c3c3dd899f1b2a3054010825104e2084437d8487094613441cb406180c2019452285c101410196043808501060d4c78683b714b201842d387bd13322214191806514ba091452881ad09461b9c37c82111eb20d32050c063086a0d4c1db83991462021c04280831e1a296403085a70f7a26644428323048a29440d680a50142036469282110df20a4424389fd1469018605380a109be12dc1db824514a2364c05380a109c2121c1cb8063010e021404183531e1a29645d78a4d148a16a43de8999110a12641918435014a028c030813d0732104409f80cb01f20d3400c821120d510460d68107123628e43da439780c6021c042808306a63c3452c8baf149a29142d487bd133210d451a839713fa35b437243b780c60d4c1228a51035a029c0508c21076e084437a84111462175c6b684df072612a451a830f10fe295401089611a0121fe2088a31048a29442eb806514ba20de4048b90882316fc2084825910224ca208c10f048a2944031806514ba0d4c21a880920ad0ede5d78a4d00c60914528806514ba021c042808306a63c340d680a701420edc47a84111462075465e8a3d0b7e1ed4270833d167510461db897f048a2944610835308210ede043808501060d4c78683b7119634141e388090fe110462eb8d6d072628d46988063061e0084669406580c6021c042808306a63c341228a51175e29340d6806507be1d4420886f5148a084430d8b431a090b8e2d48c0880c7021c042808306a63c341228a5100c629646108a450e6629045d78a4d035a0b8c1c88a31064616ac06c882514ba019430d87510dea1bcc10884871d2a3492412c06314b229041228a510e1f1ccc40b8bf888b70fcc3f842e380c629641228e2114a103161c78e2080c7018c6908a4480c72ebc5268a41048a29440318a350e6e031452e85a9010e021404183531e1a06b405280a301420b8c30283230f7a26644cb8bc3110a2c0c22d821105220a2c37c838d048e121c518837910fe10541e3880d08cd116e043808501060d4c786832306920f1c40687f085c72ebc526824514a21cdc2d48087010a020c1a98f0d035a029405087bd1332265c5e18b0305c6084414886f9071a121c41b8a3085c72214043808501060d4c7868323014a028c171834d069228c406583c7071a315c6bd8460818b2ebc52685a9048a294439b8087010a020c1a98f0d014a028c05080650c361d440628999132e2f0c4428b0306461c3c518838d05220a3c1088247069a032c22d8c568e1f021c042808306a63c341228a5101b234942c18211090e1bf209ec24514a21cdc05280a1010a0a3c6ec826880c7018c09e870f14b90b8e4428bc3010e021404183531e1a2ebc52682e31a491c3e032875106a609ac1228a51035a1bd468a87b48823091452881ad18e504f60318087010a020c1a98f0d1482091452881ad027a28f440684110946364c37386f90b4e1fc410887c1078e26644428db48823021c042808306a63c345d78a4d101a0c9452285a90f82266444283b70fe20f1c1a58c95019628c41a980a7014602842e08d6d09be04fc2248599100504f63878a40812f1af44eb406380c6))) (q (ReplayFast.packedGroup 6 0x44e45448c971535460e89c91751511460632f85fca2ff30842ff517d819604628bdc0c3007d45e65548aa10c362a728bbca6714f639e455546eb95661bac541517587be2a6a5cbcb9713a10ebe1d683af082e1084211829d13b2283c57a5173961e2b426e5c1911b95354655f8d5114f545c65538a8515ba3fbc55a5105a20a2a228b7d0b50449442e5ea817d182128068858a8080cb01940d68a0096672ccc3dd40bd817a00fa8b6c417155545ae1ce89faa2d3186c5685167900e45942fe515f846e0d928acd1591e3e457c2c751658a86370a8b1c46708c60e0c6dc51618b4202f471846018bfa457c3004ced864633b28afc1bd2205226e44d8e28a2bb2b4c53885ab1581456e0098168960b2aa455b8417160945662fe8f1509a1455e20b8ab0a26f326c89b5155975e2a42336d09f0cda16828a9c2f505de0b52897cad90d6e44ba336c66d16dd44c60e19130a2a319bc8a78b4b0ffd453e337859aa2570cd4895514d837e2dba8a5c7550f0600ba357c1350d5d334e6698a988c5f18bc03951498cde3c028a3c337067238c28a2c193032a0daa8a1c3ff1f2145064068c809ae3204c6b8513f954e2a1456e913d86562da26e3c3391b8d44ee1e49132a2730f541e78a8a960b2aa456f8ae1160a2a1a89bcaa3182e2ac289ac3ff06cd44ce5548ab715be398c5435131812206ec6e18602a25f2b644ac8ae0973f205c5cf512d8c0606240dd8168a2573df41b54c3d987a39ba268c4d10bfd44a63dd83251665449e2508072a24b2c8c88d85fca2472a9c5708f41152d165e19c8596a2432b4488a8a7ea23f0ffc1b549c9954e2a5c19283ac8007000c4e44d17864a345a5cccb9913a944760498432a237370c23e808c99b33364544511995462cd45535117870e0d9a268d10309a144561288b0ea20702fc88150b78b42030c85b511386462642665cccb15b544465618d2b15a9103e0378071081d443e55883df152544363e18c88a2170c3c55851098eaa1d4c56d5107885e10c400a5105954e2a747d48a62a20706140b444d189a2163a880cccf15b5082e392820b0f6943fe35e8abea1fb2b845438adf21f71e0c04b4fbb9f7629fa780c4d11e0143e633985fca1e343c455e50f787063ff287ac6cf0f69398635b8e60841f083c39b8266a1e714c456d50f18c362b3a877c36506d60e1c07b50ed8d6e2ec2875cd8914f543a63658ceea1cf0c8c5b450e5966a2b6a871cadf0c222b22870d01f20d13d2e2108f4a9f2308ec1c0836c932720647c88992a1bf072c34781ab023928f635e8a3c938f0cd44e34f1f9f5e3c7a7d3c5930b16032c2d38fa699f308b467c50dd97462bf286dc51d07fd43661998988a1af1ed419b8339008543563d98368a1a71b1c38e87250e56099282ec5b720b943462db90cd01e2163c28e8ddd1d5e433e11b836ca19b03c47a74d219a421112733c1531ccd431e33c90c6a19736ac5ca86790cee2dba864c1070191431e33b8060a18b1b1c394885a9fcb36243a98fe493230f544c88f9d9f3a0eb2861cb9b0fe2101c0e250c1892e162a705c5b31c151a762c88a2501e91a6634e86990b1542fe18b8286a0d71e4483550bd87be110285dc8e90e4142e669d8998a16f42b43924229913e08a285ac89d109942ce06b8f3ea1630c3c6fa418d831a07a2857c5af12f236da787c23b15053b2e3028eca83b70f3c78781db11e50c760c980f685930a3c14682c9063942b636786cd007d42ae2e48e3f0b1d42a63c8879316dd429e2438958a09708f482586faa14b12cc2ce4dfd85da0c6a6a1c521102e350c2338463031e0e4403982c707820ef46fe81b1067a18b40b54d438a420b3403981891bf20efc1758d42a14703b41b344018c2217d21ffc40107fe01ca850cdc92086064428f807280ab10fc02a8348a13f16d42cd50538c7a414a84ec80b17093f6e3588fdb0d4d426e3f787ed0c8a3aba84cccc31e7d425e11786f8a12b18f459750938f2620021f8c3f107de01ca848c3fd07f601ca847c7f10fda0ff40e2508d89ce331a83bc1011fc141d61b28d3d06d540ee35b8cdb0eb6361259bc2bd166d025615c80948043008481d504980424122825c021209541560109054a09b008482648538042214a006c02100193abe0108eae838b00840e24c038042300a60cc0211831115601084549bcb00846f24e9d80423a7259fc021167d31f60108c7c802b008400a40138042004a00bc021002d37760108ddc85070084141477f80421dfa640c0211901264e0108992990f00846434bc980422f2258dc02116352d5e0108b56809b00840264b4b80422d2a039c02100e50fa615e83e89aaf0f0c1de81bb1aad38264068e08a0e7088c5b282bd069141ae25a8722a0cb008431a863100e541861b4822d007d415e078904f831e163a81fc84d0296216281ec6b720e9402636486cb12a13fc60108eaf0fde3f9e168836a9dff008400b8efe9c8b008472286790cee004a722c0210cf219dc00a8e4512a13f5e0108ddd0ef93efe010823b1fd61be428f904a9f7b1eb41be4fbb84a22b426b6cd6d0f753e166808b2d06f526f60108665170a1ffc21889bc9efb00848274f5b859e06542074f5985a60b441b64f2b80562bb278cc61b19353c2e6b687bc9e07166c2d285c102193bc601080171e0537c66f8879e9dd3150c773c603175a) (q (ReplayFast.packedGroup 6 0x48cc7015253812210cc70151e38122006c27981690c05477e3c18352a2d3477c2c54ecb8a0e478a4e0ca930d6a2a5226ac417010d114692990fd22d2114426a89c0881f103c27a49c1938245a492991cd1d96204c42449c188a245a492989c109ab16e426a84c912ae46e692391b89d9744e477f49c1a39a380c3dd84151332267c4e08b2b152a445453a49c1864a301445e8b5d1d962702925c5bd021947064099028a2d3470492987bb133243f4602896f16ba18148b485fd0eaa492a92ac4af1e05491e0618d0b0c06144c2ff51c1a48e49543ca808f2292470491e5255a48e3ba62a38ee8a4a71cdc228524788a2491c39b90fca497138c7165247a48e2e8c92552518966453a8e6d1cd0f062a92927c7b30dd20d92925c091099212cc78180c31ab217fa923c7ff248e2072716c6bd1c59491e701924709911146228922d10932124401513587922cca424c2fd246613245a58ee916dd11463dd913515be2b6c35a84511552265c581899f16562b7c2dc914f0b3e12a407d87030f02201c20a8848a26b114488488130f76398489a8999248b30149228b5d09c618148c05135956635b455244d1954635b4558445188a21cec13585d9103a10d4730910909a22b7c56d8aa9158644443c18999133e31544b78d95244e440467187470e921e7c3d085251a1e0a5c489c9130621134622891090f76266460284d10fb243c43c191d88b1b0e0489a44d195ae45a464d4451a29247148a48451103a134456f8adb24961e0c7018795011e47042ff85fd2206138c2c683530b4e30ec4b851c18c6218d42d9920e89a345248848e6108a213443c08795011e493c2ff85fd2206138c2c685a723821ee2927d1090c0a18d431887d9135e31143dc85a7241f1324907914e89a32074268842d100d134688484d1249b18148d9524b885610b44fc524986321182268c4d12479491e215923316dd114626a8450a48b25bc7164d078096341a26ac4b31c25114640e91090126024439d84c909663b9c2cd85430b4e170426a88070f72114422789991e06029460280190bfe09a430282870fb2084487952438a4217f2920d18715b948fe2898602a47b17fc88185928e371c6c4d7523b802a005c49a5239896647f68fe8f02a46f095c1bc4cbba2b6005c65d51bfa37e13d291acab115da2a8a919c66f037e1322918ca81230e2ac2917d1390fb5471e03691c6a4531a3c914522d8cde1ffa4c7c925182e263a915c107007d48a65578c171541489e5958d950f1641a416d87a0a44b034c2084e4b9c9613b2300c6330fe21fb41fc8eaf0a3e14543008592a447343c489c9131189488635a8b6508221b6a90fcf1b0b1d487648484aaa43716bc2d68abaa43317fc26480c3030d485e54885af14c148562af84d8a193059c19e90c8920730143ed83431205484e56a85af14e5436e2e090cd21b6125c8a350dba19a417486d90f6a17f097485f52118b5236ea907cc21095e32ea4abc957228d48365318a65182e29ca905c6331ea9482605880dea40f092c7b38c690a6612aa86cce8f21b22c32753c1c31d4d0bd617a83bea40b0c944c44d15969a3452901c2a307793f4e00b8fd29d1b31544428e8ca403006407b51ff870208dc14351fd9a220cf43da51fb91663fb28fcc5a70b1547de5508325152147d604f809b0d2947ce43f883b1fa1432607290c8a3e30fd411b833506c947be04684f4a3db2a9460b8ab2a3d73abc3f8462b867a18aa8f4c09b013a1112778c0131de1479e2938702a3cb3abc3f951e38a161b6a0bcc9a3107a266460283e302f21f72457c03b00721c22184c309115d35ce1f38d72a38b17148e249cb8586272a8f0c48f0ede1b6a818cc55180a40c28efc5930b9a3c6a8eecfed0e9d476e110903ca3b325bc6028c9b1e8a2d428ebc4af0085412e038904aa3ab03ac2c951c1a38226628e9c32b1a2e20840d180b3165147464b7874aa1630f3c85851cf81da0db28e6caa5012e29da264c5a50992167a8e3c0f3238d0fbe1f782c7077947064b78746a1f3470487c51cb82ca0052658c33d1961472680f8b0ea38f41942c951bd866a059c8de8b2289e317fc2fe815f09e201ca7a2c60509c617f2315c16716463fcc1df860320ca18ac0ca85130ca53bfe3dd8f45133112b6256808c8c5f004c77f462b8c5618ba8e2c6290b15470e19a801902ce2c8c07591bd0c6208f489551c189e602328dfc4f3002d31d60388c74a37b180c2898f7d237730b41e182f5055146e63da91b78d921b2c01f51b5802e059430151b397461f626d4c59b0b7a36a28d8cab507be2a5a8d7c8cb19ed46868958335058646828d6c043007e16728d5c3f1078146a653d8abd15563f9454651a7902e31f22f1cbc908ce178c23151a586760a941e2466d8b6a19b28d1c3350f690bae1de82eb08c5455e8ab8aa2a3433df41de519f996e2a028cec25d05fd226e570889b15b136163aa8d85000938d671a8794a3370c8c6594f5d9eba21628cccab3232f0f7c0025195894a44aa8c9c36b02760d92791c5a91e4546463c190b09e3f35345ae4f178c023c5c78f4cdf99be2a228c7cad71506284454a4fef95023fbc558518d8f0633fa8c5c41715651fe653d8aab151a1d943fc5169a2d22afa89dd13b156d45a68b48adea3130dac1b2838b01ed34fe4078d3ea30f09446ea51858fba) (ReplayFast.packedGroup 6 0xc1c3d05223885e441c2188017244549b62178431010d49ae2eb8a2c932326441a45269864633aa176c46b05de1192146c23b209a0a4414682ed04d1499e88a8a78a4cb0bec400526399fe258465b47d1871e1f42930cc05232d494e009801724a52eee4048bbaa4a7005400f4e699a0a0d2c10d8e68a487146c2af51ff863208e448d51c192e6222a0f0c5d303c21aaa8ddc41b1a2d45a606d861d0af9434606d857c9faf1da41118b649207009c4814455902a11523f5c7eb1c3d3b6e1c390d0880315842004069865201a2645c0211fad264e40c899319162f220a7cedb029d0ebe19583ae9fbf027c7ef5159a2b2162a3e1c03d0f8511562e38454932b3fec4ca4ec18c6645a26d4c0271d81109e25d8da885d7109c1754d43866a46ea105c6cf04151fae3f58d429fe301c47f84ccd866a3332382c6c10e09468603891a09e2f162478b4a358b5628d273dc01d1cf53b9e3378ee690430c8c41040698aca01a28d3c66b2381428618c91fe9faf0b4c850494f8d8e253a6ebc5211fad114e2298dd698a7197c629512f8d96494a896c6330b15343e27f8d0e92870cd44a1402185a6008248dc38d1235351e15982bb105e1a143d44c818136027422349b9839a1a3a382c78b04aa1c123fcc78915e11e3e3c7825918cd1f9e3f38d471d5d1f2e1c989b888931fe40a588090f96200c6cd912f13fa32048d384490a86490c3f8918f2259495e1a59205118d48ee441815aa45b2cb438547f98ff2052c2df859f0b3612cc2578849248e370c27a91b7245948ce826823b05220a3418b8268a45f461c53f522d8a2a1bca826c235209934962eb8d24a26722b44c34f279e4e325a7f7d11d100d3c9e49389ae9bd70e4c7a347f98ff2314e2dd8a158b3e23f440789c28ff31fe4408845094232af45468a1114f51fe63fc8aa915be2b0c56a8ab72476285454c838907162a1c53984171bd636da50acab715aa2aa41e48a1514e60e4c8994a15882e3b4a3fcc7f9247641240a58a410b7e48ba3fcd23b1e4e1fe47f78a1514da2a8c5588acf245a2a4a50acf270ff2285455091f7152229ac3b28c529fdf48ec79385c30726167c07d8fee942b186c9198a89175e00ac50a523399da186c9198a9b20a2298a919cced0d6a44e46ad89af0eca2234506857312b13c9e5528ad7152a48cc508839315051fe654e8abd15762aac54687f915fa0e4c4da916d1e4e299a91dc14b178148ce5528abf15a22acc54a922d14dd3fd61958ff5230d11ee192847aa45f293427040f7817e061407b522d864a4142793c83d1e4d48963a98a92a31f388c264517f94ea33fc54544c98036019c301440f9f3615ea0a5c14b081e13242df88490b36120429f84f500de18dc8bf440f82961ccc912840f15be2a940a58739231d48960a5873324493c663aa8f18934f269c7c651d3882e474a912c40f02961ce426485bf01f6166c4e1881119a644ec7f7d2251fdd44ee89d8aa8a44b334c6768cdf0eca48bc4d7887b11ae34dc4108a78a447004c49a47f98ff22a723f0c9a90fc1103e0a58733081d48663658e1aa42b0224046808b197544be40187ff223a27f2886c3851b653fbe7f78aa28f87010c0469214881f052c39c814b0b7e13242cd8957109212cc25789c310221f0c858840f221942c605e89fa9be337c43ec4f1994f642c45554ea5802648ea6f5cc35230d080610080409bcb3c6441d8e249a93006c0864d0b8c663792228c7ff08a2200a0d8c7730c6e1fb20a5c14b0e6e06c2228cee913f906c622881b115c21d5456e8a85099221242718e2d123325c44b29114909317f475286028363052c39b81b08c7308e416a41b188a22a140a59141156a2a9c56e9241165a44520a5c45115ba1cec0a581b10296212448c414b9232273c92b85d908a22a9c39d826b156a052c31c863724322466228873b1232342c406922c9a172b740d8cae1086a2b643a98783154e09ac2ec91d912fa1e841808d0b0c0a17fc2fe84e316a225c44b9887b13623094891800504220e041e3836d220610b40d884609a171e0c56c87530f421e7c570912f16ba14044d789b110f625cc6128e2d16aa0acc911499181b6489248cc451154e176439d826b156a052c6f584510bb22a9c39d826b156a052c31b8639114248cc68548a1a23a380a44dcb4d12f5052e56c875315ba1e0c35a8a57144e27c45708aed079e35244d789b11136361492d830d10f636544b9829d184a1e7c716850108e2149468789191142017c419800b044a106c0a583291321497e47083aca4bb10ac216862e9f3b0cac1e78aed082e3e7292dc3070f163522929c77504661bea759c23d0df531f63c1925288a331f42288eb2a4a729dc67f8a9a9d6717f42a185ff139e3aca228c45118fa18dc31c9219939e486263ec45124a631f292cc8b31131494e8a08e032466494c2ff85fd223a3aca929d2331c06450431b8639223a342a424c80d1091488e292829b24460c4263ecc7d139e494c92bc5ff0bfa150c759525398fa273c22886370c7248667748d0a9d67132461080c300de3acc781520f8a622ac28efcabd23be2afa63ec45118fa37ae2ff84c92466308490c8dea98fb114463e87e524594476048911c98fb1144907880d18f9483e22886390c6e494c049808f1a17132490785c11a160432929c4510c7218dc9298cbb2467)))) (q (q (ReplayFast.packedGroup 6 0x1b3457b8016934f0cec63f48498d8e43a437992b10f6a375c278833d0081208e95f86cf21f1003600687238cde36aa33acd6f0cea125c01e8043254919d62c586310f86157c25884d68ce7212427a8a5100de3082336c2610e4513262888a9086c3074c22042d5866a44ac1fa82c30785031e3c88fee801b003440480c706c20b5433785b5252228b4677824285ab0d840068809018e19bc2da8b5f213e4aac25492911c1633bc25782d5145a43245b79109235a132421782a70676380c1de8781078e260c27a85fd0c0a1f8c4d789b112ca365463592971eed18061ef92ae8a230f7c58483231e8513562e78bb28993443c8c843bb87c23cfa1dcc87b184907b600980170079062e0f6818b209d0ed63c1882286c319bc0a583610b9e1f3c5af909f024a21242408e0b1e9e144427a43618cde16d4948435589aa38aa164c2c911d24a3a18fd11d0866018c4f742d58b9e0e2c57391490f9d090e8848e61250e2b7a07acced135e26d4465883d181e4552006c0c7001a0244049867310061ffc5a5853d0a8617f4301906501ea4aec1dc83b507761ed412182d5063e173c817431f9e36344216ac38923e1090e6858777063e0b5410382430da234cc02685cb1ba103d6006867301e9003606383550f2a1ffc400867506c213242e7902f17ea00344d344c98142004c3c180c70c02172c73b87c90e724af21b0c0c708650d560638bd7100210bc59f83550b9e40bc5fa866d19da334c0658f172276162c302928d227245d21aac0c706c21ed42e587c90f9a19b439c835507290d8621784c9167e031c95b87770b961f243e6866d0e7245641ca835f06c2454c83244c989921ed40608d118b9619b25ebc2fd17ad0036006912c981f0f7c1a446018c6618043f8800d1df2164a5f3c5cb17cd19b63e491490b21031e40880c70cda1f1e3398c4e8cdb2044063900b1e6e005c0098015008619b207ac14b1715031e07a80c71022132673b8d1081eb3cdc40880f50ce6406426440f5818e3cdc40880f508562f5a07ac0151022005c3ca86d11002303c2148e5d06562492063cf3710221ed40638019067603d400a867309931ffc2a18c9081eb204479b80c70f6a0cdc00c827f085634fc40082f10f8e372c07a40c78f6a204481480c71b7219cc7d787ff0c6213226dcc8111e6e40a43da80c70182006c13f801314a210ac330880105e21f1e5c591490b2616446dc87c6a0533cdc8148673011a13cc80c8c90a05340a491fc38f0b9636ca814c7b506423cdc4088e5d011609fc24b85cb221a1a7272ecef101421e5488a880104a225ac20a8e5c9e6f204433a90289b0320543e440858892021433a843124e2406469f8809259205942188675011e49ec19a85ff259a31d46c040858cde0212629c38b1e6d02166298449190a48fc3968084a47f1124642801902ce2c8c00986030f2213bc6cd923e990b10bc70a40858892321436780150f2202128bbd17715753216629844925a61b343638043007a02348928c8509b614642af52d380824b4c9658e15002d4b4e3c884b90e3904b636384b70b7e4a6c2d087cf025a013270bcb1b1c2d4b460478089067a49ea2a2c5450a921c7293dd27b07891c7e17982f70e3d4a7e94f8adaa59f1cb42244d6f82ce35bc59152cd9c2e17fa4c1c06f130548fe63a8653055206546584d6fa47e35ba965d2c100c62d2c38f40418082010c39052c9867643d257bc4b915ed4b1e40b845aa58b005c00a92a6a5871b3436792a6a1770c8c5494065a176019273dc4b11cf5449659185fd224a010c01e8a4509b54b0639088e90e394afe2a1853f0e394af6218842f24da3a9405089f91de21ad43b29262a577180c0b383b9256a1ed24d3c431085e1054786926d014227e44d38ef0a5731af43a449a787be0c3c12889a6a56f1b24365808aa333466454a52b58d921b2c04642a396460a9c15184f101154ace95886f30a2a01ca958c6f905a21bca957c323251911263378449203216fc8a7859f095212cc25789c310124aac5b7842f1c0618ac3c092a7067643a474491091cc20f1c086926b23224abc5598a8315be33fc8ec897ca55f31ac4b191d9250d46468849190a55b03dc1b552ab939e2c9a663c9e9143e293c66352a98a421df2953c043007e1692917c269051d46d6048808f02ca02248da82a90a2646aa914caa1245e2aba906c61b241a075491442f585ea0f0a677c59f0b36041c25791b719de38c2950ce31021a2f42948c59b0b3e4a4425992a09a7304346478d38a54b137c26e85170abd36a64b7875316aa2d9414b8da911c54a8e6628a8c8593018416452a1814a29463018a510bfd4a7e54c8ab71fca2a1a421c5ab10854a763818ad6a537137423f89f2a5333f94541529795064a563a98cfe99bb036466e529392c24452948c59b0b3e12040528602a51f0bc4147528d9e861f727cdcf9b193d4a2e21487eb90221fac22d52899532439c543439187223d1a8c8cad715622a048c88adaa50f1e0c55b9263150d4a161978826a50701bc036877ca26744cc13852818f06445493fc96119fd415619a8f7d20aa0d9c11e80ed00e549f61ed8f3ea4f73fcc1545279a4ea3cfa93bc3df1cf149d620e8307088949ce4208cad008e087413c52718cea10c44014e9d864632520d8ce9d036242425d9c393176507460e8868ea4df) (q (ReplayFast.packedGroup 6 0xa265678a6d1402332455841ed9542298c6648a9a83d300847f341878eca1ad438d87d88307303c403416987320a220afc737212d003600686290cc217145ec85fd02be370c8a480910ab614fc35386a909be204c0c181e902663e4a0afd1c5001b07b40af866f02d20034251849f0b2e061c31a869d22ca273c8c78c90830f128c2fe85ff18fe459c8b283f51c4610cc3ff911b030e113c644400d801a128c24f85971842452478b84970c6218d42c2858d148a17ec8b28dc309ea212440380c720d6446c26f8dc704f709ec132458d8c0616340b18d111c3602222c6c6031922456c6d78019018e41ac2c682648c6317f48b391651b8644c421987ff10460ffc227833906cd165e78b86330bfe17f478a913a82d307b40af866f241605a4391814b238e48643e190650c6208f495886fd0d9200842cb47c38bfe0fd491e47239a7e1ca436392191afa288402041698e463d54318920b02be07b48e3866f0d3a273c8c78c9102d22124781469d801a1ffc403881d089e1134215842d191232ec8f1808d0da22882326ce2d15bd12b63268bca83db003434e81ed09462b6424387530d6e057c2569123135e21ec36d469d83da128c24384ad0d3a181487c469d83da19bc34e44ad83da057c78b8f4c83db19bc25681ed0c6241940af867502964ac436586350d9248543e18e0b14a11f0e05f90208ceb1ca436392b0895b057c006856d0bb212b43028633221219d456c8a9715c22a9c89183d5136225cc3918add0f0638b41da85251a0d19d625686330c0a057c337872302961f0c52285fb109219d426b48498a7e120452847c38e4612b431986050cde180c3e180bf0cea16423e1c15f0cde003439184ad0c6632444e78fae8ceb15b42d385cd0f7232946dc44f5803a13d4033853f041519368848c0512de17563ec8bd6895b19bc0f643f5939e06ec403420f871a30ca0f6ce7f1f29057e337800d02be12b425191c303da471c2ea820f0bfa1934271900915ba2b843aa89192565083e251833520ca18c411e83f50cea0a8c107912b054e005c2c387c28c9b19bc256815f094607b48e183350bfa17fc2c981650c9a01c41fa82a3041e46fa326c1650c9a13bc28a8849126f08d4822484989e2022c49b91250d7a1e0c39b89d71de1175631981c519c912b60af83350cde003460d84ad15b217542438ae715c22124302895895cf18cc34e45d5801a12b456c875315a619bc2b685d924162b845a78add0f0647644be879f0aa63d5c68344ad82be19bc2568497093e175442490650b0a162416a912b02ce08c48d64849893e125c00685fd09ea150c6de45d5895a127c24b866f0c6617f470584f4895b057c19a8f5520ca0fd415186750c0a482c33790cd1c1627e47e9893b1d4a16bc6dd42a3885e480a119c2a30ba9057e337800d02be128c620860520ca18cc0f6823315c22b743aa8b5d0d7a1e0c4d789b112ca25cc88a8747150a138c39b86032562059c804423382be128c3378c4110921d5411942a58df608445e342338cde057c2518c41249a2122107c09309464ad425692b104660a9419d820e909307b4319906509462b7c35e87831092275c543484984721cdc95886fd0d961b2401082c7196226320f6c4a30e5221220afc66f001a15b42ec81ed15a62b6435b875315ce2b845a78add0f0647644be879f0aa6341c30285fd0bfe2c8c271815f16a225c443d907d1bbd341e35b8b5d12b226c44b98b5916a131062ff8b2302be377a5a7c00d15c232146de87810f2218bc0b285ff0c0618142718b5d169e2d42573c6330bfe3b0434ed28f0bf919d621881651fe507b633792910c6607b42c291490cea125c24391090c0a43946838093011e31046b789af01163d0c3f14675801a32146de91650f22180c8e5867483db07b439192910c664424302866f0ada36e480f869d0c5610a43dd8999180a2b9a80fc5a7194536e68848ad515b629cc56f87830b5e1ef44d58b35133e154c2aa8b2b1a020b062378491243a23fa0f6d2910cde17342c881ed058219bc683ce0b001a4a44319866f0f2a36f2160c66f252207b494886050c6218cc2e680930abe44248d9901f1cc244246dc8adf1a0e34020f6c5cd0c6618c4832800d1b7a1e442af81ed08620594938860314a220742408dd123560fc40ef81390582118294bcc71153107b66428b57002a07b426c52918cde17fc0af85fd1646377c947ce0b1b85246639b8e2d12322a1291ac755136225cc71651f18d8e1ed26f0cde1154934fe3948d3ea2b329643a7513ba3ca37a43bd8daf219144b6262828a96b3029c5ac8d0ea1f331448848c55180a1f6488050c9a3ca3abc7f350798a0e1404345504f8d6e2b6a817c78315ad40a656f8adb0f062bda6efc58b1bbe164a7d7ce030ffe10b440e4f958bfe3c6c2c94e5d9cba2a927bbcab315be3e745524f43878e0a9a2cbc59724292b9e57387dc9e6f2acc54a8d1715493c2e83c87b8854f0cec00a82a7220e0ef277cc3871f7d39765598f0b15bd378654a83d515bd375e6f48f949b9719bc0634db995b62a6475f8a869a7f1b1c95f8dc30de64a0c9594d118d9a1b3c0444d0b950e33fc55b4c7f8bfa024c0478dc3247930863c98e15181f1ffc215881c97eb4424602896f17ae2d4491a4bd786a62b6a59fcdd5155d2bde3a98de10f712b9e64d910e93df) (ReplayFast.packedGroup 6 0x2b3a4fdc66f1ade019c701879525861e044018823001a494c0b287bd1846294430185ff1092265c3da84f122ca1fa43f2867116060c841e080fb05860df437d8247171246a24c8cbc3110a26442bd42098412099248cc4871821226e128827690fb1a143d3469d802e1a72431c6cf13f5210e081837e9047203457147c382ee348238dc23b070e0d92260c795098218ba31cc30d1ec913062188806863f1e0c12c906885931d4c3c3829b19fe226c5aa414b9ca2256c671412f842209c2034c32b1ab9019e033866f001a3cd422440678cde019c569806915c204bc21588070eaa385456e800d1582406c4d889731c5a138c3c089af12ca1af40988b831dcd04c60478781012635bc5e5412f80ce2ad4006806915822b4c570861b0cde05742178aa7182e26d441e89a9173a26bc46b83cf082a0cac1d68b91029229c4301842f154e0be417e8ab5011e024c52888490e362eb42cd814b248204bc098831f1509057640e880280d319bc034842b104501a60338069154e2ad420b832b0cde00345608ad3011e024c31c82c902962b7435e8783082219cc5288bad0b3e12a426085c114e23b4c54b90d7201205740e286fd047636845424639954e105c195800d1582289c047809315b21adc3a982c915ba1e0c93184110ce62eb42cf84a90b823404538896312d63b4c62a871906f2095c6d4441180364952164c08f01262d3a034c00d00ce2b0433787c3152e246455a80931ade2b4c0478323059224bc43e88cd1d5201a4874925512a101a6642800d15822b743c180931ade295c51389f1011e2b643a98fe5108649547818a7114a2022c25485c102920a9c68088eb0b3e0f1c4b580fb1a0a01a420842c98cde3214033842f100e0bc417b8add012635bc5958c0f222a2a14874895109e20fec3ba863883072a742d48aa080cf003457382c90cde30842b9818301261e045ec85d910c628843dc899f1656019c9238db11759019e164866f01262b9c047818319222de45288a0900cd2de6337925490c727745218abb157e2b0c3dc87551332267c602896f1b2a2cac7b987d91c5a1e7c68089110c3e11dc29284ec8ae72a745508aa9090334ac603901a859319bc0498ae717b21ef45738b79133e2cac4cc896f0cde114440680930296023c2b982c91866120468084a918f62eb42718dc310c512064cb8b03133222f4047809315a22acc195837b01f62eb42cf848114a2052488185c11e6e0eb453790d7078e42bc3d98f0f06d5120600d84809867267c5958aa51a0212a45eb8bad064246e2164c99f165626644b78451101a052c0478093082a201c164918b1a0212a463d8bad09c64594431d247236e30dc71642c98f02052c0478093154a1af468089d7095229dc5d6859b248e04340978131059115ce4cb8b03133e2cac4cc896f0cde1144406809317b230cc0a582d7011e17647308c7f1952380c20a82f905de15cc3c18d01095231ec5d6859b09c6491c0868353025e04c414792308ae7268c41e89971606266462a89ed14a6288c5688ab315ae32ec195802d0a622cd4671878511c60de404a81f1091a15cc2b88e8f104e32b481f81d3079a218a654c66f08a220340498bd9186631fc73089971606267c595899912de052c04785d90f0232a465d8d01095231ec5d6859b09c6491c0868353025e04c416492309977265c581899912de31544f68a2315a22b5c195802d0a622bdc59a8ce306a60de40f88553091a392a654c99f165626644b7918b1a0212a463d84e3194b0d4c8ab4c7f933e2cac0478093154a34042548bad248e3c0a620caa1082e2aba619c00d157e2a748b6832b17ae1f025ecc5a7229e167c257867297af267c4cb8b2b160634041bd84a91ac92de6573808f012619bc5a7ce150f260be438d8b3f8ce612dc5d64ae7969e2b9c337842f001a2cfc401881d1c060bc4049808f11d21e043158c8516f22f5c0068e030f022de4695899f16562664602862b2036340487e84a91c0a2eb42cd810d025e0e34095828708c208441e3929697af34ac4cf8b2b17b12de687f845913ae29ea5a7cb3f085e19bc573862b001a321416b808f157627945258ad5168e1af440189d7103a29fc21a8b4f1c0a2a443dd8999133e30146ca8b5d1ae63db46b3862311812d3e56a8acf23b2258c5bc8d00967f19bc573800d190a2afc56885a914412b9e59f8ae70cde023c0498bd70b521ef44cf8b2b1ade2d3c607c42f1c061e04049866f1ade32140478bd99cc22f2a5ebc66f190a023c0498b470f761af46b7899f16562f2e3818b7989523c0a59fcae70cde1f0c6428919085e2b445598a951c0616a43de87811332267c4cb8c55110a365458180931ade0b5c04783231d522cfc5a7d0e924aa022a278cb1b09e12cfe19185a91446294c4f68ad70a62333c43f8af71d421044656855320ee3cfa573c00d0cde32140498abf21fe35bc3c187bb133e2cac38184a9011e3c0a522cd1f15412886654866d8cda2b4248cc42f1047203440147c3866a0fe411982a316350ea61e5843f055e0ea2391c3cb16251c6e00d86cd0e4a12062408c908d3b004c00a804300c236ec5bc8ea48cdb406c56f4635891a1b9481e46319f2e29e2314cb3f154117f6398866c8bf72b3c5488d8914fd165e3f88dd70fd916366768ce88b0b212430144f580960a2a1ccc42f2349))) (q (ReplayFast.packedGroup 6 0x19846e589fb167e06e40b18e0318b22eb43c085a70d463fe48c084e30f7a1d544cc8d4517ea0f7c90c867492ef08cc03381310cc2059c0b289fb0a4712cc29149758eaa33c442a87871fbe1e92450c76b16d521de7ef8aee8c6b04c403386610c6a2e143ff8b3f104727ec301cb4b0a8645445d686030b7a029231ac13100ce1984409880b0ca608cc1fa89f908a2019c33083f502ce18d425485228263019c33081310cdf2e1417e87fe8c571d540338661180a25bc5ae8f451c5917fe3c987fe8263019c409880b0c562b8455a87550466052409885859f3a2a9a119c0670cc217fc2c286a30b3504c6315806710162b844098661085e32147018add0d7a08cc4d78965026108ce1198005066a46c2315c0671016204c315866f0ca61d5441186bd10ee258c4cc8d01193a12a48a74877a48a019a411c0670cc239747bb85a7029216148a747c79ada2a7233ad139151119be5548ab70656105c3298adf17ae1eea329c0670cc22be231bc6c721ad18ae033880b0cc2023c217862b0a4612a42c680671026202c3308c85011e10bc3158523095218d431b8335174608ca31bcba3233118d656f858d8f7614fe5da8d008a47019c3308bad2496166a119c0670cc22d740028605078e08ca279ca9d1ada2aaa278c6b7156113be14e83aa8983284454e444da35e26ba13dc3cf194200ac3ef4067801a019c224866f1e69072e78c8ac2836345148c440c79b3e36da033c0c715a60034560827b15c206c42268ee709c6019c56e80c3a46a406a033c067036211345d680fb0cde3ba47018415018e09ec570800d154e2b04569901b065626bc46b80c30d8e1c941238376818700340638ac104f62b4c570866f00ce06c42268ee709de024480d89b3107e26c44b989af125a21ec3aa8ee91c06138c2cd85a7175a1054291861b154e295c51389f115b21adc1a98f030b821d343c380a9018629c414e82970bfe194c0b88ed703961a543478555034e40f46f291130c6a45ba226c4b300cf19bc03380c70c5e2cfc7018781001a2b0413d81b1089a3b9c3ca84e315a62b8480d89b112e62d4469f8ad8889b031c33780670c5e2cfc70184b70f2909ee0d8866f04f63ba43ff880d08a109ee063866f00ce18bc59f8803101a2ad470187950f0206c4569827b15b212dc5d68ee7021202946e185ff0cea2c6a13dc199001a2b0451389f10ce212dc5388bad1dce16ac0ea80fb014a138c2ff83530c0a2c6c4b8897512ee0ab438a883f107a046434a9275216506c60d8866f1b7a09ec04885430a8e130213dc66f1b7a019c50441b1818e00345608ad300ce19bc4118ab5036243a413d853f175a03ec27884ef09e6150c84891ef017a380c6588167020e1054154844d14e113c629f80910983180c0b38f0284f743a43378067018e18bc6b784c102ca254430184f11b8619d20d8cad90ea606c45d6827b23fa18bc07d8823156a00345608fc5149a105453880a51d2a180c2ff84ef1636113616a8a97064628d46f3887684f703ec4118ab5001a2b042188b2702ca49c408487810c0617fc6118a7109c61fa454b83c1146a0a4c8e88878836306c425984c0836312f425d862f02ca2942063c27b018e19bc77487ff08a206c42cd85a7175a03ec701844d089e105404885c11d2a323c1b3858d0f79082e5618dbb157905766538ac2818f031c13d80910cde06c43e3866f0416031c13d815d0cde4aec87484f30c6d1f1e214862b1e05082e33781b1041609ec04891fc84170034063866f148209ec04880671f8a12f43c889ef0852082c31bc0670cde00340468b2318ea0aa48de8e17196106c6259827a818f031c8a0827b0cde06c4228cee9114106c6063827b0cde024403381b121d2114429f8bad0b3603ec2d384110b823c0c05e80a5191e2c8c30187b524f62c6c31b87e909c61acc20a82d519621ef41498999132e25bc5818cc522b114fe2a3853f2576380a228c4bd0f22434a063c0c704f619bc04880670f8e3ba422890831c051f1e063827b012219bc91c40c78cde09ec25e859b0b4e2eb407d87c7101a3f1420a8091018e293408680a5191e3a543de8b230c0626644cb8b1b0c6e1fa4271896f16060b541e18c1b05263314912874c949b12f42e0859a90932b7c6ad8a948ce7486c53385a914d519c60848ec2895b48a4568427b8cde019c4fd8b3f1c061e54337800d00ce27ec59f8ae7149a380c42484ad0d8e12dc773867122ca06e433985ff003a1ca463a92a90e42136c13d86fc895b21243378bd900ce27ec59f8ae71c061e0425b8ee70ce2138c0dc85ff0c0a12b25a7caa3155245e46dd4b3f837e06ec6054ae780ce380c337879510922cfc0338e030cde1e54401880d0f0221245ec89fb09761b34773867109c6459407d81b90bfe1ef458d86751332265c3da896f16060c84652837a944331041bd49fb80264b12424c0670cde35bc4fd8e03109228263ca866f00ce35bc4fd8e03001a0574510816514a217fc00e8c75236927ee2189107002e4a9a424c66f00ce380c3ca8a2102ca200c2ff87e51ade4b0c301916514a213c43f483c105861bec14988490b36169c338810901f6138c611878110461ef44fd8999134225bc6178a090e961d4c9128ab1146a29b2510cb6f16ae2eb2504c0671c0619bc3ca87811fa60594528860309e2138c8b283530cea) (q (ReplayFast.packedGroup 6 0x5c009804316de0d545be801e86ab00f40438c750c5e0d5420a909d186e00341fb87bd134620f44d0883f1332221400b801500260c8c7e98a4911de00cc7548607132210e421b8c330d2926460068a490ac231d43178355082a427461b83f70f7a26645e18fd30c0e15ec243857d110a005c00a80130646245c0198349132208447528a2918fe3f2c37d4c7f838a1dd41fe8d6a94531ecc5144355807a0d525e2c3f706a92826050806115d50fde00b801500263c344a1927b02d601b41fb8d6a8d3b181c2b08bc4807b31d43178c370f72003452489351fa6005400b8013133200f405080610d3a263434d8f0d0646238c2b08a092006007a34ecc750c5e30dc305869c9413005400b801300862dbc2b08c6f003d00f663f86ff13322f0c5b7800d149224d47e98c75186e005400b8013008600f4648893b16fa007c7fb8f0d0d360e04504814299232dbc107c5c1041d31fe49a81c7134220fc0068a491fa630dc00a80170026010c5b78f0316fa195482f801e98f707143f74935802a005c009804316de16e4332859c80c31acc00a80170026010c03087210e561adc49a4c758b7e005c00980151c6124fe065893e98b3235c47a84449893414c31e82d3165d30de00a8013002e169c7184c33998649d493e844698471cb45e04c218b2214746e44c1b9ba60cac5544c0f8b3207049604c0ba112180c5facde904c12f6606b857c97af3cac7204bcb9cae1c825dac51d06d645142c4864a975b38848248eb6970b360c695478d89d21e343a34b83893a164c01086fa96f300345234b6b80da193a5abc29b07551c8e1e68722860b0c142224b45958e1d6c5664b3f956e18445554b23879e1f7a412c825023d2c6e33286a695cf11ec8ba8a0c94633fcc51883be94a320245f34977a12225dc1df4a4d8c0a410a508d15f00e527be3b38e98934f0f341d64977867a269a4a8c2210eca3f7248dc5191e5d1566191895512be2c0c45688d1210a09d4089834c83a318340e8426d96ca1e8484082b304da45ba29bc98b159a2b543038ac2899f198c85243fb8fde1fb41fd8282876b1b1447143199ffe03c43f48eaf093e1652155d1ff224d0a3e03981c51bdd09f62988a9283bf1ecc242403f8b8200fa0a1c98d12a224d450c8dba820b1ad45e6403f807e0e340258143041e038c0ef827d051e04142ce84af23590a3e13e803f214909f633b803f041e077c025838d0286038c08291d7007e1682082c22d217e005201fc5c1001a436c1da8105020e0c6401f84af08062034844859b0fde1994130c5210c95041613e85c104c21cdc0848107071a012c3bb8105007e25dc11684c3217e2dbc134c6770b3504162e083b5020a0984006804b003a12bc14782ab09b212541ff8073046e42848a98268876b0e3407681e51c1d0aae26784850a1e14dc27b428f895e04242e0804b08fe104426c853b08562dba13ec2610e72041439b90db0212041c00685c1071a012c48d8977003a12bc26c854d051e01bc038855d0ab2143c0b58b6f090a0c5c57f9109055609f47078461078e0d8c143824713de28444d78965188a0ed44f98d2b22e527ce5878adc876b0ed455f49ef95c22b0c56a85a9205109f63d986b3024243541b3821104fa0f1c17f87811f06315460286dd14222b6a147c5c1071a0a3c70781e510450a3e1c680ed02420a3a4bbd147007e08b485f8b6f096613642ac83ff06c9246e0848107020a17041c6804b123604840f2897716de208c24a803f045a42fa4bbc09312ee007424a8269214201ca4bbd14720c1246e13084c30212041c2e0838d0096383c076828f092a02f411690bf16de19dc781451795a62b54567898b1b750c661168337080643ba130c1090b8209844bb831909662dba18cc5c112ee0c5c48d822d020e12bc2cc92a684c304142e0838d009603c40768121063202f413084af09b90c6600e822d209a312400a84b313e5098605e849507fe01cc18c89ee820b17041c6804b0e6233e4130810516de12d44bb84df09ba03c405e853d09324a6c5c741058e620e340258cf90b8204140df81df0112383c25880ed09be137428b828f87fe4924039426184c20c5c1474a41a28612846c54a1193161f72504c737246527be91780638126023c18b828f00c611824bbc38d0096383c26f84dd03ca145c411c3ff219e01ca351c329019a0d32313cc55207a086c43f8c050d6e326c66d8ecb06860f9c471884d1d16189a33ac6c71b211986057817b16151906079838b0b9e415c0a3463584a22d1465b46038806205c3f745858c823aba291c3df061e168c21f419d886a0d048c24131801a2a7a033c19f033a0dea006c00d00ce2edc098400d826200349674451859a0b4c2334233847a1bd20b3c72b1fd504c609881670122019c3308b850c061ffa0b3c23300ce204c09880910cc211440b3852282cb0a4c95c416391720a7a098c1630262019c330862f02ca2cfc5c241658262058c31780671026202c55a8ae10eaa08cc0a481650b09058e033866102c618d433a8ee90ffd19d60b1813100ce19845c28b3f13f5194e5318e9d151118d60b1813100ce19849388b8510461ffa315c7610ec621320b1c23300ce204c31a81310cc225dc0b1865315660fd431589fb1332327492841638466019c330816307ea27ec2dc925082c708cc03388130faa) (ReplayFast.packedGroup 6 0x12dc3fb87cf0b3a42a40848394996320446914ca99476282c0404bcb900610b400943ef8a4200841f746b183ce174c35841fb8d82238c0fd87088e3b2f2c38e4ca789423aba652c387239d27ee3c186348feb100c40c87f484c31fc413087ee8817102c4fd4c9d81da3c22648c0430b3531fe2df87331a5a12dc789853d254918de25d8636987b126c37d4c378fda39c43f74c318d9608fa607c0fb01750ce619b83390111302661e87c098073024204840b038a300a604c80b0cd5300e1418b2e976b0c3c31a49e7976a1fca47cc00d1016192a335c7ef0fe21dd414142338eea08ca334c6690cd50c6e1c590a285df119423582ef063519ae3358012867b0cf404447178dde164a070c11d023e02ac0704201803a006410087170de90d3e47c834d13ce0d3c19483dd202d2f163c491e70f3d122e482848b16252dbe19a83c294930cac66b4a29984a3194809435f9efa0d7c2c7851d0b2109b67eb876904d928665478a1187122fc2504c809131d27ee6f487ee934b318c4d289f9886210bc00949a598c6200c84989918cf2004a4c7c73917f10fbe1df83ef031201ca074c0e9011126363058f9f15d1112e35f8e8086ab10b42158354831b112c0c6415f8946057a4bac49709ad250e2cd866312771684607859a836706cc35449258eee169c862463f81e618fc2c74823837e201a353c2830d4e1fb428d877a8eef19cc25b85a70cca166a339c67322b914563638729063b151496040e79ff627a2046c03f08060e04406808d067231e41b280e705a201cc290890c811b20342018381011a3e4448685211bd2208a046c80d00820c744864041870201043bb851f0a2a14848ea808d080624941b249358a622b1a046c0410eee147c0464925845a0224045c6cd1af90226044808a8eef0e0471d83ff142102366c5877680831cc419c83370f66010424b808d0f6614546be408d9afa4afc00684f681170234045801292471ecc006880d09ee38cc3ff4917a2122692015cc97005649da477c813201513d633b8679096e17f4009416989ea05a2373c5c515c91a962b08cea8d37199457c466f917626a2146c38700961cdc11d8ef9209a0a34641833909320102321c03700724212317c73718e50ff61fd81c50c860ff43f845858e6626ec2518e77209213843528f2e89131fb437984758a3a300a200ca2f1466369c52b4203a23a20042a488028363147c2c54143901206c4006814283630fe43f787f10a4200cc19a8019036201cc66680bf1fe106c6036819316c1050e1fc87ef0fe2148401983351aae0b1c6ee80730362064c1018b6081430bd4043c203186101962da84b70e5a36ac021ce43254900ce19a83f90fde1fc40e287750312451411a8d42803f1994337401788121fba00ac7531579004e00f8ea506aa028400b8013002a010c363872900c9007e00a8013002e00345248c750c5e30dc5b786d30f7e2664602803313f2050c64d861117c2007a01eccdb193605fc3a98cff0f0a25d2019c03d1de2005400b80130ea61adc63a862f186e1efc4cc8c550dba087c6c48f0d199e268c41e899f1b2a245c47780330d36021c1878cff15de1e143c38501080205dc3e189228803003420a8bc487ef202c59785850fdd0d5661b8c750c5e00f477887b9133e2cac88a425388e2124a01ec015002e004c01e801f00862dbc5be406189d217b201ec00d149200f43038488807b005c0098015007a24941958252807b00f40438c750c5e01840068a490ac209ac61b8017002a004c4778033073e094c191832f065a346c3de899913422f0c46f8c2f0af617c42f6817308e21b9c4158b0d110e21bc420815901ba01240e481a30239094e63a862f001a29242b08c37141231d4317800d149230dc0d3c56103431af45754061802a005c00983f7131a0034524856118ea18bc1aa803d010e30dc48b88ef1a361ef44cc899717862c0c2bd81a1124a10cc5d0832b1c8e06ac05588e300c211d40508b290cae42747e941a198ea18bc61b803d010e1ef44d1883d132e2c0c4cc800d1492158468d8355073e094c220843f02ea0684186800d1492158461b8bc30af6237c1aa8017002a004c48b88ef006610040d38cad109a220c42a8d5f1c1a11c43734401801a24d45244253873e31d43178c370f7a268c41e800d1492158468d80cb002a005c00983f7131a094c61b800d1492158463a862f1a3605ec3de8999132e2c0c1fb8355002e0054009891711de00cc20081a7126b195c244c9351fa5094e1e38355007a021c00b82ad07b60ad47868943088a445c49d81d51fa6202c14187f0834f15845e1857b11be122427f85f51abe02b40d388871856209c57886e704a60de2200cd1b02f61ef44cc8bc30af6265c581891711de00cc4738cad06463e3476288e303fa11d458643f7801a29242b08c750c5e00f40438c37002e0054009891711de00cc3de89991786301446f89eb0af6363460b87d90fba0af42848cad109a220c6af84711ac10d560068a49007a021c63a862f186e005c00a8013122e23bc019841506aa27e43de89991786301446f83f7003e158430881151b1a30244c787d90af60f1c1f08f0d0a1230b4656841d083e052442a8fad0a5a10021fbcc750c5e0d544fc800d007a021c00a80170026010c5b78be118de3f4c50c89fb127619546a04355802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e5454e8449153e1ccc0fd86110c0e2aa44e28aa083f716fc3ca8a9d17ea298c6248aa10b56112454f8561175a252c496857b090e3fdc6ab8953107a2524602896510522a946008a9b03aa156439986d30f9e1f245f49049101229dc26e8aa907d20944187927509520454776865904e232a40fd83e104512eb63ca8449153e30046248aa1153a2fd453185ab153607542ac873313aa282c2df868f0d2a1f2432c880915522eb4499892d107a26bc6c6811507c249e25d6c79508922a7c6248aa118022a6c5fa8a6303aa2a742d586950a9a156439985611aae15ec2438bac989315643998bb698172c7c3d68cb6980315643998c01086a2fd453185590e661e542248aa51476282c5508c0b070a0e3c6768d5714ee0134494825116ce2c0c1be8b1f01fe16fc648885f09521c2a605ce210ab12fd62ac926b14ee2a943998795153a112454f85610aea33b45b44b4b8946490c2af8c730dfa01c461847958ab21e545a585cb1376128c39990491237138426e85391236157a5a5c7950ab2171c2c24795951215640068a9f16962024408880f15521e5454d4b4b9cee15623cacaa10c1624fc30045978d9202222accb4b153615643ca8aa317ea20242cb8bdd15112fd63ca8be70ab12d2e2ac923f0f292cbe4e1909e88ab203c22a45598ab22cbc5524559954a2a8c53b8795102209fc53185cb18be2a2466c8d8904a215623cac79515522d2c2df881118be1f4466f4b4b88922a7c54e8795155218445528aa31696315c89b89b11b2a16fc5f48c7c96972a6c2cb8a888f2b11245528809002e1e54597908b17e92cbe54d878315461d4c72e8a768f2b2a845518c0b15122e7c6ab892f164236245f98a768d5f173c3e746a78f5a1c041be46538d6a371a2cbc341154a1b4c5548c5707be2bf44a8925b135e26c44da8a7710f6232c4b28d95107a165c550926b1fae0f7c1a089d51476282c5318e191f6e33b420f8b11178a3b045784597901e369c5f3865283bb086c7468fce802f202c00f8017101619a40ee909d0ffe02445a58e1283bb202c0ee8aa50cd20d543ca880483bb19a462791a71c5506366768cb2802f3bc455380171016063431e8f750b2d0636405909d003e19943578a631de22a9c00b8a890b72003454f8a9d0ac21a9c2d680d91a36181459787f10d5607140ee818c8d5f3b9c21946a79de22a9c00b8a890f7626640068a9f153a158455186b71cc9005e40586650ffe1e042dc800d153e300c4ab86a71546312400b84091fe21d4c54e82d10fe20d9406585610c0a346c4d585ad0a9a1abc5314ef19de219946cd4ef19016080c4ef801f0f293bb632b81309dd30ce41b54b0b8ac22baa34fcd95107a2bbc7f190988a1316fc5f4804d1d6234b439684b719221a7c47e43e995462aa42b08aa10c1615ec24389eb0682275451d8a0b0fba1f6415e817b0ea2142402f83e90de6241c21a86cb0d92124c68180a9001248347998b0a9dcf199c0848be49dbf035c68d4ed38ed20f6c1118fd89d870ca4069834c9d1b1eac3d78e8c914f229c12d4ec19dbe1b7436d821b09153ade1878cc302ee1f0c42a89ef15dd3a962d9885a9d331d2c3a687870f0a3d72742c4930b013a06362874896af0cac413890510b23d2c5ab45dd9dda039217cce2d0bba1f62133c2f924ca099a73fc80910012096412857c96170094585426d80ba09b2738c6b5250d2f1635a8bc48cc300943304b4f83062d3a72ec6b524c52e1630d8b8487eb06f41fa478d867242c20b0c6bd0f1903ae07c92d0811303ac04440f982c20222072c0e50111038e07180888183030404440bf817e0222054c0a90111006e00d80f882d7006c0b5416f803605ba00cc01902d5043600c810c83972afc54e87830395395e53e861114f5392e25985c10b3938ce06c85109373181c4dc4e3195062acc7688aa49c472ab42b08aaa889b2a3c5668aad089a2c2270dcad5156e07545394e17935e20a468641db882e076a089c8d7105209d4089837c9c2b438c55f433d848e1c9219dc33b0679380e1c19054899f16e42674def8b52346a6f3c7af0b5215f26f2c5710db5063e290846508c6063c6efc2cd00e50236201808d0fdd376e84485210fdd375e07890890706426c7ac8ddc9ba70c8c35a8e84961717c42f6817308e22c2a6e5c3cf1755371e19182211d9d352e1ef83231a9536e63968c2919ae041e08390ac96872d0c1a447119b721c4408385a099771cb465d8b8e9b87272c17f41c383864b2a5adc8ff120e22cc42a8b0d00be2d6c32c85691e4136f6078902691b71ecc46d8db89b77173c1c98dbe99af335c5c74db98d9a1b3c044440d80de37a48f2436383220b3c1b1840c9b5f0f0c17a82a89b53423c6ee8775206936865b48a749b232a2c1918d9085f30be41334d9f821216726c8cb6914f1360e33287fe92a32bf41ef8951135d19be33785f09adf439c53f4d6d8ea62b3a5fac59717ea30da6b5c01d003616fc257859b0b420704950425f84be2e226b2c809134935863638d5b896e335c7364d57953e2a745318ff7151134fe274908c88ab171c22a87cc986f1fbc6ed8c369a47105c5244d219592158455f4d1194fa158453d4d07951e158454640c981920222329c653153933e635b8a9299d310b4233447588ea1fb266bc5bf0e5a12dc79a8549127532ee2df8eb10e5a) (q (ReplayFast.packedGroup 6 0x26fc1d6829d1cea324a035c6e904c20f1c3c18ac915a229bc718860703aa16ac03546e98f062afa09fc5cf0316039409f405584420c3c1e480548d4f2ab43058ab68c830e2c2e786411b7918ce39991090e5a16ec39c87830f0e2b5c541800d0ba22b245a38edd135e26c44da887b1b2a20f48ed903d14b2087c319869f8b7e4432319ca83144627b4559830f15de330c79f81d307c61baa2ddc78315bd165e2dd88fd0b42199c6a445859e3628c20b4ca8b064605a455a86cb0d92162c2c88a25019602fc2c28eb90f661d440108521038a01cc55b82c707862b9a2c2c169156a1b24365859101ca02fc2c58605144a2a2c3d982110dd21f3c1ca82391bba2adc20989d31b5e03d20b4c7b70b2e2a2c19186c715661b2c36486b30946162c2c88a250196039405e8a650b0a091c1288a7902d2084411c834d1c7e221455789991df505a639b81690dfa14846ef4597897a3bca2c2ca6517ea12a43848b2b133e1efc2d78be1155d1416282823d183216441b3849d067114161b4850506d9153e25187330b96138426e8539169514ce19d91f08a0b1ecc5c1833888bf3774204845e897b1b2c2cb445f8c8e37740e2823d08be0dac3d98339093a1bea22fcddd047a191c0e2858908bd0c266d483350612377431987e5047a279c1b5845f8df644bc2cb4309866a33940e2877301e644ac38b87b484fb195c304854f0d15091661485c1021214542cd4179801a2a3c0bc8a9914ea1a7c54b827d152a296412243058ffe2004217881a848b09445308a8b146e27445038305151a16b43df899f132e2cac5818cb70e1623243d686bf0d4e0de407e8415083a241484e82451522181c6a0430584a21eec4cf899713ae2cac58187ad0e162c541be417994ea1a7c54b827d152a29843dd8a2915162a5c6548a97133e2cac4cb8b0308be03fc07e80fb1516268c41e89991786094451b89d1140e12f40bc83790f5a0cb43848cb7095214cc2ce85a7060a16cc5464305861218444f58ee102220c1225ec4151bed117e545825106fe0df420a87ad1952117c65b427d95161a7c54b8a2918fa09f454c87bb134620f44cc8c05097a2a248aa91831742045407d8be1151912f65458a610d3e2a5c514827d153229d463e87bb1952267c6ca84bd01f6161225eca61190a29d42828807164e105400984bd18461672282c7810a0916165458a97153232a464289a3107a267c6ca899912de301451b89d1140e1ff41bd837f02f20c243d68247049a16140098199164e34fc3aa8e388b0b1e4425e87250d8e2a4c76e8c9b152218442c28a8c995319543328a910c1635023fec41515322a2c1878d69100e2004332881c8a0b0c3c6b3427d8faa28a42ec869f152e29845458a75146e2744503830f0ffa2a4490b81d5215e1f0420f841d082e267c4d089a31b2a20fc41e8cc904fa14140bd860d03a219546d58a8d1a0e346a282c8e71e7e1414577427d857a0ae467f87811e2609f23fec80b213a199463187fd05fb0bf45f24c7d8d3e2d8c54b4c238b7242bc5484a29801a2a3a34fc39518460e547108a95072a29845458a750b7e2a4c12889d1140e1f34187800d0ba220245478a9115323b745148765136226d410f92270d3d31ce5968b1e9893452c72b87550d7a452c688926897eb41bc67391608ff31e2c3fc4bdf82d60cea50ace9b01e90bf617e914c8ba317443328a1495db1d945764bad90021ffc217866892c325848c64b938faa38545ae4a4d98aa301436d87d9090e29325b8c8ff014d2c5607d8b9294c7206c70586710025277e1c38dbc92eb12bc4ba49d5a0ce1f724c8c5b70b35206e33b8990901f185c58a475b8646304c74e45c99112357a1dac0d910490c7619683b4820f16842cd8109020e0c722e3c7630eb6331a0dcc5c7037200622e3d17b037205aa2c2c5b1097a166a0f1c1e319d115e60588f608ab31ee46038d7288ab17242ca42dd864630fa0fdc3df022907b64cc8c051db9044e36b857881eb07ec39680f5022607ec098c5bf1d6212dc40d8c91009a0e3c6df40f5822607ec54d81ed155203d43638cd681eb298c07a8a9d026207ec62b8e330a122a220f6c1fb033b202475841139b7207ea07ac1fb01ea1b1c39385cb10b503d60fd85590e5e03d42e38b7081eb044c22a85851552460c5448aa3101e298c54d813103f627545058aa1033a26bc4d989b5119620fc41e81ed1c320b7467680f5083e2c441118f3f20da38ba2acc80f08aa044c0fd839513ed044e0fd8bad03f615640fd81130e4e277c4078455009a1c9c2e584a309ba138425a8b4a93bf171c5ef411383f61564551845514ee3364676880f14c611545448aa90eca04c40fd89d51476282c3ec8b43135e0f941f3887b11961b8c36e834d0d6603340899033048e32b42808df10f024072407c1fb1b7629dc22a8a8902623cec54d85851552352c300893f154516165fa81fa88ab07ec629858508aa277a2c2c9df0b8e203c1c2838920922aa42c28a77153604c462b913713623654577854d1a5a07ea600c41f039211124efc80f209201940fd480f93ee07ea098c131101e07ec4ef8131954204c454e81fb001a2a7c3058aa917eb20243ca4bad902e1e562e58d1c8ab30e3c4fb43e9809a0192098c3e90c0e04c21f4c1fb15421cb42e88d811552184454f8229896e197c2cd41fb8ab2) (ReplayFast.packedGroup 6 0x25fc43d8d8923e2293a1b7c07900ee01d4029804f0ea2171c36387270de908a61148a5706de0da41b58385078e28fc64088f71b2a335a1b7c22914ae032c1b78a2f1616169c1ba83851b390dd666b8987107a25fc4148715013a026404d8a3f022e47a41ba8276961708a452b8b0b19af00ac7c44b0b86de28bc0658099013625fc38a811e86df08a4119cc5314ad08a61198a5b0452027404f8755171908ce11980cb0452014403c805300ee013c03a809d0132026c66b8cc70d6e1ee44cf89a113463054617883d04ee047c51780f1148633641b28383147e47a41b78b0b16f133661e38403190228fa66bc6c70196026404d87bd134230bc08f8a2f01da0714664c7290de908ce114823314b640ac1b58a3f078e25e46404233845233243de42298f6e014403c805300ee013c03a809d0132026c66b80cb19b2296c1198cc70d6e1eec4cc899f1342268c60a8c2f107a09dc1148a2f0eee3c9408b42298b4e027404d80f1148616a45258229148e1584471832b06de28ec2228fc7147d08ce36389250e5203b4119828e99b3335c06585a719b203c452185a9149608a45238ce98c22366266fc7290ef31b1c3bc4cd98f6e026404d8a2f0eee2e543dd80fb134230bc08b4cd799ae296c1b583c7080628fc6218c8099af1eec664c999180a0dac1e380048ef3027404f8ca90f7608444cf86f51b2a1de25c1cb830f7532a63dd8ba51d99311e6428c5097c70e045f1476f8ede185c30a88508edf1f743ec83e30ede214257ac0731c7e311a36aca2713e22bd22a2c8010ffe10ac33442bb857642d436a41c38a8a070a645cb1f04a248b2642cc051e811b5636a8fa488e711cc764465180e201b43284c7d914240146864c498b5234ac4cc8bc31dd630448b490169847125c8378590983308e477a4bff9d5e0dac0658bd30b050d161a28de697eb154c32b868a97b703ec60f4bd7965634025c9cdab172a070408647e387ce18843f149818b6643347aa8591144a01340448073095e26025c6c7b917072e343d44b618c0a2f6a57bc45f1ded26e632c89b886631aec198898885d3154c3c28af6801f268c41e8c45060e003c20c878705360ba25a5c6b710a2213445c882708e20d4c3a68787053d2c8e418884d1112209c2388d5e81cb03942c84b1598a61422529c40b04c128c65568c491591271639989c487730ee476e4a299cf60ce24c0c51909b10ee61dc89ae8a0b03c428249019ba6258a0ddc1bb003123f65668aad14fa1d9401748639ade2b42424c73309462ffc09c8f4e88a7205c1c2840308c611ac0da845303d51f4e6dc83948e130f1c73c46e99202124a1f4c7b30d9e1b34044886280d72ffc5c78bf1025900ae015878100d606be27a8f3480d706bc2e8802b00d601341ddc4b70b7e010c79a435f8eaa09ea0d7cdb9005700ac03585bb10122fe2015c5d1001a01ac3c087d50e121e0c0158cb1102232e407a8a591bc221244d788cb035e29bc74e8b8b157d06be3c1806b005620443e9402b80561d542e8800d0e1201ac1af81af07261abc6908f471cc249a21afc06b0aea29620d7ca830f0a1e1c5118a53035e17445a3800d0e121e041ef8c970a4626bc4d489b5082a232c45d883d0dd6074c0e688591506288c52989ed001a2b241918d050d42084c4038d3f1d1619542f6402b86be06bc00687830eaa17445a3870914de0eec541802b14b21ba459183e88dd317445a3800d0e1229bc0158a59136a20f465083e9a3462a921ddc78307750d7e3c1835f0777284403587cb14de003456485d107d22d1a1afc1af0f06288c52989ed001a2b243aa87850f0e17445a3870900d62a0c187835f0aea29641ef8c9712a2148c1918bd7135226d4817841f16862a9445d883d21d21b2442c8213043a111c0548e8b03a623f21afc783150606bc2e88b47001a1c2453783bb06be00ac52c435f835e1d542e8800d0e120d7c13d80f4877701ac5e0435f8f020c1459381af0f0629bc18787550ba22d1c006806b0f8a0eec403859b0b3e1054241810d1b6e1b44479835f180a22521ddc1af0ba22d1c0ea8783144627b43c3800d0e12195437489b3136a20fc41e8e2f088e330c7f183ba8dd31d543c185d1001a1c245c986e90fbd1c265a3860b0f062b22374c67710361e0418287fb0f6632c40d788090b762c9c00683c707be0efc15182a714b23ec43848b6087d3182c37483e914b22a2c0ea898113af20d44a449818d1e16fc25b86550b350fa63058b5d135e26cc4da892d107e20f47fb898107d22aaa374c5a70b560fa403587810dd22e3c25b812d09ea166a1f4c10f0ba21e044eb8a591b5613d41f449d780d62ffc3c1810f0f022d744d989b5107e20f41ca89811566274e27a8daa93031e041ef81d5217a111c20a879b100e1954348435f866a2ffc2da87b506be1c2247ec84f1a7e22240ac85f48ffb1af467547178ac23932384c5b5097a1644377836a8c671b34367808880d71ccc39686330f0239fc6cd881b085606bc404830501ea40bc0358da71a6629643c18e9b150506be3c18ab280d71cb431987811cfe366c40d842b05ae202418280f5082a19542e8800d0e7216fc3e68395081601ac84d875119161fc4302878313da294c5118ac915a229bc541878503aa0c3c6db898111e623c42aa88bd11be1c243918af102aa03fc0d747098656))) (q (ReplayFast.packedGroup 6 0x2d8c1be40f9835e289c3dd8ba501f200e401a8d0c81f307b40d78a27140606d44ff83fb143603e4515809f006e190c5d08a0714160fe48294117835e045a07cc275035e289c50180f9140e2d8c32140f9835e289c07c8b63013e06bc513803b144600e401b837d064247c43da8a1f0d9a1b3c0448cf3166903e604f85d9035e289c0da89ff07f6286c01d8a23007200dc302863b1c7e08dc263837f06fa2e8420a832114163df489587b5185a1b3436780f91f61131e41a88d4836b00ec0838a22813f06bc513809f140606d450d87bb007200d401b899f132e30545818d0d06fe283c20a8fc0836b00ec51184b71426131c50381b5013e003450b8561035e289c2d4858d143e1b1c394871d046a2464641458d942606bc51385a9013e280c2638a07036a003450b8561007200d401b87b91332265c5bd8bc3160608442bd857d06fa1b64065832b1416271c8d98a2a898f190c0f6c1af16c6289a04fca13035e289c01d8a23007200d401b81ed140e100450d85a9020e027c4ff440180761a6c51141ed8076288c0f6869b143507b601d8a230802121c6c58a1f035e289c08389ff001a285c50983fb141e023451581ed1a550236406808c880300ec51184b70e62131c50981b5001a285c2b084010af5041e39884b70b82041a263c1af0076288c2d381070eed1006494892f16062c842008ccf143d100601d8a23007200dc36391a31a6a282a0dac00d142e00ec51186050c0e184450d8a2b0cca202c84e87ed0bfe318c8f580130a3606d435641af8076288c0d78eb084eb003450b41af901216fc01d8a2304ea280c39784b7020e16845a98d6b021642a40d742758076288c13a8a0f02631cb479d813084eb09d450f8a2b0eca174450d8039006a003450b8e1715d109d601d8d611445027e1918cdc80771af401d88af12d61c64321403b813e00ec4c78a07115e25ac501809f0e3222b401c8035006e0df413a832b042203d470e8d0d141d0fee01a80370b5e075462587bc85d70fb419a8ae305d6206a0f0c66703c10e5e6868c1518c10dbe2d98ef2807700ec04fc09f144d08e64cc8c051c01045e3dd8a268077045c50f86b5007200ec00688090ba2285c5158a1b1dba26bc4b2802b0e0d045e08b8a03007200d401b8811141e34344548b6716063ef445741178e6a1f2c4ff8a09145600d401b800d176e204450b8a1b141e182c0ea8a11140e325c4d7892d0e2a3fdc08b811d1e0e284a119cef5047237720cec42b08a1039636586c901c9027e01d858c813b1ca436384b7171e135c29e893a81370cb494240999b422a5203cc863152101de2de8d7080eb2a745548115153d01ae56f8e1523d9014e3118e4e80a3013c0118f630091013e028804f14ae0674519805307120e4c51b8a2f00d6296c5288449148e0dbc5258815131d01ae0ce8a33009e295c0298389146e0c8c1c98a2f00d628fc1ef823311ea23cc4658c05069632540658a431ac63722035c19d1466013c5f98a5680a70674519804f17e2295a028c19d1466013c52b872f16f21744525805114b620246d38cfd145e28dc5c5836e80a3014451f804f14ae17445258b790c16014c0278a57033a28cc1c48a370b4608ca029cb79009e295c2e88a4b0c160674519872f00d6013c52b85d114960674519809d013e1e043aa87a5130a20fc8fa85a71b7d01460278a571022013c52b819d14661cbc67e8a370ba2292c5bc8be706de1002027c05100a601d403b8079009e026466387bb133e365404e809f098d026603a807700a201e40278053072e067451986c707f6059c51b8099013639ac5218245145e16b43de80d918991de63c08f12848b12dc12243fb8ea2027404f8b82872f0fec1cb47278f0626aa34bc5b309462892346c45f0b26129424e8eaf1dd1171e40584750ce912263a989aa87f71eec4cf8d950f063e221f7c73704760d943d98c5b06710ed61f787ee86eb202c1fd422981e2330411b90aa833b08a452b87bb133e30540ce436f8132026c52185610c0e16ac1da422999ae08a44bf423387be3202114c829033b01d403b805100f2013c029819d072e027404c889a833b08a451b8375045228dc0ce87b31ab60dba114c4890466067419a8a3b013a026c11485c7147d165e24e8af6845308a452d809d013e100c40687ef0ea22e0a244c4890b2e296c346880d147d1a360ce8335147612242cb8a5b1012295c04e809b0b8f105c62184448b2f122404e809f0b8e00ac3aa87a50b2e204451f45c78452295a244c48914ae171c1148a5a8b8f122452b8a2f033a0ce42e3819d06721ecc3468c268b8f295c51785a70b8e43043bb468d907e30bc04c809b013e047407d84bb0b4239542d291eb0caa181434b868d149512260ce87b3013a027c0158779147e12243d18597833a0cd451d8417145e0ce44c3883d1b6e292c25d859689131d443a98755149e296c39384888ef31cb45fd45c78b5e16b4525863d148506762e38a57033a084465445c780a2014c03a807700f2013c2e38cc7033a084404e809f1d9a20a44bf802b0ea61e8a2e3c19d096e1ca4363826b19be295c736872105f63a5a114c09d013e1d545c1419d845228dc0ce837594ae0dd4394836e86eb1de41b7c07900ee01d4029804f00a2331c7c08c651b1106761b7819d14b50dbe1148a3706de027404f802b0f4a) (q (ReplayFast.packedGroup 6 0x194601a8e688c8700d472f463b809e2302311c04f24e517fe01a804f19e1175601a90d88b47013c01a92208b33013c481458d809e474a1d7c04f075d15ce02780351e95157601a804f1ccd145e01a90328a2b013c01a8860829f00d4027814e8a1f013c47344d7806a013c72c44c7806a3a2a258c035009e1b92131c03504c5129e02780351fc1125601a804f10ad11ae01a804f1101119601a8e8e876f00d41db4463806a013c770445d806a3cfa22bc0351059002e01a800a889f00d44154401806a24121fdc04f006a39ca1c1c035009e39d21bfc035104d0db601a8b0c86b300d40278af0862b00d4027885885df013c01a8854858700d4027883284eb00d4027884e810300d4027808084cb013c418420b809e214202fc04f00bd07b6027884c835f013c58941a1809e32b20cbc035103d05be01a804f10bd051601a804f192505060278b28826708441a641279c7e4002046c32b154d000e04684b700760034332881b0cf240543c9851509ea000c04681270cf200ec5ca8c8f0f69049e046881b00761e4c27a804d096e06b433c851508564054332800d0f661b3480580030b660fa40448c9108ba115c3898dc306d5000e88487b70eee14dc00187bf0416266460287d9159a2b6c196809e811b2be46d584b7007602343948f130d8e049c1c083ef14820d647df41278f261e4436387290e420034026871d14523a5c10086f92486128488f891d24024224941408d801a2be401d87b71b561ddc04681ef0d9e097c0018091801a100c4068a528007013c01a87bf134230bc001899911be301462a87b70a6e145c884820b0fb22b345438adb21e6413c5398ccb024e15840da821f005a338c06b8b22811b003457c803b0f6e36ac3bb84b70b4a02945f78091011a14dc8848b4f0416328c093cacd15b603e6195809f8ac23572048c4b70b4a027c03a810b011e024401d800d15f21edc6d5877704ca1c743df87251e0226643c08d7d180a25bc27184f70a26422429b91090ba9027e01d84b70b4a104474a8c8f2152027c3c68807089e1ffa04fc4b7070217f40098fc51872318a04ec189081901d636686cf0215010e1c083ee8077003401d804307fe204c0d781e70b82436c01f838301f2027a021c03b03ce15745bb403b8b82436c01f81a1001a00ec1e383ff07da13ec03a86d30942027401a85370f7635d44cc8acd13ea2b0c56a8aa915be06d42b085a90656112c4718c1100861b040558e5e80eb0f1c3dd8999180a01d419583c70a6e1eec6ba8999159a2b0c2b081ec80871eec4cc8997180a2c0c3ee837d150e094456f403b870600ec02184af0265010e1c1803b06da010c2e085a10246049c099c33906c9049e24a84d90a1e077c1b2403b808601c40d090db0b8200fc1c18127048209142508133095e1b24242850f09b21eec4cc899f132e30145958b03224205041b385a123460c8407d85731aa20df433685a904a200ea0a0c1230b4104ce19c8274824f0cdc10387b482431eac6708d108087003409085c121b60e0c0a28677103619e40a081e500e6157c02184af0b320ce4151816d024e04cc07184e1209a129a093c33906da08c406440438b82168409380428283206c21586770b82436c01f838308c20c542af807301da05041b6859909ae05bc826849906fd05be8438240828b170486d803f0706166c33884110b3e12cc9158013209a10ac253855f09c2049c2308315140a201a090c00d007e0e0c3db814503ca01cc0cb81e500e600fc1c187b70cee206c18a842b08c61fdc3dd855f132e2c0c09084b7095e130c39d833902dd048618a838303ca17043db81210b420b0c11e80fb024e06e417f84d915fe091c243837d065644620cbc5c112ae0bbc25b84c30e7605be927904a82430db409085a0828b17041c1816f096613340a28147021203b40098073062a10ac230416f801a068486d85c1007e166c32483830f6e206c33c842b08ca11843fb83151bfa01cc0768197216e1cec701921902de0dfe071922b02810bbe2e089570b3a04841b341a1801a00fc86d84030706203413087ef03ca0682176c24d04b22a0a13ac0e306cd07b660288e30fba413a0d7c819035d07863088d4e8237046c87b41af880600fc1c181e7035d06d62b086071bdd045e19c85cd022d06be3f781a188d60b34177411b8672045e0788d8681f31944177409f83ce0e0c35581e10d62198c2ae801307fe0bb2020c8130cca1aaa01dc32b001a344401d81a1150500ee364872909621c7201ac03b006a28ac2008a1b022e26646028ae904e900ee01a8755145500e674a8c8f06d500d601a809f0076288c01bc6c70e523a9201ac09f01f2283c50f811b1436206431e845b141600d450383250ea606bc513809f007200dc1be88d50e3231544d18e250f7e121c8fc4035806a280c04f811b143618f407c8a0f0076288c02087f4806b03e4507811b1436206404f863d08b6282c50f86b7006a42245034035835e289c50f809f007200d419282211f162dec45585a71a75046e0d78a270236281c32188d90e3230544d18f8b140606d477d89fe823706bc5138035006e07b44ff85af07f60dfc0658c5d02350dfe07c8a0f007200dc1be837f06420cac20a8c792056282c81b838113950fee0d78a270b5e2c020f6c0f9141e100c04f81af144e00e401b90f70642) (ReplayFast.packedGroup 6 0x2a7a090c52b1fbd035e1378acd01ae2b1c0908a7d070a2ab42e88ac500563f94547814301ea1d4c18787a1130e20f44bf8965222a105c5648db718a629a21c9c41514050e160908a7d01ae2b1c1378acd070a2a3c4048d8912aa2d9c1c991151592402c40d8984872709bc56688090ba2035c1c983c707831fbc6f482608727035c563812104de2b341c28a8f14fa36244af88d10726278c07a43858ba2180c229809084df035c56387650ba22b140908a7d00561adc1378aad19fe25f46028a4d112909be1e08a8f0056035c56387650ba21f54562812114fa278488685a7070a2ae429b88950a2a26bc4d889b310f61c546ca883f0bae40f46b38a6904de437a1c2c3c1151e44343db8dc085d70e1440882ea878300ac06b8ac70eca17443ea8ac5024229f41a08d8911fa25545908811169a26c45aa8917000a22545ae829308520f1c2e58e5b0c0a487c1e044dd8cc62bba1c9c7b71009048650483930242174429b444d908a0c521c9cbe707262f7454743938242181452885b520863724566848701960e4c56480d7158e1d9452e8b21102226c457e8aac872736fc1c78aad1b46232c4d791968243137455c812117cd09ce1c986ae8243137455c812114a22b32090c53909ba2ae40908aad071e09ca090c4dd15721f1454780d7127e2b2409089b5107a26cc41f89b112e626bc4658dbb14d22b1c3b287d513c210d41ef81d51c32111c183830d0056113435b8d8516a20c8c5c8841f04360a7c588845d117238bc2968080927f035c56387650f8a2a3c26e8ab90f6e27842e88811158a2ab41ef8b09135e26c44da887b119625946ca883d1fae309452e878b043637045168a691b463edc70c80d50916107c5e2835884e71edc6e08272923716d48218a250c9d1f1626e8bdd1571137626e926b14d1137650c84dd0b5614e62e88ac489bb13745048acc89bb036426e857d0f5e2fc41c7928d07be2ab226ec92d135e048606b8c9b158d035e74880d710222ab206bc7b70ba224fc54787331a06284c02680d71b82128c48d40d79d22284c53e830f127e2a3c681804d0e6617444048e210f8a035c24384e109ba1df429c92430d661b1c37e8ac90056084431a40d793c23a444048acd0ba22b1449f8a8f1a0629a45098a7d0a6e2ae42d58e21143e1f14187804d03aa1ccc2bd858318fe324406b8ac9095204844b1896912d6301441f883d14361f7250fc30f03aa24cc5e1883d129239e47f18a1b980249d434a83e108b91df695886f309c232343be4a13943224fe2e88e9110120d0449f8a69159a170c5d98991086a36e451849918b862ecc424493f8ba22b147488809159a0c8c8288ab9232e26bc465893f1b4523c639a8bf6902b36dc40a88f0900b4a2c56541df83be0cea228c335200d07ae40681eb202a318c722925d100507ae40687f10fde003456e81eb085210ac553808d08a22b4c4028e4510a6284c6f4899104c1284e3c186bd001a2b2c302875113e207140b8864715821584445888d12e624e471692b9028a0a6c14b86590e25201640687ef0fe229c450981eb085a10ac72288531009284e0f5845115a610a40468add0d7a00345658605038a191c0c98ac10ac23e6c89f8f91152d201669c85a488a310a40468add0856003456590530cd22b042b08a3d0952384a0f5d09d101a07ac54b88011006273c40d82f122c507ae569880d031e003456586050a4207ac56c81c50c8e2b042b08add0d7a0c8c5b48a1283d72b743c186bd0ea21b4c6f4877b059a114440281eb071a2a145f68d36900b273c7538804942f00348d583bd07ea2f7a509cf9b150a0e3453841d19e423ccc0e84a0f85360a5c3894a0b80be241a503c30f152a29649498d668a0b173c1c58504940b24440d04a038f0239fa4ffcc73222927163a98ab08633172c69981170631114e40b8e5b08a5153e52889c50a9e212402649ef901239da4c2cb2f16bd259e2d9859a92770b6c31d42338e6e08ca48ec7371e9208ce34b81c50465120e2d9848312ea0a146e84919835e07b4485837f095603f47c246778cee382a486c07116d5114e229890d059a3772482c33721e9240e1c390ce91ef22a475748e78112163a460c40316792126424854e8503128c290851905023bd2457c0f3097a3acc039436386c61bea454c6451f65226e5cd87ef0c8a2f22440c1c1191d218e5678a6d143a3422430c5c51fb5217e0e685fe90b330245404857951e416454f48558d921b2c0714851843a0f94638484f845a2f8a426c5cd0b2911b623680888f171e2c9374835811a26223b1c7630ec20682419c5f70be6131c30681ec9063074c0e6923b034120b66e988d490570dfc18a4197963e065a1b0c3dd06c1209e1b68b70903f259c55f481596ce2c0c60547f986da06823b7c2ef0341026e0f680cd06fd00d601a809a809f013c3b746d5809e1b5215dc04f05751fd60278c7c8f9700d40278c488f87013c01a8b4a8f4b00d402787f88f4700d40278b5a8f1b00d40278b568e47013c01a8e988e27013c01a8d3e8e0f013c01a8ec08dcb013c01a8eb684db013c13646d9809e1c8a358c04f13dd122e027803509150d3e0278035069d198601a804f0cc11ab601a8c328d5700d402790168c4f013c01a8626807b00d4027803c8cdb013c8b74667806a013c76b4663806a1f0a315c04f0c55)))) (q (q (ReplayFast.packedGroup 6 0x145c1b6826504321b72264c0c50c361a2c10e838b1f86170c09687650f3a0d0e7a38a2d15622b5c4d68a8080d7087434f80f5018a003406b85610c36275c3458bf50aaa01ac4d789b1135224b44b988bb181a15ec2f685f11e42055c0aa82950eca00ac2b0861b135222ec2f88157135e24b42bd8f21181a0d0c35586bb09ad0d0e2b0861b135222ec4d7892d181a0f5c0a2903a852b11c4249864311fe241c177805f0f0e0a543b68e8080d703142aa854d01ea0874096800d01ae186c2b687d51c0e01ac3ec8f71226e3dbc4ec8797035e284419585bf0e6615cc0268a7909be12a464541db94be076c53c421d825a08741a184c90b863f0c5d988f115151326062821d025a2a544e883430da6003406b85610c3629842d58b5d0d7a030c5d489a91312139c275832d065e190a10ec34313c608741a1800d01ae1584062861b1c4213241ca826b06461c1c4d78c9716721f644ec8a651f361a743b582ba8e0f0c8c00680d70ac2249a264cdeb06463c9c6c8421d868604b400680d70ac2031430d89ed09920c8c5598c9707be180482889af136226d45a180db14de22346ca883d0422170c3598bb315061bac291830f043a073420e845d0e661bd40158bb88993278c1a1c0c5001a035c0968a130f8a204426485610c3628644f68ab306463b743b2834312a218048288a1b135e26cc5a18a830196036c0698a6f0d761ae443d88d7107e088c6928707100a071c4c78eba9433031400680d7025a284c3e288111432132250dc00d01ae1584062861b0eca33aa264c5610c362b5c4f490bb156213243009051135e26a44da80d311ae223445d883d0d7e1b04200837f10e6221c4c785f11436019c20f90bc9437040c4108158931f21cc32b865906b2040c7dc47c5931e1f14509800d01ae158450c90bb16d22a0250cc00d01ae1584062861b0d6a1d9493447c5942604b400680d70ac2031430d8ad706461d943e24a13825a003406b80c5152a27444e08a93140f158430d8edd0eca30146758959065e12343c189de940722842f68471130b282c24948f1940e29d2096c12d0a233ac42df84b70b361fdc27a412d825a0eee026872d077504b62b68c530e5a3cec083812c8533158430d8115168226bc4d489b3125a22ec41f8c0d0afa15ec2f685f117ea41e405684710336124c32188ff11060bbc0ac8787053236121a1c3df221e2acc1dc87650d6a0d0c67543b995620ee455944c995d21f743b2910e82b302b40b9815887ff0fbc6c584a107fd03164788a91099215b4006898b0a2203146f58aaf16621802288c00d01ae158447880790eaa132436388f1130a00342b6898b11e22a442648b3113c6144455748f18992340c478804d18fe23c4264873319721c56557802b0eaa1c52478c8f10993284c2b684c90e5a112406b8561159e2b444c5869f1405284e2b684c90e5a112406b8561159e2b4435a873914fe1d946e38a9089932b3c3b2856d0992112456880d713161ad42b08a03197220445488dc715e629fa501c6b50eca279455787d912b233ac4d789b1091a123c196832f006a21ec4b28d9506da24845e288990aae2bbc3d4830d13291326567856d001a262c3b28eb110222f043ec8aaf005626c46ca8cff14fe041c1c48b310991278e4088e90930f0f1c021490189d6139c14b87f891871d4c6c48f8f12aa159c2b48b67169a31ac7b38161130d20b69338ab2904f1ad45f546df8a2e1b7a412c6b5120232da384c8c306210bce191882d163d090e1218a030ba200347488bc10b7e204417984a310b62b9448d859101ca0a0425e839485e7090c7488811156e16fc2e882f3145a28445398e1b104a2a62179c2430e12340c00680d715861584179928915bd1c261218e9110222adc543830f05e62b7c1288ac30ba2003429b8a03178216fc56a8a731c3601341ca85ab13c6324425484b30e121954347894b12ca3402384c243127e0cd41798adf1d22204455b85d115aa08d476c810b1a02004c4b58e89107a1c2211ac3350d9608d48838e35100d142665e8c351741090e2df850914e62b6c1798adf1406174456a800d01ae27d43e487cf005644244088ab71c36090c1c48a99104a0c8c2b685d70ace15a42b6832315b6442435a89f513be31544b78d3b199638b45aa81f3104d277e4b1897d18d623245e2898788023ce22ebc6b511c6222c51e888f1faa258c4be8973244e11bc44888c9178a18e41c2424385e6280c3e488110485142650185d724d61f243e7802b10220e2c94f42f38a12314c758881124d6261c4ef420985e60822284c5091d6220442e88e1b14e62adc5018a9900ca2094096c12d1975019625b85d1213e432c03287f70bfa0132501c73322121cb456f8adb0e722a1c88a896318aa362454c869f1ce1278e55b80f51836105c62c49df80564a7a4c3c6c7130b0e4465d482584d6174456a800d01ae14dc56185ab0ac228e406c8ff70cae19644128933009220f4420927505dd12e600e84b921a525a65708add0d7a1e0c6c2493f8d92468a48bc33718d923f693a845c85f31d544b889af05f1229e1b68898900b034c06d87f88f8b398467547b788ae229a38aca7f24fe4482301c00b20fd14e63138c508a5b012c1c38c9d13bd14ae85c87ba88a7086c41343858f0638b495c8ea10f421e8c05342b787c20adc6a2426f882e) (q (ReplayFast.packedGroup 6 0x3abc6524001800e00044c2431184b210741bc4303934620f44cb8b03083e019c22042f98f321e940cfc43f033e111a16fc92b03d9008e011802704f101062de81e700810a6624c8338852b215486a428986462664442834b134620f44cb8b03036e331470c81ed01563cb213dc687088e05fc3564253957e01ac56f8809043a2b5c6998da7150600ac5598fe51529087610e8abf00d62b7c11ec8091d210876559823d14de27bc2e88ad1001a2b2456f860b043908f62e88505132108762e8800d15be01ac55f821d0b4e1ccc3e78f2f09463bcc42d8a25121a193c36584bd25520a0411ac23f1de908762e88ad103aa01ac55f89d70d1e1a5432a854d0e6616d45af89751de6216c36580bc83730c8c7dc416980ba09f475087670aaa18245c6868b0d2a0b7c32c81d506220204462412f8c1646ca096cadf15a23844574410b8b0a163c2c8851d0c9e062459240c59566174455787d5001a035c35380c515620ee476e86b50eca2564111821b044226bc2438a791196035c3ea8aaf0d4e01ac55589d924d629941918b1119d6131c48d84fb03d90316062806b0b962aaa062c5d1018a01ac2518aaa818b01ac5558323001a1f5455786a70682162c2c88169123624340658521163a4a34874918281870dfc48a401b803648aa035c5d100d6031410e812d001a035c2df8be9221a030c55989d914f208641288ab11a061ccc0268c91095200ac385896505f1030e10e85bf221a01ac5f480c5001a035c32c8657025a158430d810b0fba26bc4da892d12ca20f411e812f1a061ccc0268c91095200ac0618a6f03aa1baa061c7550ac2186c06184eb0d7a33ac386832f028104be062861b001a035c2b0810b0fba26bc496823d136a20f4414821d0b7e4434035865512ae2fa409682350afa032c0dc828915ae2804540838b04a204bc1b441b98c3615843ee89af125a08f44d88d9503721a1430d87dd0ac226bc496823d136a20f410c86ea847b00a40128580846b186c3ee89b5107a26c46ca86830d0206e4500844683731d94577827a8217087403586550b7e255c062800d01ae196432b812d0ac20f1c1e783e307c203d4744810b03723b743b289af136226d443d892d1b2a20f407382350d0200ac7d042358eca014c0d085ff05de1ea43d0868505ce11120dcc12d043a01ac32a83cf01ea16fc4ab83c71d12042c062823513d206e211ac6550b7e255c744810b15ae2fa45408251221a28042d5868114da00ac1c583650f4e0844899410b8b7e2fa4681893f0e66013464884b3002608d40858ed88373087403586550b7e255c1e383cf01ea3a2400680d70ac2031430d87d50372094c2be857b0196121c1b58367071641245368733047a1df40518ed9229a2c62129c1b907c20f8c10e85bf17d2031400680d700d6196432b812d125224bc499892d16ce2c0c60a883d135e22840d082ef24ea10e41298d0314be0bb43fa425395ae00ac6058a8083730f841f1806b018a003406b86590c3607540dc89331786094a0dcc0c503aa0f841f183cf001a035c03586590cae158430d857d0af6033c0dc893d11be094e41e894911fa1a520dcc5610c36406c4d889b312e620fc34a855504ca0a542e4406b818a003406b85610c3606e42d5806b1a4e07544a58949168224b460288df07c60f84606857b1dba280a035c1b9021e16fc10e8be9009a03142d5806b05d604b400680d70c362acc4ec821915621ccc7108c91096649b412983c71efa0d7414c84a10d661be2129c335077e05247d6893912ca499a0dcc1b9025a0874062800d01ae29bc5088a5f00d60bac532875504a20c3c2b0861b0ada22544c689af136226d41a188291b2a20f413b878b1986113402341b9843a0314096800d01ae170c2ba825303723b743b289af136221ec6ca8bcf145a00ac67f827b84322a0a0dcc27b043a0e2c69985c300d60cd4175812d001a28b418183c706360d944e583bd16de1fec91181b91c950c0e3ea919084f7340c10e4253843a01ac175812d001a035c0628ab313b208646818ab0837706ec1e142198d6a281a035c0c5043a0d04096800d01ae186c07a806b0b4e16ac88682190eca1db43b5827b0aea094c681913684a715844d789a910f624b445d8bcf0bda17c4790815704ca07b443788d301ba094c2c0427b8b4e29bc5328be9079e398c52f4219843a01ac2d3910d018a16ac07a861b043229945f4827b14bd086600680d701ea1584062861b0ada22544d488bb0be205540ab8f21136620fc4d88d95135e24b443d898d00d616ac2d3821d068215d45e7834307ae0c0c10c8fa10d221ea42ff82df076d0f5e30d834309fe15542c08df10f52037416f886d06290d0e292852f1be10c0e10e838b001a035c062856d112a26c44b989af125a44341a0812d0ac2186c14a858101ba21a443782ef04ca0c0c1a1421980d60314344800d01ae15844c685250aaa03d430d856d112a26a445d85f102aa055c79089af10f608742d3910d1ff608640d0845d0a2e1e1c26b4219801a035c062856d112a26bc43d8ffb0da626d441e812d07ae08641dc8b650bfe462c2214219856600ac6fa406b81ea031410e8341001a035c2b0861b0ada01ac08789d70d162fd42aa84c9112a26344d789b1135221ec4968973117630342be857b0be23c84238815702aa037414a886910de) (ReplayFast.packedGroup 6 0x268c41e89a1185e1c1c562875319f6084404a89c720ea032c078826b14d208942d781d5023e227c4238048816f1d4c06b8acb01622a3c0018aad0f76266447189971606267c6ca8c550ada27848088cfb0db6084423980c3153e105c5d08507016e092a089d0790921030e06b8acb00062ab43dd89a1185e267c5958d950ada1c1c5628335138e032c0788a690b5e07543758119016e1ed42b5863306b22f1456440b181ae2b2c0ba8acd01622b2419180c30f76265c35b898902261d4c2c2411381ae2b2c0018aad0e0e2b1419187bb133231544f081130f561d4c36d847302b61b3c36680a90497002c433415b81ae2b2c0018aad0f76266462a87ab0db6121c3838ac51d7e29f44f0832302262ae40ad8a9f0f6a0cec12586450e620aa2125c003155a035c5658707158a056c54f833b0da61eec4cc8c550f561b6c24389e102262ae41a085930b163e9c1e387f31bd2173483741139a56266462a88851d523b4c12581dd02261194358424b9a5626644428ea918aa3b4c0ee81130f56159435586da822707744428bc30b52238c72887cb0d72044c4028bd481d71fcc1e38fa68187000c55680b115922b1c0ad877d1e26000c55680c3134230bc3838ac502b62a7c3c88793002610c40758037157212ec40d85a501f6042451a8a6881871c1c56280d7159634ac2ba40b180062ab406b8acb0e0e2b144f080c30f761e0c3ac87530eae267c4cb8d9516562c0c6808323196611e43c791151192066c05b80b1198a2ccc20f83dd086e11743d3419b86da22640d0822707ba31c2061c32300062ab406b8acb0e0e2b144f087bb19661e0c39380c31332267c2aa8553000e02c44b78d95166638b431c83dd0d0d030e35e87bb0f061c9c4cc899f0aaa154c4b78b2b1c5a1d246808b0f08ee13b40fc80c282eb13fc0018aad1332301464b83df03361814563817500062ab41ef80d715960c8c777419b99b6301c27f41758faa035c5658707158a000c5568ab90a6e0b8a001c707158a035c5658003151e092c564863b159a05d422d87bd1332315460287551eda225401b8ac7126a1c7c35b859882eb092c564881b0f263c4c31d8acd00062a3c3428ac710360b5c06b87070c762b345658003151e10d456289e10f761d944cc899f18aa30144b78d950fc61c7c8ed91f302ea1e140cd463b84962b2431d8689a02a206a31dc24b09fa2b222fcc997160617e466244fd901a40546278bca88b71c1c56280d7159616a4353424b89fa10a41258acd0e0e116c27e83f3101a2004571881b05ee1fc46fc826088b7092c56684fd0dfe0fcc406842908b61fbc6ee86450c8e0b1c50b44fd80062a3c06b8acb09fa2b1c21a86b50f061a2229fc65d04eb09d44a044fd8a7e2a7c06b8acb0e0e2b1455c8d2b133e2cac1258acd0a4e203427e911514f913f606b8acb0e0e2b14695899f1656340425487830d7a36544cc896f04962b340018a8f064a10d44f0826b0ec21fbc63d875102e238b43cf87490f4213f414d82970c751d8639b8003151e035c56583c717923ea425085191bda29a229fc24b159a0ece1d98f488a4f203486143b39bba10143ba83b28497000c547824b0d0a2a7a216c41124550bc60a09084849f0f943b68b848497092c13580d71596000c54787070f76267c5958d951332301421a8ac513c22c3c3c1811b1ace3db459c893a8497035c5658003151e1c1c3dd899f1b2a26644b78c05073e2b144f08a7d05e2092c127878302361d5418592b91672082c0b142f181ae4724565411b8c3e1d848d94043a3e22b22001c707158a000c17884030236035c565881b101a200c21687b90026267c6278b2b1592445453e867700860242178c70701ae2b2c29f8acd0eaa46cc29b881b12cd000e001808f0e0e10ac17840038e0e2b1406b8acb159a1d5427f91b31332267c30d8c55180a25bc5958005078e000c5648727222a3404716852714fa2d641c083ef0e3d0bc6406877f05e2200229fc4a90e0e2b1406b8acb096e00ec5648a690b5e14fc3e0477f8806422440691628efb43a454f471f9c522b1a38bc7bb24c22662383c0d715961eec4cf8b2b0d362b242dc86650df336c42cd46eb839203fc08c46ad8e6e3062353cdab15711a7e86088e68d3b035c3de8aca8d131eec4cc8c551fae267c5958d9512de36243a98b350e8e1e845e292271226343a2a4c54900251a1e50284ec8d0b32144cc84fe8a8b204c47791a70a8a1e4400943ff87020ffa2e4c81916e62304168877e8a5b18ec3d04295807e1734296905c851b08ec14a828c8b0b086c67d4551883e0d62283d081065a0de20cdc76516ba40f471286b70f0e141c0d088b31222343c3a681f3053d046e06b8acb0b4e16a42d78ab9023629a20bac7a11ebe18ea0adc4170792035c56584ff134620f42208325133222141a581751d7a10fc0db8cb5117a27841d58d1703e6066c05682d902b6221c444889d04ca09d411385510f0a12222bac03715711496360837e8a2f123436b8035131113fe06b87bb1595137e2148fc08387003456441bf8afe442c06e40838e521b1c0e18f13010606fc60f44c980d6090a154cd7d257e13da0e0c71f0551057e365815e836707040d94471a12619a2221c3cb08ba1a521fdc21b07af38b40b084eb07090ee62528af686bb22341fd43438e2e2b0218dc23b038a))) (q (ReplayFast.packedGroup 6 0x3fa43c0894e816b035c5658707158a02d46958ab908be3d2205ac997160602d4534871b14fa000c55691f1230e2b2205ac0d715961c1c5628003155a16bc0ea80b514fa08ec1b580cb082e02dc4cb89a113462c0c617883d1baa047c2228247008a0c0439b828a816f035c5658707158a34ac48e8ab8816b000c5568707158a035c5658417215d010e0588a8f00ba2b1c06b870700060fe41848ab9066a2ab45628acb1a56267c60a80b514d21c6c53e830f00860fe419a836b01da21540e289e70df5010e108827104a2010a05ac0d715961c1c001805d158e02c454783f906122ae45568ac51a56268c41e8335073e1f544f0810f03aa02dc05a82b5088a105461680f7138e35e41b340b780062ab43838ac503aa043c06b8acb157234ac4d1883d066a110473c841514fa30b411d92ac816b02d430e86190a1d02d669589a3107a075493a89a1107e30bc4cc8bc30b521a542a985550a1e05ec2c18de70dd611cc374835880bb02d405b8ab901ae2b2c383805d14d234644cc8c05159a14dc5ae40b5816e2ae406b8acb0e0e2b140018aad00ba29a468c89a3107a268441f8997160607542d480b1151e1f5405a8335153e105c6ea8ba10882111416d80ff0796037469386950a5214fa05ac0b71572035c5658707158a000c556805d14d234644d1883d03aa02c454780b5078e0fe41378440816b1d4c05b8ab901ae2b2c3838ac500062ab402e8a691a32268c41e89a1185e267c6ca899918aa07542d480b1151e27840828211105e0dac065811901f6046c36d848f091a02d42b88d410caa14d40d58c1f0cba2b244a2878b058502d62d488e31a3607d405a861d096219b208dc7ab0dae2f52082c0b71572035c5658707158a16a4298405d81ae2b2c3838ac5016e2ae42d480b1151e017408287b9170a26644cf89a3159a365441e811b153e0cd41fc815b070e29f43838ac500062ab44f0830f19fe2bbc7378447033e0b9c20a81d310ae1174149821f057d056e06b8acb0e0e2b143698ab90b520d9410889348237017405b8ab901ae2b2c3838ac500062ab42d487b9134620f44cb8b03133222f462a89e10656105c5d08441087e0eb41d580b3055e338c41841058ece1adc05b8ab900ba035c5658707158a16a43dc89a1107e268c41e81050236158c2b287af132e2c0c0878003155a2784181876903da21d41bf810306fa095c1248ac9020e29f208dc0d715961c1c56285a900062ab40e9861d088e1e7434a4105816e035c5658707158a000c5568ab90b521ee44d1883d134220fc4cc8bc300ba043c05889e11ca2238c016832d023610743b4810503a63c7430e910b0d2a12342008262823716a47288441166e074c082c1ed0d5621b40df405d816e041406b8acb0e0e2b1455c85a90da6017406e82b91269037606b8acb159a02c41e386050fe61d4405b8ab90e0e2b1430c861d1a56266462a899713c2143c0d080dd06621aec6f240dd8e0e2b1406b8acb1a56265c4cc8c5513c21adc36d848d0ba901763838ac5016e2ae406b8acb1a5626645e180b1151e0414566810f0b5227840ad811b00ba13ec728848f0aca160c06e886910da119447281ef07d62ae43838ac501ae2b2c69589990b5231540ba833924562ffc6148211174e2b220adc9a1107e0f1c06b8acb0e0e2b1455c85a900062ab41e68f1d153e195419a8e890b8219c42cd84b30025046e0018aad0e0e2b1405b8ab901ae2b2c6958997160626640588a8f020a0f1c08785a913c2046c246815b0a1e07b40d0886d170e090406e80ab174109063838ac51572035c5658d2b133e2cac4cc8bc30b5227842be846503de05d419c80e32456445c6148a7d240e2b220bac5c100062ab43838ac51572035c5658d2b132e2c0c25785a101f62e820adc003155a1c1c56280b71572035c5658d2b13322f0c62a80b1020a2b341e385a907960ae415e815b019615f43d58cfa82b72a3c54f8335055a1b4c4e3911713963b1c53e824110ae2674103910715921e4425a872482372f0c62a857b0b061eac2b280dd10de099415c82bd0dc104163838ab91316035c565870724222b1205bc0d715961b4c0588a8f0e0e000c55680b7159a046c0ad87bb13323154602810501e20aa41e383cf153e0cd40ba836b159208441208ba7121a33ca154c0d7159602dc56687bb133230143698b450fb5041606b8acb0e0e2b1405b8acd0da629a42d78105168a3512082c003155a02dc56680d715961c1c56285af0f76268c41e81d5056e26646028c55023602c4547856d13c20f1c1e783e3153e0cd40ba8ac90d6a353c30f87d703da041436d88d304220dac2368490849703c488b415b816e2b34058815a82eb02dc56680b1151e1b4c19a87b516ba1c7c3198cf482b709ac547856d01ae2b2c3838ac500062ab44f0829514d216bc0ea87bd133226844d18c05185e20f415b8b5d0c42187c0f6805110da038208dc6d3016e2d140588a8f066e07bc56680d715961c1c562800313c213fc8d9811b133218143108c55180a40c4712903d0fb6121c15c85930cda03c4135839c816f1adc05b40c387ea3ec205bc0d7159602c454787bb134230bc05b8321065a0cac54f80c3082a0dc40ad89c7234208446ee835b19f5056e0018aad0e0e2b1406b8acb019603c453485af067d030e54783f901ae2b2c0018aad0f76) (q (ReplayFast.packedGroup 6 0x2b3a085c5d1155e2a4400e8a1481d317445578243021603a44798a7f003a328407a410b8ba249ac53540e98ba229ac0358abb155e007407a8c05190a2a442828aed159d030e2e8801d186d021662089fe803b02142da810b005603a409880c30486050c0dd801d15662a2c4128a78803b06ec2e8801d005603a408580c30486050c10f800d000604c404285b51cc2083494c8a94841b15b410689cd14ea1d4c19185d70ace15a44ef8c5512de34ec36d845306a5083672e8825244906ee00e802b01d2042c0618243028600340018131010a39844f48a9321762a0456b8a0104a24454404863512c625ac5fe8b6904263a0c45683950ad20db413b810f1efd030e2e8810b01d20074098800d000606ec0618a81046a2b5a0ddc1310e29030e098801d1cc202140748755149a25f400680030faa17442da810b0056182c57489af10f61b6c24390430b22243406582490cee09848bf800d066a1ed44c0820d018502162e8810b005603a400e8131010a06ec035824302860e544048e9283772afc53d8abd1556005472e4085810a000c074813104de042c01580e9003a050c8d480e90262050c04280030ac20074085802b1cc2202412983c11b220f1c84884fb037629d49128e5d152506ee1918beb11161ec44e68a8116422cac4b988d1147a1d4c7eb834b119238b423b8804821716fc00e8131021600340a18b9f07e6205c96387eb1c3e17441e08ddd1bc637a41638241184606ec47d410b81d20074098839f048601ac0858abf14f62af4175846b1519042e80c827f0cf2042c120c33b191e2f42085ccb12032206c17b827f08520bac1e283bd1e3609041f840e981d216d4145810b01d217442da82a917d22a42154c0e914a2090c00e800d000600ac08587550ada04c457489af136226a443d89651b2a25cc45d82a913a22a4c54a8a8b063e297466888c907ad0aa65ee80e88187030c1e2410b81d216d4085828b871e36ca085c00d01d229441218323068204c43aa85b5018a0f7c50680cb0b2203a42e88a510b6a19dc935849704c20cec08540e98ba20a2c22c8aab003a2af40988abf13ba02140018abb005600542df8be9151a0c8c2eb85670ad2277c62a896f14ba2d9422991de81ab2824121401d803a035407484590517282426440e981aa03a4035828a81d3174406a801d010a000c0988abf14f644544b18c0501d20a2e387824281d3380455d40d581d20074042800302620a2c5048a11048601ac4ee90ff151a2aac53385d106460f7c29b8abb000a2d0c12481d5005626cc06a89d51b0a1d5441f841f083a0ac44b6845d1c5d0a2e71080e9003a02140018131072a050c2e8826f848601ac55f8a7b157608d67008d4d222903a61c8801d0b862ecc0988d031776090c0358abf14f62a348a58aaa803b03a400e86c9093a08d428284d50e6639f211ac0e9093a1b242da8a250b22468c83740e9a1d203a405e836e81d309bc19d85b516be032404480e91cee26ec25187330a9e1a640068ae5121a193c14081b1046909be87480bf06dd01966dc8064826309bc1458b1513ee04c43e9428b84de1cbc5c58dbb00c909be137806b051509be137828b9aca090a137c1311556021400185d1157600ac3aa8e011362365467f851114f5020e041849906760ef206fcaab151a4a8c1b080431c32037c435810284cb019c20f89d484c72aac3038aae836314840d84261886210bc63a42498c020312120c5b5184106560ca8412843f2abc5678a911fca29fa0dfc32502aa223492f41bb83760ef20cfc5ff088e49d41ed876e82f703d45534175897a02c20adc4eb09ce1fe206ec32b1332265c4d18e8311c62c0c41e856906f22e8420088731146096c03d8e0d1ed2040a06bc78724dd02c62c9868d094a1bc48f2405d8f123762021c0af1dc5000e0588a8f00062a7c19a815a800705d40218acd00ba2b1c0588a8f01ae2b2c3838ac500062ab44f083cf02f629a40788f050f7a351406e850b1b2d05ee2d789791721056e0ad87b482eb056c0218acd01ae2b2c0588a8f0e0e2b140018aad157214dc6958999180a305c8d18a9e82b7010c56680d71596017456380b1151e1c1c5628003155a27843d986c7159213fc4cc899f132e2f0c6028c151606056c55c85370b52363460b87dd0fb22a7c1e3862b0ec621140ba80cb10aa03dc6f38d1b185a119420a923682eb035c547800306ce0dac108823b14fa0e74128810f1da9056e27f89a3107a266460287b301ae1c1c5628003155a12f405a8a6917222a7c08285930c0a1f741e38d7e820b12f43779194816b1734779404381622a3c02e8ac700862a7c05a8eaf09f60f1c06b8acb0e0e2b140018aad13c2041453485af01ba1a72082c0b1151e01745638043153e02d475784fb078e035c5658707158a000c55689e107722ae469580dd8656105c4cc8997134622f4581883d17420eac1d68441087e0abc0598830816f1ecc19c8357187902d605a87b306420ce405b8003155a1c1c5628a6903aa035c56585af082e27843de89971342268c581883f107a2e842229275088203ec07f830d079a117434986551e2102de3838597016e29f411d8ca5038a09843f986fb093623e205bc0d715961c1c5628003155a105c4f0830f0f762c1c4cf899713462b246ca8b03107a37547688cc302ee091c12683cb08ba) (ReplayFast.packedGroup 6 0x376a010c021031d0bee17d90c6866f20346eb43318e6e47fa18cd21303b50a361c3828c86030e8c109425f8d9e097a0b3c6c702cd060e0c1817a85e7485c0c542eb943a03ba173c4991f690b8e9158b168017002c1a141eb801607aa16dc00b10690afe005916a857b002c4b4408d8016023215bc00b0da90ad60058f288553002c3bb42a580162492145c00b0ce509fe00589f284ef002c92e4273801646c2137c00b139109960058b0484c3002c88c425380164412125c00b22e1092600590748487002c87e4241801634f211ec00b0739087e0058a84843b002c5694213801627c2106c00b1569081e005839a83b7002c57041cb801620720ddc00b1581062e0058a96827f002c53840f580162b72077c00b15b1037e005873a818b2a643058a90818707548be40c191c6112c58f856906da3ab2015c02b20b9026e0a08c6881332b7c56d86b51a6102160058965188a1eec4f9407980162b8456c8a8515a62a5c700883b23b501ae00589f1154e055c0a9815a80ab002c2c8836706d611fc103823724560e72015d0cd0a3a092c6608edb1efa3d6a00ec0cb01de07143f9858901ca0a92006c68909f9002e03c808501361ce400588110b7e317c0068b9f00d5003603c80850136002c015872d1cc220442df8c5f0e72007407a832b0ba20034001805500d60f041e380c10ac202643ad821e8183277455e8a7b11862a32035c01d00d6090a04dc00b10222fe2035c06b098102164f1800a80f3172c005800d000609fc886801d19da20443e88e770f2a0154730802b0f9203d404289cd15021d4c03c8487098629747ea85a112aa15a42b380fb16ce2d34581837b18ce0584211814080f3172c0058811221a39dc13f8795144a16446118078810b172c005800d000609fc886801d19da20443e88e770f2a0154730802b0f9232dc128896b0e320df407d8b7d095e130c512859100f3339c032c0c111f50156015801d01ea27b456b8a6f152a2a0c1108d8912aa257c5a688d106a62d541e8834d197e13ac273829d0135002e005801d19da03d406f80c300ca031420b80851d2201e454a8ad700aa2a0a03cc00b01be030c03280c5003a03d420b8ced00f227fc53a4079818616fc2e8800b01be02145fe839514c6023c0c582d700ca031403c810f1d222e2c00e80f5082e15b4006800319da0f2473189cd15021ad40dd80fb18de12a426684af201a04fc06581ef069623344638b2b173a262463583ad0f120e0a0ddc6b50792105c662850911aa074c44288e3089615a432840858016037c0618065018a007407a8417001a000c2df8ced00f217444048243010a334c8c1860b251a212429180cb15062a042c886b5214d01960328794818b037c53c800b1516030c2df8ab3018a090c2a78ab105e60e4c41240c381be003400581bb15162aac7118a7900d6090c4048eb11d22030c5598ab10ea2194a0ddc0df001a000c2df800b0376090c4048eb11d221f341ca800d000606ec121800b1012030c3a8801d01ea33b412981cb14ea27046838ff483970f2473189cd14f62a0468886b51faa08344718d23091a23844bf88d512c62f142c641bb803a03d420b800b00f201ac3058a8d0a4629ea06fc01d01ea0034001800b19da01e4504824300d6460c3058bab135e26d446588d7107a06ec8b68a8d15560d2c13280de837701e400e8a090016090c8c1800d00062eac4da883d135e235c46587390a2216fc67680f504e62ebc5b680c50696084420b8f8d10423904065824701f60c042c8912d16f904c62ae80e88017002c0dd8319026106ee0058d33037601ac404824283772c54005926b1a66007440481ca818f0034001400b818e002c3998b1507122f7484583ef047611243f381ba818f031c005823d00f2007407a8243001a000c11a81da818f002c58a821c80172c5403c801d01ea002c5598ad714de462c5088a830056031c94a400b801a000c005806b0486084c404908a84270034001800b0ac22c54730801d01ea0cac3d8871913122554446897f005601349188a3d0ea61e7c36d84a90b7e37ea005ca11003a03d41958b151cc201e41098a79139a2a0420b802b0ea6373c12b85d70ace15a400589df120e31544b786db014e0d4a109c251003a03d41958241082e455c015906904261d4c4b185670ad222f44b7835316aa05842f583a1075d090600e80f506562c5458f88d9165639840158cb6843f29b44138a5e84272ac44138a78841b235c44686b5246106ee2e8801d01ea090c29b806b15560f3c60b89b5107a2fc48bb41438672255c257888116f904c607885cf07161abc2e88641003a045c2698ffd06d23d6c2ca410b83a6217a074c8330c1217ca06ac749141e1d1a042c24300f2182c00e80f506be076a03cc01d01ea0cac2e880d514fe01e40428ad080f3174403c810f077603565f880d50ba2007407a83891522321447988d502162b3c03c8aaf0eca32f4074847a821701e42e88aaf003a03d45048735048601ac1e78abb0b6a2efc8fb8a91190a23544798cbd232e26bc465834b01d3044441040798ba229ac93585d114d604c455d80e9001a000c2b085c3021601e2074c5d101d229ac4048d32826303a42e88a6b0632174453585cf14fe03a400e8a9102622b444048c4105e639dc56741318ba229ac2e7810b8ba229fc074810b106e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d440de8b7503b506f63ea83c1018d06ce369813c814302845b741ad8c3a036c1a78580834b1adc14e821b04ae07fa0c6c61d17b105b60de816c82f3074c0e6876e82c70eac1d886d902aa0d6209ec75301dd02e640580b8823f22c4693406f953200c40c580c7006e01bc5468b5d135e311468c810714c102e62388802815f1ca436385c680c30184548866515f200c2030c031015e01040c587bb132e2c0c3988061096e05e42e08711185203ec084837d21520cf2057c0b90062018402080c7096e33e4057899911c6158454690cb0f2617f40d68d5305c605e205cc0c70062062c3948037151a19ec6958607134220fc05c85610d8e06cc4cc8bc30af641e446f81b50da60184741831d05ee17c205cc031006e2a343638729031634ac4cb8b0300c2195425b8721048e2f6c1be40458c120112030c0af00c22662057c7bb0315018603080411516031c0578031064247c2057c18b1526489459a8487015e18143038f55151902be0c587bb133e365406b89a3107a268441f8c550f5a1b740fa8b3512de237c3d789d102c604f418a835911a622d4057811f014e17b43a68d47053d02be46f8bc30f5e02e40578de7014e17d209ec18b0f76268c41e89a1107e1ebc3d6867b13a2073432c882f0d2217c409e81a50cc5058e3dd89a1107e2cd4199811f02c613ac273860282c725bc46f87af0f5a1d341d385f4823f16a424689b9105501860c5867b0062047c54986c702c6018449c8729036630ea0b1c031023e2a4c0638607006e2a32030c0c70cae1ebc030411f8aa6031c32b87af0f5a01040c58a8b0f7626644cf8c5511be36540b18cfb0f522bbc3cf81f5061a14bc2f68ecb023d058e3699224827b0c3c183830d0f5e2a440c587bb134220fc4cc88df18aa33ec36d81f5090e089444c889f05de212c0e68659027a16a454680a717023d5209ed0790d1e047e306835e823b12ac485890f08021c1416140c58f76266447185690ac2112c4d1883d132e2c0c62a837904ae0db447f80c10eba2d92060c37904ae025406040318062010454580c703162a5454989c113a2296491287bb21c233ec4cc899f132e07c462a896f1b2a489c581805706a62d540b08cff044a13ac44c88b305de0db414f8155083615a41978043020202ea051c15b0bed01be54c86050c2203143738a8c80632a540208a8b0316274452c80311532028c3aa86bd00de1eec39391b307c60f844cc899f0a0625bc6ca8b2b04161d2406b88c902c5028e0188a99008244e4037ca991dfe062a018c03115222a5440583fd0cd6028c0e28191027a031c037818a81472a44063880b07fa062c84a806f951a15840c640458c1a17fa018c03103160104545806f014629d40228a9504a20e5a051c045018e01040c5867b1516012c53082f303aa1f044d08c2f023a047c07d80cb06de2a343038d410caa167a037c031008a062c0208a8b0b4e132c05187c1009626845308c2f03aa047407d80411516062c06385b3151a181c60e8d408063031c0c58041151601bc54a80310b4e1f044cf89a1165620fc05187370b8216cc5308a8d03aa181c34a854d1b62136a051c0410b8205e2018c0c7031601bc01887bb152a267c6ca8b2b014615346e240a394ea01045458a591fd100c6020818b0cf62a2c06387371e6213842a6851915ca2a343dd85a90c0e268441f869500623b92037c18b090e128c54685610b5234a2018c737031619ec7da8f3101461384257806f2486146437e8ae5045e2a3491581b5019600c2020c18b00821eea02ccd0111d6258c4b28c5511be25bc4bf86dd0e8e2d540b08ea10f4213ac05381f300b10bde056835a83672a440c585a91d4a2a32020c999180a010406381b305ed01060c583bf00821eea1dfcd550b7212cc13442f7953203145ae41b387de06cc406832107d633b481b83f3077e200440182f7037a15220d9ca93133e2cac6ca899912de237c62a89d1018e06cc548922519f238944718561001a2a5452c878f161e232402b83d687df0fac406852707de0ed61908ced07e60ed21f7c0c707662a342b083ef13310fae4cc80c70852355467683eb07662a342b083ef9c9a003454a43eb9332031c67c88e30ac219dc54641b3933e2cac4cc896f18aa274406380411326151421489c115262a545448ced244a296474188e30e922c3c5b288c90ad20a5c4538d92808342744cc8c05018e2a643328b5d0c0a18440208a8d20022f842d8859b1eaa3a5425f81b2822b1584807811484db0c9492b405985b209b202bc05900ad050e2d9814285031cdc14043e980e243221c5c79107150f7e406889a831f20340c743d18bb2193a1e2c5d90c9500662ec801882d717640b543c18bb219221dec5d909f10eee2ec84f682db17640b640038cbe000a157c62d000509b615787a280af015c13640238046188a1dcc5c119dd026604c81da832f1eb40cb43a390c603ba1d0c47d12450d3e014834e82bb05740dd4143822e050a1cecb3504390a061408ae487371eec0dd4395969e05ea1c9d0f303b50e4626880ee871f171457a40b188be02c21c5c09309710e26012880486130fe418442018d9e08021b8c02909150aae39b82aa86d300a4355435f804e19b216ac07105a90d6e014864286af44440ed42bb804e0aea0f1c81303c50d0e2d98974867f1b1c1f4418f8806) (q (ReplayFast.packedGroup 6 0x26644cf8c5516561b6c94e42059b56037c2d9859f0b3612bc05e806d0196031c0308fab03ca04240918a63003213841cc848704c104960368205032a167c7d580bd0096298c092822b04ba0c4c1434205895e308c0258dd083cb0c943dd8b3313320f2462a8630832b1fdc40d831309ea06541508064836722a47a4858b0b1e1fcc8f2848701960f1c8488061036644a413041c39b56432c0dec79309e906ce45481910b1e162c3f982cb059e0b1484891e50fda3d2403683df041a05ec0778061092e3a6c10f81950b3e166c7808fab098a0494148419590361fec3fb919d09ea01920c8c0731bba163c0c887f28327001c109874712021d220c0c497011505ce28983bc82db05ec003874905361d1c10980d509d201ac1e68f6b056d057e0ed81b515a9054630886a4828f064c09b413d8ac2112c74241378b82012c52a820e825b13ac003874912521584109817b053a0a5c0a2806b071219642be80d50d060f4c0c04063898e3e8c1bf401b825a1704025820f026e051c009801b0322018a09bc109041d04ce0e2840703d504b602587370ab6174c7078e431335006e697801a8257203453188a9062e10ac2f140e58f7214c47858999133e086c11188df12de3654064d22707ad02fe40681e5018e012c19887370a4e0aac0e28073051e06f428c84e109b638243d986c9026e04ac643816d019101362d98f55219a12dc6d5804d09b2146429d855e815f00dc037c91d0e6e128c752836f097a057c36485b322c212a405e806f01ca1acc0578133017e29640638be1027a04b4537413d8b66057c1b787371d4a1b2405e859f22c212cc48e84a301ca3d5430280cb0d2e031c1aa8be110360f4471b83170a420a0437e846104220f1c63b41338b66057c1b787371d4a1b2405e859f22c212cc25180e5097a3d54302891d0d2e03d4099818a817f247439b8ea50d660dbc2d984a301ca057c364916109523d5430280bd017d04ce063835517c2206c1e88e37062e148414086fd08c20c8c10883c7168502fe05780bf038629bc5f0812d8eaa04b205fcf1f0e0502be0ed8adf0b764092037c91d0b66057c1b787371d4a1b2405e9161095202fc25184bd0f663d540658697015e2f8439b80c700de0f440388521130636bc37e8ced04220d3457388cd17ae2b7a057c91d02be0dbc39b8ea50d9212f405f87b30196128c7aa8751000e1ab437e8195042201bc6d78ced178d02b63028351055d020e0b580be806703dc9008d4280131b0c01940078012001c3a8875506ea076a004c009000e04f43aa899303b500ce3628388801300240038751041a00cc09e875503b61d643ab86d302f6062c1e484170376084c0638561015e03d435e8ff5240a09b452488c701b6095c16f8d04806704f400387551806076a004c13d000e1d547ba81da800f1d440d980ef010603d435e875503b61e0c00383b3041a128c01986c9001217340724033894603d431786fb043e08445da4009843a04fc7a486450466087c40a836f082a105c0bd845f1e3625da003c1b30066031c04180f50d7a1d643ab821d0376181c2b087830eaa076c07782130ea2002c4c4888f111a258c494889112e2001c2d3828b0012160406580ad0caa196432b822f026607fc06d818b126e329c48b41338ac21e0c35e888312120bbc09985f509d608fa099c5e9205a0562056c0cb018e181c2b082130bda3eb40a480ad02e6056c0f7822f058604c491580c9067605ea004c0f5000e158435e888f1122262446386070f0603bc10984870aee00242f68fad09d613a424988ff120e242402f84ab029a054438682ef04aa0d6a004c5a70caa08bc36589370df604cc0c540078d7a15844468971111e22444c489290c0e1e0c109840f0afa081432c865705e6001c00484eb08de17d43a7870d02e60b8423142f3892623fc484823f89563402102c5610bda3eb4275849302e6282a0e0c5ed1e661a3a0c4c36706d608ec11e4131818e181c2b0865510363eb42f68f2105ae055438940838eaa076c102818b036603bc36380c7043a1d440c4872b037a04c437a86f3038208442438475101a0834041817b079200dc0dd81f11b6a158430388ce81071cac36386f30942424404141898eaa076c102818b036603bc36380c7043a1d4401b87290cea06ec0f886f5090e11d42b08607042215ec4068933041a234468283c707921fcc0c4817a840b06cc0778751040a0ce424c8674840b06cc8f880ee83e3091414541898dea1bcc4db84750a3a1fa41e2806d031208fc10283c2837b1b2c6e641318d8e1cac6f9411f853a04c2071c11f0af500ce0718321036603bc3a8808d0646062c0de823b0eaa076c1848ce507f200cc4e3914511f203dc90080711a8506f60d98323031602340de80e3064203bc11e81f106120fe4173c36706ca03dc05042e38b66128c7aa8937144a117c4c0807107a1038e07181bb036603bc046832303160c240f840e3837a08343d68321036603bc3a8856d011a0c8c0c580e303e10b0e12280f5095e0b9c65b821e845f167c338842c81c7031c1fc8ce5127e1c6c10f822f01da038c1e2851d126d08be18789c723e208444fd80f483ff1d643ab81a0837b06cc0778323031606f40ff845f03e107fe046832303161d440ff41bd8646062c0468751037a07fe67281f18eaa076a0dec3230316) (ReplayFast.packedGroup 6 0x7608c800f1b5201540758ddd0c8e19143f4806106de16cc33b817513f20c8400e80f281d7003c251805500c20c8c0754119801e36a43f28f4882272b445a3809714fd033606680fd023102c610980070f060352032c1552375003e007811300aa0184032817b016208740638007041a105c07780f50d6a0f241928213024a08ac3c18257028623cc4b1897d117e10fc1b08bc51d4217fa0a1c8bd12de112c47181610285095620c8f98822702c4007821d00aa0184106806502f6044c47983c9082e3b4470c8233827e08c6083821e832301ec3c380d482270154030800f01de01940bd8325041a0f2444283490436088c15a88bd00aa0184007820d00ca05ec1e480c7064a105c1d5826f01620874077806d82f6054c0ab815512de084c003806b0536064c22e878506b20dc40d786090a19003e2b680b100aa031c030806500da003c7308ab115462b5c56789e922ae31441e48325110a22f422588e3196a0d2c68b83ab0ad2179c0a985e103e63504227886f241101b6007806d15660154058806100ca33b43dd899918aa2214839899f1656365454d80c712de237c4d18aaf0ada06943c78112828715a41c183ae82272acc35a89d9138a0f5c0c8406d80ca0154676800f01620184063856d1cc201b405587bb133222145cc8885018e159c2b4856d134620f408983c9196a0d2c10d844f10de32f40e985788227265c581899f16563654442904712de237c62a80c70ace15b45528311199e1d4c3c1816111920e12055ce61187d01b64f28aa118820f245998c710f76086c4cc8997134622f44718e83160620f468b856906da288465e815310d20444904400f8dfe0154058806500c2031c2b68ced001e27a45588acf1546455c1e4806d0f7a2164053899904d61eac45e84ef01b901b61758b95020e1eec07d806c814f0f243de8999132e26841818195110a22f418e8e83160620fc13e834b198a02ac3c6400f99da1bfc03080c70ada044c2d381430f5615a42b3800f0b5e1eec2958999004e086c62a84c706da22dc47f80a70c62041c53240a78f76267c6ca899912de14ac10d82230ada2cd43a98487014e035c2c8874d019644d414f400f801e1eea0a1cced1ca5044e3de8999110a2e646768d5d0ad2159c0078113241e2cd410d814306da15547434113933222145cc8011934220fc4cf8d950ace15a429882e9166a1d4c10d80d7098e0db418a88ff0cb2044a007c999110a2e644cb8b03155e2a843148e490792003c00887b684570c7c596831080cb22a484886770b66031c03283bb02ea0cec24b84af03bd073e0c0841f035633120c0c2750cb5050e19187bb132e2c0c4cc8c55138a14c46ae8d8910fe12245c6821b098e0b9438441238d1e1a2c5fa855502f1045e741836c81e73c6c83789768163202c049c5b100e7199411f4069959e01a45504059887e11040e481ce80ab23dc058805901e2173408b8dad00e637741188591092e1ed402a86d080e7045c07882330fe60fa43bd405980b202c40918072811308ac06340738fe6164c24f849701261dea02cd0530162031c03983410ada03cc3028ddd0c8a161c15681811cc219dc02c855f02861ed411f909b0caa1d44168824906ca1eec1358483133226840448c5511be20fc0f780e704aa0e8c55842558dba1b6c112889f1096029c2f685690ace115a0c0c0c70c6624143da8089066a08ac0c0423795622a048178cfe819336540648a8284570eec2a085431fdd081671e8ad0824737742d98591092e024e19c836b04620dac11b82be811f031c049808f05ea0a9c0b586d080e702c4039863d212a414c405840d1d5e147c28d886101e21152039c007016203bc106821d00e637742048123021e03c4102821f061e045c2e68dad0b22084424386e312be3154456883d12fa09e46618aef01ae011c2a9844c824701cc6ee8409055a181410e80c7016203bc106813f0b66050c3da8175011a05ec20b805501ea27fc10f8123047e1e0c32a822a847f167c4e1859a80ab16cc02a8b94845708340bd8417011a075410980f5024a096412b822b11aa23cc4a48ba108821a4407f83cd08b908ae0bd8417000e084c45e896f06a6058474184e700d6269c48c41758cee0a8c4fc881b21962cea039c0b1081a05d4078811704560fa4039417591ee03ce05887f10b661a7c079823d191103ce2d9869f120a048a02ac63300a902c622f8c03016205d418480f3038a47943f984a506c508ce078822b893e2132102c4091205073e0e785fe83cb19641ac41b3883a15420cac9a3107a0d8414441919562271436d41258656083407a84170f06373a091c5b31152050c0328eaf046e0dac02cc059040901b64cc899718aa2c0c5d0863080cb1dec0c840598cca19dc454855f101a16cc036812501be09041a1819500ca016416987e90365016603080df019619e433286770b66031c2b68ce7054e048c25480590f7607944cc8aa314ee374c55240599cc2084c10e80ef000e03d43c18058824716cc5be8123254906560448eaf1911049645485b3024a0654757823702860d0c2578dd1050a0d92102c8a9101619dc2af85b31b56167c1028125052a3a8c4e78822840b36ac4068205041a03bc00380f5043e1e0c72e42058b66167c2cd84af017a22a440586770abe203410289571d5e08c4124420f8f76))) (q (ReplayFast.packedGroup 6 0x31c00781bb043a181c2b083f9066a445c1b280cb042215f44ad8b64805300a4007803318060a2c0438029001e300c145828d016e16a408940b7957e29ec87f8cd4810f0a343948a2923e100ce01485a7018e003c0438033016e060c19580ad0052003c15380a9018d02de01485a7010e003c01982a70516031c1fc83350f7626644cf8c55165602a42d48acf15a244846b68b65070e3e1a054c7bb1332315446e899f165636544b788df15762af455f801514ba489c3c188c90c720f5a019c00f00520a9c1458107006602a40c140ad8ac216a47298ace81531eec4cb8b03174203ec6144033801e00a415380c7006615842d48acf14fe0e7472987bb091e267c6ca8acf13ca0e746b6848d19fe2bbc01a87851242155a019c00f157a1adc3dd8999133e31546ca8b2b002a33ec71282110065021e405807280a3394c55e40298f7a02a405b80c7015a15840288029180626644cf89971342268c5958b03107e20f40608561010e2a6c68f8ab2810f15845e1857b16fe26e40438e4d065e2fd412e8d00810f2a948c58dd503a6021a060ca4515a102a605b80c7015a1584028802918060fe419a893f0f7a346c4cf80cb1656271c48b818904760284054810f0f6a44840a486b3105a1ef44d0883f132e2c0c2b08d1b004a26644dc88df063a17c42fa88e30cae13ac01a8401062a21cc0d982ed108502de056805100522f4c044408b82ce1dcc18d408980d2031c2b0857b090e47c419c808b01121dcc28980b70fe502b602880291806031c0078abb15561ef44cc899f132e26846ca8b2b160630bc41f80ad157e03047268e83062215a4061cabf13ba1e0c5fa8b0f0c72050432c81228183003c55f8aab18062aec190832b153a0fe488a8b0f14f60dcc11d871b138e030c53340ad801e2aac3638069153a37545d0824701f618dc2d287250f26206a043c32b1d0625bc46f88bd063a238c0f483cb00e2055c0aa855d074a056c3ab872280e317d43a283b080a300a460180c7001e181413180510ac2181c309860f13ca1ef44cc899f132e268c4b7831d1b2a2cac581883d00e22d1c56891730c721af465981a1005a0cac459815b23b901c660189e50dfe01a45508c4100e218a2028c0291806003c06382630682277455d860d0c121ef44cc899f132e26844d18d9516562c0c617883d010e2afc3c191150c7229ec02881ed10da0a3453381d501c1021e46f88bd001e031c60182631576182430289dd0dfe01a454e916d0656375474180710bb617842ef83a9023e0ec2038c0c706563a0c45e831d11c607a41e383cb0db21fcc2ae88a30ea20ec414d874304b501a636391a2805302b4063800f005227a45588acf157a34ac2b086071332265c4d089a31a362f0c45e88df12de0c74581883f107a15ec4dc8bf500d2455c55181d31c8e010c1958e4d1d0607a4200836d07960d640ff815b0f0e0a6c3a54069818e181c2b08d1b01960fe419a89c7014205242fa8fad09ce13ac32a8e89010e416420a804306b500a6063802901f2031c05687b913322f0c0148b7f0ac2268441f899f1b2a31544cb85310ea6333c038806905d2145c54d80d713720c52038c0ad001e031c01485610f72266462a8ccf091a14c410886b71786050c4e380cb036a15f43028613005a103467284b102ea29fa014c00f015a031c1a087b9134620f44cb8b03133e2cac6ca899918aa277455d8aab002a1adc2988ccf05d2035c1088033153a105c19580c50052141c37280dc8067121c00783f9066a271c1b280c119ca0a448a288f900e214640198387232604e426c84e1096e037a060c33507f20d944e38487001e00545558de902ea03cc53d9193027244545778abf0a9a41ea056c80b0816020c00b83f70ea2031c0608561027627a4558915706561ef46598999132e268c5e188bd11be25bc18e8e83160620f46ea8ba103d20f1c1e683cb0fe21814056804302b617d41d2811883d30cac12a8ed1075a055c3db413b818e0304405840b010603e400b408387ee202c06383f9066a1fc414182c703d241645b784310032020a060c80b08160fdc3a88341018e003c4ee8aab157a1adc29887b9042226644cf8997134631546ca8b03107a035c09d8017082e0cac6ea85071aba3a0c06085691b061edc3c092948277202c1fc833502761fc433482a3050504ee0078aab07ee1d441fc833502ea271c1b28a7b01e604ec09a8aef0a9a363a0e9c1d3079a11020acc56117860562147cc55051e21fc5e186b703ba1194471832906d215fc1a390ec82b3237c2be81591f590a3e671828e80531d7c04a86dc804f00a4012802720b62742155c30113a10a9e55585a9155d0a861228a6685230fe43f7428f90fe0682144c5610c264342143c6b715790a1627582b685032afc54a8fa914dd09d62b0902284df16e439484b70d8e250a130c46f06b50976237811c84b733fc12d419586b20bbc0d786b1091e29720bac3f9066a271c1b2838701e5050e2b0848f1ef104963098ede823302cc0d1872281e7480407b8ccc803b27e43c88bac801f003c00e820d006e03d400380af00ab4a0410f401d803a003c01b8ab30f76267c59580af24cd00760078037003a015403080af06de032c6769135239903ae59980cb06dd029e20b83c90f7a029c4cc89a1060606542b48567117a20fc13e84ef0f19) (q (ReplayFast.packedGroup 6 0x1cf43d3408386461ef44d1883d132e2c0c4cf8d95133222140418089010e0f6c6a383488113383493a82e510f9021e3de89a1107e266446f835905de11743898c2b03fe1a545c68d5f087a2cca041c6090cfe067a02ac37f06da0c540ff901080670754066927506fe100418a80c50aa61a4a011c8bd075a05543de89a3107a11040ec811711250046009800f00aa00440198022808f0d744798683197900ce10e81bb0b560a2c077820d00c2011c04180f50d6a031c2b08061064600cc6098ea8806700cc191822b12fa258c46a80c7042602240438007178902261918963129223cc46a86070ac219640e6841f19861a441bd879b0f3a068c0808c6b13be168c23b8955117617ba043c6070ac2065422e835905de0c544ae887b035e1ac443a8931091e21942c084e501a63d4c178408380c201cc06340478b56031c2b080ef041a084c083821f064608841878083115623cc4be827104f2330c12680471082001c177855315dd020e1108c55178622147bd81ad0d420d3476181a10aee1b7a039c07301e9008e00880ef0046031c02a821d001e0834009806101ea06ec303856104260c8c115807500e625244dc8bf505de00cc0d0819512b6050a019cfd7177a00ca039c3230015008e02a8011001e004c03081bb00e622ac479894912fa031c10e81bb0c0e15841068323004601d606d83dd1f91008e10e80c70376181c5fa89b901de158410980070296035c2ff819f05de0754011823280e7031c10e86070ac208345e182891dd615ec0778885018e15840198fcf06d101c655f8abd13ba0054072406d868e2f52035cbc305122dfc147406988961494471405b8712046c1a6401180aa031c007805b00220a9c0348561015101a60098061064602ac02dc01300aa01840638011064602b402a800f0516041c0098061157a29ec35b80151d7d004606380110026015403085610f7a0aac4cc832311c613c43de89a1107e265c58189991786158402d8acf0c0e06d47fb89b91d060c745fa8ec506fe100418a88731ea606e202dc5611ca50046009805500c2031c00789dd15762aac55e805b00221ef202dcabd0d6e0c8c57540559016015402bc5a700e50156063801f056a001c00980610646003c0dd856101de0834109801901ea002c4c4888f1116235449488c7112225cc18882890286058401981a1035e129c17781b3034604040d583790bee095c0ad403384460f6c682401f803e00644058033005342740148d828067169c40589bc803f0064405909d1b06007c014c20313f9007e84e84151016360c332801300c227e42a385f90f7d00762b08e648033202c05c801d223a199417e8d82802700a4009800f0032300c145808701ea0a3410f8251041a001c4b0827e803300a400980c7001e06ec2b08007056a0064019817b011a0b6c447888b12f622444b9801f043a181c07a80ef04261e0c5aa879f0d020512019c02901ea001c07780130b4e003c10680c707f20cd4019828b25561e0c72e821f00960e1c88b83651e7a03b411680a102d602f2019c80b0816020a00cc0290026003c0dd820d05520064046801f043a12dc083821f02f6105c15a800701de084c063806d061e0b241e683cb006623cc4be84dc8067169c063856118aa237c36d86dd19c604c42bb848d042a12c42ce855d181d0076405801d0171004e014805501ea031c019817b011a003c0dd80131806087430386d30ac2083400386bd00162624207888b129224a44b989b90afa1e0c0588e2d0e92016c06884eb053a0d6a02ac029002600cc04680c7001e06ec601821d0c0e15841068089125224cc5e18055169a2c0c5ce88bb107a252410f89b902f6105c0e9800704263b441e580570d8a01c45d083a500d6046202bc2130ef2035202ac00f005206ec0098c03041a08740638bc3129226e4499883d006605ec20b86070426059c04581c5027e05c40ea844124ea110a019c029002601a407a8029041a001c35e878300aa031c19a83f9001e00a40dd801318060874303856104761c6c4e380cb01ee15f45b78d151251004e01480ef00ea03d435a80c7001e06ec00f821d0c0e15841068013011a0b6c005888b0f62103c4aa894712f6258c4b98897091a26e40bd841701de03d435a827f0f06095c02b816c802700a400f807501ea03bc003820d0f06397410f8033066a0fe43da92ab0026206c17a809d011d004e744841100261b44259810d0b4901d601482b5000e031c00781bb003e087430380ef0ac20834109801902f6023420b8075043e0b240a5806d07961b640628123129a251c4a98d9509ae20f43c286e4818b195c0f2406d861e05ec20b8ed1137e23cc14e829700da3bf203ac20d02f6105c04680c70c0e15841098107027e075403a80e303a2349c0e0848f129213a445e88df12de05140c8816280eb12dc06385610caa196460f80fb018a01d46578b890f02091c1bb88d5178625bc0c680d4818b42a440385fd0865006625b800f07f20cd406280dd0b82006440d842f05ea1e4c82c8209216d00662e0833507f212dc0638e89045e1674367810921521c941048e9716de271c0c2801881bb0cd411e82e6818b0cd425b810704be1ed436680c50b4a06f440d40c5814a02f416a8d42803f202c2058083003e42743328cab17c9030694080f4806700a407a838701de) (ReplayFast.packedGroup 6 0x20340228029002a015c00ec0150f7e00040308fc10cca105442985f8802b000403080c7008e1eec4cc899f1346315446f896f1b2a2cac46e801d0b520c8c55e8011153a2afc00a8e83166a21fc3c7801e803b011c3dd89991cc20184063801d00e1011e03080c7159e279455d8ad10646158435a88e3131222344b18955118e25c46b68b47063e29747eb8161040a338c68088c91f9a242c45a81af1d560a7a022c001101a024c019c00107be37a440685b3115208fc3bd881b025638dc0ce401f834a007a014c00d0001007e02e8384803316bc74181691aba15a430140178c661ed2008c0111579004e195856102ae03f406780ba80232a3422c90ea801f32cc55f4001800200440098061001e007c1068017003205ec20b83c9018e06ec10e86070646158410981f101ea01cc35e80468033003c106801300c2031c1cf803301ea0c8c0dd85610426001c03986bd0f0623544c4888b00120c4446389731d5238b400c83db0562341200cc4e70e26068420f88b31fda0de200bc0170031007e009800100220184007801f0516169c02286c7096e1ca478987210f2223a417d8d9e803300644058028808b0c8c14585a7018e01142d48abf0f0643fc05b90250e6e012c2548c90808b2aec5688561196500ce000800f002e0a2c1228010802f004440583fc801347043a4400180260184063800f000206ec2b08323041a002430380750426005c0bd83c9082e3f2475a80d3006623544798949117e09545fa831510ea040c41040338792181c2b08bc3117a237c03283ab052e0a7414d81450cae199a00bc00100260184063800f037608340048011073e1584191860700ea084c36980331f92036406980170d7a1b0c36280f50802011446a894913722fd402a4045864615841098bc3110a01142bd8d050d42121c1088e27043d005e19185610c0e00cc7e480d3000e084c445888d0f62005c4b988f5129623444dc8bf51a0a06dc1588217083a0a1439140338ac20c8c303807504260f6c00b86c30d8a011443c88d511e625244dc8bf50066008c7758929126622ec4688ec300f6155427386950bea10e4059837a80f706bc10581b306b2227c1bc824d044d01162b08bc311be3bac2be837f02b6221c6af40178ac20c8c30380750426223444787b11f3624e44a589310e3226e45fa8eeb0afa015461581af09ce357a004c001041a0874405801107fa05ec20b866b078e031c00980610646003c0dd8561001203d435e888b04da06fc4b980db01610026000801904390006000801300c2004436980c7001e005c33d87bd1332267c5e18d9516560024555826315661584762857b1c9a1e0c68083271ebe0982021c6c10047100402a40098026018400b80c7001200040078abf0026018400b87bd133222140118b97134220fc4cb8b03133e2cac6ca80110da6031c1888abf1c9a3a0c3c191150ad2030c31c88c90c12066a011c0130646018200bc0010026018400880c7001e005c5558aaf1566158440583fd15361efc192867c802f00040098061018e003c00b8abb15a215848cd40178086031c2b08011101619ac1e383fd002633b403087bd1f5226645e1888511c60a241a580d30022202c33583c700260ff467680610f7a2664442834903ee0aac0638017082e008a021c011101619ac1e380c707fa004c6768061001e277454e87bd1666105c4cc8997134622f4581883d07560eb44108043197a0a740a981110045000600780c70026018400c87bd13322f0c0228b7f0ac2268441f89971606000455782631fee3b141918bf5063a3a0c200805500cf1964033868e80ab21cc1ac810303710006063801300c201140008009836a034c3de8999134220fc4cb8b03064626e43038bc31fee2dfc2b08e83063a10041bf8873110e040c4108fb9018a0562000c01300c20c8c06387bd13322f0c0228b7f051215844d1883d132e2c0c46f8885063a000403d807d083e073c1bd81b7034604040514001808a031c2b0801300c21ef44cc831d06463a0c4718bc316fe0a244cf8d9511be015427487850c72000476285ed06da07fc29a4001818e2dfc00980610512158400886d30c1e00240f6857f00020dfa02ac01300c20c8c06387bd13323a0c5e18b7f0512265c581899f1b2a01540698ec51666181430783c707b61fcc0d0875120220bba022c00f1556006400980610f7a266444280110d8e0c8c022817107ba07141a4821119910116030832315562aec4ee86c7018e029c54e80830a660e2c25d89f9008a066439492c0808b1eac0638323157627743de89a1107e265c581899f1b2a26644b788df008a195c5fa855309d21e142f086930c721e9c3a780e9087607e41bc404586462aec4ee87bd134620f44cb8b03133e36544cc896f018e021c0228d410541011619187bd134620f44cb8b03133e36543048045033e09ec5c687a70eb20b940bc40878f56031c32a85e50112201c177878103fe1d1a041c3230f7a26647418aab13ba268c41e899716061bfc18e808300f6107c66192a306f20c3c08087b681070c8c4ee80a70f7a266419188e3134220fc4cf8d95110a020c32b827d0aa61e1434989ab1fd21e9c15d843d0691020e3de89990646238c4d0883f133e365446f8083010e17b434784e70e821cfc08587a0810f1ef44d1883d133e3654022827b171a)))) (q (q (ReplayFast.packedGroup 6 0x1932044c0010729021e000815c810700041c9407d8002342a03dc0011ce101de000910080eb000413240738002090a038c001183501b600089f480d700040ed406580022ada02ec0011531016e00081ca80af0004539405580022b0a029c00115bd012e0008ad4808f000456d404580022a1a014c001155100760008019003a2b5c56d87bb134620f45498999180a3db44f480c7003e203c0d7804515622bec88782f90052265c5818885000616c45f086650b3603ec85d84a906fa33dc812825105750116000801d15b62a4c3dd8999190a2a8c2148fc10053000400e8adb0052031a019c00115b62ba4567401d8002006401980c7003a2b7c6ff8ad0803b000403080c700660064001856d003a2b5400087bb133231547eb88dd133e36544b788df0d6a4424880922707f633ea00ec0190f76266462a88dd00c2031c001856d180a0072019c0030032018401987bb133e2cac01cc6650b621be2019c0010cf615b456f89ed0a71008e3b887db05721b7200cc001018e006456d802300532b3c013c60b1b31006603080c7000615b43dd899918aa301444280270032007676e8626803300043dd899918aa22140138061000615b40118ad5003a000413587bb134220fc4cf8d95133231540639109209e440436e8d1304361ebc00c810714e5007600087bb1332315400e40258002442200ec01d00c1008e4ed8002803f1dac30a91b2803b3624543400d8bbe1d32001c00d01de000c00081db0376031c07a86b50eca062c000802503b5000e000800d000608740dd80ef03b61d9430d87d9135e24b40c580c71fee00040ed8323004604fc3b2821d0c361f644d780110462232c43d8221003a007a001c00d0376062c001800101de076c3b28323056a054200fc2211d3e3b0c1b4401187ca088c7ee400d8002007c0068abb157a2b0c6ff80c6801b0004006801f002227a456d90f1159e2a4c56b85a91a56093c2ac89991786301477587dd11420d140f680c7002b1584034401180720784063400d800200345618abd151a4374555801f0f76266462a8c8500220e52006c01f001a0004014400d8072007c0198015051616a4083800c8073000400f835713322b5401980c70b5201aa019c00115323c8c548401f803e2af40008ac3151a277433d8538803f007c0008adb018e1844884800123662b6a00fc0c700c20784000904f003d00961918150802b1ef44cc8bc3110a30147e8802518aa009c00a40258f5a0092014cadb21e2418c5674015802a1ef2006c9e5001a29fa012c7ab0d761ae4029805a80470f9c31280db251900861f38d7502fa2cca00fc0c70ac20b7200ac99903ba1ee44cc8c051fa231542ac91e103421194575832906d201b45d8400fa40a1f82006c2210f76266462a8c05110a07747e88d7320823b0c0d083690dbd000e0018af8800300540068001001e087c0c5801f0766008c07781eb02f608846c483c70ded007e00781bb018e158401080010a4e062c191800d043e07ac0998b691792101407a851d0e52007a011c00107e607aa010c00f0376031c2b0800f01de062c191800d1f1e087a00fc6f318621bf200ec6bb0db9005600a801d0001003600a8001001a007620181ea801b005400e80011032062c063800d1f82024c20a827700e60c8c46a837b01f6133a00ec0150316000410e80c7001a03d400383230d7a1e0c00e83b30a4e06ec0f586050ac22f241f9888d131213ec49c8971025a38b200ec0150002003407a8783018e1af40c58323000e08740778033037615843038009111a262451e8fd5052624e44b884a9090e123c716812d09c6077c81c401580020054007840316ea422414182cd03c6264c2e4880d0a8a3f043328d8310a627f429e80770072169200ac00f000242240c780c7002a0f145ba8091003e1ed414c801c803f1ecc3769144803b0004007818f018e1ed419c84af090a0e842a183ba802b003c0008b752112377416882cd066e063c201880d001a00543ff8853047e16944e78587191e447a00ac81b0cf210ac8b1400f80022034030801d00520054293860513260ecc06384350042008c05b81b50b52158401280db01b2034c3de8999132e2684581883f001e195400f400f818e2fd44018415001d007e2d48bf5003d008e53f8ad1157615845b440218002203467684290769007e3478067076e075c7dc889310e2040a00ec015003a000429389930766169c145838d017e051c707401d8002203403087bd003a214c40184150bf1003e5e188e3001e3fdc2bd8eeb08e6019c1bc81fd00450076000880d002a264c293881b08560ed418b82d70caa00a430283b300c2031c4cc899f132e26844428b2b160620fc5cb801d0ac215a42b38abb157e019c6808bf5023900764d0883f132e2c0c4cc88df000210d400e8bf50d1e071c2348467071a0f1c1f9825300ce3c840078c99076d00767268ad0802b00540008545101a3f0404986651b06007442989fd0b4e09a200ac001005200541ef87511cc2007c4068267008a169c0d8823f17921dec40d87f1059a0b1c21582ff0042119c3c08207025204d46378f4f0952121c10740458052398400f87bf133e2cac0228ad7205e467a022c01f00c200043df899918aa17ec01488dd12de237c4cf801507be1d442b68e61018e2f347128ebf0446086c064401f8002) (q (ReplayFast.packedGroup 6 0x44dc30b86150c0a315446e899f16563654000867b002207bc1c880431ede2bb40f68ab3098e1ad41958c3e8087003c46e8aa515462a6c62b86b5178a3094011887706bd00fe000801d9026024a000c043005200fc02b80a700a61f044d0883f132e2c0c4cc804b00da031c00e80550ac2181c0008bf5019e0cac225806900ce01742108314803b01bc06384a3015e3d242d9801d144a02a2037c0530f82268441f89971606267c595899918aa031c04c832b0ad2159c023804b00da031c2d9805f0b1618145fa8067023a026a02fc48700ed010e01f80c700be0a2c3de80431331017e02f80c7002b02bc00e801480bf031c3dd899900be010e602804280bf1eec4cc8c5500be2b4456787651a9e2d8452e405f980a3804063403f807e010402f8003051a01d202fc03f0082012c01480c700be000c14a8074807f010401f80c70f7626644cb8c05160638042564063800603c405a40438eaa006a01fc003018e00fc14a828d01121eec4cc8c05226e18440214061834e015202fc0550ac216a404c405d8656391c1bd80ff0281010e5558dcb1575010601d800280631d543dd91b31332182c6028aaf10722a82017c999180a006a010c12f15a1007e1ec87de802b000c2518f49002a0dba00ec0031e9214841714015915e181405640118006171434f400f8682000e00e800f002206ec0c5806b041a031c308860101b204fc00182450029004600f80038022000c4ed8014803b018400e87bb0086005200fc037002b003c0638031002a01ac109820d04e603d4191801f000606ec36981fb0c2204544d789b1136a18045a186bf0d82235c6ca883d01a60db4200889900421b0402e8227032e0104017405d9af63344020c789036500863b5876d0711007e0188015064603d4035800f04e6083410980c7003e00841cf875501462bec35e8783135e22346fa8965010a15a418688c91fda018c45b4021802a01ac00780af0495007e0188015064603d4035800f04e6083410980c7002203bc5f086b50eca2bf407d89af1362235c4b28fdd111a3654662821b0ad2159c5e284010365005601080c7003e01542b080150f75007e010801f0062014c3dd899f16560c8c0638999089625bc036804107b60f740508015119215a40ad836d03fe022a020c031064603ac00e402180621c5c00fc00f00ca2acc3dd899912de00c4642899f165630147b689d906460084063801f0073068445980278f061d5495c878f11920a7a00cc6b5201e2bb200ac99f1656014c01880a11a02319c3808d12801f003c2a2800f018e00540c5806b043a0044305875515d226bc49680190376158464f8245027d00660088037001f005407a8019018e00540c5806b09be05ec3aa8c8507aa1af44b1803903761584308800e8033005407a80c700d608743058019037615840c5804100d50066013801880831d5419187fc804f005410e80f5018e01ac11a806f043d006600a80f50316000c008801909be05ea00cc06b190a258c01c4015802a006413780150082009c00c803705161ef4021c99716061ca43638f13096e1e4c390881b0085006e574801a8087091c5ed9084804f0054122801880372d2455d4015802a137c00d805d00520c94063801b00a61eec4cf8b2b002a19946808cb3095215842cd85b100a9006e00d84df0029006e018801b0f76266464291cc8037007400a826b018e33b40138091015e006c140402799da10d43dd801f004226644cf8c05110a36545958f6d17321e3c3aa87830a59006e1c681e70e6e006c09b4015802a009c02980a70f72267c5958043222a0112021c02700ba005405387b913322f0c02b801d0096031c7fb8078804f005421a8043004e2a444f28ad114fe3eec53587bb0646311c4288b071332267c4cb8021180a2cac581837d01fe03f40b78cb711921afc1bf81ed0ed61f6428189aa8087005400e86d304d6031c020802713ca2b4453587bb003e0c8c4cc899f132e112c0108c05110a2cac5818f6d041607b40d7889f0086089c351837e8087095c464837d01fe1e9200ac043002a011487d80528087005421a80c70082009c4f28ad114fe3eec3dd801f10a20c8c5838c471332267c4cb802108962cac581820b00be0df4476890f035205bc212870b00fe12aa013c027018d00560208015003a012c05c80530f76268441f8997160626640638323089601b408780bb00aa15843038ec511c62fd40338042817702bc00e40b98b5201e60578054802b0104063801d00f202e44f28ad10f76007c1918999004230147b681ed017a005405d8458802b18447628014817716dc05d40bd86460084063801f13ca1eec4cc8c051eda017c48381ed17861b4c2d380bb08b2184409e80d3002902ee8748d590bba3d4205cc079018e02e405d4079808201e46238aa080f3031c03c80bb84721ef203cc01d0b5202bc03c8c50817300742d480af08b102ce308866f0fb102c63058aba80f301e454640ad8ea246ca055c763034218543ec407980aa321454e4011803a03bc0c580c70006004407a81c300f100460358765043a031c76e89af002226a445d89b112e6365443d82130ada489c61283fb14b90006000815e815300041e840a780020c6204cc001013101e600080788147000415e40a1800216ea04ec001167d02460008de0811f0004827408b8002) (ReplayFast.packedGroup 6 0x15c029801b00aa16b400a80650f7600444cc899f1342268c4b78d95165630bc41e80a10d7a2c3c006863904b21c4c045874f23f607fa00dc003000200fc3da808906dd005600280530002000c03380450142025a002c001018e000c00b803f002a006c3dd89991786301400283c70136032c07b8061086227e474a84cf051600c44f580868037005400b8001000600fc3da80990112164c6bb809a802b000426f801b0006000406384df0029003600b8001007e072420f86eb08820f1c065809a8007031c0018047001a015400b80570b5a1ee44cc8bc30286268441f8c2f133e36544b78c55132e15840368001073e0044012808300ee35740fa848d0a2e0cbc3e1836d09622484159884100921e843d487850f0e155c18a860721bd00462b085ad02490036000800d0022276c02d89a480230034001804700a60044012807a8023000c023800d00a601943dd899f165636544cc896f18aa00041cf826b004a028431c8b0f16aa2d9412b8fed24b20172006c001007e00bc015800109be000c02380530d6a005c05387b9133e2cac0068045014232da006c0290001000e00b8021018e000c1548755002219ec2a287bb1a8a26644cf89a3236605fc62a8c051b2a20f43088615013a00ec5338abd07c202ac006830f180200f2006c755002e008400182a9018e00442a28d45236602741f087bb1332301462a803b0c222af4027889f0a620a1c4b7899500ba01440f9800c800700040108017007e00b4001826b047a02143da4003800200843aa91b30c0a00fc01180032001008e063875523661eec4cc896f180a31544cb8023006500b60008021007e00bc015c429011e00ac4e58003009500ae017803f005601e43da40238d6e008a010c0c70042000401f87551cc23bfc3dd91b3078e26644cf861118aa365405b802d00e2084436e8236805b008400080c70eaa46cc3dd899f1656182c26f9120804300041cf8021018e00b43aa8eff0f7646cc0bf8999133e184404e861512de2cac4ee8abf07c200e2016c001002e00fc017802b00fe03dc02140238c2e185436e8023001e07d40f9800d131100863aa826b000200a400b8001007e1ed435980c70f7646cc4cc89970c0a182c30a861718aa30144b78b030fb6008433285b120024aac751402191ba2abc0108acf07c21b740b08062805300fc3da80c700560244034807f0da20fd40b54017802e00b4014824500e500b60498029802e010403287bb1332267c4d18c551b2a20f40148045004a01f457787810a9a010400b8065061e011c00080c7164e0c1402d85bd0cca201c20a89f9088a071c354802d00a6109c0b9854a805b267452e85010082005c032830f00da00041cf8e6f02ee01ba014c025018e09ac02080170f76268c41e899f165636544cb8999008e01940368001007e004c02a85610052041c029402998aa1ad45e28b6514ba2624016848d065a115c200889f0366025402e4017800200a400b86650771005e014867b0082005c0638025013e46cc3dd8611013a26644cf89dd14f630146ca8aef024233fa04fc107018e005c014867b008200948d987bb0c2202740518999133e277455e8abf180a3654595809e8147010430886150c2e02744ee8abd0736207c55f8999133e265c67d8c55180a36545958b0300462f14031c1af001e06cc283402980c60914014409f978a21da031c09f00c61eec4cf80b716561204890409f812600a2031c0630053005c00dc01b018d005e01280288007005c001404d809a000a04dc18900050266082800281270a340014091909e000a047c4510005022625e8002810b0cfc001407f97de000a03cc8db0005003e007835e80eb0b5400140718492000a037c00f0a1d01a671d800280cf38140014061985a000a02fcd8b00050176007822480970dac001404386ce000a01fc335000500be1f6800280570e040014029800603c49268f5080371d545d1801a802700ac00140018006000401f86c7018e00bc014806d048a00dc39484b71e26015c15280550e421e043de8561048e0cac4cc899f132e0c7446f8e8300263654581840100e2391c1ff871d0ae6011410084e906161d4429a8494807f00bc02387bb133200a4000832b007e010c0018c55018e00bc000804b0ac201544ed805f0099012e014832b011e238a021c0c70386027c02a403f8006315401f808f00ee238c243856f219a015201fc0a713b60aa200fc617003d00ee45280e680631844058402f80621d54063802f236618443e3809c8063031c017800113b600c2017c001005e000c01d82a9018e1d542a28010805f000c000803b0f76266460280030b662e4c6ac869e802300bc3de4001802200fc02b802900a600040638043009609d402a404b800619942dc89570b3618fc254838f009602bc1b784a3097a0904825404b9b4a011a021c053018e007402a85ad0656018201fc003000216f4332801100a600a402080c712ae0cac01f80550f7601d42b08999051a238c35a8046807f000c11480748023031c008803f19d213ca01fc011007e031c3dd8999180a41c400180b7130e001201fc011018e00fc3dd8999180a44dc308809d153a2bb455e403f802200043dd8999180a204c06385b9004a2d74302861116362afc2a68726802300443dd8999180a35647a44011818e00fc3dd8999180a))) (q (q (ReplayFast.packedGroup 4 0x35ec3308058801f00040058011001b000c000875500120304106400b800a00040018009041a03d407787650d6a031c005839f001a06ec308815112b21f64197832d091a26bc4d8845712ca36544b988b90f0618e4013400d8006000407787650012083407a87831cba087c005803f2556004c00685b10cca2f8475180a500ea049a006c001000603d43c180c701de1ad43b28014801700040018005018e03bc3b28009041a03d40bd808d15da0f3c20b8f9d003226bc4d889a924b621ec4b28d95173a2d945e283ab03e60e0a004c00101ea002400180010f061af43aa80c7002e003410f8cb704a2258c4b58719001e1ebc0058be109be03ec69a817a802f000400186bd043a003411a821e801f00043c186bd16d232dc04689630852023c4b781648013000c0008009043e03bc07a87830d7a1d540638cb7002a258c26f8c55180a25bc0bd903d003e44f410a856903250026000800304d603bc07a87830d7a1d54063801509be05ec046801d0376002c2b0896305b600247678fd5119226a414b848f003e003a00ac001000a000c10e860b043237c40c389590aa61554160400d8002000c3aa8067015e02340064011815e087a003c001000d00360a881ba800b0004109400380d600060018001007e47c40638003002e00041cf800500da) (ReplayFast.packedGroup 3 0x26a42b0817b09ae14d414e800f0aae060448f81ab011a053a007c003000a031c32c8514801b002486587930019002e063800300120004003800b03760ad40a88781001e2694008869b00b5004606380070006158403f84290292201c32a80b2801f0004046400d8012000400180c7056a03bc00689db090e0874305895880170004003800b135e21ec3c080ef1c4a121c006c00913b6274c026400b8002000c06380ef1dba08744ed80098002000c002800f0376002c3698009041a03d43aa800d0d7a087c049813f018e158430881510fb20cbc19689af136226d44968973107a058471684eb09ce10041ad81b30b02)) (q (ReplayFast.packedGroup 2 0x3bc00681bb0ac218445ae8df112b226bc4d88501091a21ec6ca8973207a359c5aa835305b20acc00781f309d20e7c14f88b9116e00d4040820b08ae04040a680d110b9003e00180c7000e001400080ef001a06ec3088b5d135e21ec81e800b136236546b382b312e62d5416c82b512b212346f88501136a) (ReplayFast.packedGroup 1 0x1018e000c0048005006e06ec30885610e521b1c1228f13096e0a943c987211752121c02f8e9719050016003800300020014063800b056a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476231 : (runProg 6 (evenMask 217) (s2476231,get4 s2476231 0) p2476231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h52 h53 h56 h58 h59 h61 h64 h91 h100 h105 h107 h120 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u107 Z3037 107) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476231 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3439,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z991,Z4041,Z991,Z991⟩,(R u65 Z1679 65),Z2440⟩,⟨⟨(R u27 Z486 27),Z3633,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1163,(R u6 Z1918 6),Z2610⟩,⟨⟨Z656,Z3829,Z656,Z656⟩,Z1412,(R Z2142 u58 58),Z2806⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨Z860,Z3966,Z860,Z860⟩,(R u27 Z1545 27),Z2345⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3496,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1031,Z4082,Z1031,Z1031⟩,(R u100 Z1731 100),Z2471⟩,⟨⟨Z554,Z3691,Z554,Z554⟩,Z1216,(R u70 Z1951 70),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3863,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3990,Z894,Z894⟩,(R (R Z1610 u28 28) u64 64),Z2369⟩,⟨⟨(R u65 Z402 65),Z3546,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1827 100),(R u57 Z2503 57)⟩,⟨⟨Z576,Z3754,Z576,Z576⟩,Z1269,(R u71 Z1999 71),(R u53 Z2712 53)⟩,⟨⟨(R u71 Z730 71),Z3899,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R u107 (R u100 Z2258 100) 107),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3403,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z4016,Z931,Z931⟩,Z1634,(R u127 Z2411 127)⟩,⟨⟨Z446,Z3593,Z446,Z446⟩,⟨(R u7 Z1122 7),Z4165,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1851 100),(R Z2566 u58 58)⟩,⟨⟨Z618,Z3784,Z618,Z618⟩,Z1309,(R u57 Z2070 57),(R u53 Z2761 53)⟩,⟨⟨Z772,Z3921,Z772,Z772⟩,Z1496,Z2283,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 Z3291 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2331⟩,⟨⟨(R u71 Z308 71),Z3446,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z4049,Z999,Z999⟩,Z1698,Z2453⟩,⟨⟨(R u107 Z507 107),Z3642,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1174,(R u6 Z1924 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3833,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2161,(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3322,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z870,Z3974,Z870,Z870⟩,(R u127 Z1564 127),Z2356⟩,⟨⟨Z368,Z3508,Z368,Z368⟩,⟨(R (R Z1053 u69 69) u117 117),Z4088,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1746,Z2483⟩,⟨⟨Z559,Z3707,Z559,Z559⟩,(R u57 Z1226 57),(R u7 Z1967 7),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z703 7),Z3873,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1449,Z2235,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3372,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u27 Z900 27),Z3998,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1614,Z2376⟩,⟨⟨(R Z417 u105 105),Z3564,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z4134,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1833 100),(R u121 Z2522 121)⟩,⟨⟨Z580,Z3759,Z580,Z580⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2004 71),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z745,Z3903,Z745,Z745⟩,Z1482,Z2262,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z950 u91 91),Z4023,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1638,(R u127 Z2416 127)⟩,⟨⟨Z454,Z3608,Z454,Z454⟩,Z1132,(R u53 Z1866 53),Z2571⟩,⟨⟨(R Z627 u69 69),Z3791,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R u57 Z2083 57),(R u56 Z2766 56)⟩,⟨⟨Z786,Z3925,Z786,Z786⟩,Z1502,Z2291,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3297 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3954,Z845,Z845⟩,Z1532,Z2335⟩,⟨⟨(R u71 Z312 71),Z3460,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4055,Z1003,Z1003⟩,(R Z1715 u36 36),(R Z2459 u64 64)⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,Z1184,(R u70 Z1938 70),Z2623⟩,⟨⟨(R u70 Z676 70),Z3840,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,(R (R Z2167 u105 105) u122 122),(R u127 Z2849 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3327,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3980,Z876,Z876⟩,(R u127 Z1576 127),Z2360⟩,⟨⟨(R u1 Z377 1),Z3515,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z4095,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1775 100),Z2487⟩,⟨⟨Z563,Z3713,Z563,Z563⟩,(R u57 Z1234 57),(R u7 Z1976 7),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z714 71),Z3877,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),(R u107 Z2250 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3378,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z907 27),Z4002,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1622,Z2380⟩,⟨⟨Z428,Z3570,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4141,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1839 100),(R Z2537 u117 117)⟩,⟨⟨Z587,Z3763,Z587,Z587⟩,Z1296,(R u56 Z2014 56),Z2753⟩,⟨⟨Z752,Z3907,Z752,Z752⟩,Z1486,(R u100 Z2266 100),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3422,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z4029,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u1 Z1647 1),(R u107 Z2421 107)⟩,⟨⟨Z463,Z3614,Z463,Z463⟩,(R u71 Z1146 71),Z1883,Z2586⟩,⟨⟨Z633,Z3805,Z633,Z633⟩,(R u27 Z1334 27),Z2122,Z2771⟩,⟨⟨(R u1 Z795 1),Z3933,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R Z2299 u61 61),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z852,Z3962,Z852,Z852⟩,Z1536,Z2340⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3488,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1015,Z4061,Z1015,Z1015⟩,(R u100 Z1722 100),Z2464⟩,⟨⟨(R Z550 u28 28),Z3670,(R Z550 u28 28),(R Z550 u28 28)⟩,Z1200,(R u70 Z1946 70),Z2632⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,(R Z1424 u91 91),(R u107 Z2214 107),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3984,Z884,Z884⟩,Z1590,Z2365⟩,⟨⟨(R u1 Z385 1),Z3524,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4114,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,(R u57 Z2496 57)⟩,⟨⟨Z567,Z3737,Z567,Z567⟩,(R u121 Z1252 121),(R u71 Z1991 71),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z723 71),Z3895,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R u107 (R u100 Z2254 100) 107),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3385,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z916 27),Z4010,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1628,Z2386⟩,⟨⟨Z437,Z3577,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4150,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1847 100),Z2560⟩,⟨⟨(R Z601 u5 5),Z3778,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1301,(R u100 Z2038 100),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨Z761,Z3913,Z761,Z761⟩,Z1491,Z2276,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3433,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z4035,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u1 Z1655 1),(R u127 (R u107 Z2427 107) 127)⟩,⟨⟨Z472,Z3618,Z472,Z472⟩,(R u71 Z1153 71),(R (R Z1903 u69 69) u117 117),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3823,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2135,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u1 Z804 1),Z3940,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2304,(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3441,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,Z4042,Z992,Z992⟩,(R u65 Z1682 65),Z2442⟩,⟨⟨(R Z496 u43 43),Z3635,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u56 Z1167 56),(R u6 Z1920 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,(R Z2143 u58 58),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3967,Z863,Z863⟩,(R u27 Z1546 27),Z2346⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3500,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4083,Z1032,Z1032⟩,(R u100 Z1733 100),Z2473⟩,⟨⟨Z555,Z3696,Z555,Z555⟩,(R u57 (R u27 Z1220 27) 57),Z1958,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3864,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,(R (R u107 Z2221 107) u123 123),(R u56 (R Z2882 u52 52) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3993,Z895,Z895⟩,(R Z1611 u64 64),Z2371⟩,⟨⟨(R u65 Z405 65),Z3547,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1828 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,Z1274,(R u71 Z2000 71),(R u53 Z2713 53)⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),(R u107 Z2259 107),Z3096⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3405,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z4018,Z937,Z937⟩,Z1635,(R u107 Z2413 107)⟩,⟨⟨Z450,Z3596,Z450,Z450⟩,(R u7 Z1127 7),Z1852,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z619,Z3786,Z619,Z619⟩,Z1312,(R u57 Z2072 57),(R u53 Z2762 53)⟩,⟨⟨Z775,Z3922,Z775,Z775⟩,Z1497,Z2285,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u127 Z3293 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3951,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1526,Z2332⟩,⟨⟨(R u71 Z309 71),Z3451,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z4050,Z1000,Z1000⟩,Z1699,(R Z2456 u64 64)⟩,⟨⟨(R u107 Z513 107),Z3644,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u56 Z1176 56),(R u6 Z1925 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3835,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R (R Z2164 u105 105) u122 122),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3323,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3975,Z872,Z872⟩,(R u127 Z1569 127),Z2357⟩,⟨⟨(R u1 Z370 1),Z3509,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4091,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R (R Z1768 u36 36) u43 43),Z2484⟩,⟨⟨Z560,Z3708,Z560,Z560⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1968 7),Z2677⟩,⟨⟨(R u7 Z704 7),Z3874,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),Z2236,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3373,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z902,Z3999,Z902,Z902⟩,Z1616,Z2377⟩,⟨⟨Z421,Z3566,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4137,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1834 100),(R u121 Z2523 121)⟩,⟨⟨Z583,Z3760,Z583,Z583⟩,(R (R Z1292 u28 28) u58 58),Z2005,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z746,Z3904,Z746,Z746⟩,Z1483,(R u100 Z2263 100),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3413,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z4024,Z951,Z951⟩,Z1639,(R u127 Z2418 127)⟩,⟨⟨Z457,Z3610,Z457,Z457⟩,(R u71 Z1139 71),(R u53 Z1869 53),Z2573⟩,⟨⟨(R Z628 u69 69),Z3792,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R Z2086 u43 43),(R u56 Z2767 56)⟩,⟨⟨Z787,Z3926,Z787,Z787⟩,Z1506,Z2294,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3300 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3957,Z847,Z847⟩,Z1533,Z2336⟩,⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,(R Z1716 u36 36),(R Z2460 u64 64)⟩,⟨⟨Z529,Z3663,Z529,Z529⟩,Z1190,(R u70 Z1940 70),Z2624⟩,⟨⟨(R u70 Z677 70),Z3841,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R (R Z2168 u105 105) u122 122),(R u127 Z2850 127)⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨Z878,Z3981,Z878,Z878⟩,(R Z1581 u91 91),Z2361⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4096,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 (R u100 Z1777 100) 107),Z2488⟩,⟨⟨Z564,Z3715,Z564,Z564⟩,(R u57 Z1235 57),(R u7 Z1977 7),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z717 71),Z3878,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1455,(R u107 (R u100 Z2251 100) 107),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3380,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z909 27),Z4003,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1623,Z2381⟩,⟨⟨Z431,Z3572,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4144,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1841 100),Z2541⟩,⟨⟨Z590,Z3764,Z590,Z590⟩,Z1297,(R u56 Z2019 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨Z755,Z3908,Z755,Z755⟩,Z1487,(R u100 Z2267 100),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3424,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z974 u52 52),Z4030,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1649 1),(R u127 Z2422 127)⟩,⟨⟨Z466,Z3615,Z466,Z466⟩,(R u71 Z1148 71),Z1889,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3806,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1336 27),Z2126,Z2796⟩,⟨⟨(R u1 Z798 1),Z3934,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,(R Z2300 u61 61),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3963,Z854,Z854⟩,Z1537,Z2341⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3489,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u53 Z1019 53),Z4077,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1725,Z2465⟩,⟨⟨(R Z551 u28 28),Z3672,(R Z551 u28 28),(R Z551 u28 28)⟩,(R Z1212 u120 120),(R u70 Z1947 70),Z2636⟩,⟨⟨(R u7 Z688 7),Z3860,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1425 u91 91),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3987,Z886,Z886⟩,Z1595,Z2366⟩,⟨⟨Z391,Z3528,Z391,Z391⟩,⟨(R u6 Z1076 6),Z4115,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1786 107),(R u57 Z2497 57)⟩,⟨⟨Z569,Z3739,Z569,Z569⟩,(R u121 Z1260 121),(R u71 Z1993 71),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z726 71),Z3896,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u107 Z2255 107),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3386,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z4011,Z921,Z921⟩,Z1629,(R (R Z2407 u43 43) u63 63)⟩,⟨⟨Z440,Z3579,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4151,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1848 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3780,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,(R u100 Z2042 100),(R u53 Z2758 53)⟩,⟨⟨Z763,Z3914,Z763,Z763⟩,Z1492,Z2277,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3434,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z4037,Z980,Z980⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨Z474,Z3619,Z474,Z474⟩,(R u71 Z1155 71),Z1905,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3826,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2138 u58 58),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u1 Z806 1),Z3941,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,Z2311,(R u127 Z3247 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R Z3261 u125 125) 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z826 65),Z3946,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1522,Z2329⟩,⟨⟨(R u71 Z302 71),Z3443,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z997,Z4045,Z997,Z997⟩,(R Z1687 u105 105),Z2444⟩,⟨⟨Z501,Z3639,Z501,Z501⟩,Z1168,(R u6 Z1921 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3831,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,Z2154,(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,Z3968,Z866,Z866⟩,(R Z1558 u63 63),Z2348⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3501,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z4084,Z1035,Z1035⟩,Z1736,Z2475⟩,⟨⟨Z556,Z3699,Z556,Z556⟩,(R u57 Z1223 57),(R u7 Z1962 7),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3866,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1436,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z896,Z3994,Z896,Z896⟩,(R (R Z1612 u28 28) u64 64),Z2372⟩,⟨⟨(R u65 Z408 65),Z3550,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4132,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1829 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,Z1275,(R u71 Z2002 71),(R u53 Z2719 53)⟩,⟨⟨Z735,Z3901,Z735,Z735⟩,(R Z1480 u125 125),(R u100 Z2260 100),Z3097⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3408,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z945 u91 91),Z4019,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1636,(R u127 (R u107 Z2414 107) 127)⟩,⟨⟨Z451,Z3601,Z451,Z451⟩,(R u7 Z1129 7),Z1857,Z2568⟩,⟨⟨Z622,Z3787,Z622,Z622⟩,(R Z1317 u122 122),(R u57 Z2074 57),(R u56 Z2764 56)⟩,⟨⟨Z777,Z3923,Z777,Z777⟩,Z1499,Z2287,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3294 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z837 65),Z3952,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1528,Z2333⟩,⟨⟨(R u71 Z310 71),Z3452,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z4052,Z1001,Z1001⟩,Z1701,Z2457⟩,⟨⟨(R Z521 u91 91),Z3645,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u56 Z1178 56),Z1926,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3837,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,(R Z2165 u105 105),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3325,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3976,Z873,Z873⟩,(R u127 Z1570 127),Z2358⟩,⟨⟨(R u1 Z373 1),Z3510,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z4093,Z1057,Z1057⟩,(R u100 Z1773 100),Z2485⟩,⟨⟨Z561,Z3710,Z561,Z561⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1973 7),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),Z2239,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z188,Z3375,Z188,Z188⟩,⟨(R u27 Z903 27),Z4000,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1617,Z2378⟩,⟨⟨Z424,Z3568,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4138,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1835 100),(R u121 Z2528 121)⟩,⟨⟨Z584,Z3761,Z584,Z584⟩,(R (R Z1293 u28 28) u58 58),Z2011,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z749,Z3905,Z749,Z749⟩,Z1484,(R u100 Z2264 100),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z4025,Z952,Z952⟩,Z1640,(R u107 Z2419 107)⟩,⟨⟨Z459,Z3611,Z459,Z459⟩,(R u71 Z1142 71),(R Z1874 u5 5),Z2574⟩,⟨⟨(R Z630 u69 69),Z3801,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1321 u122 122),Z2117,(R u56 Z2768 56)⟩,⟨⟨Z789,Z3927,Z789,Z789⟩,Z1508,(R Z2297 u61 61),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3302,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3958,Z849,Z849⟩,Z1534,Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u53 Z1008 53),Z4057,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u100 Z1720 100),(R Z2461 u64 64)⟩,⟨⟨Z534,Z3665,Z534,Z534⟩,Z1191,(R u70 Z1941 70),Z2626⟩,⟨⟨(R u70 Z679 70),Z3854,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1422 u91 91),(R Z2169 u122 122),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3982,Z880,Z880⟩,Z1587,Z2362⟩,⟨⟨(R u1 Z382 1),Z3519,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z4099,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1778 100),(R u57 Z2490 57)⟩,⟨⟨Z565,Z3733,Z565,Z565⟩,(R u121 Z1249 121),(R u7 Z1978 7),Z2688⟩,⟨⟨(R u71 Z720 71),Z3879,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R u107 Z2252 107),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3382,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z911,Z4004,Z911,Z911⟩,Z1625,Z2382⟩,⟨⟨Z433,Z3574,Z433,Z433⟩,⟨Z1105,Z4145,Z1105,Z1105⟩,(R u100 Z1845 100),Z2548⟩,⟨⟨Z596,Z3775,Z596,Z596⟩,Z1298,(R u56 Z2025 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z758,Z3911,Z758,Z758⟩,Z1488,Z2268,Z3158⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3425,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z975 u28 28) u52 52),Z4032,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u1 Z1650 1),(R u127 Z2424 127)⟩,⟨⟨Z468,Z3616,Z468,Z468⟩,(R u71 Z1150 71),(R (R Z1901 u69 69) u117 117),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3808,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1339 27),Z2130,Z2797⟩,⟨⟨(R u1 Z800 1),Z3935,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,(R Z2301 u61 61),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3316 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,Z3964,Z856,Z856⟩,(R u27 Z1539 27),Z2342⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3491,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u53 Z1022 53),Z4079,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1727,Z2467⟩,⟨⟨(R Z552 u28 28),Z3674,(R Z552 u28 28),(R Z552 u28 28)⟩,(R Z1213 u120 120),(R u70 Z1949 70),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3861,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1426 u91 91),(R u107 (R Z2218 u105 105) 107),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3988,Z889,Z889⟩,Z1601,Z2367⟩,⟨⟨(R u65 Z396 65),Z3539,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1789 107),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z574,Z3741,Z574,Z574⟩,(R u121 Z1261 121),(R u71 Z1994 71),(R u53 Z2701 53)⟩,⟨⟨(R u71 Z727 71),Z3897,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1476 u125 125),(R u107 Z2256 107),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3388,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z4012,Z925,Z925⟩,Z1631,(R (R Z2408 u43 43) u63 63)⟩,⟨⟨Z442,Z3589,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4155,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1849 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z613,Z3782,Z613,Z613⟩,Z1306,(R u100 Z2048 100),(R u53 Z2759 53)⟩,⟨⟨Z769,Z3917,Z769,Z769⟩,Z1493,Z2278,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3436,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨(R u27 Z477 27),Z3620,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1156 71),(R u6 Z1909 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3827,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2140 u58 58),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u1 Z808 1),Z3942,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,(R (R Z2323 u105 105) u125 125),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z3947,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1523,Z2330⟩,⟨⟨(R u71 Z303 71),Z3445,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z4046,Z998,Z998⟩,Z1693,Z2450⟩,⟨⟨(R u107 Z504 107),Z3641,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u56 Z1172 56),(R u6 Z1923 6),(R Z2617 u52 52)⟩,⟨⟨(R u70 Z667 70),Z3832,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2156,(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3973,Z868,Z868⟩,Z1562,Z2351⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3505,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4087,Z1041,Z1041⟩,Z1744,Z2482⟩,⟨⟨Z558,Z3706,Z558,Z558⟩,(R u57 Z1225 57),(R u7 Z1965 7),Z2675⟩,⟨⟨(R u7 Z701 7),Z3868,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1445,Z2223,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3357,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z898,Z3997,Z898,Z898⟩,(R (R Z1613 u28 28) u64 64),Z2374⟩,⟨⟨(R u65 Z411 65),Z3563,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4133,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1831 100),(R u121 Z2516 121)⟩,⟨⟨Z579,Z3758,Z579,Z579⟩,Z1277,(R u71 Z2003 71),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,Z1481,Z2261,Z3098⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3410,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z949 u91 91),Z4021,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1637,(R u107 Z2415 107)⟩,⟨⟨Z453,Z3602,Z453,Z453⟩,(R u7 Z1130 7),(R u53 Z1860 53),Z2570⟩,⟨⟨Z625,Z3789,Z625,Z625⟩,(R Z1318 u122 122),(R u57 Z2081 57),(R u56 Z2765 56)⟩,⟨⟨Z784,Z3924,Z784,Z784⟩,Z1500,Z2289,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3296 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,Z3953,Z840,Z840⟩,Z1531,Z2334⟩,⟨⟨(R u71 Z311 71),Z3456,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4054,Z1002,Z1002⟩,Z1710,(R Z2458 u64 64)⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,(R u56 Z1181 56),(R u70 Z1935 70),Z2621⟩,⟨⟨(R u70 Z674 70),Z3839,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1419,(R (R Z2166 u105 105) u122 122),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3326,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3979,Z875,Z875⟩,(R u127 Z1575 127),Z2359⟩,⟨⟨(R u1 Z376 1),Z3512,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z4094,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u107 (R u100 Z1774 100) 107),Z2486⟩,⟨⟨Z562,Z3712,Z562,Z562⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1974 7),Z2682⟩,⟨⟨Z709,Z3876,Z709,Z709⟩,(R Z1453 u61 61),Z2242,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z905,Z4001,Z905,Z905⟩,Z1620,Z2379⟩,⟨⟨Z425,Z3569,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4140,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1837 100),(R u121 Z2529 121)⟩,⟨⟨Z586,Z3762,Z586,Z586⟩,(R (R Z1295 u28 28) u58 58),Z2013,(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z751,Z3906,Z751,Z751⟩,Z1485,Z2265,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z4026,Z963,Z963⟩,(R u1 Z1644 1),(R u127 (R u107 Z2420 107) 127)⟩,⟨⟨Z460,Z3613,Z460,Z460⟩,(R u71 Z1144 71),Z1880,Z2577⟩,⟨⟨(R Z632 u69 69),Z3803,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1333 27),Z2119,Z2770⟩,⟨⟨Z792,Z3928,Z792,Z792⟩,Z1509,Z2298,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3303,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,Z3961,Z850,Z850⟩,(R u27 Z1535 27),Z2339⟩,⟨⟨Z315,Z3486,Z315,Z315⟩,⟨(R u53 Z1013 53),Z4060,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1721 100),Z2462⟩,⟨⟨(R Z548 u28 28),Z3668,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1194,(R u70 Z1944 70),Z2627⟩,⟨⟨Z682,Z3858,Z682,Z682⟩,(R Z1423 u91 91),(R u107 Z2201 107),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3983,Z882,Z882⟩,Z1589,Z2363⟩,⟨⟨(R u1 Z383 1),Z3521,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4100,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 (R u100 Z1780 100) 107),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z566,Z3735,Z566,Z566⟩,(R u121 Z1251 121),(R u71 Z1988 71),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,(R u107 Z2253 107),Z3052⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3384,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u27 Z913 27),Z4009,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1626,Z2384⟩,⟨⟨Z434,Z3575,Z434,Z434⟩,⟨Z1110,Z4147,Z1110,Z1110⟩,(R u100 Z1846 100),Z2551⟩,⟨⟨Z599,Z3776,Z599,Z599⟩,Z1300,(R Z2033 u36 36),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z760,Z3912,Z760,Z760⟩,Z1490,(R u100 Z2269 100),Z3178⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3432,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z4034,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u1 Z1653 1),(R u127 (R u107 Z2425 107) 127)⟩,⟨⟨Z469,Z3617,Z469,Z469⟩,(R u71 Z1152 71),(R (R Z1902 u69 69) u117 117),Z2590⟩,⟨⟨(R u6 Z647 6),Z3809,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1343 27) u28 28),Z2132,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u1 Z802 1),Z3936,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R Z2302 u61 61),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3965,Z858,Z858⟩,(R u27 Z1540 27),Z2343⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3495,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z4081,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1730 100),Z2469⟩,⟨⟨(R Z553 u28 28),Z3690,(R Z553 u28 28),(R Z553 u28 28)⟩,(R Z1214 u120 120),(R u70 Z1950 70),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3862,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3989,Z892,Z892⟩,(R (R Z1609 u28 28) u64 64),Z2368⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z4117,Z1079,Z1079⟩,(R u100 Z1826 100),(R u57 Z2502 57)⟩,⟨⟨Z575,Z3746,Z575,Z575⟩,(R Z1263 u91 91),(R u71 Z1997 71),(R u53 Z2706 53)⟩,⟨⟨(R u71 Z729 71),Z3898,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1477 u125 125),(R u107 (R u100 Z2257 100) 107),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3390,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z4015,Z928,Z928⟩,Z1633,(R u107 Z2409 107)⟩,⟨⟨Z443,Z3591,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4156,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1850 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z616,Z3783,Z616,Z616⟩,Z1307,(R Z2061 u120 120),(R u53 Z2760 53)⟩,⟨⟨Z771,Z3918,Z771,Z771⟩,Z1494,Z2281,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3437,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z4040,Z986,Z986⟩,(R u65 Z1676 65),Z2439⟩,⟨⟨(R u27 Z480 27),Z3632,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1158,(R u6 Z1912 6),Z2594⟩,⟨⟨(R u6 Z653 6),Z3828,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2141 u58 58),(R Z2804 u117 117)⟩,⟨⟨Z814,Z3943,Z814,Z814⟩,Z1518,(R (R Z2325 u105 105) u125 125),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476231 ok2476231)
