import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298226494919463764140) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 3359083) (lf 6644097059) (lf 6644097059)) (lf 9224227824150620029082) (lf 47834326425623)) (node (node (lf 9961593105864873607174) (lf 16577781975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 15301910628) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 12839352759550854397980)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 15435874321) (lf 12819226791) (lf 12819226791)) (lf 56630151028807) (lf 6913024035)) (node (node (lf 1946378261) (lf 3522869) (lf 1946378261) (lf 1946378261)) (node (lf 3825524759) (lf 125357211287616) (lf 3825524759) (lf 3825524759)) (lf 7449862223) (lf 1925227))) (node (node (node (lf 1089541) (lf 132507192090831) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 3473779) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311925) (lf 9076770979996205891734)) (node (node (lf 1187977) (lf 16846250171) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 11274616839) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 139103053717709)) (node (node (lf 963857191810515078) (lf 3260687) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751766697) (lf 117657945423896) (lf 106114751766697) (lf 106114751766697)) (lf 5436416071) (lf 59930162520101)) (node (node (lf 12684861589) (lf 3408193) (lf 12684861589) (lf 12684861589)) (node (lf 3825541145) (lf 119860995244116) (lf 3825541145) (lf 3825541145)) (lf 12396716465226540220432) (lf 131407546245323))) (node (node (node (lf 1368199) (lf 141303419363565) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 3441021) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557138605) (lf 52233044189211)) (node (node (lf 14161191059) (lf 1153060609606779068) (lf 14161191059) (lf 14161191059)) (node (lf 4094009381) (lf 15301640199) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 122610245099679)) (node (node (lf 119307817394325) (lf 3162395) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840803) (lf 126455112319016) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 61029808365607)) (node (node (lf 10805829783) (lf 3260753) (lf 10805829783) (lf 10805829783)) (node (lf 101716973658265) (lf 128657491050586) (lf 101716973658265) (lf 101716973658265)) (lf 14430150867) (lf 68727060930667))) (node (node (node (lf 1417361) (lf 811059) (lf 1417361) (lf 1417361)) (node (lf 1035923583015338118) (lf 11275378728) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4362592315) (lf 122610245001371)) (node (node (lf 83418980840616371454885892) (lf 17249018097) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 12080021521) (lf 3288719399) (lf 3288719399)) (lf 46734412161093) (lf 14832771233)) (node (node (lf 10404369013426501156891) (lf 3375401) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608667668) (lf 138550545711156) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 8121098343)) (node (node (lf 10805829789) (lf 3178845) (lf 10805829789) (lf 10805829789)) (node (lf 11584834534455804051498) (lf 136355548954736) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12544200348022960848916) (lf 139104127639781)))) (node (node (node (node (lf 548883) (lf 7584211051) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3539307) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 1540278906820018198)) (node (node (lf 1302663) (lf 141303956299961) (lf 1302663) (lf 1302663)) (node (lf 828759099802173576) (lf 15704563818) (lf 828759099802173576) (lf 828759099802173576)) (lf 11806208975238779568176) (lf 16980353243)) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 16107044881) (lf 1450033) (lf 1450033)) (lf 98531217785703672605851654) (lf 15504023779)) (node (node (lf 4093911069) (lf 3473719) (lf 4093911069) (lf 4093911069)) (node (lf 1396149973103820822) (lf 136352327729216) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14966989007) (lf 59930565173323))) (node (node (node (lf 565253) (lf 131407411994831) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 3375481) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 136903762043093)) (node (node (lf 1204243) (lf 68726792364093) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 12482723847) (lf 129205167022243) (lf 129205167022243)) (lf 106115557105825) (lf 6376087639)) (node (node (lf 10330320810210796666888) (lf 3490067) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7084346957107568115856) (lf 128653061865496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 6778560549)) (node (node (lf 1302559) (lf 3342661) (lf 1302559) (lf 1302559)) (node (lf 35737953542169) (lf 131955623329876) (lf 35737953542169) (lf 35737953542169)) (lf 16174948557) (lf 130307900137643))) (node (node (node (lf 79791760605864921497911300) (lf 141303419363505) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154452519) (lf 3383707) (lf 3154452519) (lf 3154452519)) (lf 139101174472861) (lf 52232909905995)) (node (node (lf 12013756563) (lf 901214) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 15704342535) (lf 11611234469) (lf 11611234469)) (lf 14161584323) (lf 17248805085)) (node (node (lf 7969714099905612644488) (lf 3178785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148170899) (lf 138549740404776) (lf 12148170899) (lf 12148170899)) (lf 1053955576194228418) (lf 135805726941351)) (node (node (lf 12819095707) (lf 3490133) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184553) (lf 126459138850916) (lf 136902151184553) (lf 136902151184553)) (lf 14698602707) (lf 68726792478797))) (node (node (node (lf 1417373) (lf 2023651) (lf 1417373) (lf 1417373)) (node (lf 2751782949) (lf 12483338298) (lf 2751782949) (lf 2751782949)) (lf 4362592287) (lf 9224371956933029675162)) (node (node (lf 99516339626131) (lf 1157563659344281792) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 12885426193) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 999920078052524192)) (node (node (lf 102814874558611) (lf 3195179) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 117660227125306) (lf 103915996995733) (lf 103915996995733)) (lf 15906513101) (lf 8121016361)) (node (node (lf 106113677893785) (lf 3162463) (lf 106113677893785) (lf 106113677893785)) (lf 11584834533905444192282) (lf 121510330785941) (lf 139104127639725)))) (node (node (node (node (lf 1597573) (lf 7449960551) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3285391) (lf 12013854883) (lf 12013854883)) (lf 68723839311931) (lf 122610110881991)) (node (node (lf 1695903) (lf 140754200477880) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 16644087928) (lf 58827831894059) (lf 58827831894059)) (lf 11806208974138999439392) (lf 121510733455517)) (node (node (lf 84023517438318590189256710) (lf 3195149) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446957) (lf 16912449553) (lf 62126769446957) (lf 62126769446957)) (lf 127008023044291) (lf 15772475619)) (node (node (lf 6241624093) (lf 3391803) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 14630469704) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 61030076604459))) (node (node (node (lf 1613957) (lf 1080995317913600174) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 3473785) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187757) (lf 136903762043033)) (node (node (lf 5570207763) (lf 1711436585126035516) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 589831) (lf 1417261) (lf 1417261)) (lf 7121298999747529801888) (lf 6376054815)) (node (node (lf 10330428900450345582600) (lf 3277077) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466419) (lf 98967321215016) (lf 1466419) (lf 1466419)) (lf 12175328513094859710530) (lf 130307497435301)) (node (node (lf 6375612447) (lf 3457353) (lf 6375612447) (lf 6375612447)) (node (lf 66524279119897) (lf 125358687682646) (lf 66524279119897) (lf 66524279119897)) (lf 6107603027) (lf 9224444023324234498250))) (node (node (node (lf 368657) (lf 132507057660081) (lf 368657) (lf 368657)) (node (lf 88859811084653856798556166) (lf 1106053) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697964) (lf 12765561280206010400794)) (node (node (lf 46730922074131) (lf 7382745150) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 16643981319) (lf 12685025453) (lf 12685025453)) (lf 15235342531) (lf 14967054497)) (node (node (lf 7969822190145161560200) (lf 3424547) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 1071983720075411622)) (node (node (lf 14966841503) (lf 3424599) (lf 14966841503) (lf 14966841503)) (node (lf 1116998273120764072) (lf 138553766936676) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14698569875) (lf 68727060930605))) (node (node (node (lf 253969) (lf 2056403) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 1089608) (lf 101716168335525) (lf 101716168335525)) (lf 516143) (lf 1810525)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 14227767313) (lf 7449600047) (lf 7449600047)) (lf 954875284410613892) (lf 1153042465383121056)) (node (node (lf 120407194820755) (lf 3178801) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 128655343566906) (lf 101716973625493) (lf 101716973625493)) (lf 8707854109071898132676) (lf 7584129065)) (node (node (lf 7084274890716363292816) (lf 3514795) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399648923) (lf 990910679573217476) (lf 139104396091597)))) (node (node (node (node (lf 1335443) (lf 7449927759) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 3482023) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 122609976533143)) (node (node (lf 139273) (lf 16980599019) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 1105937) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 16980353237)) (node (node (lf 118208171532435) (lf 3326221) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849709) (lf 102264782405656) (lf 132503030849709) (lf 132503030849709)) (lf 1035945575395639430) (lf 15772442787)) (node (node (lf 14832345243) (lf 3195197) (lf 14832345243) (lf 14832345243)) (node (lf 8120639541) (lf 16107044936) (lf 8120639541) (lf 8120639541)) (lf 8781650092566125297862) (lf 13355938164705535279146))) (node (node (node (lf 319495) (lf 7584211053) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665309) (lf 16711884953)) (node (node (lf 82814444134824463330082835) (lf 141304224653501) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234859) (lf 14362001415) (lf 7315234859) (lf 7315234859)) (lf 9445602264933327044768) (lf 14967070879)) (node (node (lf 101715631349911) (lf 3408153) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187603) (lf 116559507521576) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 1062975421309026468)) (node (node (lf 4228112407) (lf 3244363) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 136353804124246) (lf 66524279021593) (lf 66524279021593)) (lf 5839151171) (lf 9224435015574619766954))) (node (node (node (lf 368669) (lf 9445818464107209818288) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 1187973) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808193998979228) (lf 121510733439131)) (node (node (lf 46732801155093) (lf 141304224751809) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 10200743953) (lf 15906349229) (lf 15906349229)) (lf 1613893) (lf 14832836817)) (node (node (lf 50031738740763) (lf 3309861) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 126455917625396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497029) (lf 7584145509)) (node (node (lf 35736342732825) (lf 3359067) (lf 35736342732825) (lf 35736342732825)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (lf 51132995510293) (lf 132507057873125))) (node (node (node (lf 647175) (lf 1728691) (lf 647175) (lf 647175)) (node (lf 101716168335497) (lf 14362386518) (lf 101716168335497) (lf 101716168335497)) (lf 105565935583406) (lf 68725718605901)) (node (node (lf 7822122132367603810436) (lf 3293443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 14630469649) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 6778806339)) (node (node (lf 981871590655615122) (lf 3391797) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828761849185206420) (lf 12885491776) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989323) (lf 8121098313)) (node (node (lf 3422855203) (lf 3457381) (lf 3422855203) (lf 3422855203)) (lf 105015911211163) (lf 990909030104334484) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 548869) (lf 9298240007367613317292) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 3391851) (lf 6644129827) (lf 6644129827)) (lf 9224227824150619963546) (lf 52232641372183)) (node (node (lf 1302673) (lf 136356019618006) (lf 1302673) (lf 1302673)) (node (lf 828759099802173604) (lf 15435874309) (lf 828759099802173604) (lf 828759099802173604)) (lf 35738356260897) (lf 12839492372788972978204)) (node (node (lf 1677910035) (lf 3482023) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 15436226662) (lf 16040452263) (lf 16040452263)) (lf 56630687899719) (lf 7181459523)) (node (node (lf 4093878299) (lf 3359031) (lf 4093878299) (lf 4093878299)) (node (lf 4228276247) (lf 126456722931776) (lf 4228276247) (lf 4228276247)) (lf 100949364644900102929465414) (lf 61030211084387))) (node (node (node (lf 73733) (lf 132507192090799) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 3506547) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311917) (lf 9076798002144061472918)) (node (node (lf 1319057) (lf 16846119099) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 11275395112) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 139103053717661)) (node (node (lf 1253401) (lf 3293455) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 119856968712216) (lf 132503030833321) (lf 132503030833321)) (lf 4899512329) (lf 55531981545509)) (node (node (lf 14832345237) (lf 3440961) (lf 14832345237) (lf 14832345237)) (node (lf 8120639529) (lf 125358553464916) (lf 8120639529) (lf 8120639529)) (lf 14027448525) (lf 131407546245291))) (node (node (node (lf 1630343) (lf 132507192107217) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 3473789) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138589) (lf 51133398278219)) (node (node (lf 10403111059) (lf 1139548160517701820) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 15301927012) (lf 7315234853) (lf 7315234853)) (lf 6644392003) (lf 1004422578034032798)) (node (node (lf 119307280490633) (lf 3195163) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959840787) (lf 128654135607336) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 12819112095) (lf 3375445) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280873) (lf 131956025983066) (lf 136901614280873) (lf 136901614280873)) (lf 14698586323) (lf 68726792478821))) (node (node (node (lf 1679505) (lf 679987) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 12080021509) (lf 1384489) (lf 1384489)) (lf 4362592287) (lf 120410684874907)) (node (node (lf 86321931657363) (lf 141303956250817) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 12080783412) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 17248788641)) (node (node (lf 87421711769747) (lf 3408169) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447603) (lf 105565599039546) (lf 103916265447603) (lf 103916265447603)) (lf 15906480331) (lf 7584145481)) (node (node (lf 106113677910169) (lf 3195229) (lf 106113677910169) (lf 106113677910169)) (node (lf 11584834534455804051482) (lf 138554572243056) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1531274456545656852) (lf 130307900350669)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584211047) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3195245) (lf 12013838499) (lf 12013838499)) (lf 35738222026805) (lf 1540282755446259734)) (node (node (lf 1433735) (lf 136905775325369) (lf 1433735) (lf 1433735)) (node (lf 828759099802157192) (lf 16107044869) (lf 828759099802157192) (lf 828759099802157192)) (lf 11806208975238779568160) (lf 14832853149)) (node (node (lf 5838675991) (lf 3178761) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622121) (lf 16107315312) (lf 35737416622121) (lf 35737416622121)) (lf 98531217821735768159698950) (lf 15772459235)) (node (node (lf 6241394717) (lf 3506487) (lf 6241394717) (lf 6241394717)) (node (lf 1396146674166186006) (lf 138551351017536) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 16040730831) (lf 59930565173291))) (node (node (node (lf 1122437) (lf 131407411994799) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 3408249) (lf 99517145063587) (lf 99517145063587)) (lf 95507501207548606221221916) (lf 119311441764505)) (node (node (lf 1543675923) (lf 208915598770268) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 12483354682) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728433) (lf 6376087631)) (node (node (lf 10330428900450345598996) (lf 3522835) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855234388183685070992) (lf 131951596797976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 2214846491) (lf 3162439) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023605) (lf 136353669906516) (lf 66524816023605) (lf 66524816023605)) (lf 1080978823360118928) (lf 131407411962027))) (node (node (node (lf 684626317392527492) (lf 132507191877809) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6912548903) (lf 57349) (lf 6912548903) (lf 6912548903)) (lf 139100905971885) (lf 52232909905947)) (node (node (lf 7748434236364146507923) (lf 901182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 15704580202) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 14967087265)) (node (node (lf 7969822190145161576596) (lf 3211553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824099) (lf 102266661453876) (lf 12550824099) (lf 12550824099)) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 14966579355) (lf 3539285) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184537) (lf 128658162139236) (lf 136902151184537) (lf 136902151184537)) (lf 14430134467) (lf 68726792478765))) (node (node (node (lf 1679517) (lf 2023635) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 12885426181) (lf 26940786663433) (lf 26940786663433)) (lf 516155) (lf 9224371956933029609626)) (node (node (lf 117108525670547) (lf 3162371) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 12886089792) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 1153043565163249824)) (node (node (lf 120407060603027) (lf 3244331) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 119859250413626) (lf 99517816152213) (lf 99517816152213)) (lf 14832738501) (lf 6912811049)) (node (node (lf 10805813401) (lf 3277151) (lf 10805813401) (lf 10805813401)) (lf 105016045559979) (lf 121510599237829) (lf 139104396091621)))) (node (node (node (node (lf 1204359) (lf 61030076833871) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 3309935) (lf 12013887651) (lf 12013887651)) (lf 33539064504365) (lf 119311441649815)) (node (node (lf 1695919) (lf 1153058410315055288) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 16912449541) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 139103053766861)) (node (node (lf 87421443301523) (lf 3244301) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446953) (lf 16912621692) (lf 62126769446953) (lf 62126769446953)) (lf 127008023109831) (lf 15504007363)) (node (node (lf 10805813403) (lf 3440955) (lf 10805813403) (lf 10805813403)) (node (lf 4362543157) (lf 15301640264) (lf 4362543157) (lf 4362543157)) (lf 14966972615) (lf 58830516477995))) (node (node (node (lf 1105927) (lf 1080995317645164718) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 3506553) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187741) (lf 16711885013)) (node (node (lf 1812127763) (lf 1711436585126035516) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 1105992) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545776) (lf 12913148743045081579550)) (node (node (lf 88520954929301) (lf 3227927) (lf 88520954929301) (lf 88520954929301)) (node (lf 434227) (lf 102265856147496) (lf 434227) (lf 434227)) (lf 113813212455107) (lf 129757741859012)) (node (node (lf 2080595991) (lf 3539273) (lf 2080595991) (lf 2080595991)) (node (lf 35737953443865) (lf 126458199326806) (lf 35737953443865) (lf 35737953443865)) (lf 5704933443) (lf 9224444023324234498218))) (node (node (node (lf 630801) (lf 1153054011731837136) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 139269) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697948) (lf 12765570287405265141786)) (node (node (lf 46732801122323) (lf 7382745150) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 16644104312) (lf 15906250925) (lf 15906250925)) (lf 14161633475) (lf 17248805073)) (node (node (lf 1269787) (lf 3178789) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 117659824472116) (lf 33538661834773) (lf 33538661834773)) (lf 6241755211) (lf 1108012517094375590)) (node (node (lf 8191210140627843104918) (lf 3473751) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1116998273120764056) (lf 128658296356966) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 8043744303020015894674) (lf 68726792429645))) (node (node (node (lf 385041) (lf 2056371) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 14227767301) (lf 92919941079177) (lf 92919941079177)) (lf 516127) (lf 51133398294605)) (node (node (lf 117110136316053) (lf 3227907) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 14228267092) (lf 11879702699) (lf 11879702699)) (lf 1026932878448541828) (lf 1859683)) (node (node (lf 120409073901723) (lf 3211569) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 131953878499386) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 8121000009)) (node (node (lf 1335331) (lf 3260771) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 8117540287063797563540) (lf 139104396091565)))) (node (node (node (node (lf 1597587) (lf 7449927727) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 3359091) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 9076798002144061571270)) (node (node (lf 270353) (lf 16980599003) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 1187975) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389089) (lf 14832803997)) (node (node (lf 711652314142883974) (lf 3162383) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 105563317338136) (lf 106114751783081) (lf 106114751783081)) (lf 1035945575865442438) (lf 1876069)) (node (node (lf 10805813397) (lf 3277117) (lf 10805813397) (lf 10805813397)) (node (lf 4362543145) (lf 16643981384) (lf 4362543145) (lf 4362543145)) (lf 1712209) (lf 13355929156955920744490))) (node (node (node (lf 581639) (lf 62129856946225) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021045) (lf 1117012018962530456)) (node (node (lf 10134659219) (lf 139104127525053) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 14362402902) (lf 3288703013) (lf 3288703013)) (lf 9445602263833815416992) (lf 14967038159)) (node (node (lf 119309428007063) (lf 3424537) (lf 119309428007063) (lf 119309428007063)) (node (lf 483379) (lf 117659019165736) (lf 483379) (lf 483379)) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 6375596055) (lf 3342667) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703145) (lf 138552827412566) (lf 106115288703145) (lf 106115288703145)) (lf 5839151123) (lf 9224444022773874507946))) (node (node (node (lf 630829) (lf 1153054011731607728) (lf 630829) (lf 630829)) (node (lf 783718705347707014) (lf 10200743941) (lf 783718705347707014) (lf 783718705347707014)) (lf 1564735) (lf 121510733373595)) (node (node (lf 46732801187861) (lf 17249050865) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 10201735192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734143692867) (lf 17248788697)) (node (node (lf 50031738707987) (lf 3162407) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 128654940913716) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315628109) (lf 8121016421)) (node (node (lf 10625473221738958618640) (lf 3391835) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638710399003) (lf 131957099724906) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456545771588) (lf 139104396091627))) (node (node (node (lf 385055) (lf 1126035161941164210) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 14630469637) (lf 101716705222821) (lf 101716705222821)) (lf 105565935583390) (lf 68725718605853)) (node (node (lf 7822230218758660702340) (lf 3326211) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 14630920282) (lf 11745452199) (lf 11745452199)) (lf 47833655337027) (lf 6778806307)) (node (node (lf 981886983952621714) (lf 3424565) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846776247694688404) (lf 116561118134336) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731147) (lf 8121098281)) (node (node (lf 6644080675) (lf 3408231) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 990910679573102740) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 286727) (lf 1957999) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 3441003) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9224218816401005428890) (lf 1540282755446358086)) (node (node (lf 1433745) (lf 2039929) (lf 1433745) (lf 1433745)) (node (lf 792726454291169416) (lf 15436128358) (lf 792726454291169416) (lf 792726454291169416)) (lf 35738221944865) (lf 14832853205)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 15704342545) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 7181459491)) (node (node (lf 6241361947) (lf 3408183) (lf 6241361947) (lf 6241361947)) (node (lf 4228177943) (lf 128655746220096) (lf 4228177943) (lf 4228177943)) (lf 14027448523) (lf 61030211084363))) (node (node (node (lf 172037) (lf 132507192058063) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 3539315) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311901) (lf 9076798001593970114710)) (node (node (lf 1450129) (lf 1135045110511911098) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 12080021511) (lf 129204361715875) (lf 129204361715875)) (lf 106115557171377) (lf 9298154428528259072156)) (node (node (lf 18143619768341) (lf 3326223) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 125354526933016) (lf 132504104607917) (lf 132504104607917)) (lf 12101424440460528091144) (lf 7315693637)) (node (node (lf 14832607389) (lf 3522881) (lf 14832607389) (lf 14832607389)) (node (lf 8120639513) (lf 126458065109076) (lf 8120639513) (lf 8120639513)) (lf 132505178595533) (lf 130307900334251))) (node (node (node (lf 1122313) (lf 132507192107185) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 51133398278171)) (node (node (lf 12013723795) (lf 1153060608667254972) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 15435874311) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 14967087321)) (node (node (lf 119309428007061) (lf 3244315) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550840499) (lf 131952670539816) (lf 12550840499) (lf 12550840499)) (lf 129207314768067) (lf 131407143526567)) (node (node (lf 14966595743) (lf 3391829) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280857) (lf 136354072559706) (lf 136901614280857) (lf 136901614280857)) (lf 14295916739) (lf 59930565189709))) (node (node (node (lf 1286277) (lf 203416228479026) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 12080685108) (lf 26940786663461) (lf 26940786663461)) (lf 532543) (lf 9224371956933029675210)) (node (node (lf 99516071190675) (lf 17249018049) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 14564335777)) (node (node (lf 102815008792731) (lf 3457321) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740197) (lf 12482838586) (lf 101716973740197) (lf 101716973740197)) (lf 14027432133) (lf 7584145449)) (node (node (lf 10805829785) (lf 3277149) (lf 10805829785) (lf 10805829785)) (node (lf 11584834534455803985946) (lf 138555109113976) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311307530437) (lf 130307900350637)))) (node (node (node (node (lf 1204357) (lf 7584211023) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3309933) (lf 15235063971) (lf 15235063971)) (lf 35738222026797) (lf 12617996332616565440534)) (node (node (lf 1695879) (lf 141303956054201) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 16107217008) (lf 1400875) (lf 1400875)) (lf 11806208975238779502624) (lf 121510733455565)) (node (node (lf 5838659603) (lf 3227913) (lf 5838659603) (lf 5838659603)) (node (lf 62126769446959) (lf 16643981329) (lf 62126769446959) (lf 62126769446959)) (lf 118211393151171) (lf 15369789635)) (node (node (lf 4093878293) (lf 3522871) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103722518) (lf 14227767368) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 13893198023) (lf 61030076801099))) (node (node (node (lf 1220741) (lf 1080995317913796814) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 3424633) (lf 125905424130211) (lf 125905424130211)) (lf 95509714830349899919622172) (lf 16711885015)) (node (node (lf 1812111379) (lf 208915598770236) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 12885426183) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728417) (lf 6376087583)) (node (node (lf 10330428896601853558792) (lf 3178773) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827497320592) (lf 136349643374616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 130307497681093)) (node (node (lf 2214846487) (lf 3342663) (lf 2214846487) (lf 2214846487)) (node (lf 31339638497305) (lf 138552693194836) (lf 31339638497305) (lf 31339638497305)) (lf 1728595) (lf 131407411765419))) (node (node (node (lf 756683911430455428) (lf 141303419347153) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6912532515) (lf 1105925) (lf 6912532515) (lf 6912532515)) (lf 139100905971869) (lf 12765570287955625001034)) (node (node (lf 1220629) (lf 770110) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 16107044871) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 14967054545)) (node (node (lf 7969822186296669536392) (lf 3244321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824083) (lf 105565196386356) (lf 12550824083) (lf 12550824083)) (lf 1053962173398212802) (lf 1108016365720846534)) (node (node (lf 12819095703) (lf 3359063) (lf 12819095703) (lf 12819095703)) (node (lf 136901614182553) (lf 131956697071716) (lf 136901614182553) (lf 136901614182553)) (lf 14430134419) (lf 68727060930661))) (node (node (node (lf 1679533) (lf 2023603) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 12885991488) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228341807) (lf 9224362949183415074970)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 589841) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 1153043565163184288)) (node (node (lf 120409073885339) (lf 3260715) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447589) (lf 125356808634426) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 8121098341)) (node (node (lf 12953329821) (lf 3318163) (lf 12953329821) (lf 12953329821)) (lf 105016045559963) (lf 119311307415701) (lf 132507057823949)))) (node (node (node (node (lf 1335431) (lf 7449960527) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 3342703) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504349) (lf 122609976631495)) (node (node (lf 927837191354318982) (lf 136905708208312) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 16912523388) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421857) (lf 139103053766813)) (node (node (lf 118207768879251) (lf 3260685) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494582086001678942224) (lf 92369177608216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 963883583311200390) (lf 15504007331)) (node (node (lf 10537361557) (lf 3506491) (lf 10537361557) (lf 10537361557)) (node (lf 3825639465) (lf 15435874376) (lf 3825639465) (lf 3825639465)) (lf 16040714439) (lf 13355938164705535475786))) (node (node (node (lf 73735) (lf 1076488969238724782) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 14564368537)) (node (node (lf 3422773267) (lf 139105067180253) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 14227767303) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545760) (lf 14967070935)) (node (node (lf 84122774184073) (lf 3277079) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 105564391079976) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 129757741858980)) (node (node (lf 4228112411) (lf 3162443) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023593) (lf 128657222615126) (lf 66524816023593) (lf 66524816023593)) (lf 5704933395) (lf 8781713157805590528170))) (node (node (node (lf 237573) (lf 1153054011731837104) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 1187845) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401632412) (lf 122610379350219)) (node (node (lf 29139004497941) (lf 141304224751857) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 16912449543) (lf 12684992677) (lf 12684992677)) (lf 15235375299) (lf 14966988961)) (node (node (lf 32437673631771) (lf 3195173) (lf 32437673631771) (lf 32437673631771)) (node (lf 29140480991253) (lf 119858847760436) (lf 29140480991253) (lf 29140480991253)) (lf 7315497035) (lf 1108016365720617126)) (node (node (lf 1318945) (lf 3490135) (lf 1318945) (lf 1318945)) (node (lf 1116994424494424216) (lf 131956831289446) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1744981) (lf 68726792429613))) (node (node (node (lf 647185) (lf 1859795) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 14228168788) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405487) (lf 68725718605909)) (node (node (lf 117110136348821) (lf 3260675) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 14362001425) (lf 11879702695) (lf 11879702695)) (lf 1026937276495052932) (lf 6913040483)) (node (node (lf 120409073868947) (lf 3309873) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571364) (lf 136351925076026) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 8120999977)) (node (node (lf 2617548835) (lf 3391845) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 990910679573217428) (lf 139104127590605)))) (node (node (node (node (lf 1597603) (lf 110620845065368920025317422) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 3391859) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977645) (lf 8191327264458147414166)) (node (node (lf 401425) (lf 16980598971) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 10200743943) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 16980353229)) (node (node (lf 963853893275631750) (lf 3211535) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030849705) (lf 10201137176) (lf 132503030849705) (lf 132503030849705)) (lf 4899528773) (lf 6778806309)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 4362543129) (lf 16912449608) (lf 4362543129) (lf 4362543129)) (lf 62127843434569) (lf 13355938164155175485482))) (node (node (node (lf 1122439) (lf 7584210993) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 3391869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 1794139)) (node (node (lf 10403094675) (lf 1153060609606910172) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 14630469639) (lf 4094042157) (lf 4094042157)) (lf 1597507) (lf 14967038111)) (node (node (lf 88520954912905) (lf 3490073) (lf 88520954912905) (lf 88520954912905)) (node (lf 417827) (lf 119858042454056) (lf 417827) (lf 417827)) (lf 129207314784459) (lf 1892455)) (node (node (lf 6375858207) (lf 3440975) (lf 6375858207) (lf 6375858207)) (node (lf 106115288703129) (lf 125358956118106) (lf 106115288703129) (lf 106115288703129)) (lf 6107586627) (lf 1941613))) (node (node (node (lf 9887797121271134814212) (lf 1153054011597390000) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035920284480454790) (lf 10201636888) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4362592315) (lf 122610245066955)) (node (node (lf 83417800140907063963435012) (lf 141304224686273) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 11274616849) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 14832836769)) (node (node (lf 10404224882845128286226) (lf 3227943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 131953475846196) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 6913040457)) (node (node (lf 10625612834976808796176) (lf 3440987) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 34638576115755) (lf 136355146301546) (lf 34638576115755) (lf 34638576115755)) (lf 1531274456545771540) (lf 132507057873101))) (node (node (node (lf 647199) (lf 16712130791) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 14630821978) (lf 97318121808009) (lf 97318121808009)) (lf 105565935485086) (lf 68725718556749)) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 15301640209) (lf 12819226795) (lf 12819226795)) (lf 56629748359235) (lf 7181492323)) (node (node (lf 1286173) (lf 3473717) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 117660629778496) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 7583899689)) (node (node (lf 2886000675) (lf 3424615) (lf 2886000675) (lf 2886000675)) (lf 7010609527555859234970) (lf 1761367) (lf 8855504637150434525356))))) (node (node (node (node (node (lf 286739) (lf 62129856929895) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3457387) (lf 11208532131) (lf 11208532131)) (lf 9224227823600260169882) (lf 1540282755446358038)) (node (node (lf 1695889) (lf 25233924152) (lf 1695889) (lf 1695889)) (node (lf 828755251310133384) (lf 15704342533) (lf 828755251310133384) (lf 828755251310133384)) (lf 96716463925156082222497824) (lf 14832853197)) (node (node (lf 2080579607) (lf 3547567) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651750) (lf 15704662122) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 106993846205060452603936802)) (node (node (lf 2214830101) (lf 3424567) (lf 2214830101) (lf 2214830101)) (node (lf 1396149973103820838) (lf 131954281152576) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14027448519) (lf 61030211084331))) (node (node (node (lf 303109) (lf 132507192058031) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810925) (lf 14564384981)) (node (node (lf 1712273) (lf 2072701) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 12080701492) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171361) (lf 1826911)) (node (node (lf 31338296188951) (lf 3358995) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607913) (lf 126454038577176) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 7315693605)) (node (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953542185) (lf 128657088397396) (lf 35737953542185) (lf 35737953542185)) (lf 16174948559) (lf 138004616011947))) (node (node (node (lf 40134926082057) (lf 141303419363537) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 3539325) (lf 2751782947) (lf 2751782947)) (lf 139101174472877) (lf 51133398212635)) (node (node (lf 14161207443) (lf 7449862207) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 15436144742) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 14967087313)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 136350717116456) (lf 12148170915) (lf 12148170915)) (lf 981897982156300482) (lf 135805726941383)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (node (lf 106115288604825) (lf 138553095848026) (lf 106115288604825) (lf 106115288604825)) (lf 14295916691) (lf 59930565189677))) (node (node (node (lf 1417349) (lf 2056439) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 12482723845) (lf 22542605918217) (lf 22542605918217)) (lf 4362592303) (lf 8191345281055680184474)) (node (node (lf 117108257235091) (lf 17248952513) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 12483436602) (lf 3154468903) (lf 3154468903)) (lf 97926681079912863791333380) (lf 1153043565163249872)) (node (node (lf 120407194837147) (lf 3162411) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740181) (lf 116560715481146) (lf 101716973740181) (lf 101716973740181)) (lf 14832771277) (lf 8121016393)) (node (node (lf 12953329823) (lf 3342685) (lf 12953329823) (lf 12953329823)) (lf 11584825526706189451290) (lf 121510330785989) (lf 139104127639757)))) (node (node (node (node (lf 1335429) (lf 7584210991) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (lf 35738222026781) (lf 119311441748167)) (node (node (lf 1433759) (lf 140754200477912) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 16643981317) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238511067168) (lf 139103053766869)) (node (node (lf 5838725143) (lf 3178765) (lf 5838725143) (lf 5838725143)) (node (lf 35737416605737) (lf 16644186232) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173379) (lf 15369789603)) (node (node (lf 6241361941) (lf 3359035) (lf 6241361941) (lf 6241361941)) (node (lf 1396149972701069334) (lf 14362001480) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14966972619) (lf 61030076801067))) (node (node (node (lf 1351813) (lf 1080995317913796782) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187765) (lf 14564384921)) (node (node (lf 3422724115) (lf 208915598639164) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 12886007872) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115288670369) (lf 6376054863)) (node (node (lf 10330428900450345598984) (lf 3227925) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855301943827363070096) (lf 138548666662936) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 4228128799) (lf 3408201) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119913) (lf 119861129461846) (lf 66524279119913) (lf 66524279119913)) (lf 5839167571) (lf 129207851638955))) (node (node (node (lf 237585) (lf 141303419347121) (lf 237585) (lf 237585)) (node (lf 6912598055) (lf 1089543) (lf 6912598055) (lf 6912598055)) (lf 7084401006900703232156) (lf 12765570287955625000986)) (node (node (lf 29138736029715) (lf 7382745150) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 16107233392) (lf 11879686309) (lf 11879686309)) (lf 14161600707) (lf 17248805081)) (node (node (lf 7969822190145161576584) (lf 3277089) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 837768498751226002) (lf 12080185396) (lf 837768498751226002) (lf 837768498751226002)) (lf 1679437) (lf 1108016365720846502)) (node (node (lf 14966579351) (lf 3408215) (lf 14966579351) (lf 14966579351)) (node (lf 864792845361676440) (lf 136354743648356) (lf 864792845361676440) (lf 864792845361676440)) (lf 14698569923) (lf 68727060930637))) (node (node (node (lf 918828892453732484) (lf 2056419) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 589829) (lf 97318121824421) (lf 97318121824421)) (lf 4228341791) (lf 9224371956382669815962)) (node (node (lf 99516339658901) (lf 3195139) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 1187912) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 1153043564894748832)) (node (node (lf 102815008776339) (lf 3309867) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 126456320278586) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 7584129097)) (node (node (lf 12953329817) (lf 3342687) (lf 12953329817) (lf 12953329817)) (lf 103916399648939) (lf 121510330671253) (lf 132507057823917)))) (node (node (node (node (lf 1597575) (lf 7449960495) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 3457393) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 118211661586583)) (node (node (lf 1187857) (lf 140754200232120) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 1187847) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744829) (lf 14832804045)) (node (node (lf 118208171548823) (lf 3293453) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 98966247473176) (lf 106114751783085) (lf 106114751783085)) (lf 1035941177349128326) (lf 15772442819)) (node (node (lf 12684861595) (lf 3522875) (lf 12684861595) (lf 12684861595)) (node (lf 3825639449) (lf 15704342600) (lf 3825639449) (lf 3825639449)) (lf 16040845519) (lf 13355938164705535475754))) (node (node (node (lf 188423) (lf 1974385) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 136903762026649)) (node (node (lf 5570256915) (lf 141304224653533) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 14228185172) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595480224) (lf 14967070927)) (node (node (lf 101715094462613) (lf 3375385) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 11274879016) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 125909249589412)) (node (node (lf 6375596059) (lf 3195211) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023577) (lf 131955757547606) (lf 66524816023577) (lf 66524816023577)) (lf 6107619411) (lf 9224444023324234301610))) (node (node (node (lf 630789) (lf 1085498367919390896) (lf 630789) (lf 630789)) (node (lf 127005338443943) (lf 1089553) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 121510733439179)) (node (node (lf 46731190542357) (lf 17249050873) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 16912539772) (lf 15906218149) (lf 15906218149)) (lf 8338874188302428700867) (lf 17248805025)) (node (node (lf 50031738724379) (lf 3227941) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638464533) (lf 125356405981236) (lf 31339638464533) (lf 31339638464533)) (lf 6241755205) (lf 9076870067985174806694)) (node (node (lf 35736342749209) (lf 3539287) (lf 35736342749209) (lf 35736342749209)) (node (lf 1116998273120665752) (lf 136354877866086) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 51132995624981) (lf 110016382146554406048989228))) (node (node (node (lf 253959) (lf 1859763) (lf 253959) (lf 253959)) (node (lf 97318121824393) (lf 14362001413) (lf 97318121824393) (lf 97318121824393)) (lf 106115691405471) (lf 51133398294557)) (node (node (lf 6641530511650192507012) (lf 3285391) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 14362484822) (lf 12819243183) (lf 12819243183)) (lf 1026937276964839556) (lf 7181475939)) (node (node (lf 837756402579759250) (lf 3375413) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571348) (lf 138550948364346) (lf 846777897163571348) (lf 846777897163571348)) (lf 5302214727) (lf 6778593321)) (node (node (lf 2885984291) (lf 3424613) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 972894631594852500) (lf 139104127590573)))) (node (node (node (node (lf 873787397950718084) (lf 132507192090855) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 3424627) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977629) (lf 9076798002144061571222)) (node (node (lf 663569) (lf 16846250203) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 10201653272) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 16980353181)) (node (node (lf 963857191877664902) (lf 3244303) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132504104607919) (lf 116558433779736) (lf 132504104607919) (lf 132504104607919)) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 14832378013) (lf 3375425) (lf 14832378013) (lf 14832378013)) (node (lf 8120705081) (lf 117661971955796) (lf 8120705081) (lf 8120705081)) (lf 62127843418185) (lf 138004750246123))) (node (node (node (lf 1237127) (lf 13577312605488510795824) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 3416479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021021) (lf 52233044189259)) (node (node (lf 12013707411) (lf 1153060609606910140) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 14630838362) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 122610245099727)) (node (node (lf 101715631349909) (lf 3522841) (lf 101715631349909) (lf 101715631349909)) (node (lf 417811) (lf 125355600674856) (lf 417811) (lf 417811)) (lf 120410416439491) (lf 7449927719)) (node (node (lf 10805829787) (lf 3178833) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184565) (lf 126458467762266) (lf 136902151184565) (lf 136902151184565)) (lf 6107586579) (lf 62129722712165))) (node (node (node (lf 1286289) (lf 811091) (lf 1286289) (lf 1286289)) (node (lf 1035923583082487942) (lf 11274616837) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738356244511) (lf 122610245066907)) (node (node (lf 83418980732527781374738436) (lf 17249050817) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 11275477032) (lf 3288719403) (lf 3288719403)) (lf 55531042021443) (lf 17248788689)) (node (node (lf 10404368998033204142098) (lf 3309863) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 136351522422836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 6913040425)) (node (node (lf 106113677910173) (lf 3490139) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576115739) (lf 138554169589866) (lf 34638576115739) (lf 34638576115739)) (lf 1531270608053633044) (lf 132507057873069))) (node (node (node (lf 647215) (lf 16712130775) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 15301640197) (lf 101716168319113) (lf 101716168319113)) (lf 105015844126878) (lf 68725718556701)) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 15302008932) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 6913024067)) (node (node (lf 2214830107) (lf 3506485) (lf 2214830107) (lf 2214830107)) (node (lf 4228325399) (lf 119859653066816) (lf 4228325399) (lf 4228325399)) (lf 7449731143) (lf 8120770601)) (node (node (lf 3422871587) (lf 3457383) (lf 3422871587) (lf 3422871587)) (lf 9224227824150620029098) (lf 52232641470487) (lf 9298240007368015970476))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c449c88ff12f2320a69fc3bf112534d601280231a6934f654781311a7724f44828a33110d34ce51f89789a4b049c01280231a4a0e04098893d120a28cc6994c83804e00946414d33991a34ca69cc5df12c616b453d8d2f8d6a187a692cd2f024e04046928391074a2a3c43f862d112527d651f89f49a6f1fcc0374d2f824e00940118d2f070234d6098893d120a28cc4728d33910e2a3a697c127020234ba698c9f1127934be69283a511ca2a3a692c029004a008c0988937127224f448488ff120a260c4e28a331a4934b643f8c5a8003000453b4d2b90221d0a694c9831492267a691c9011459250651b89409a3328b451789a280030e740938101005200940118131126e24e449e890911fe24144c189c51466348c22d80011a4923c60e8847c8003116c49d8901134606cc68c8a9308b6015452980011496122c247841105c205744a188f1123a0204693c8cd0b02232a691c93d120a28cc49c88ff138a24dc4848983020200a40128d2308ca34964668387110e1a9c4318a8f0bbe21fc62d8a729a0310ec6804d2383660e1468c8a93127624044d1815300aa294c0008a4b0916123c204842108220b845318a6702ba0d144a1840111e2228448e8a87010220544654d19927a2414519893b1202268c68c8887151e348643f8d1f8c5a223a68ec08102be247468dca391285346624788cb11b620f45454d1788b6233268ac80d1191344e19384b8824f042c0934d1184da297a687c6a91199341e013802508420d844bc8d0712f5343640788ca9a1700a40128cfe9a1327144e38d0791fe24044d08a411196122441d88ac9a0b17c443888bc9a0713bc0374d01913a100267fc5af0bbd33f620888ae99f7240c4b24cf990ca25dc5248a1a99ef1afc2a1866e99eb13a42f84cf38fee01ba678c3c91121327648389ca824f049c23281b3193933be35388c899db0c9c25b4cdd8d4222f266cca3f1479327602a8a53000207744a488ed128211ac0ae4c8d90fe18b44b0c8e5111d049e53b8cd9151e3274093810112c131be314889498d318a4449496380520094637496190fe338c5318cdd14be32345418961070e218c4b18a6b077e22444718a6f0efa2a2a4b1c87f0052009c012802318d209b44b188ff138a177c5398ceb999e316a4b0c87f004e008c4c1890912c209b46348a6b11960efc41e889111c62a2a674c3bf1121339e2e0862099cb20e44554ce3804e0094199835d070e3386607897699bf226c3344cdd90fe18b466f833319b9337e43f8027004a0e1c4c1890912ee0d7466ecca114c5336653b8c9d024e06cc0808cd899b71a9c30f4cd980aa000466c88811506333419d815d128623c448e8c9f94a6292c46688cb0b02327a66ccccd10c6221c66bc029004a28ac47f89c50bbe33565398cd38b82189c668c61f199f1a9c4664ccd870e332e648898299930c9c25d4cc7900a1d3a65bc5c3196d33166598358993b042c64e4cc388160f82660c5450cdd32de3428668993f206c0404981920e260264eca77070a32dc5478245193a2a0c5378c9f14fe1dbc65d8a8a997f0f2465ec327051132ee43f8c6699731a9c4694cb7996e220463f8a82996332c44e24cb7848a31fc5418c7b14fe1dcc5374cb586ba32ce4bc8cb191fe32be5158886995b111c0374cab920a2722654c8d71125329e4e48ca593e225fa651ca3f138932664718c9899430f0c44a4c9f90fe31ea64ec62d10fe223c64dc8e1193332545454c97877608dc1414c959016232a649c633111d32464848c8f9452221a4aeca2712b932363b58a6e9907320c4484c8b87c2263e484898e991318142bf88c8990f0cd4642c027004a0d72641c3bf06ba298a640c7e1113222fa63fc73f119531f640288d298f71c2463cc74f18ef20144654c75877e31ce471889098e31bf44324c6f8b62177a61ecc3d12f131b62d88a7298d7111425d4c6991020c4c5458c678c5a3196470888e98c7251c4b6ca1112d9318619a841706b1317e3e787d100b9317627785ed06f6110c220806e988715846214c5b8b8218a430f4c598e6e1cd42b687ef00dd315e39b87350ada13c2622c5951889315615487ba98a7209404a4c51903e1eea627c881099a163428a4c4d90fa21ea625c6f70f861e52624c6f70f86301c3ca8a3b188f29245004c45860a0252621c5631179310643c83f10cd130fe14c8402987b28fc51549ff943227fa61dc24d049e300e601800a987310040e88668986f05d433449f9920627e261ac10b071130ce12583869863181c2ee8c2b98562732617c8ff12f20d6a616c71110f530ae48489c2982b002c1128c14985317442e7801e984f1a4c0374c25887e3032611c34b069a007a610c7b30f760b642b1806e983f0c0410a4c1d923a306e02e88f1122123ae475800a98331c5c2a287b8982f002c60ac05d11d628dc4874c13946e23aa608ca29181f29244c14c0d8fd21f9c0374c0b88d6232a604c7cd180f10844564c058a7e135a601c08111de28e448e4c01923a02025ffc8ab17fb24045204bfb8996131c3d84bf98b96173400f4bf784aa1d4a5fac0ed0bed2fce115837897e30e7c4434bef846e1cda5f5cbeb17d12fb65d2876117512fae5f583a3073e08dc59a4beb87220dd45f4c399073e2d325f3cbe7179e2f5c3ac8be097cf2f9c5e4876117992f9e3ad876d17a9) (ReplayFast.packedGroup 6 0x33fe06c8cfe9bcb102c2454de395c60eec5754de187560cd42058358921f243c02e4dc5814e02943b68dc49bbf1a9c3764ddd8732221a6edc8091615376622d88ca9baf10841d58dd59b8622ba6e9c5af1ba303642ee4dcf8762221a6e6c8cb11db116c1ff48eb91da23aa6e5c45b1b93102425b4dc78a0618125ffcbff138d371642e8b0a9b8729046e0c901145a221a6dfc421115d36f606c835a99ef227c2e48cf69427020440e892313da284a4dac28f0526193c326815702b614b42948c16919f11844674453946e26d2228c45300d211426ddc5c30cd1337646e8db9195a1fc466e4db9918222fc3518d4a9b6f1bd437b8bd7103e2f726dac35d06be0e4420484ba9a9f16a46a74db3818a046a656c449195936c62b485650e6536be2e485c10d4936b641382590e9d36a66d48dab8d3a1fd445e4da999e636926d3c1ed0d3e1baa6d2c8bd117e1a7c6564da38efa2e6a69cc5131a7136862b7806f0d3e20026cfc56b09e13676440801d0a221d343a9882704b5366e3168bb09b3318b45c74d819b02366459b8771172536663be876f167d365e413885a9b2b028c0538af70c5a1bba6c9c06100c6029c400885c9b0336045e64d899b0a1fd43fb8d889b2300bc0188a710ed61ddc6c7ca851502363638487369b1736143f987f11b13309c0378d87889223026c2c8bd117e111c6134d83875a011c0984d8197321ddc5a24d7f9afa2e543bb8b409afb1d743af8b369af707040e684b6984f1a546134a018b22161442d4649916228ec4848a0114361e5432488649af311141bb4d77863e11fa673c62b19cd35d635d86e698a7209c6294d73900a23226b7c1ef029534de0cf856f1a6d35b61d588869a8f0c7442d4d4185f2214a69dc321051526c650c89b09a7320943a64d118f7a1cca683c4c50be133ae54387c314fd338e6518a2a99af0b540374cd5900a332623288ca996b1bcc64fc2450e9d320e1e28892937f0f1444849ab951e320c4d58391000226fc52d4c999212273430249ab99062a3c4d58c9f10fa2a0c1bf8393193229aa4d5ca8f1356298a64fc3910002296c64dc6391129320e5478c9b1906298c0008a5b004e009464f8a7719920ccc1ae897f120a272465a889699a718e44494cc9804e00941e583cd14d6297c199835d12fe24144e48cb5111e21f4541824b08ca338a65ac6371a8d327e43f800114b618c44474c9b951e320c53188e511ae23845358a931516119468349d1945e2742641c00114b60f144d589be94a730ac3024a4b949227324d5cceb1356000452d89c1878a26fe31c88969357000452d83c508ca18e444a887d193500060858000933321a44b2c2370e69240e2d1857091ff28e44cc4055889a112c47f400180aa000454783b111ef009c01283331969168611b85758e16142e3ec8734870b0eec689405594c615d402a40578776332202ac023004a000454783a50202041c2d08a6b1a7604c40ea805700aa294c01480031496221c518890312ca26c41c288cb119a16040ee8949129e23b447b891b135627046418c9f0a1634e21c2c0270046116c1c2846b14ce10bc25b84b506120eec68848ff8fe201ba2d0c3a514ee334c43588811506119453b805714a600a40118887193e28ac518891b124223fc48188ed11ee27144d889bf13d6232c466880b10321a9c35985a112c629cc3138d6f0c3927a651b89e899a70e944438a2b11fe27145148909130629dc2328cd719a6218c53989631ad915d666a8574927b0d1421783748aeb008c0128001151e0e944438a33120a24f40988a31120626c4535810700aa294c0148a4b03ba239c4a48a8b11da246c64188cb119211c4040857d0aea3502641ca531496320a6b8c3bb064e12c26b7c4f91a8133560008a8f020e29dc0808cd515260e9402b805514a600a40128a4b110e28ac47f89c511b62a2c23288cd11961604405880f15060204440891b19a623b453989e10bc6258c3414cd5951e0e9453b8029004a221c5148a2b121223fc4c189c519aa189c53985df12c6218c6b6ca531496119446588cd070e160435982ef124b27bc47ec08111fa249266ac023151e0e944438a31120626c451588ff138a229c2408a7700ae294c01488e908ca20dc46588cd19aa1a9c2c0886b1102187454184f9193e246c47689bf1a7316846a04cd59a723352000c10b000135ae20b83e29ad321dc3d94d2f8b9234ba000ca77000235a4316839110fe224a6b4c39d19d5000653b862d0001359e43185de800329dc0008d6590fe223a6b1c6a71ac311944664d09898a145a000cceb08ca0004675c8e514d52fe644f887a800329dc3168a7710fe00040808ceb14e6235c4708a93151634e44e1890913b229340108d09119a232c20886a7100a2024533861f150e16b443888750b922fe453d8c550cea149c3284d398052009469c4ceb94ee21fc0808cea9abf05d42034d5d8fda01ba6adc445118135663ec88569aaf20644644d5597fa22ba6a9c97706b9000608580009aa31ef44564d4f8fda21726a6c8670801352e3f88d3697fb2ff44bd4d4997fa271a64dcc9b1505351e6858a729a8b206c4654d438b2a216a6a0c52514dd34f640588c89a6b34cc49c4d2586020252641c80d101e0202093cd331341000653b8127004a008c0008a6b1a4a0dfc1c18d351a7a29ac012802310fe)) (q (ReplayFast.packedGroup 6 0x1d3a74fc10108c233f45208a2f130e232c402880910162c1c581870b0e9e2254122839107193a767458b0a9d2f1b1405383df01461bbc74b8aeb11ce23945858e9b9d162c3a74cca3d11553a5e57b8afb1ccb1aa46b04d9587be1b1405380a31cca36545854e6595de39943bc8b0e9d2b029c05186ee9ccb0f7c36280a70146399250bca19142d399646b86ee9c971aa47194e2191ae223a671cce30bb538162a387b89b2b236c3774d018fd63812652c76715dd31ae2e0861a87bf1b1402f80630db60f7c57b8d950c4e2c3c352894395de1dcc4a18afe98bf1c245f749c9939232941ad4943928627163bc8b0a9287029c05287eb10b9247e22d8c94923b042c1ce8e4f08ca244672c838887bf0f7c587806300be18cc352863915b62bcc57d85b70db6021404186710d523884571891115d611f4085839d1c9e11944e789d5147e27c44ed898b0c9e0e240a98331067634045734911814a028c1df8c6a8f1b303c4e143df95f61aa41ef457f923e02021efcafb0b6e1b6c54b809714aa19c47328887145628a451f8a49138a28f44ed8a1d139a193432788c9119a181430382f10afe06e426080b30102247451c8943122226dc1ef8af30d322c4c72588ab115e2c2c0c18c5e87bf38ec2ed81810aa2057429883df0f1a2192732c6db0722029405188cd08b612e47324e93900a2162748c81111913a3e23588cc98d331a45814e8d8f8222aa73cc9a10915269600d817513492fae1c884b117d5397e11b83d698d31c2457f4c2d8b6e393a609c7bd0e69240620b88ae9177002c60989488d8b1b1445d808701061a1436146c591761b2448086c5161e21fc63446c58d9239e458988bb0d4e19c473f86c492031b2473c8b1311761a9c33883911d122c3c362c6c51c962c2c3b68aff0b8224044408e5e9203029c05280a31536296446488cd1ac2201422d846b15d62b9c25b8409085e22bc5718a41066624044bd835b019a216c2fb8b0b09da308c6164e8b8ef22bba744c87f0c52223a743ca4713020d62742c8330f613a0e1a284009d0310242584e7f814602841c88399074a2b8c56d862b1cfb03cc0a84e7b9a2e12e2616ce3310162c1c58188a1185939e634c88ba9cef0ccc1ac4e7582a6193a739c3d101e60f5a738c7ab080d320e3188c829cdf029c05288d510b537f66fe8afe9ccb0e7c5754e5f9a7a2c0a6eec217120b03641ae48bb920a1b1436488bb1aca2c3a4feca2f130d242651789fc9177241435a8afb15e616c435386711cca2b8c6b18aeb07320ccc6ee8a291212276450d864d10ca22ec5838c918f1a232245dc9050d6a2bec3648e5f15e61a9c33880a50146226464888bb1a2e12da736c46b11a537767328ddd15c539ae06c8cb199621772648c5b10d4e32444ec8a1b0c9a219446485270de61e3440287b1160d39a6405880916062c1c38887b09ccb1b247328e5e9ccf11844664e658d4e02940518d61119a2bac22d8445096d398e06685e09cc30edc4434e5f920a018c02f86b50d49241635386c5120a38c272ec06114b2082c11d4e5993aa27c44c54e55939e28fc50e4c2b8b5e140c27186051856176a618c14f15b524165798af7120a2c3c61886a71cb22b6c71785af1caa28a272cc0a30142053c1e38e60993b221c6718e3a920b1b2457980a11862028c482814f15b6224c57b85af0d4e19c4043808310da1b0c7278689139a2c4c48489c3147638ec72c8409115d24166188af715e61a9c33880a301420e44364890515c6397456d8149079a0f2c0668adf15d60ccc447887d1606092c2328387131a327471d4a5394a638ea72ec90515c616bc710c0d91cae38ea482c3910b5e0f141e183bf15b62b7c575810b0c0e2754482898b111e21f4581824b08ca0e32618c10115e62bdc2d786a70ce2028c0508e5f15c630c458786071cba273406680d912122b6c5148e2102a130c657986710d4e397c571810115ee16bc7318adb01b230c2731cae302022bcc57b85af014602840418a9b02420ccc05d815107220f2c5758e07131624144ea86069cbf028c05080831536397c7318b0f023e0f140a84e63814602840418a9b023e05441e08e6195be1dfc5774e5f82022bdc0668e5d8b5e30c272dca4b1451396606680d906ee2b8a72bc9c31cab042c48489cd0c0d3916722835a9ca71f6c42c4e5189c6176a727c10b0c0d393640288569c97029c0528e429c9316bc2ed4e4799c20e22722ca4b12ed390e6b9885a9c8317440bb4e3f888a2baa71ec3c3112138ee2d785dc9c73226c34488c09c6f202471ac461119538ce40488c89c6335845754e2f874a221a4d2c5490cdd241e48389a49c5b20d442d4e2b9a9222c2714c62d15ed389e23283869c4b042c56d4e2386760e22710c391110d387e2dc88ea9c3b042c70dc45d0711386644d86c29c2f236c4624e15868e0d2400f4e1380be29641ba837d069203e2708c8d51121383e0978e0d9306292449b4e0b8eee2bba704c7c31159381e23283889c0b029c05288d510b9380e19d88649c032c2c6ffc76f15dd37f63b98aee9bf720143a64de387220e341c584650666378a28fc6090a3e04b26fcc1d901aa04aa477ca3911dd37de2328aea983b30740404df589f218226f9c80110ad37c6085838a9bdf0ccc1c44ded8f3a1e5c2aa852e9bd720446644de981aa0d6a6f3c75d15dd) (ReplayFast.packedGroup 6 0x25ee517897a9ef3220443d4f778d522e827b6c2350e69280e51f8a029ed73d647b6832717523dac4058f7517493db67ac880515e629d47b68433086201bc7a28ba9171a1d8c3bc8ba517563dd643e8cf09edb3d644028af314ea12cc25b83c917562e343bc877317522e8c42a81ed0ff52fb64028ba517da20443ad8855174e1f645d14f599eda3d627b9c7e30f623dc62af87329edf28f45154f6d91ca3dae5d5877917193da60e584009ecf16dc5cf4f658b521bb269bc8bf1a6e23027b1c7dd0fbe01ba7b0cc0d117d3d7e15083fe9237246c0404f5d859a0ab2792c333156e2bcc53a84b3097210240f78359163e012c10b810b1e4a0a027adc55f0e713d664738ba89eaf10a44574f5585e20bbc1c34f5381aa10a41ad4f51831e0d6a7a7c20907fd245e02e89ed122d3d3635485b70c093d2e43c84009e931f044564f478dca21727a2c8550ad2216a7a1cf1916a13d06199810b072e0e2c72c860a9e7f33644e74f3d90fe18c44494f3b83da12da477c8ef00153ce635386249ad335a41ff4f3785c60b841c34f35854e0ffa799c0cd06b53cc621a88be9e5b20144638f2c9e5f02f40ca80fc9e5b182c27c87509e57084410783fe9e530ab41ff4f2782162c7a51eca3f147a22b2792c24507153c8e44e88be9e4321c4433861e9e3f34bc30f85cd02f13c7615483fe8c3b21ac30e4f1b90fe225278cc23712793c5e2e4887a9e2b079c0b981d29e2710244564f118a82135a787c5b717413c365d28f0b8ece2e326aec40707fe065c61047fb8fde35723fcc7f900da1fea784c89f0f653c1e19d846b07c53c1603580690ff93c0e2e1868f118236ec780c66505b2065c621806e98b7244475d447b839a074462d447988f6023c23c4eff88e63bf635888cc9df714542c3859510ad3be620083fd11423bde17f82ac9deb1a8c350806e9de71a7434f806e9de301ac036844e9ddf0de41ba81a101f13bb65b884111709315e62b8eeb80621cda774c39b1dcf0cec772c45d070d3b8e50e88649dc308b439a4d258082349276fc02d006217da76ec2d1089d3b6e2e086290be93b660e6862489a719a433584d30a913b5e37a86f717a539560cb866c9c07380c72a8e4e923728dc48d4ed5898e1522769c02d0342352a768c8651caa181202aca8100aa2d5a767c02d006217e2765c9c71bfa2c3a759c33506b1379e3e188aa9b27379c58149c7938e2c0c6c98aef1d66356275dc10b0c113ace581875d15fe029c0528085010e217442d87d91069364e4708aef138e2c0c6acc7631615273652489cd0c1130a605380a5103e35624e3caef1c2a1b146c983df113e1a24589868515e616bc388887d0bfa02140308a9b010e19c47658805103e2c2c6fb8aff138e239475949c7814e02940518a5915361bbc31c8adb11223aec4e38a2f1482232c45588af08b61ef42048735096e30a45758dbf15c53aee52c8a9b0bba176c06c84d91d762b8a6fbc7cd1bed3b3651789c69d971c4444f887d0e9a145400e85cf0a8a1eec33782ab07f621ea6fbc4e317fe176a6c9cd9310fa223c4708b07161623946118aea9b270f7c3448df70e122bfc03180611002029c05280a115de1dbc5858d9310ae22343bb874505122b7a6fbc6db1cfe37dc76549f7945e27da765c06300c239fc3ff8b0b10fa021404388310e9a38542fe8a9b010e2bbc28a84c50e661dbc57f4df790fa22445898e1507be029c05286711d7e216c40286850c722bcc56d85af1156290451789c70bba232c06c8ae3077e37da75dc73718530d941188c2910f538a64028c0a927728bc49d4e1587be1a2470a8ebb1c522c3a764c4651d893b1e3d7866e9c2b1b1457b8ebb161e21fc1ef85c90c3e040430d8b13014e028c33886ef11c2239457584651d8a2b8c4658b0b0b92202c4048ead16062c1c288889f1c293b161998dbf07263ada761c42101b20ea46df8a41145e271c4bd835b10c6177275dcaf71cfe3b0c75d86c5014e028c1d28adb0c5e1bba761cb130ce23a2c5858ebb1d7e3b066e188aa9d7f029c05287bd10b93aee5898e8b1616029c05286711d76239c5758465110e28ac51f8a3d1156232c3de8e4c9d7b1a141ef4ebb9d162c2c1cf88e715d53ae66ac8afe9d6f290475ac9fd071126364d3898c9d6733245754eb19b96232a757c45b096d3ab6405880916061c445834eab88d60e22754c08300be032606481769d4f220400d85110236189274fc4e30bc5385652c8a9b1c2a21ea74cc3c709613a5e51f8e9898630e441d28c309cff1a241ef4e699bb212c2700c87d111d261e4028e6887bf1b1405383df01461bbc4c38e011cfe2c3a700caff11c2380273fc9871bf9378e0a48ada9b2b09543a74c23901233224c3c3df1b2a017c03186a516263a5c3628671130e2c3c6118ca51605308e58785c11626220430f8aef1846378c5714c238b82220430d8511014e028c3778c23148228bc5168e7f110d308e52c8a9b1b7e24045758ae711ce308c5858ea31d1a2c1a6f1c1010e122c4c5878de30efe2b7a6f1c0a5014208dc39a828b050a1ef412288ab148227f46f149878b82029c05186ef11c2239443f8c5b15d62c2c74f8ae7130e36fc7468ae3160e3a961a28ea2930f0404585898707222252751c70b1d43228443d4987948228bc4c38465071a232c12288051012202c5838b030e16))) (q (q (ReplayFast.packedGroup 6 0x7e567801e947f2aec00f4a39956e007a51bcaaf003d28be56b801e944f2b4c00f4a259596007a511cab3003d2886553801e943f2a7c00f4a1b958e007a508cac3003d282e551801e93e72aac00f49f1957e007a4f6ca9b003d278e54c801e8117022c00f40898112007a021c043003d0106020801e807b00f400f40338066007a4ceca4d003d0236046801e807f00fc00f405d933a0172005c99d001502064f6808091f327b447c470794221c1a48aca11122923ee50888fa91eb284447a48f3944e23ca4abca2712ad24ce5138932925f289c497490d944e24324efca391415276e51c89e2936f28e44db4969947225a24aaca3912a9259e51b896692b728dc4ad4929945e24a2102ca2f0409276651f8ee293ab28fc4ed4991947e2642493ca49124d24665248918934f29244ec40b9934e02e24cbc9a7132d24fe4d3893e924327c449049bd93e2277a4a8c9f113a9219651288649257288c4324929943e2192493ca1b10c9248e51088648e0f27cc3834583937a160a102c951040902e649580b8924324a405c4919924e02e2040c92301012456490808080bb246402e49139226017247dc91500b9002e47d800a91f323e400548f591ea002a479c8f300153dce3b0876717313dae2b7806e98ab1c644508c5498bb00c462e4d5d91423572798c7130e65367600b8d9c989f010c6274c3b807230ea69bc0a31a6d3bee0218efa9d4f005c75349a58ba226926c5c8dd1b1535a64508d689e5f1c2c7b940558fd601526fcc3a91bf134ae37e8d2a9e4b22744604dad8e2a36b26d3c8df1b4d23de1cc88f6822300dc0884c518e22314218ac09d0629077604d81dc83b7026c0ed40df804a037a070c02501c1089e013822684a300e4128450980761422273c02909cd3c6638a8bf68093008c02440dd804a0372620c873188111ee43f847a9dab23647984df5877e24f26d9c3bb1e3134260218d089b3f00c46cf4ccd807e36ca28ac0430a29146602185188a37010c28d45178086145a27ac03109e9013601e804c8b57029c2d540f7805a03da07dc02d01f503e601680f881fb00b407e432b814a0caa194c0a506510cbe052832e83e3028c0f8404b807a012a622c0431889046e01f811a823f00fc08f411d807e047212fc04104bd096e020825a824300fc09044f1806213c207fc02d01fd0cb6052832c848700bc121425d80820972130c04104c1306644f8c1889e700c427944f7806213da120c02f048108f6017823c847f00bc11f423b805e08ea638c02d1e5d314e2af8ed497db0e341c4824510c637d43aa4a2d8e161f8c39a491f80da11623a4ca2d0e92127448f8327156e2bcc23a8477012a3dac3a48f25175628b424e891f08b62fb2516c91f064e1d2455b8af308ea11dc04a8c71174a314c5168ccc98e3247c7c68a2d91ce247e5168ba918e2219c3a48af308b629d448f8bad086a230445f8ef30fd22e9c7a1c8091195247e7928bab175231c4433886b10d21d2455b8af308ea11dc04a845b123d28b65d48f25175631c4433886b10d21d2455b8af308ea11dc04a845b11be2eb448fc91f11022e7c3b68ba31e86221c5168a2f1f1e233446587bd0f821aa44028f89174d3e3e52088ab119a232c33886a70d5220245d08ba70a861992792cc710e922adc579847514ea0f2443e8f25064e238c44b863900960a24145820704c13c96638887d123d31c63a48ab715e611d423b80951e4a3e3c63883271ed7314c666c5a710b531c65d48f8f0e92116c63883c907762d4419988cb17560e446664c71975231c47b54ccd90122e9c3888ccc9f27144c3ab4f6b8e92116c465874917563e3c22d8809174e1c447b58b5106660e646664f6b97563c647b54f918dda1b9c0f7863a98e33c946784a1d947e28746384f8f923e3c943a4845b19e22eac5f6c8cb064e2fb27c6cab715e61d2423a8477012a169c193845b1f1a232c5798a75100a204442c8f63174d3e3621981ed09753e2e44e84351a6e12ea7c4cba10a861ec27c3c1e909753e162cb858910b53dfe42a858b10b93cc644e8f309e4b239c3a4849d11ca2eac792845b1efe1c2478c8f4316a20ccc4658ccd900a1d3c1228ccc9eff2ea44728bab1ed71db45d14f598a861c4441487b09e4b239c48fcba50e92247c5d44a19872e30d23a4cb8d14322e943a4832717521de45d58c978792260e43e88e5112125e626287528e932e3450c8ba51efe3dac55b8af31eb221ac433887d11021d245d58b9f0ef21dcc5d48ba3104a207c6298f43192e2d444438a2b145228fc52489791306232435386a91742239c6a781e71e4a05cc4d283c7023a074a7accb8d14322e947bf8ab715e629d47ac8f8517561de43b98ba91746314c7a18f8707762d441998887145628fc4bc8f89081210cc21883590ff601bc10b885d0aca1cea7c4c1e7096d3e1e7bf8b8d14322e947c28bab0ef22ea45798ab718a63d640f384b89f0b3d646784a1995e629d43b187670eba2ea45d58ba3064e0f244718891096621a4219843100de1fec6d8885c940f28645034f6f9ede221a7c1c6a70dd13e0623888ca9eff2bcc53a8f59171a3dfc5d28f7517561de43b98ba917460c9c42a87fb08663cea69cc8811a713dfe5798a750ec61d9c3ae8ba917562e8c193885507921fec21984b29efb219c6784f4387220e647a14f7b86b2) (ReplayFast.packedGroup 6 0x282a85cc015144d391e4d58e471909322e19a8c8aa16f20445eb50b5819a3b6a859c78b052d42c60128023000204b2857c97f1a6204b2856ceb3200e42ae10c8c16a15313b42f85031866a401c1ad88fb015a251c0af4cb3996640c2853c335148228ec4bd8929131e0f8c1f082030f1e0a5c02c821f02be034c1af50a59a4e428619a8417122a246c4a390a1120222b433e867f121e322e80382b9191625da850c335148228ec4bd898f21420f8a851c0db06bd428619a905306b6427e069815ea13b16d406985dca1371abc3034c898d5e322284cc6af1aad425e1d78335082e28ac5148cd91a66264448088ad20623acc829835b0ab6086406985d7121e244c47989271282259c381815f052e0f9a26ec91b09ba3002781c89b0d1e22f446085c31e063c0284ac6f716b5424e5ae880b16b142465ad880916b9423e44d88c1117e1fdc61344dd921e1374477508d8df61be447749ef874e102c230833512ee25fc699898f195626841f183e1119623342458489036e0bac2c0817f061e246c60088fd1292243c68d89ef03b6057c35980d90b7638ec2ab85dea11716cc2da88eea113136439b50878e161cd2842c7091fd6144462b508397c632545ec5081841e0aaa66dc985071223340808cdaa0ff41846068d84a0fb272471d507b89c6177a83cc1530cd141de4438a2b194632c483ac5e3205a139448750738b6a034c65844dd8b6613742ed457787123d542bb8110a0e3136439c506fa0be0a5a6c2c89b1b0941b64058b8298c7057c6318296a0d72a043f087eb151220245465069979a20245e55067970a20245c350658dee2ed2831c0d91d3d418644d86951b0d3cf61e58f3ca0bf16cc82ec7031251416e093835aa0b321f444850578b5e181a82ac5af1251414e19a841501b60d6a828c1c5096d413e00b8013008141363cb85550f39402e39b8733040e402a825cd1b12d20a5c1f39049815a057a823c9691801142e384850aa08b1c2c3f287389f4f1c2439a4f03889232b4621856d0cda3e9c2fc4d1d85d63472780c89b118222f478086689cab226c34788c1117a0b642e18ecf1e0639543f087f500de065c0d0866d0bf2410e2c78c529cab226c34788c1117a0b642e18ecf1e0639540d0806f188619b47d3c0bd1f4d395616c85c30d1e3b3c44d85f90ada13cc03784c71ca941063bf8b4ea07f138c5a7503d8dfe1c04601503b8ce63f4a81cc81f0e9940de2369035902e232a819c4d90bbd40c61d79007866a401a817cecd0bb540b62d985b511d540ae06c8b14a0531a9c0808d2ca04f399c5a650258b7e23ca811ce67170140867338b34a03f11bc466501d96022b1460e501b8efe2e4a80cc8091815405e4088c0aa02b1c0c809c5bd13b1404631585f09bc3085c6f0500f8ed21d9c59b500d8e6e1ccc805c2d7047540261898488a00f104c10f8358a00b202c6054c99993228a2801c99313ba26d41f05001976e34f45d94fff88d63f327fec5df06ba136410b8d8c9ff7096c7fcc01d1fef081c62b4ff58a062d3a7f9c46b18653fc618983a709113fbe1e588969fdb165428a4feb8e1221f43a64fe98ef22cda7f3c0f10bf53f962e284ed09ad3f8e7e788869fc31c243994fdf88de11b460e4fdd875e221a7edc15b182d3f4631b8fd09b4b226449986a30d4230346d24fd995f6005c009801513e12a8e1898aa29faf139c00589a89fab0cd44ec4fd18796224a4d6cfd102b924ce44c88bd118211246064577926615fa284c03b0aee142400589ac9fa713942ed4fd19a3630021dacfd1076a0eac5984fd1966a0ebc5a64fcf87460e645984abb88162aea7e6c33b070d3f2e14d87b69f933eb426886209f8f117420884889f8b0aa46ae4fc381ea110c1bb4fc18216182a7dfc3a507462c527dec7fb00de3eee27787389f730bfc18182149f6f09643ab4fb59d1e2dd27d9c2a91ec61eca7d8cf630f613ebe3dd8aab05553eb6021803f0c413eae0e7811e9f4b3a3c7d24fa9900e1e527d3c1cb02ed3e966b08b629f1f3e3c5ed87c317993bae0178eea9f4700bc01683789f431c647cfc34710f53e762e2871710f53e6e0e781209f331c4c3a64f9786ee0df41a3823c809b02840264f9587360e7458a4f8f8f821f345e54f8d82162c8a7c5c01d0426151c3dd4f898bee068c2f84f198692171c43d4ee3858e1eca753c4c709d22b4a563c01906922b1a6d4c4170f9a2b2c6cecbfd1159362e017802d06f92b5e02180410ead1806300838a95a71ec45558802954f08245534acf8e161ecc39a8213154d2b2e1118c60958f03b4561c37906ee0b5411e4abf8b86151429e865509e617c255dc335074e2ade1118358956711741cd8488955f151426b4aab8f620b343dd4aa7859208ea551c33b08ba0e6c1258387153f34a42444a9b91ba3e2a54cc7131b392a5646f8da894a3172c75349a591462692526c89b1b15007e546801e947f29e451f4a3994ea28e251bca6d146d28be54a8a2e944f2a445134a2595122892511ca71144528865328a20943f297450f4a1b950a286a508ca811421282e5308a0a93e729a44f949f194fa27c2524c87d1e31025652c809493db29644f649e394ae278a01ec02b007900ce5278032933b00844ce404d80560132025c02b0095012604c8035009102565288094802f005c04a4015802a0252009c0130129)) (q (ReplayFast.packedGroup 6 0x27bc5a48adf14c22d1446b8afb0d4e04cc31c86330c5a2c5459c8b3b166e03642d786a9167a1a2444d91851b1224cc59f8b4309c61bdc2ef90d7995624aa099c6a711ae2a8456e833507b2445c59a918308c2102c1c98b3d0d561ab43548b3b02662ce42d8916d12ee34cc4c7892713420f848b288cb0406122460088090622435a8b6c40b08c22a8456e833506b6414c06c80d3231611844d1848b22ca446a88bc8d714c22b7c66f916ca04307bc3754afb968a2bec810504b875236f2823c8d70d3217ec37886eb0b1215942d54afb91ae298456f8cdf1c662d0a4f7d149066a3a3c57d89ef15aa2c445f18b8b08c2102c1d3911693df1a9c19a83d911ae27bc82386390c6618b48c2904b16fa2e7c590840b074e40240939110a30b1a2444d88bd11823bc416c844f032e067433586ed0b0a16aa823c9ef11ae1a9c1ec9183072a411c69989a12012463a099c8d70d324574696918502661baa804c4612011463e46b9190a30b235c34c915d1a5a1bac05d819b01ed411e82588d7208e46128c5c9fd0aee232a823c6ad0d56401c46b83351c02462c8c785b12322118420590091d66268c4d08219125226441f0916511961e3c4058297158a2c0482351919c0240145c1518f96f62e948c6c4611929462e46b8e01230e46263b28bb2a30f235c744518596fe11847008c95177d412e19a86b10d5e1aa45bf8abd15f2118420583a72012268c4d0897b13223acc1ad900707c64594465821903023004404904a93df0cd45668a8b16122e1c20591850c7218cc3168b2b17522edc88886a913dd461646b86a707b2460c5e186a9176e359646b8d64a3071a2444d86eb117a23040ce8da785b2113a57dcafb1b4e2f8a8c0cedb0bee1a5c8bfc4c509e545f68bf8c00a2f7170c34285f49b4f1df45ce4afb9b4e2bec6c0507b8b5e3c0e06c907a95f745ec31688e522e22bec80c8bb495f71a9c3548afb1e0545ee472917b22f9249649286b2a2fb1b1460588090ee245f28bfd08d124d45f65408cdf179545ee8b888e50d8a3c0c354901922c732345da4f03a032458a6d3c8e516162a346d3862d176e2e643548bc322ae1ddc5e64da791ca2a345858cdf17b611ac1ca8da7179a088c37b8f0310fa2f548a7c81111953c0e472846b066a0f6444983cb1656453c4bb8d33124e16b47818cdb176d453e19a835d1d66033406c8409229e2ea26d3c8e50d4e369c5468b0b152a45e6433888ea2ef13342c68514a2eb1a7c46051738dd61bc42c485aaa2e3239444c8e950fc2271c45e516f8c66224a8a4d149168a3fa45a3516da0322d0a66fc9330d3e337a8b5c6bd0d76413a8b4c0cd0bbd445e88b90089a1b30048678d0ca2cf03646c1516588da3432679c7f519e52bee05180a715f61a2437651639d2a2f045449156a2c306b40ee515183361bc274ad1510e161f8401780310e711b163628e94a2bf00b40188a750d3217ea362c0a3014e1b14378515d8d32456e2e085f4a2ab13bc2d54cdf92663d842238ef294fb369c0068a7d0d1217248aa8cdf03ce05da7b0c8991ec1453e34c914ea2b300ec01b8608a2af226c6c451558d121ad437551538ca619340ad81570ce6305a851c335082a428a8a8c8991902112454a514f9182453643885f49e072a3458585af0b6e2ea47818bc2a297245460089eb0d6616c460d84e10ce6176a8a4d1491b471dec6d1514997c2451e3bf8b98a28b14f42d55117934626844bd8991200e3acc1f1911707c140262059008a2872aec5de514181b2177a89fc87d112944f620d88aea277106489cc7d1115944de16188aca26b1f2c456513386860f8a898d00516b144be1258fcca25b17c4895c4c72253157c2795127a1c217e2486c90d122541c610b9070a24b2fec27851238b62176a890c62b0be9447e2e1868f0be9447644c90daa237438c0ed50b3840642ca85fc3350ce2190476d83e3019a42fa88cc97b06b5445e69388cb043206dc1758c011012435a884ccd91309429e19a8a3b131e0f8417583e3148225ec8848081122a30044b78947214e16d4845815f0432428a88ac4f10e71444e5fe8900a2230eb46de510f97fa0d6a886cd3319b5442e66c8cdaa2130094013835ea1ff34b476d80bb21fd441e3188f1aa20b16bc3025103a11627627f8c46108163fc2880c80510121d3c3888b84a1ff18a42e18edb0be2438407b84c51b76199c035889f21fb16342a450e5a1ca199287dc7d90e6543e639c90f7954e1ee287acaa70e6943ce4b38296a1e31c243f58734a1df2f7437b8bcea1db11ac61a50eb9b462d1a874c71910f5439e2988652a1cb072c33650e3922a253a870c195017a03da86fc1950bf143764c889a09ea30cd47a84d1d866a0d6c1f183e101a606dc68e50db8fc2230a7a8c4151ea13f8e6918fe2a1b3156c60d50d792d20a5a86ac7e10e7137a619a84151bd1434e1468f0899670ebc65950d1883222b415c83e0a19f11bc2368c009d570cec75550cd87c20f941a1815ea1972b8c0098017002a2882567cacf10f54326515899107c6190446650c78b8217da862c1b30166057a861cd1b02bd430619a8417120222b42ad8c8b13c206140c783e3217f0d6c85ec97b1325278634088fb13c91c1e2ad8335082e1a044f089e713ca250402e900705721f2c4bb83e702be001c00480b70ed21c1c49350bb802a) (q (ReplayFast.packedGroup 6 0x475e8e788c0a3ab0d147d251d390523eba8e8c58f0cd9473e007800d088a10d41a751cd90f218a476f51cb94b20044007800d02160e244c589511c9e415c2db8a391caa27c28e4c44b1182231443982d706e93dae436886706ee0dd445f88c101de0b5c7b5515b8c4e456a8e3c7e50fc601ba8e2c0f306ed470e03580691001141e282850718054706225844d00dd335e45f88bd0e6a069466b44839386272c607893f0712120c09551bd887a10fc8de51bf88ba46bc1c451bd9dea01bc2b688bca377395434788c1117a10f421f856d00dd46e60b6866ca36f0e2c3c685dea36b290445651b38b5e03648d8c9c90bbd46be4ec8984a35b201442a51ab871230be6178984a353219c4368401080e0b2c22c51a788020b2c20351a585ce07f414a51a39d06101417e8f5c9d6f11941998eb7180d468621281d90921467e1c490a708c6246a8cec86106b12afe44f85c322f61a148708669157e19b2823c699117a230416c904700de15a437386f1094e07160e281f0a08f06740d09046a3371bec19b8928982b087460a50398e2240e28ccc4270faa22b28cbc6fb066e27628cac03b183642fa8c9cc0f124e0e241c386ff0206041c61d5191882e19d48c7c35b194e17728c5c3bd1279460e0e3811aa1831c4c38a8a24a17f15f40de8c00a14f0e24176838a89f716e427d8608a14b033c19c835a9a0717d42fb81a51a053ebe43988771f5d428634c86e6a13f005400b803ea0df07bc0a84d578d56355a818c81f0e9d402601680310bf535d62d38d74a00f18842c98d089fd313bc3994fe38d5623227eec6a91761354e4938d529d6b16a43784e47864a12da6d4c5b10c9d360e05d80f69a1b0c9442c4cb383de12d2567c6990d0a2f1a099c3350266105c03c8add14be2a845a2846b159e32cc7f48b470c7218b446691651196349c58a8b3b0d62202406c80811a1a25bc5208a3b12f6263c1af8d3507c132ce5508a5f15ba2ce431a8633162a2d1c6e78a2b1b522332567caa115ba105c19a8acf19662d1c46691651196349c402880910162d0c5a08d83148228ec4bd898f07c20f8c0db89150102251c4b78d3518c20d7c851839101a6057c3548f1b1675360e3888aa114be2b7420b88ad21421ef43e68b3d167e43d47844cb3959e2a8456e8417066a23346c18a41147625ec4c783e107c6459469381b7180225547e78cb29b072a8452f8add082e0cd4480913b0cfa19fc60d8fe313260f8c8b28d27036e300261ec0d91b9e30f41ad4acf95422b7420b833516723fa45a388cd22ca232c69388051012202c5a18b4110fa2b3c5208a3b12f6263c1f083e3036e2454040893112de34d4630835f072202b40c080df11260ea44728b349a6b07dc15a8296959f21f43888aa114be2b7420b88ad21421ef43e68b3d167e170c44f8ace99671db41ac81f7056a089a645c35f213e0f9a4d5c1fb044d1c1e2d786071cb6221a03cc133066a1c1c4428e8f191611ac03c86390c6618b46598a5b075a26aa659c335082e34d465983ad153a2c7c59091830d621aa46c14cb3866a105c69a906f230632cc5208a3b12f6263c88883e311962a7459081b70d52429a659c417066a2404659867512ee444454e8b210d623f7203cc39500f136a620b833519b2264448088ad227642841f187cf030a278203ccda92012391c20b833500f2401c8048e47196625dc75a4cb3920219fc89d867d122e25bc20b88ad0f8219d419a898f19660f848b28005052d3ad680489010cfe44ec723867d11f627ac20b867500f20cd41ad85d71d6a40c47ee86b307c600ec01b899313a2182203cc07d00f201fc35590a4a013391c6d490be9c8f221419a8e469b5336a420b8afd192a2c0470088e515d240244d189a10e1225ec66c8c61115a304e10b8c12a17f105c19a8d27217e401e5208a3b12f627f44c78c61200e0f841f19165119608640db8809052e25bc0408037071142fe20b890121821aa48508ab5217e2ae28c1c6af0efa3662837c77d171941764728fd099173a3c5668a8b161211ac82e86390c662cac5d483ad191541765848a8b159a41741ca8c8b882e0cd46458a41147625ec4c78c6106b6401c1f083e31196349c10c80d3036e0bac2bf808111e625bc8374c8b882e0cd448088ad0cfa19fc6458917183628348c187d7159625dc4c783e107c6232c6939185836e0bac6005183866a425c4bd905f06b6034c85650979326425a82ec39517522c245458acd082e0cd48c18a41147625ec4c78c6106b6401c1f083e31196349c10c80cd015a06dc175857f010223cc8bd896f17860a5c325905ca3072ea45848a8b082e240486086a9217e2eda69ac09b15b22bc469a8aec9357009401189ab190a42bc52d516d825e368e49f89d68e0f04cc7478da30e0d360e68690a711953436480913b0cfe19f46864d3581b2444469a8d82a1431ab43558901227619e433d8d0d9836343275ac1b703760f8c75a89929fbb45948524cb3882e0cd44c783e322ca349c0db90a08e0f105c19a8be1159a2a2c58483af0eea3f746598a2b19b234cc4c88901115a3d442ad8917141a1f5c383909787c21e1c4654707945633644808417115a156c69983af1ea226443ba846f08da3f7c35590970e0d45262fa91178ce2240257dc6790cf63f7a4f7ca3b134e1932499c997148d04ce19a83d92292) (ReplayFast.packedGroup 6 0x232a654c2a70f6501968eb8ca914da01941c892131452303c77552158d4e3e92775c011001e003455b8a2710da0cc443b8eeb15021d6c542874f048a389a909c0650722362a8ebcca920ef33545364ca980ca0e44008800f001a2adc513833110f221dc52b8a4f006200840178ca91d9e29d48eb8a2f110e28ac5148ca319b234cc90a87391502486453083bb078e288450f919901b23d4c1ae9213043a19f483b521995020044007800d156e1dd4513520999b24824455521590ee00c40179215242f1cdc54052158022003c0068ab7144e28bc1c887bd1ede221c5158cd91156064433e8a291a66328c19892130eea282a909c39114ae293c008800f004200341dd83c71442287c8cc80d9121e0d7410e902d124e1c8c2ef52118bb20d728ebcca910e6475a904cca313b21c7c2ed4ca980ca19c41c88011001e003455b8a271b1628ac66c920919522a02904c87700620044007800d005e1ce43de87eb115628ba6c5c011001e003455b80b3910e289a032c011001e00340328a21016628e49048d8b146d483e1248c00a4130044007800d156e289c018802d10f217e433883ab110e28ac66c8dbf241228ba059cd8b016548360f784baa40f00ac017920a9b170044007800d156e289c43b802b005e3bac5408775241902ce008800f001a0194510887314da02cc2048421145e22fc3f58a810022003c0068ab7144e32a63b98a2281670044007800d00ca28840598a6c89bb07340a340b38022003c0068ab7144e0eac1988c3d14ba0044007800d156e289c198802d005611944438a29146a303c4838389091604040ea814680cb019c03283451b1629a42048ca9240e29b422a8fa5241229d4008800f001a2adc513839f0662295c5278021110e28ac5148a351946264460789071e0e0f844658d271f9a0e242458489036e0bac0fe80b302fe0acc6008c1b09ba346c33990c4a41321e4018802d0d3217e2903d2070022003c0068ab7144e362c204834514d200ac0178445145e4824515888707464836530920b864e0a2a904c011001e0034439887919b226444578f070ce2054c767866914ea19d44f85207868a29a48e7c6a71d1d32a61a2846b14d12ade55b8a65001a003c0088ca9146e473c43692058c5a47364728d3e99532adc53291cd1b160d148e7886d00ce019424084550c5a32a28e6d1cf0c5a4732901c74d24031d4c413825aa39b2adc532834514d20efc536845d0722473c436833110f221dc008800f001a3bac4478a8111ae2384517801f08221f3451e8cda956f0044007800d156e28bc46b91cca3fb1be437d88eaa3ef0a1c14582f5065947be6518cdaa3d3007c43b8eeb15021dbc51151cda39e21b468f4d918ce2230255bd1cf10da0044007800d156e0e4444a8631072e287a55bc8771dd62a048e791cd14ea21b453884e3156e25fc65591e91b2229848f7862d112947be8e791cd14ea21cc43688790022003c00683cd0bc619c433a89f10d6a19a431691830c3d47a68e791cd14ea21b4008800f001a036452e8631112a479e1e691dd9b22282a55bc8771dd62a048e791cd14ea21b41988011001e00348ee80d914ba18c444a83cb079a29b45058421156d47768e783310022003c006835b0842323451b51cf90da0cc4008800f001a29e48e78a2f23d247dc53a85af23ba28848fe8a1f01b247bc5409201151a23844488a7109c646cc2ef8421139628dc4c083c923ce0d726d1cda302594806007800d0022477451091f714ea47f450f80d9239e28bc8f483310f9a48046cecd9d06b54806006800f0022473c51791dd144210843ac8a37150a23947ba91ff8ee2282a857d0af06b947f64368639111e003c006801123fa0f34505887711c2007c7758771150147f631c91fb801a00b4015815123d705340f28120a3bb473c016802b23d6297431c91dd078a41ba8f5ca79068a29a48fb8a7523d200340078011239e28bc198806700ca042c8f588e511c229b422a801f08d610446c58389078627f450589a323f30c4c55951f790f218cc76f51eb866229e408591e9068a29a48f583bf14da11741c4898b12a226341e185af10ca182427c8011001e0034505886d10ee3bac5388a810ed61bdc5428a250e9a1d4c415825aa3e7254475d51e9801a003c00891cf10da019c032839123d229941a28d8b08aa239469f8639143e0e8471e8a60a3d30e444368397193629728e7ca7910da0044007800d11ae47a48f988930c72287c43988c108120cc443c8011001e003408591cf14da0e748fb8a65068a29a422e91cb07121aa4353898513e2264433481531e0d47de8e78a6d073a102443c8ecf14ea0cc4008800f001a0d44722834f0d4e310435489f0a3e721cc46b91e91182102443c8ecf14ea29e443683310022003c006839106c628848f986a71c8a29748fac639111d39162d780d91c8a393a8f9c00d001e21cc46b91e911820d8c1a7801123e631044f851f390e6235c8f488c114f2473c7328a6ca3db1aa448e51e98022003c0068a2323da19c453c869914ea0034008800f0d1227c48f78a810d5247a452e83cb23e3358453651ef90ee3baa8f6c8d723d721b444851e98b5e138c72b85daa3cf088c50551e58a2a1d5a8f1c759003d47861788c1ca3bf329c2ed51dd80ce01941a283c508aa362a8edc4e509be305a8ecc9271475))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c5488483243d2a165348a7902160ccc45d8a6d07260044007800d145e1084542863314ea29c428fc0d90b5e46cc1ad897712fe292c698851e950b22ec536800d001e00445178a6914f2042c54286711d91272606c89c91ba52a1645d8a6d084229a453c810b06660e4c018802d0bf629d406c835b12ee303c7034a698c5a48e453a8a690ce2036443f8333117629b41c98a8515220d6c699846519b52a46008800f001a1024210840b145e27cc46b8f24950b18b491c8a7514d221fc008800f001a17244f886751c4228ba534c8bb14da0034007801111da3b0c51748ed8c5a359245dc011001e00340178a69244e2a446fa8a21066622ec517889d086a236476a88c10f7a19c491b92251c722a144f88a1f0b6203645308a3f10fe18b44499171079224a44938a0b140a25dc1ae822311d929862d88dd30d52395a45dc00f001a00440178a69244e2a446fa8a2114c228e41998481149e00c40168011001e008400692370c6641bc47285f7201245ec50f85ad10d6170433889f1112629e435483c90216282c53880471c9e273c4eb8d3313aa276449f898d1ea6193c326812d025e48ec1c584c3015a077412388ba94c3489c5488a6120ea2a028dbc12d1c1a0e2a83ac8e50baa0044007800d005e315c4348cf123b93d0612585031e8129869138a9114c22974542c63920dd2986007800d002200bc5349227152237d45108a61150a41d45058777144541d643e80d9072e0ccc52b8a4f005600440078021001a00bc1e48287240e091400f87cd1b3a10a4213924506ba08748db88ab14823b3483a85dca36f295c52780210cfa243c472902d112e18b453c8a710216138c8db52458022003c006897712f6303c520838b115604040858675147e27c43168d2e94c31d64546875f14c20f24903506b902a246a476ca81113a019464088bf151241ac3cb88cb051a23b2921c473071206ec46652418ee629c291fc427227148ee23981070711396e4438e5b0c11489e008800f001a489c5115233a462007a913c0310022003c006802f0ee62a046c687671435488e018802f0e751ca64958865195626042ef872906b9363e34c88c094fb170c2fc4a6994d2488c53e8d8f14ba0044007800d144e28bc9138a210732332c0f7800f001a00449138a21073211ac19d802d00560e240808147078e47728afc00d0022003c51c863522bd363e008800f001a289c517846b06760e946c78a3922be1a643138ecf14f216b42e1810b13e20e24881c6a9131625447274d8f801a003c0088a2f144e0e94913846b067600c40178ccb070e363c9198a810fd61cea6c7c011001e00345138a2108d600c4017801f192a440c6c75233805600bc12287752465440e06c83a508d60cec52b8a4f0042373c5158a291a66303c1ae8e8f1196349c1c4838703ea06ec7aa8103180242348814a7d801a003c008922314fa28ba91cc5c11dbd472e37a8ed094fb003c0068011244e288446c8a6908d60cec91b922514fa48e43168639239629e450f89f10216036471c8389081230ba91cc00f001a00449138a21244a48dc46c906f2472287c06c91711256249c655897706b6102490f88c0a2e3003c006801111b248fc512917115021bd491d523f8dfa48ee7008a84a47323648bc51cb94d211ac19d8011001e0034316863914f2287c35491caa0df0f2c8374a7da44a2364008800f001a16bc2d88a3f13e218b435a8a7ca44b0044007800d147218cc8af522394d248e4532922524462a42912d23914ca4894235833b14ae293c4438a2b1452348c66c8991181e232c7478d2707120e1c7aa81bb010225bc91d523d8cfa22aa91dc33b08d64344032802d0022003c006802f06f20dec1dd8409141622b41f08247212e0a5a91cc011001e003491b9239144e105c235833b14ae293c0108f6f110e28ac66c8d331322240486888cb1d1e349c8648f510ab634744f05239a46e105c235833b0022003c00692390c5a18cc31c8a7914ea287c08580d9235548e6472846b112e0044007800d07920f2c50f8011001e003450588e5246e0d4419d8031191a223c53c8869021640341c48a81130a34cc565506f805a00ac8375237805a00ac1c883970732297454892358c7241ba8f9d1f3131548b62d8922c9337043c303442b91f6266c215523394c20c9c1425231806200bc3b687611b1d48be018802f0eb6485a916c0d92321488e032802d005e488a915c927145148a62048f6ea44f0194016802f088a0dea912c06507220e647d18a64a4470efc1bc5221876230f290fc011001e0034338868913e248762d885dca437203435788d08313123c0c48488a42747a4245818b030e38ea8f4c191031a38ea8c2c8df117d34563578d14a2c304b48b081309b17095c55bc31b060d06b620b8f6e80cb0044007800d23d20194006800f002206b446d8a2e835b019443c8031005a0044007800d035a28e476f86db0bf106b69098d8b146a241c5148c0f145626446998cd900ca239c5368ab70022003c006833114ae293c010918513e60d1451084211b7e301c2328389070e0d64245818b0cfa232c69381ad05de48661618c1ca30b295c527802108c2104471a8cfd21a2349c1f183e10916062c33e8c1b2309484e03288e723e1362e03288e714da362c55bc011001e003455b839f144d475e2388eeb9eaa) (ReplayFast.packedGroup 6 0x1b8442e4a9b801a2a6c1dd8f9711ba1114044808b13da486446288c11a961fac439889d047a11fc1bd921f833612da90cc00d13da3bca90bc8bf240f227423f4f9795360efc51383bb11ba11141928f96a3f706640bc4f9794163e5c3f5877514213e5e00689ed23f52a6e00689ed11ba1114044808b15360c9c1928f9723f73bcc4624f97801a352c3f5823d1f2e0dd40d1887311812a6e00688dd088a2a6c23f84b2a3e300344f6869f19e6352c8afca110eda007a889d15f144e1f6c8898a22a3cf20144058ad7143547761bb837b078608f28b8c5af1239457e00687e913da303444c88d7001a113477988c08443003411051138ef2007a60ac1fd04a122ce21088b289cb139426f8c14a1c707c437650db8e22207c3a850d582121ac43034cdf8212181c0d8812a9513181c544812a8443237c66f421b8442086c60b50c7843a0cdc1ae50bf821604aa855d11318c141de4508711105632a283ac7d5084622b2804ca4b11753bae42186ec951b16dc3548dc6950319c46df426b825e09ac2474a658d5a233245dc5b7117529662d38852949f11a460e48bb8d52181a176c8d911210b862d7860883ff19942cb87b0835f06bc0d888cc80cb03642414055915a00be66c89a0805b079c374401185da0042010c1ff03ea0d62008c2e10911003e38590d4801b019452c802d0022003c006802f0042299452788bb144e3bac546900915020dec20492230f7a01547b78a2ea0e7396430450098022003c0069009144541be19f85b513b14026008800f001a22ec3b98a269f4748a41bd4eeb8022003c00688bb2462289a767c4db182d394e122838c97db042c82b4a8983aa377a542c9fd13a22fb2536c43b06f52976085838c94af137c2ed4a4f8042299403283911f4522ee0108a6500ca00b4008800f001a00bc1bc83c323b917ce33a88ae890716c433a85dc8577238470040b9883a0d64059c2bb091102ae06980b8812b18ac863403192ae089a015c9a119b236fa010c8bb14da00340078011006228bc210848314ba17cc51f862f06660e4c52b8a4f005a00ac2328021071204040a481d50916268c4bd835b1196349c92180ab0aed00862108a57149e00844c289fd19b234cc4d18c071b7e0d646c8848b119a232c69382c30ab6062c17281b1183900c601886a7150900c60068011001e00c446b8a8880cf325450d4031801a004400785f3147e00c4434887f1102289c9178a1a806322ec5368465090629740068011001e17cc51f862f06660e4c01881010712263451a888f016500c6767848314ba0034008800f0be628fc317802d005605240a6861f0c46079443a8031012a144c2c38a1b117629b4232848314ba019c008800f001a3bac19488cb101620445468e5314493bae008800f001a0f349178a2680630034008800f090629742f98a3f0c5e00c40178eeb144e490490b4f3792ba0942775c0930022380428b4ecf917641da72bc30508f937964bd89fd120e0d641c382651b2117ce2f98011001e00342418a5d0bfa18e48f391fa9b2310842444d1986660e4c231810f071129d610f90aa94e3221c68c848a8be7120c53885f314ea0044007800d144e16bc19988bb14da0e4c52b8a4f08ca221c5158a29146a328c6078a4b120e0e24909810f1bca3b7c6c8848b0912076c79b90e29b2316bc45d8a6d0726221c5148a4b1dbe00340078011145633646998c0f1946119451a890724260ccc1c4810f1cae28bc52b8a4f0042102420e840b13e622747678c01183613846c88e489dbf1abc27f86049d9f22ec5368393110e28a4607846506663baa6f2c00d001e00442f98a75144e22ec5368393110e28ac66c8d331452303c6518465146a241c90983330712043c72b8de5145d395e45d8a6d08ca0ccc1c98a57149e008421088cb180e36fc1ac8d271eaa19f490c4de58022003c0068a899cae289a53cc89d118529a61c9845d1bc917ce2418a5d0022003c00685d50c6a457c51790090d0a27c42db8edf201219c445d8a6d06660e4c43a8421006200bc6df8a4112f624a41ac871d242d120e5348671001a004400788bb14da0e4c1998483144e2a245178a91147217cc53c810b0842295c52780211b9e28ac5148d33181e292c85283590712429c1c581f51d9e16b43048e4f217e29c427d88ee9d9f19c476745f3806200b431385c10be53b5626f88f295130034008800f117629b41c98483144e29a43388a89081627cc44e84091182395e46d92329c0f2334693892495130ccc52b8a4f005a00440078021001a30f451c8ecf22b616b453c8dcf14e2042c5158a291a66303c52590a506b20e24853838b0c1213ec72781f511de42fa534c011001e00342418a27117629b41c98a6914ea036454489f10b6232c2544c00d001e004445d8a6d07260ccc2418a2714d229d45488a2f0d12226c06c8e61187a41cc6588a2b0812107420f85ad10be16bc2d98ca31a66280c51f85e306ba1ad433285271512288a6b2c46519292a2652b8a4f00423a7c2708a811226436c47988c3151207dc3de879a9523108461e4a698022003c0068031005a29a44f885c30d0a17e2534ca69150b22ec8f84a698022003c00686a9147e189c91c4483866622ec53683930022003c0068a6914f2042c54292250906147c511448394d229e4542922501b2042c19988bb14da)) (q (ReplayFast.packedGroup 6 0x21ac4f685f501ce389288fc06315e616bc30284f90e9a219c89287329bc729e45898601020230c44438a2b19b2328c54b80a7014a025c52a8671115622bc3de82c51bc6233446481b9100a0bc442b8b0b101a3af43e78c0115e647a460d4de394f22c4c30081011862221c5148a2b19b219c445587bd07be292c301868515e64a0c688c4d90e6529e60428083010e29e43f087eb160e2c2c71986a925161a247ec4a79994a2c0c30081011862221c5158d33194617f40428083010e1ccc39a84d9042e34448658de315e613b428a911f019a17bc1ae8361066a102453c8ae6a23f02140418087223e3f641ef86a90bea23244358dfa9bc7028c05085af0bbe033406c8de29a231cd439984d90202028c05082311a222bcc2d792878bbe03340a48e249a2313b44f685c701da17d488f83de9863028c0508c308c0318045798ca50bfa028c05080831a224a1c4434d118b5e2c0c0428083010e28ac5148ca319b2292c30388bb25163f643388ecb0d12176c3848b1309b2344445546019d7a1802740c7bd10ad18066528b030bfa4a2c74086070c1613e49468a291192303c4669289251e0914300528f900a3cb43aac8690ea94a362fe9289110d3a0657780a7014a028c4e7895119b228cc3b9877915fe2c2c46488cd100a116c42b87bd0fd62c4c5f88887115a2bac1c88e80a517029c0518f82a513028c0508083250f0e441d28adb250b053c0a880bb02414a0e2d780a70146028430286090d4e040437486710bb6328c5158c31110d4a061d28adaa4ff03cc2fa527d9ac61ba293dc7e309d61ec42ca84d6a4f30c9c42a527788923032300c8630c0144a65fd9128a4eb068c6cf90dd803603e2559c45d06762acc86e83e0a4e7228415487b8a4d70de41ba81a124d549c61a2837524df10dc21c806ea4db0d1c387837906ea1cd439b81a10ada49ae16c806ea4d32f54933c7791729307e38c87a105ae307c6ae5265915622bc3e7841b121d498e433886d0802101c0d282cb00dd1766219816d034d07e626d85d906c20d6c16181f90672305a930c30508fe0244418525d8b82497292fc70f0e71497631485f0a4b715bc0d2806ea04b16f4812525985ea215a92bd255113a1a7c7798d4b087a22fa4d6c6530c9a06d40c289aca4ab227446088bd087e352a929c899181a11344605251918223144388873249f17e4398837aa49b095c3a7520590fe4812925c8dd064e2172504c99714114926342915aa48f232c69381af05ca3002772cb8b1dca2dda922c3490e2221b41a38ad7068a3ebc266874ca483017450787d6a3a3170c8e88dba943f2b6c00a80170026287a8e5c333239548e61998393070d48de06080faa467068407b5231a25e0e1c1c4824b02162c9a897cbb3225e2da2917c37901823bba914c0a501420a128ddc3111839003600691baa37b00348de51c1801a47028b5c00d22d5427e006909e99e7003467951c7801a471a7b0c00d1ec136960068da499af003466b4d03801a340a823c00d208d3c060068f00a11f0034847507f801a41fa6c2c00d1b09413e006904e9f7b00347de4fb3801a3eca7e2c00d1f89022e006808a9f6300347d84089801a022201fc00d007d0236006808c808300340204fad801a3eb2021c00d00852b5e0068ad69f9300347e44d37801a34da77ac00d1de91fee00687fa9de700347794d5d801a35728abc00d22ad3d8e0068f629ddf00347774db9801a36e26d0c00d1b41352e0068d4a99bb003466e4d89801a362254ac00d152932b60068cac949b00345264c27801a309a62cc00d18b101be006806e984300346104c0d801a3032612c00d1849489e0d281990805050600681410082010c43688770ea6457e50d8a110eba288a513c56d09e50506006869922be21e404689ed0fd633cc3fa85ab028217d4913819b0dd105060a08633144d489e006808d22be1f843fa854913da33cc34c887310da21e40448fad0bea065433686c28283457c3f58141003d485e27985f8a2bf1a6443988bd11ae457c00f8141144d47c62af85468283003443688770082010c3b08140a3cf11944684dc19b82268a8e4c39f1b81457e43991138d323dae46d88bc9a7f1dec3b68a0b046e284264ec2c905552a6e00691e682831d4c50d406791be003454d801f088a022c04689ed028232741dd832b00d20b4c7b088bf10de219c44e883113e611ac56b8066993b00340a08a9b088a022c4f68c9d1a7e21cc45f911305a615bc195806f0ffa068c11b837c9a7f003400f89ed06ea0ddc16781a31dea03e47b5889114461de45134c9d801a050454d8445011623048e4887306560dd47be823722be289a0a0c00d088a022404592170282481c4604141801a11148f884bb0ce227b49138f61242e2a6c0448041011600f490388bf19e615bc3fe82d705020dd41be8a0b10f221b40669229028203cc69f8fad1472289c51f83a3193948a634c80f8a3e3003422292170112022c1df8a27240e47c2913c00d242e1114044808b244a12ec1df8a27240e356c8f8d1f1117d4896222849b033e066c460922390e60dda90bc445096612dc1df8a2703da003454d801f088a27b47b08a25242e33cc8af5217801a38e44f8803f0086231445f86cb10e2219c3128e4b147d3e5e35488c8953700342228089011623747cb8a9b0fe6231490b9219896e) (ReplayFast.packedGroup 6 0x432a135c4810d4e17f46ff887d010e020c3618745010a228c1a28c4d0ba2173c32f89ed0a2a1d4c23e820f080d017e03085af15b60d8c58985d50e8a0214041805f010e261c33f86750cfa3f646f18b0f11ca23845758b0b08fa39bc571826b0812104457388a3068a10041ff817501f20dec1bb8209111227b42e7887a84d711941ce810b0e8a2a5c04b8a5504d6336445687bd0f9a1f4457f8c1b12ca2b7c18984891346267c4fe89d119120e3486a920e84d711941ce810b127226144d089cf071a122472786092136232c0088311101609aa737c39d01b210841998c2f1b8909ae04b8a9714aa243c8cf833d122e257c60d919518020e340eb826b04a1397e4078f809cbb03641b04de3910a01842fe85d51bc532265258c889c9b17440ba88a30cd137f654b809708ce11a46004d4584620dea4c3c0610bfa17544c38b0b11c237f261ec4671a89261e5778083010a021c61e8fd900c216bc56d8363162617543a287791bee2c3c57f89c7130e22ac5208ecd0bb6374c26c8ae30e6e08dc3be8ade930f1d1403187bd0f822c1c44f873309e2173c2a28665130e33ba6fecb0f1bc718ec3004c3d8c7a0f7c03085fd0baa029c0518083010e1b0c3748c3d11ca18ea61ec0611cca2baa030c0a701462bdc70a8061161e18b46f186e911ca1a9c718499991421ec21dccdbf0363352424140619bfa2b6c2ea80610772397c57781b103f3239c4e241b195b6175403083b9010602140438e5d15ee39347378fd90b92221470a83631626017c57581f915c606c43348c3d10da26641eb8377017a03e20d8c3631626221c51a8907146634c45158cd919462a5c04b8a551146227c5738b0719fa10442308e35102e205433f8f6f119a1f2c0d8914a987b1d14334887b068a3aa20fcc887145634cc66c8ca3152e025c52a8421187a36fc60384e10cfe07e2737c363162616c433a8745110e28ac6518d110bb539361b18b13152e025c042808314aa021c35386b51c99397e70a8af706c62c4c54b80a70146025c042808314aa021c37686a70d6a2bbc726cfd90cea16c44438cb11456035c6518cd913aa176c2f988ab1b52193446488cd09c20b140da857b23c1018672e8e15014e029405180610dda1a9c57787791192393458540618812397456d8af706c62c4c2ea8745010a020c030805f010e4a0472f88871456328c66c8d330be622bc7ec867f0cfa1ad42e48aef1cde2b8c7458b0b11ce11541a288a310f622043b38b029d172bdc2e48e150e8a018c3e08b07113e19942a28e7f89e21cca737ca97012e29540fc8c3c9cbf102472f4e5d9cba102494087bd1cbf0d8c7b78b129cbb1ef470a8af706c62c4c2ea80a70146021404180870772397437686b51fb219d47604e5d8baa0ee43de888515ee0d8c58980850106017c04380631d162c2c3ec88e715d63dbc4438411084228ac5738ae319b20d1445586751fb21ad44d280f906ee397c1bd4e3f869627b2709c41111590ee656d839107620ee45718adf046e384a70cc423091106c60de81bb036204ac097848b019a0364023841115c62b7c5738237068a0dea1b1c36311ae2c3c46d8e9c9b8b119461a49438a8a19921b1c36312862c3a680c2ab0f750d8e362862d15de371405380a31cfe1bb43538083010e1b0c71c836315fe34043ed876f161537fe7338ae69a03029c052806100c6390c3fe436391362bbc3a28085010e34043f08b0b10621d8c5818feb10fa1d3c28a88910b9e131443d873706c609c472e4dc5814e028c73f86ed0d8a020c0438dc5161e18b470c88bc9b8b39fc4628409014e028c37686a70d8a1d1404180871b8a22f444d889d0d862b9c317862715b62bcc1d288871456328c6998dff119a2b8c2308e3e9b8b371457f4e2d9292076a6b3c0a70146359c3744dff81b230f483883609acf1ad46ff4c3d876230f406c8d669c4b134428b4e0b857e12226ffc60115ed37ce0ba8404828b051407f4c698cf222aa3a2c745161e2bbc3b3877318d13566326878511911d16577874515fe1c245818d590e8a2bfc3858709014e0294042808711c238b26c9c67511551d166c98dff16161c6c7568869014a028438887151be61d147058adf1c4a22341444df3814e029403080631cde37ca943c02f09153ab636289c71d5a2c2c4718aeb25163582756c9c7014e028c37486a71d5a2322941c6a71c6548a60ba866ca23f132c2794ecb8996289a712c0611c7a09049144de38c5a1b12683c9d9194b261461a4c31939e393a53ccf2b04b5031e06380c510f518065778ca516061804384877315fd18065778ca5160618040808c31110e28ac65185fd010e29e457f8ecb2516378c57988c9100a389428a85c51a0d389694581010146028404280630ea21d3443585f109e6042c6b0801d15b62bac12d83c7029d378e08080a3014216bc271928694f32bbc6528b030c02040461888871452292c5158cd9152e025c0428a5514f22c4c6f1928b119a232422d81b9100a0bc471287bd1ede22ac2048191223e2bcc2d7867d1dbe181460084f918361d443a684270832108c4338ae315ce2bac7958db304b5447e88f91258b8a42a288fd28b0bfa021c28a87510e9a21ac43385f502163a3c56d8ae701ce3cac4f64e25a51617f405380a5010e215c5858e33160e447c399873509da14543a8874d040e))) (q (q (ReplayFast.packedGroup 6 0x460a75fc71121813af602f80150026005c50d4eb980be00540098017146d3abe02f8013002e005456b4d2580be3492756c015209d3aa600e823a9d4f08ec39c4e9d927e272a74dc4351e493a5e10b84d90e753a0641987b29cf7226c78b4e77803208c47774e43872639da71fc34b10f538ee10387529c632a9c1ff4e23803203da70ac01b02ed37f620b8d9c9bb703641cb835a9b9710448fc4d67872e2412672c6a71a2d2c4e0798b0f87820de2585c41711592c1e11b8b0387760dd257bc46524712bce108825a95df09146634aeb9a6204c2573c515003a096a571c8e31fdd2b6e1088260952f082411e4a558876230a50cc2a90f65271e00c80fc8e8b117471142e389161244171831487bf0ccc1c54363866628620fcc4f3014f006c07b40a5857e0b1424840a388d22332050c2070479025e1458289040e0902043c4cd0a2d018e3ed88bc80bf2bbc0528b0f03f2021c1b18b1300c62b9c208805f15e6025c52a84610146028457b40a380be2bcc0318ae703f20f7c05380a30c4e1ba4362c6a71ccd18060c5848a814b018c57381f908c2028c1ef80a700be2bcc3198e428143180431a8a711ede221c56d81d9145628d466c890719fa343c244855b057e2782043c05f15e6028c0508391076e0eac56d8ae30c6a39f2042c42101070ccc1ad406383f233240fc86c500be2bcc1b18b13012e02140418a55010e201403188a311423f645838809102a2c2c4708b0f014a271c57b86010d5218d456d83b70e89271e1b18b1303f20f7c02f8af3014e028c04b8a550c4e0e7c37486a70e8b221c7b78a2b084a108c66c88ab119a19e460d8dfc814b029c0528e8080c71b140318b070e8a2c3c4708dda8e8b07e41ef80a7014649f40fc805f15e618d456d83b70c4e2bdc4438a291496303c0318b07102e205454b809708ca3bfc4e34063900a018c36288e1161e029c05287731d71018e0fc84811616201436283df00be2bcc1b18745014e028c0418087101623a4581863310fa1ba403186c30b8645ec2f8887b017e2b7c71f406381460f7c05386e900be2bcc3a285c10d6a018c43d49ed8cf619e460d406391420f7c02f8af306c61d1404380631f160d342f889ed15bf13b475349c798022a5c52a810b074a13ec1c4833d067e23ba0fcc6c515d623940fc8b0e938b00640bb46c587be017c57983631626029c05280a30d8a1bb431986a7161e2bbc4e28b0b138e2bac56f8a2b19b22324466880508b6216425b8aff8f7a3c4a4e3c0a701460f7c6b186ec938b029c05183df0dda1a9c71883631626029c05183df0dda271402f8af30d8a189c57b8633161e1a9c31a8adb1c5e233422d8a331a6228ac66c863d014a025c52a8d67097212dc1c88409115a1f3c3e889e1031e062c85f49c580be2bcc3628627014e028c1ef86ed0106021c36143df80be3af4579405f87be017c05380a3010a020c04385af0b622bdc70a8fd90c5e1ad437443df80be339431c8b0f15de2b7c5158ca300be339431c8b0f15de0f7c33889c7138906e60dc8606938f0d8c58989c715d6017c6728639161e18bc2ea80a7014a028c4738f910d4e233422d84b709723afc20483911edd2b7e05280a1010a020c04388870ee61dfc1c88aff15be0a2c11b851d8732432a1efc05f19ca18e45878aef0c5e2bdc4e38aeb06c62c4c05380a5014602840428083010e018c71d85db019a138c57f851d07be1aa47ec8e7b1616239c74b8dcb110d3a5e05380a5014628ac66c88ab115e1ef42048859130e12da73dc05f0c723a6a1efc5db0a3a017c6728aef09c62bfc3178af71c76033431c8b0f138a017c31c8b0f0c5e271c57583631626175405380a5014602840428083010e018c4738d671f22221c1ef8dcb8722217425c81470fb211fc4d281208a3b017c6728639161e2bbc3178af706c62c4c05380a50d4e1b3c3bc851d1616217430287bd1d2e273a6b3c0a5014628ac66c88af1b962332672c9c715d6017c1b18b13014e028c05080850106021c36288e511ce2c3c58586011c2a1ba46b386a71fb219d467285dd019a05441e3877b15bd33967668a4119ca23224e3c3631626017c73d862f15ee2bbc2d78ea9145633646f18ca31d16271a6f1c425185319fc45749c79d5228d4483805f1cf618bc57b85af06c62c4c4e38b0f145232246f18123152e025c52a8e9d185223ec60d891b129e37f40ed88cb05ca0e7c2474ea9938e2fc45874c2988462a5c04b8a2b1452336464488ad12361f543e587d108ce2bfc5838b0b119630a440d8b029d3b017c4e38b0f1bc60d8c5898123012e29544a4890f03b60e7c21188871ede28d415f890709213a2e33e84e10bb539ee4e38b0f014e028c3008e1524f9271e23289c69bc711a44e38b0f1bc623324e3c0a300be18e44e380a71c87333c3744dff91423a0a6f1c05f010a020c04386b10d5a2bdc70a8fd90c5e359a186c39f071909ae18691ba80c3193445585270f7a1ec202fc05f014e0294051826b1616018437686a71c8501862ea805f0d8a01842fe89c70c75261e22d8c7684d7018402f86c50bfa175431d83631626018402f8adb014e029405189c70dda2bbc353826b15d6261c1df8e7a930f16bc05280a3010a020c04390cb0216393c199839713ae147c4c684091d5e30d2135cadb0d4e34f458180870106021413588899cde) (ReplayFast.packedGroup 6 0x23646d2508d8b82170c9838bb90b8e171451f887110d616b443a932716fa4ca45dd841126564cdc9918bb706764232991c5c1260e2ee44358c64a11b1ef45d788cd0d5a232c4028d2715ea2ae453b91651012202c6008bb517664ce45d888ad264629041f1892902b6423299cc7e31fd61d3c95e820f0f754cde2e085c3175e21d4438932917764c9c5be841126564c1c5dc886b0676232c693933718ca2eda99bc80515ea2ae453b880926462ed499ac3e126670a343d9533184560dd2997c8c1117a4cb63f891c0a6571704983863317714ca62e093071772235c31985c1260e2ee4435888ea64f17049838bb910d625863198960a19310442308cfd1c26122c24486790cf6382c60d924695f728ac66c8417066a432448049ed945633648b289ed15f64c964068fe295f711bc89d8afb123649924f6d1651456336489d88cd1a4e1ab448d8c0113da4992991c997148e4594466913b115e1ab433c867b18394c861528014a63f237c6ad4fbb90e23daa2f4c5e9089611347dd45e990f221c41bd931b0bd233cc461531d90222eca98dc87901ea0dea98cc1f10dd14c5e219843100dd4c561998a1c8bcf21c443a873909de179c4619313887e4c4621e806ea61f14a460e4fbb90ea01bc6798fbaa61b11945be530b90e221d462a87b3184a0b642b18802a6131dcc5c74e7386ea39cc1bd525791b6495a983c5c10b8a21ac43a930717663fb42e093071766171c2e28a3f04aa2cec3bf8b8e9fdb1d3c7f68752a60f17043b38b8ea60b140c7684a139196349c5094e0b858a382a059c2c10165091e1cd833d048e389a93bc3f92595017e02f9276983f017c60f525b80be496a931c05f24c549ae02f926aa4e3017c938525380be494a92bc05f24ad495602f9254a4db017c936422180be0882006c05f001946f602f91bca383017c8e0516b80be45aa679c05f19e5471e02f91c69ec3017c7b04da580be369274ac05f1d29335e02f8cd69a07017c681504780be411a780c05f1e01423e02f908e9cab017c72a4d8580be36127dec05f1f793ece02f8fb29f8b017c7e24fb180be3ec200ac05f0029004e02f8012802f017c00b4ef580be3bd23fdc05f0ff53bce02f8ef29abb017c6ae515780be455a7b1c05f1ec53b4e02f8ed29b73017c6dc4da180be36826a5c05f1a95337602f8cdc9b13017c6c44a9580be2a52656c05f1959293602f8a4c984f017c6134c5d80be317262cc05f18b1012e02f804a988b017c622406f80be01ba610c05f1841303602f8c0c984b017c6125303858a10aa8fdc40507fe07248fd522b8b5e48ac44353019a1e2f1a97fc05f1d5a004c00b801500861d4297ec05f0d221a3403752fb81e606740cf91c510f217d20aac91302aa15fa97cc2d504814bde02f91c1117e4bd616b837aa173017c00b90b8a5e7227c3d852f180be3bd43ff52ef90ea4bb62b6856f0bf14bae02f823712ca1cdc2b6926aa5d311945c352e78c323eaa972c6eb0dde159c2d5526f80be49ba971c1a508a94b8616c82d706f900be0178e12a5bf017c60687b29dd7210477550bb80be005c85d52dd833246ea96dd2d90c3e17042e680f8a5b302ec08d4f6983a23da296bc86d10ee1d4c7cc92d58606096a969c05f0d2e1a6c03752d18d1a19b2967c7b90f620bfc15552cd80be0054009801713e54b2e17e82aaa593017c349869523823d82963c05f24a622f283fc05f11b241fa961c3c9227e2d649618b4ea58b0f2444a52c3a57e1d8c5ae52c191ca225a95fc3c911c6225a95ec58d099a151a95dc01d0a820ab295cc05f0a7a01bc34581670cd14ade43e874e94430d341a58a20a377071c8dd484d8dd6213437452b5833607c2959c16d08094ac64739278a55f256c4a9431188460c4424452ad83de1bba955c967121d43ce51a89071452303c515899119b2104419d8cfd1c2644ec7e683e307c2156c0c287c1121e00440fe90f2a5530c9425d52a783a21bb2952c05f10aa214c19285a91de632b446252a382320222950c1cd01952446235833b12214a7e235833b071d4a762d78df68227044c044529b8eb22d7294cc855058e0ca205ac0b502b94a5e71a8b4aa52b095414352938c5a186a948c5931a494a3e4088b5aa51b0b541ff528b80be151429e816d02ea01bc60f808aa513269c46688c90c9a0bc42bd8a12a503150c2a28514a4fb0cec5a5527b8ac2152270dc3931c3549ce8ec88aaa45b2dcc5b6875916dd483e3378665033205da8f0cb730f9a2db28ddc0c302ed467e3ae8759173146465ae8b590ec62d3a84fc05f0026427a8c1c1170c3d45760d0845895130ccc2d7810b01b20e5c61a89851316328c69889510bba19c45444c2f985e30d28a9c05f002a005c0098a2ea1830c0c756c05f1d5901e613180789f9316c486045338e2e14ca6e2c39d1b8939161998e44905f21a47e4475580be065403747518eaa1d42416c82d012620ba86ac5b122a5086e013821a89cb009c27245078076141a860c335232104ce1a881328a6714cc93d50b3866a48b2548c3b715213ade1c98eb69c8b0e5c7224adf89962b7a80eca83203942063f68fe88a1313042844fc990ea3f22838c82724993ede38a8fb6a09f1c649394f59913e3d627f2c62722b93e2e15c90b29e4b1c347f24ecb85f64202043c58d010d1cb63968eca993b082464e4f178186)) (q (ReplayFast.packedGroup 6 0x302c5b654b7919252d44058e8f16e552d67478b6ea3c7004c75e801523c552ce1298214a9632d74a57c39906b552b65dd8bad16c233fc59754ab84520852a54c08f106505c60b88088a94f1f3458554a584660dd2a51c759170d52865d487591749527e2c88c52a93b0b2c1bd549b88ca2d8aa4cc41707cd525e31080bb1f59525633294910cd949f6199927ca927399c5c1549183964f82468d1eb11a1523e413831f27c947ae2358b76958f054456391eaa91352245b6548d96ee11845c5548b96e211845c2548988ba2e02a43c8cb290b5214405880917a552165ea881117b5520e1df8376a9031adc2cc547f9102186aa3ec39916ad51ee15087b8a89b0744a265479910221ec1a6834b1f5941968328bb0a8ef3c5c30e547597762d841b18b2ea88f0d14a23547391464fa41508f090f72150c4195471839a427a32ac65525e6165c419546f96ea24045af546d99fa2deaa35c87b1f420d240444d8991b23622a34c68b00dd519e5d685af17754c7698e8bb4a8c7518c5d35465877a0dd2a31d14f174951860d181a506f54f7e04893dea8bf2da40858b18a8bb4d0c8ba449d89361274377545b96ce04cc5a85459975a515e2088b7aa8ab105c2088b4ca8a72db467e8b80a8a34d0c1bb536f860a4dbaa27c56b09e5513604881c918a619baa25c32527fd5126377849b1125511e937837aa88b31dc7845443839202242e88668a8830e94592541f914630dca0f8664a453228c2e8922880230084008543f90ce47429c0cb7517ba2f945f0938116bd50be9ee85af285d50f6312861b0c623c5aa1dc8311d5d50e62af84c709e144be8978b3aa86f4d0c1bd543596ea2d7c19a83e2a8672ddc0998b60a8632da40998b52a85f1f045da50b1a162296aa16cb6516de50ae3b58b32a8532e345d287631751509e9ec8b691c9e2c62a12cb7917061d8c5c35423866a102c1f14c87990e299aa10cb85229e2e0aa0fcc53098e0232a0ac5c3282a199a947d28f16b150765ef8bd92837204446954198dee2dc2a0bcb731bfa2d72a0ad3e10be9408e8118b6ca827131428a541197be20445ec540f972650363b18bc8a8170f041bb5409847e0b6aa03c013003d50165f483931711500e2e785d10119500619a850326914ffe46e8858a7c302f49f053fd932e21929c3c333270d4fee2e785d101154fe6449849b0de14fde7c788aca7eb01ac0368454a7e72e042108b569e832f545a28b9916563d045db53f18c2214529f5cf8f27d62f429f7c34b06024fb61518214a7d72f7c3df8be2a7d30c1417e87b2a7cf2d1c5ba807916bd4f964738858a7c707440e486678cce21c433553e1832a05da9efc09308fd43fe87f93389ad70cd46b553dd975216bc5db53db974e1bf45d253d996d216bc5b353d7992a2f8a9eac3bd23894f4e5ee914f17ad4f469e888caa16f42dc5ee53d1979620445e453cf97a22f643af8b48a79b1c5462653cb97aa140c5cc53c99dae2f2c37e8bc8a78f1adc33253c59e862f729e1c333070d3afe2b284f095372a6c40588091d7e286a9e0c8810c41464e0b681a1080940f68c9892708e240f29dfcc3b070d478e8f18a10a77b15bc97953bb80de14f47d853b9868a228c3d987dd1ec64ace93792b2a76f07340e38406a76b0c0423e53b3838e030c09053b198162dda3dbcbd90cea2efa3dac7b710de1ed29d7c06b00da115a7d9c8a11f654ab647392aca75b0d342034943913e173c4a14c378ba230da8bac23707760df254ac8df22ea2a529d5c8750e124ea6310861f0b26389275ac8e71d694e9e2b2856b0de14e9622587f3117d29b61a28a6ca3a3170c8e88c530cd944a643388691f623d8c89453a39c92176c2d88bae8c4701bc9a18622a74308ac94a539f8686249a9cec87b068e0d24021539b90ee0de29ccc7090e994e5e3849395845a315a9c9c4d918bd4e4611b8c56a71f4c1c315927ea71b08cc1be409581e602529c5c7090e9d3f6e0ab8fdaa7130c0412d5387882e2c2c9c2c93307c54e0e460844919e54e0620b8f48a6ff17dc7c480f6a6fb1b3c36485f0a6f703646ce4fc981b22d8c7e48b8aa6f31444021537789b643529bac42109154dce8608752a6e31bc435d85aaa6df0bdc42c536d8b2e07441828014a6d720ac414909ea6d3216c42982d306514d9e4ab8912a6cb151496753638a22144c0098042947f005c0098015147d242e4858048a0f333f41f1867120f14d860d180f8a6bf01bc27785f0a6b701ac0cd935aa6bb06740d2935b8b561ba29acc7150e2600fa9abc2cf06554d562c38514a6a718d496985f4a6a308c41bc534f809a053a95cc6b925714abe0fa82e7056a4aba6b7c3c71add4d3617581fd0e7e09429a5c21104160a129a4c5af1da14d1e1e484b3096a0c840cf806ea0d7205c835462381de0dda30ec61d0c454d1633a8650a687110c220806ea6833b6c92e81a10ada01ba99fc0f100dd0996334866502da14f4037401188420044244835901720994957c251255e089a86cc4650e82232a15fc421134629046c8848b180e36fc15f92470316436299ec87110ea1eec5558ecaa67712240938358a67321fc3148c6a9ebf228421e8f5ea66f0e941cf8b1a838b1bc40e286e6a65b36e4996932b917e22f435091c0a653227443d5327888a21b44338375117e356c16b856f0ff94236235908ca647) (q (ReplayFast.packedGroup 6 0x4832b22c0e5161d590e5b78cfd1705590647381e700ad51b6a368b66abf305b444f94692bf257eab1fc53d209d4a86465845b080d30de1a68c372542004ab1ec89f0e2e151497995cb2b5d4ace1a292b300dd58eeaa088caac73227c43a865728f538662d48e18ac6f10dc19182a104660b6ab1ac89f2c693f1638c834b1f8958d68278f1d0a7a4c5ab19c34d186d293e2338a4eac6325ec15f562f868a49bcb14562d8136027424750bb802642eab15d1c1118558a644f9628a27b19fc89e562988020ffc0b69628955f1c5c5575629854201ba70cc7dd0a7a1a1c2b84601946a241c5158cd9084a1804457430f861e3862b13c559115530a62148c28952f0b2454b4a4f9bc6293a8f4c67f23d222bab12c4351189588e0df9621832607c2b0fc33313b157565018cd91bce5754625561d8b5201bab0dcb6f10222dc2b0cce3516f5455e46f9156ac2f024435c84d29ed71fac3448f6aac2b19fc33e890eac2719bc0cc91c6ac232bd455c8924ac1f03bc1be560d96de1da4599560ba0da302ab04c7bd2889581e1cc8b4eac0b0e645a855dd8b8603d4aee560382023aaaa22c993288a0f82b00c417066a0f82affc6b111a557f60ec8c1cabf7099433388790f521012afcc19d0dd957de35395f5919a2324974880b2a8157ce21895f1859a0ffaaf7c45b290d57b697e8dbaabd7152491455e989ae022aaf3c9fd2471579621e8c269be70d346f955e3a48615daaf0d26f0801577e82782a9042a150c78483031065577697e85f8abb751a433455d98b9e19a4332816d0a7201baaebd4690cc9575633885270cc930de0ba8c37234e51a2ae9ccd91e9157462188f2b2a8d573e37384ad0dd156d655395b50475188e1de8622a173004c85c55cd90f2101aae5c823054e3c2279ad3e91e6951a63439468ab9318bc956528da51a08ea979c54310424bcaabfc4752afd44d62139134ab8f08e4a2355c585aa4bf2ae1c53f002d5706741840505fa0ab2adfcf170c4956f6686806eab772c145648a87057e2f7aadcc2d508b112762d3849cab6f17243378175053a0a64021850d2b5d56d616a8402ab671c34387803eab63453c5ef55af8b9e005c0b9866eab5b51fc3178a50ab572e242108b5e9c8f1a2c36e86db1c8e01ba32cc8a310f219648d355a9a4de0d14a875425a84a5214664529390fe4a4aad3c6e1096d56961258b38ab472d6c6df8b84a903169ca4055a1a88e0d141649570ab3f2d04aa09230ab3b2e2c5ec8deb17bd566e021803f0c39566616587b8ab2f4c5c201559591b23612ac9cb65166e2e547748b78a82b18cca0a86e8ab232384a6e558f877e0dd2ac6c6b70d72005aac5c34510f556265d48bb71c8a2caaac3c345085e0efcac2c3ff05e612caac1cb970eee2d0aac0c29900dd55fe18f84b683ff227c0ff557d90da0ffaabdcbab0b5e2ee2abcc55b115937c66f88b1eaaef11945a6557596a2088c59c5311918613a4988557382160f7aab8d26f07fd55be353956ca9b310c4a6c556d919a54d471992e8a9b30a64a6c556b88ca2e22ab4cd611701559e5be8b7b17da2c6aab2c6a72abd558e2d78dc6aac30e7c1d18b3490b316242cb8858aabf23344649541102254d20ffc5cf21ca07fca5d8016aaab0c6caaa555daa822332aadcbb51c8a2ca2aaccb591d222d6aaabc3fb0f713c761a58f1caa7b0d2ca9e555584a60c1aaa9c465170955460b98406aa9f0d3443d554d9ac23ae2aa5c01f15362322aa4c34b0e2a4fb412c8014aa8f0a7410a554581160234044943aaa87239c7c8554188ca2e0aa9fc4211e9154f61548406a7a32e0423293d0a81f503c5e6553b88ca54e65c087c3170954de2779446aa6b35845c255338cbe101aa98cdeb176954be5d28b7b1bd62e9aa74c17329d154b66b18a36a7db4fb400a552b9146413c0469529a5e6549ea5d8832aa4b3d0c5ef550d90e65432a91c08b011a02248f1552197b22f8c6b28b8aaa3f5464916551d9816479c5b1551b91ae22f2a8cc133226344c45ae551796de54565b98d6516c5544ea428c0aa7c3170ca4a91d118a602449f054158b5602442c494149d0b227ca5d81ff1d0954465e48b4117062aec5ac4f419e822d72a87c37b06ea0f1407c550d90f219b487280c8aa172f8440594ceaa132ddc5ec8be3231a2e2a774c24b1dd1541e4579455169636fc5b15505a8aa53245a555038b921ad43325445851a5112a80ce6720da2322a7fc10b1d5553f65b2846116f153ee31a927ea9f32324466948b10225392a7bc5930a2d53d6a4294f39816526c46554f18d4e537e74794df16e14ad695a86eaa9df521446454ed96e604cc5ae54eb96e204cc5ad40c3818600faa74c6b90ccd539e435886721c953965b784611705538e0e781c70ccd53867479426a9bb1ae4a6e8666a9bf38cc5b954dd837e1bb20ffc89f03fd536e078935283ff150c0ff54d9862e0b6a836d06d170d535e1688456a9ab3d444f054d3832e0322a68d35307ad533e6058b74a78f227c2a193c6a99b0f840da815ea9972ecc7278b26852f0f9c1f182e9052d53262108b62a98f321453154c596d22df422e912ea1e72bc45398b6717522deca5f90f2a9870cec768521f8342487a757c9fd13252b5e7578fb715ad247619d891ca98302ec01f54bf88ba2deaa5ec3bb06f15286a508ba2a9771ec417f87b8a973) (ReplayFast.packedGroup 6 0x29fc5608afd1702117419d91f3078a0f345ab8b3f1dd25d564fe82bea3e70e445d885af23e55d4e2818b92ae6f18e48f9cb93164a140c8f98c34ae0b0b7cb829736ae075c0c5c757378eba2e3ab82c6f52e9616bcb8283c5079a49f4ac9c9d9130a1d74ac9570587225c14ba6571190ba216c3ef8834ae0b11ac19d96af8b5e1bd468342df85be316e5b78b6d0eba2d9216fcc5b05bd5a8e19382890516081c97c824109760b5c7a34c5b91c2225c31c804b1032316c6becb4117921ddc5ca4c5b91c2225c31c804b1032316c5d18d9b164a2e4c59f85af08d6140cb884c5b91c2225c31c804b1afa206619382890516081c13083030602216c37284b885bf238444b86392e960b7c5e48b811b362c945c9845d073a16bc085833b0a06316a16fc63d11c2225c31686392e9620645c18b2717662e54208845d073a0cec2d78c3509c626144fe9705194633644c889d9134619fc2ef8e092d5e43441f086fb01a20b7a40cc8e1112e18e431686f52d462244435886d10ce5b5433486710db2206419d9753073a5cdaba9c33b2ea65cde5be8b790b5e5cdaba9ccfd1c6a291c402890710b60c247e348199636296c54e8ad910322c82b51c6f511c2225c31c862d24fa5a8c5a68b172ea32d4c2d79740ad475a8cba7c393072e2c6ab51d4550dea5d3406c835b12ee1d74b51574d8eba2c72ba5cba517461d745c65749867646bc77457479746312c5d3574592520afa70dc2bf13fa386aba1c3a901b2446688c82beae830cec4ec89851b8920662d786f519fa38d47338a411032206c3588ecd125215fc2ed834106863b52b9fc39319b55b56b9d837706f24fd4b6a573d85aa01bab9dc0bd032a03e2b9cc3cd1129418e5bc906316355cde271972eae6b15bc2b3885cae671dac59f573196b22d5c3ae8b4eae4b5c945ea466b832e0674269866b0b0a1bb2a6ec6ed0a8616aa830ce390d12226c8308cad188615a4a6e8e40ae5f435c2ed56b59136235c3448e39117a47042b1856929ba5ad2613c89b11aa4e94613932eae5b0c4c99d572b8ede2e5254fca9f24714b96472863903de0f2c97280912509166628c8598843b087416f57298216147ab93c7592df55c965e6875d17315c8e1808260ae43202c5f1571f8eb24f2ab8ec80b17995c6e31c814b0dc6224aa54c09129515aceb598b2eae3315bc4014f9f8e1e3e7ab8bc5c30d0a5c5631985f0ae27140c2d79711849659a2a03c015280d5c3e9a1967b09695c362c2855d0b5539de1a38e76ae17047c06552dd913e4b72b84c2cf05a20deab7dcbcd101652e2b5dc80b2df54f2e5b98bb727ba4f2c5958ebb2d76273ab83c89f00d601b429e86872d923902b52c0132d4958c65a296bb170e2614774551196b22c045628a8316822dbc5c194e52a220e9cb1857059c923524b214ac781e60f1431b8ac6acd33aec08583a12cd2275ab81c77716755c064a8892aadff07bc31c814f250a073425a56fd840e0102b7dd48911955be600d811aadef11ac5b352dd90fe18b42e48d2f0c36021c96e56f590222ed2b79c811172d5bc64088ba6addf2e74b76c76b16915bae16782d5096d5a1e3fa9686add30e545af52dd8cca4b74337569181b65a428d5c10d01a646aab73c99307c5195e43a8657277a2b4a9c2c33b0822384c22e9384adcb1fdc1178738adc708e439c56e196f62d344828b1aadbf16442a456dd97aa5b6e5c38ee916895b665da8c3516515b5e1cf8b84adab0b54631c19700dd0b7e244848b05be06ac63156d389f22abab68cb570dea2d62b67c45d1d715b362ca859109ae0232b65cb6f0ece2d92b09d1c70f421a2cb0956c9a8d24ae4332561382ce199a9b2c5451286584c9b256c7846a41127d4c6fd1f515b162a18aaaad87150c56956c1838607340a756bfa8a622ac45791e10f9a10445c356bd877608ac1be545187765142b5dd3dd2d514ef629e93bcad730c8425856b796e6384c5c356b580d615bc72056b3975a2eec6e98b60ad633ba45eb56af97062dbc20896a0ad5b158433756ab8a6a1992979cf6325e5434e2088cd91322384c1f087bd21a55aa619d89d8ad4f0ebc56556a5802a005c50856a3971a2e3c5a785af2cd55a8619d83e2ad3f07b4376569da8aa22b2b4dc2a12d313b1e43a81751d8e37cab4ccf0910ee101aaeec0692bb95a5e4368376ad2b21b4077940a955f173c5575693822a00fab48c0d309c95a3e34785c31136230445e843b238215b42b1968da92a29f2b45d0e123a15a261508df2ad0f1a4c45e4d1d9a4e3472b42c53d26255a0e078917aad03303446152c991364b24963468380ba279c341567f873237bab3ec2a9042959ee0cd819d06ed59e63ac8bb6acef3b4c45e567591ba231425d81e91a9559ce0f69646a73f40b49cf88eaace31f74b1f55478696551ab37c34b080941460e89050acdb0bf4200566b866a249a720c6651c8219aab34c98d0719599e14c83feaccb226c3478db900c622f46a58ed3032e474453e56638fe6111c4625661a62e11d425b4281877608cc140565f92ce4692b2ec40b07561222b2dcb69066a2d4ab2ccc0b16cd409e8138b4aacaf140c7e05655a62e58a2b29c3270776239c9a184b2aca3201471a56378fbe58dab27c5c30be159365ad841716e1592e0f5806eac9346644875365913e007438b9364ac8f239c02b520d878e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b6cb76907f1136235c34496b51c7222f47788c0d032e0674a6ed4dd0ccd5d8e38587e10e665d7eb5d8734ae4f21d42e78c56ae3f2e7c5bd8d21163d5c4e2b187fcaddb0b7c46b82df0cd7226c34496b51c7222f416c90611de219ac22756db85be226c46a96db0d12018ab6dc2df149a309c46a889b0d1238e445e8ef11a9606740cb86ed0b4e134ab43c3232c6331dc42a54f586b659ac4bb52dd91365a1c3f58cd69e4f3c9c5cf42df85be21fc3168c8d111e238496e94f4895712ac14555dbabb61dac3b18b44abb72e643b28b36a35b49b411b828b050e0c6c130490b96e237ac5b742df85be46b448583bf11ca3fbc674886910d621b443395db26861a1c33294392c17158c39955db86ea0ddc11c973b2bb556ee5d2959f971a1dac59c54bf98162da270fc5bb1c3d49b6118926c9feb15ac399490ba35a0b7c31e927d1fde242c5bb8a9316222eb45dd8b61165e0e5c08591eb1d5630bc4c28413082a328c6e98557a95a155c341490b92163fd45d9972716d13fd64858ff516de2dcc898c76316c93fd68988fef285a49f420b8ff5082e11ac6179005164d50b65d28ba92dee32527fad42d1655242e7f788e524fa51544858b9f16d22d4c590846b082e03641cb835b12ee303c4c7912f1ad633c40a9976092173fbc93e8ff515ca2dbc5b38aa927b22d2c5b88b19143a03641cb810b127226144e7812d2476429c1ef86092136246c125850312153fd67f7927d27963fd45ac8b27082e50b62358c2e9feb3fbc9e585af24fa50b45ad8b17143a042c4e78ff50c1150b620b85af1fde23942358c2f16521bf443289971ad6054c58e976119e252fa617c0d9072e30ba9e5d27d174a29cc5788ab516a25bdc5d396f1163e105c1b18397130a34cc4c88a1d214a3184b0085b911a607dc14886af0d62300a8d6c2df235a2ddc5ec8b8b285a4f2c5ec88e113822e74025951f2dd950b68d6950911c246b45b08bbb175a2f6416f942d28ab5c7c87b542d97160e4c5bb840b0b5e56ec59796ef26cb18e4b9451ad85be51548d6951705be51548d6960b05be51548d6975f0e164d94235942d17aa2d0419d8dcb134231dc869542d8e1650b4430918d2c6150b62358e35100a202c86989852db54d9644f83c326c946b647089c10096547ca16804b2a3e11ac8d694e597062dec5be8b1b16f25c4c59a51ad8096547c7ca91ad13fa5314a72833b2b3d547e11b83c324da0a2c143831d04c153967ca94e5235a27f469051ad88c210444d18a410912384c46583090f7a46b2a72cb1d297f1dac58a508981b23b344bd8cff21120d82a2ad4bf05be49f4a8f945514ce2b945b78aa927b22d8c5a584652ecd5156b0594552ec646345db5455a8aa1c2c93e8a83158a2c045d28b591c3a53940998393164e386c15f8639079a04044bd8e4306b6085c0668735029607ac8e35763aec646345ae5763aec616bc93e8461231a2a2c5668b092ecd5da652d8a9d15b25d9e1c982bf13fa24a486c9238aecb18e4b9c5763a00a2ea2a8fd27d2ec6299c5728b6f15524f645b18b4b16e211941c9951eaec752fcb0594bf2ebf521471a56218dda588433354bfa97e0b7a87bc89f0e161f643998735287243daaddc335209625dc4bd89270dfa522cadd54bf91c249f4baf94bf16de2a0c5628b01174a2e0c5ac945508ba5d0c2d78393057e386c593892912f6040431c86f306b6223c066886b10ce5d8cbb0575fa4fa2e7c5b48a7715ea2ae45be8b5328aa1174ba18393057e2c844fe8639225e5ca61e68896a97f49f4b94886910d6219cbaf976118e24eccbb194bf16c62dec58d8b79169a515408583970a3d5d8e4708639112e0f34026814903d607943fd81770e66006ca1c8d9f0cc95d86433886b10d219a4337946928721fbc39954bfaeba52fa70ec4611c395d7e43588690fb25c7cb8387330e6a13c45538c18aebb5d3c1ce8b16ae5349f44708891111e0e4431c83cf2e3e52fc5b18b7b16362de45a694552e5152fe93e94bf16ce5d6e5a58e6f163152fea2a94bf08ba16bcbac8d21130a34cc50e904b16b55d6658b8a5b153a2b64594951faa3e0afaa5fca7315e22ad45a894bf163e042c70d575798b21fecba5c2cf10b94d963859364ae57227c38587d90e661cd4a1c823904624b3ab93d005176d5c7e44f870b0fb21ccc39a9439046a08b49675705a8721ccab7dc23118ad4d9611b92eb12ca315c43c87e526c95aeea1c94bb193a1ee2b04c3cd1121547e37e8928a113085c84453cbae4238d216fc2df1daf2f445ec875d17390b7e16f93cb0c5a3b5c4729205112e0f24a8f5511878a225270dc33b0726386a9e5c2df27965bec5e453cba7960b7c7744fef91ca18e47f751b38676105c1cb91b2a7971bd476b88e505be544444b83cb2e4e4f2aa88c6f50c725c7a76bc2df1dae2f24b5d8bcc9daf0b7c76b8ee9ae562f5276bc2df233d387620883352e85348619d839d1c390b7e16f83912e9634841df83c90796323493e8d7f16da2ec45ab8b251726042c20b851e9a43238469082df2e963b5c5b693d91dd20f348f9cb330eee2d92774cb6916de2c645b284e30a061dac75d8b33139e0f0c6518cff16953b5e16f974b07223ba45e48b831766117419d85af1dae30d459383c5079a544276bc411130a27f466c89d90de63b5cb0488ac9dd30b7cba583912e0a) (ReplayFast.packedGroup 6 0x15b427b5799969a424c66457978e16228c742978f0cd95e564358890af27443c45757918a86500c336563f900a49e232ad63f0ca95e3e0b691c68cab1c2c3f1853d0caa500ca94563f8fc658fa76acecd1252176c19f833d1da959c619f88f2a7730d14451871905525e3c9dc8821002a05cc202967124dd5e2e0ba887511463b1cbc5866e94a716bc529578f90460a9c9dc578d952e08f416a8df2af1714f493757898e1e1c3400f8a0b0eca286abc2c06b2f095e1e39a87370ada56a4bc2c0690ffd5e0e3858345046259f2bc0c06904723162bbfc34524de49c41bb82392e76570232ac70b11461f8c29e94bb2a523a1432a85330cde05d4a95577d87864baabbdc34524de49c41bb823901de01babbcc70b068a08c415495df0fca1f8c9595777a34e0ab2774c33307263ba4b875773866624a2bb8c33308ca0e4c9df55e5914622f4af288bea5372d6494d8b56ae8b1514ad7572b8a8a1eeab90c8cd1192116c4028fc4ae1f0ccc23283932e8959e62a282a90111473e16f86b90d6e0efc47288972e561b4436691cf063e12e4182885aa39f20d423f91ceab1359e45d8548b8c724a12a2ac2df0d4e522ca2a9093119151568c68b5116a62d6416f86a71fde515493e8b5b0dfa5dc2a45c2df231a1a9ca45550b96ba54063b78b4ea9175b445a88b530b5e3fbc7018b16a31b0b7c35390d916de2d2c5b1918d18b65cac4855445a9462e029e5c23724da4c16145828705ea098287dc70b21f5473e47183bf18ea214c43687ed2e1e1fea86cd1cf05bd41fe19d930499171d9459a4a4d91ce0c7c3ec882310a9234664586a706a229344688b6f0dea1bf4a225023913e1a2446b87e1117923463539023296a41fc43083510dea1bf49e590d929165c84468548b882e3fbc69e9588a1b30d447f790d928aa542a86cc04b06a22f445d88b93164a105cab189cf1a664444b518b3ea0471a9ca4986a706a21bd437e950120465154a4588cc9dd343647134a4d99161a9cbb98b6f29265ddc5ec8d89149a3ba45e45777974a2ecc5b784171fde3914593577399161a9cbb98b6716d20d445b2850324fa4d22bbac3cf112d5dce8e78c8aaee316bc4958ed112a2140c82b976f82162c729e5cbad285a2e7cbb78ba328aa3fbc9e5576f9fde1c6c02595bb2d470f24b5192beaedb2e048258b24aab70c7442a550b97be105caad544596da2dc4a2a918ca0ff362483f93c89fbf004c00b8fdea31b34f45b951578026005c00a8a229fbf005451c4f6b91aa58221a7c01b003a0d3a282c5b90a0a3b42645c2df17ae322ca8586f5179e1bf4bb68bdc99173dac16f976f179e455c16f976f179e2dd419a8bb9175616bc5eb8be5082e249c4328929147625dc4cb8fdf231a1c2c45687bd191546361a893809fbf0b7c5d58b75066a2ee42d78865132e249c4bb8a3b12525dbc5e78bd7231a1c2c3ec8c8b96ea105c19a8ad1161a2a3c1a8863d115a51bc6149099288a19f47ef90cf08de0b0c15c8d1b1915463616f8bab16ea0cd45dc85af124e28ec5eb8ad1161a2a3c8c68bdca7a70b5439d518d882e22b4614914f21321f2c3e48fdea0c3281c4914d85a0c236127b5d3d305be2e245ba8bd72ede2f3c7b5918caedf0b7c5eb875d17354f4e16f93d32ede2e22999c80526655dbe16f8bd70dfa2f7437a8b752ede46368c68be0aedf0b7c5e7976d86a25152bb5c90f122623ac4ab80d306b60d7c1d38226a7a70b7c5c482df27a62f9222fc45f28454f4e16f8b7508162eac5dc85af066a249c51d88ad19fa156c3de8de312522f5cbb58bcf08c24f4c3859444aed72b445868a8f0faa306c71a8e6710361ac484c8c00aecf036c2ee574388425d0a932d13b24c930de4518c36a08f235c8234c2f866630baad6c5cb2b59307e1a58c1eabb3228caec53a5914658ca9a2c5b1268902ae19c80aa83ff15140ff5341a4b64d02963c899258d36ae46d93a51de64cba54ac8df152a36ac65653bf8712043c08693be9c37119470d54158d0a5052b51c8e72d4530de0ba8c36a48f02749234a9f87262a7aafcc0692bf157ee45095faaa53227ca9450478c66411a988c89d262156b628895acab0b11d4ac255c1868a5702ae8c34b2ba1391e3438e46a3c7005c8f1530b85524c2a9adc1a326b54a2e3d4928aa5ef01b497b4c1f8552307a8d1c345234501e61a88078ac271ae4b09558788ea561a79ac8a11e6956be45195aeab4301b4ad053e18bde4f82a17c5d5285d510e0e89442a87b21fca1e53ed86964fb29cbc01d272d4eee44f93ba84cb228413252b9913e4ae296bc01d25ad4a9647392a49bfb0cd46fe40ab8b6a02aa006c89b00195b1631a9682ad13227cb62549991425a22140c321050107fe38b81fea8f72284a3d52b391464acaa25c7f328954eae19a9498a6830b649a040639132018a9c7c8692755464e4519192a5e317f49c752df8ade4bc2968c5c325a1489644c92de8947128c91251bd913a46f27d9c7191f655d76240975cacc72374b3156e58e1e5b92b27c68f2c9d3dae44d8f6a9be7228c6f94d899136362278ec8a11e3954f6450953ca80b0d44a0253f18b264fc29a8c34726a14aee04992ba94ab227452a52758bde49d2840c70921013a5646f8e94a9a70fc4a694a21868a28828f8c4c723e1496e16c925aaddb026c04e8490adb702b414b42df85be)) (q (ReplayFast.packedGroup 6 0x57dc24d465792ee390a24dc65711ca126c32c8687262e521c22d93472f5d1966544849b0cae228c726865910d619a4332817302da4a2cb9d97af10da23941e4882d085e5a5a416c04b105a228ca95931700de561419095c3051608a4a91552b80da14d4be091e308ea0a8caaa528b91ca07bc31c86eaa1eb23946784a898936195c451865925161a1ca349473009a4b9454495ef21e951ce1e48321046a3fbca12c04b051543d698b886d10d223949a395f321ea0ffa945c86b10d2228c334866502da3b1ea1c8c1fa28a1ccc2b1806e95130efc73b977e8cb3195c4728cf12f5d126e32b95e5183e126c451868728d24c5ca4c865908ee11d48f18a8910ea1c64b4c4a8988b6228c63b96c28cb351a4a4c88a31e3a1964b4c449babca307ca50865711ca39344a1952306963b1c22d847708ea478c2a1866718aa0fb42c586ed03de126cb9d8e8106ee46d45449730a36b56245d94ec79c9a250ca91834b2942467cb2a96351e3a15a43de8409085e573c31c8e81236a25ec8c88ddb8666376a740cb2716561d645924c1f8cae23943858655183e250c2788e810a8616ac37681ed228a01ba740c9431c9a1c2ca95978f0ccd307e32a870b11461a2ca3491c7054251cca3d865b2b2d195eaf286571d023b1c985886d10d621a44518c1f0d0e51a415094251cae11f4a39978925162b4aa12c86d10d2228cb14926324b6196c3dc4c1f9146393433293c704ca5a6400a8c1f1e6a0b54aef4ec7abca3a0432b886910d621b47639424afb308e4ad44ec791463b1c23e93e90fca5e2ea3482649d8f19549d296292c5e3b1cbc5953d02da471cadc9114af17007c50d8d65146d3b1e2a2894328d2496ca3d4e818cae57947408ec726175394a434ec791463b1c43a88790b9e1744a9182a92f16395c23e87bb2616198ca1e578b9f8a5de640288cb29cb5504974846529c93b1e8cf88a321d25a641a681752c66393443d845b0ce23b1cbc584092ef203340658101115e29044fe91911bde5b3683688caad33548c38b854512861a1c27b8ad3155e5b3428d563998ee1eeaa22d445170553963ac8b809d035094451870b1d021a2ca3491c72c7251ec15094731c7e150c32d85452d324e9404588329d031c2c72689431d0253940b68663238e54aaa72ce8110f219544a184f10e16195caf288a30cce150c2d597d908b64ed472b847d054e4fa49fd943d042a471c116819d0dd218e4a7257db835e122abecc70b1146101cbebc7a90e653a064a18e4d0e16228c9e3866904ca38fc75183fb0fca022c7404657914605cc32b886910d621b4334868728d2498ca129789914651cc150925b0809451639b82d70e65195e32b94249eb705cc45197db29d1195e7ad8091011e20ccaf288a3289a5b1c8a297890cae1a1c345946921d20a84a918df3186e49bc07f5789a89a05cc4518e4d27c619a4a21967910f24c2c2025145abca5b1ca268f5b233e02440478833114618e48a286710cae51a487482a12a4637cc61b80e508120334bbc5145838602449f191450dd1467e5ec919f17a15de6a50977916fa2de45c3929d17015de68c8969b86660e4cbc94f5bafb23d6cb4d95ef02e6228c9d2811d03a61b74a7486692c2e50e429c88790ac60224203820924bd5a6eaf297d90122023c41981730caa5134278969b04be5b1c22d94e5011217441a68ea2a9cb539438588a306960aa4bbc87b3080a08543de8409042e5d144568a4112f6232c7219092ae8b5bbc5ec56c7a89a05cc9d2953d01115a6ea26870b18ae5b1c11694691c9a0222a26c08f01225d127add7d92d365134a428dd902e6228c9d29789023a074c0f097d710f2173c20391a7011251a4037820929d2158c7ad57d7914619a4371888ea89b05cc04888a3111e582c371868728d2269411a811d2e4e074c337944d0a921c3439b560b82e6228ca7486692c2e50e443a960aad370244047883302e6228c32a97d703c2070c8e3969b00dd5f66048863903ca5f5cb9c804d2fb25b040e683c502924d6c07e8e4d0d0e2692becc6392e7207940b988a3274a074cbc497d910f2469ca3494e32fb71ba42ae9616afb318e4b9c88a30cde21ec71f9439068a4032bebc091011e20cc0b988a30e1619542d586e90d1651a48e382a128e65a62af2c8a311ae1a2471c95e51d3610fc989856918861bb437394e90c7207c2beac3030f750516451834d02ea004c065943d0342051260eca8715922c1460e57d394fe2b0457e8c1cafa315bc3ff57cf808600fc31257cd96c20ccc5b08d67165d31ce1e48c72843b3acc05c9423043a0f82be5cbd90eba2f42b36c3451146543c0b6943ca5cf1724451834510f643a402181752f161b04973801301960dbca1e4e3f8e1e38faa1ed66d0809135642e885305f20ca2268c4d509a250f2be4cb952de63322be3cd6116f55f163e18b5aa87b1724a1e866eaf870c741445063a0c62e02874c34b21d15f061209304af7f036409857a38b92186c30f80872f455ef61999742af771fec39956ddadba2dcabdcc3c5220d5ede1c48eab29355ed64a98226af670f3488357b187864f2abd7d5db17aa2d043be8b94a4f719bc93d8668af5b0e4c1cd8b309bdf0e4c6f757ab846a1ceabd4c0472f4f03648db57a5834203fabd1cf170cdd5e8616a8242af3f172430d80870cc95e7616c8458af37) (ReplayFast.packedGroup 6 0x495c4708c3f111e1b3442d885d21822b6c142834b18930b5c1204c3f863a228c4368adb2ab63d14777886d2352101c15391c29113126c470936500962224047831d187e0f0c144828b276a094c11993a501163106a3495d8987f126c444831d011e23849b2804b09a6495c61f845b1cae4ed4aad8f45050a0a2416b839128d201bc400816d04ca57ec2d6886b08124f8c4474c3f8936222418e808f012623849b2804b09a6495c7ad888f11220e4461f816d2c4631047b1979d18924304775828505ae51a2624c8a310b61b64a4583ff060e21e419882450cca149c8f18ba516f62e9cb788c48a3c74f249318bb32dea478a931c5af13b22614713838b02162c6a620c31d011e024c47093650096228caad885d100a208c8608adb0db20a1443c83310cca085c29393c923c631045bd8ba718932eb45d18c4916a1478e5da8b7d16a62ec46248bba988316bc49389772f9a5b8423291e2987f228c620915f28d2496c61f515f9146522cae6866898830c7445188e12ab6217417f8adb0db231042014f5b863a228c4368adb2ab63d146a08eef82da01bcbce96669a8321ac45192630cd12b6e047809311460bfc860840707fe0a140b695b89113126c470936509a622241a28e3d078621ac44b8adb08fa4e947778233045651a4aec915e95b7228c04881730cd251a436c83232e21222624d88e126ca012c92b88a31a8211f444485a71e961a2ca3483231efe0b3416b979d050a2b6c1ff4d418936228c470809102e635040e19455106a3d6ca7486ed10a6216c1699468a9d316a436c96169eb705cc92b88a311c23d6c447868b28d221b41918855059a5e742025455893635040e1845b02e623849b284d324ae228ca2a87df28d25b2437595fb0b5a21ac204889107224f8aa2ac49b1a82116c47088a328aa21acb4396c8a8ab513424d88e111462244a2a832304f609d4a3496c91c9a53a4a21887510f259e410a545588b62384b1853e3a1c64f8c5d28a7315e22ad45bd8ba316a21bd4b8753e3a7c6503e53b8af515722df45a997bd16414f8e8f1928b86665cc28f1d1e315062b145808b8316b25d0c59351e3ae6e5abcba650e397762eb45b08c2f165d35060b9809111c24d9492b88a3274a5b1c08e883503a607848d4888f0dba1b94ac896170ac6214a269c49b11c2134c35b86b921c64a2c54491e31a82395c17b82fd1a9e21543f792b29a83228c9f1816d2e761fecad0806f0b5235046a753e3868a3a0c203926f05e6353a8f1c6b911c20f3cbba88910d9a478c72b937b85ee216a945d0e309a61ae435b849b1146238431c89c1111e43dc434886b1512478c72b82f710b6353c42a86c70ff605b433694390a9248b600e900ca3c721b443492571146478c0b68c592b7238c28f1c86d10d621a445191a9080e1a2c151866d28724032871c4d30d721adc24d9257114623849b2804b2f62222418e8d4f25161a2c0b690e3081250f4436834d111e03ec36881a6a1c7126c92b84d30d721adc470936500965ec444490e3063a1a9c8f18e57276a556c14487bd2459478e24d925709a61a9c470936500965ec435c86b71112438c18e8d4f251605b445191e30f7a4dec436840705f60a24916c391245a0cccaac537b8d4e23849b2925711120c7444788910d9a0e4442d82ff080e0cc4916d22d2f8e4f8c5a9937b16414f8e9f18b1b1c8a2d329f1c5af08ca45c4bac8b26a45b2e2c232941ca3c70c74470885d2ab61b3417f888f10da101a871c7d90e16572a269c49b114623848f184d30126169c23e93a521c64f8c7a586870d1651a43fd97d91efe0f3c16382d12afa2242871c5a711c24d947a5868b28d21fec1918f7e9e97228c376962303e219a40ce8f4a89a7126c8f1922d24ae134c9f1940f1512438c343868b28d22694bec50e391c23934871966d046208e4a2a548b9c9a0a8c14c9455abb2022a871d26f087216a4871540fa7c6495c45188e1079e2224bba889110d221ac436976102da1fec62c87332b722a9ca1c83ff0cca1b649b753e3809a495c45188e10c722704447886910d621b4bb0816d276631c43fd8c5902921cccadc8aa728720ffc3328e5708fa0bdc370885a89a748b445188e126ca012cbd88889063a353c945868b02da134a945c31d0ff601bcaad823521820a12444ceb922a628fc7ef8889143d48b647090fb0fb250e4b1e8d9f09e216a437386392c41478e4708091011e05ccbb0888f23c6582c41a868b0db21fec42951e3a1f65134b6394391b3e4f8a8c8c4cb09e12a268ab8ebd0cb31dac85d449b8936196486c922c8cb32214468918d0caa3fbc02597b12f5d1956a2a8b4a8937126c35b86b90cb2239432a86cb0d0e51a450d91e328e65eba50dc3172cc1195624d86b70d72196447286a7114619548f194a12b0e46d42d78fef1d02393c4e78ca31a66464467f833301b20e5c4ec835d0e46503a32ac49b0d4e1954a774661879607bca4546558cb223944518655262e19841a28df5077e36ccac3823926ae0ddc037819b0975198632c849b1436195498b870b114621ac436979728721984beb8404943719644728655262e1c2c24d86a7114633c40268a891e824a2c32e854510f638fc1a68a230ec6286a945c655262e1c2c35b92292f2e54a407d865f238e07b40d34a8991ca0f2cb7f482d8e160a848e387b88cb3))) (q (q (ReplayFast.packedGroup 6 0x31167a58d25188a1d3a61bd43d186d4eb61828830a6f7145487b537380824c2e0218752a567228c332866902e63d2c2668042980b143c6025299868a313290fcdf31e564c5c2b8858b0b0e1d328f1c8d91d35473e1a593cca353005c00a97cea3230c4c54f518d86662d5a8afd3a52d8e41dc00b80150086436287bc7530e9a0c0c41850e39f8a20ac00a50d9a6e62b5a7efcba910122e9a7cdc8a30e9e0964107955125fd3d2e3a990c10e99350643e8515149235027a3c70910fa5e1c11895449e2b173c00e8943283d357e38485151abe315a70cc5910b1a1d326f9c74f0b2a1d4a6afd6fd0ea5350628a80410ea5126e337817507ee126c43d4ce584ca595261fd6f317292226470936489a322249f9426580da1a1c13242df828a21fc35a862d05be228c26888e51e7a5e8a268c1451976051435a82df187e4c2c0a286b505be228c2e49293010e19bc0ba887f0c5a5e7ca3495b7187e43a4a9184d12ef21eea61fc5c910fe228c71f86b5252618b430f979f010e51a433781752b3656cc26291448487228c12148d19cae4dec23e45578dfa1e5a20fd52517c510765dd8a9316222e2c5b08b2f0caa0d8c20f841d130a328c2ab96b29113528c5c1478d8f1a371232acb8b08ca438a28cd7a52879126e386870f01190976bc2979c84870d346af4145910a126c0a288d1231a19548e790d918b5051624d88a3048605141a28df5085e0efc1bb85191fde012cb9d840504ba2a5a28cc8a3085e37d463a8fef046208e4435973b28d25704336943921f50516121849b1146051423b8475187e23847f7804b04ba14642d386b7093e164428d8f7f0fde1feca3481ed1dd5146628c8fde893f169c35b885b064a127ca3486ec8a33287c51f91571d7a432c85d810b01b20e5c0238333049646da0a2c49b0486146461f831f114623840a28d4f05fe4c5cb3083ff03da21b43fd8f47111d146624d85190486222461fc3290f5b35fc3d68b9295b7560c5e54889914623847f7804b04ba43dc41a85a70d6e164428d8d4f1efe4c5c40ccf3b0ff5146e470832528d21bb433284af2f29146624d8243028a0ca492b88e11fde134c9d2851b023a3c5493185a710b6214c19294691002576429a85188a37134cb6392630b4e30fc42944d38d6e1ae4931432991c25a8c9b2804a828b228c4708fef0096097487b81450b524c5c269885506520c94553823b06960ffa269c5a9262e1fbc3fd885128d207b40b6921f034d0ca639d91910e690516451885b10a60c943f687fb28d24c5c0f6816d034e1bb437884b52c2e03ec96c92370d6e051212ec8e10792206495f42438936228c4708329011e090c1a2825d10460bfc18283ff24de16a434395651a81097624d88e109a62224121832904ba0bdc17e8f4510aa49bc9598df300d23d2a12ec51b24de16a412e451b868a228c74183ff02da05d454b950e84bb024c28d88e110b6214c179825d15b635fc3d6d7331791090e194849b09a6090c402882315b64f44465875d2a81090e1218ce504860ca4444804d093623843d686d50b521b1c366809311465dd4447886d155e386400d95ea9c333e6c0a48c7101fa0684a1e4aaf90da21a41538d5c8f5b0ca4049851b0936495c26988e11146216c42982f3063209748e188012f3a158c2b683ff1be621dc43c834b2bd1097645187dd1ec613dc0b693ad2351090e19480930a362224026849b24ae134c47093cf0f5a16a427b825d05ee0c0442a8243155e54ba121cf630fbe090c34585d104c92abe9e48d7f1c31090e0478093155e1f7c04582430e324fb212ec7ad0b52023c92b88e1274a048412e868b0dc21b6407e81492ee90976451948b22be05b4037831910aa0c1cbce8f2b04b946a67e28aaf01151eb604788e110b60bdc18c94691a810ca644484d30f5a0ca27a5c2d72b5138665d88b8114fe2b0457e8b570b5e5c3a6a0cf4b0c721b9a28cc519290130feafc8f6295b75f245bc47ad8d6e1ae456d43299112134c24d9257114623843d6832908fa02440b98c3f106a51349dc84f52886022470c946924de526261fc34511464da42d4926f080a4a6416694692bf62002194c49b11c21eb44e083451112134c92b88a3274a0ca461f8d411512169c7bf88211e96470ca3480f92b4130fe1a28f4510aa49bcb17880123860b5ca8747ad9112134c24d88a311c2478cbba83cf112221ac4368c3f08fa02440b986690cde51a436c93692e2220d43d682d1080930fe43688a3065230fc4028d411eb6169c7bf91a91e954f8e5e88b9d25171ddc5a45263a1765a943bb9156a3c72224026849b09a6228c4708639111e21ac8f1845b08fa02440b981e5039a19a40a486870d1651a407e89a529323d8c1689630a3c721b445191e306530ca416382d107fd478e4368c3f100a35047ad88a30b4e3dfc37391a9a8d2496caf84f5b99923ae26a0c0912d8e20d261fd3691e8a169c6a0817315b742ecb52875f1d79222624d88e126ca012c44486a70d6e1ae4aa6831d15b60f0c44b82890d9a0c0c42d4adb8936495c470936511121a9c35b86b92a9a0c7402584d311462b6c22d8e57276a0bf4aad885b1e8a0a143de86cd05ae223c037886d02da10142048c3f16f62eb45a88f271d6d30fe871940f251630fc5c18eef96f21d745c04c3f8b5e45c45939769162d2b6e18e86b90d6e) (ReplayFast.packedGroup 6 0xffaa69c2570ea1528ea098752a93313347cc548b8e261452a39c71310f5443e210969a9167108445983330726443aa21c6372e7150ee06686710be94b36b6792cca68f170c9a3540f81ce17da9d2c6372a214d1ea4a85f4947b104451e8984a5cb18dc1e752b3a2561ed4396d12b0e5a1eea694c3891a524dd2006c00d2c9d48ce2e1868f2d1e230400692330bf14936415924ca53314547a5522998ae403411d806d09e135064048bb5253a2e5a335c8d70cd533565b28b730efa2cca511ce19099a3d2a468c87d227e1b3c448466190561eea28dc0430082022c9b987510e2220c228ccfcd16e510769598b568487228c16f823f083a1c4c38a8711048605cc0e88cd484870b7c28c841d0e1208fc43e88e1048631cc6a084d284870b7c43e823f0a3227dc47086b711a2146c009824305e6365a28dc2df047e107438a87132a59146628d82df083a1c2438a887710ea08fc45186b50d6e23947ba804d0cc2047c51181752f1a004c0658df50a31288e38487150e26007c511876f1421487e4fe8deea1c7310c914451b85be1074388851a883b107435c823e99ab023c044834d1e8d107616f887d047e107415188e319a93e6e6d6801499ab09746a0801519a93506413831f1b2e3d1436ac6d52cc1107611f86b9083a08fc16f887d0d6e31147a590e30d6e350466a441d847e228c16f887d04ba50ec62289a5083a21e4a99441d85be228c8e782df10fa08fc12e8c452876269412182f91e960a8c02184cd11ca107425b86d1111d107616f887d0546228c98b86870cda0fc443d42a3847e1a9c16f887d0546097420e834b1b5a00540e88d731f353cae3de8fa68cbf11945c5441d85be0a8c11f86b910fa0974622841d26e6004c4d28242883b21f412e8017104e0be447089f710b50a8e20e823f11460b7c43e921f10f2173c2e4865f1e560a8c04781d1080e54f4107883123c90a8e43e80150546101c1828fb78a2a3eda90fc8a305be473c79551ff915622bc3e693f29e8f5ddc2034f2b85be107411f887d0d723d2c6228cd50a363506451882b054e1eec12185450085335635c958d146f004c9b942f985f20bd43a749f78d9a1b4c44749a585f60bfc3a7451baade08fa20ec23f05be21f412ec5930b2e1d3211fc2df10fa08fc43a87130e2a1c44384841d11c20974639851b134a022c04492628a37228c0468825093e58ca12ec8e110fa223c31687110e2a1c4c43a825d134a14540208a37093333543a8441d85be08fc38887090e2a1c4c43b8875083a23947ba8499134a007c8ff8a1089330b7c048849b011a05d4726978d0d1637d402692e501fe5c2a20ec2df047e1c4438a871310ea10744d2808b011220c497f441d85be08fc38a871304bb228c0488093011a11f4b19423f91460b7c43e823f04ba238441285a71c32216c42982d328d21bb437386670c72146cb11425d85be08fc6a095e5083a27dc24c825c94f32d5c481cbb106c62c9224cc8e50696007445182df10fa37cc4488207041e5c9c27a87f914f2124c24c82db080a51a40b6890300dd29e66f982071c32228cae89469243d240e29a890284bb107400e801905be08fc6a0809301225794451887d1be60954103847d1e5636047a3825d0e6927dea21841c8cab138c5c78dd31639126e2899292883b08fc20e94030126228c16f887d1be63864332866f0d0e51a40ba9317011a143c26b84f7093651cc53c441dabca0b7c451823f28064a64049809110fa18f46f98e190cca19bc343946902ea31c404686550a1e135c12d887d0e9a201426c8671048a048443d948b0662107402584f7046a1cd43de82d311560a2c52083911d9a27f44fb8e491be333245be49f79be22e7a1aac9f70e560d5449452b397464634bb64d419146503c2a188292d12500caeb423f91460b7c43e823f11c24d1c9598019003a0d2c6d6801502e649ec2e48891111e18e4a748d410a2a1d4c1078405080e124c0e183cf0dda1a1c93752b385be21f411f9347277226949b98c4125664e94ad784cd29314e96470887d06324e946cb549985be21f411f93b9268e26949598655114623843a68f4b0ea62014413817310f62bcc44788890dba0474a40cdd903a54e9636c888ea68f228c43e881f20720994bc58c410b921452132c2a10fbe1eca11fd34705be21f42e4823f003a09949bd5347a88608fa32ad379252508fe13295e511460b7c43e93b921ee4a644d2937900864acc26284cd0d0e1a2ca3495af0cde03f40478c45290245143fc865511ca536498b9347047d1956af287f927d60b7c43e874f05f22014a3482990ce2228c9dc92990c7a4e941ff82db0662085c11f93b32916012c14483910caa10749f988ab148225ecb7084212a1510765c584650839195632a88af119629044bd84652dc1522e1e6971aa74b0b7c43e808f11464e92a40c299011e4a6443e82f504ae40343fc823f05b64e96a69887aa2bf2e644048b9684cb0b7c13293a522be261c43e85c9003a513628a874ca74b5b1c871515fa8860996af282df10fa4ee4132978b289a228c62293a522be4dcc3f28545002e20ac569544d85be21f49dc88a3289a553c04449a5914605d44d28e4ca8ab2114142491f80d6247aa07c543281d510e1a588a3279a0b7aa07c82918a94f4604993cf812211f24d2d6ad13494ee62e785d126e5)) (q (ReplayFast.packedGroup 6 0x2dfa77cc87d0e123be400e82311f4e56449cc8841111e18cc62b559191c21c2477c8231068e5df443e8dad003a31d462b8e8926aa14549b4c82526d14806c1d8a409e1f5ff47874ef991c221f444786330e1260e443e8e3d2402133c44884c51b1a0d9462687330ff61fac1b690fb0a1e133454c978118ea60fc3a7882710865ddcac888051df26112ac8c68b2b2161166648b7e9df3201431e88a502ca376477c58438d52234ac1fd83910fa38f490089bf111e2a643848891098a363439987fb02fa1fac3de836d06e213e41c88c75048a096c16e98370db21b940d38153307e0a8cc218bbb173e2bd455c8a7716fa2cec5c78baf08ca364c6b08d271482291c3568ecd120e0c3c8a55843b0862e8459e8b7f16465ff42329668b0871aa42db8605139e27543278d6130832e2c33a8b7ab07f6024c1d899329e63e94463983d1f9a3c1c4c58951307e18240858b1b08222cbac1fc5af16f64e145d65809b0122eeac1ecb1916d22ccc9ec9668b07727f44e88fff16322da49ec8ebab0731c2443e937306925df4c1a88e124024d5428a983704b637cac1bc2f91b2d480638492012731593e43e9399104a593ac1ac87d18cd60ce21c83fcb0631af4c17c62d0c3d513ea2785f6b05b2d3c6fe8b6494d30ccc53454c99bfa53246ce515da34e45742005555913a1a64aaa582b915622bc2aa8183260560a64518dbab04f268c4fe8fa520525edac10c5c10c42186c0e79820a0b7608c96c4a698816416c534552b913a4c4ca958400b04b4ba45c38def16b95296a52806ea00f18a42e0887f200e34b2c11c091039e342499c5821a5b2046c2fa801b0d4213ca05dc5c110fe17dc9bf80bb003653de69694f70c41503e31b85c7281d607e46087e91de5607612583deb03718cc710581990ce21bc00e9817840e3fb2a95c34d2a55604e44e9812b02b227446b9813917e22f421e8ef2b02347f438187d6b01f465c19b87d7301b1c144ec511988424462c05d25b265560265b4938516f9601e27885150bda456ac02c4cd300738642a455fd8912122c18595fcafab3b2cbea580190ee21e426b406781ca019abffc75917850a06140806eaffb16c42d78baeaff74d0cb5c806eaff3095c18d8288afef09bc3a957f5a6864e3403757f380360482bf8c3b10672033c1ae57ef917a15a437857ed8b16165c37757eb877e3f0a97dc0f5078a18dc97d8150afd3235c45f88bd0d3a4702bf3c61f022e46a2708c87d1c2149c61a2837724e203d4bf2c2d700dd5f8e43e87091be64792bf0c879215100ae2108313005612226f2c42108ca36fc15f8de5148d5f7e1d484652eaa3712108c21110e621b443c88771be61d3c41587a121ca0052beecb751bfa2d7abecc56100dd3de63848f78afaf11cc087967eaf931d8c5cd5699ad322eaa839cb8116360cec83957c7873a2cb2771c7df1dc62152bd2c2390e69501e00b940682ff06ac0bf911aaf3f2c646ed8b4aaf2f1f243e58912944b005c009801514495e563c583e0a47b1f3c91e578f83b6123a65ac9d9196a0e1abc6c7bd1edd5e26384939caf0f21a439a577f8dee2e02bbcc97b1c855dde00b9298aed35184a87520f899a14520bbc01324f6483c00981770a9141ce5be8b85186a1bdc8d74f27973e2d9c79390732e3d5d864a88608aeb305cc93d56158fde215a8d4c013235157962a1886910d65a243dd95e500320aaa932c15f03ee0f9a89dd13b2c2a4992ba6c20f04b55cde1cc8b5cae671bdcb67c3992d9d5b1e489890f11e65b1c08690a6ae3723ac479890f128a0a3c209971182be0f9a561c71515855c2e11b873aadff08c49dc56f385920ab2b78c23707820dd2b67c33324550b8601d803705c22ae2b63c91b11d6043484d477b8ef21dec59b56af8e2a09546f956adaa8a2f84b51cbcd0ee62e62aa2d5452a6754cc5cd56999736138c5e75079882241e2aa2c76d2a895a3e5bc876f17015a1e5b2876f16d959e66298c1eacdb3164b33c23500dd10362068c1aacab1bdc76851e58e124792b27c7091e9558f694e8b78ac6b1c4492656339c262d9ab18c4b309724c5c9a182d9033a115ab10cb632cd62d32b0bd57d172a582e3b98bc8abf71bdcb3555f78812390aaf8c4f90ea1369e4608da7117949a67b99268abdf0c9442a55eb896e04fc25955d1aba219baaf4c3a91bf9240e4818b56a5eb496c97a557397762cbc5b083b12ae557960488543241d577ea028be916bd57661cc83a5162d575e11a8282aba31634266927a82ef01ac29c808902ed497e118925eab9b2f8c5ae841716e552265ef86f717a1240ea448902ab971c4c38a808aab872d6c5ae8f4916c156de1798c9ca93b3274a4e50458472411253ec5c30cd2438453e55b39c3e2762282c6ff0a09566e1198284a04318d48105589864608cc145558780960a12ac2c04d028d304eb4e8c1318c1560e387822f0e6955f63ad87671725499e3b09266aab733cc03788c305aa1cd2aacc3c125d5535e25a94d70971369e7828da6aaab46f44605551a6c61d32aa7c7091c32314c3999785183d553699b8886aa8b1de45c955338ede2f3aa97cbe30eda2f42a96c7130e2a0222a45d48b0ea130163898c05002d54ae1a58140aa5310c418b84b0aa4b1c242768e3f10f60d349b9552397ba2f3c3e18be4aa171dcc3ba8b36a9d3095c9c554d9a62e) (q (ReplayFast.packedGroup 6 0x225a48cca3f12321abc464552da4ae27ca48cca3f1452303cbeb8a25066628acab883990026005400b89e3133a00cc48c838b070e04342388c0111de1c144ec85ff1191246651f8a29181e5f5c5128333145655c451a839910ce21b40098015002e278c4ce80332a5a217c3828f81180223bc086967f1d56116c4f98f4702a6246405580cd019e28e450f88c90d5227c431a917aaa5b55c44ec85b72a5a300423890a70bfe234aab8c5b90e062762a96c9b7140627646f685bb03fa23baa87d0070bed51662c997a2a8af17dc2b58edaa89b15942b586eca7c718d48544403880621cc1fe53a39a9603d47f24ee59dca0cec5bb403f822e04547cd803ea6d3220430c81cf1e954d1606b85dca5ff10242f94c8390fe320a017c02f1f8d4b5643e87091fd6493e96a8752a41321b443483bb25d54806436886b01ea493a8f3c86710da5782507d3070be9204e29588130f2926a692d81a50e2e15ac263959900dd139e92d87170e690d4e2e284ed0bf2496c39c40af99b2328c2d885f31156176c162818d0ab2243c47d805d126226a45079201015e03741a991e730222762057c009015e48242735201994616c42ed855913aa138c26d87d723ce037405780ad13b21e249a251e79946176c2ac909d301e23aa6d4c009015a4d146d485790a6134f63548d3ca2133fac2888709210a081c1389228a20b18cc8bd4f2785220f82206c40f081937c6a4c8d511c3251326a8c7152a5a572c04692fe984f4c045dd436590ea173c2e8937304aa3fb2151c713098a480a10dcc0b16d5028677c887d18ea23844e08c671c7a223c44886330722028400e8713240613e410d9257184e526c7878f273072174c90184f90d520d9446988050e9e091415145d3ae062ec21b2c6a922090a8e4eb898d3099086e43e8c6711c238f4050801d0e26480c26684f911220e44447863313823be463a821b103e1d3c122825b05f2269442a87bb0f7a227c4508f0f29364f8c793983b309a60f4520898b12a20a8c7098b7c854718246c98f8c84373be443e88e1111e18cc0508713003a22441c88e3d18ce270463a821b0486526c2e993d928ce0a8c1b28ba717465c7c8848e0886cb4f64a4d83652ca25862151c2a328ad174e43e88e1111e18cc63a8e3d01420074389920309f2086c12189c118ce3c9c77c93e311220e441b78365a936480c27c874f048a096cc1d983d05f229041518d5110a9086e43e8c6711c23be4447863306ca38f4050801d0e26480c27c801b11220e444e08c751e1e4f8c10d9369100a1d3c122825b05f23d1442a87bd238656a4a4d8f270ba64804456421b9df223844e0887d18ce38f4447863301420074389920309f23c3c1b284bd003622441c88c75043620143a7824504b60be47a288551002470c16c95a92a1e526c19891af3099086e78793e32ae2086c6648b808437086c4faccc916f1086e10d89cf1be23aec88286a91645086e27189f5194641bc74593a30cfe19d455e8af9167a612410d872a86cb028443e88e11c7a007438992030a1e133427c89c118ce224444786331df231d41b6836506e208f4b8482d710aa2174402882713ee1b6446294f32b5e4f8c787957128b2366c5c08bbd0d52479aab8ccc916f55166bbb867528b22e3c7328b78a8b3138c9d189c30eee292c58a8ebb16754da64658e3baaa61194bbf45d388aa0a8e2089618814321f44708e3d18ce31d42e982a301421c5471d40a190fa3be44708e3d18ea319c2e982a301422014448836506da2a5c901886f23e6232a93dc40507fe072472b51f388b60ffca4d40a18e9a1d4438a825b01420bd416b88548ba714549aa809326d10a8e43e88e1111e18cc71e8c67138231d481c82a3240621bc43b85d3048649ec4028825104e47cc6ec8f46a3e75cecb11837b23e6496c77581cb0d8549ee3a8825b05ea0c0417d8f452ae1174e43e88e11c7a0a8c901886f1b5621f44708e3d0546480c379903911220e44447863318ce270477c8c7524f61154a2c949b2c3210445dd85af0ba558665be85af20e549ee77c887d11c238f422a8ef910fa319c4708e3d111e18cc81c8c75138222441c896a102a6480c43a886f0de6174cb0c875104b6024c17a8d9713ee49ec787cf0f2ffa2e7ab0cc805104a209cb0c85af2ffa28fc35c927a8ba7526c19d8865131a174cc2656a1a9365a842e9c2450ea20dbe40294f2854721f481c88e111220e4444786331c7a319c4e08ef918ea00641a38715023a1d343a98805104a4304122820f05460dbc2e986b9047e11e4c25837b08124fd4c01984f02a65a84a4dc46b29355a86c26898519b22644b508b6d16ee38245b8584f8d72199c36e81d2b09b3f34a2f838cb0975cec07c819b03a5174e43e88e1111e18cc63a89c11c7a224400c834706de319c2e993cd114a47ccb9d80f91bb260cac24cbbd178e1f0c5e058479f1a2ebac22c4830bbe60fe5ce84e317a160e65de9777967a5d1e3bb8b90a3e70deca23843723e50dbe1b7837b089647048f9c5a909a90dbe1b780f903462312151c80510fa238444786331c7a319c77c8c7510860a8c92b8d4b0d3e078437686a71cda11568f98b6c85471ef438a83470032470ca87840905b2115415193e3115a29045218ecd140e232c46495910d525d1c5d88b9f171e138c9d157478cea18fcba3559188ca) (ReplayFast.packedGroup 6 0x24645448ebd0e12005400b8a3692332a2475e81772172220448c49f18cfa1f24455482fa47a306a021c0150026005c5448ebd0e22010c756930a80873ca446486a71196116c4f98eb915123af400b8015002621ac4368881147e3e5c67289f0807b2a2475e8015002e004c0218ead105e3ae44f990cb085e005c510817721722a6c8a9851d14562a2475e80150026116c505880511921a9c01e886910d6219c44083ff147e3e5c4f88cb9144a20c41569781142132e6150978a807b2a6c8a98a0b100a23243538013002a005c22d89f315123af40218ead007a1c443a9403d900a004c00a801715123af401980431062480c5128177217214745158a891d7a005c00a801310de21d4384803d142357545084a0b8026005400b8a891d7a010c756875093e7005c00a801313e611ac00b8013002a2a245058ebc95373ca40098017002a2a6c75c88cb08d627cc44e8cb9152a5a92794c013002e00545448ebd00863ab4ad44cb982ee42e4019877521752a6e0098ead002a005c5448ebd0933010c24c4a898066498a51cc107071928be3f0870b21f1287e384875293c70b4c196451b8a36604a01ec017002a004c8658a211e8e05e403484391e5100ce01e8eb908ca00ca4cec5b70d5226b430284c10a6100ce00a80170026010c75688cb100a00cc00f880b0ea23af2019c03d08fa00ca283c3ab057d00ce0bb90b9007a3ae451791531196287c75e881b151228a469388cd146a241c6078a2b1322336400b80150026278c4ce8033073e28e44f9833b08224324921848b07c62494283817e947305dc85c803d1d722a246918017002a004c4f1899d006628bc8a9839f057e432c30088cb143e3af440d88cd0d4e201454d8a252c6e3d6c51c8d0f13e25e2cb17887500d64eea283ca4b181e30d40858863067e0cf42838608947328bc8a98a89119a1a9c6938a2b19b2328c00a80170026010c4f1899d0066427c51f861d2f9e455c31385c914723f646c985f30d5a32e27adc03d1d722a24517915302ee42e41cf860111963af440d88cd0d4e349c54d8a25145633646518015002e004c02189e3133a00cc84f886b11065e2c2fe861d1fb2455c31386ad1472364c2f98cb9858a452a54dca9b229e287c75e4a9b807a119475c4a2f951228a4607803d1d7211945178ebd229e289444c8a9b280e36ac8658c7f24712a6e6b28eb8945f00f475c8465143f005400b80131417010c756882f98ee1d42163c2c7050900f68ab8177217200f43b38ebc807b287ca0388e7064e282c51f8015002e004c021803d213e3ab465e8881105e436414283bb10ea1c2412091a905ae1b3442e4a1fa2ae05dc3bc90b8941717f40bb90b9002a005c00980431d5a455c5058a2f13e22a2450f86a715361c243a88753100a21ac43692091196302c865845b13e6339448c4a9b82ee42e400a801700261dcc5084a8982ee147485c4a2f8d52287e00a80170026010c75695a91191282e8ab8ebd02ee1d9c85c451b984a607a0bbc013002a005c0bb8a0b0a363ae423280150026005c0bb801f10fa325475e4a0b803e2a6c28d8f5a8cb31f84c0a97628a37146c4728897079242ecb84888e8a3705dc00b80150026196443e851a8cb3196451f8015002e004c3198177003e3af416f8d3d1fb11966316801710fe004c00a8043213e1874353954b02ef455c00b8015002605dc50f86591112282a32cc013002a005c0218a2f2d4a593c3b58ebc82ef005400b8013008628bcb52964f1d7a05dc7d68a3f22821962517c013002a005c0bb8fad147e32e450f914121761dac75e887d1512004c00a801702ee3eb451f8cb9143e450485d876b1d7a042c0218ead20721d4c512886f23be28bc46a8e11265a0f3a8efca891d7202843e18eb721953eb643f8faca28305dc5448eb9002e00540099141145e2354b328fd90b6e1aa448e952ca28305dc5448eb9002e005400989e3133a00cc4708633112e0f0c8658e7f86665f7a65cc8e102ee18dc700914082ef238400b8015002639fc5088a3909c6477c0bb8fd9197245063ae8ebc997316c400a80170026010c756887d0ea638f437990cb11220ccc1e68927143e270c8a04177802a005c0098a8900863ab416f824310fa1d4481c8753259a20144378875197205da8efc015002e004c73f8a110eee42ea73fc015002e004c021803d2c9e3af473f90cb2a3e196273fc015002e004c021964f05be3f6451c8a8906a2477c3388675145e23543f59255118a22f4778886f1cfd477e00a8017002628e4021964f05be3f642d88ebd15123ae48ef8a2f11aa1facb81833310ca5cbc4c084d90e661cec43782172bee22fab81c7eb002e1bcc37e8733144a367c03151df802a005c0098a390086593c16f8fd90b623af45448eb908425c0c37986fd18ae289410b90fb1c8613648ef570395123ae400b80150026278c4ce80332e1d2a267568017002a004c01e8cbf1511498eb8190ba9513005400b80130086498cb52964f1511498e38d9262ae1321f475e97038ed6455ab50c5b1124d3eb63148facac471a6403155e188ca0e4c19991189f5b17047d6519188ca10848c855af81e207ac0a44d3f8d3217d2417c82f11021d4a28ec8870a3a2fc475c451d8722005c00a8013007a3ab41d18a0b197a0a1c00f8d3f0a3956a64028750ab333fbc47290e1077e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc079804b2b11023602f886d06920d1c43b937310e60eec66e808d18be3c1498587fd2fea0b5c07981dea61715bc98541df83be1ff2046c3bb09da15b478287fd2fea0b5c0799244811702340458012a61721cc98f4d3b978a2dd45dc81418d523a3a02fc05f06d60d1c43680f501e603b438883bb26e649140a08d3aa5db1e843a652458ada34ee03781df809634ea0a0c86d0e22493443c8563248a135c3a5804b050d017e38881df24e221b4926805f25da0502938c3bb06ee514492d872d8ada17e20efc86b10f2171c2e294bd04564dca0a0c3bb25c25174a288803103e491202fc3bb25c21c4444c87e1181a017c3f38ef51af20df4b4b96bd24e221e41a48141193a17e4262872d0ea620a413790c103be069c0e484b0a5ef01ac8e096949997207c388806b00da1f7442b855d199528f651e8ffea4c7227c0b3866c9d5f3abc1f04ccb8f62332c3da886724c54bce3ee85a910a54b3698b8477096d498e76584c2a40718e415d51fb975619d45e251df904e209400951838c761baa818d0cf2bfe30027accf55102a15fa729c8df195a12d267bccf70a86227c35f85c90cca066441487111eb22aac9798c0d2e31130e38890308407264c4ee8a4107c60f8432688b10406130c2aa82b91fb538ee5b78b831a422c9a665c71111423ec2663cbd10ee22d22265c4cb003a01b42b692ce993f0cec5b44c1390ce21c48c14be981ea01ba08ccb7902321de45c3411997d2219c437811916fe227c4518b8516c6526c8a78b8319963ffc1228cc729e5046608c8b8b113a526c44c942102322e2c44e8b631c522fa44438119171622745b18be910ce21bc5148c0f193d04665f4886710de04645c288a116c62de46098ccb103e327e64f8ffe82332fa471d8dc3023138ee5bc88a70ce261046098e3b0ee62e0271dce3b16fa219c4378d3923be394a8a8c77f1669394e71d8b7d0c4e21c4854915b10ce187c6ac94c125b21dfc0e08b35109a08b47d341199bce22bc4558b8102322de26acc86f1a72219c4388c6b0c3e045408b8f9b26f1046643787bd17d2304c39984d90f921f2c08c8e3b16fa219c4388ae9155a29ac4438a2b1452328c60785db16f642043138d590d4e1aac356861f0202394c46584711802306c0be842900de5e045a64e5390ce21bc40288c71ca61d3a6acca2b13aa356208cce3b16fa45445b188a316fe16c45bd86271c762de46098b7d10de34e443388710232187c8efc77f166a41c48d4c6bd002504668a88b6311462dfc71d8b79182616c45bd8b7d10ce21bc69c936918d61dcc3bf8b81166a41c400981170232012c9bc8255045a1d3ca2a8fa699972fa4665515197d2219c43791511452303c6058fff100a09145bc874f182545465f488869c772fa471d8b7f11462d8c8a88c8f22af303c74785ff1d55454671d8b7f11462d8c19d949b113e2e148a88be910ce453c5c188871452303c6058805196938ee2db915113aa2fa44338ae9155a29ac354915307b222845c28d0f1dfe3e5caaf8f47100a20542bf915713b2405471d8705273223cc27c810d1cb5455e19e833f11e614b44d651538d523e928a8cbe9195d450e43885171a12006c9bf5141a2a20712880c10b186a43e672c88baa1b31fac4b250cb840e096a864c0f3162608cc9a950bb81e642e631a8d3ea13f16c49394be9aac22fa499b887310de55647eccb810ee62de2620c9511175304e3b38b8297fb269c51d40f7a5fa5a32021c86d112a0f0c5a683912e720cc443c88771c4203dc5c5909f16fa010c5b1949b1826336a021c86d1c422e2c5a68b1b066221dc1a6834b1882010c5bf8fd9098a2dec39987370f7a085c6c98bfd1209427e4368895078638845c580f72e722c6c1c88b870216427c1a6834b2172010c8369101098a09c46c6509f969a0cc443b8b632f6e2614609ccd91a66304a07bc86d112a0f0c5a6973901ee427c8368b7d29e642e66208f9716fd427e43688792526188435e8ccc9fb321e4276937e98830d2c1a6804304861a14bf040f786a221b443c8877227e29241e6874d100a232ca79834d00862324353947f16fa3e5cac88243188245ec03480f69f5b00dc01c83de9eb721b44494f4791920bc44664d13878e344a794c6bd023510fe44e981319e61a7c21f88c09d7b0efc9604eb98e161f8444c88bd0e663ab62b58cd6892320ec2484cb98442235c54d84091132146c6ed897f195625dc60780d9197221f47568b6516f234846cc8e209d5b175446b84e31d3e19c42ef876f00c64f74672c62d1c4132e62ea833305be32e427180d91d3e19c42ef80630b622f0c3ac8bbe99732e445ca86f52d412a6e44c88c10d3e3d82544cb7f22862cf251fcd0f16a528de67c835a944b15b42f84a2189e617da508cf43176900f646b803c9417343c5e149f3974234f45d4451d8be217d42b68754807b10ec44e88c1007a147448cc68f048500f621d889d117e23042b7803d068a006448c8f6100de468c05e92f6923301a40d191dc8a3b10ec44e88bf118215bc01e834523f60b3477a806f2ed2068c10491dc89330d140bc943d08fa3a0a021c08d011602240bb403d868a10ec44e88bf1182320467987f70332518411895c080673fb42678752802f112c45f401380263ab400a801715123af424c81772172147401990bb007a010c79487752d4a) (ReplayFast.packedGroup 6 0x547ea528f7893df27bc455482f934629041888de3105d538e6878bb6a97b2d54973cb4d1cca2d4a7c6cf8d1d6e2dfa7e6c34508093f2e1e695869f270cec8d78fcc9c4b21c443a8cf78f6616443dc48b790523e4a24cccf711420d1424c8e250e223134a5282a928b1126667b88a110fe0d1404982a7287a0ffc1828f1709320dec1bb94ab21d221ec973823d116e1c5c314806d1f96090c2a354ab90ea172c2e493cf8f661eec2b18546a5cf024c450834521d221ec310823d116e1c5c973806d0a8e3f2a24cc345114250f478b808f017a0654b9d84990d6a34b2712ccf7114221fc1a29459152e0aa41bd94a510f61c5c04480bd08024f3c0098e251db1516645093ba99ef228443f83451bea10bc1df8a9706ee0ffc905840508ea004c05e81952e763c5c0bc85c10c52188467b9458a94b17342e58088a92b07440094e5d88423972a35c0f1034a17d20a6c637078a03cc0a6545590fe144c12e9338a80f2e645c9875917294eee20283ff039211f29bfc4012be6066403750a98c6648bc2fa90a926e703ac044536185be2e945df8a610ce2478c3db4d678666359a9afc685305139364a18e4d0111134621084d0a663368c82b532d98e245720d8c1b11b253b3e2d884830bb63a2c06b80d11d9d33062e78cc0a64f2284154966ea5ef206c23688caa5db239cb4f50139e124af43da42c78dfe404a114c229058e52aa183c01304b24c844158306805b1af401652e18e2a09647dc874ea5bf1c4c28892a7a8fe1aec93b4bf589e62fd404443fd80da0a7493783fca4ef4f049b4947ea45f4b4c9af4faf8d7a3c847c1c1c10dd139a62fa92f525bd38ae39a8733047213bc0374d0181ea301634d85f49607202459448b785ae08f23f4c25d1e951d5e43c922e8e8f1c4404988291a010dae3888563257a4bb2143c8e519d1054624186751c5501061dd815101ca0104044834726610106020815100be019c07c91c72f361c4428884cf099a0a1c16b836b2e321d1c3f4886710fa1eec3ab90e5292a0a9c60247e98e2221ec44f8fef0eaf3c3c3f488b703be2eaa3a3c7110f3e1d1c43d42878082143c0a8806701f2471c1dd8757100a20ac3a58013050e0a0c0f181430642200cb8c85691f0623223abc3bb254e1c443a78041099a007412b8b03068a3eba020c15101ca017c03380f9238e5e6c38883bb1cd220a493b92a70eae0954020854130020dd2734c15101ca017c03380f9238e5e6c38883bb1cd249dc3a692a790da0dd293bc2d704561d34401808910d6158c26b4e6982a2039402f806701f2471cbcd8711077620143cf87a11056004c734886b10da135c1ba822b011139a638883bb1cd20dd443c980128d5494e12a82149cd3078c38883bb2fee39a2905c47707fd35e641484dd9056004a0a8c1ef0776019c07c97f50ac60df48e392e12e325a5c02f871109ba0c6c137827d0e9e1d4c6f9814702a220143d1801329c6184c0e681c7080648d478787e911965bdc45bc1df17c22f3c8fd8df7173513761dd84b12d7a488c26e83768ff311dc00947e9aa5e2f9226ec45b0e220d14965963882f72f1c3548bba81f301ac034844301de45d440140678776111407c8067241635e43f38c0d0fd222640f492f701de188c1be96bd068a0d2404484dd116e069c3fc84b124ee072423f817b0a8a19823fcc31b04fa1fe40e3814689bb12ec25a831b04fa13743fc520b888a0eec19388dd1a96015c0cf96749af3237c905406790ee1c4c38a80671af1482e07c83bb24a60b5c11b87fd264e15bc905886f1ab5494e22283bb06fa0dd407788731ab615bc0378321051604f425d520b888a0eec16b823724161ff42b78e9a81f311141dd88df01f20d246bc837501d20b5c11b8c0d1a9601bc993856f1ab63a6c437920ba416494c259831b04de49c63a78df31061494e0e193df1889482e25d84b504de49843a740f991be11141dd80f925c2488c7798d5a81f3237c02f9361088a0eec9298d5b10de21cc91192eb01f23c14b3d8056a3a717442e78088a1cf0e945954ed983a23b623fcc7110026288c8e9408b8e124baa02fc3bb00be02342b685630ad215bc905808b088a0dd48e2822b01121c4c2e284d70096143cbfc87f900253f0e46c8ce88ff3237c0f392a7096912ae4048be08117017c046856d0ade482c62f85630776022c21784ab04aa08ac38a8379042a49143fc87a30f4e4adc87385c30b823f0a873d2b721ce21ec4408fc2a48b0c9c141520b81da171c2fc44ab811610bc02f808d0ada317c2b785630776022438985c509ae49c49bc80f306e6012c255920b0ff2439c7e144ab877621f42558ce8a1cf227ca4a408b80be0eec1bb837501da08ac87380898112022a873c05f011a15b42b785c50be218cc02f85c5011a15b462f83bb238a158c389856f06ee03b41ba822b09ae4de402597f90a1e004cb2087f90f0206a425e854f248a219c3a394e70f76327423b8e8302a6077c5868ad117c22cb45e28bb902161aa42db88bb1f2e34544e7880f11fa27544dd90e6a61725240ee52458ff221ec450889f1f8734ec0efd5452d4502361dd8fc32686529202fc3bb10ee21b41a3834926e6017c04681df09da15b48e197f501e60dac92241df811a017c43c83bb18be1fe419381df0ade17e4079836b2849077e046805f18be1fe48e183bb2fea)) (q (ReplayFast.packedGroup 6 0x5a6a196c62d0b9a529443c887110ea21fcb3b8c6719ca22541e78255256e201419693ad10622694970935d07fe53ca196d4a510fe18b444a83cf04aa21d495b880510f2012c1148ce518ce1734b3b9635065a0a14104935d28b253ca9aec91f26ba56e2b3bc0912ced5b664d08ff0ad4319d453d8abd15f22d5470e8b6a9f932dec58d8b4d1f922dfab3bc51302361872a80cb5d2a022d5a9b8d3710dd54e563879394ab275d74ba78b4ca7ff5ecc02597b0a6f30d249bc924ea69b2284a3c530f8a564c3a823c1b30c66411c449532f866a24aa876c6a916793c0e7818b14a07f1a746564f7d863e4ffa7b5c45d1f253d665df85b117493b4e5de85b1174536e659e85b1167128de30d86213042073c96c85f691ab16dc5c88b3d0ed62efa13dcdb90d3259dc69f41b391aa06cc433888f0c6623540d98867111e18e446a81b310ce223c316827a8ba72d542d88b5084f73b4c0d9889b1e1e235443388910722226444e827b0ba63df493e949b2fea41cc7b58f59173e2da483280d9081628da7accf0f23da2f047ac8b6a9ed7227444d8b2122a62c8a2e9c27b0ba62c9458a87771639174e13d81b311363c3c76985d311aa219c448839111322b6c44e845524fa3d66876810b130a262c4ec89510dee22ec5de4ed383662354433827b1c0b028471e87ac9b432dc45a189111651121e048808f106906ce46a8487111e18e446a848711223684460932f036638146a58449079d351e3898a2291172dfc2308b6a890f06cc13d82e190fa1eb20d9d3651c0a1f6c46a8da124aa0b84997927d04f61fcc4608ed3090e21f49e4887f028a3c3c432898d1302352c224819d08125e7cb8f8f0f03665fd4bae8ddb1635121e43e886b0bea17e444586370096289c00e97c0883b032c04442e185c223544478da124aa38143ed862d0c663c3c33586b905be1adc4fb91df1a8e004a170ce051a9623546d088c108924954a4d87db111e22441c88f6b265e0674204827b0c5a18cc0d9959312ed06cea4d907324fa1ef420e979f301e21944958923131a25444fc971f05c240fc10b892913260f841f18865131a268c1318f9307125b6412281b32d420c2442884870dda026c35388d31eb225749a65593a4fa303c49395931205603e84a841d0dee2e14594904b174d40fe3958eb3207d5e7ebcf8b66a0e741cc5b15095a12a2d5a6d0ce050fe609ec3ed8da0afef16c4b9742138332489c20082130559564e37b96d8a6c34d84593541b90fa0ccc5ac53db88d6506a708c3c306ed381646a88bd0d3a384443f887d27b6235445e88bf034a09ec03791c1195a4c4c16582d505a2526c93e88551efe201434c86891e1e3814b5088d31fba5f5c37a9592afaf2ecc3548bbe9fbb3f745de56a19112561a702c2f504c220d400e8e049c23235445e88bf034a38429edc8d5117a22fc0d288691c23223c34e806f05a21b6442e427b91aa1fac70893db10d221bc44888bd117e069416884a500de15ac2b3873b04f613529edc7eb11aa1ccc756886727b6223a756cead11794f6e70887eb0e6a0b3c39988d50c663bcc45e88c510ce5a84448827b094a4b7611d84d5003a3afa708c7eb11aa3ae442e8855100a384441397d725ba1ccc39a8db109b2085c66b8867113a5a84448888f0722319c31986390db23c3c4628409195a526c93e97f506b225dc4bf898f124e32ac9ed85db0bbe234c06c8b1b16462c643209422afeb2c5c5a68b5516962d4cbf4c6a912395f5e3f588d510ba21a4437888f0db222f2708c7eb11aa3dfc42a8eb91c221c2441a4e118fd623547bf885510ba3ae46d88cd710ce5a8444788350c661b6470842f586060bd442a57cf83de239c25d4bf98b922fe2bd2c56f05ae3d8c3fd8800af472d0c3e18b3eaf1713b439c537f8ade496c9bf577f90ce0ffa954cef3088e4aa2b40cb45166638dc5a154fd97322e5ca7e8f429c2f1a6470b560f91325a02927d24f0e9909b61e0960e84930924136499587d226543285777888a5da646f88c4aec75fa492d92c6aec34b1c54d925b2fd1244608583a11222393a9b2c8d726c91f9e3f38a2eae3321f471e804b11ca47dab84cf172a9e51a433351f78e120f0c11b896505160b4c8fb57038c5a3c6a8fbc23723ed5bee2889788ad7b007438796faad4b13ac03756a38e1208dc4b28cf31172583ab1cc8992ec53846b51963911aa219c44887eb10de1ccc39a889d118a3bc42788e11098a09c450f56a391aa1fac45e88bf2d4632b4223856b0ace1cec399924b0e1e08eab51c7eb11aa22fc92b87eb11aa22f40d28ef1089e335c16a870d1b3e1ceab50d0d90fd631d4b4fd7812ce95a5e1a3968d86920222b3ac8db1de6135446285a9238159beb7b8f42accb22fc46087f71de5593e0748088ac831fdcbd256398e121fac39a887d18ea31cc9528c67104e432c9164e11a40602841e78e108a1f1c2480692d52452143ca09562f848a48b2affc3c52bef18e489f55f390d221b4bbe558b898a4b529e5c87f294a562a88ac04b27950cae25a84bb05ee0caa517c8990e161f8464088bd034a01bc16a84e722291f9e44c87e7117a310c2b58a2e932b26f44ca434d869a02226a1c51526aa350aaead761125556de00e87151fd9552e0cb953caa5f214c42a85a723e256dc3da522d9be61d4c7f69413245954b641088230025) (ReplayFast.packedGroup 6 0x2d741998b4504463dec5f18bb729da227448c8a0aa6b321f4669533b84463dea32bc3330446249c32b4ff990fa3804b0487090c6e26fc287c50f1ff248b208ac11526b11b8e1e2863124fe1b8c73e4269af7209a26aacd5506b109a6318826924670f2c89f4269a6762d745c3839325d20ccc318887d16122b3454583cd168a09a43848bcd04463dec7108be284d30f341348631246618c47004f7b857e10847bd53298a2249da919cb4516ba2e1c1c992e9066621f466d8cd91a6648cc5e682231c8653b42108be3113a4ca4a3c851125ad48ce5ae8b09159a2a2c9bc923326f6235c5f1537b9b7e578433890b4a4672d7491994eca6f3007428892d4a467315ca3c8217113a48cc7214269a6760f1439e8268a67718c489f5297af663602919c42117c548560e88c44a237438c418863311c2225c418863321c60f341e191052e2e1a1447090e1287e223a87fc3c30b864e9431b80f324fe21b4a0595c506f1438e269883127d63c148718391079a0f0c1e4929b06664414b8b8685019a43848e8919f11465322871c8310c66225c44a886710625c5c3428f0511ca170c89586650d4e423ea7288cc9e0b20c43198f049f6f477c3a84f0590623a1c63e8f0510de4414b8b86852d153cf645197589e0b3c14418887d18fa3a1c88297170d0a4384a4f866704ba1ae435a94130fd13c164188f3d1e0a024c12b948b256d3cf663e8e870d6a1a1487f4f05906231f4743887d220a5c5c34290e122564744333886f2b1a097435c92989d0f18dc73dc3cd227d322e1e695f6906320c41e695f705bd20c616f887d1cf631cc16f8831306a39ea52dcc77256d20c6418824309a649f452d8b7b14e62bc455a8bad173e2c7cbef8b5094b7296c5a68b4b162e4254ba84a5ba93649f47438a5b16f629cc5788ab5173e5f7c58f4a5ba4fa322cbae8f05153a2b6452d8b29163a2c9459082bf22321bdc3e184e30b5e0d52782c42101b2412c73794c912f62ed484b8b6899175d3c6454e879d0e2cba13ac74f04ea216a743d48916ee519c5dd9741171539ee73d84d327d620c41218e871e0a423c8718f3d1f6e2caa79ecf3d01b22e1caf48b72a1c72dec5b38fdf1c69423e5c090691c6a2db27dbcb03163238d458d4f3d81b21dbc5bc83a930593c165a69091252d3a1e5e88be30ede2e7273dc8e51eea0b7a6c4c25d27e243da6c2cc0708425d7474348319b0a0f0c16f8c7d10fa38f4050824309a61b3c36d88e50c5a012c1b293a1011220c4333866510e65b52418c539106136161e182df18fa21f471e80a10486134c00d85d106921b3c36d88e50c5a5b54333866910de38649bd4d5f90ee356e1a3937889a71a242694d51a9363d0a645d61916c52b5e56b8b8698fb21f465044d391ae322c269866b0486174490a8f0095af2dcc5db8b2b27ba5d02335c1b319160b7c6c488d91eea3602269c1b319160b7c43e82431136354463e866b1b12565446c8f751e0a23046ad950d2f4221ec2e78089113621ec2e78e7b1b0a134c35b8fb91f6d19ae64582df18fa354443e824311362b5c3358cf32a1a556c461873510f65bfc778466b99160b7c63e887d0486357c12e866a9abf322c16f8d5115ae3cf400e8c7d10fa357c73d820b18ad357e6a88c8b05be2b5c79e801d10fa357a79ecc7d10fa226c9dc866d032e235c8474da7803a4e5256bc1b31916090c44d8ad711ae369a63ec7130e2a022256bc1b311362b5c0358f052c552b5e6a88c8b05be21f4121889b2a1a2b5c04485cf28e52b5e64582df1aa2090ca86887d0e2a39ec00e96b50d4e1adc35c851515ae526c63e4bf387862fca6a8c89b2a3606cc64582df10fa158c418c83129323544c014a238a223e62418c59110625b7c04795cb1445322e64588d71ca90dce0d082d506e6113a645c89b11ae246648c8243001a230431b931321c648ca5fec8d7087d097e180825e883f13445fe84d12f6609a420f81b32bb5107e20f85c10b9232ec5ae8bc3170e2a2c5668b0917522f8ca2c8b448b9b235c8fa441f84d252942e585c1083e202c6648c8a883f4e5441b873d1aca5112134c4d12f6621fc67284d11e7a048c2e085c90b9a172ca52887910e221d443f8269169a2d545ac8b3116c20e6c9018b5d06262d4433a8b4d154a2b840c488af1156541c20487cd2dfa2d5a0c4c465148e241c6b08d271196123c0c486ad101e446a134c4d1024617042e485fd04d22a8459a8b3915ba2cf45a08b4906660e4c33a920308422d142f9979308ca290406988cb13fa2034af1426989a25a6cb3b82690efa2de2134c3950b82172ca52887910e221d4189846504d250ccb50933b0812107c78e82a927a249eca5556fd98ae5bf4104927b0e9d5a8610b822318ae2f42134c46506260e54210933b04d22a7ab4dc5c10b92480c5d28b8317b22a0c5808ac50f6e4eb2b3bc5c10b922f0c5c38a8b159a2c245d48be328b319d49d6c3331bcb0e9c6f2533b8666119499d4f3d89a22ff64728f3c94935294524860f227d18565fe864e89a33234196c62d10ea21fc19686150d7a319c67287e9112a0f3c2e085cb294a4e54ac985c10b921342196c32d0c5a17042e485cb294a21fc6338ce5112a0e441e7939509a31344a22846526bb529443c887110ea521c46582a9100a52ac9e88d5c89a35284740929b01b23f24a8484d12d42))) (q (q (ReplayFast.packedGroup 6 0x1bb261bc349192a2fae5c197d71ac11d561a288a10e160aa41188f1d27de4eea331c70b0a660d14bbe87e324de471c3ec83bf1bea59ec3314533a38e1f8c3aa80f50a665fac1df934310f20df4398869b0bf114ce3aa8533002a471c3f087d9293603d43de869b0c6630dc2fd915b1a025424398889526360e4420488ad119a2904beb89fd17d62fe668794c48eab14cc3f080150fb21ef45fc8755186f0f0c64d911497f314cc1434bf397c62eec5ec8d3d178d1d56a4d95090eaa29f4a16867517d72f0c8028b6a94fb1edc5d247559156232c5208a4720da27f448396dd10162dbc6e58b408b9f202cbeb453390da00548e387e30fb2173c935886d2cf657cc29993430cc723942e8c4bb17e612d2299c87f293614cc43f83488b9f21fc00a87d9077e526c1a48533854a2dbcbeb94928693538c5e142a5901653ca11fc89f0e1622045fc8f9f2d19084644f85430e8d05ae3bc960681ef5f245eb401582ee00543ec80f702ee005411f816b002a499a0b5cb75200a2f5a07bcbe11ee62f52074c16b0111032e11694b2802b1c2c06580f70a861e84074801504b20844440874e8423005412c801d0a2a1d42074c0f70f42150c07480cb003a1f9438592b910d617247fb91e481ef032c3f29469047e227c385950301ee08443dd8ecb054a1adcaf2874e854b007400a94e723c9084606588292c26005207bc2a50cc103a606587e528d2227c8e3870b0b864f1c074926301d730dc00a40e98fca51a42e193c7238e5b14065801d113e4ae43d487a1002a096407485f12bba29f49f8875081d31c2c39882110429032e3f29469047e227c8e3870b01d2170cb6293c701ee02240b580eb0cda32dc8ad92b925323eac43680ca81ef170c44f854509da03da074c1770fca51a411f889f238e1c2c07480890b9e250c2a2958d0d4e1ad433697d51056054c0cb81930ea208fc3f2870b113e151433092cb0fc21f643f184f906923ed417987bd134a21b45f588871452292ca708623301214cc8798bac8693131411f87e50e16227c2a2866125960d3c7da82f3201a2fac4438a2914963a3c7d28e99284d03a63f294690ba24f1c44f91c702d605dc33687a10fb208fc3f1870b02d651a42e886690d72004c35a86a7069221b433180e90196047c3118fa48cc7006c28a875104ae40349f3945b28623f3c26c85af110e1c1c5158101194645a406543498026174443d8f4b29d20d2427c93e728b650c47e785338b5e326444341778fca51a444f91c70e1605dc00c801b0ba205ac33493c721521ad435c82df10fa4a620bbc7e528d2227c38581770112173c4a185452b1a42a416f887d134a19820bbd1c702ee14cc33182df01ea4412331c231068e227c3858c4d0b865c9a0bbc7e528d208fc44f91c70fc61c2c3aa8167220a0b7c43e821110f6198c0bb8829267a37ca299c7e528d21c2c299886b0b86172416f8cc10cce1e846f84cc1913e1ae435b865d02ef05dc61bd3210cc114ce3f29469113e471c3368669278e4ae43d086a70d6a004c61b82df2d8a14cc8824c37803a0964bf145338fca51a49e3823f0fb203ecb8b94131fd652da11fc23f0d721adc8e3816d0fca51a40098c370d4e14ca61bc89f186e4fec3364c37aa7a4db462a4533913e15143d4834d1a2e101a11fd1c702da14cc99381a50cce150c44f87e10fb21f94af6823f0fc64c5c47485ab2bf114ce44f91c702da33041a687e51c9a14cc044925b0346174461b45339c9a228ca0185430cde06640ba806f0a660222850c5af1911338e2d78ce3110d0d361a5834c9d43451c5a24c83888a019c45f4bf385ee4d5a3f3c70900ce25920a6c05f12c9007e31c814d11ae053400f8ba904d20b7c5e185b117aa225c1c883cd078a0f2c5a287e7170d0536134801f05be2f0c5cc8bd517e6273c0a68a8d176d0536bdc8b5d220e0f2c0a64bf3994609a400f82df17862ea45f186750b62048c5848acd15162fca5fac04d24692fce05785dc958f0d14750414d970e09a400f82df17862ea45f186750b622f545848acd151636fc52089fd1dd1007e31b801f16ba3fbc5c3814d17862c245668a8b22f60334af08be311ae0032371c6a92be905367f7814d003e18dc1348b8708ca538c2328b5d07260ccc5848acd151621fc2e08cdb19b235849bd86a717c6186c684858711ae42820a6c26917aa576c31b814d0be217dc33880cd0d322f8c00f8b5d1fde443c5c3414d879a18dc4358894803f18dc0798095029a1b8c2fb88790b8a2fcc00f46e3812a053431b86e310da3282371c0f3078a18dc58991c517e608cc04484c909d251ac037414d8c6e006400d83490b8e503cb22927f046e15ac5fa409581e60f1431b804d25f639f40a681c1012a1b8c0908ac7069213bc8e2973d06f11b8e2e086e3190502560a683c50c6e39f40e0940f012a04829cad12b15be289c3d8533baeaa48e2713c39b06664cea60bc64f0c9a060425f8c168fcf092c5ae83331c4e26144ec8a1d0dea2f6c3f38bcca6b322747b0843d184a3bd445e4f6191821a8c7b04a0b98fa3602134c2692bfe2d72134d35911ca0d441348bb714164e545e192e91a1d282e5c38269176e21f431b92e91c422f8c505863716122b34545917b019a57829cac639048639eca76535984d23fbc7fc8bcd26b20e441e683c515162b3458492e9170e) (ReplayFast.packedGroup 6 0x2d9c16f8b6b0b62316c5b7913116e606cc5bb8675191a3fbc5b4945f1632012c2818609139e328c6e98b4b2f6250aa898d13116dd0a965b782a516661dac5b24ae38c6e2b8a9fdca6715ca2aa45b1949b23e50a96a018b69054a32ec5b942a5a7f60f241528b6ea8074fec1e18b4b079a0f245b7951516322d8c5338ae5155206cc73f8b76a7f74f2c47093cb16de2dcc47282a49e3718a478d53cb8c66225a963c70d01113d867b0980b258d43fe87f82dea56b16ac048858925694f1644f96baa7731604172891aa74b5a5c1bd4da98a7602a203ec5b10c9e19346d4815d00fa14c29c8cd4f0fd632b47d39371918a08d4779536b98b2110c13645e98bd208c4076535d8cfe4d5e06b8cb099c7221c5158cd90cfa589c671533b9bc627c44878a4f20d6232a77ec4691df94bee40792df88ce232a057cca3015e120a965c33901a60d7295cc95f04a1494e8e38e2aa49b21bc0788cf30e6613bc27692fb00dd43ae433886f148227f46058aef253d3c9e439886f045a494a69dc1b7037a50d250dcb0b126724ccb00483d83ce1bb20c4c33b11e623bc2bf90cf1e4d03deb568be121d62f8407b8a1b10ce21bc0c48e290e99062695c8bab14360f645f0886710e621bc9658899113e49343d38be5178a47ec235818925d62d7ca378417148225ec6ed8d0f1d1e2cb45dc86a70c5e304c9b1418987b222645f2889f23f62f145688b0d10e621bc1c88d3b165a55641e3946f1712533c41e81889a770f6444f8bc511322f945d5886f1a7642cc288939116bd4ae695c8a1b17c211ac96f93c4a65334fc34c80f1224a33cc98dd22f25f7560c07352df9772227c6878bc4a5732f845cd96ad25724b2e5f08bdd1012302c50d52b98c4e1d8c5eb877d168e1e9c4378867249a21c495c86211e421af49b152b990ce21bc95c936b2aa14ae6438886f01224ca495147a790e621bc11682550e6a1e9c10a526b82c61072933c6350bea44940734a1b96ea2f8450d88a117ba228c5e28e4b1771161e2d585870d7631aa50dcbe117361d8c5eb8a1b2d593ea67d4863f1155286e5ba8be111422f7440488cb16ea499c4508bdd17c2116cab5926b1c651b2e34b92d30d921b2c50d527f8c4e219c438947f0c3e144c93f526b90ce21c4353862728fe187c289851124d649fe06194c1254617d4009869725a60a6498b8402a4d721c4313947f0a26219c30f926b0be217d4277935b00de16ac1178faf2a9149ae34b92d3262e08bc14e8403038e5522933cb7511462f144508bdd113a2f945478ad117c22c345d591fb1d1a16c45208ecd24ce38cc7a186ab0d5a55ac2388c0117361df45a38db316be0ccc494905f0e0a4274477502f8b6240ba933d53317c1498e076887a982f009460b5235876657f268ed0531a3947ce1c9933a8007000cc084d29866634a2660c5fd198142a607690a883bf22140ef402b874e00aa534c39314d10a8e00e82a2a3570ccc8d54cb781da32da72ec3a91cb9204e37e881286cb17241b251e58d725b228e2d4a5292d45ce8e9941e8eab0d1c3aa43fd86960ff2811c5cb25bd171e1a2983281f7408c26940ed8b8a03ea044c0ed011105a60b4808882c7058c044416f82de0222071c0e30111039e073808881cb0394044417582ea022205fc0bf0111031606280888183030404440fb8b8e022205ec0bd011102a605480888037006c07d40fd803603f20bcc01b02f1047600d811c803300640bc411b8032046a090c019024145a65a4877f1739451e58f8b230be62cba88acb3d0cea2ce2886d84116fd3f268e38e249f6b08c4a524d858d36456c0cd9370808700548e387e30fc21f643de85331e32173c0218bf31b0a007c7f78beb10163a666648e9916fd36164f98d8511ca37d45f591151aca2df24f9cba513e62e7a6c2cd851f6a2ebc59081b101b22d4a7dac45b222a0f240f684b508124c5c4568a4112f611acbcf4d8586923ed46c28b211be3343c5914d8581b206c45df87631721010e78c97b304c614cc8e387e10fb21ef438d8c8d2e060e440218879294a07cca908d85055237c49ae4d85af3249f4a4d95052d9a22b46c28a41148e25ec4fe890701723eb42458489044e255492345e5869a3a8a021cf190c5a173c3f087d9191a5c0c1c880152f6621fc29987e30f7a1c2c2f28737042e4434bcc80431d4649f46c28fc8a21b2d845d6865f2f9a3e56199910c80870cc46c280429e535f345d645e58c5a21fc278801b098a4a4c79486208b9f3c6429991c70b9e5ecc31480bb200e1a6c82d915a8b9f17943f291c729b614cc00a91c70fc61f843ec87bd1f2a173a2f2cf1910d61c2c2e385c5011208b439b85e5112a0f24a2185c10a6600543f087d90f7a173e5f9911516a62edc5be84650b9d4456afa86a91f1a2d52881c19d03264c9a879c01f1655424e06684829fef3c3c5e39475165e440c5dd4fb5a126232a7cfc67514c13e56472869b0c663dce0f691729e331f64bd74e999f2e2df22e7ceb70202233435388cb1a5a173a6faca8b159a2c245f1801f16ba2cac9748b872f7a2ea26f8c8a108b6552c8f94dc796fe16c45bd40c7818e0472660d4cb0c0e371cbb74cb78d3642a261bcf9516360e8459a475584620852331cf191f3a0222299c6630e1614cc3f1926f114200543ec8755279630dcac895f50d524c3264cc6e9111a)) (q (ReplayFast.packedGroup 6 0x2bf453f8ac1240a44248f085030cea042c75d95d5139e0cf46518ece9e7b3e3c31992bf2f462f243b591e094b33e3c30bc8890f59184e19292d28c1f229c3de8f8f070a548c8f088e724f251ba22ac8e723be2964a2c4385870a21f47f78961205248447c780a1220e442445383290c1e11541218f9f3091183ebd188a7214e44242d78bcb0f921f2c57e8a7f1582105c19a9111139225dc4bd867f183632248679096870b3e3c47388a70f7a2204a18943f0a26516430786170c260e144479522870b3e3c3de88e7287e144ca2c81e72862478430786170c261bbc2d486eb022e0e14969832510aa4b3440294b88c2f229c8f085110a2622042fe861f306218bc313952320520e9490881a917961f2c57e8a7f1582221c5158a291a46328ca138c0f1e7a2db4a5c833b08d6425c74785811eaa106c8a5460f83ce06a47c788e717961f243e58afd14fe2b0445385c10c1e172430b86ef0dd616a4352817d0332243c0e9906b1bb150fe4538c8d2a4650fca3991e0a87f229c3de8f8f28623234a9188810c4a51fc8f0862f0c4e0e12a18c8e70d761af4a2c4385a0523e3c3de9431287e0e14a39cbf728df1dfcbd1543f91ce073c35d9458870b3e3c3de88e7070a209452c4385910248447c787bd28b2070476c943f15320c9c1c284b7220e46342049220a8b3477c009831f10a950c68148f8f0f7a144c28886170c3250c45c0943f23be004c18f88e710a950fe08083a5110e28ac5149427181e3cf47558b6ca86340a41db88871452303c51581011e2e1d145b6942711465742a13d21119462f2c3e58afd14fe2b0445398491da619d4767940b867a60323f4c22b248904564408bf72782186c08b81150fd12fde440887517ee529201fc5110a26220401f5131a2622f2c3ea8c1ca2631f2c3e197d2a14f44c4bd190a70746548a4cdc6b1133544265da87c31761429e8848fef214d48465d387c3174547865cb87c3172544c65a49131072a2d82898cb4927d60e8ca9180a10f5944268848b4907362e2a884d7a322120e6c5c05109af461f0c1cd8b84a20f5f145ab50a7a14e2d241d08b2ea14f5e8c1d0902996521f0c5924f2b91ce4d0c25a84b303da3976192806e838f39740e380189cbb030c0e381789aab189c289861a99bf236cb114cd5835e0772542c3990666490a391c4650a0d028e35680a28a3f07bc4738d1286ab10842f942a58e4648420fac2a510fa2a140fa8d5519d107d68148b6706aa2c6466a8b6928be4f6428f82a50e7a2b945548b4b24fa03641cb8dd31386272c6078a4b127e26041ef90a7213604b466f8d6703ea15fc1338f369aab23945424cd5991a2a1622a8a851aaa5c0c1528709205221f4a7988050e9e4214884823719a9355622a8c79ad0e2dca542d02916ce0d5458c8b6928be115463c8b7716c60e745b9949b150931e61aa8b1920522d9c6aa8b6911ae31e444c963915362db465c9763169531e622a8b7316e2134c63c4d55854a326e43e8ce486ab0a9443e8355169622ce1e28c9a86ab0a9443e83550b9a2dda1aac33306a211545b9902916ce147c5728aa91cba2db48f08f2b16c654141c98c090ee222cc6aa8a4119b22cccb48910727b21c741aa5107879a2d8c1c98333054a21f43188a492936336a795ce5d16da11545b983cb20522d9c28f910716ca4a745b44e5d9fde0a94384833306a240a45b3851f16c654141c988af1aaa290410b8ecd0e6e136472e86311c922da272ec51f16c60a9443e8a6715ca2aa4b9c93ad1665115622a82bb0549115631c81b316ee40a45b3851f054a2c64050862d16962da46e989cb1302397422a83292a0a5e7a72ec2a501422d2c28f8b1920522d9c3168b691ba63b3452089cb130206cc5bb913116c6541472e88b1042e3caa898c62d16d2238415280a1205244c45b3521b8c660aea814d42716c6502c58c921b1696147c5338ae5155250c45bb8e7f1f4a3b248148b68a8630a94a16c87d303550ae46b9046a84f0a9443e8960a83f0f24a07c633227d502e152887d20ba2d8c1528e87166618dc90d8b4b28162ddc46b8e00a817147c5338ae515524eb2a01c63306e208e43989233a5a617ea90fc7351c5608e41188cb688c7118c0eb848ea437487c152451f8a3e2d9c3388a6715ca2aa490d88d711ca2ddca4d8b6324662d2caf080cd220a456c5b58d0f16d14fee7d08088a4670a9428f8b67243f18cc63e82bb19a9486e152851f16ce18cc7004c4d8c6e029a542cb63054a21f45338ae515523bf497d94f3243630044028a85105d147e152851f014219c443e921f18fa0f0c71e86390d9e235c025971916ee4e8433a8b6b21c6227c8e9871112865a5c626521f854a147c0508cd492f3315c4bc8736a3db04140688e9d8bbe3a740964c5b8c7248ca28fcb4b054a21f45338ae51552147c5b4862d19ca2ddc33a8b6b1a5e04046468b6329360e4c90f82be8a3f316c31c851f16c62394898cb4b163203642fe927d02162d2c1cb8b65054a21f47ba8b3308aa011c384962f236d147e62d863916322d942d78b4b07525d6c5bb88d724fa042c28f84091c7247b45b54c799c962daa62dc5af16960a9443e8a6715ca2aa47108b7718b62d8ca4d93fb2e1e09143798c7898b70a944728e00854b316c15282df16d644c48a98b68a263316c43f862d18ca545a62dcb65054a) (q (ReplayFast.packedGroup 6 0x11a433d8c1d08ca0c42234c46903ae4dd241dd717220a03348708dfd220d124641d87cf0fa212448d081d71839368640482ed17be20e46034d1f836237f4a4b8bc085db235c269953b05da419c4049539290a236643e8d1e85db134ca9d8809290a21f446c82ed1f863dd41e59091160650b47ef91630b621aa45308da10ce2478aa16d42d2909552e3548910a2db45b445d413f8c66235c4498699113a55546c790470bf604fc989553b978620245e04cd38796334aa9cce65176954ce0738148aa4316dc1cb83331a0d545e72c8c34aa2b11cc68751cd8c664732949c6331129389e5c18ac516022a0caa08e268a37226446b851a8b9718b42e5887f2526188435e96f8aa1b105c6ed55098486302c0fa5503903e1ecaa72d64f0839467661c943d0cd219b42c78012987305cc61c42538126094c9f65137884e44dc8ce54e190f217c22e8c4450ba20dd281ac4672069532e051891b20d63f8a681c3530472340c2fb837706f313b4b4b435386f20d4c1be53cd81be001cb6d4f159146090c43e85c310f522361a28243114644142e186852e2e4d7c9e68f1501790d4e43b83532d2d113622686a39dea112c351444d8bd2223467980f5089a17e439884ed2749223644694cb0e664b1e38792c6a997223407a84ef2c5601bc4379640911b17a42fa85f909de58ac8e09223118a223408c8b888d471a8c77a8cf30472532c1bd88772f165a5aa65cef504721a8c67985ef0e725b949634ea780da1fd475354b99146101aa5bc71510f552ce3b48b58a9571aa461650419bf62d7c8208b30a92f090c0fa4dfb969a0f3ca4b97ad1bf62d4ca4fc62d227d503e33a8df69bf72c5c6fd940f16a137ee5a6810b10fa17542d795771a1e2d5412181f50e8a5d044c586f312a2182446584f91bf5525e5988b5929271dac5a752d9aaee232a94bc22f0e1e012c08d80911a1244fc39a83cf05a64d2c12a8228a2ff08d41424ce58b8218643168ce51d124a5c36486970d3634b499c8d8322fe17da94bcce51d1223942e0861910fe49748ad9297098a13cc0358e23298234b480398310d4e4d8c6c096352ad94a5e30c915b0b8218b443f92930c421af496c5229814e388c8e245878de24e9c2c351818b8218b48c04a218b8218b443f92930c421af496c96f914413396316887f0daf32846c04619af7204e494b432f866611948858c06860f2284811871128f104e620f862d10fe5ce444797af0e124a9c8118513250e0c1c09c86c925a6187c08b832f2d2504e643f862d112a1c24811841f254e144c76d813901e2039c35e922f065f004c11782592a921d3c71481f4860f21fc31688952e725ebc3849023083e4a9c28992872926223c6728c8d009a48a462b8aa7045e081c105832f0e9e21eca4b8faf188a0c1c45281390dae18640a489c718e252660d08402827318b443f861f02723262a4bc70918ae082c43d822f0d92367c30f8c130e6651c418397d0a92718b443f86b51a5e04e409b8c9922f651a46cf9144a9170b3420154738cf6244aa38c30528e151be59d8bb7062600baa1fc5b71a0d509e444801ea7972d3c3b58b30a6ef079c009413f827e5fba323c64717694a1e6d885aa8c8f2ae453b8af516a6596c06c840b209625dc4bf898f134e32aca1183e10bba177c3208647051e0a4c9bb52118cea33f28f0cba50ec62e328d4c39507422c5a8bcc4c520193fee7fd922c9d9f19d4767514b964603645d0513182662d32499c9331201442647093caa20f07d445191d0815f19d405741bb83764782675c1af19d515ae2b5911e94b311a4bed41bb914e06ec52c9522a0534a1c4574f8f814630721dcc06b0b5215ac0e243858cea0ee20ddcf8f037632ec88441bb870a229c88398492a7606ec16f85c3119a1a9c81497170d0a18cc89591790cc9441e1c2953b1a1d40a64708f8e99f34afc3d64385914e40a4a9183850f8606ec67c91e09eaf19ec7ab50a7ac7e232a814d1e114b306ec52c4d55a5a6408267cc75d17a5183e1998cf91bb506ee45381bb2a46183c0fa8f8f243602849088243220e612419985b10cea3554814839701b2120c4e189cb1d9a249c4c08a41120a36fc39083852a71355645381bb2a46480c7c7460f9f1e229c0dd952308d6183c90190288c1f229c0dd95231f1e028488384172436484443e8c2f18ce44220ddc60f2a720e7ca9d81bb0c02183c5f8953899d70c5424741bb8c1e54ec8a58d27037601c403991308377183ca9d9539073e2fc40dd8a35120e382a4adc8811aa906ee307953b119606ec40b943f179506ee307953917e228a46078d612a76349c1cf873d19d6452c89881bb24860c3419e91e1121e256c3bf82508c1f3e3c30794270f7a239c0f391a9214e0c9c42e85a9110e0e441cc84bb2686441a853c8a7284e183c8d490a7110d46a60f38f8f11ce20140d4914b0f7a229c5158ca319b2302c46488cb23521a9c23894590dda21743388325115e4b4ca3492113092120c355818d226151660f388e7109616a4966460f8c1e50fe3b991e0a84f3e3c3de8454a3532dc43e18b6ca2971f4c3e48bca9e7b1aec8d44ed3a3be34943a84a59aafa582a41ac8551efe20d21c2c385114e4f2452c90291e7a484416f98491da6452c88380d9231a249c4e18482a2973cf416f8ed3114e61249088a5920522f249e48bcb0f96) (ReplayFast.packedGroup 6 0xcd44ec86f30f7a0e64a4bcd33285b318410b8734a067336448085d51a6619d457c9033161a0b7c43e942d01b22b6431c8c652e7204ca134c8891fde09a43e6969ca85b026ca868ad91fde29a457450339a66105c19a90330bae52ba819d42d066a105c33a8cd916161ef46998ca313b250bc069835f042e1c8457e90330e7550be19a89d919b22c2c0398071009e2644a17894512d6057c7c593aaa85f0cd44ec80511a66105c4ab89ab07323aca4d5c721135550b666c8675161601cc038804f132234cc20b8335075e11ac1ad96011ad6034c2eb815f13b2251c4b68f8a9bd30eb420b90a51bd242b4a0bc77f1561369646f8da4a82b0c7c47381ef2f9e12e492d936ea80701b403486a4a7ef5bac39d53eba0ee004a9a6d1d3114645cc821866ca4a32314928933181ea33ca7b0c8991ec10d061a08926a62325641134dbb91461a140b986b91b754b8607385f6a4d7007438c8d40a3430b540d0806ea2c7226c8e981750cda5a148ce4d1f96fa347cab351399fba2c945f68bb0a20f3f74beb86a92ffd1ede3ac87cd0f6e22aa86bd0f317522f0c7cf8bb6a12f2cac5c38d21176d0d2697483489eef3ddc5cf5085aa4e1ec2834cb45165624445db5067a54649aa804c8a1069a21ea7efc22f00dd3f0e27685e49f7317142fa85f101e230349884d0381e6340a7c7c71126993cfe0fa84172f2537f62d48dfc9d8b039c2fa4e6983ce4b326fec697038937de0e480189b970d1433182a918424c9a6d0c8992ec10b461e581ef097212d49d782d100de06845fa4d418f661ee42c885469a3f1aa45bf4c9b9f7220ca006c00d05bd2c0e09981f489ab01b42b784d4820b04240828c02950f176c446c4d91fc120ee0499412905f57c4304456b971e2eec5cf8df7176112463848964862317043148edb0ad617da176d48510fa0bb406a8be30622606c7ef431185da0c445db80d517c6134ca9d86a90b6e43cc085860713ae2634a42887d11ae457c448849107222d14755804716e64cc401e80d92121124643e8e3d1eea6092188c2ed01aa2f8c64d948481ab03547ef82ed21e60c4484880d917b60ccc24882432a7616c40d884830f06435a248d0f3072e0ccc06c88a703ea5734a0b950d08d625ec84b4367a012270a188c0d505da2f6c00f948510fa201418887090e9e09141b3906725d21244121834506925df4b8190852d7a0db486594a5134a0c0420188cd1e2e1a9cc174491a1e60e7497481f50a320cec51e841113fa425a1b3d48510fa0a1a188c2ed21e60c445db810b01aa3f7c83488a727d6521443e8367048654ec45d8f3f1b250d9e5ed86f7003e0a1c56b4311a90a36041e1949e81ab521443e80d512c2419a06ac2ed290a21f440280d5212218cc44a8311176e288c2e096971a0233947f587091ef2487c9178513280639a48a292870bde02247d792e100250c46176848125d243cc08583111a1e54ea188d48510fa18cc44a80d5212244141b3831108c7368478a4311914e1204a42887d0c664414b8b82ed25d222541c88bdb03ea4f842088eab21d627f470489a320d2122c747954f09de0754353941481ab18cc17690f3075210842408bdb102e2c245458acd290a21f439e831104c64ba473f95e1057e47cc5db80d512f6008412885c1065e2574bcb431189020bb4a42887d112a0d4400f83ce85db5214404831105da3f7c7438b430ee220bc83442eda90a21f4231889510120bb45ef85d509220c44231883b06a253ac121953b0cea2d0c1e590672aa600aa41dd48510fa5444848482f86223fbc833880905da2f7c5828a871592521443e88050e1257fc3a79091048a554c8f9449186220f34a42913f08c718e4188c80905da2f7ca42883b1fbe12441888b4318fa18b4b8c906921c6350433a953a8623521443e880909220a1c8338b03076620ec7ef82ed17be2c145438ac9101a203caa9846313fa0c444d08cd91bc648f4a9a882f22723072417c6ad020e2f0475594968623521443e880909220a1c833880f101a2b245438b0505da2f7c581883b1fbe554c23189fd048e3b341d98dcb062207d4121953b1d9e2e5a231c3b30626268c41784631801124641d8fdf10122c0c1768bdf101a203ca42887d2122223433a8bc1048607d4b26849120ce239467894ea89230cd406c83a9209637f469989a10921223641d8fdf1606424406c880905da2f7c5828a8715922234a4288e51c02202458190911d8a0eb4131883b1fbe03641768bdf290a20143168d1f176a2b6ca178dd31fd6270c27c8a4b1d753b1641d8fdf1606036440482ed17be52147628ec31306419a762c80916860bb45ef8b05150e2b241e4888dabc2419a41dc80916060bb45ef8b05150e2b24a42887d12c218cc8338895072220ec44690912b46291c48384652bc23b140929374911b2024a42887d0c6622541e18b430efa457a41dd48510fa202431988950722258483385d516060bb45ef880d101e20ec1e1955316860c4c7e189a119b254d4353888d220e3e3c89cc4232271441e0be8425115a4fdc3de87091c553e3e5828a871f1e2782446c7cf0cf222b45e0888d1dd93f0e18884892342118c60e8eed0cf20d145e08f15220a36863898715011120ee338948510fa20243198895072225848338b0305da2f7c406880f212210846d08a47120e124441d953b0cf2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec62d979698c3336458585d50f96105c70488af0ce2156c5718d33066a3214630835b1ea227840669797202a17d44ab863518b6001454e8de9044d316e2ad8ae31322105c19a8c5b1b7a276262dc7050f96316a7eacba30cea2ef27acc6f517613b163178c1298072b445478c029c1f280c4c88ad1151e2f145eb901502b2056c7ed81890f92204a573c85310aa1d3c3a685a705f22b9a62dc991202a1e2c62d4dbd8c8a40940fb93aa98b73f6c1f34a8985864d9c4d549f384ba4852134cd3319b2105c19a82690c66316c1ad80cd13e621ac8a449f384d22a2447286331c0227cc1a88cf12a31316e54488e504d218cc1c88896951327cc134863300ba34cc66c841706a22e1c58588af1e921f343de8671170a2e04892870b285a0e4409988950e6a21acac9822d1d8927ce134863300ba34cc20b833511c227cc5448b81112e0e44630835b042e03346dc4a8984d2486c02e89f3170634cc20b83350dea27645448b35072a2b2a544c8e10c660d444448e892b262df41ad85b7019a45ec5bf49f384d2486c3198ae3132234cc20b8335257e3fbc4f38c6106b6085c066917b13e62b2c6dc8bbd18b62b04783846b151258026dcc63318ca21a44358c0518b1316e1639015179215d45e94a899a6618cc95f8fef13ce0d6c05681810432033410b8c8519b229d4479854f0cf225ac45887bd0f9234d417588d30c96276437987350c6645ec7f78fdd230228824f9cd33082e0cd44f3835b18c23214571899119b22c545508b41167a3c1c23580cf058e580415a81f71fb623ac33c895311621f4c11349e786a246a41cb8b14930711ac86846c580f6057a168c397279909a613482d105be21f41a888e50d8a260c5d18f750e12323428749838d8a09a46998cd906a21c6ca538ba91fde0ca458f8a89075a2ce2362c26905a20b7c6998983082e0cd41c883c9079631841ad8a89042e03646dc8b2484d30b4416f805d1a6633646518417066a0d445bd86c5294e2e1c47089e7112e0e441ad8acb01b22cd41348b1a93cf18b431c8b7916fa41ec58d46c596f60b7c6998cd9082e0cd41ec8b810e121b145c38b0b1e921ef45c289019fc24f1439a46c591c2416490183911b7a2c6a168c05d19b2229c168910d12010b461688d33082e1b1462d89f307220f2463082171512279c6dcc7091b1a315c00e958a9513105c19a835b18c20d44565902b2ae927ce4c182d093cf33642f98ba28d8b23946998fef082e0cd48a5835b07224162168c05d1a660b445d08b7f1fde543459142d185a20174699833506a20f643628b7b17462e944f38fef191a2c7c7878397143a31845d382170ae9279ea2d90f510fe27ca362ccd9082e17ca168ccd9082e229c1688a83174a2b145df8a7d1eb222c43e187d30faa2b8c4c88d33082e0cd47ea91970df21c847ed829721464aaa168c05d066a1d6437a89d91e1e371c1688bc30ebe36e431692be85a333642d88ba91202238c2d88f0f132234cc20b88a7066a0d441ec86450c5a0f8c95f845b2aea44541688eb3075a2c7a02ec99119b20cd460384611b7e1ef4b008d6b051a383c02e871b0376279c54486c5174a0b7c37a931b17411b16230899119b2301c02e871b0376445c44f83350b861b1483c4f33912a17d41c88f32a22f0cd466c8dbf180e1ef44c884612c020a34707805d0e3606ec3388d33082e445c434886b10ce1ecc3dc882123e217e4066839306b5445e7078c9391c2324a544c87d0e22207c81c87b520261574470885293cf12046998cd9082e0cd42ea904b0be6279c16f889f0e22540a4f3cd3319b2105c4538a891112451a02ece0f106e33646df899108c235ac0c28c070ab61ef419a90d115c634cc4538393190a318448b8217141a1f5c3c081bb1f4e01742ea82df229e29f202eccd9180e383c41b8335132211848688dbf0ab62b8c6b581851a660e4c6428917141a1f5cb00878b00ba279c819ccd91b7e26442308d6b030a301c2ad833513b219143404e0f99b236fc4c884611ad60614603855b2c020cd48688ae31a66105c7078025015a245c489890f12b225bc49789412066525c60491171d660ea406f92110bae057c03d8f8b13b1445e0fb9117044d525e5d4904b21e5445e6df818506a20f6413194ed2a7e34d403d880f02be1904467503399b2301c6df855b132211846b58185066a434457184171a6658047078025122624bc48b8959121e02b406686710baa3b6c06f83a918c207dc03c822713561f3456695b3176d383e1ad835f074e0ea401381f721e6245c604931095c72b8c574903315e2445c586809b19b211846df86711c1e03345344e0f9db62bd4687910515f12b8e8198af1222e2c3404c809b29d6238ca4b8e8915c62bd456c810b1c1e53faa75d4eb019a2c248198af1222e2c346998cd9082e2c2c4578f490f7a1f343388b0515fa1c2ca168395072e2b7456c8637288621ac2fa54eba22e2c346998417066a0d6ca4bcfef072e2b6298dc64513b1445e029804f00e601d40288071222e5f4c6998cd916160e643938c60a22f336420b9117115e19c458587bd20662bc457c85c3292e0ec456c863527c65b1498d917aa92f2bb466c8b0b0f7a01d4039807100a6013c02894970e1252be3b3901ca22f53ac2db8af520662bc46998cd9082e0cd4a5780cd222e456aa75ccd91616) (ReplayFast.packedGroup 6 0x141cc8f5080ef02c466c8b0b0586105c457855b15c6009c48b896f1226255c47d894713220cd41138e09052e02dc0af807b036a41e2002c0b1004e33645858417115e156c1618ae311f6251c4878357043e264419a835111ce07bc1d78a89000a27647e78d1308b658046b581f7016e19144f0815f00ee40b21abccd9082e02c41688d33066a0d44566807912b20ec4614800506ae52c21d8c2d106a233645858417115e156c05882c3004e2b8c699833513c2063ca58421f8162009c168826915c634cc66c8417066a087c5f08acd165601e458588af12b20ec49108f530586156c4f0421f890209a44988b2d0d8a09a420b8cd90162085c1118bcf1a660cd488883ad06b603345cd8047214a3d4c10c802705a22b8c4c88f07043e260c5e2867911621ef43e489aa93072eac5689249177253fc085898b1a62254409784fb035623ac985421f9756088c5e7821f15a2009c10b8cd914ea260c5e289e1249222c45dc95712481260e163901517ae142c5ee46c584d224c45968397126209a45968d33082e0cd41ad80d9214a3d4c56886c50162009c571899119b23c1c235960103ee0ad44c188b1138a244c4f0895711e6191411386f913b1271666c8417066a2b8c13480b10d8a24c46998b2d1ea642941ad80d917562644783846b2c0207dc15a8983116219c40668b47064e085c1a883d90a9e19e45e289c5128a25ac0af81a900f634ec0098d3527b62f5c12b9586938b170c568802712ae23cc11384bd0e36485a4c1cb47064e2b4447382170f7a49e40258285218206a44c187d30f922f3c4d5d08717b9260e01388fb12262a244a388f313b216f40af49319a66336420b88af075e0e641f3cf51000b0cd457180b1004e336420b88af1616156c54489d90b5a0b0c48b896f132234cc1ad85d713c225643228005156a318414b43af8162336458582c3082e22bc2ad802705a22b8c4c88d33066a5a9c23583af1ad60d6c7a892411262175c1f349598162336458582c3082e22bc2ad802715c636f4a3946c58b4e024447380b1042e09a466c841707b2256458588af0f7a19c47bf8853064a20842cb85910b2a06ec97686c50e7601bc2758f911306199cbc385c9138a030c31249838162336458582c3082e22bc2ad802715c634cc4538335228e0ec49108dcf08d63d4c57d89e092b302c410b82691a66105c19a8b2d12b22eac06c911106b62d1c1c88327284925661348b2d0b4e024447380b1042e2b8c4c88d3319b2105c19a8f0708d60e5c0a9960103ee0ad44ac86c5179e2b2c5a383271402217442d87bd1042477c4588bdd0ce2199c7074959965a239c35386b70d763e145e28bb9064e16dc4888b468d8b169c47386c51efe1cec19284ef25a64bb403746c58fde1fec96992ec857307bc15c97ce87cf19144f042b98b4e3dfc42d8f8524b63baa058cae305a2336420b88af1616156c699833506be0094362871b031e0ae492080b113220f9a498ccd91616264419a83e793b211ac3c596008573336419a8991130502c66998335082e0d7c66c88af031e2c2c7598ae31322175c0588931057243441f381b50c8a057c4a2892f135524c605885d7031e156c01288fb126226aa362cd33066a105c1af8cd9115e063c0128eb30d8a175c058895913570e5c06f496792121d0a4acccd9082e22bc585855b15c6264419a892d1262250447d82b921a20f9c237864502bd1b166998335082e0d7c66c88af031e2c2c2ad80251d6609a457189d90d8a0ec40678ad1179e47f4b2446c5866a336458581bb0f0234cc20b835f1d6609a41a886c528fa2f3a362ccd9082e22bc0c78b0b0ab600945718991066a46648cb88fb122e251c498896f279a0a5c33a86c485a309a457189911a66336420b8335161622bc7a4923f0ab6259c2ea82d10c7a19ec4ac8eb306be00940668c1b11f6245c498896f279a0ec45688c85177234548678d0e92b30b444c88cd9082e20dc7a4923f115e2c2c2ad8ae30cf6009c48b896f205619144ac833513b201e44d542d192ce175466c8417115e2c2c2ad923f15c634cc168907b004e37a41d794d49bd30b4483d8cd916161f3420b88af247e3d244c8914885a30f641a888a719b209a441b8b0b0f7a1f3420b88af12ce17542ad923f1e922b8c4c88d33066a2a3c9c08bcf0e161cd410b8eb306be063c47d8917126225bc168496799b22b8c1349181151e20dc5d5913b12ce25046148de9082e22bc58589911a660cd403c91171f160d7a8c0cde919b220dc58587cd247e105c7a488af132241ec03c9149a22e06149d5902b03ee00c44b55117804e336458587cd082e22bc2ad923f1e922b8c4c8833511f6245c544894712b225bc4ec8227205602dc0fb94cc8d8b33646148417115e2c2c4c883350bae034c4ec815f036a1b1283dccd9082e22bc585855b247e3d2457189911a660cd4759835f076200940c788fb122e251c498896f279a3e2e2eb80d313b21b14236846f1f165c42362d6011ad61b147c54de999b2105c1348837115e2c2c2ad923f1e922b8c4c88d33066a18f42f9867b23f629cc55a88fb122e244c498896f00f236f4759835f07624f326deccd9082e22bc33d8b0b0ab62b8c4c883351b7a37a283ccd352c0140ae20b833507c64eac1748d349bd32a244ec4c858ce2456c8fd4c5b95c6336420b8b0b115e)) (q (ReplayFast.packedGroup 6 0x7b44438f6f145210246079647096e2b8422d93c299a328ac66c8eb111592c0647388e315ba0c9c2ec92791efe217440290c128b2302c5724ae38fd632b470b4a1f996e287c44349ab8bb209144d584652bce268a50fc8e315ba17641228cb70132026c5148a33181e34c47c88ae9064e239c6a78fff15ca36cc98b8ae1241a5efc56c49e590ea5294103873493630c9c54a87eb1a9e21bc65693710e691b2eaeb8d548bb31b2c56c8d1115da17643b98afd271620143bc8b091602232a365cd1115da176465b88e315ba026404d809f0d962bc450f88868d972bb45718d1113ca2bd42ec8cb70132026c04f93070c4e344c5188a33136234c4098812f019a04043108cd10c3e13e428986bd08d614940098ae509b21b2c2fd4d1391c62b746e78ae10ee6017c2488afc95c7279457a8aed15d22b8c56c8f8b260e189c7c88dcf15c21de46808d1316113e4651a890713553e2e5768ae915c62b6468885d9196e238c56e80990136027c578954d143f1dcc5188a3315fa26c46988a1f026213e406c852527262b82571caed196e221c51a89072c5a2c045714f498b4e004a6dec00519b530e634b8eb49603116c4718add0a3e1194574403390ea00ca4f2caed00ea01cc0388053009e01446de8aed0bb232dc4718add110e28cc69889e515b21d9c3bc8b0116124e2c40288cb1992116c61c4e938c6a4ca2707c6a30bf213bc27691c1274926ae65b89aa9bd34b1c2fc4dc1a58e1cda2ecc5d91a232bb4038807300a201d40278053295d17662ec8ae515da34445148de89a23220457a8e9308d6343c04d809d196e268c2478ae910ce238c56e8c0f22ae3aac0868de914561dcc57e9209152a2b84a178b108bb31764576845b1a222ba423a8477002622146e08af51106343c57c87791612477c473849e9b8301d4039807100a6013c0288dc08bb317647074e939a4637a2707caed196e238c56e8d1115d2221c5198d311c1e2b6428f8ae29c1f01d4039807100a6013c02889e515ea370644094ae9a2332dc6e0962c8bb317646988d108bb31764688ca331bd132ce0b4806e9873147c57449e5996e026404d89e48bb311945748cb700ea01cc0388053009e01447078b11110e28ac66c8d330bb2102421788ad15c21ef41998359042e5e1c39397d28bb311945748e0f1622219c436840107fe32cc4738b090bb24dfc0cc8e928bb3238c56e8e0f16221db457e8db310ce21b4200886b1e920f1c0f784b12d720c6c7a88af118e2344457c85d9187201bc00986b72d5534463b68afd196e221c5158cd9195621a433a85b11b26176c3de8d109ea321ac31a93531e1303c49174cb390ce21b4200846515d2238c56e8f091ea22c243b68afd1b663d241e38cb29e932b8465b809901362b64870812f1e9204c27a8ccb711c62b7404c809b064e147c2598ad9077604bc0988ae121c23d2608580d915ea456c5784f0990ce21b420083ff08ca2ba47078b1111c62b749bf81991d262c2419392189d2719c465b888714563364434876d1d1a2bf458282a11fea01ba707c86710da237c21a981326fe2302704c77315d937a665b88869b7b1dccbe94d3b941a4322689c8e315ba1dcc3b38afd16021fec2484cb791c62b741cc83a5073e2b8456c8ae903de2c4c19388e70a3e0ebc22d93430b523184642cccf0dd931862b78c5b9d26232a589caed15c71de45844a0d962608ac07649c588425bb2471c07100e6014403a804f00a6238c80e876b15d9256628885ca91c70144029807100e601d4027895915da28344e28b0d10fa1c240d98ef916222b844718ae32406486c6338ae915b22bc457a84212112268cb7648e39df22b841c883a720b2238c5744ae38132026c7f7921b15b22bc406c81311272328c571848315ca2bee1218af880ab0154b764acb888a563a506c77d16112796085812e938b1dfc57649ab88ca58b24c1c87d19d12566be9877715d924c63ec90fb0e22207c3d98f090f6a219c2af92bd20711d1e1658ef28e4318cc2fb44cf90f6529426785150b1a2aac3a346c5a2f24b5a322cabd1f2e2ae21f3c6af0d562eba1dac1710d7219a21d8c1e70dc254b49f243af877a5f3a1abc7170a8a07fca3d946885a30c84037429791ae22420c2c7330e6a13bc1168235196e01ba058c22d046a42a203bc5450699001e3fd87ef29b5000e0138917141a243c10c902d01a627640018a74800b001c0c28cd9082e00144578d3306a20ed41d783e6800f336420b8269000a22bc6998263000e50147a8400799b200145858417115e156c05882c3004e2b8c4c8833511f62a244a389d9052e11bc2308aad12b201dc0039264852f336420b88af01622644b008d6b03ee191403b418599b209a40028b0b082e22bc2ad80b10586009c1688ae313220cd45688b8908c258046b581f7030a245c47d890f141a279414b89d9205a40ca14bc2c30e421e2c3eb421f8c6a18bcabd400584d20b440028ad1043e02c40138ae31322336420b8b0b115e0b0c2ad829708d658040fb8357044649043c580b1004e33645858417115e156c1618ae3121e0cd462d89d9205a27821abccd91616105c457855b01620b0c0138ae3122609a45688335151236f403b89d8852f09a41688be1132234cc20b88a7066a0d441ec817d030a3d441f1839111ce07bc22d94d6800b34cc66c8417115e) (ReplayFast.packedGroup 6 0x2a9477c91f7159a1df455040358b5e00d401b80d9025a24dc52591588c8b08fc55c8ab50b5e00ec5628035006e138c74e80d9154a0f6e050876f159908fe11f8ac11562191447186c5153a00ec56283db10fa00e401a80371c7a2a947449593143e2ad2471c03b158a0f6c7ba8aa1047e2ac43bb8ac08d8b0f6c558823f158218c4b9486458eee2a821edc23f1582238446b88e50c5a2b3456a8aad0f9a0d543b88aa086ab00ec562803718fa3adc552423f847e23b456a423f847e2af41ed839100762b1443e8645154a3eb44c28cd91a6618b4447835511ca2ab21aacdbf06aa021433890b5156919161ed83c3154200ec5628ef9159a1df4558423f87b600ec562870910fa19141df83c3047e356c78a94f28c8b00ec562870911da2b541ed8391154a3eb44c2826903ea3c54121834d06961914362423f90fa201451185c91df208fc17643db8076527c562403b80762ae41ed88e31d122ad443f8039006a00dc448888f15620e44318876b153a2a8471e8aa5143f0cccbd349cd8ee62ac24e2c7370e7621dc387870d0ff6593c1bd413d846e0eec193926d05160a0c4d991752e46012c09e8d7093670eec11b8327051649b42218c590e1a4e6c072804a91c7238c1ed49ab88ca0c3249dcacd0ef22ac2471c8e3121b238456648e391c61d6456048e391c62a8447087651599238e01d8ab90e7a238c9ff8aa491c700ec55c88ed15aa1cf43228ab505be2af433a88e3191a2ab2471c8ed15aa00dc764464591da2b5443f80370c523c6c2e092c507223eb455683331d92261421086711a663cca1c1cfad154900ee1ed83830bfa191401d803907062af42db80370d5218344e989ff1a562b2439e880510162b342478ac10eba2ac2247c8e10e16010c87d857510a654bc2d388a123e21ec21c1c38307b72b443b38ab087071cf41c183db1599003616f863311ae00321edc76315610e0e16f9105019a1a142e181b322122b541c8838329f63fbc5528aad1f5a3384042438385be44241c89105019a00e401a803700762a748db812d10c6273449b436790ea1c3c38692e0865f0cf4b3842898c9e0f6c4664129809e292c82b810d214223347a3838322f9049e15482a102de059429d806e813f023c9dd409d813e02743ed889911ba22fc40f87db0e2222643d888dd188632b204fc8dd03663ae45e7409d83662e6c0d9875d17ad026e84e810d06cd02665e181b3178901d6232865f2c7a2e02039d2bd15a501c6388874d2d86483c569405d85120a2c12a92f880ab47fc8868c091fa9014e74c824329e5014639b84c518ad012633e8fd28047013c011890d0091013e576812715f20154586805d05be5c5c26c9105019a24ec04e8af500e201cc0288075009e014c80e80990136027c2818525136624fc0858128824f24ec091832f162201c4039805100ea013c029805d203a027457a8055161a238c56e86a9024e18cc5788aed009619d42818c2b14a62bf406c97b115c1049e1978b11013a2bd4038807300a201d4027805300ba4074247867515e2049c69e8b08824f015458688e3024e2b72247c055161a238c56e89ab15e2123c5848127a57e23848848ae9111e0f0c4358126935724ec04e8af500aa2c345308d0f15c2119475e8ae89277017402a8b0d11c62b7456c89ab05be2be4444893a935726ac02a8b0d138a123c4708b08824f049c57049c580aa2c3431b88e32e522b724d5c055161a18dc4718add079a225c02a8b0d11ca017402a8b0d11c62b7457c90ff15c2170c31b8ae9024f0cbc588842101360e4c2328127287640a2093c32f162210841c996ed024e021249dcb09091f027457a807100e6014403a804f00a6017469e901c865f015458681b3161201c4039805100ea013c029805d203a1d8c576409d80aa2c3404e88ed162102764718add00aa2c3419783c315c20ccc1e68ad9072202745748421138a268c4d0897b19b20d6c82580cd15e22a0476d432f80aa5c0c586409d80aa2c3443f88e321ea2b7202ec055161a238c56e805d15c20284584887d194201d4039807100a6013c02886392e322bb43b797d280bb0154586887d00ba2ba44b0805d15d20cbc57a809d162201545868af112762be41218ae5082e11ac617848e92770cbc57a805d15d202745888055161a19d4530848f9fde2b6202ec32f15ea02745888055161a238c56e809b08ca0e4c9ba893b1342042c02e8ad915ca343c7438afa865f027458888e315ba0154586887d0c5a32845708333091e2bc4743921b12c21704ac98b0915d20cbc4e298270f820c1c582448f80aa2c344718add0c5a21f46508ae1013a2c4404d85d5091e19d457c8d2f04860404646949b15d224ee1c98d28891f015458688e315ba21f43168ca115c202745888c8d2f662ba47618ad8813b0154586887d052e238c56e8055161a027404c809b07220f0c1e683c915c22b6457484650666123c4d1893b13fa371457a91872f7e2bc202ac05100a601c40398075009e015470497d28bb3239c25b885b03ce3d2202acb13196e238c56e809d143e2bc42ec8ae913561ef43f587ed0ff62c4402a802f08422b94570823701ea511a4d5c5d915d2238c56e807500e601c4029804f00a226ac570896509221c2c80e8deb1839176650f8af111c62b7447383271a9e2b8c58885d9048a32dc58087bd0ff6))) (q (q (ReplayFast.packedGroup 6 0x39fe01a804f2995062601a804f0311389e0278035261d387e02780352771305e01a804f182d387601a804f23e5386e02780351ef5382601a804f267537fe01a804f26f51036027840c9bcb013c01a903094eb013c01a8a74840700d402782029b8b00d40278ece8a0f013c01a8506933b013c01a899c9ae300d402791da9a8300d402795e09a5300d402791189a3b00d402792349a27013cc154d11809e00d473f4ce1809e00d4b8d417f806a013c0bf4cb7806a013cb634c3b809e5e5a615c04f277d306e01a8e1e982700d4027976a981300d47eb4c01809e5dc25f4c035009e5d0a59fc035009e386a589c0351da92c4602780352e1d2c3601a804f1dd109ae01a804f04d52c2601a804f1c392c1601a939e8d07013c341442b809e10aa492c04f006a2492527c035009e293a509c04f006a284a580c035009e3f6a15fc04f006a0afa57ec035009e41aa57dc035009e40f24f6c04f006a27b20aac04f006a055257cc04f26052bd601a804f251126b601a804f13592bc601a902495db00d492344e5806a013c2724ae9806a013c86a4ae5809e4652570c03521152b7601a902c95b3013c01a90ac95ab013c01a8d1c95a300d402790ce93c3013c4f04577806a013c2bb48f9806a23e2005c035001523d601a88f491df00d44774acd809e00d480148f3806a23ca475c03511d526d601a804f180115fe01a804f0afd246e0278035123523f601a804f11f9245601a804f1229020601a804f010123ee02788fa922f013c48b4913809e244a487c04f183520ce027890e876b00d402789b4842b013c61d414590fe21f40a2886710da21ac4348ac1220a5c5c31983b523a24f840b988330a3a0b6416b82cd07fe2b348929599017a4ed410a4acdae2e446c12f954702ea45ccac686a708ea557a419c87f10fa0514433971715820ed48e88633220a21acacc8833225655943324833832a21ac892922f2b0602f21dac87f10fa0514b8b8ac110d621a41da8acd106644ac7424833959a0ed443e887f158221ac9e381450c665c5c006886710da15b440182d915a220cc3d083052c524d1a568c3b510fa0034566887f028a5c5c433886927292b361da887d10fe2b0443593c7028a5c5c882886710da21a40bb84ef030a421c90f8aa723421ecc4198f352a3207d21dac87f10fa05143199717158221a45668177224a13bc2ba8185243e2a9c1da4acd90fe21f40a28633159a222488483c3157d2b3643f887d028a18ccb8b8acd2d0627048944acd90fe21f40a29717158221ac319886710d22afc8958d0129ce54b47d844d59d1e07d2243c8690e6613bc27683b50e6a2384319887f10fa21b4435848715924b4c91785f52326066c26a4ac990fa219c43682d5059e49ec1ff847510690ed643f887d10ce21ac4348d410f662b04a9683b52b0647924e0c87d138254b2562c7fb1c552af6a4187330fda4d0a529c50314a51bbe5ec876b17391356bf686c30dd5067e4709775138221fc0cf97ed0d861bba0cfc8690dc2067c26a975700dd1bbe47097751382225c0d988692fda1bbc009884305fe1ccc39a8abd28063aa46cf4abd842e19c4558887f10ce21b496982d524f607d45528b490ed62f62552c391215652f24e0c6391fde238443f81b3100a07944e08aa50dd62af4560c68502892af643f8ab9900a3a6255ac04f006a29dc5a98b3b16fa4eb45dd4ab1809e00d45a78b9d14de2cdc9d68b78955b013c01a8b57231a29fc5c08b3f1bca2f42554cb591682389c5ec4aa5910618e40268fef03ca219c43686a703a2073c0e5814922ba54724e0c8e113812a86217920a953b23342328b349503542c80d8b3e943f2284827856124d527362db97e893574b4c5f4921687730ee42f8493ba5a6456a1dcc3b909e524de8798b45178624362db954a91c70cec5ba48b78f76163c9e744dd910222dc26e46c5885e37fa0f1c1e3022e052a322c1c70c411746b49814a865707446094017888a1744195823f10e6005a2e6cbc30cea2ea21edcc9f24850e0e1f083e90306431211fc4bb05a60caa0b1c1d10d8500ee3de85270f6900e645d837f1a1d00de9b98163034d00d601a8ad1047e2ab401d8a9d076e221c5148c0f007200dc4d5423f87060f6c11f8a2887b700d4568803b1c5e2a721c1c03515a227345604355864e4e4201dc03b006a2b4401c80371452303c1aa89ab15590d565148ab106aa2b0411fcc0f047d0d5601a877315a108fe01b8039253e2aa411f8aa106aa36cc1c1403b806a2b4449d823f154200d45688ab1110e1dcc560803b073e2ab201dc03b158a1c2401a8ad107322a9411b936a86ab08fc550803515a200e401b929f07322aa46d98aa4847f00d4a0b8ad0806b2ac401a8633047e00ec562887d0ede1df44b0981b15822a845568ad50e1206143de8354847f00d401d8ac524362b3201ac035153a08fc56087770ede2a844448acc847f00d454e823f1fde2ab211fc035153a08fc01d8ac51ff2243401d8ac5006a2a741ed8aa510fa00e431c85cd2e722b548c88aa087b700ec56280352bfe2a7201ac03b158a048c025803507220f6c82c88e111ca2ab41d983a9154247dc55243db806a2b041ed839715490f6e01d83db158900d63228aad156a08fc55c803b158a21f401a828715491916091804b047e2ae455a803b158a12043228ac1006a) (ReplayFast.packedGroup 6 0x38443ae80cd09062ef246ac3bf11ca0c9c65f828b040e5c8c130965306063d1232cc17b0252051443f8f0f10fa21b44348ba5173e3ddc5c68503090e5df43a48ba303ea1bd4a61448790fa05ecadd41f987260afc4fe8b0c82c723ac419412990fe051443e8beb02c621fc0a2817b1e1e21f424381f904961dac5c78b7917222c7423286a90252396466041f990fe05140fc4487890e196477781451cca2ef43ae8b908cb3121c0b1887f028a05ec787886d10d25df432c8d1f16fe2c6c5bd8b4d139e1aa45308333143a3914338910d170a102488e465990d221b4bbe848702c605ec0a2887f08ca19647fb88971be2185e2328e6f0c2d225e5398b1f1a222d4232cc86910da5df4243816310fe05140bd8f0f10fa219c0d988d717fa599420494290c8f1194bfa8c2f1be1121e0b1887f028a05ec787886710da21a45d78b9f16422df45c784650eba2ec4bbe8b5301b23ba45fe86590c8e07d20b1c1631112007c44b814510fe121c4448c95003d225e43f814510fa2faa0b1c63910fa058c1e297af11c2225a306c91b1065058e43e81632f5d121e23295911a7a2df20b1c87d02c61eb20cfcbbb0cbe4c020b1c8e10366013431c817b028a21fc43e8869112e0e440cf8c5718b215d439a84bd0f7a058ca4d84872e89058e0f581b30c7205ec0a2887f10ce21b4306814903464cb442693d102c5183600e887f10ce21b4bf9808f1eba4eda243d4bd066607d4a828269130a349c6ce88cd298a50840128c012fad067e31c88e1112e0e440a281b302f621fc43e886710da2a9c0cf87bd0fda121c8d080cd18e2101493e97452a0a3674a5e419f91c205ec4348733033e0b3c96e4487954e085c31c88e1112e06cc026814510fe21f4433886d0ff61fbc0f5823b029204840e793b70dd607d43388aa52e89067e4708d4f154e05ec434873310aa13c440289c1003a08ec56494f282f7051443e886b10d218cc74e88e102f6183424388d51112001c7a887330e6a560c27682cf01ce21540cf85f491ab121c49f860d1d3a05ec884839111c206cc319814510fe21f4433886d10d621a40259775030a010c3fd869b0bea02c40d0819b0de221342d388510d4e1b0c1428f69048a07d4a4d984d283a26144c5826912a2354a243c93f0c1a3a74319814510fe21f47f792bf158a33e4125848716a62c5c5a788d50a0659a2243c87f028a183449f8e9d1fde18cc95f81b32dde2b1467c9109072221f41998c33130a09a40fa848715522e3c5c88c3f308533e659d90ed16622c5459b83631cb2595a562c87d10fe0514306893f1d3a3fbc31992bf08d607d42438cf9158a2aa45c78b9711aa1bf44324d5396a62d545468b4e99f30ccc9e54ac58c663a7495f893f0c1a4f2c4c686331d3a4afc7f7893f22120e4443f8ac5171e2c7459b810b30392b163198e9d257e11ac0fa84871fde24fc0a2887f10fa2aa65548ab18ed62cea554c8d50ed6140c58a8b4302161bf4aea44878c1a3a740bd814510fa123c78c8575154e121a49fc60d1d3a05ec8848391028a18cc43f887d10ce21b45d98bbf2fae2e542db941b2aba3fbc95f8b271682042c02388bb22da24444eb81d503ea24fc4c68c39262e04b461a80cd08b638c46dc460d82f63a74319886b10d2340456242e19b4622ea0bdce9d02f60b841e1910883f32cd43068b3a82f73a740d9887f10fa05ec33881f911123fbc5568ab515622aa40a2876b166a18368768d6083f305ec34d869725a63a740d9814511c218cc43f887d10d607e45418bd917662f245df97d728362d645938d110b6e042c1cb8b83257e0c945a08223172a011c45d891122da42bc4e781f503aa03344ec92cd0bee4f24a96912883f33a74319887d19f218cc74e817b0ce207e40d9887d0c1a1bd4b688a7f17a22e046888b248c1b564c0bd92d30ce23a740a2887f10fa219c436860d1e362d3458d86a90b6e0ccc683892908b6526c4ee8e75234d18360d984650c1a185e6878b548c1b11943068d0f308d18362328ec91d8507e60d9887f17622eec5a98b21072e07e45be84651dd23b242108125205107e643f860c82f73a740a2863310fe21f443585f5019a05ec0fc8bb317622df4306d2bf0ebe2cea0fcc87d1d3a185c43e887f028a3a74319886b0bea03340bd8f1b0b6e43840fc8b83169a2e04ac98b1b06661bd40858f3510c907e643586330bea438443e887f028a3a742f880cd02f63c6c47081f9257e18345ac8b570ebe2cc2306c5b710fa279c3068b2702163cd44eb88ba8c1b279c199860d02162c5459282230dea354a306c3331e6a275c432860d0dea5d4a79ac33310ce21b44c0898d06b60e24755840908b610040fa4f1b9d3a18cc0a2887d177a2efc5bf92bf0ebe2cf20fcc6a70d521bac3738b7f03de07b42d481f882f706cc7748d6102f61aa453d8d4116a93ba653b8bbb1a822d4a761cbd917a22f1c5b086f50b6e0ccc8d78dee9d3b051443f887d1d3a3b0c76ac32f2be93b3e43592d3144a01ba761ce9d028a21fc43e88691d5206140218ebd85da3a62758d5411a1e2efa74ece9d07923aa643e97ae9d3b18cc960432fa20e46d2094c10b07420e3201ac035065d013e01a8128800700d402780029807013c6014a89809e2a22742c04f24811c8e01a804f0e4502be01a804f015d041601a804f0209381e01a804f1c0d)) (q (ReplayFast.packedGroup 6 0x4e2a1e5c3cb167a02644708bc30efa2e42318caa725190f2e24086311b4e0f2c5aa83c3046e27040258d7f01424c126bfc237078647dc98249c180160f2c5aa863919410f2e00597650c620f2c5e38a7b22963502318c00b2886012c1e58bc70c6235fc5aa463196460e742409591001629ec1a883331a222ebc2688629221637fa1e5c8d701330f2c04c8bbf1fa602645df863107962dfc0058bc7112238045aa83c313822cf2700cb2314f634446a08baf1d12452a04cc63116460f2c5bf90591c0223645d7863317222e8404c8bc70c2e02841e18bc30efa2cf204cc3cb16fe119444280991d723ec2318cfd50c622efa7eac00b2c122cf41e58b7f08ca29ec1258fd3178e38744df8b549fa72dfc4428d6501313f3e71a81f48c6338043188ff8879722147e783cb177d3f3e5e28b91001633c43b58b3c9307143484243cb978a002c678905913060e441e58b5506662c8c3848b3d001625846468b912296611c9168047048a46da7d8cf431781044e0f2811302913eb638498170e693e461d08c329f1701ac2778ea71c4617e27bdccad2ed13da69d18e169eb31fc44624e2785220a3c7134f49a0b6401a79ac59325b53c6ea2a825504ae45ac00992a31a593c660e892909ddf608c80343c58c6e0f146814e039c0614c2229c45310653b26005942a9d8717048904ea9802a421a74ec70b24a539d61a394b69c8b4b4c2fc4e3b87824e32718c0890be9340e0798d0326a203b2708c093011e4a62506c8791419023622280671906231443986a10119380e4db89b49be303cc1e0823706a536e6080838e9b4721ac66280ec958b13bc5624c938016324a6cec61f26b6360a6bfcca72f61266638589989aa72cc45a7877d16b9347e0058c649a270b4c8bf4cc584aa56da65fc0692c2a0b3c62c4ca7846e31f41e18c5f0bda0d4a61fc0f5258e5b8c0374c09ac061882600c3730e712fd607881a697d7073c6664b0d8e321ee257dcb4f16162d92565c175269912ae17684aa95931c3438780e4958b1fb439d4abda4de50f2558d59b15012a960c889e094fb370c47a493f97ba0e645ad413b827604dc2fb48f5837622aa13cc14b029209e41e844ab89562f7246ac5c3114613b42f291d090ff0e64662487d91c6249a3dbc87310e2419a3a0c7cb0f9220ca32acfcf2dd22d1a2a8c5130a22195404485510462363232ac5130a22219c4378655188a21cc43892a30392107232ac51310de14140e681d10c4e3c822a8c86f011217b428281cd03a23c82282c0131a4a0bf43aa44d5ad26187a243c8a30b864672223c23123150f9e479857e847f38ec5d9417b96a616dc5aa414590ce4e0c45e41299eb22eca005c87d0252219c0058a9504424f240d988e510fe05140bd8f0f10da0f9c3388ef3088e22fc16b82d32e4a2b2cb988333125632ac4a891e1047e44e4243865501b2178211fc8e5079607bc906823e890f44e43b78b1c87cf21f4094886700162a5411081b305da21fc0a291e303ea11ac03ec32f11a5002e43f81450aa21d04005826300fa2354b7794930ed62e3c5c88f9f1639026e12582631e1e0f9c5528a77175e2e3c5a98b210cea1ab419980d9008e46dc2ee810315f6270a03ec00b04c6121a005c12910fe05140bd800b1eee2ce43a484d480171d042a8812910fe05140bd8f0f10fa002c5d78bc7167a2d541e48b910a0601f46d38fef00962c8c9828ebb042e273c6998d6680fb2d545de83290eb2435a005c7410aa20514094848110fe05ec787800b16a62d845a78a630d5219d4ab189d10f6d002e2a8812902f621fc43e800b17762cec1e4807d1b4e3fbc0258b21260a036410b8483194e359a03ec3292369002e094800b173a19d45308fef1639002e35483330e8215440a2812910fe05ec787887d10d2140cab191cb269214144e786fd0e0234cc0058bd117be010c39a8fef042e3ca2005cca31a1627543548675000a120c745809b01b6002c47a89bb128e01f23a0c551028a04a40bd887f10fa2ecc5df8ba514fa2d645308fef164d19661318bbf174a2ecc53e8a61164e07bc1e586390cb2270c52588bb02024d3a32cc26307962f645d28bbf090603345fa4551825221fc0a2817b1e1e21f443686590e8223545588ac51982273c6518551177e2f645a08b270906244406681f5085e520a2a8c17b0e82235432c8ac510fe05147878ab110fa33044e78ca31a16275c4c689d51afe24fc3b5824b17222e7458e86750906193408583a10bb603441c584bf0aa20cf4604493f82f604a443e87410f5a235432c8ac510fe05147878ab11982273c651893f10da21a459e8b49222a120c2ed80cd09b22af2562c74110fe21f4554caa917652ac63a0814510fe21f4beb8aa515532ac45c74aa58d5243b44e0c76b172124fe3a08ea891ab3fbc09447b793ba2904327864d1d1e344a3a0c65902f621fc0a28f0f10fa21b4434977d0e822eccbeb8b9517b229f45e484e31c92270c7668a4b148233043db94268e8321a4436977d0cb205ec094814510fe3c3c43e8741257e46d4a03832f0a06558c4e78ca311aa07d4217893f2f95235623594c311a61bd4b8e474190d221b4bbe865902f604a40a2887f1e1e21f431c804b11aa46d4a03832f1d02330408589cf13ae328c4c697cb127e10bc0fa846b1c064a7c3a088d2927f21a4436977d028a) (q (ReplayFast.packedGroup 6 0xa5e1768cc881f718b4590403d819603ec5fe803d036654045fe800b027e13dc44e88d712322c3c19681b30cd60a5c5cc8b79163a1dc474d8b370ce20f245308d9911250a5e0d9800b1b021dbc14b83c9170d19ae44e88d712322c3c5fe832d0cd623b45d844f7974613dc5bd466b97022c9474d867114c103ee06588ed01f50f761c48e0d025903ee06581f501f60f74517866b161e0cb45688b57164a2ec41cb94ff021643e2568c66b161e06cc11082ed001643d454a886f14d21d145db9189167529a600590f512c2143a517c00b050d13de0d98ba911ae1dc459c8f7523c10f7646b800b19e21c6c0d98d8081f70cb446b8b1b07ba03ec2698e5517024b245bd8cb916990f761968b1b03ea235c0058b0f09ee28bc5c08e3d089a2cd46e388ed2a962df21a1c7950f2e14ac296852905220a4c1478343124e270c1ee890f0cee4d121eecad114d10d0e1a183dd11de29a646986ad136928be0d98b870ede2de227bc32d09ee06cc17681f5161e23b43a28b7c92d7270c4bb8ffc8e8b1aa473644f7969a2c6c46b8a9b11323bc47648a2f16f632e45c0432d91ae002c8fa431391e625aa0cfc16f0801032e0658bd1173a4a2c534832d0626032c0cf8bad307e002c3168af3178e20c41218365113e1c440fa887b09ee325c5c544f786762cbc5dd810b28ce2eb4c1f839d0e8a45c44c2898b0d4e328c4a89707295a3aec27b96d32d2d2bce5978bbb0216067c00588bb139e328ca5682870ddd0cb631c8313865a29a41898e7b1691260e4c181da94d3032c76b432d81962e745e8832d0eba2f62377ce6517150cb6065832d16c2028463e8cc717c50cb659786ef0cbe2e2c0cf8bad01b20cb431e824303ea347c2058be3185e4bec53481d71c0d0cb6065819f175a2cbc19980d906a21bbc5c5839d0cbe60fc0058b0f1fee16c419691ef0bbd1bbe37783c92581067e649819e959f2bf4419419f819633945f180cb033e331a4c1c915129d067e3198bbb15e6260c59780cb001631f44b08b610cbe2e2c1998363130a34cc6879301159e170c8718f33033e3fe2579c0cb233d260e4c186ee953f4f449e7475580164172377cb490627032c5e887771739067e388800b2e2e1a142e18dbb278e40242628f4a8197002c0658bbb0dde2e2c0cf87090eaa324c5f18bf32bfe510c5b0922d2016197c5a4824509da0c4c7328a9f1c222f1c2058af31e2a2dda5f9c19f0eaa324c5f180cb17761bbc6138633227e1c2432f83cf26023d0c5f9921e984f032c5dd819f0eaa1bbc6498be30e12061432f8d0f178e3d0c5f9c01517bd2b0617688ca8eab2fcc5608be3173a032c0cf86ef20361d525f9cbf304862b040cf800b2bfe18e4b9c943297e72fcc0658c2697e71bbc32f4ac18dde197c0cf9203165e02845b08bad0dde2e2c0658bbb2006067c90180a101963fda0cfc6ef17b2197cad886ef01962b0416f819e9583010c38580cb0016324c5f98ac1113e44142e181ff1d524a4c1b8887b030a0d34a194bf39926032c5f94d7f9a1e2c3a377c00b21ea2d2437780cb17762e74005870920562d244b082871fde2eb45b0922d23522cbc1998d7ea057002c87a4f95801625826bfc24502165ea2065c00b18ce032c5f18b9d0c3218b46bf87092046323462b82171f2a1d52812c3cf227d3e5689f839100164e5c650865f1e5252947ca8b60a02733bc30f4d7f973a2f8c3b18bd881972f8c5ce800b0c52032c96287558efa2d22065d0130c3240940058c6f0c52197c0658d2d2672046c04881c121064a1c64c92d3228a560c94b85ef18fa356c97a40cb9d12002c637804b0d921aec35e8d7f0026269417c82590eaa0f3c9a580caa02718648128e89001631bc025862920261b2435d86bd1db6449485480130112471428b82f9079e08d478d8284a0274ce46968be3204a002c314865f2106408c95194c126c6456c4d286970d363d0c4658bdf100a471c80950258e161c24ace501b965e2eb45dd8b8b0cbe329c5b08ff7200730bc1218ff9881607d27fac5470f693f6e17d974c9a8b1c342638732868f0d1c6a24fd78fda3fd27eac96913693ea63e08a0514823ea2653cca702853c4606980db02c5390647c92b89857227c03593bd0a7a390499e90e4858f28ac51482c7181e30aa243c39f170d01de44c85c30d1e583c0b691b900ee121a286c50d1e213f4e222806711853ec63508ef50d1e226414f926a9f1b453466e4f4990ea17d275cc14903261072734cb0f178a38863bf8b909c034f942d385a91cd2004a6ffc8a100da0c94150926b28112c3e2998b3d01325d1c5de478d901a26d2299c53316fe37fc5878ba101322ef400588d71c424d943168e3d16462e445d78b5509c633fc199878c9bff02645de8dff17861dbc5c84dff9bfe2efc5878bc717420264050888916aa2c8c700862d175e0ca47378b7e9c0337fc5df80a116aa22244708bc7257e38045bf4dff972202643ae8bbc961f2c3c4c18b229aff49747a48eda961f048c04c8bbd0c662c3c47088d711ca2f0c5e38b7f0f9a1d645df8c7d16aa56447c68eb7020e4bec7034b0f8c66002c44749838016510a299c099177a2e440058c730ede2f0a1e5c4cd1305026604c83cb11ca2dfa0a1c00b1b4e0f0c11b8ca11afe012c0a195ff161e4e6c1be969712ca1cdc16c84eb0a661ffa4e0c245100a) (ReplayFast.packedGroup 6 0x5fc15d8b0f048600540fa80d518150aee02a83012bfe229c2ea817f02865af496a8c3705761aa48ea4301914e01542ea817f02865eba17dc34912061b8c6b28bb28577175402a96bd114e05fc0a1800b00a62014176874f04b60c0417d80931aba504c0fa949b1fc2343c3de946f16f905fe02a85d50016028416f8b0f02fe319463a862d00a62014247955f0d525bd4beb4275a63a38d210ec87527510846402805282ff0154470800b1c0903ee00985a70d76572204dc6bb09350156005805511ca334c02a88e50136175400580fb02fe0f247ba889305be3a0494d862d161e435c06c8397066646d433a8f3f1a7a4d820bfc0fb0136360207dc05501360ca407d91a913ce2cc207dc17f161e19d42d8809b00aa0ca413a8a4114763b344bd89fd0422087407d8dd1164903ee43085b1106e1bdc37a851b248635f41118af50576359c35480fa842316c4494918d0666084213ac09b00aa0ca40bf8b0f0cea239447a8d930f7a1eb4388800b0576207c3168ae6843b2d5c108cb4f0eee2cc20bfc09b0baa015419488e5114e002c31e82df04860aec82c81f524fa18b41c8817f15b608745208c0b13fa201440a88171d1e490c10896110de6415210ec1bb24fa2c2c84a8b1716a611ac2d78d068423002c47282bb0c5a05fc82c874d0e9e2b9c8e18211003a133412d808f306e38544fb86d90ccd084631688e527e214549aa8d43093e12942578e47193105fe44f8711103e130c81c8ee31d964a0462840558baa002c10e805511c205fc447862d0c2e2c3c16f889f0e22416440f9039079e3b8c13a946913ee250c9aa417f879601560bf821d0136229c2ea8df500aa18e430c821104862c3c32383cd227e3b52108c09b043a05fc02a86190c72175458183cd227e3e9416f832e80ab229c2ea8df52b26015416f82430e2207d493e949b04d226141c3834f1815015645385d500162c3c02a86750c2e290466c862d083e3b342bd906282ff087404d88a70baa2d5c5a78b4d042237d494d87cd0e2205fcac9836503ea090c58785d3281d0d9671a8a3d069f201412292b682ff026c5ab88a70baa08446fa87cd2aee2d345a78a63024618645a994bd253a3454121867f0cfa07d4a82969d1c6a399c9c28a47101e1ac40bf890704d61232108c09b11c2084431c838484234b6440288e1043a17540058dfb111e18b430b8b0f05be090c44f836520721c446628ee3099e4794108834f2531087610e85d509ba186406a805289bb08741e5c639013623841c2d2032e521eb210ec09b0baa002c10e8617161e090c41881f520820f3c09988e11121087604d85d50c5a347c10e8675161e090c41881f50266410210ed501114e17546fa91ff19b2107c316800b0af65a3a04dc8a70baa002c32e8b0f013618b46328619079643d46fa84dd043a521caa09577070a1d8c58e421d89ba026c005862d18ca18641e590f52b26107c32e8b0f0cea0874a83927d2936442a26ec8a70016026c3168c650baa0f2c87a8df5112a369c30c841f0cba2c3c3849023254e19ac02888050e96085c32c84dd254660c232cc6750baa1964520897b2b26232c232957706665b8232cce8d2b450f2e04d800b0c5a319430c83cb11ae40921e5c09b0c5a002c1cacc652f5d0876005862d18ca1c2c02188a120120f2c2e5409b8cba2c3c33a85b10baa002c32c850f0136319431c83950d5233044e78cd913aa17cc10e88aa872b175432e8b0f0cb2143c554409b8baa197458786590a1e0e5404d4659801643d4bb28616872b19742ea850f0cb1026e5878675114e002c59d8ab511ca334c5a983951766175404d90008cb32c3c3548659003e3d0232ccb0f123234f42ea88a71682196475849199a7a2d621c2c0d9070a2e1c5c287c10361240e5be8d3d170524066878b208cbb175416f88d70cba090c0fa800b0a1e319c30c81331bf5143e384800b0a1d235e3848c8d14d119762ea824303ea0b7c32e88e120b238a4335c70900164e2c7f5827100a119762ea8243001643d400a82ed29e5185e31e865d169a2d4c30b8b168cbb19745908e651635197633a80d9221e29845be46478cea229c55a8aad0d521dc454e457b86661194b9f45559df2329a299d7f9002513de5a780d91639005616f870900290cb63de8a86851302b40c0815c843b0b1432781830f7a19342aa8527119a23247a38289036a20143c2857b03ea266460e415f82be346c4da419d962615fa075c0d9015d00561218015120100f67328b0e801b032c0d9800b11ae0cb401e848109ee087400690470d3218cc43885f10bea45042b292b4801b07d4230853316a223b45a985af1afe0cb458b81f50902235c0d98689113600342698e392a363bc46068197033a191ca6e91d30e221adc35c865d01d5191e78086a7123914ce46b8da103660bb47e7421d89ee00f4065821d03ea06cc32396390a65191e005981a843b00f427b80cb0016606c0fa840b066a0d44240832d043a2e8cbb68977181e23b4481421d83ea06cc10e853385da38d210ec1f511da08740fa840b06a212041968cb9164216bc299800d0c8d14ce0d9813311ae002c6b08e650d4e14cc34483651e010876476878108160cd42308481065a2c7c5cf83a92e3e26144c589fd021634cc4c88d311346343c6fc90a50439146e7818b3689ef00f406581b30a36))))) (q (q (q (ReplayFast.packedGroup 6 0x241c4c8848111161ac4244848b2846061c57680ad21851d667338b6a8e972c3c4438bc48dc72c3c5e286e3161e2f1433e8759161e2f1433e8cfd16d6153c40c8391076e2c8cbbd874b177920665878bc50cfa33f45b58345110e28ac651874b115627c45de87bd0ab22f042ed88a10e1625942d68b3d1ef21da45df474b8fa619f43a547599bae2d523a5cb0f178a22ac371d1c914811b5e0878389037a1c1a133c88714523224671860c80630ccc4438a29181e475c5158d3319b2276489b8c2907160e240188b2119c6396c57287068063221c5198d31145634cc19980d91ace32c40968267006119ce38488670e6a1e7c3a6434b869659f2335c4030802219c156465d910e5f7232cd1df27150ab64d282ac84370eec10d4647845a4a5231cc06b0c4e361230bc81f10ad174e0768e308b9f039c0894077a6b21a3c03b834d22c51736384814d1be24cda2dfc5e91c1e17b496387388b7b0c9c259805724f2070c8ef456bad2e198a0ffc00b18de170431480bb0bee0dc46e040778d1e01dc45c81fe8a3744942fa85f101ce03c492684ef0e1e556a271cbe51c5e2cba26ec711158d133e3828188807721944958929132e26f452083e10c9a22c4146803a895f346c14444a58fd643c411c9674893f31b4578449b893619e433a8a73121d126e53d8ba10cfa243a24ccb0f178a123e3bc8b90891b2e8433f867d19b229ec4ec8a89115900c633f867d1a66328c2ef835d06b60a940fd84270062244a140c5a70b52239cb29934300ae070c0f68d250501107e3f583cd8ee62ef21e5ca35120e28ac66c8a4f1066243c4658e1f12965e3a1dfcb2316d60e94a7f846b06760e4e91d8e06843736cc11b920912ca4bac39b87bd0ada21e4439969728ba13b426384c5019a5cec0259275235a19b47e98f99100a4ec4b2c81b104350e16564939a803f007c006436d864a4b321b2c0ef159231621a4c5290ce61932197c3c71f0d0cb6a258ef286530c9c90642fb83de1a6431a8c392cc64cfc7c640d58962213c25a409991ce0c9c40c9278805701d4649801f01aa0ccc03a863306a2002c453944520da04cc46581f508b60aec04c802b0b9e1c2c450821501da498c2f297e109da1a6c9698739054256d43d994a902f1085645082a91e3a247c93540d5803e0ccc03a863306a2002c68f8b87288a510c1809593170a1f04015809922f60aec06694c880572e148368b87170629aca7786a916fa1bf435386ad0d563ea46358909125213e43a185bd0b7e085200fc0750c6600ac00f8bc91506347c6a08bd5019a1f348bd8eb7211e04043538d2d2fad007e03a86331a3e03540158ce50c660d4417d8685157e050c00f875914fd0bee1978d6081ab00ac3d6802b00ea18cc68f911b161e03547cb8ce5236900ae03a8c9300560bec180c5cf0e16061217dc0d51991084613496d8805701d4649813303ea0aec1088bd515062d04aa08d4100563ac4066867122b62eca15dc63300161a14b8b88a30b8623548928e3f02e9084603a8c930c660d4400588a7013208443388dbf2bea33643548ab50b8215ea10ec8a1105908461c98421066611940a1802715165cb452f414388ca35040fc80cd0b5a17d203ac01516f629cc16f8ba500ea050cad2817f88ca38720a1c1431aca17320a1c351002a002c4448c67112e2e7a04dc0a31aae246a03ac01516f636fc52089d1002a0b7c5d08ba500162e346b28ba918ca18b45468b9e80ab3864907401580ea0052029c7150e2603945614015802a026c02a8b0f0e2205fc029405582fe005404d871101aa050c7cb80550422366c50542118b6219d40a1801501361c440dd8d9314823b342ed817f01aa3e5c2718d990421026e2ea82df161e19d40a1817f00aa026c2f988f5043a10241df83c32d7e126417d409b82fe050c2ea82df161e19d42d8940714823b3404d940d179908760bf8143114e175416f8b0f0b62015433a80150de621dc437800b0be623d420487190e2e0ddc066973b298261144e18927067607d4741845b1a1e46d4316821c8287229c2ea805502fe0aec00590f502850aee00a870902fe5eba00ac05500160a1c00a405381aa1754a84401580aa05fc029862d002a002c36b421182fe01542d886751416026e728940680a7015400588b300a501d600586392a220152029c09b002a229c2ea8053161e3c3c33a856b0d5201d44664053813600540bf85d5048607d4a4d805301aa446c5088e35186e16bc83940538baa090ca4d82df002a05fc4538053100a23343538071913e002c95b8c2b00e1014e2ea8052813700540bf85d5003e2f345958b8725d20d245db839d0486042c0fa8ad71d560cec37b898517b60844869401582fe01542ea88a702860c0404d8b8725d20aec1a48243002a07d406a8e34857705fc02a95ff0baa5af496a80510472229c005862d1ab65294194887b0b9a233446586a705da187c183810103ea43ac67e409b80aa0c042ea88a702fe050cb5e92d500a208e4aff8c3700160aec31697031ab64de4a52809b06e20db443d8329161e16c433a8365060e07d4a4d833b19b6328c66c832d1b250d96a5288a7114a0d3c790841d0d4e054c32789bd148a3a34a9a434f9e2e4a8c9b18c45134a100a194c62d0016005469786b52e110aee02a85d5114e05fc0a182bb171e1df459d42bb8baa) (ReplayFast.packedGroup 6 0x10e463b8dca87d718cc37442fd9142002c1a28f9d21d22b1c75293fb083a073417e8e5708fa0a841f591dc88fb22847e687b525de49ba17ec8a10f5e3f3493785610abe17e203bc8a10016170c6dd90e9123a11f403b82fd1f9a49bc29e92d0923b170c45087f92f22150c34692fd0cde4c5c1508895080a21dcb4440779142002c2e190e900ee032c342866d0a8a17948048711121318cc0158d1f25350856bce821486971c641a54903832a066476d48b9a436339244bc02b16a1206619a815912525b9a1b0c025004e0d8206fc0df06bd14a60fa8b7482c714b429481628dc717e470784ef0e6258aa359c71914311216a1c87b08567118457684851a36243c15990cc8baf4b1c3979536893721d435184ef1bd11266386978a891b0ce4479441991021d321c1cc1507050f2e44087110ff220a4289874c87571f2c20c8f6e865b2bf4605415f837e12da007c7e11f6208c4b1584ef001d04ae78e953d0396065c00c410783ae041c09540038932000a042cc9d1f4d000e5e18b0f178a057c1968b7f073e000c5aa88871452303c2328085178e36ac92b886711322daca798bc106763b9c4028deb102e490c1228bbf1c0e4e2c91586f7177902161968b7f08ca2c3c5e2839f02be221c51a89071452303c5158cd90baa29ec6f188cb1ac2349c0428423091a17f477f8ce307560f2c1778a5c891b0cb45bf8b0f178a057c2ea839f110e28ac66c8a35120e11946f180850846349c6b08a7b175e39a43718833121e27a44b986b300f633aa042c48b115a12244578e0b09362bb2001cbc3000620645e34003865a2dfc2108333161e2f141cf815f0baa221c6eb8f6f145619fc33e8d33010a390c2eb82c3000612323a5c627245d0f364aa8226877f01ac31a80f10bf63ee4279415f97222c3c5e28779161e2f141968b7f073e2e845e183cd178e495c5b5815f16aa36ac43890bb077e323a1e6cbc3065a2dfc2328b0f178a0e7c5c88a7b079a225c3a58a2b1a4633642838b55068a22e448488ab0f7a1dcc3b38903177a3e9c5df491986f60ddc1a3823701da5342484c32d16fe108c2048ba1172229ec552854f00de03d41bd8903961e2f143b98e69177a08dc59e48b9961e2f141968b7f08ca0e7c53d88b9145628d44818cd9120e382c4564897961e2f141968b7f073e2e445b5815f08222d545878bc50ee639a43b38bbd167a2efcbc68490879b0cb45bf889708220f345b54897912e0ac45878bc5065a2dfc232839f14f6221c481ca2b0c023364abc89e0879b2c3c5e2832d16fe2e441e68ba0912f2c3c5e2832d16fe2e445d0889711720f36204842116aa0f341a2806900da1fec11c8e73288e4b1c4b248b9961e2f141cf8dd4912f2c3c5e2832d16fe0e7c5c88ba116d6057c67e8b5514761dcc73483bf177a37c459e43ab87562c3c5e28baf14f65ff46f1826690635cec53646d390aa1b4c42b4819865a2dfc0af925716d50d566d5886f21b100462108e1d06660042196c897065a239c1aa88430d3e2f1c41886711172206437648b98d4e35cc196469f9086211447387f11a9632b434f81ed096e1bb444ac30503a2165c009483187560d543de8b0f1d822f1240cc355065a2c3c5e281ed03ce1fec8ef88b886ab2e445878bc506aa0f323ccc8e71eca3dea1aac8e7065a2c3c5e2889516aa1dfc3b38b3d177e0c9c1aa91df10ba2f1ca2c83ab1205123e1938d4e883f0ccc8eb432d865a12645e1841f091e0264418448f977a2c3c40c8bc4883f22545aa841f178e12645e1848f0b524c5c5b5800514562e441968b0f178a1dfc59e851f1b9e2c8a247c409091e1ef420f8bc707562c3c7b78bc4891f12645e188e710a5107e24c841e824f0a9c1508127002614dc95d8cb288a71e5c3cc87030aa615e4229852e85a3237c6568e53096607b4168432d961e2f1444a8b55073222545aa8b0f178a0cb45e3848f09322f0c2d387f912072dac46ac005195d123e46a848f112d2356473889789322f0a247c89710b50cb644b845b091e23545e193e5065a352c66792ec91ab123c22d890311be2352481c8df08b632b424a869d1909123e22d8b0f178a240c4848cad0b52123a484c8df1232242420fc41f1785246634e85691189107e5878bc51722107c9524909906e16aa3fcc4750ff1240e46f85a70b462f0c65688d4912f2c3c5e28897091f123c5e14897961e225c5e248d59e862a6c5e048b9977a1d6c5df489589322f0c4738895100a232c605845b16d610bc41888b3864e0eec259489589322f0c5878bc5112a225e1938e211679225624c8bc311ce2c3c5e2885b1e8a4d0c5c883af0efe012c1408b3c911f07b47b143bf96d6303c5878bc5077e0cec8eb488b8d2e01b443588671d9e17c42af8b0c888303cc69d887926a6110471d488981da33d42e9484f83de18d461c8e7d2686591c02643ab87562c3c5e2839f074a0e8c5bf8b23167a07bc5c884991786591c4d983cc906339a459e48198ee62e423acc6710ae10eae5878bc507322d520d7c3272f9d06060fb829482bf102c1ec8b0f178a0eac240888b1c6a399c69380ad091612240d782e5122a27ac0af87590d65057e5878d6d178902b62058335134626844bd899106b60f84a1182eb036e02b40c0815e8eb320643ac482d92e20c5240ccb0f178a0eac5b58335081628ac699835b146a)) (q (ReplayFast.packedGroup 6 0x47c095800b0c6604fc37486eb11ca030493785690aba413a060d53d1e3a065c10a40739142002c874813b018e4024060817500e605bc00187112a5a179440283f48277031c03b88a100163e7438b83fb02761ee4263815f244e437a0afc0c71142002c7ce83fb0e2e04ec3dc84c7068a18cc1ab85f68277031c450800b1f3a0fc41fd80c100e6201403b813b244e15bc03782d304820bf488288e502be05e217ed1051d31090603b80c71142002c7ce83fb0276489c1a28c0d018201cc40280cd014e17bc3aa971707ed04ee450800b1f3a0d14063813b0bf217c40ca8c4c827722840058f9d068a13b409d8c0d1ec618cc2fa80cd014e41741a288a1001643a40608073100a04dc1f68dbb1c9a4f1c00986a71056423a09dc0c707f601dc450863307d5031e450800b21d201cc03b813b1f3a0d1406387a30f42100c16c925b184a0bf427484ed00de565c4018241034231444118841108a17d413088911f964b9217ec5f90be2068462640c79142002c03b807302763e74063843d0e4213a417e806e887b002c450807700e604ec0638f9d068a0d5e06680a71142002c7ce8345018201cc402813f06ae41741fbc13707db3e5c00140c79142002c03b807302761c5c060880507ee06840d180f10336100c06382a707da17b41fc801319de074a1fcc5970b161ba21fbc63318090fd67cb91b4818301cc03b88a10016170487480c107ea05a409d43f58b8218a47c4806900d613b426294db144104ee45083f881830fd4450800b0b8243a40398077018201bc23e813b07ee0fe61a68e7120110fde00588a10b820fd4060806f08fa01cc4028f9d0e2e13a429d83450a1a52ec0538013022e33bc696413b914202f47ce87170a76555a060c3f51142002c2e090e90c5201dc150813b0be23b6c06082fd90ee0d34263947a8277002c03b85c10c520fd41fb88a105fa469c43b834d28f626a426686210c36172c09d86c911250bf600580770b8218a41fa83f7086210f421b88a107e23e747518f8f05f90fde15088a107fe100c43b834d28f63064266864487eb22842e0862900e601dc3d1934108060fac7b191c719c90fae03492270a3901f62b78a2480e701cc03e834d10ee01dc7e282a101da22841f587b117f614ec03783ed8c663e221f5c07d069a0fb426280771f8a03b41f5971487db01cc3d4807d069a21dc4508f25300200344538c93272904de7748b7c80fb002c03b8fc501da22847ce92631d4601f420083eb0c66174c2f8911f0a82247c09b88e5274d0fae03982a125a50c462db97010c0d04de00584a7095a224a03ec07305424b4c450800b00ee3f149318f9d017a18cc7a4407380ee3f14450800b00e601f443b972b069901f64508f9d02ea52e2039c0771f8a2284005807d00e603067ce80bd080d01ce039807d00ee3f1407688a110ee0d141a687bb098e17c431b80a721c25262039c07d019a000c03b88a1001619c491385ef026e01bc06082d9181a3d8c8e383ff0806032c43b8345038e43843dd807320ba339c2cc95770b4903067e288a11ad21ecc9379313262e21dc38b80bd22b901f6060807d026f15bc2b087b480fb01dc45080c1244e3f14076807d26464c5c1ff8d690c660d347b18adf0bed030603b8fc501da228400585f91f864aca03ec0771f8a03b4450800b00de01f4804922504ca2b7c390407d80ee228403795a110ee1c443858f5f05f901de450800b00ee0fdc1fc81c91f3a03040768175017a05a4751807d1cae0c4409b8c0d0d424f447fa413780fa4f4409b4311a56617e209bc07d114201dc1fc800b07ee3e7406080ed02ea02f40b481c91cae498c3888ea307da04dc3da92ef00de0b5c1bd82fc826f151c8f885610bf101f6450800b00ee0fdc06092630e223e740ba800301da3a8c0b480c3017a0fe41f6845b0ff2520c03e8311026e31cc7b192b31bfe1ed4bec85f8826f343c8da407d88b6201444a88211a5a01f2060c9871142002c87480c10b8601dc6fb83f70ff2066488187191f3a0fe462a88b70b0a0faa060c07707f2228400590e90b860fdc7ce87190392395c54f40779142002c03b80c121d21c641549327023e04dc935904f0d664fa4712855d26da004c0e183ea826f01dc0609327023e0aa438c88a1026e10cc24b9317092a30842b4936d0dd904de060807705521c6400e88a127a2261c9e7411f8552496c50f40c18182228400580ed023e124c7ce871707ea1e94314847b1cae1eec26384cd24ba3e242fb93390c4248a436481371eb51e96005813f1142002c2498f9d07ea1c5c08f80770f4a2ae43dd47a58196228400584931f3a1c5c08f80ed018201dc22d84c70c6653847c485f70ce203342d2c003147e1666293802b221e486c60f8b81170e2df43e685b70d5227ba249c4930a83002c09f4493823e002c07690090e22179406082fd9212032a08fc00b05fa047c24b849322dd0bf63fc88a100163e7438b854107ea1eec44a858b0c662394a24411f80ee11dc3fc80ed01822284005834d0bca402420286f30e220a843d287af0f560bf420e87550622047a23ec62928ad0bf6001845b26e65304073806f05fa1624969800b0ae217b447293f885fb34b417e929b1d0254848da42fd8b4a1662060c8a100160d147ce82fd085e520c99380c127f50bf6450800b08b60bf443a80ed264e) (ReplayFast.packedGroup 6 0x122c4e78335003e29cc2349835173e349c70d8d290afe0864067812509f623ca01ec02b001a005459c8b8d007a1df45d4403d9976003400a802b167200ac0068015008607d45bd8411001600f44df88e117522a8caff8ba4807b0cec5cf8b7b08221184539971f163e26144fe8cd91322268c7098cfd21a2349c77e80bc8057002c3198c650c66010c0fa800d001600f403980750056510ca4d927d2b2602ec846982719b609a45a68fc70612012c099870912b2061478d8d13050a4b4c0584133807a01cc03a800d008607d4319802b24fa526c005908d2886564c05d8cdb04d2541466c88a70602570a015c03d00e601d43198043005644fc743949b0722339405dc00d0086541445381f516fa29dc5a98b21026e09a459f81251cf101d6319813880e718cc005803d194200f402180730056526c0df8e870c662afc88d4073807a010ca4d81bf0d0a02c47548ac0807b18cc02181f5001636040e38073026601d4a768e3716b61c2c01e85c322f61a1444f8ea9224a21ec10580be80eb01cc02181f5038e11846c08075017643cc5cc815f008e43cc319804303ea0cec49b810b22f603341ee4075808607d423086331a1e000cb4085c30e1601d205dc3c50bfa010c0fa800d0822118438d8c37067647e44d189fd2462348480c8d0f0e1202ec0018177243d01ce0ff81c70c66010c0fa800d001653b40398b3b16621704134857a80e7010c0fa800d038e08445a9804303ea38dc0398b5a83ff010c0fa81c708c207fc5db8073158107fe6c08633008607d4846833b078a30dc00681c70822118400581ff167601cc66d95d3168507fe319804303ea4234680833b1b020f1461b800d038e104444291f91546609c5d987091c6a494c25541c783fe071c00141ff970e3604319804303ea170c8bd8133169a3404963925320322e120e3cd810c66010c0fa800d114e002c31e81c716fa170430c949b2d9a04cc039870912b24a9c82088a52739071e59a804303ea1aa42db9131078a244458d41bf9a1e000a0afd0f307662d1205ec55b1a3900ae006802b253501ce65d85c10c5a3394385807300eb34049294073808607d40998d528087010c039800b001a00ac00a88e500ea1d241e4916e80eb002c039800d008600ac4b0800d002a01ccadd404380ea003400a80bd00862dec3198b4d0273002c6504075817a010c0398b83166a1dac5bc4043801a005403a807300863fbc09c8b5316b62d645a886331d221a9c354800322f643849af4139801a0054039800b239a1d24add411b84125bca063cfd5052902f60068465002a01cc02194871926518a05dcbcb078a2ca204ad65f1a5501d604a807500e61eb203ac09500ea18a468f8ce480eb01cc00580770e920034316807519422d4204acc8d00e6002c04a862d0729025604a807311da4ffc0658015112d02560058095003a1c3427680bb078a510c80640bb812a13b403981fe812b01cc09c80bb27fe025405e811b0122073c28b9338817b18a42e080c6817704e43148073017a02ec8038eef023502f609c870f02be08bcaa3829d001602f4039944304be100c16c873482bf057c2e08629245d057e2e0813900e618a40348f89200e3bbc08d813b81e224ea09cc6290b8204e4a6085f50d36170409c94c108fa01bcae381392d2604ec0058c6f12c20f3a09dc62900e6010c0059187258a032c015928f25b104e631485c100e6031e00594f6817b18a42e08073018e02f4061950e818f240c2e0800b1c7e228c0e38019039634b2060c7091f5a48b4708825a80e704ec021807324360bb431980c70182057c46b913f079e04e474c415f8276010c039921b05da030445c800311923e5c7ee8b3b0ee22eda09fcc2d164904ee039921b0016010c45185c30d0a5c5c8e7917315961adc38984c521ed031e03983450c66031c001846322f5031e039800b239a486c021956d0c7a1a9c0058073239a486c02182ed0c66030404a8e99119617044ac8d2d12b64ce422d8d0119ca3c5c9178709086e0ff41a740c180e6507c06080c700e618a42e08e870086012c90d8ce512b21c2478d818500fa344c3ff411fa6e61eda063c0730086486c1768e9900e6010c15d8f04818301cc8c3804309a606cc75e407380e601de00a800c80e701cc5bd8465048601dc65d8f77119901de0398b7b00860a5a039c07311ca2362039c24300862e9c03980a117523ddc7194073971a1d2459c850f0eee2e8a021c00b00e6090c006801501821c2c0218077018e1d244728ce9191a3fea063c073001a00545bd80730486000c09d88a10182010c08f870b018e1864811830718ae3ed426840c780e6090c0018465001a0054063413b88ca003400a812b8c5a031a08fc70b103e1f6424290fa8087010c039800d002a2e9400680152b3d010e06080430e16003400a80730e92259444b40c1801a0054039800b01821d2408f94a100ea238471e8b50823f003400a807301821d245bd846514e61c4408f8b511c3a091452d411f801a0054039874916f611941218003001613741e18a49018f343c5cf40c1801a00540398ba31672228412180c7174a03043b88ba881831c44005881f11c24bcc3a680c10e9d031e006801500e62e8c3af8b3881833f6c95e87ba80ef1c4445082a720ee0dac330407380ee01cc076953d0b863c740cb8019037e))) (q (q (ReplayFast.packedGroup 6 0x41fa1cdd5d90a3e0f42195c5b123b217ca13fc39f073609a213cc1bf0a520f0c2db8f92838721bc43995590656070c0e481d1039a0244433827f04f211dc1e396c102961ad43f587d90ff61acc34681a300aa0fd235ac86710de3e9c399827329451ace19387fb108219ce1e384bb0342052a13fc32b011e0244433886f04fe1ad47f687530e9e504c798879f24e109fe433886f00a219cc87b4279839a070c13c832b03a20244359827f0d6b09c413996c084ff219c4378fa700a2316413f93988d67219c4378fed0ea61d3c07e94131e6209fe0d18eea84f3219c437814b029209e413f89788cb3349432c46a5866a53d201ec70900791a563148daa824b217c092420390c2080a349c5c1146d02d643180b4854b218415246918b626112109c069042502ee24380ba873b17a41ce468f90da357a268c6bb09a10876034821c8c7b18f4361468d8c7a2292336c63d0d49006631e801882f318f40bc454b8c7a152a2a3c63d0a8d153631e854c800719b400146658cca000a334c669000505c60b8800282eb05d400140e981d2000a29fc53f00051a2e34680028d131a4400146878d2a000a32dc65b0005059e0b3800282db05b4001417382e6000a342c68f000514e629c80028cdf1a4c00146678d82000a330c6b90005197635b80028cab1ad400146518d16000a322c689000518ee34380028c6f1a1400145438a86000a319c6bf000514d629a80028a8b1514001453d8a7a000a316d1d3000517262e480028b87170c00146299136000a310c8a30005186644f80028c0f1c4c440801d0a22493a092c8610249159e2b38c608b970cd467045c586c22b620fcc46503f116f6384922c883f0e6420f45a5877616f211ed69704790ae647382b88b3301ac6fe45978b6a47b22c5c06b1ee516168b481f484270694109455d8c56356213dc8db04f5155626298068a8355cc0fa40bb914202ea29dc8812df50e7635186e2869316c41a44107873a041a082c0251e21027e905809e800300040824027804e29d2298c8df2551143e1e096a28a1b0eecbfd4029805235c2282c3bd109d13a62e08da289c71c3c282414d8e12053226ec0271511134e1a28aa0806721ac0194253811e094a268c5c112b5132e2af84ca895b18d4ad744a78b8a4f8a24bc4752a51125645090e889271c44330426591420992243c8a10d65121624381fe88fb1af4762447b9102288a234cd4b2f49118eb6b8240887b581c0e34419a8fa057a1fed605033d0fee47b825e87ef131475f41198232090a1fac66700050fc6337800287db1c4420c423d80de593ca1b94510479002e00590b687d7002c27143e5801619721ebc00b123109e6005827887ab002c49f43d38016577a1e8c00b0ca90f3e005887c8793002c47143c58016300a10fc00b043d0f0e00590ee81ef002c07b43b38016533a1d4c00b23050e9e00596ac872b002cbee436b80165a621abc00b2a890d3e0059522860f002cb584301801655aa17ec00b2b550bb6005954285bf002ca1a42c7801639ca15dc00b27cd0a5e0058db6852b002c1eb4287801623a2134c00b168d097e0058a8e8487002c5c4424180162f7210cc00b07a5085600583d08423002c1ea41ff80162f820fac00b17c9071e0058b9a837f002c5dc41b3801618ea0cfc00b175506160058b5e82f7002c59641778016220a0b1c00b17ad057e0058bce8273002c5f34133850a0f1c02540b58c9a19440db80b4825714c4328412981da0224a2785d280ab01543a641278b6e49ca092c6f90df632da084c00b266e5f1c5c440cf94561cf419982c702522762065c33902c502f61a6819e81771ecc09387b081634d8c9cc40a191fa285203bc00b151e2dd45ee815b02ae058a03ac767169d010e19d91be803f002c7278bb8802b1114006c6a324a1002e005801f050e010c0068077002a028400f88e500ea3dd4a2d40a1803e002c63980770366032c00a801f1fde2c7c02181f516a200144c28b39075a0284a7f8b9e814360d403ac07505be01de7ca801e80eb01d43168077014202c400f88e50086002c41b8cf128b502c603b800b18ca2ea2050c01f11ca3a2203ac07511ca007a03ac0770006007c02181f500ea2d4c5a88b5902f63fbc3548633162e4b0c235891119f101d600680770006007c02181f5001600144e780a10b6e1aa403a8ba51fa2330203ac00300ee028402181f5001a00144e78a8d00e9028602181f5001a00144c2801f00162e7c7e886331642224c2358397079244ba03ac07500ee2e3203ac075171e1704314801f008607d4005800d240a417493e8b4f163a11ac1cb8dbc80eb007c02181f500160034472905d239a18cc4498b1d24fa2d3c2358391000a3292039c5b7062224a40848a0500a501c6a3f8beb2781014e3cb8e270f2900f643b8052805705641f2401f801a0054453804303ea22140158b7b08c200f400f8b51078601cc050855518fa23443168e35119a20142558f770e2201c2039c00d002a0b7c001812b0271007e01e800d002a00ac5398b7b003e01cc6458b1e80e7003402181f504d226844c2841108c20ea424583a91d5604946a0403d808607d4006801500562dec59c803d16a2007c13489a11fe22ea40399203163d01ce00680150056010c0fa8b7b167200f45a8826913423fc45d48b8d08c210441d384890616) (ReplayFast.packedGroup 6 0x14a41e48237047212940f9824303ea10443e487cb04fe09a4118825f01c203940aa81bf11023de4b49862f0d1a195430f415588ba16bc0aa8101021e10740a98f071326264476689fd13a2417c4d08247242632da0f9c1f50f7a3f84121827f08ba097c275860700de06fc0be85af0e82055408787a282ab239402140e18f7a3f8426c8237094a07d4121827f04d208e42948027033e090412f817b008e038425e84eb0c0e01bc0df817d0b5e042c2cb874100861c1447540e1894a0a54b6a817b1fc250e4121827f0a5211741e484f11b3e4fd446b80cd07ba042c0df8f790d1a19541fa40278482097c3de85d5038e238c01382430b2a16e40fa85eb06a2055438490811f4e12444498e2b2f0208c4134827f2d2e02240be80ed015224ec1eb9353187606fc937817b125e042c29483c9008e038422e83dc82ab17ac47181c70f7a058c0aa83530791055612081630dfa17ac3de88e3004e16542dc81f50f921f2c12181c704be17b4294841108ba23a44b28df1046e224c5628895258e05ec025810903e602a40aa8245050a0c8c037893b02fa06fc3a08c1b1a0d055622e86fd1dce26144c4899113fe0f8c1f0878705221d0c28084fd02a917b60b181c706a7175c2f741f388ba07cc126829301120f841a98993072227f477345eb84821ef447180270b2a16e40fa8243030a0f4c199825f0f7a119470d82170b773e9c37145b98486444c70b925710de21c4314852911c234fc1b981a118b1165601381d58482044e0ff83011e85009e47187bd004e1ae40fa8699152a3dec4378fe8804f238c3de88e702261654013806b00da16a434b922f0dce15c489285c30b1e1532013c59504821ef4471811315c607d43e480270e760b548d09232804f009c0bd83670e65009e0918027037e17042fb8f89187e360c9c78732804f3f840e38241004e07522cac7bd11c6044c7f081c70482189c31a81bf02f6165470b81f50f9207542f6802683ab058c281876b1d7609a44e7813d262a0612096c6fd0a065752013ce1703ea16b443185b70b7216ec31b85f9019a009c61f8184804f042c47381c7072e009c4bb897f181e34c461a812d217e116c02381d519da09a2013cf5306ba085c0138fa70bd517b647385ec8b2b239c2ca85eda102058c3b5848f04d1165631a817b0c4e06fc5719317268617b40fa411391c609043de84ef15c607d43e587c90226189c31a81bf02f6165498b93430bdb14a40c28005072e2614a7f4595838e16547d3890302c517ae47b82688b2b18d40bd8627037e17ac2f684ef04be1654193832504d201bc1d0804702fa07b40d3890f129605f4085848111da11540d4816703ba45b22cac10b11ce3dfc42a885d18a61b3437284b709761fe418283910a52004ca7f81c9131631041fa411391c61ef42ca811302c6071c47689038bde23de4738329064e49e4025883506060a12476c4ef11ce1cbc474832724f259b441a83051e7523a60b185ef8ed609a2089c4ef09da239c3848fa708aa079c474869b25a617bcb368e2b064a560c02684bb02260842474c45503ce023c47386eb0de24144a18884b064e4d54365d0cb0ea1165647187bd0b2a1b2a472c78318151b2e2779343262e14a447382410b8618dc2fa91a11f4e058c9ed86a72b9e40842d390e118a60fd22cac4ef15c607d49a18185262e14a4002898511ce071c3de8e8f0d4e1aa40df85c10d96040430f861d1102058c684876b0b2a49e413446cb830a239c94f8eab048a0e441e88397064e1b2c0bd48e38f7a0d3c1e186bf11b6444c34c8e1724ae219c3148529079211ac46c82fb1ef611140bd85a9030a0e5ca1f81bf0c4e1a4c68295cf0b263cf468488271ef9236692b8529222618a443388711c2e1a6446d824311c2236468248e18c4e18d40df89cd02f5236692b869911b617d406688d901e616648e048d98a5210240c283d31de2020c35284f312ee16dc2628c0f181206fa46bc37706f608dc14a42a38e120a8c39948d19102493a2b0c3f10cd21584c01487d869a18840098f9b134a21f245cc9270f06232245bc4eb1d4d04ce193813324892296384882704ae0c743a8885707ee1cca17fc62110ba20d442a830505fe100c1ff816d10ee36c4b3648a38646585244fc00b0765226e0058c0a912f1dac0e344a1a102224c98b8fa7112e11dc23a91df21963edc9aa8efb0942214a44bc893069a1c243998fa7112e504c44d98191e9d226e449834d0e12493c4338631080205a4715489781262094865811b2efe1d3a44ac70f1dc1031e17480c691271c34276873291231c247b648858b824042343cd0f037d175e11b89650bae1cea337c6870cdd220e1bb83752e761e9243ec175080d213e2e48f7890833f8437148219e8607fa401c00b0f7f0c0446547b78c521b223d7cdc5038d1eb629386648f5738cc0ff466f8cde01ba3d2cfcd287a046a3d1cafd1195199e46e96248c67199c31980128f431ddc0e3477b8c5222fc45e866f1959055647981548ee31d740e3475588c21c8612086e3a29e058a364c6652922000a041c18507a6020a361c71528f110361f083e9081a05644da402b8f0e00ac57e46c18ef63a8235fc24103fe1efc0af46b984821f040ff46b78376384a2f2c6270c36179489284cd043a4b4a030c6750b6233644ea80608d6b043447746b38dfa)) (q (ReplayFast.packedGroup 6 0xd3c1a28621042608241ff809f080a4f44271816d02ea01bc29c85a909d615c2104c2130f7a03840978183069e0d1431088031f4e3f8410487a508bb05b4b52817484271ef4070812f03060d3c18081a5848208e42dd41838c8a2952097c2410306044c070812f24ae07d20c1c0e1025e07d444e87bd086a46120aed57f002504be3de86b9030609a40d2812f03ce115425e412f8482009c07083d9033e16c435c87cb0cea060c22e825f0e8225040d287bd0e4e11540d4812f19462754a0584fd02f6084c0df86a90c9e19340ae878920dd084e22a88a72862084a27ec19f04be1eba097c45d034a120412087c904be1f2c487894b0d72009c070819f0376060c13487410f7a106c39384550352077423b88a71272273c0e384fd037e181ca18821302f60e840239167025e061408096bd02de074a109c477011e239cae4862f08fa16a437582130cd913f62d886a911a63b7c238891a897b225c0b1445d83061c9c0be86b9034a239c07087bd08aa079c22e836d00dd11760d286b903761ef40c180e108aa11dc0f3808f0e12239c7d38fe12196046c275944d069a50c40e58fed10ce101a20dc6b911ce090412f87bd100a002c22a885510a606a419285a915fa01bc0be8740834b060c013819f0cea09040dd85b104be1ef4121830104fe1efc0058fe109b206943a08de3084a29048148ecd030e17820d2c8171cfd060e35c81bb004e067c2d880e10482097c3de8183037e069400587830e1212444528d39030a004c588832d048506960c181bf0d7206ec01380e10f7a069438488a51a72004c3df832d91ce0c9c0f38d4f2599069635c81bb01c21ef43df88e7064e353c41a93172afe23dc0f6966683071ae40dd8027033e03843548183034a058c19681851b660c04469432d8d5219d42d8825f03f22984469824302f6081622d851e834b1aa40cf86750f7a12440c28a6102f6234c22d851f0601060e013819f0cea06ec2d882410f7a002c3c18785092219340c2977313b90386120859503ea1f243e583c90a52009c0cf825f08d6038433a845d02ae106c6058e8f1a4e1d0440b86ad123503862ca81f5097a03841e4852904821ef40d2889f08aa23940d4825f10ca265c27e846b07d20f840c1832d0e8106962ca834f01c212f42948027033e1ef42d781bf0caa069443782050eaa226a3b5d3430b5257223aac8e71fc211540f3944d2cda181c2784205834a219c4378027033e16bc0df865510be16b42ca81f5069e038425e88e7079214a4120825f0f7a05f40f686510e821bac56e862f040a3f8422a94390b2f059c1fa420584820a4c23581630016093410283f502a63c5c1f48625132613e44b342058a4e50e43ce8739140a085c10241a5804e067c2d781bf0caa217c2d6852908d616540fa834f097a03841e4824104be1ef40d2859710d222040b1800b0ed61994334852702a63dc43aa817d0e822b7414983e914121e723aac529237611ac03784cd2cda1874134862f0eaa3e440bd476b88d618ec328806f2cda0c94134875518663e441c897cf02f51d564c280052f0206122cbc5af037e19542d688e70b2e0fc4334863b0ca201bc26683250c4a186c6bd862f0db25be4b6f8d0c8b2f16bc0df86550b5a239c2cb806b03da194437586650c5e1334adf45978a5211ac2cb91bb030a189429d813d0e4f058c32bc89704d106960cf85af037e19542d6852908d607d420481a502a6065c8dd83e3132627f432b86250b2e187c0c2862f0a7626cc0bd81631f2209a232bc19f0b5e06fc32a85ad10d2195c31d86e3ae0a199232bc06f05aa31620d2c6550a5211ac0fa83f10cd218ec0d29343099a115c0c282d5000a26142f5886918b117ae31285eb0c3517b61cb817a8bd718bc080817b072e0e22266c4cd21f9165e2948153237635ac30f89930c5e25eca86817a8b2b1ef407084bd0766201495244fd8f0e302a25ec52903fe4064120445d8b62417c49487050f161e24580899482af264c0ab40e18a520904121845d104203841e981850a52090c22e8241097a0d3c0fa871b000a26840fa824304be0afc8a7897b002112f63de88db097a18a432288bc897b14a412180e1030a102c1e9845d0792009c0cf82410f7a16c425e84fd02c61bf41e786a51252010c4bb80cd1326040472182df042e054c393815f112a1cd443a88770e1a1072280c2c327b6055c35587c512365ed227ec4bd04c6009c0cf85b10a52090c070818508160f4c22e83c90482097c39e84fd2cd624a47c989771326390c1f082c3255e1f140ab44fd8a52090c0708185081611741e4824107861e2c87883e1042e5de44c944bd804e067c2d88529048603840c2840b08ba0f24120826906560d4c0b190f1042e390c4bb898f2f2a59aa1a9c6fd2e910cae134819f0b6214a4121840b02be0f0c32b40e18a52090c22e83c9004e067c120825f0f7a03841a7815f07861afc46d86951b561f143e385b110e624a449389931386055c20488c50ce23bcc0f9c1f3048f1e8413441f3833e08cc1bd836b1cc5055e1f183e102b2055c3c382911066234c355891a81c314a43de80e11f4e1d54121415590420902070c529048611741208821046e08c411c8243079214a4013819f0482055425281f503e65a5c20880e10c5a0cac3c183b282ab090c22e86e281c3071c1208027033e) (q (ReplayFast.packedGroup 6 0x34c4904135919a232c35388051016058c3e494e904ae06fc43588670ea21aa48bb86510cc904b60c2839702f60f4c0f782d103ea07fc19980610f7a0f4413181a906be04d420488ad148227f409687e3238e4c5c0cb852908d6286c4669165200a349c353857f03a625740808c15071d04b6168813505b2496c0478185072e05ec1e981ef03fe0ccc1e8839107aa1ffc7a18e330ad2158c2b6837f0d4e1ba40e386350c5e087c0df812d04e6058a09ac3d307a201840c2839702f607fc16881f506be07bc1c896b9026a471c03783d52fa215a480c8e330a521a9c20286e91c9618bc0df413587a60e440c2839702f607bc1e8806103fe0b440fa835f0962023cbc280f7026a18bc79e935b03c504d60df813518163e5c2948651080904d64058163100a06fc385813508d6231c29481652e42100405e886d1f324e2ca09826f0e6d04d64668d0f0d4e19440b38669034e074c31681350c8d0d7e0d483330f7a116c3fc81d10a52105c5859387143623345208f431196349c8b2900512f609044028915136a058c8e3894712d21f240be8d35037e0d7c354904885a31f84168845b02a90b461e987f507a20e4416846ff8ad216aa35dc32105b24832224c8810a2637cc12e8bf7048a36e431241218c6a01a4078893b26a6052c09080ec80c30184471816b82d65cda030c8e303fe018422485a382c61d8c0e3444991c6471c25583d3030a0e5c0bd81ef07a20e44224806d0642227c465444987a2471c1ea8cf311c60f4c0c2839702f607bc0ff8093072201bcbe885a30ac615b413b92830dd218bc139c70903fe06fc72583f5276631c40a3827d0cca219c39b827324e109f66d3862c84ef18d427485f080c30f4c0c2839702f607bc47181ff01221ef41e8839100d601a422486bb0ffe07d438580f70dfe06fc13b92850c6a0ff413e81631052226c323837f0f8e1aa445d8061139d09f669e90050ca219742a188b684ef09f413b81c70e021d8c0b147018e1620a46f987511ea2014237fc39107a60f4435d81f5030a0e5c0bd83330ae618bc47281631016232c22d846b08e211cc29493171e3a1f1ca52813b07fa16c46c98675148249cc76687010dfe42741e248e58a26045235dc09301222a5490382d0889306141cb817b07a20f4c35d88df065f112419746bb80d601a447181ff0ffe0e441e9806b030a0e5c0bd81ef113e0f4435d88e5113706fc44d8d0f0cb9226e41481bf0e160f4468786510c32150c44d88408d771aec47288290f91239664a816291c70f441e98391064e238c0c28397057205ea471c3d107a60c9c1c882b92bb122de1fa816d0a51227e22d846b09624c5c294489b90d6199244bc5430f6121e63848d3890eb1e3c494486980de05b4334484180aa3314555862d034a19923e4c62f08f622049c58255294a13523e3c1a50c5a1f162a187af8cba19923d1d3170c6a1e2c27780ed045a1ce209dc13b245d1e2e2188433245d1e2631790228f0f14f4332478591ce32b422484351a9640fc2d493df26de52543cc4783811e024c1828c450ea2220428a4755864e5724440862f0b52187c3758673195a36ba390c16d00051c4e3fc84008d7f3cf428b85ab00263e0c30e45838d5214ac27f859d1dbe27442c145e1803a5ddc45b8f7a8b7719c490e8644898f14e426393d300dd165631081750cd1123e24781c68b232a340df42f785ee0c1436944bd87ee3f82247c6a92ac5106eba58fa686830d04582434f803a1c4c28894a509ad083e36f8854834b18ec328806e825f239c2d3859125da56f2070c8e7091d009e3de802701c204bc31081a504122a540fa86b9041e10bc189834f08350c4e31d86510625106e2d984551b661c9a1a7c42f11ce07bc1de84e30ff212d2107c1a501c204bc3108209152a07d435c87bd041e18ec3289317062701bc19288e71efe21743fc95a6841f061409781a501c218841048a9503ea106c12087cb0d720f64013819f04be1ef4189845b097a16540bd8ddb12fa27fc50385b3069e07b422a81630dfa183c2d685af037e19543348665041e3c5c69584f90c4a21a4763434f8b66239c271834f00264c5c18f8d4e8b67239c31081730cc2079c33485c90751165647381ef09c616540098661080a1bb42d493168b2b07bc47384fd863e353cb3044e38b4e197437644058c42101225ec12f062611cc238845b030a0694070862104122a540fa86b911ce009c120825f0f7a10242148741123615cc1a781ef2afe004c202c1730cc2100443c8668869f239c1a78013065a079c1f9c21109690d3e18f84b30422229417f431381c20694104812f0c422a540fa841b1195084e0c288e707a20e5c193817b1efe1fe428f420f8b5a217c2da85b30cca149c3ce91a503fa0c4a104c1a5025e03843de834f0d7e191433341a581c206941a792570d7d06960d283d3060209040708027033e1c6c10481f524ae2082104c1850666090c12f87cb0f920bf415f817f1a8225ec82f802101b6304a0d2c12f060203843de8183069e082431d8651034a01ba104c2090f7a03840978183069e0c04937820f04260c042af84eb07e605d41188fa70e410fce1a28621080e000c1fa88750c5a23c411893ee841f49bc31083f30426157c00183f510ea18b4330865d0462083c9f6421390820902104c7bd01c204bc0c181f50d72) (ReplayFast.packedGroup 6 0xc9c93c8273149a0ae4a9694711e7a078c30e867301fa145a26ac6190a8a1c5c3d84145807200ec09683d107a60e4421a814489971c546ca4435864e07bc0d788e70a3e4ac415c91df28e21af43aa414580c2002c0a283b286ff1e1428f4213afda38020a2c06101ef00e41e9803b042500e603081ff007604b41e883d3007203dc0f788df040640fc656843506fe13fc26583570e12051426a44cb9d2a226426584f489ff00ec7f0835689ab3f84275944d1b124e9a071c26f0a7a4b3c00186650396038a263c2a128f61fe432d959681ef00e41e988df01ed0aae2a187f881ef01840b1803907a603dc21a82ab0a510dfe31a93a71a090aae80281fe81ef01840ff816310160ecc01d8f23007301840ff8185007604b41e883d301ee2014255880b02c609dc20c81f50e2207fc3e6837f04ee131c3d9828d09aa22040df8039065e0aaa26ac7112c6a01543a782550735131e388887110ce58d402a8e1908af18bc090437f8f6a1ec414688a1055714a42358a1a84ef1c4413b87b50f62219c45087a7112258d4155427784ee50e4258889125a509de388873281ef01840e381ff030a00ec09683d107a60e4422b867101ee1d8c1d3816306fe232c0fa845b08d611c4239852919de09da258c63509d217d44488f0884ef19c40f7825f09aa035433a867b033e243c4da863504ee15cc8aa86e881ab1c2406a827d0dc50dfe3b1816303de07d41c8923f0fa2290452189d1142e23244658c0b0d4e116c1bf852909fe20fc1848283113e12c421e862d00d6131a27fc59b0a421ba410f862f0c1206fa26ac67103de153c33e8679262e067c31096b91ea2129c2e18e3f0b29115e03081c703fe115c1ab806103fe00ec09683d109aa1d8c0b188c9112a10f226ac59f0b3a01840fa8c0b0a5204b41e9803b07a20e441cb83d5004e3a3471988cb1482290c1bf847108e6274450388fd124a26ec29084fb0c1214bc42f879488af01840fa8c0b0a5204b41e981ef038e07fc01d83d1072203dc3b183a702c61c2422b83d5004e3a3471988cb14861a9c22d8a17107e0c24258889f0f4610cc141843d0c7609f4263c665098e1652141c22d04aa0a0a22bc163181614a41cb834b087a23221a5c22d04aa0d2a1cdc62f1e7a0e6a21ec6a70d5206fc317839ba94a1e2444084d4872f1c2c0f7835f0ff20e5c21896b8872f22840f781a5071e14f498b80b700dd0e3e45094bb209e004c31686610cc90d7e4508543043a413c3e3432fa0ee1c4430c84870f62150c2a2853d0ff2004c98b80bc85a3203c3c642739126225407385d084df1c444148896841b1a9c332420391be483446283211de505ae30c87b104ca14f403741219e7a5f9a06ac5c3112622542ca4097a1423bfc4da406182d60f4401d83d30736239c22d90a68077018420c803b0ee610f201dc26f07a60f4409680d5029607d40c2833307220184193841911ce07bc28f97cf0d76496c09083fd041a087c01d8f6308ae0f0c3fc972f0cea138a01dc12d07220f4c1e88061083203540c2833304de0c9c0a5851f2f9e239c35d812107fa083431781bf043e496c204845b03de07d40e3825f238610cc0cb89870a5200144c289af04e61bb42cd80970eba01140b185250e2213e43a8874d048a21ac433929f0cd2180c33a803b0bb63b3410142738d9a216a106c3272f9e496c473851f03de071c75a884d0de24c5c0e885a708fe349414192f9041a00743c1875d02c504860f788e70c6a30e46aa806f03a20482137c39107a204b403080d507a60c9c26c836b11ce07bcbe786350d7630e492d8fe700dd049e09381be83d3220408a803f0c3d070e27f860a82970c9c6a588dd065d04b6aec85ed0309038e00993210925037e087810d0789035603083a6807307d419981ff04be035433c867b007228ec8cc890f1f2e203c4069515136900e6525803881ab1aa42db878103ea07fc4649273028227bc402880f101a1be4294852711422b4c77f854f1c0502ae05588ee816f05b499381a70c5a038c2a2800280c302dc09680d507a202dc1cc95d900c21ef41e9839121224a3c3f587fb16c2037c1fe826f073607a422d87f903861964769886b10ce2204627851516a6343cbf9814b03461b220e1c1c3039a07240e8814b019a068c0d8827d0cd109be1c883d307a2018405b95d907320354848928f01be0ff41ea826f07360f4a137c7eb064e1fe493e8b4b2f9e116c5b087bd081222b45208a3b0c5e263c5a983e10b5e21d2096c7d902d50356465843d016e0e641c883d32bb2116c2358b4b025a1fec0f4843301a904b63bc9736816f018438d83d107a60e440c28333072e05ec09683270fd61fec3f687d903ea07a444f80b707a9037e2748006816f05f40bd825f0f7a098c28f87f90a52105c58593871436233452081b7051e0a4c14888cb1a4e25ec48d89b50f1e24b44a98929044e2b8405b80de826b059c334412d83fe06141cb817b00c20f441e9839103de04b4009831b04de12c422d8f43026a471c120426f830a0b441cb817b00c204b400983d103fe0b64137852908ae11ac09a426f85a21ef40fa8409115a291451d8a4124b60f4c0c2839702f607bc030812d00260b740ff833308664c5c8e385690ac60f547a18e3306fe11cc35386e90c6a18bc10f83fd037e3224494905f1c961c141fa83c502a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f9487083d10837526c1eac6270b82521cab684d111021a9c6ce43d18d32170431385f109de449444e952b069a4f447bc943d0d7d0d3e00686990c52170c1a783d1223a1c2c3f0839d1f4a53cc35388050cd21ecc0cb82cb089d0f4600685c30c521a641ea839d1f4a1a9c334866521c20f421eac34f0b8618a434c88c12c1e106c7d286a70cd20f54332441b8b861c840b6912b26fa19a21a7c00d00720da44438a2b132228a43148699074e126c204839d293613fc67988bd089a054c1f1949b181e106c7a1834e89ff170c0d0819705ae17e224dc3a7001a170c314804b04321a6446088c309fe1fdc22690e10a3a17e436784ed0e6219942a4809313c60a2c360444d8b8619a416b937c873b170c3148699262613fc62191bd224e000a1b4c5c30c521a647f2865521c219a21a7cb5b1652042caa9967e801f05ec29489cd037d0036007800d23821a841ce92f106d22df421d80f322a60d3a1b4c00d23821a84007839d25e203cc1b4843b0c6a42ec1a7844d0bf63d244388fbb2256126c1b787b083b311845b941d7a9c6240499281d71a1e2df20ebc4890916075c0ec43f9979a2dcc5ed8b2b176e0cec37b943e873b003421d949b238210240078521073a236c6d587f10b520464aa68a35120e12241848c5a873b00348e086a106d20e9a1a7c5c30c521a842fc84f50ada4caa16bc003208619a2169c39d05ae2df2006c699001909c61a7854b0122163c528400d801a447444c88c30fb60e9a130c53f0f5d003613082d30c520fe4138800d11b6126a138c26105a621c4a7d889d293618a4433887310de0fe400785210936385c6a587f10fe603d44d592230bf20dec262829504e21d4c4438a29181e53cc68796f5047d126e1ce82d685a7230c6d582d3074d113607986352176044c2fd441ba12e2dca1cec6a92ad90b5e5da8c23176d0b4e998839c84c3003c97885c11fca189c7b480f50be211341308867113a1a4c26284f30aca3ebca7892da84c3003c978844d0b82189c2f88fe501ea3da402588c300fa289c20d801d098a0b5c169869310da2204163828504c253bc049808f0d4e1bfc98c444d9fca03d49638cf31c550fe6007844d1fb10dce68785c286d3470421d85e90fea13bc24d8c010bf107c6444806e82271324513400f8d320c0400780f321763b0c34385c2801f044c7b083010d3214bc44c800f0abe03d4b078c0d087647041b4837303e206fc68785c30a7a1b220f8c5c10c4e17c4444912b0e323e843d88881193652a40f883f88abf1a647f281bf1a1e170c69f85f90d9e44ac332452f99be044e120824308ca208400783c30486495c34a8dab0a5221c44708d011a962362007c6a30226226488e87e1073a003c21d91c106e616fc44441138482044c3f585b88a43042413f8a0d217509fe13f95610485070e35781c2837b07bc31a8c38837306f40dc426b88124c4c244848b0a9e07660ec826a89ff170c27a90e1000619a42af937c89eb170c2fa85f90d9e157c332444b81223cd220dc7fd065701bc77a85f50342230a0f9c19f0b621e04013825f124624a44698a0713ba11bc3cb80530cee0ed203bc07702c63bcc3f9869d0d32236c0f990f10e1222447f0822f0836335c1fb8867249d07ce27a83c900ee058c3228699033e16c477987f30ce2236c3c0815f0786249c4e1832b030a112c45f887303e50cae0cf85b107921e041e1892712ee24a45028529004e097c1a8803920a60cac40291df0352014a195c7f311b621549528323065513d677987f311b6604a03bc73d05f6090c40886fd0c8a1a640cf85b11de60ac43c0802709ea24a44c98a050f2a155c29692570a52118446782930d5a01da27acef30fe6236cc0983c8883308e4207c73924ea0dea17dc16310221e0401386fd04be0bec0bd840f0c8a1a640cf85b124ae14a41a18a05079224a2207c1c707fa1fac7bd80e10bdd0ff60e3875d02bd0bee0e388db0dfa0bec65683290bdd0bee17d819f03de1fc434e8eb50f325ddc333862f0d4e06140e38529280206fa1f1d65b07c62da21eac6850b86583c88e819507a344ac2fc43818c5222f446082d90cca19a46218c62852f150c33240778a520904013879705221e5412f80530a5601dc20791330789087e07a849118be13bc276806f0112095468941cb8cea2ffc348412d8c3214f43dc40c990e6000c33281cb019103f614983e881ef19d484f40618c4210bc13790770ff2004c0b98e82807705b426a8fb302e900e607b80fd00c206fc01c8185066600ec09683d107a60e440f781af0a3e10243c281f5043e19c40d286510c6e0b5416583fd0b5e0e04724972f1d9a1bcc52088b1004e18643dc8c2128720a5c39d815e8703136439d836a843f0f4c01c83d100764ac403083d300720e441e8812d035e07bc07b851f0f0a09cc98b93df08b6239c01d8805060a234c00986a703921bac81083f5043e149ca1c83810de60a5c399815e8703201403083d300720e441e8812d035e07bc07b851f0f0a07d40c28273262e14a400289fb038e03f40df8333125228141c08163103e0f5401387948703140caea83810e8509ce473863b275e138c3fc41e39cda14a207bc06103c603dc29441e380c203f40a2c141037d03f61e883d30072018401d812d0722051421a816301fa1dc420c40fd8c5e147c47381ef086a) (ReplayFast.packedGroup 6 0xe427a83db05a513d65b38cc316a10556388881f0fb6236c1328ef3118a4bcc98941138106044c0aa84c180720d5413f415589ea020c0899257293600344438a2b145234cc4c89463119a53cca10961b0a360554260928e8a37303c92b835517f21a5227ac0830226495c3f588db001a1c247f08ead10e6219c314850f09e912961aa84a489eb526c27a450f872200e4975827e89eb221c5158a29181e343ca798b9f193e20142d88cb4891b05cc3308668822700342468039110e28ac4c88d3302261254aaf846528c6232c24d928f2c360554260c40b15a9044e2468039110e28a451589910106126ca4d927d29e63e9440286a7022619145148c0f145600e446d83810b5a21ac65a411382264b9a24dd257010512565bd8b8517022df4b998b4c891b00340418dab0d2a495c43788670232526c2468495119a1aa4a984495976605045b7448d98ee1d3c1228d0f173e41945b485b1073e3e4a242cba916ba4884595444f8a920fd21bac44f06e9117e2e486550c35113e1198ef287df27f41e489292f6e1bec37c80de87a30804128408387a2020c0ecc1ff02c6202c3df408381060e9c00681d92c7200341f79439089d0fbe38587e111321ee410e904f1de6547c1f7911c889f1c2c3f0873283b3020c1d383d1001a0c040df96391a1e0762226c39f1dcd0f461e8843b970e1de45bc43d188ca0f4220dc66100250f9e074866887c716c481d43db873e0f6c1eac6b1021e1c1a1e8c083001a22641d387e10e16232c40297050f61076638587e106be19140ec838f0a7a4c4a1dfc6d705a73d54050c0a11039020e0418b9717b61de412041d98c52191446141d58cee4d5a041c083074e35445c381d903aa232c0ff8805290a1c24440874f090a09144438c110a3107560068ba9170e07645db93dd119607fc40b8485110e28ac5148c0f012e2dcc545848506765edca0595710d69020e04181d483071954322810d8b921992041c083021a1de45cb410d810620243bc89f48107020c44e800d021a0f4c4438a29181e0e9c3609269272e2204a52951f069a6094ab6851102023ce2086c00d074e060c21f408383aa020c3bc8b7918462e5a041c0830072221c514800d01062f6c5db8ba927ba42845148b871dfa2a2c5ae8c0f14566094199841f28160434ab883e6830710ec44e86c124d25af42878237092220c48d14083874e0efc21d889d290e116c74182d30106060a1dfc3a705a600341a2843b113a060c3fb8cf302da57043d29397068e0dd40778294877318b42ca427b9a961a6413d8d3f0be2219c0cd8a270de213144218f98873b06fc1b9c3011a1d0da619b848c869f097c0138241100e014a195c15908bd0a7e2c685468013002426089ac84eb2204a3f861f0a221b0cb4941d78a7a000c01dc03b02e654b20e2c2550ea10556a7c86a916fa09d45b441138d522df45b4906508161184b35864b07c5039e5a986a9204d020e0b68cf2803b2d5c3b98b4e801b020c00e86350d3200343f58fbb0a35003631a8699001a17d42fd81131f75003692b800d11b603c46a58e171dba0dbc42a4083803a003434c808304860c040aa889901ce14a40e281bf1d862214078960f181a113c77882cb06561c2cb2887b2838b020c00e830102aa039c0e28373053d07160aa889906e618d434c90b90be244ac68786c881cf18d434c8fb9038a06fc2e08ec3110a146c07880e703ae13ca0e2c6350d3207141b9851a838b4d6431a86991f7222641df960f181a4c4c68781c4865744ac88f87b881071a6400e80830b8218d428d83a684d7195413540838d32007431a8083074e0d3ca4d829f0b86343c983429f801a1a6488e8ef10fc21c2c25388990c6a42e419580e7053e0dbc3d9434f8fc2146c07685e7045a1b02135c5c3225a19920ebc2a9111612520e2c53d09ea413c0734083803a18d434c80830a360b4c2e1408385a618a400e86350d320b4c2e185f1225655bc332401d8d32007466f88db24ae07140eb8243001e358c04141c591b61a6400685c11fca189c2cc827b10ce09ac3f588c5034246840e2922921e2169c8a1426b8b82189c13d88670d3217c446d83b9098a1a4a0ebd49b001a49f401c8887145628a46998c0f298e233469386a70106343c48086ad16a62df45da8b69083e59fc57b9015081615fc081802111e5020e2e18380803b1a6400681d706020d3c2e08fe50c4e0da42f8801d224a13bc1ea8899223a1c2c3f0841b065500762e085f1019a00340ff817b0486097c10c803902aa226400e88c30812068404180a70146349c69984f3134209ac778401d82be012c513801d098a3124349888102c61d7c9828268869f00340c2833303fe05ec1218699037e0d8c4c28d0f132218a47a18241074e447438587e108120e7429483e1266638d20ebc699069e0f4444c81d70b823f9431385f1074e447438587e1224a13bc0d0806f08370b2c3dc8cf70a8d075e1e8834f0d320e9c88e84090fc21c2c0068039110e28ac4c8889903ae49f4a4d94f31a1e201499a8b6883af00e44438a331a6242c451a89071452292c51589d5081222649898c250a9e075c9749325261a153c1ec87810b6e3e5c354899b100a0bc416897212bea26dc388899d1b521ec21e8c34f001a1a641d382d30b823f9431385f109de0f44989841a87a30d3c1d382d3001a)) (q (ReplayFast.packedGroup 6 0x25ac06680d9165618bc3c496931add02a6235873d181e59ac7ff84490e061c1412290f724e2144405482dd1c810d661d3800d1d2a237c21f835907322d6c80c8b4a87330e9c1aa86c086b32d745cc83550efe2d121aac7e7001904e6006807d074e2a5431482df10ce21bc46f843f02722edc5b9835508d61aa41cc88d3100a1d343a784f9048a3d3472c8518827300341d38a950c52237c21f8e9502710d560068a950c5221cc46f843f176e2d745b986a9088a0d54bbb84911de641a411c946486ab00343fb87f500ce188c83442c1936a23fc16088ee80f301e41e88ffe8583003424088a701a64b2c1ad82c108590d4e3b98b96869359bc5d3434396a216bc5a942218442003216fc5b11ecd013e5a88b530d52013a144d1770cc904e6144901929be1aa45da407d8d32003446f81390b82189c2f8807d09de18e40c4ccf31ef501f634c81390b82189c2f88fe5001a237c74d8da500fa0624313888105be53c412742df83de161a127c88109a2189c2e08d9c80fb1a6409c800d11be3a6c6d292f100fa0626a898c7880fb189c2e08699001a5ddc03e931f10ce17c427985110d2504e60c4800d11be1a6474d8da5049e04e400a8341007249f41a19513051104e609c824f831200346d288df0d323a6c1278015007249f41a082df06872dcc5db8b2b08d644021a0c00d152a21c474942d3aa2e393a00ac0150019093e0c4800d11be1a6474d8da5049e0d041a182d320320d0e3b68b6c868349f401c8bcd17b62dcc5db86f708d61aa42db96551f26234c195c4f9048a56a2127c189001a369446f86991d364c7c222808d10e64f547df824f05bf0a2480c82d382822ed2144cb711c962da2127cb7308d60fe20c4c00d11be1a6474d8da50c52170c3bd8a951b1e0b64b898cad0f6e1cb20add0610f2d05661a28295110504ae2d88ca30bb6137c2ee896307c627544ec833b02b225144dc82890255044640f811082b3218c52b803482270914088c881271503f61fd8a62819f342c53b408389c2136c1a0883280c716c433b976680a7453c5d940438f1e0f82010c2b30911003604188db019e0c0401088990fb6003445e80630c89003644c8dab030a0ccc01c8781001a067c121815f06b2058c37a92570a52102c16985b1265e24a44328f6b0086183c40c89511326260412782df07c2123c759815b022234d44b689348043033c180800d033e090c12f808311b6009c120807700421fac92b84c1117a14a41e4886f0c5216c407e816300161bf41a981e3079e24a413486ad12ee28144b2805320a6061207ec00d033e236c3f58077117a18a42d888c50812495c294824304be43c42528217030a3acc4bb898f134e59ac1958f0707c21c14381815b051e1e4c0c486ab15d10086067802101cf0ff40b14021819e057c1e18241004e0c04006819f0486097c041873d093614a41e48021037e044c2d889d9124e2194494898512ee265c50280e71b56061401c840b20a6508c1958ddb00a6056c40a857681cf0f0c120819f0b6224a4502888102be009c121825f10de071c3bb82691a7241c4009847d02f604241a18aef1ed500861e485290b5e27644938865125626144bb8997137a039c34a81850072102c6f78af720a62aeca1183e1004243141488f371289039e2d783c90a52097c35481e30692205440b840d051e1e441da86530cee056456740cf8106033c07e852106aa018e44c8dab0fb6236c92b870b190222f40318ef101ce3bca1aacfd90106033c29080fd113236ac01c8781106e495ca4d927d06aa00e46474355981e0d54a79873f070d0d6644c87db103e1c443d9806391b6018c3a38a9a86ab303c0518155a3ae284a07ec08309ce130406780fd0a42126ca4d88db001a05545358b7b170a04645b18b830b6236acb32833b0ed2204437e9621169a102443289291f2625dc829881906b200844cb8a05049e140402941558106139c26087eb019e03f4290849b001a0d54443949b1456055469986f329e61cd4b0d8de1251d0d5604184e70fd60d546d5886f2d3d139e07e8083019e148424d800d09ea00e49e484e689eb020c6d584f5073e0462290c8db0a3b191428dc5c9070319541c044f581fa4f2424d8083001a1a54273c887293628aca3194f30b625aa4b0d40fd8936526c0678083110203f426084a524fa221c24fca290597303ca7989c1070d03f6089800d059600e407e888687b72e8c3b98b8c81fb49f401c88810e7a20dc5148c0f2486475c50980fd16f62e045b18b4d0b6257ea165c113001a36ac08c8881073e221c07ec39f145628a460794f31f4a349c051880501fa217c4308cb481fb03f42d889d90676060e5b2877316d903f64c88ba716ce205c19d857f13b2127c32580fc8227220446d86290d2a19142e48655030619a416584cd022651fa165cef11eb105565159463119616c4b0f928e822718943178f16819f020c46d811311321f6c6d580cf24ae1c2c64088bd1de23bcc32282cb01cf0b5467b87b909ce151a067c083022622646d5803902aa221c24d8083113236ac5158d33001a00e493e94c72936349c16980e71a1e2e7c5d985b1019d0b4e46d864500c505560418113113236ac01c87db0f0220dc006873d103e1c443d9828d02aa526c443927d007228ac5148991181e53cc69382d316f60efc5be42d3a4fa) (ReplayFast.packedGroup 6 0x1cc03e8445152a21cc437817b002a3bcc45a8418802b018c039807d04d200340f98e9511be00040ff8a95087e0f243148015033e16c43b281630a52552c0df81c7008e0e8423584ab10ce21c4bbb87f519e607b42c58139019a0f7408088d30d4e189437685130b5501ce0068001088a07cc54a887310de1facbbb8ef3064a08e41d7840e800300340f98a950c52237c21f8e9500c6120403b8699068209ec5718f7b00fa07fc0c487bd19e6097c1348185048214a40e3817b037e05f425580470b6e160c35483ad066a01cc381870511a611bc236800112364c2c8b6427b83e601dc1a08699001a2a54438886f00c63e2a03bc07700fa07fc03181e384d21df40e34077801a07cc74a8a9500c6078c120827b00ee43c4b318353303208ea0f1c1f3001a1fac54a886711be10fc03181e32c1a0a8c060814b06a5078e00681f30fd62a54433806303c6052c1888b370ece2d02188c06303e6003454a88670fd6052c1bf41e3801a078c0f781f30fd62a54314886710de3a5403185e11ef61e6475a86a70c5e0b7c060837f16862cdc59d86b31681078e00688df03e610fc3f58a950c52018c10883b1118a3dec18883532c1a003446f81f30fd6018c10883b1118a102421f927d00722a543148e9507022d0c5988b39162a16c406c81e2876307cc3f5800d11be10fc81f8ef30a620c940f386e109664dbc23f4381801a237c0f987eb152a18a44628f7b06220d4c1bfc76906eb1dfc5ca4353801a07cc3f58f7b0b52237c462948f10ba3cf4254879883c71a948d886fd03c50c462d481b305da3ad40f384a910b218f217dcb1929562da2169c3b1096d07ce0f9815f00c6091a13cc0d90e5108863fc801303ce12d20f9c0631501078e4468b4082970a8c6cf8fe080cf019c120409da9662cc2046c8151191019e0b1800b0dfa07ca031c31105f60c4492b83110296012c04e806300ce02349848bb0813b003446e84451b56015c45984a30502079c6a5936f240d023604686a90b6e0884188800d00c6052c19388dd24fa078c13c8ed1013a13e412287511f6e201434f81e711a6492c22d85a9195a12da13cd27d007209e4a0c8b6c84f309e437b82d3164909e61698b28813b49f401c85b70152276404e945e83c74f24b808cc08297003446e81e2813b26147ff408d82960c42033c00d0622237403181bf013a057c1e1808d033e16bc3b8816300ce0dac0c28333125632ac67f817b03c707bc1bf8328811b0c44006809d00c606fc46e8cdd10de219c44e86290a521aa4235835302c6023401c81e315de09e21a9c73d0622003404e827a86230e9c031807d037e003418884ab11be2a5421f86290e8a14a2188c3a71d2a0032169c46b05a50a4e0df817b02160ccc0cf80d90b5e27644328d0702b6273c4c081b908d6426c863835b056e031a054c6a90621018e054829300c60bee00688dd13610a4e00688dd088a0eec4598057094634dc6a5887306ea2312031c06301520884b0b827b801a0bec120414b801a2374314877b0fe6352c3378d8680c702a400688dd00c61a6431385c104f6492c2d48f7a80c70e041ed80a9001a052c01c829311ba0d4c53f8bcb164a46345ab8b9301b2495c5b683cf0b76146c23580a9001a22042d8834f0de6018c8388f3c869f21947c98981069d018e00680a9079e03642d885df09b62204379870520e234e400981e700c50d4e1c080a90296003414988dd06a614720a5c00d02960f1c21a43e38ff212da031c0d90b62003423583cf0bbe018c2dd84e10a461e641ee869f02061d3c475824510663ffc209828f1d5d0f3e4e189cb181e26047ff834f9ace09141a74353807216c41a98773169e13dc199872886a71bdc1a9438181520a4c0af819f06d60f0c00680a90526090403b8027030a237401c833324aa14a423583cd0b5a16c41c043cd92463e4c4fc82450e560d3e10b81328527003446e881f0fb649e2054c00d015211141498a9510e62c1a149c0a900ce01f407342038ee2058a033c00d11be0eec222806719065ddc4398374815301f40ff8263001a061446f83cf0e362a5474a843f0c52009c12084ab0a520cd40c4819f0b6202a40b186fd125221940f9815b140a260435586ad05260a44147834f136a0f3485140a9879e062403e800d11be10fc2948a950c52219c4378e95030a00e410180a88313189c0c440a982f60cd4120825f04c6067c6d385b101b202a44b54203801a2a543178202879f01f40af81ff0ede071a1dac4ed01d10e6638285ca870713842f1435989da449a1aac70b098e150c10e4349a00a3ffc755833b08d60e0a14bc2970cd205cc00942c19e2e0fc2043c5c90cca19a4043947680e322043888f8f10f6144403842038582003481f88b504050b0600681ef152a21bc46f86f10dd616249434189801a2a5443888df0d3217c42c584ef0311005e1de81ef002d01f600683a71d2a01f4a4288df087e302c5b9876116dd04e60068355088a2a54433886f11be0d1c92785130c224a1c376407d82721cf400683a7152a18a4433886f11be10fc74a807d06b20d44199803907320fec4438a2b1452328c607834929be16c403186ab0d5a276416091650afe257403c42c1866616c44ec8d3306a200e45b890150e0a475c160439986a200e41998a8b17522f6c5b98b990b621b043bf93970152))) (q (q (ReplayFast.packedGroup 6 0x116c18884b7080a2e5c0f68f6308a908160008541040a0e1a0c4c6e720421bac28885a903da13cc6c185fa811b2a040c4808d00022f449f98bcd001a04fc2e08627067206ec7b7413f97621aa4ab4408d950206245e6801d00022f440068279027e2ec4983862706722f2c443800117a228ac5148cd9181e3d5c4559135083e2a1433c97d30d56023209fc00111ce2f4413c86a9110e3dbc514840914960ca409f41898312221a188c6f711ce0c9c625879b100a0a347a28d8b262e17620c4c077003a348c18881888673408c440881f207258d426593631e7a4a8c30f41898ee629bc1974115865e04540c4432f8e462de2188c077003a2a045158cd9233228a46078773074e3d5c19388e704f222ac4568679081229bc57d890f1066107c54289b50ae61aac3fc88c9096e201457e81ed25623d8c5cb42f1949616dc3548f971912266c7a380a08573000437742b7817a004a11cc8810af506e652585b7047206e468742a581462bf496f8e7e85474a8c0e941358cc204d2149c5a704f707b403e42798f7a06ec139c81f25610556235924302a908e608a8afd1f2d080e18f8012822b292c2db8d0f1f2e266c76f82f10141003600683a6820b348c391403187fe565c4368ccd1e3d0036018815f001a080a02ec4290cfe036cbc94049885219fc06d918e807705b47b1803a808b10241104031ac2e0036018819f030a0034022836b06660004317888103ea07cc1348115047200fc1e181370cea5fda022c0010062067c0df85af030a057c0fa825f001a09cc0e3836b00720ccc0f98269008a0c041218d29057e2c4470d8ecd23361be411280490209011600081850666207c0fa88e703de0c9c1e3851f06524bcc15c889f10b61fe402e859b0a5201140028985135e0e1c292824509f2436a139c039000200c41e18027033e06fc2d7818502be07d412f800d06d607cc134833316225cbc121867511ce07bc19383c70a3e0ca4139889f262e0f3429441f3838e04963bb815e806300040928bad16a200e45d188871456348c0028b67006200045d68a730e921c8c5bd4125824a00340f98a810473220440f963509960e6a0f9c01d007200a40f98bb119c65b3c1ea8887145628a46518cd91a66303c85091e9226e107cbe941f38052007401c8125103e003407e88871456336461491991a4628a40c088e715020ca493c84092f19072e4438a291496266c1334181830206263918b7c8303292c60785af19c642844cd890f083e26d2092c00d00720494014862f1102048c41b8a81022a00fc09b8139910e03f40578a2a826f19542e4861e824b00a400e800d150206ec7b7840908421254039c3c7035d00a6000807317a1003600080291102003412f81f502be06140cf817b01b20494388881f038e00e46a08777048609a447384cb24f211eca5287bd20120e52092c001001a05ec0cf815f004e061401481f5038e1ddc134825f01b235041218039048222040e583950caa172409286711bce352474f41258c420c9c47386650cd216cc5008d471f3605d2006c3db0002007401c8029001a1c4440f812517a22c948c680d9152248844438b81082e28ac5b68ca311420f2c13284831f8a069432a85c90cca15141dc41258052003400e8077009e1c4444080d9007203f44438a2b194633646998483233230a486386190b9221ec19889050e3a09e42da8add09ca20cc33e85e2801b000400e8039001a29fc5e88bcb164a06ec06c8887035a3dbc0d88a2b1452109c2148cd91a66280c60788f513e2359c542841f122e20cc57e896f11920604229400d803a00e403b81bb01fa221c7b78a2b084e10a466c88f50cfa20cc006804f8ee62c72014c001007200a40fa815f030a067c0bd81bf1cde090c473804f103e1e84134832724f2216c7b1836b0b4e07b403e91b30a5101f621983e2809f0ccc0cf81bf0b5e05ec0af802704820f0c14989d91a0e231c6184029800200e4027802914e62e8c58f8bad173e34444438b7b145600145b3874900631dd459c40298002013c01c802914fe00c45e840298002013c39e8029007201dc07e8887145628a466c8d33181e292c614919900fa036409283331ace04dc38e922a80fb2c84671807c824b239c01c8887145633648cc8c291452292c60780fd103e2a0493c87bd0ee622ac5c7867d00fb5b3c542812480ef0004039c7731739013e39e80290072298c5ab8b51162e2d4c1a1810b1cb6221c1ea870709f228a402786a7181e53fc5a58073169a55dc86d8245061901ce388881f04ca0694473832f111e0ea2014c001007200a40398a7317462e9c58f8bad173e1f0c3ba8b39035a2d9c6888749092901ce01c8073037600e47b780fd110e109c2148a2b19b223d433e883300ee00c65928bb10b5e042c0184077801a2ca4b998b20801b221c5158d33194603648638add0bbe0a94006407380022f44a448b2f28ce0ccc13c4029800200e45b08a6316ae42545ad8b51162e2d4c1a180290376042c671935d09023dbc443922b1cb628ac19d833f067a280c2158773056e14243cd40638a0e2d8a014c00107a6221c5198d31216228a45158cd916c22d345ab8b5b16a22d4c83a8efd2142382200bc62102e616cc8d381a4802b00045b081b116a1003613c935d066e0ce4014400180c6003446f800100e6005c0f9800d0002) (ReplayFast.packedGroup 6 0x8217fc53f0a810276003889524cd018e0538637001a189c8ad8655293604d41558895013a018c22442ab8ff6066c42641358c6e189c892865522b6170c93394c11e42021a053c00d014e0aac17f852903ea06140b181c7037e00144c285ef11ce18dc09a824127b653fc353902102f50bfe17f854184720fea155c637055601f42a042ff801a0bfc2a084010139150647380a70c6e170c31083530a6a004c18f827b0ff21fec0bb8e3f24ce084425c84b30f164c5c37286d109de15c429c83b88a6b18dc2e185a70cba4bb433287fb0a6a04ba200c53f110d0bfe31b800d026a221c03e853f080101f619380e111ce4c5c17f87fb03da138c03e453f94560014b6541ad835a586c668413581c218dc2e1870b0c32080c09a966c84071f64101453199b2303c297cf57226a1496290841f150a2bf47f1891a8a431d0463488328a3b502c35a451b92622a9c285450981b21da458a44c3881600145b342b7994619d46e980ae849b2b741268d2a854f00eca9e88a10f661ec40b584d5054e150c21982b68933188401d83f10a8a150c1a6871288032d645a5901716b5092e125817e86af22843ec870b11920d5c466422382ee088a1d8cb5b2aa6141c5c243678d1201ba1abd72108b6201413280bb047612647de834d08661002111c7d90446224c1a642398ece0c42111c7d91d462254076418982da188434482d68063170431583671f125eea006c51b06ae06140fa800d00620bf412f81f502be090c41b82230a520c0419984c3057e009c1e18929180e3adc46685ad19b217fc0df8627047100c61ab818502be0034473824706660ec42948293070200c41e1818902f606fc08580a887630d5c47383b10a1206fa28dc35701cd130e12f81f51a8203340bf82450e22207c261826510d622049a981bf0a3334440bd4225908e1ba2111c335000a11844d088cd1b22232c70d8a591c3e0b941118225105913ce96981ef037a4c5c03784ad27662fd21d8c357030a0e240064031801a13443fc88810c4e17041c09023076200c430f86970d3613cc6c185f687630c9c79e83b11b2d14261ab81f5030a00144c28881001a189c2e08eab1ffe0404122861f02663cf4a188dad18910ec62d486d4806335d437586e703da079c2d48013262e01bc14c8030859b100c870915a83130d5c0c481bf001a18dc2e18185064e0e24294835323be11547a2885b0762169c16687f91b16004a1c4c333064e07d4002846b130a0e1c1c48c35048a04040bd81330c6a06f490691a11add06260068189014d124e45087110b8618dc1a985011af2004c3fc8aaf0925140630c87c48527207c473832724f2216c1498f6285a7239c969832508620b4a0c4c88111ce003431386370caa117c0c4813689270a9c2498545201111d612b882b08ea0a9c55b44f595fa3e0448d400180021612273c0010d191396000866c87d700041f544df80024f5a26dc0011e511306000865e81f3000407c44a980026102252c00128cd128e000963089370004a3a44958002553a247c0012f09123600096b288fb0004971446f800256e2236c0012821116600091ea88a30004a56444f80025232224c0012e8911160008ee4887f00048e1443580021ffa216c00115250a1e0008286885700045ef41f5800207d220cc0011715103e0008b60881b0004597440b80022eb21fec00117c50fee0008bd887f300045dd43e3800211421e6c00108b10ec60008800875b00045a441db80022dda052c8a10c6e029414b85450a7a0a9c1d840a58b8618dc30c866480b333646df8c070ab600144ea8d33145228d46918a4b120e141c84c8efd187a26d448d89b713b6277c4a487d700b20294161868103b65fc44ce40318062100c78b8f20867b239c1d642ab8c42170c01d83cd0556000a053c63711ce189c19e86550dd61b9c81081ed0b4e342428b80a70bf50f3645081d700764c5cacb840105420d3403785450d12000a0ebc6210d161f740eb43cb80761004a1e87f90c66150c1f843b1869a53621d6d3e51c0216a415393171ad10e562358a648703239c19481bd262d0d5e00e9616867b189c31b865508be408443380868407239ca96885310aa169c1014339abde01ba00ec35700390c460008b9c811b188419c4077914222048119635069a3cf4009861f25460aa49db401d811a0c4403b8bcd00022f449f9801d001a18dc4438f6f14561ef40dd8005067a2db219cc26f27d501de188833900ed0dfea4d8063910e03f45158d23000a018a19cc01d110e03f46918773065d09ae313826a85670c7436940b98c4e0ce2056c0010cbe51d202dc00117162a4c5bb948d066a102c71a8e671a4e02b4b2e8a5909160b9470f8971062a016402d80b9217a0aca1a9c62109190cf6310881f04de135483b848708360ee2188c08d003a2a041888bcd001a170c31b88e7067a0004006863717a209e4473918d064e29fc2ea8bb1110e3dbc0d68a2b145210242138b6d19b2303c90688ab164a29e4552810b08b6153c1c58405096e091422a81ed2fca04ca188ca81011a007418883a6868315143dd431180ee003431b85c311ce09e4188833d9102195426886270672408c09b81e90dce3c5c2d4844e862318dc2ea8773171e221c1998a6f11ce0c9c5158a2919b2280c6079199115622b457d8409154a0ca42a98b1d186a)) (q (ReplayFast.packedGroup 6 0x382c2ad89e081e311845a9840f14c62d4467188871ede28ac5148a350c02328c66c890701e2382c742410196a62d2c006805916b6040458b807f80fe221a078ca4b081e0eac5a98a6316a20d0c078410196a6103c531800d02022d441a18887075628ac5148ca319b2292c078d1e9133640dc1334095801a1c242fe807b162e221c5148c0f169649f423591d70725018e84085c30c6e18d400385f51f4e499c0788fde80b700840318837012a016c3bf8310812b0084031837e80f71724440862f0129018e006805900c601ec21683f903b609342058311040a10343bf83ad08b20f3c617848d08a2105420984e10d05081603d800d00c601640ed824d08160c44252818b021f0c440ed8335001a016421583f9085a239c38d82630652116420491ab054e26144e782051d563b7c122810f0266085c7598977131e59ac38184ce854f0cd469989912ae2502c75983e111f20ad4988424d87f2239c0068709210218dc188807d081a1dfc1d6966d03da53fc271898b12a2093435386611f82477c00984f929a5093631b88e721021c24b3681ed09c60c9c2e181c310ce13fc3348665096e059c2668ed283871c24b3690710026059c1fa980300aa3bac6a2407f9452303ca7f407d8c6e170c47381ef2042001c253926709c619847d38515040e3eda03dccaf00fa018c00680591946336400284c3019e30a45b893d916d227c489a8833039601ec03f84f480fb32bc00686370b86018c6998005190e2d94443927d00fa0212080c6370b86239c81080070cc2115203eca2916d23bfc5258c0f16ca01645b8908111ce1c24193966d013a05f40f68b1928be0d8c1c581c3048a13d4796874119a1018e00680590e12220432a85c900fa076c188806312ee303c7558fff0efe040412283ad0c4a4e2c07081330a2260148ef8235045a05c40d283f480c7003418888e700c6102c3848d390b9222043bf83ad064e41c4009845703ce103426d8ddb042e102425b80511db1062e3bf83ac82b7221c5148c0f150a107c703407d80fa32ba04ad2a7007e04da03ec00d11ce018c38485fd1a6600145b288871452303c542841f1c0e116c03e80858efe2cca03ec8e701c20c9cb36851f03da3724bcf40638caa220431b90210c4e456c81181370dd653040f68e2280b324c43ec8a4d01090086010805903ea097c0c28163033e01f41218063037e16bc0fc406380b207d403e82fd0486058c0c280630c4200342fe86550b920c0c120802700161bf46038095148626845038a59119623243ca846705fd01f602c816300c60034153807d0cad025666c8a0311561e5433887ac80b301d4010815b00b202540c58a8307f62f4c5c18ba51766108467188871ede28ac5148d230f9633648508a4f0a0d062e0c5840b07f20934215418b83160ac44438a2b1a46328c067872285632df45c2824d8dfa5b3a0c5c83714e62dec5cf8ba7110e10845158a3519b2241c6038dbf226a426461e8efd0ab602044f0897503161da4171409582b602540c0ca8307f62e0c082c105110d025611c805902b6018c1ec80211e16221c2fe8a2b19b230a451a8907146227fc5018d331a46557c0c08421180e30f452c83611c0e24941d888c70af215f437e91350e8202543ce41819452557c5158cd91852303c51889ff14d62e14a108333083e27c489a8a1d15ca0934419405982b6018c310800d0e161f6401d835f06aa004c02c8a8307f62e0c4438dd71a4619c4283835308b654f43164059801a018c0ad8303004208e43c0871b00b2221c1898a2b19b230a465180cf1a4628a43ec835f0c421c2c1aa80130cc200ec13e8669034a0ac40c04059906e29cc5bd8b9f00b2221a1aac82319510c4e4438a2b1a46328c06787230ed22cd202cc05914550c0e3ec803b0e16188432a85c90cd20fc432881a50a8a05ac150834d100a4a820adc063001a0a9c03e815b05cf0dd45a0415b801a018c153815a85571da459c42a78c421c2c3ec803b06be1fe4153953d2a5a18b41a9863b051f0d540d2415ba01e01f6070807d262e19443fd831280c7008403181f504be06140b1819f0a520cd400289cf13f604d40e382ab037e16bc2818edf00920c0c120802700161bf4695815b124e0b9c14789c31bca3a2c48743038c3200343ec870b11ce11ac465880524f21ecc3d88aa728721ce217fc57912490aae2fe81850a5207d40d6c005130a0cd42358c0b24863d54703413583ea00144d08417066a097c121805d1612118471a8a590916349c40d898280c701d441b80630802103c02d82630891018e03a80630a81029e025840d1bba0a12031c0630042029c4438a2b000a5832053c8e7001a0c9c05387bd0ff607b40d68886814f0c9c4739279106a0c14181851f0096221c1428a2b042e34cc261800524fa241458c407580ea2d62031c021001a18643ec870b2ebe43ea010c00d014e00841218063026a002c664406383ea090c006818504be14a419a84611c36085c71a857500150086053800d0042018c09a86210c6e170c0bb955f1c7e1a9c933866906b20ee209ac0630c6e170c1a9870b0fb254b40bb84d52011018e31b85c30c4e456c32a8063026a0aacac1813a80c7188431b86270caa021a010c0a700c6221c5158a3519b2264448382ff14c6103c5a68b4b16a65414a8388ad1dfa1184538855b0c02) (q (ReplayFast.packedGroup 6 0xc94109801280cb0154010806508ee026c0788541001a0cb441b8887145628cc69890b101d60aac5d240eb994603ac241413788ee079c47385a9026b4c5c1f940f18d7a079c473862f022e572437581d30b520664272409b8d7a079c473862718721bac30992cc80cb150402a8021001a026c07888871456328c02d8b2700ca2e9202dc0b300b50476a9688e700261fe418f827b0ff60cf202dc8871456328c02d8509090503c647381ef09fa03ea059c8370e9219d42d88887196228ac01280ea813717f4473800d260e189c3c5809b01661a6c96987fb064a047403e86e127ca2014465845b01e1047647381ef2f9e55fc25b80131e7a1272059c5fd260e189c3c588e71aea283c00987f9063e57ac078409b8bfa4c1c313878b11ce0e0419380311aea449450787f904f60d3428b90e11a9a48a202dc74905550156010883700b607d412f818502c614a419a8005082e26144d08055048638d42308e1b10361224059809b12e20c1c18a405580b614a40fa8185000a273c0b18055004200340e3859103ce239c0fa8005130a0cd40b186bd026a036c31795c9022e047437585a9064e19cc27241358d7a079c4738163011e189c61c86eb0d364b4c7f9832504d2019e3fd966d0e1620d202ac021001a016c0fa825f030a058c2948335000a105c4d0805507c6090c09a84611cce028c71a819f1a1e34a470d9375091202cc00581bf019a085c0c383091c3e20cc3ec893b05b619e4146893280ab0034010818503ea105c19a816300aa067c33a8066823b3fcc13440db833e07d4859817a80ab00840c281c703ea00144e781630b22239c0068021030a00c431385c103ea105c19a816322b617c48928d75019a13bc28b854706b601544be897712f60904013800b140e290437e966b0f2a190c458406784060904013800b00ce1bf432440318c4e4b4c192869b0ff6080c42e88551efe20d401886e121820c1402584b92dd60a141084031a5a600c4ac1889310ba3dfcb4986c71a121872049c69b18b101f610884ba80b701d4200854080ab004c38587d92a5a52ec3da886726424712010c00d004201540fa825f030a016c04a807d04ce018e0df85190485016e02a818503ea003401087090a520cd400284171342016c0d481c700c619c431b8651033e1fec08e81bf139241f42d780d301b604dc12183b308c236440498e66826f07d42948417066a097c02c8027048222c45208a3b1d9a417c494898f1d160e6208ec637033e06940fa8005130a097c440807b023a05ec36d86d916122174192824280c7008402a81f5030a14a4002898500c605ec02d813729fe06fa09bc66103ea06142948005130a105c19a825f001a1c2444085c9023a189c0cf80d916120d6c121897711ce01640f3898f0dda3c1c2d4846b02a617acc0283f4823b580c09b406380aa0034010818500b606a40fa8529000a268419a8709024601ec03181bf033e16bc024811d048611846c88e67012638d208ec00d0e1201ec08e81e500c61984047809103ea06142948005130a239c02c82ed0b523ffc12281131086059c43381c31ff5059e334866502ce0724a1c93f700dd044e9c5875110ce0a2202dc05503ea061429480051342105c19a825f001a008402d86370ca2067c3fd845504860ecc02e846114b236447338b0901274dd470f8e2c80b700848ef805503ea06140028985001a016c0bd94ff1ffe044c0df405b80aa00848ef81f5030a00144e78985001a1c2403d8063037e04740cf85af1ffe09147db938b09f245dc433820d0c09015600680210e12016c310809500aa19840b9811d06a60fc431b82b080ab099c04a91df023a015431b8651034a03543fd8093054e004a08ec86b0c5a170c6d6816a80ab012c8ef807d012a1884384811d0026093410c82b50a360b8c102816d0e4213fc02a886d28790b8e31086690cca05b4b3c42b584ae5f0a08ec6210e12169c32e811d0cd242040b68cbf00dd099e04a86210e12018c133808f0cc205cc0b5835307e20ac63288ec682d709f40b5426780c6477c06a80930026099c1268651034a1fec153c31910aa1b7c42b426790d63e6c316424da3be1c2400980d500fa0254310811d040a05b4390805522ee21b43a88ed31fb6101a102c7090ff61b4c17b82f906320bcc43683cd07fd024e04a87090126169c32e816b023a32fc0d2416b8e1221ac7fd411d8c421c24334866502da3b1a06ad1df012a188413e80d50026095c4528fb70ff645dc328872081ab169c32e80d51146069206ac62101aa19a40b687fa80fb025403e820502ba079c330847702e6005c0e9811d0699057647391df02ba07b40b5420591ce025438481ef02ba081431d836d034908160b9866106a60bb41fa886b28b201520aec8e723be05740b5c7fb10a621542d48e5c82bb239c328843309c60572080c8e701c24c5c194407d91ce025431090810b8618dc03e8535262e0d4c3fc91df0026026418f80f1842212ca04ac6210e12220432a85c91a72025430380f102e60d4c2b08651103e1f640b540f18e12196443e4095812a1c2469c85c90caa22043109071002605cc1a983f10ca20694a1c87fb2f5502562e488810c4218dc31395250be1016e010800d0e3620dc02d8a63081e2d2c04a8101169a541423080f10baa221c7b78a2b146a180466c89072a0e) (ReplayFast.packedGroup 6 0x8401891df11ce420438484e9064e59b493c885b0d3607b43de85a7002618f413d8257109a49f47db81330aaa13e410b85f9019a0114032406b8a520e240df406587ca0faa022ca2b145234cc5258db51e9a2d4a018d1df11ce00c44358f51000e57ba018d1df0e121d3401885930c7900c631a81ef11ce4ab46aa80550b4e1964b754015801a002c0108031008a01d404180152082019407e830100d607d2032c00d00160084018804500ea020c00a8881153241040478709106e221c5158a331a4634c48588065100a1d3c8658c5680cb232c26080eb00c90056006800b004200c402280750106005407e830103ea0614035c24302f6067c1998be8802b003400580210062011403a80830d7a012c04982190c8e023c38488871456348c66c8d3300d61ef43ec87fb0fda3d740f08015100a2114053828b0e6209c200ac165110e28a460794a5110211ec3a7834d2546107412281d3019a068422d8015013e48e408c406b8096086432394a5110201ac402881f014e144476c86251e2e22447d38ef7042e100c26d84090be601945a840a7a94a0d34951816f083a03fc0cd948080d72204384847b0e9e132c1a6816f13ca4a8c20e80ff00d613c47f04093801a002c0108031008a01d404180930137061406d85288127220438488871452303c1b7874f048a526c93e838681071af404788810e1218bc0f28117073618749cb8051009a081c0a4938b138e068c11286ea80eb003443c88810e12477c0098f4b1f3611ec83882f9001a1c2403a87ed09e2403203ac00d00b712f442b404590f2220438490810b82189c8118045011e1af422b861f009608640e681c12546191c28d80550236082c117887b25a624ec03784e703420b3202ac7091f4e024c42640458c4e408c43c88810e12477c0098c451f3641c428d80452a3e139c02a805b0ff61fbc9b9893a80b7220438489a505f241c43a782f51f4e215c11d82d50dbe0b3202ac88110f23e6c022951f0e12004c17c91df0b82001c369855c808b220443c8f9b23be189c81185c10e1202fc062893b22b6187c3638cbe8063003400588790042239c0188055011e016c03a819f02f607d40c28675216603642948483065a3b3428d8a41004e084402288b080eb008403a800a80b7026c02d4075801a00c4240871b106e01d4531840f169e2d4433a85b1110e32c46ea8a2b145206346518cd9015e176c74588ab15f20b140418dc50e0a3a1203ac00d00aa1af40f3808f0062239c43c80750ff20cb40788a990a3615341088221081210cc98b85a9289a029c3fd8758814f3754051c18b062101d600680550d7a079c0d4803111021c2441b805900ce10b40ed8311081610ac03a87fb02fa026c2068459031603642d8833509020d3c1e787030e0a17742ef86710a463bac1ee874f020609144798fff129a262c0ee8aea81371fb435e808f11021c243c4862f255a0e6c27888431b1a1d3c26590ca80eb003402a883711ce00c40338311081616c40ed833500b210ac216873d00b6103406c8075130a1dfc1d69279064e1164402967f070e0d3c1e788d30206091438187050bba19040538e4112ee0a444c783e880eb03646518d330bbe3a5c482406791aa221c533807516cd016e35e81e7011e239c440862f07361bac9cb814a80ab00c4473887911021c240098f4b1f3660dc83883f7201900c6473887911021c2484085c10062477c0098c450e9e0c7c83882f5000e084425140318c4e170447388810e12079c35e86eb0c3e4b4c04981cd2dd5002e010800d00b607d40c281630062090c17e800b00aa097c12181f5030a06fc2db81f880ab1c2c0b1825f03ea01540cf85b103f1015612f81f50c4e092c0a182690d2e1a6cb36400b82c6097c0fa8241004e002c37e8c071486281c2ab88130f2a028c748914f05d214b431f857f06d21922018c05b02c606140fa80550042003401881bf0d52019c0cf8675038e294c06c809b02f5019e02d803102c6015400681c7025e071c0b180670bdd00c602d8163030a0154010800d038e00c40cf811d02f603640658203025f0cb42f740cb83ea120c4e18c470b62058c12f8241004e002c37e8151124e1e542138429066e032a08ec1c7013704042f74031801a0154473809b0062189c2e0878b0136239c8ad8d750be2004c3fc84ef063e57ac13d9581059901d60758a2a80b7016c03a40b38efe2d0202dc05b01660602070c8871a460afa059c05b047202cc3b38a6f08ca31fc0bf40b38ece2de2032cb7b14e61c8a02dc07500aa008441b80650a82016c4438a2b1452292c059812f01c22a3453782b71719038653b80eb173d02ce2a0800d065a221c5158cd91eae28cc6988a29009a20dc05990b1023a11dc19681e711ce1f641ab82d3026e377a059c1e711ce06f41b684f280b70084032854100aa20dc0708887145604bc02d8123016504be5418ba5056e2eca059c541016620dc09c82aa81c30084032854100aa0034033800d02a620dc4438a2b145228cc66c8d311eae42c4070811da01e2ecc5ca8bd3037244d429040e18e161f64450952d06ae047413287b10d4e4b4c29b812e80cf239c0708223064e4c5c0b3869b03da5984033416781c21fec037823511ed019e19380e111ce004c03385a71f0a4bb20a9c8e70c6a0e040f781bd009a4c5c279957f0fde))))) (q (q (q (ReplayFast.packedGroup 6 0x221a016c031003a0f1c0f780070c6a13a43c58097005a4b4cb5c845b11961de48af402d89d2025c31a87090059025e1a5926725a61f9444840778ef22e3c0a08b6480c70114018801d00c6235407e8887145628a466c80650e9201d43bc8097171d01963bc8b6480c70f1c274863724ce331414183211ea10116018873d000e2a2c5db8887145628a466c8c0f008a14bc1784045800e00c400e88871452303c46a8b73083e28ac66c8ca3176e2a2c0328bdb226a01145d493dd23d2072a022c7090c6a13a431b802da4ce17c42588255045a551c2778434803300e400c80690136011400c80070d8200c400e87091102001c0258779163a018c5c6862709a217048118099250e2d943c587f900ee51e48af802d25a6232444886a71a26095493f402d8062189c26887f9110200b416689a50025026e00c80690062011404d8019000e1b04011c8871456336491f8a331a6234cc07e848104c61de458e8b8d09ee0ccc7a98075247a252c011916080d31de45a74045800e00c400e80690d8218bc4408789013a53a40228805294a5a4c809409da72e0e6a038ca2b1452336460780751b26397c54288391fc626d2034c62f00620074440800709a2170409d81210d820c5c1e382572bad01161e3831b050500660188881000e2d745458333013a006459580631752189c2e0809916e6221c5158a2919b2303c00a804517b622840384019800e0274018801d0246027ca7680a70c5e07bc44084d10b8204ec3c5804d0ff204840348299011e100c00c8179018654ca04fc62f0246001c04e8b5d0062007444083c711ca027c053c1391751027e31781ef0b8204ec04c8121092e2dca04ec00716ba0ccc5458031003a1c6c2fe84810b9206b45cc8b730c420274595809b17521214443815b01b201742048427145628cc22d847108e6328c6998a031a62359c056890f136a1dfc5a2809f100a23242bc80a6815b19f41c140a7900a2a2c48988fb12ae253c1138cd503f607dc098879d0a462f6c2f18d790ce20d4a04fc8812732132ca74847b017a4d8a04ec6210caa17243178274813719540038637049e456a04bce5f012d0266199800508d6336a049c6270b8207bc1e396b90275020e3108431098e3c741dc40638b62018a03ad23f247a30a4487406b86a6140400940658c420f1c0f783970fca471c0d28433016d00c6003926880431ac480f4015884e22b4161887e801b17243c3400b884e089a004c6750c2a22aa003c039001a0054010839d001a00c41ec8007002a002c39e8021106e019c032800880cf0ae41fc4065824620dc09c8049973e39945bd400d80620f64003801500161cf40108837001a002600481f5030a05ec0cf8f9f037d002616f806b110e03f43548a2b145227545258c8905e2266c6878f4711763d34004851d136900360188021002a001c16f800b001a040428d8049030a067c013824103ea0ccc0df86a90cea27bc64880f68093028c0918837110e03f409c8a2b14522d442988ba6808b3d5c2924031800e0054005873d004220dc01881230092526c3438067008900c604d927d05be221c0358a2b14521aa41788cd90062303c45c8d9300c90126006800b00b2008400a800700ea048c93e82df106e020c0fa825f030a071c1348529033e06fc120841708d619d43548acd23560124766897b20be3a2c2e240838146019e09c806716a101d60058021002a001c28f845b0d0e048c16f8837110e28ac0188139021e103a035c2df037e0fe45a98b21173e018e33a8e6a808b343c1fc403189862d42003c015001a002c384873d004220dc8408031008a01ac10a800700c605f43fd8c5900de11bc03a88930592023c1a680c110ce4eea03ad1df21021c243fd8c5900de224cac182cf197e0d340608efb0b4e219c7698630800f0134003406b806200340059081002a1c2439e8021106e13a4b36817d0d360274031c0fd00d607d4031818480d703f4aa68a2b1452348c66c8c0f25ce02b41978115226a148415281b916f9001e03581e5000d01ae840870923be18d494281eb0ff631640379583059e32fc076820f24cd0116018949b002a008446686a9037e0fe45b488d516a500c6005800d21020054473803103ce0114035832d08ee04d2035c00d0042002c00a8031008a01ac041800d0042002c00a8031008a01ac10888871452303c032807500fb201402a407583ce023c04888e7210201d434d807d0f7a3dbc20484bb096a21440e892ec80fb224c7d385150d9501d63fd833880d700340058015006201140d488e721021c24b36817d00ea01ac0c24075802a221c5148c0f00ca28ac66c80fd24fa0034005805911ce008402a880524f21ef47b784092c9a026457e845b0a42240461a83ab16d101567cb94be808b079c47390810e1218d400384e9065251acb3640078c6a023c0268045219600cc2de80071ea2224cac185ce808b18d43848c5900aa073c256403191ce00340059081002a1c2401082030062011403a931709421fec34d81ed2afe01f4009885125da1a9c2c9825d1f6e21b44338fdb1a2e0ffa03ac045001a002c00a80210062084403a408384d205ec294890d037d01d600a800b0042003403a8887028a14a203ac8e7145628a466c8c0f00ca11543de87fb115a07b420484b51aee12ea032c45909350116006800b002a) (ReplayFast.packedGroup 6 0x1a2c071406593da2ea2031c61904dd017600287092f0101164438a2b194633642ed946c807312a433a9632806b06943308596803b239c0f386610751006e38488d0802b4bac0024011804600441fd844f09be001400880230832585c22485a108da3322008d2690022008cb0b949b002a2dbc5c1833b08222a0c5ca801b17a6221c6ea8f6f0756348c33c8156803700142d080b2802b0044b0b801b003a005400285a1003d007600d890b000a585c2d0960c80370014011949b2c2e1da459a85a1284100564438461145628d400a8cd9120e384c67e8d57229e0e5497b8e0b0ab63072008d269003a008c01a8b6f17062e9400d8bd300222eccb1d8bf119c60f5440a8817002a0eac80e4011806a17f40088c8e8037001401a8b6f067600745d28023293620dcb0b871b0f0216845a0801b181e0044a798d27077d006e5c18b6f150628ec4cf9643227a384c187801a806b008ca4d8039006a05dc00e80232c2e0dbc00287d90c321c2c26a87b12d2e21ec316943924bd00d6011949b006a00e66478c0f29e6508439f844d2c3500d6011949b2c2e1c2c3ec86190caa17242fe94f31f4a349c402881b09aa1ecc3d889250a7a150c0d4801326420a6c0d283e700dd007600280230b8618dca7d9617003a221c5148c0f003e1684a4d823f29e6453cb7a961b00fe2ca2019c0cf14e500c62a29696805b170c31b802d000a18dc2e181ed088603d40d385f9068e0ed2016c0050ff638ac44988770e1e4b1c2e985f90e5e3172011d26900430014b0b813d003f403c173401d800a17042fe86270caa18dc6809125141e021c4338c6b0896145a00dc55b1d090056230860080232dbc235833b181e52d48eb8d2724862492006c3fb0ed20eb2005c005046608ac96981f0801316041728924800f0d44002c03900661c6c0058015037e001c0ff80050486061412f81f500121cf41808d41057e25ec4fe80111a32268466c8c071b7e48fc68a92fb00190056002800b0486061412f81f500122204180817f048a31ec019400d8f9e063c306400b8016001c022400b800e0064006800b000a0f4c3bc8a6f02090036005800507a6001c54592e901c1002e002800708750026003800500620762002c039002a001400381e303fd0016002800d0066008c00a800b037e3e5c0df86a90b6e098c1ec873d000e07fc0c281f5100a12ac407880d003609dc3de801d033e002468781b1036a12bc168401d89d2025a00dc1bf0d5216dc199817b0216007c68780a913ae11cc4c6808107be257c1e8400b802a061401180050666098c00680330e36001c0ff81f50036008435c8241005a1aac356801d033e19d46c980f711962904381870508e225ec1e289b501a64b2c4aa800b2f25007600a8007004600cc0068005030a07fc0108241005a1a9c00d88810c4e1704268801d049e1e2c30f87f912763c5ca458890805b001c00a87aa80432204199826303ea11d41a58f3d294a0e6c2f2817b033e16c402e80d9090606c44e189cb0f9e249c4c084dd06b9006e4408805095611ec1f684cb29d2144c9b18f3d0ff2079c0b782a2800b00340198023002a0614294814503ea00144c287091102302c5778ffe801b001c00a81ff030a07d400682410956006c1ec8021037e00d40cf8d150666397c719805d0d6200b201ac0150066001c00684ab0036188412081ff0b8618dc71986a70cd219940b6970d006a43842fc84ef09da4c5c037834d07720a746e6403583de18d4374402d8b5e0ccc12f81f5136a346c03a81611482291c82f89290e0a037c0554021804600cc00a8007001a12ac00d81ff038e00843be8268804319542e488810c421c2401080912d5e3864ad6817507e100862e488810c421c2487b85110ac205cc0ba8013045a094a00dc0150765003601980230c320034249802d262e006c1af808d0ff20a3c202401b805a4c5c30c87e5238e06940f6816d034e02dc00d400d802a00340df80230e7a001c0ff818503ea0aec2948263066a00144c2802122ca3454040891512be251c7478eab00f20d242ff93fc801b00cc00a818503ea17f400681ad0a5100ce00383a6805b18ec38587e30a7a0d7c1c7401ba64e48dc00d80bf287a01aa006c6550e160034036821d0fca15142a187f90105003645085c90caa069400688688047005400385a303fd00762e086270f1637640494015802a001c00cc3fd0ef20c4200ac039002a001c3604015803200b400a8b53162e221c5148a4b2956001c5ae8b53162e221c5148d151496303c5158a0314c600c400e82630e121cf472f8eff021653fc040857f11fa2d2c4af89bb169e13ec01a8c350716116c122825100663cb410081fd119248ac6f686a716a202945ad4015805a00640038015110e28a452580230ef22c74a558b8e80472edca558b2a802b00c400a806300ca124c0114065910e28a46078a85066628ac66c923f140634cc46a80fd000e1de458e8b8f172e457c08583631ea634543e08e331d1a114c1ef81fd018d018e46a8064802b00c400e82630e121cf40038a8b176e2cac44388d5145628a45b98cd91a66280c6078a4b0666042c5428363083e3d4c00a83df048a3cb446486af0afe02044da895d12de243c12891a519c608045d4904d09262f6a016c007005a01160348b5c805b0064022806300ee00b43a480fd00e2)) (q (ReplayFast.packedGroup 6 0xd941be8c5908fa07ac03f88cc80ab00441cf8b830eb62e02022c65d083500e600293432ca6591c9ef830526ed00de0a7811701f60c7c25d84b92686116c2b38eb4806b001431781ef0a3e06bc01a81d108fe4d0c2d494151d6900d6002876b035d00c600283bb011500ae10d8004802300ac00c802b03b60044018803708b20cec01a8067110e220424f4037800a00ac008803100ba076c22c833b006a106401b96bd110e18b45148e8f181e0b2c3538e35088a22044028245034a044a01bc005002200ac044831100ba1c2484085c300de03d434485f909da01d41a384ff10ce36b4157877f1e4e0eb201ac3110126062a018c029005700140088073005600d44438a2b19b200c4032867500fa22aa018c01100e600ac01a88871456336401b828700725adc45588ad0ce21024018877929f900c600287090c3200c4a798fa5100a1a9c02287b107ea19948e38195068e18b2022c0050a7a5c34a1c86ed0dce4114b2581b280730014008807300fa00d60158037006a221c5158cd9008a00e44554045800a0044039802b011200d427388871a4600dc3de84911fc2136404b80450b5a0b7c3478f78806b01cc0158011006e01544438f6f1452303c01a88871456336401b80631c2645445bc4063810a2d9201ac00508120174384849118be08dca4d87fb2872315c028803523be3edc23d824504da613202ac00500e600ac00896bd00ba00dc3de8fe128720694a4d80051fc21244316870911963e9440286a70cca219c927938b07ee496412d402b806e01cc008802b00aa1b04002849118be37c4247856d09da012c0379697043e0b6446b4055805601cc00880550d82001462f82371d3a13b407a806880ab0014015807300fa0042015c005006e01cc008805d210201bc07a802b1b86001445692d308120d1c07685f906f20f5a015c005002201cc840805d00de03d40be80630112139c41b80370f7a3e9c44982312d2e03b4a8f949b110e28ac5148a331322292c698935307ae023485882fb081201543e5802b19b21482031cdc3014a018c04d80372d6e22b46a88eec814b00140088073013601f63de80a480c700142e1803700e6526c03187bd238e03d434485f909da1cc4034d6971f45018e0028619002201cc384849100d2018c03e84ed2d2e213c4658515100a1ecc7ed8750813700142e1801100e61c2402e8089210201bc07a86890bf213b44438a2b19b201d4118834715fe3e9a03ac0052d2e03a420e82d710ce600c1fa825d26d2073c94c4037806e026c4438a2b19b2029c3de88ab00ea029c01b80a9091e1ef404d8073002222b445584090ce21b04002920904fa2c1c24a80c88153029c01b807300221b04020c005238e110c38480410435029e002803700e60044052c4910d81027600286191102172432a884f0a760274b4b86250a8a0b0204fc5af0395027600288810b9214ec317845e8063001430c85c90caa213c01886648137001401b8073002205343604091800a0ef431a8d0280fb00142e19045187e0d9c2fc403780e600440448093006e027403e87bd110e28ac66c8d93011f2e343bf8b3880fb00140088073006e5af40448093013a139c384873308aa0244047809b2826096c03e8750813b001404c87fb03da239c221805d034a5af40418093009a021c00e84e300260c7c25b845b199e0ea201bc005002201cc044805d0e124204016934300de03d41a380ed09ce4b4c0f685f909da5a5c01b887b2402115204cc7090131026e00280930e12529429d88d0812f156c33a88a9174e29cc5b396f70f960cec0ab408381261c2432a86070106025c1fa80e90ff502663999439012f1c24399805d11ce115433081e7006a51340374093800a1c24248821b046e26cc13687fa8113017440f89310a1643ec7658c9d022220ec3a8407380e60e9a03ac67500c901ce03a80730376060c7ec84111edd01d603a8a80810f001447383bd075e07bc18f832509c612d400981cd0cc2051c17680ef2c39020e47388810c0e600c2d485630dda079c22a4075800a00441dd807303763dbc20488e7035e591c459804b03ce4f7c299407380e60e9a032ca7300c901ce0448073010620dc3c0949b191e004439e8c0f1a1e01d45b440839502020c0088881011220dc03987110f0241c4a4d8d39002606a44438a2b1452336460780871a4e16c433a8d93008a514c38f812a81130e9c00280890fba3d8c9a18a812ce60012046ca4b181e004439e807505f5022600882731501021e008873d00ea2d9a041c0111502170405c4073874e01cc540407f8d4e2132039c00500e6004440f86190e2211e403880771f4a1a9c420886b00f21ef47b18f6f0ca210243349695032606cc42640798c32207c388884110d6018c3d887b309aa45dc0e290db04ae3b2c00983231dc605c430b86df0cd101de40f86190e2222042e483ed08f641c426593630c664a8c0b8861f03a61b743344071800a207c30c85c300e23d8c3ef80f50d1217e451392b3098a3b2c86d4071800a01c440f86190e221ec43d984d522ee5a5c0e290db0112095ca4e8eca80e72a0400280110c320eec1938ccb268609cc3ef8073009632f49d08ecb18a2151411e407586760552038c0050b92220440f86190e223e8423d856a80cb01945b3406d800a18b4115875680d3170c30c871100da) (ReplayFast.packedGroup 6 0x2014122882e820f0034590810708ca381a08dc00d16522ed4aa9810b020e232c18682ef1425040600690b10022029c5bd8b8516362df485091e907aa13d43a08949115a33542048139217d036e0068011014e04d4840805d052a030c03780b30151000e45080a7006603ac1a587e3238e18b4061816d01a6046ca1e800280c3029c01888a10e1224c43ec881f1fb643ec03087b10ea23cbc5fd829e818b0044450800d014e547c06e8f790696031406d82a904b20a540808013011a3f249938195021d04ee310868b0a721992083c00d0022029c52c8107081204e6066812e81eb17cc2049093025d00d62e0862701ea00d209ac033026a2b143fd80b30195001e2ac8006825b16c40ea401788ee005a074c621014e50f402286688007228414b800311e214f407440658c4222042e4865500ca0d4c6a391df09960ee2094c833054a0bc45da400b89d22204313902301ea04a400582550e2a132c6d68229050a3cf4969884910961b9a064c17504ae0984009407d802201f406441138022023402f88e70239037638888810b82044c096409b802200f6450803b007a069404d82a101dd032645080a70b86075c01d80c301de2a5c064407d80fa0042006c00d0022029c09c813b0e120374360413b801a49a209cc00d074d00160ac8004826f1e9400241358bae0012099d70b0009018603080048263087c002412f91ae0012094c129000904b633180048257168400241218502001208ec5a50009046e7528004823337c400241179562001208ac5510009044e73a8004822338ec002410f868e0012086c13d0009041669d800482072714002410189a6001207fc6c5000903f6506800481f74b1c00240f98d1e0012072c0e5000903deb4b800481eb340400240f39c560012078d6bd000903be7e6800480bf017c00240eb89220012074d1e70009038e2e3800481c35e2400240dfab12001206ed5590009036ebc1800481b3570400240d3a8c20012067d4fb0009032ea23800481930b1c00240c7a6860012062ce770009001e0038af8818749bc00240c19b66001205fce83000902f662f8004817324f4002405780ae001205bc443000902ce07a8004815b03cc00240ab86f60012054c3770009029e1a28004814b001c06e409b886e001204bc43900090236217800481170dc4002403f84660012019c237000900ae1158004804b0eec0024015877a0012006c005005600441a28025002a00cc046800d0116019c02696bd007d023600280250022018c00687092f020232006c005006600441a28025002a0032046d6bd00d500ce0028011068a009400a804d005620dc091801f00ba022cab096bd007e221c5158ca3006601ac057804880d7188403581a50c5a3f8401e845d05ad00fe0028709068a005469c862f1102181c1cd94a5007e49dc072882705f23ae43fd805a811700143849781068a03cc840926f07ad01ae00286210fb21fec21c816d01de0d1c8d14015800a0f0411b8385002900960128a8080c7001431b85c329f500f60028621068a00ec031806a804b00a4045800500220d1469d88370056048c1ed803d0b6219d44438cb114560094057408b80520014008807d03760d1469d802b1fb200f4b0b807f110e3dbc5158a29084a108c6518cd9149600cc47a83db0cfa20cc04287732ad22f2c5d886b10b5e3b7c27a4085971e2e5c77f90a109e901fe32a85c90c5e07a203ec0050c420d14b1b803b00c60694035c62d000601ac29e8abc80cb19540864063800a00ec15493270e3249bc3ee812c805700140088345085e00acb7886c1000a00ac1de80112ef60d142178377088e039427596f10fda3f8400f402b874e2a040028011077a10bc0d74021800a1724310842f068a0f2a008c0110056558401580110212001401580110722018c0108065046e022c384805110da0dbc9cc4021800a00846f883a6805700ac010801100fa1de41d18b3680fb0e8c5a240358b821d2a015c02100c600d41d38709005500d601a8063004207bc1d380050e1200c42488c5f046e0144436804101f215b49cc92610a19019601081de806b001403180210022173401a94410eda439a031c02124d100d62208004804300140088391004200d4ab081092936018c02e808b0922317c11b886d2d2e1fec262836506fa07ac9cc847d119a1a9c7754063802200d401ec39f1fb100d6002802100220e4401a80631f7e00f428281ef00ca01749368069104a477c03985a90fda3f5c7f082ed09d6073c072958480e700140f78f2b00de51c4077958480d3239c03485a90fda214a034c00524da01747958623271221b49c540659502018e0028035004200441c8832711ce0154025828110b621748ef803900be15bc0f381b31d69015600288e7064e141428f81af268616a47a2973523be07441764037a9ca001201ac00500220e4401a8fbf009a239c0f7862f006d00d6002802100220e440498327006a239c0258281056a0a2c42d885d1e7a207c8ef843f08d220f201ac011072200d201fc881022e00fcb4991df1f31014e00282550fd10086002801107220084ab081092936018c03280550b4208dc1c28bef2f023164231836506fa005462b84c9032e11f443988cd05ae1aa40294065800a0424ab08df12c2d018e0028011021255841c8862f00aa08dc1c289652f02))) (q (q (ReplayFast.packedGroup 6 0x67c008873d106e048c00c81bf0b5e0dac18080210f021c4440f803d0c3200a4294826904fe00ac14687b30f7a4e147338e35036e1abc17580a08057001c00082430a5210441e48ab307c20c2c4c98d2707dd008600080070602067c2d7824302be09041e180210cfa19fc015907514823b3449485df067e006c49680a48057003400d88328053000400381bf00221cf441b8781007a14a41e4841100521ef49c28e131cce38d40db8a3b0d5e02844c782eb07c100a601e8011103e01e4159804480430004003800d078609040cf85af02be23d44658d611482205c40a86b10339006e0008243006e1efa00cc00102be004403f8246802700040af80130032071c025802311ce002c0088025064e048406f885b034a00748ef40198002004c0af8011002a015412340138002071c009812504d1004e0088013009619544738025064e048406f885d10b606948ef81e71dd5004e32a88e7002a07bc31795c90dd616a40d280c7064a5f3a005c0010016004402e8035037e006400983728033000400380130602090c008800b2102017403780f30e12170c34485f909da03dc2878019004e062403a85290792043c27f8867059628ec70940198022002c00bc03d0111004e00080110016420402e806f01e6024c01680c704d2043c0768091006a4b4c0f6817b037e17e40d3890d09da05a4294400b8002008400983010d0e00040af800b048d004e00080210036005c0af86210032071c025801300471ddc13440138022170c31b835323be1884009802300560714aa491770b261992011c0010602170c011817501d1004e00886370b860984009831d04ae0ad41428fb7011613142fc40238b86030c46686a702760ee2010c0010036057c473808d048e004402f811c8037000400d8001000e14a400b817b002200841218461001606fc690898519b21adc68780708017004400b86272046012c07b800a80430044193805f11ce4ac442e85a90071007e73281be802f000400b801b83e609a200bc001000e004407e8063002e0414067802707860cc407b86710f12049a008c0010036200c000801102c600040e3812b0bdd006e0008011021a1c9a00cc63704d5005e05680fd020a18d4067935310e603dc2fb89a90221004600080e6801b000412f400783ea00060038019000e006c00f80170e12003400884c100ce232c40280008023001c008813501450036006801f002e001c00d840d08320edc00880a70c42213c1fc84c101b6042c25288871452303c52588cb02720c3200dc0070022005c06080a2802f00a4003c0210d82001c01d800d00423efc0118011014e221c5158ca319b203d4010800d1f7e00ec00f8023000e20dc0718887146634c48588a35120e28a46078a2b19b2328c00d873d0022029c310884f000a0404204811b1bc622b481a87cb013e041a003c03b001a00847df88370036007c011801107b212044438a2b1466328c66c8d312162005c33a85b1015e120c6c985db0be6035c003403b80360084047401b8046008400f800d0022029c360908101e6030c054801b0529008e54080218042007c006801100461c24060803301d602f4aa687bd0ada28ac06180cb1946336406688ab0ce200ecb9d8c5721ba132424780e9018a120c024403b802200cc00f80eb017a15b4065800d009604c2011c3a70043008400f87090066316400880eb0fda032c0cd8135001a5cec05380d3012e04ac02e939700a20364335886713e63bac3a640218046008401d80531fb20f6c027867501b9014e010800d004620dc08480e307b500ee010800d003e008c008809b03763f641ed804f076e398453e8f6f146619c433e867f084634c403290b11066013c7308a29010a11943b988cb17962ec401bcefd15f9008601180110e92008433a803714fa0e940274037803e0a4c0084021804a0044310807d001a009403680110c42007c0258cbd00a602340538711004200ec139849901fe03bc7b1979b0f523eac78c84d7006d01f6008808d001a029c05c80a92e7604da011c02300fa03ec7ec80c9009e03761db8a7c809f00340278b248193007c00880a71142037406440fb80fa008c41b801f0e7a003400880a70cf619e40258fd9001603240dd81092a9a3dbc5148a33084634c48588128819300340118837003e1cf43c0954d14520bc4984813e80fb008c006807d021229f4011800d0022007c03e81090376170c31085d50ce2012c7ec954d1ede28cc2048191084634c407490b102e605b44f0854f00de0c8c08b8255019103a631080a7287a02fc47886688047044c00fc54124d2007c01180fb2c2e003400880a701d23c342d88675021255346588a2b019a336497f812e81d3585c01980fb001a004413e80f101d218ec06180cb24ea040a074c033001a0044053811501565cec07441158022188409580330186025c3f68c5902661c340ba82d681f749a4b0b8011026a007a079c0b301f61fec07940e3801a221c5198d31216228ac66c8ca300221e0401e8675015e448c2f98d93025a156439282c51d09000623d8c570066000200dc01101820234053908100c2006a00bc00d0022029c00b815c80631fec22a401b80ba01bc059810f015603b400d84a10e62391200dc08d00ba420403780b3021e029c01887092a3e220400d8607055a04540b480e28273) (ReplayFast.packedGroup 5 0x290451d8805101e20340db89fd131e245404083e1128e257c1468349068203dc2874011800a0e9a006c009000e002c00087bd0f9a03ac0af400b8002168c004c005000207fa002c0010026090c00481bf1cca0004003800b033e00240df85af00260034008805d0e120694078862d002a009c00b80a700d618841a9850f02f60354085800500563c4a00bc001000e0054013824100260c04005819f001206fc2d782430a520f242088e131c6a290451d8929131e010a00ac011002e0032004c001000e004c008800d0e12002c0cf888101e252941808009002a232c402938b273211ec02880e101ee00cc8658fdb05f224c401384e70362016c06687fb012e04ba00ac0010016004c0048011001a03c4121843d1ac1002600085fd0026090c008800d0e1201ec04a809d021214a401380088027001c0008019004e0904005819f002606fc2d78011001a024c134801b0cea1aa40e380f1002a05ec0238bed021624441d082e122da273c4e98529019a03446518cd913aa502c67d80a7011a02ac7248e8b1162193c3268c17042e12fc0d5852b057a09241e2401591ce0044006809300ba1c2400a81ef00d220948ef80730fda3f5c2d48fe10dda13ac0e780e52b09006e000800b033e004c0df85af11ce0044006809304d201740d2804d01321fec05b81ed010e0ea40bd801d0d4e24440ae852880270044006809300ba1c24005887901f2181c078951f00260064273808d0ff219ac0b4816f00610066006801100c20162009c00b00220034078805d034a0274041400d8002006c1218013003e001c000800b033e004c33a8019000e000400680111102006c18082430016067c009867502be1cf441b87bd04121f0c3ea87d30e22207c6b0836b0d561ab489189c31d9a303c4d38a41119633f44578de3014214a4204883305ba228424380bb12821ec4a5280bf0a4e4f4405a845702123d5200dc0070002057c005819f002619d41b591230036071c7668a411162102401188e70022009419381af00ae012c0f3812123be216a00dc001000e057c00881c704f2008a00cc36b115640bc52040138002057c0098243003205ec01081bf06020424085802904820004005819f0b5e0044015801a805300040e38029004500ae0008301148227f44e8838d0c120cac3df401b8002090c0cf801b000e003483a8de313e220ca010c00102be071c0118001000e004c00c81090602004402585fd02f6090c0108241004e002429480650ce2069447a88cb007e0c8c5208817050a27f47038245147100260039385005e399c71a81b700110086008803d08f201da00cc001000e004c121815f0016)) (q (ReplayFast.packedGroup 2 0x14000800b002203ac0208301048600cc38885290026003c71a8d0f100a06fc02883ec801f0014000800b0026004407580410486471c05e811909da13a407b800f11023de4b1a87a7023e1e7c0584013800a002c0008007001200440758041048614a420883c90602003413187110c3222b471a93851cce) (q (ReplayFast.packedGroup 1 0x2425588cb08d60c0429480110182078a001c0090002078c002800b0002001c006801101d600cc5168041238e003c00180cb019a02cc0d8819e801f) (ReplayFast.packedGroup 0 0x180050002))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h44 h52 h58 h59 h61 h63 h64 h91 h100 h112 h122 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2804,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z3801,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1477,Z2185⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z3039 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z3926,Z998,Z998⟩,Z1587,(R Z2351 u48 48)⟩,⟨⟨Z474,Z3333,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4003,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1752,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z638 6),Z3570,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1330 27),Z4095,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u7 Z1978 7),Z2700⟩⟩,⟨⟨⟨Z35,Z2835,Z35,Z35⟩,⟨Z858,Z3839,Z858,Z858⟩,Z1494,Z2220⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3149 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z3945,Z1039,Z1039⟩,Z1622,Z2372⟩,⟨⟨(R Z526 u91 91),Z3386,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1200,Z4022,Z1200,Z1200⟩,(R u52 Z1805 52),Z2548⟩,⟨⟨(R u70 Z676 70),Z3615,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1383 27),Z4114,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R Z2035 u48 48),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2887,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3876,Z896,Z896⟩,Z1518,Z2280⟩,⟨⟨(R u65 Z403 65),(R Z3207 u122 122),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1074 6),Z3965,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2421⟩,⟨⟨Z566,Z3441,Z566,Z566⟩,⟨(R u57 Z1234 57),Z4042,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,Z2607⟩,⟨⟨(R u71 Z717 71),Z3692,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1415,Z4135,Z1415,Z1415⟩,(R u121 Z2093 121),Z2755⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2927 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z950 u91 91),Z3906,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u63 Z1538 63),Z2317⟩,⟨⟨Z446,(R u112 Z3307 112),Z446,Z446⟩,⟨(R u7 Z1116 7),Z3983,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1704,(R u112 Z2476 112)⟩,⟨⟨(R Z604 u5 5),Z3508,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1295 u58 58),Z4061,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),(R u52 Z2652 52)⟩,⟨⟨(R u112 Z769 112),Z3742,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R Z1450 u61 61),Z4162,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2142 u58 58),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z2808 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3809,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z308 71),Z3085,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1002 u116 116),Z3930,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1609 u64 64),(R u112 Z2358 112)⟩,⟨⟨Z481,Z3341,Z481,Z481⟩,⟨Z1163,Z4007,Z1163,Z1163⟩,Z1769,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z647 6),Z3577,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4099,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z1993 71),Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2844,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3858,Z872,Z872⟩,Z1500,Z2252⟩,⟨⟨Z368,Z3178,Z368,Z368⟩,⟨Z1048,Z3951,Z1048,Z1048⟩,Z1627,(R u63 Z2394 63)⟩,⟨⟨(R Z549 u44 44),Z3408,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1210,Z4027,Z1210,Z1210⟩,Z1860,(R u52 Z2557 52)⟩,⟨⟨Z686,Z3641,Z686,Z686⟩,⟨Z1387,Z4119,Z1387,Z1387⟩,(R u112 Z2051 112),Z2736⟩⟩,⟨⟨⟨Z164,Z2894,Z164,Z164⟩,⟨(R u27 Z903 27),Z3881,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1523,Z2287⟩,⟨⟨(R u65 Z411 65),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z3969,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1675 65),(R u112 Z2464 112)⟩,⟨⟨Z575,Z3469,Z575,Z575⟩,⟨(R u121 Z1252 121),Z4046,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1901 u69 69),Z2638⟩,⟨⟨(R u71 Z726 71),Z3713,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1419,Z4147,Z1419,Z1419⟩,(R u121 Z2102 121),Z2761⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2936 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u52 Z955 52),Z3912,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u63 Z1544 63),Z2325⟩,⟨⟨Z453,(R Z3312 u127 127),Z453,Z453⟩,⟨(R u7 Z1124 7),Z3989,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,(R u112 Z2483 112)⟩,⟨⟨Z612,Z3519,Z612,Z612⟩,⟨Z1301,Z4080,Z1301,Z1301⟩,(R u70 Z1947 70),(R u52 Z2656 52)⟩,⟨⟨Z777,Z3750,Z777,Z777⟩,(R Z1454 u61 61),Z2150,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z2817 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3823,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1485,Z2201⟩,⟨⟨(R u71 Z312 71),(R (R Z3100 u116 116) u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3934,Z1019,Z1019⟩,(R Z1613 u64 64),Z2362⟩,⟨⟨Z496,Z3373,Z496,Z496⟩,⟨Z1178,Z4011,Z1178,Z1178⟩,Z1786,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z653 6),Z3591,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1375,(R Z4104 u100 100),Z1375,Z1375⟩,(R u71 Z2000 71),Z2716⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2856 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z3862,Z880,Z880⟩,Z1509,Z2259⟩,⟨⟨(R u1 Z377 1),(R (R Z3183 u58 58) u61 61),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,(R Z3955 u100 100),Z1057,Z1057⟩,Z1634,(R u63 Z2401 63)⟩,⟨⟨(R Z553 u44 44),Z3417,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1216,Z4032,Z1216,Z1216⟩,(R Z1875 u5 5),Z2586⟩,⟨⟨(R u7 Z695 7),Z3656,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1391,Z4125,Z1391,Z1391⟩,(R u57 Z2070 57),Z2747⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2901,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z921,Z3898,Z921,Z921⟩,Z1529,(R Z2301 u61 61)⟩,⟨⟨Z425,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z425,Z425⟩,⟨(R u70 Z1097 70),Z3973,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1682 65),(R u112 Z2468 112)⟩,⟨⟨Z579,Z3481,Z579,Z579⟩,⟨Z1269,Z4052,Z1269,Z1269⟩,(R u6 Z1912 6),(R Z2643 u116 116)⟩,⟨⟨(R u71 Z732 71),Z3719,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1423 u91 91),Z4151,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u121 Z2109 121),Z2768⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2940 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,(R Z3916 u100 100),Z979,Z979⟩,(R u63 (R u27 Z1552 27) 63),Z2329⟩,⟨⟨Z460,Z3320,Z460,Z460⟩,⟨(R u7 Z1130 7),Z3993,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1741 u100 100),(R u112 Z2487 112)⟩,⟨⟨Z619,Z3545,Z619,Z619⟩,⟨Z1309,Z4085,Z1309,Z1309⟩,Z1952,(R u52 Z2660 52)⟩,⟨⟨Z786,Z3763,Z786,Z786⟩,Z1460,(R Z2164 u122 122),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2823 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3830,Z847,Z847⟩,Z1490,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3136 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z3941,Z1032,Z1032⟩,Z1618,(R u112 Z2367 112)⟩,⟨⟨Z513,Z3380,Z513,Z513⟩,⟨Z1193,Z4018,Z1193,Z1193⟩,(R Z1796 u100 100),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z668 70),Z3599,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1379 27),(R Z4109 u100 100),(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2005,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u52 Z2860 52),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3868,Z889,Z889⟩,Z1513,(R u112 Z2268 112)⟩,⟨⟨Z391,Z3199,Z391,Z391⟩,⟨(R u6 Z1067 6),Z3959,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1638,(R u112 Z2412 112)⟩,⟨⟨Z559,Z3433,Z559,Z559⟩,⟨(R u57 Z1226 57),Z4037,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3665,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,Z4129,Z1395,Z1395⟩,(R u57 Z2078 57),Z2751⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2909,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3902,Z937,Z937⟩,Z1533,Z2309⟩,⟨⟨Z437,Z3303,Z437,Z437⟩,⟨(R u70 Z1103 70),Z3979,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1693,(R u112 Z2472 112)⟩,⟨⟨Z596,Z3495,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4057,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1924 6),(R u52 Z2648 52)⟩,⟨⟨Z751,Z3733,Z751,Z751⟩,⟨Z1428,Z4156,Z1428,Z1428⟩,Z2135,Z2780⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u121 Z2944 121),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z985,Z3920,Z985,Z985⟩,(R (R Z1582 u91 91) u127 127),Z2337⟩,⟨⟨Z469,Z3325,Z469,Z469⟩,⟨(R u71 Z1146 71),Z3997,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,(R u57 Z2496 57)⟩,⟨⟨(R Z628 u69 69),Z3564,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1319 u122 122),(R Z4090 u100 100),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1973 7),(R u52 Z2664 52)⟩,⟨⟨(R u1 Z800 1),Z3780,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1468,(R Z2168 u122 122),Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2805,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3803,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1478,Z2188⟩,⟨⟨(R u71 Z301 71),(R (R Z3050 u91 91) u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z999 u116 116),Z3927,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1590,(R Z2353 u48 48)⟩,⟨⟨(R u27 Z477 27),Z3335,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1155 71),Z4004,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1754,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z641 6),Z3572,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1334 27),Z4096,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z1979,Z2701⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2836,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3840,Z860,Z860⟩,Z1496,Z2221⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3150 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z3946,Z1041,Z1041⟩,Z1623,Z2374⟩,⟨⟨Z527,Z3388,Z527,Z527⟩,⟨Z1202,Z4023,Z1202,Z1202⟩,(R u52 Z1815 52),Z2551⟩,⟨⟨(R u70 Z677 70),Z3616,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1384 27),Z4116,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u112 Z2039 112),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2888,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z3877,Z897,Z897⟩,Z1519,Z2281⟩,⟨⟨(R u65 Z405 65),(R Z3209 u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3966,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1659 1),(R Z2434 u127 127)⟩,⟨⟨Z568,Z3443,Z568,Z568⟩,⟨(R u57 Z1235 57),Z4043,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3707,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1416,Z4136,Z1416,Z1416⟩,(R u121 Z2096 121),Z2758⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2928 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z3907,Z951,Z951⟩,(R u27 Z1540 27),Z2320⟩,⟨⟨Z448,Z3308,Z448,Z448⟩,⟨(R u7 Z1118 7),Z3984,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,(R u112 Z2477 112)⟩,⟨⟨Z607,Z3509,Z607,Z607⟩,⟨Z1296,Z4077,Z1296,Z1296⟩,(R u70 Z1941 70),(R u52 Z2653 52)⟩,⟨⟨Z771,Z3743,Z771,Z771⟩,⟨(R Z1451 u61 61),Z4163,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2143 u44 44) u58 58),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2811 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3811,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1482,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z309 71),Z3088,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1003 u116 116),Z3931,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1610 u64 64),(R u112 Z2359 112)⟩,⟨⟨(R u27 Z484 27),Z3351,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1168,Z4008,Z1168,Z1168⟩,Z1772,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z648 6),Z3578,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4100,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u71 Z1994 71),Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2845,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3859,Z873,Z873⟩,Z1502,Z2253⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3952,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1628,(R u63 Z2396 63)⟩,⟨⟨(R Z550 u44 44),Z3410,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1212,Z4028,Z1212,Z1212⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3642,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1388,Z4120,Z1388,Z1388⟩,(R Z2060 u100 100),Z2739⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2895,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u27 Z907 27),Z3895,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1525,Z2289⟩,⟨⟨Z417,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z417,Z417⟩,⟨(R u70 Z1091 70),Z3970,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),(R u112 Z2465 112)⟩,⟨⟨Z576,Z3470,Z576,Z576⟩,⟨(R u121 Z1260 121),Z4049,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1902 u69 69),Z2639⟩,⟨⟨(R u71 Z727 71),Z3715,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1420,Z4148,Z1420,Z1420⟩,(R u121 Z2104 121),Z2762⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2937 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z3913,Z957,Z957⟩,(R u63 (R u27 Z1547 27) 63),Z2326⟩,⟨⟨Z454,Z3317,Z454,Z454⟩,⟨(R u7 Z1126 7),Z3990,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,(R u112 Z2484 112)⟩,⟨⟨Z613,Z3521,Z613,Z613⟩,⟨Z1303,Z4081,Z1303,Z1303⟩,(R u70 Z1949 70),(R u52 Z2657 52)⟩,⟨⟨(R u112 Z778 112),Z3754,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1456,Z2154,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3824,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1486,Z2205⟩,⟨⟨(R u71 Z313 71),(R Z3101 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3935,Z1022,Z1022⟩,Z1614,Z2363⟩,⟨⟨Z501,Z3375,Z501,Z501⟩,⟨Z1181,Z4012,Z1181,Z1181⟩,Z1789,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z661 70),Z3593,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1376 27),(R Z4106 u100 100),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z2002 71),Z2719⟩⟩,⟨⟨⟨Z88,(R Z2857 u127 127),Z88,Z88⟩,⟨Z882,Z3863,Z882,Z882⟩,Z1510,(R u112 Z2261 112)⟩,⟨⟨(R u1 Z379 1),(R (R Z3184 u58 58) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),(R Z3956 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1635,(R Z2404 u48 48)⟩,⟨⟨Z554,Z3425,Z554,Z554⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4034,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1879,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3660,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1392,Z4126,Z1392,Z1392⟩,(R u57 Z2072 57),Z2748⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2906 u116 116),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3899,Z925,Z925⟩,Z1530,(R Z2302 u61 61)⟩,⟨⟨Z431,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z431,Z431⟩,⟨(R u70 Z1099 70),Z3974,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1684 65),(R u112 Z2469 112)⟩,⟨⟨Z580,Z3488,Z580,Z580⟩,⟨Z1275,Z4053,Z1275,Z1275⟩,(R u6 Z1914 6),(R Z2644 u116 116)⟩,⟨⟨Z735,Z3721,Z735,Z735⟩,⟨(R Z1424 u91 91),Z4153,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2112,Z2770⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2941 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z3917,Z980,Z980⟩,(R u63 (R u27 Z1553 27) 63),Z2334⟩,⟨⟨Z463,Z3321,Z463,Z463⟩,⟨(R u71 Z1139 71),Z3994,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1742 u100 100),Z2488⟩,⟨⟨Z622,Z3546,Z622,Z622⟩,⟨Z1312,Z4086,Z1312,Z1312⟩,Z1958,(R u52 Z2661 52)⟩,⟨⟨Z792,Z3771,Z792,Z792⟩,Z1462,Z2165,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2824 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3833,Z849,Z849⟩,Z1491,Z2217⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3137 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z3942,Z1034,Z1034⟩,Z1619,(R u112 Z2368 112)⟩,⟨⟨(R Z521 u91 91),Z3382,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1194,Z4019,Z1194,Z1194⟩,(R Z1797 u100 100),Z2541⟩,⟨⟨(R u70 Z670 70),Z3602,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1380 27),(R Z4110 u100 100),(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2011,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3873,Z892,Z892⟩,Z1514,(R Z2273 u100 100)⟩,⟨⟨(R u65 Z396 65),Z3204,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3960,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1639,(R u112 Z2413 112)⟩,⟨⟨Z563,Z3434,Z563,Z563⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4038,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1884,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3670,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1412,Z4130,Z1412,Z1412⟩,(R u57 Z2080 57),Z2752⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2910 u116 116),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z945 u91 91),Z3903,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1534,Z2311⟩,⟨⟨Z440,(R u112 Z3304 112),Z440,Z440⟩,⟨Z1105,Z3980,Z1105,Z1105⟩,Z1695,(R u112 Z2473 112)⟩,⟨⟨Z599,Z3498,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4058,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1925 6),(R u52 Z2649 52)⟩,⟨⟨(R Z761 u48 48),Z3735,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1431,Z4158,Z1431,Z1431⟩,(R (R Z2138 u44 44) u58 58),Z2781⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R u121 Z2945 121) u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z3921,Z988,Z988⟩,(R (R Z1583 u91 91) u127 127),Z2339⟩,⟨⟨Z471,Z3327,Z471,Z471⟩,⟨(R u71 Z1148 71),Z3998,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1748,(R u57 Z2497 57)⟩,⟨⟨(R Z632 u69 69),Z3566,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1320 u122 122),Z4091,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1974 7),(R u52 Z2665 52)⟩,⟨⟨(R u1 Z802 1),Z3786,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,(R Z2169 u122 122),Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3805,Z814,Z814⟩,Z1479,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z302 71),Z3052,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1000 u116 116),Z3928,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1601,(R u112 Z2356 112)⟩,⟨⟨Z478,Z3337,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4005,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z642 6),Z3574,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1339 27),Z4097,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1988 71),Z2703⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2838,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3841,Z863,Z863⟩,Z1497,Z2222⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3155 u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z3947,Z1043,Z1043⟩,Z1624,Z2380⟩,⟨⟨Z528,Z3390,Z528,Z528⟩,⟨Z1204,Z4025,Z1204,Z1204⟩,(R Z1821 u44 44),(R u52 Z2553 52)⟩,⟨⟨(R u70 Z679 70),Z3619,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1385 27),Z4117,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2040,Z2733⟩⟩,⟨⟨⟨Z141,Z2889,Z141,Z141⟩,⟨Z898,Z3878,Z898,Z898⟩,Z1520,Z2283⟩,⟨⟨(R u65 Z408 65),(R Z3210 u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z3967,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),(R u112 Z2462 112)⟩,⟨⟨Z569,Z3445,Z569,Z569⟩,⟨(R u121 Z1249 121),Z4044,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1895,Z2633⟩,⟨⟨(R u71 Z721 71),Z3708,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1417,Z4137,Z1417,Z1417⟩,(R u121 Z2098 121),Z2759⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z3908,Z952,Z952⟩,(R u63 (R u27 Z1541 27) 63),Z2323⟩,⟨⟨Z450,(R u112 Z3309 112),Z450,Z450⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,(R u112 Z2479 112)⟩,⟨⟨Z609,Z3512,Z609,Z609⟩,⟨Z1297,(R Z4078 u100 100),Z1297,Z1297⟩,(R u70 Z1944 70),(R u52 Z2654 52)⟩,⟨⟨(R u112 Z772 112),Z3746,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨(R Z1452 u61 61),Z4165,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2145,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z2814 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3816,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1483,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z310 71),Z3097,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3932,Z1004,Z1004⟩,(R Z1611 u64 64),Z2360⟩,⟨⟨(R u27 Z490 27),Z3353,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1172,Z4009,Z1172,Z1172⟩,Z1783,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z650 6),Z3579,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4102 u100 100),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z1997 71),Z2712⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2853 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3860,Z875,Z875⟩,Z1505,(R u112 Z2255 112)⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z3953,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1629,(R u63 Z2398 63)⟩,⟨⟨(R Z551 u44 44),Z3412,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1213,Z4029,Z1213,Z1213⟩,Z1869,Z2573⟩,⟨⟨(R u7 Z691 7),Z3651,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1389,Z4121,Z1389,Z1389⟩,Z2064,Z2742⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2899,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z913 27),Z3896,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1526,(R Z2297 u61 61)⟩,⟨⟨Z421,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z421,Z421⟩,⟨(R u70 Z1093 70),Z3971,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R u112 Z2466 112)⟩,⟨⟨Z577,Z3471,Z577,Z577⟩,⟨(R u121 Z1261 121),Z4050,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1904 u69 69),(R Z2641 u116 116)⟩,⟨⟨(R u71 Z729 71),Z3716,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1421,Z4149,Z1421,Z1421⟩,(R u121 Z2106 121),Z2764⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2938 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3914,Z972,Z972⟩,(R u63 Z1549 63),Z2327⟩,⟨⟨Z457,Z3318,Z457,Z457⟩,⟨(R u7 Z1127 7),(R Z3991 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,(R u112 Z2485 112)⟩,⟨⟨Z616,Z3522,Z616,Z616⟩,⟨Z1306,Z4083,Z1306,Z1306⟩,(R u70 Z1950 70),(R u52 Z2658 52)⟩,⟨⟨(R u112 Z781 112),Z3756,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1457,Z2158,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2820 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z840,Z3825,Z840,Z840⟩,Z1487,Z2207⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3102 u116 116) u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3936,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1616,Z2365⟩,⟨⟨Z504,Z3376,Z504,Z504⟩,⟨Z1186,Z4015,Z1186,Z1186⟩,(R Z1794 u100 100),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z664 70),Z3595,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1377 27),(R Z4107 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z2003 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2858 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3864,Z884,Z884⟩,Z1511,(R u112 Z2262 112)⟩,⟨⟨(R u1 Z385 1),Z3192,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z3957,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1636,(R u112 Z2409 112)⟩,⟨⟨Z555,Z3427,Z555,Z555⟩,⟨(R u57 Z1223 57),Z4035,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3661,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1393,Z4127,Z1393,Z1393⟩,(R u57 Z2074 57),Z2749⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2907 u116 116),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,Z3900,Z928,Z928⟩,Z1531,Z2304⟩,⟨⟨Z433,Z3301,Z433,Z433⟩,⟨(R u70 Z1100 70),Z3975,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1685 65),(R u112 Z2470 112)⟩,⟨⟨Z583,Z3489,Z583,Z583⟩,⟨Z1277,Z4054,Z1277,Z1277⟩,(R u6 Z1915 6),(R Z2645 u116 116)⟩,⟨⟨Z739,Z3722,Z739,Z739⟩,⟨(R Z1425 u91 91),Z4154,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2117,Z2771⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2942 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,Z3918,Z982,Z982⟩,Z1562,Z2335⟩,⟨⟨Z466,Z3323,Z466,Z466⟩,⟨(R u71 Z1142 71),Z3995,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1743 u100 100),(R u57 Z2490 57)⟩,⟨⟨Z625,Z3550,Z625,Z625⟩,⟨(R Z1317 u122 122),Z4087,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),(R u52 Z2662 52)⟩,⟨⟨(R u1 Z795 1),Z3776,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,(R Z2166 u122 122),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3835,Z854,Z854⟩,Z1492,Z2218⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3138 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3943,Z1035,Z1035⟩,Z1620,(R u112 Z2369 112)⟩,⟨⟨(R Z524 u91 91),Z3384,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1196,(R Z4020 u100 100),Z1196,Z1196⟩,(R u52 Z1802 52),(R u52 Z2545 52)⟩,⟨⟨(R u70 Z673 70),Z3613,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1381 27),(R Z4111 u100 100),(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2017,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u52 Z2866 52),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3874,Z894,Z894⟩,Z1516,Z2276⟩,⟨⟨(R u65 Z399 65),(R Z3205 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3961,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1640,(R u112 Z2415 112)⟩,⟨⟨Z564,Z3437,Z564,Z564⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4039,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1886,Z2594⟩,⟨⟨(R u7 Z706 7),Z3683,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1413,Z4133,Z1413,Z1413⟩,(R u57 Z2081 57),Z2753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2911 u116 116),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z948 u91 91),Z3904,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u27 Z1535 27),Z2313⟩,⟨⟨Z442,Z3305,Z442,Z442⟩,⟨Z1110,Z3981,Z1110,Z1110⟩,Z1698,(R u112 Z2474 112)⟩,⟨⟨(R Z601 u5 5),Z3501,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4059,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),(R u52 Z2650 52)⟩,⟨⟨(R Z763 u48 48),Z3737,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1439,Z4159,Z1439,Z1439⟩,(R (R Z2140 u44 44) u58 58),Z2782⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z3027 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,Z3922,Z989,Z989⟩,(R (R Z1585 u91 91) u127 127),Z2346⟩,⟨⟨Z472,Z3328,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4001,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1749,(R u57 Z2499 57)⟩,⟨⟨Z633,Z3568,Z633,Z633⟩,⟨(R Z1321 u122 122),Z4092,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),(R u52 Z2666 52)⟩,⟨⟨(R u1 Z804 1),Z3787,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1475,Z2170,Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2807,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3806,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1480,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z303 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1001 u116 116),Z3929,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1608,(R u112 Z2357 112)⟩,⟨⟨(R u27 Z480 27),Z3339,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1158,Z4006,Z1158,Z1158⟩,Z1763,Z2511⟩,⟨⟨(R u6 Z644 6),Z3575,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4098,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z1991 71),Z2704⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2839,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3854,Z868,Z868⟩,Z1499,(R u112 Z2250 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3158,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3948,Z1045,Z1045⟩,Z1625,Z2382⟩,⟨⟨Z533,Z3401,Z533,Z533⟩,⟨Z1207,Z4026,Z1207,Z1207⟩,Z1852,(R u52 Z2554 52)⟩,⟨⟨Z682,Z3620,Z682,Z682⟩,⟨Z1386,Z4118,Z1386,Z1386⟩,(R u112 Z2045 112),Z2735⟩⟩,⟨⟨⟨Z161,Z2893,Z161,Z161⟩,⟨(R u27 Z900 27),Z3879,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1522,Z2285⟩,⟨⟨(R u65 Z409 65),(R u63 Z3231 63),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z3968,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),(R u112 Z2463 112)⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,⟨(R u121 Z1251 121),Z4045,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1900 u69 69),Z2637⟩,⟨⟨(R u71 Z723 71),Z3710,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1418,Z4138,Z1418,Z1418⟩,(R u121 Z2100 121),Z2760⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2935 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z3911,Z954,Z954⟩,(R u63 Z1543 63),Z2324⟩,⟨⟨Z451,(R u112 Z3310 112),Z451,Z451⟩,⟨(R u7 Z1122 7),Z3988,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1716,(R u112 Z2482 112)⟩,⟨⟨Z610,Z3517,Z610,Z610⟩,⟨Z1298,Z4079,Z1298,Z1298⟩,(R u70 Z1946 70),(R u52 Z2655 52)⟩,⟨⟨(R u112 Z775 112),Z3749,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1453 u61 61),Z2148,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z2815 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1484,Z2198⟩,⟨⟨(R u71 Z311 71),(R (R Z3099 u116 116) u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3933,Z1013,Z1013⟩,(R Z1612 u64 64),Z2361⟩,⟨⟨(R u27 Z493 27),Z3372,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1174,Z4010,Z1174,Z1174⟩,Z1784,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z651 6),Z3589,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4103 u100 100),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z1999 71),Z2713⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2854 u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z3861,Z878,Z878⟩,Z1508,(R u112 Z2256 112)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z3954,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1630,(R u63 Z2399 63)⟩,⟨⟨(R Z552 u44 44),Z3415,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1215,Z4030,Z1215,Z1215⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨(R u7 Z694 7),Z3653,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1390,Z4123,Z1390,Z1390⟩,(R u57 Z2067 57),Z2745⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2900,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z916 27),Z3897,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1528,(R Z2299 u61 61)⟩,⟨⟨Z424,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z424,Z424⟩,⟨(R u70 Z1095 70),Z3972,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1681 65),(R u112 Z2467 112)⟩,⟨⟨Z578,Z3472,Z578,Z578⟩,⟨(R Z1263 u91 91),(R Z4051 u100 100),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1905,(R Z2642 u116 116)⟩,⟨⟨(R u71 Z730 71),Z3718,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1422 u91 91),Z4150,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u121 Z2107 121),Z2767⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2939 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,(R Z3915 u100 100),Z978,Z978⟩,(R u63 Z1550 63),Z2328⟩,⟨⟨Z459,Z3319,Z459,Z459⟩,⟨(R u7 Z1129 7),(R Z3992 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,(R u112 Z2486 112)⟩,⟨⟨Z618,Z3524,Z618,Z618⟩,⟨Z1307,Z4084,Z1307,Z1307⟩,(R u70 Z1951 70),(R u52 Z2659 52)⟩,⟨⟨(R u112 Z784 112),Z3757,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1459,Z2161,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2821 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3829,Z845,Z845⟩,Z1488,Z2211⟩,⟨⟨Z315,(R (R Z3104 u116 116) u122 122),Z315,Z315⟩,⟨(R Z1027 u5 5),Z3940,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1617,(R u112 Z2366 112)⟩,⟨⟨Z507,Z3378,Z507,Z507⟩,⟨Z1191,Z4016,Z1191,Z1191⟩,(R Z1795 u100 100),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z667 70),Z3596,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1378 27),(R Z4108 u100 100),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z2004 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3866,Z886,Z886⟩,Z1512,Z2265⟩,⟨⟨(R u1 Z386 1),Z3198,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z3958,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1637,(R u112 Z2410 112)⟩,⟨⟨Z556,Z3432,Z556,Z556⟩,⟨(R u57 Z1225 57),(R Z4036 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3663,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1394,Z4128,Z1394,Z1394⟩,(R u57 Z2076 57),Z2750⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2908 u116 116),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z931,Z3901,Z931,Z931⟩,Z1532,Z2307⟩,⟨⟨Z434,(R u112 Z3302 112),Z434,Z434⟩,⟨(R u70 Z1102 70),Z3976,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1687,(R u112 Z2471 112)⟩,⟨⟨Z590,Z3491,Z590,Z590⟩,⟨Z1283,Z4056,Z1283,Z1283⟩,(R u6 Z1923 6),Z2646⟩,⟨⟨Z745,Z3724,Z745,Z745⟩,⟨(R Z1426 u91 91),Z4155,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2124,Z2776⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z2943 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z983,Z3919,Z983,Z983⟩,Z1563,Z2336⟩,⟨⟨Z468,Z3324,Z468,Z468⟩,⟨(R u71 Z1144 71),Z3996,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1745 u100 100),(R u57 Z2493 57)⟩,⟨⟨(R Z627 u69 69),Z3563,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1318 u122 122),Z4088,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1971 7),(R u52 Z2663 52)⟩,⟨⟨(R u1 Z798 1),Z3778,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,(R Z2167 u122 122),Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3837,Z856,Z856⟩,Z1493,Z2219⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3148 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3944,Z1037,Z1037⟩,Z1621,(R u112 Z2371 112)⟩,⟨⟨(R Z525 u91 91),Z3385,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1198,Z4021,Z1198,Z1198⟩,Z1803,Z2547⟩,⟨⟨(R u70 Z674 70),Z3614,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1382 27),Z4113,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2023,Z2728⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2883 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z3875,Z895,Z895⟩,Z1517,Z2278⟩,⟨⟨(R u65 Z402 65),(R Z3206 u122 122),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z3962,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),Z2419⟩,⟨⟨Z565,Z3439,Z565,Z565⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4041,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1889,(R u52 Z2601 52)⟩,⟨⟨(R u71 Z714 71),Z3689,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1414,Z4134,Z1414,Z1414⟩,(R u57 Z2083 57),Z2754⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2926 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z949 u91 91),Z3905,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1537,Z2315⟩,⟨⟨Z443,(R u112 Z3306 112),Z443,Z443⟩,⟨(R u7 Z1113 7),Z3982,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1701,(R u112 Z2475 112)⟩,⟨⟨(R Z602 u5 5),Z3505,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4060,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),(R u52 Z2651 52)⟩,⟨⟨Z768,Z3739,Z768,Z768⟩,⟨Z1440,Z4160,Z1440,Z1440⟩,(R (R Z2141 u44 44) u58 58),Z2783⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z3028 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3925,Z991,Z991⟩,(R (R Z1586 u91 91) u127 127),Z2348⟩,⟨⟨Z473,Z3331,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4002,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z635 6),Z3569,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1328 27),Z4093,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u7 Z1977 7),(R u52 Z2667 52)⟩,⟨⟨(R u1 Z806 1),Z3789,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1476,Z2183,Z2803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
