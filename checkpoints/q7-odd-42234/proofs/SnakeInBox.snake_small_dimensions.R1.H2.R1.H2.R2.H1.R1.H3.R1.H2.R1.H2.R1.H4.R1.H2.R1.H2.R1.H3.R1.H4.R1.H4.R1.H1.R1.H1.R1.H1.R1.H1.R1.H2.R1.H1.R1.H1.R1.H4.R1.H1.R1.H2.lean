import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 62129722695761) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 12080021521) (lf 1351717) (lf 1351717)) (lf 103916399583387) (lf 119311307415701)) (node (node (lf 1695919) (lf 141304224751857) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 123157382692916) (lf 128104984289417) (lf 128104984289417)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 100615985504407) (lf 3260715) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 486445941139456068)) (node (node (lf 10805813403) (lf 12482723845) (lf 10805813403) (lf 10805813403)) (lf 101167217803412) (lf 14027432139) (lf 68727060930667))) (node (node (node (lf 1089541) (lf 141303419347177) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 15033171985) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977645) (lf 999917878962077846)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 16644489270) (lf 102816082665643) (lf 102816082665643)) (lf 292768064398032928) (lf 6376087583)) (node (node (lf 252219172996694036) (lf 3178821) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 62126769446957) (lf 138554169589866) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 7047012391)) (node (node (lf 10805829787) (lf 15704342533) (lf 10805829787) (lf 10805829787)) (lf 1515577) (lf 4058707078566841499718) (lf 110016824881924623630434348))) (node (node (node (lf 1630343) (lf 811059) (lf 1630343) (lf 1630343)) (node (lf 3691307043) (lf 105563317338136) (lf 3691307043) (lf 3691307043)) (lf 139100906021021) (lf 1794139)) (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 119859653066816) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595480224) (lf 53332555735073)) (node (node (lf 7969822190145161560200) (lf 3162451) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8855301943827497320592) (lf 1663051) (lf 57731139051561)) (node (node (lf 53328528777241) (lf 12080021511) (lf 53328528777241) (lf 53328528777241)) (lf 101717107974297) (lf 62127843418185) (lf 139104396091565))) (node (node (node (lf 918828892453732484) (lf 136904835801273) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663433) (lf 116559507521576) (lf 26940786663433) (lf 26940786663433)) (lf 35738356244511) (lf 14698496154)) (node (node (lf 7822230218758660702340) (lf 3244315) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906250925) (lf 117661971955796) (lf 15906250925) (lf 15906250925)) (lf 111063963566275) (lf 1153045214564843680)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834789) (lf 129207314800843) (lf 59930564976683)) (node (node (lf 8264866511433774596240) (lf 15033171975) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 136901614182553) (lf 5839151171) (lf 7584211023)))) (node (node (node (node (lf 548899) (lf 508967238280806448) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844155546) (lf 14295793812)) (node (node (lf 270353) (lf 141304224686273) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 16644472884) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 1826911)) (node (node (lf 118208171532435) (lf 3260721) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (lf 8412670172895966150788) (lf 486445941139210276)) (node (node (lf 12684894365) (lf 589829) (lf 12684894365) (lf 12684894365)) (lf 31339772698647) (lf 15906513101) (lf 59930565189709))) (node (node (node (lf 565253) (lf 141303419347121) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311901) (lf 136904298930391)) (node (node (lf 5570256915) (lf 3260675) (lf 5570256915) (lf 5570256915)) (node (lf 129205167038635) (lf 116560715481146) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744829) (lf 123710025195727)) (node (node (lf 88520954929301) (lf 3211591) (lf 88520954929301) (lf 88520954929301)) (lf 97318524526761) (lf 44535120453701) (lf 57181181886502)) (node (node (lf 10671579287) (lf 2031621) (lf 10671579287) (lf 10671579287)) (lf 35737953558569) (lf 13893198023) (lf 139104396091627))) (node (node (node (lf 684626317392527492) (lf 2039991) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100616656707747) (lf 119856968712216) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472877) (lf 51133398212635)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094042157) (lf 131954281152576) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 53332622835744)) (node (node (lf 32437673615379) (lf 3277149) (lf 32437673615379) (lf 32437673615379)) (lf 3557187619) (lf 58829979639883) (lf 132506789388457)) (node (node (lf 87046200935750735069642768) (lf 12482723847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136902151184567) (lf 101553901283135817486237712) (lf 9298240007368016167084))) (node (node (node (lf 385055) (lf 8389492828) (lf 385055) (lf 385055)) (node (lf 57727649128485) (lf 125355600674856) (lf 57727649128485) (lf 57727649128485)) (lf 4362592311) (lf 68725987057755)) (node (node (lf 30238247673875) (lf 3211553) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 128657088397396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412128323) (lf 7181475939)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538930286613) (lf 1679437) (lf 495454789460115498)) (node (node (lf 2885984291) (lf 15704342535) (lf 2885984291) (lf 2885984291)) (lf 9150418326558640242840) (lf 102157552558725185994768402) (lf 7449960495)))) (node (node (node (node (lf 1597573) (lf 141303419363565) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 589841) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026805) (lf 47834326425623)) (node (node (lf 1319057) (lf 141303956119745) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 12214403126) (lf 58827831877675) (lf 58827831877675)) (lf 864796144030826654) (lf 53332690001999)) (node (node (lf 7896026202252887867526) (lf 3277107) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8781505959783715651750) (lf 16644833376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47833655337027) (lf 130307497435301)) (node (node (lf 2214846491) (lf 14362001413) (lf 2214846491) (lf 2214846491)) (lf 252231819058266134) (lf 5436465227) (lf 68727060930661))) (node (node (node (lf 1613957) (lf 132506789224625) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 2031633) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 123709622493337)) (node (node (lf 84672462880915) (lf 3227913) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167022243) (lf 125356808634426) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744817) (lf 122610245099727)) (node (node (lf 119307817394325) (lf 3195211) (lf 119307817394325) (lf 119307817394325)) (lf 132503030849705) (lf 44535120437257) (lf 7584161893)) (node (node (lf 14966579351) (lf 139271) (lf 14966579351) (lf 14966579351)) (lf 35737953542169) (lf 16040714439) (lf 130307900350669))) (node (node (node (lf 9887797121271134814212) (lf 17249018073) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819747502366670982) (lf 131951596797976) (lf 819747502366670982) (lf 819747502366670982)) (lf 7084401006900703232156) (lf 423388948615217178)) (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 14362001480) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 123710025179297)) (node (node (lf 10404368998033204142098) (lf 3228009) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691405331) (lf 12175328519692063703115) (lf 131957033566376)) (node (node (lf 106113677910169) (lf 589831) (lf 106113677910169) (lf 106113677910169)) (lf 106115288703129) (lf 1008921229322190992) (lf 9298240007367613317292))) (node (node (node (lf 1302673) (lf 141304224653501) (lf 1302673) (lf 1302673)) (node (lf 3837174995301750325284) (lf 138549740404776) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 34638576148511) (lf 51133398294557)) (node (node (lf 30238650327059) (lf 3309861) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 811075)) (node (node (lf 4093878299) (lf 10200743941) (lf 4093878299) (lf 4093878299)) (lf 252230719546621972) (lf 7315497035) (lf 131407411765419)) (node (node (lf 3422871587) (lf 2031623) (lf 3422871587) (lf 3422871587)) (lf 32439015923739) (lf 46734814781461) (lf 909359)))) (node (node (node (node (lf 1335443) (lf 132507192074449) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 14362001425) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 51682885550102)) (node (node (lf 1543675923) (lf 1157563659344150720) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 123157516910646) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35737953509409) (lf 6510338079)) (node (node (lf 18143619768341) (lf 3309881) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 16644866148) (lf 62125695688745) (lf 62125695688745)) (lf 5839069255) (lf 129757741613220)) (node (node (lf 6375596059) (lf 15033171973) (lf 6375596059) (lf 6375596059)) (lf 12416639143) (lf 6375989323) (lf 68727060930605))) (node (node (node (lf 581639) (lf 9445818464107209818288) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 92369177608216) (lf 3154452519) (lf 3154452519)) (lf 103916399665325) (lf 1008925627905638552)) (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944578930204834) (lf 138550948364346) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728433) (lf 1843297)) (node (node (lf 7969714099905612644488) (lf 3178833) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607917) (lf 3837283095438648967176) (lf 7584161833)) (node (node (lf 35736342749209) (lf 10200743943) (lf 35736342749209) (lf 35736342749209)) (lf 11511056563710617518104) (lf 53331750412361) (lf 139104396091621))) (node (node (node (lf 1286277) (lf 16711884985) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 100066832859176) (lf 26940786663461) (lf 26940786663461)) (lf 9298010295745849426076) (lf 14899962058)) (node (node (lf 117110136316053) (lf 3227927) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992683) (lf 15704342600) (lf 12684992683) (lf 12684992683)) (lf 3615931174303144902723) (lf 123709622460577)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 1482805) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 123705863938201) (lf 14362001415) (lf 123705863938201) (lf 123705863938201)) (lf 136901614280857) (lf 6107603027) (lf 62129856929839))) (node (node (node (lf 1433735) (lf 140754468831420) (lf 1433735) (lf 1433735)) (node (lf 128104447402149) (lf 12080185396) (lf 128104447402149) (lf 128104447402149)) (lf 4228309039) (lf 68725987057749)) (node (node (lf 84023517438318590189256710) (lf 3326247) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 131955757547606) (lf 7449468971) (lf 7449468971)) (lf 97926681115943859833552900) (lf 1876069)) (node (node (lf 6241394717) (lf 12080021509) (lf 6241394717) (lf 6241394717)) (lf 103916265447573) (lf 6241755205) (lf 129758144315562)) (node (node (lf 11208532131) (lf 10200743953) (lf 11208532131) (lf 11208532131)) (lf 270248416591036442) (lf 50583239802900) (lf 131957436268718))))) (node (node (node (node (node (lf 548871) (lf 62129722695729) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 12080783412) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 14497259716)) (node (node (lf 927837191354318982) (lf 141304224751841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 125356405981236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372719) (lf 68725718556701)) (node (node (lf 118208171548823) (lf 3309867) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 128657491050586) (lf 16040468655) (lf 16040468655)) (lf 954875284410613892) (lf 486445941139456036)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 103366241058964) (lf 13758980293) (lf 62129722712141))) (node (node (node (lf 73733) (lf 132507057856721) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 15033573472) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977629) (lf 123709622509781)) (node (node (lf 3422740499) (lf 3195139) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 138550679928886) (lf 129204361732267) (lf 129204361732267)) (lf 292766964886405152) (lf 6376054863)) (node (node (lf 252215324504653832) (lf 3227973) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 62126769446953) (lf 16644964464) (lf 62126769446953) (lf 62126769446953)) (lf 113263053914246) (lf 6644359207)) (node (node (lf 10805829783) (lf 15704563818) (lf 10805829783) (lf 10805829783)) (lf 35737953558581) (lf 14027448523) (lf 110016824868412175078228012))) (node (node (node (lf 1122313) (lf 679987) (lf 1122313) (lf 1122313)) (node (lf 3691372583) (lf 10201137176) (lf 3691372583) (lf 3691372583)) (lf 106115557138605) (lf 52233044189211)) (node (node (lf 83417800140907063963435012) (lf 3244303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009387) (lf 123158187999296) (lf 4094009387) (lf 4094009387)) (lf 9445602264933327044768) (lf 53332622934096)) (node (node (lf 1269787) (lf 3277139) (lf 1269787) (lf 1269787)) (lf 8855301943827363070096) (lf 43435877294147) (lf 62129453998121)) (node (node (lf 53330676293661) (lf 12080701492) (lf 53330676293661) (lf 53330676293661)) (lf 136901614297269) (lf 62128917192781) (lf 139104127590605))) (node (node (node (lf 253969) (lf 1153058409375531192) (lf 253969) (lf 253969)) (node (lf 31338833174537) (lf 117659019165736) (lf 31338833174537) (lf 31338833174537)) (lf 4362592315) (lf 122060489179290)) (node (node (lf 7822230220957683957892) (lf 3277083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 119860995244116) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 9445746397715736690848)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 33538661834773) (lf 129207314768067) (lf 495455339820105802)) (node (node (lf 8265006124671624773776) (lf 15033491552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084382990303170461848) (lf 5839151123) (lf 7584210991)))) (node (node (node (node (lf 9518817198302440767492) (lf 508967238012370992) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 103366643761306) (lf 118761551593620)) (node (node (lf 401425) (lf 141304224555201) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 864796144299327662) (lf 53332690034775)) (node (node (lf 118209782145171) (lf 3309873) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 125359358771296) (lf 12819226791) (lf 12819226791)) (lf 1026937276964839556) (lf 130307766132933)) (node (node (lf 12684861589) (lf 1089608) (lf 12684861589) (lf 12684861589)) (lf 30239992635415) (lf 15906480325) (lf 59930565189677))) (node (node (node (lf 1122437) (lf 132507057660081) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 15704662122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810925) (lf 123709622509721)) (node (node (lf 10134659219) (lf 3326211) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 117660227125306) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389105) (lf 123710025195679)) (node (node (lf 84122774184073) (lf 3227975) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783085) (lf 57729259987013) (lf 60480119423014)) (node (node (lf 12819095707) (lf 2031749) (lf 12819095707) (lf 12819095707)) (lf 35737953558553) (lf 14966972619) (lf 132507057873101))) (node (node (node (lf 756683911430455428) (lf 1761463) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100617059377319) (lf 123155503644696) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472861) (lf 50033349713947)) (node (node (lf 99516071190675) (lf 3178773) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 16644571200) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 53332488618016)) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (lf 3557187603) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 87046201075363972919820304) (lf 12483354682) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 136901614297257) (lf 132505178595533) (lf 8855504637150434525356))) (node (node (node (lf 647199) (lf 8389492796) (lf 647199) (lf 647199)) (node (lf 31338833158153) (lf 128654135607336) (lf 31338833158153) (lf 31338833158153)) (lf 4362592303) (lf 53332555816989)) (node (node (lf 30238650343447) (lf 3277089) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (lf 55531042021443) (lf 6778806339)) (node (node (lf 1286173) (lf 1187845) (lf 1286173) (lf 1286173)) (lf 31339638464533) (lf 5436448843) (lf 131407546245323)) (node (node (lf 3422855203) (lf 15704580202) (lf 3422855203) (lf 3422855203)) (lf 9150449853405433495704) (lf 1744981) (lf 7449960527)))) (node (node (node (node (lf 1204359) (lf 132507192107217) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1187912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222026781) (lf 51682885648454)) (node (node (lf 1450129) (lf 141303419248833) (lf 1450129) (lf 1450129)) (node (lf 58827026554915) (lf 116560447045686) (lf 58827026554915) (lf 58827026554915)) (lf 860289795624386718) (lf 6510338135)) (node (node (lf 7896026205551489900678) (lf 3211577) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (lf 4899528771) (lf 129757943210180)) (node (node (lf 2214846487) (lf 14362386518) (lf 2214846487) (lf 2214846487)) (lf 279253966913847318) (lf 5436465223) (lf 62129722662989))) (node (node (node (lf 73735) (lf 9445818464107210014928) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 2031761) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187757) (lf 136903762026649)) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 122610245099679)) (node (node (lf 119307280490633) (lf 3244363) (lf 119307280490633) (lf 119307280490633)) (lf 132504104607919) (lf 57729796874249) (lf 7047258185)) (node (node (lf 14966841503) (lf 1187847) (lf 14966841503) (lf 14966841503)) (lf 31339638497305) (lf 16040845519) (lf 130307900350637))) (node (node (node (lf 1286289) (lf 17249018041) (lf 1286289) (lf 1286289)) (node (lf 819750800968704134) (lf 16644243480) (lf 819750800968704134) (lf 819750800968704134)) (lf 9298023808194401697964) (lf 414381199000682522)) (node (node (lf 117110136283283) (lf 3326229) (lf 117110136283283) (lf 117110136283283)) (node (lf 3984766962290204688420) (lf 14630469704) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 6644359235) (lf 141302345490641)) (node (node (lf 87421711769747) (lf 3178861) (lf 87421711769747) (lf 87421711769747)) (lf 3959840803) (lf 120410416455883) (lf 136355080077480)) (node (node (lf 123705863954585) (lf 1105992) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184565) (lf 1080978823360118928) (lf 1957999))) (node (node (node (lf 1433745) (lf 17181941996) (lf 1433745) (lf 1433745)) (node (lf 3837174991453258285064) (lf 100067638165556) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4228341815) (lf 68725718605901)) (node (node (lf 47832446984211) (lf 3162407) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 811043)) (node (node (lf 6241361947) (lf 10201636888) (lf 6241361947) (lf 6241361947)) (lf 270245118056103956) (lf 5436448837) (lf 130857723322570)) (node (node (lf 3422904355) (lf 2031751) (lf 3422904355) (lf 3422904355)) (lf 279256166205636650) (lf 51132995510293) (lf 132507192090831)))) (node (node (node (node (lf 1597587) (lf 132507192074417) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 14362484822) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 423386199232135190)) (node (node (lf 1812111379) (lf 1157563658807279808) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 125356540198966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 292768064666533936) (lf 6376087639)) (node (node (lf 31337759301653) (lf 3326265) (lf 31337759301653) (lf 31337759301653)) (node (lf 62126769446959) (lf 138553766936676) (lf 62126769446959) (lf 62126769446959)) (lf 5839052867) (lf 1062977070777794724)) (node (node (lf 6375596055) (lf 15033475168) (lf 6375596055) (lf 6375596055)) (lf 12416639127) (lf 6375989319) (lf 68726792429645))) (node (node (node (lf 1122439) (lf 9445818464106941382832) (lf 1122439) (lf 1122439)) (node (lf 3691323431) (lf 98966247473176) (lf 3691323431) (lf 3691323431)) (lf 103916399665309) (lf 1117012018962530456)) (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064422562) (lf 12885491776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7121298999747529801888) (lf 53332690051153)) (node (node (lf 7969822190145161576596) (lf 3211601) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607913) (lf 468414498119122952) (lf 7047028777)) (node (node (lf 53328528793625) (lf 10201653272) (lf 53328528793625) (lf 53328528793625)) (lf 11511056563710483300376) (lf 62127843434569) (lf 132507057823949))) (node (node (node (lf 1417373) (lf 141303956185305) (lf 1417373) (lf 1417373)) (node (lf 31338833174565) (lf 102265856147496) (lf 31338833174565) (lf 31338833174565)) (lf 9298023808193998979228) (lf 122060489179290)) (node (node (lf 117110136348821) (lf 3277079) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218155) (lf 16107044936) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 1153045214564909264)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 33538930286643) (lf 129207314784459) (lf 61030211084331)) (node (node (lf 123708011454621) (lf 14362402902) (lf 123708011454621) (lf 123708011454621)) (lf 106115288604825) (lf 5704933443) (lf 925807))) (node (node (node (lf 1695879) (lf 16980476092) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 116560312827956) (lf 128104447402121) (lf 128104447402121)) (lf 4228309023) (lf 53332555767837)) (node (node (lf 87421443301523) (lf 3162411) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 16644751446) (lf 4228243495) (lf 4228243495)) (lf 117111747289283) (lf 59930162520133)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 103915996881045) (lf 7315497029) (lf 130857655943338)) (node (node (lf 11476967587) (lf 10201735192) (lf 11476967587) (lf 11476967587)) (lf 279255615845777434) (lf 46734747664404) (lf 131957436039342))))) (node (node (node (node (node (lf 286739) (lf 508967238281003088) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 12214255633) (lf 55528088969251) (lf 55528088969251)) (lf 104466222637226) (lf 14497259668)) (node (node (lf 1187857) (lf 141304224751809) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 128654940913716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372703) (lf 105180088500219139439820828)) (node (node (lf 118209782161559) (lf 3178801) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (lf 1026932878448541828) (lf 468429893160960036)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 846777897163456660) (lf 15906480331) (lf 62129722712109))) (node (node (node (lf 172037) (lf 132507057856689) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 15301640209) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311925) (lf 136903762043093)) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 105565599039546) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421881) (lf 6376054815)) (node (node (lf 252219172996694024) (lf 3293509) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 91880723694654925561987088) (lf 138554572243056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 117661100425350) (lf 60480119652422)) (node (node (lf 12819112095) (lf 16107044869) (lf 12819112095) (lf 12819112095)) (lf 31339772813353) (lf 14966989007) (lf 110016824881924623227781164))) (node (node (node (lf 40134926082057) (lf 6577340466) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 116558433779736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138589) (lf 51133398278219)) (node (node (lf 83418980732527781374738436) (lf 3260687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234859) (lf 125357211287616) (lf 7315234859) (lf 7315234859)) (lf 9445602263833815416992) (lf 53332622934048)) (node (node (lf 32437673631771) (lf 3342675) (lf 32437673631771) (lf 32437673631771)) (lf 3691421747) (lf 58829979623499) (lf 13282160193960214593576)) (node (node (lf 53330676293657) (lf 12214255623) (lf 53330676293657) (lf 53330676293657)) (lf 106115288719529) (lf 62128917192777) (lf 139104127590573))) (node (node (node (lf 253959) (lf 2072701) (lf 253959) (lf 253959)) (node (lf 31339370061861) (lf 119858042454056) (lf 31339370061861) (lf 31339370061861)) (lf 35738356211759) (lf 53332555817045)) (node (node (lf 7822230220957885309060) (lf 3293467) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906218149) (lf 123159530176596) (lf 15906218149) (lf 15906218149)) (lf 46734143692867) (lf 1153045214162190496)) (node (node (lf 120409073868947) (lf 57349) (lf 120409073868947) (lf 120409073868947)) (lf 29140480991253) (lf 981897982156300482) (lf 495455339820105770)) (node (node (lf 1335331) (lf 15301640199) (lf 1335331) (lf 1335331)) (lf 9150449853405433594024) (lf 6107586627) (lf 909419)))) (node (node (node (node (lf 1204357) (lf 508966138500743216) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 12885426193) (lf 55528894308389) (lf 55528894308389)) (lf 104466155389082) (lf 1761367)) (node (node (lf 663569) (lf 141303956250849) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 102266795671606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 864796144299327646) (lf 6510338139)) (node (node (lf 6715326495144419672198) (lf 3162419) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 130307766132901)) (node (node (lf 846764701413228692) (lf 14227767301) (lf 846764701413228692) (lf 846764701413228692)) (lf 279253966913945638) (lf 1062963875027697860) (lf 68726792478797))) (node (node (node (lf 1220741) (lf 141303419314385) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 16107044881) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570810909) (lf 136903762043033)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744825) (lf 123710025162959)) (node (node (lf 88520954912905) (lf 3342663) (lf 88520954912905) (lf 88520954912905)) (lf 132503030849709) (lf 57729796874311) (lf 60479716769830)) (node (node (lf 14966579355) (lf 16912449541) (lf 14966579355) (lf 14966579355)) (lf 31339772715033) (lf 16040714443) (lf 132507057873069))) (node (node (node (lf 368669) (lf 16644751542) (lf 368669) (lf 368669)) (node (lf 100617059360931) (lf 125354526933016) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971885) (lf 423388948615282762)) (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 138551351017536) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 123710025179345)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (lf 3959873587) (lf 12175256455500821782594) (lf 136905372803241)) (node (node (lf 106113677910173) (lf 12885426183) (lf 106113677910173) (lf 106113677910173)) (lf 136901614297241) (lf 132506252353743) (lf 9298240007368015970476))) (node (node (node (lf 647215) (lf 8389361724) (lf 647215) (lf 647215)) (node (lf 57728185999397) (lf 131952670539816) (lf 57728185999397) (lf 57728185999397)) (lf 4362592287) (lf 51133398294605)) (node (node (lf 47830836387863) (lf 3178789) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719403) (lf 16644735060) (lf 3288719403) (lf 3288719403)) (lf 46734412161093) (lf 6778806307)) (node (node (lf 2214830107) (lf 1089553) (lf 2214830107) (lf 2214830107)) (lf 270246767524986916) (lf 5167996997) (lf 131407546245291)) (node (node (lf 6644080675) (lf 16107044871) (lf 6644080675) (lf 6644080675)) (lf 1531963) (lf 51132995625029) (lf 7449960495)))) (node (node (node (node (lf 1335431) (lf 132507192107185) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 14227767313) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311931) (lf 51682885648406)) (node (node (lf 1712273) (lf 1157563659344281824) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 117659958689846) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 53332690001951)) (node (node (lf 7896026205551422750854) (lf 3227961) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 26941189365801) (lf 128658162139236) (lf 26941189365801) (lf 26941189365801)) (lf 47834058006599) (lf 129757943210148)) (node (node (lf 2080595991) (lf 14630469637) (lf 2080595991) (lf 2080595991)) (lf 279253416822489110) (lf 6376005711) (lf 62129722662957))) (node (node (node (lf 188423) (lf 9445818464107210014896) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 16912449553) (lf 2751782947) (lf 2751782947)) (lf 106115557187741) (lf 136904298930329)) (node (node (lf 29138736029715) (lf 3195149) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 131953878499386) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728441) (lf 1008928926440472734)) (node (node (lf 119309428007061) (lf 3293515) (lf 119309428007061) (lf 119309428007061)) (lf 106114751766697) (lf 468418346611163204) (lf 7047258153)) (node (node (lf 8191210140627843104918) (lf 1105937) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953443865) (lf 8781650092566125297862) (lf 139104127639757))) (node (node (node (lf 1417361) (lf 16712016089) (lf 1417361) (lf 1417361)) (node (lf 819750800901554310) (lf 138548666662936) (lf 819750800901554310) (lf 819750800901554310)) (lf 9298023808194401697948) (lf 423388398255423514)) (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 15033172040) (lf 11879686315) (lf 11879686315)) (lf 5570650179) (lf 123710025113761)) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (lf 3959840787) (lf 129206509478091) (lf 136355549880488)) (node (node (lf 123708011454623) (lf 14227767303) (lf 123708011454623) (lf 123708011454623)) (lf 101716973658265) (lf 1080987069898653840) (lf 7584211051))) (node (node (node (lf 1695889) (lf 140754468831420) (lf 1695889) (lf 1695889)) (node (lf 3837174995301750325256) (lf 102266661453876) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4228341807) (lf 68725718605853)) (node (node (lf 47832447049751) (lf 3211559) (lf 47832447049751) (lf 47832447049751)) (node (lf 3154468903) (lf 125358687682646) (lf 3154468903) (lf 3154468903)) (lf 97926090784102505085681668) (lf 7181459523)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 270246767524872212) (lf 6241787981) (lf 130857723322538)) (node (node (lf 6644129827) (lf 16912449543) (lf 6644129827) (lf 6644129827)) (lf 279256166205636634) (lf 50583239802948) (lf 132507192090799)))) (node (node (node (node (lf 1597603) (lf 141303419363537) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 14630469649) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 14967054551)) (node (node (lf 3422724115) (lf 1157561459784024256) (lf 3422724115) (lf 3422724115)) (node (lf 10994736881380318609451) (lf 128655075131446) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 292768064666533920) (lf 52232909938719)) (node (node (lf 31338296188951) (lf 3277117) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737416605737) (lf 131957099724906) (lf 35737416605737) (lf 35737416605737)) (lf 5839118407) (lf 7047241799)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 12819292327) (lf 7449731143) (lf 68726792429613))) (node (node (node (lf 1237127) (lf 9445818463007429755056) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 100065759117336) (lf 30239724199971) (lf 30239724199971)) (lf 139100906021045) (lf 1117015867454570648)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 53332690051105)) (node (node (lf 7969822186296669536392) (lf 3293521) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7084346957107568115856) (lf 468418346611163144) (lf 62129454227529)) (node (node (lf 53330676293663) (lf 11274616839) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719541) (lf 62128917192783) (lf 132507057823917))) (node (node (node (lf 1679517) (lf 141303956185273) (lf 1679517) (lf 1679517)) (node (lf 57727112241189) (lf 105564391079976) (lf 57727112241189) (lf 57727112241189)) (lf 1564735) (lf 14899962010)) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686309) (lf 2031688) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 1013431976446263456)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (lf 31339638579237) (lf 120410416439491) (lf 59930565173323)) (node (node (lf 123708011454617) (lf 14630469639) (lf 123708011454617) (lf 123708011454617)) (lf 136902151184553) (lf 5704933395) (lf 7584211023))) (node (node (node (lf 1433759) (lf 140754468831420) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 117659824472116) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405495) (lf 68725987057741)) (node (node (lf 100615582834835) (lf 3195179) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 138552827412566) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 6241361941) (lf 12214255621) (lf 6241361941) (lf 6241361941)) (lf 103366442524836) (lf 7315628109) (lf 1941613)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 105016045559979) (lf 414377900465750036) (lf 131407344681134))))) (node (node (node (node (node (lf 548883) (lf 508967238281003056) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 12215001142) (lf 55528894275619) (lf 55528894275619)) (lf 104466222637210) (lf 118761551593620)) (node (node (lf 139273) (lf 141304224686305) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 131953475846196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309487) (lf 105181121517887267174711324)) (node (node (lf 100615985488019) (lf 3211569) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 16644784218) (lf 12819226795) (lf 12819226795)) (lf 1026937276495052932) (lf 486444291670442020)) (node (node (lf 10805813397) (lf 12885991488) (lf 10805813397) (lf 10805813397)) (lf 1499191) (lf 14027432133) (lf 68726792478821))) (node (node (node (lf 303109) (lf 141303419347153) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 15302008932) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311917) (lf 119311441764505)) (node (node (lf 3422773267) (lf 3227907) (lf 3422773267) (lf 3422773267)) (node (lf 129204227498147) (lf 12482838586) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421857) (lf 123710025195735)) (node (node (lf 252219172996677640) (lf 3342661) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 91882494582086001678942224) (lf 16913465468) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 117661570228358) (lf 60480119652390)) (node (node (lf 14966595743) (lf 16107217008) (lf 14966595743) (lf 14966595743)) (lf 31339772813337) (lf 16040730831) (lf 132507057873125))) (node (node (node (lf 79790579942186610048679940) (lf 2040023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 117657945423896) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472885) (lf 51133398278171)) (node (node (lf 83418980840616371454885892) (lf 3293455) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703013) (lf 128655746220096) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 436900847076114464)) (node (node (lf 50031738724379) (lf 3178845) (lf 50031738724379) (lf 50031738724379)) (lf 3959857203) (lf 58829174300739) (lf 136905372803301)) (node (node (lf 87045020344130017658339344) (lf 12214919222) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115288719513) (lf 101553310987325458780586000) (lf 9298240007368016167116))) (node (node (node (lf 385031) (lf 68726792364093) (lf 385031) (lf 385031)) (node (lf 26940786647049) (lf 123156577386536) (lf 26940786647049) (lf 26940786647049)) (lf 35738356211743) (lf 53332555817037)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 125358553464916) (lf 15906349229) (lf 15906349229)) (lf 55530236715075) (lf 827491)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538930286629) (lf 1053955576194228418) (lf 495455339819909162)) (node (node (lf 2617548835) (lf 15301927012) (lf 2617548835) (lf 2617548835)) (lf 9150449853405433594008) (lf 6107586579) (lf 7449960527)))) (node (node (node (node (lf 1335429) (lf 132507192107241) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 12886089792) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 52232641470487)) (node (node (lf 1187977) (lf 141303956250817) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (lf 864796144299262110) (lf 53332690034719)) (node (node (lf 7895918115861830975622) (lf 3227955) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (lf 43435608825923) (lf 128108474179749)) (node (node (lf 1302559) (lf 14228168788) (lf 1302559) (lf 1302559)) (lf 279253966913945622) (lf 1695823) (lf 68726792478765))) (node (node (node (lf 1351813) (lf 141303419314353) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 16107315312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95507501207548606221221916) (lf 136904298930389)) (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 123157785346106) (lf 129205167055019) (lf 129205167055019)) (lf 106115691323553) (lf 123710025162911)) (node (node (lf 101715631349909) (lf 3162443) (lf 101715631349909) (lf 101715631349909)) (lf 106114751783081) (lf 57729796874309) (lf 1908841)) (node (node (lf 12819095703) (lf 16912523388) (lf 12819095703) (lf 12819095703)) (lf 35737953542185) (lf 14966972615) (lf 139104127639781))) (node (node (node (lf 630813) (lf 17249018089) (lf 630813) (lf 630813)) (node (lf 783718705347707014) (lf 128653061865496) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100905971869) (lf 423388948615282714)) (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 14227767368) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 141302345490649)) (node (node (lf 10404224882845128286226) (lf 3211625) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3691405347) (lf 12175328513094859710530) (lf 136355549880548)) (node (node (lf 123705863954589) (lf 12886007872) (lf 123705863954589) (lf 123705863954589)) (lf 106115288703145) (lf 132506252353741) (lf 9298226494919463764140))) (node (node (node (lf 9961593105864873607174) (lf 68726725247036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31339370061833) (lf 16644374568) (lf 31339370061833) (lf 31339370061833)) (lf 34638576148527) (lf 68725718605909)) (node (node (lf 47832447000599) (lf 3227941) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 138552693194836) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 876643)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 270246767524986900) (lf 6241755211) (lf 130307900137643)) (node (node (lf 2886000675) (lf 16107233392) (lf 2886000675) (lf 2886000675)) (lf 33539064422427) (lf 51132995624981) (lf 909391)))) (node (node (node (node (lf 1597575) (lf 141303419363561) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 14228267092) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 47834259308566)) (node (node (lf 1204243) (lf 1157563659344281792) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 119858981978166) (lf 58827831861283) (lf 58827831861283)) (lf 35738222010417) (lf 6510338127)) (node (node (lf 1253401) (lf 3277113) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 131956697071716) (lf 35737416622121) (lf 35737416622121)) (lf 5302198343) (lf 127558718357668)) (node (node (lf 4228112411) (lf 14630821978) (lf 4228112411) (lf 4228112411)) (lf 12819308727) (lf 5302214727) (lf 68727060930637))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472891) (lf 1117015867454570708)) (node (node (lf 46730922074131) (lf 3244301) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064430763) (lf 16644522042) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557105825) (lf 1004422578034032798)) (node (node (lf 6789122479188201341064) (lf 3342667) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 360328107062231048) (lf 7584161865)) (node (node (lf 1318945) (lf 1187975) (lf 1318945) (lf 1318945)) (lf 11511025036863824265240) (lf 1712209) (lf 139104127639725))) (node (node (node (lf 1679505) (lf 16712016057) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (lf 9298023808194401632412) (lf 122610245001371)) (node (node (lf 117108525703317) (lf 3211543) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 15301640264) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 141302345490593)) (node (node (lf 120407194837147) (lf 3244397) (lf 120407194837147) (lf 120407194837147)) (lf 92484965266054652776169490) (lf 120410282221763) (lf 1925227)) (node (node (lf 106113677893785) (lf 14228185172) (lf 106113677893785) (lf 106113677893785)) (lf 136901614280873) (lf 5839167571) (lf 7584211051))) (node (node (node (lf 1302663) (lf 17181941948) (lf 1302663) (lf 1302663)) (node (lf 3837174995301750308872) (lf 105565196386356) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4228341791) (lf 53332555767885)) (node (node (lf 84022336846697872777953286) (lf 3227943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 128657222615126) (lf 4228243499) (lf 4228243499)) (lf 97926681079912863791333380) (lf 7181459491)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 103916265447589) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 3615787041520735256611) (lf 16912539772) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279256166205571098) (lf 414377900465750036) (lf 131957436268750)))) (node (node (node (node (lf 873787397950718084) (lf 132507191877809) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 14630920282) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 14967038103)) (node (node (lf 5570207763) (lf 3162371) (lf 5570207763) (lf 5570207763)) (node (lf 96218878664867) (lf 131953610063926) (lf 96218878664867) (lf 96218878664867)) (lf 292768064666468384) (lf 6376087631)) (node (node (lf 31337759285257) (lf 3350935) (lf 31337759285257) (lf 31337759285257)) (node (lf 62125695672361) (lf 16644915306) (lf 62125695672361) (lf 62125695672361)) (lf 98530627489893313900199942) (lf 7047241767)) (node (node (lf 3468267126628559306774) (lf 15301910628) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 855785096552431766) (lf 7449862223) (lf 110016382146554406048989228))) (node (node (node (lf 1368199) (lf 811091) (lf 1368199) (lf 1368199)) (node (lf 3154436131) (lf 102264782405656) (lf 3154436131) (lf 3154436131)) (lf 139100906021037) (lf 1117015867454554264)) (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703019) (lf 117660629778496) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 53332689952801)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8855234388183685070992) (lf 468418346611146760) (lf 62129454227497)) (node (node (lf 35736342732825) (lf 11275395112) (lf 35736342732825) (lf 35736342732825)) (lf 101717107974313) (lf 53331750395977) (lf 139104396091597))) (node (node (node (lf 1679533) (lf 141303956054201) (lf 1679533) (lf 1679533)) (node (lf 31339370061863) (lf 11274879016) (lf 31339370061863) (lf 31339370061863)) (lf 35738356244535) (lf 122060489179290)) (node (node (lf 7822122132367603810436) (lf 3195163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685025453) (lf 16912449608) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 1153045214564909216)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 31339638579221) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 7084274890716363292816) (lf 14630838362) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 136902151184537) (lf 6107619411) (lf 7584210991))) (node (node (node (lf 1695903) (lf 7449862207) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 119858847760436) (lf 128105521225897) (lf 128105521225897)) (lf 106115691405487) (lf 68725987057693)) (node (node (lf 118207768879251) (lf 3244331) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 59930430971941)) (node (node (lf 6241624093) (lf 12214902838) (lf 6241624093) (lf 6241624093)) (lf 103366442524820) (lf 3984911095072614334532) (lf 62129722712165)) (node (node (lf 93469629776035) (lf 11275477032) (lf 93469629776035) (lf 93469629776035)) (lf 105016045559963) (lf 50583239688212) (lf 1974385))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3286650849a9a171ba43814d0990820e32683c38f16d60e32461c8c300dd32362398c8c9a0b1e044344d038122023c1ec863319e53406100870299ff177c6554b3b80162cec4734cfd8fb633ee11d872a99f321043934cf78b8a1f6c4024cf58ff61dca679c0d9028133c60498091196e1312677c77d10d133b620d886c99d70244047810519d30f3409f4ce78faa3396377872499c70d141b64ca1881e1df443a450d8a1a328266fc0b319bd3386069838287cb0f9406c83ea99bf138c3034cdd841a2e3a66dc20d0e0933663be870099af07143624cd5817e0dc2669c23b0e4d33462e286c2999f211c5194ccd868a2112665c20d06d93326191849a998f13c43844cc5841a1c22661c105078e04fa660c1750d8932fe27185f4997b08ec4ff4cbb8bae310265cc0b3192932de207886c996b08341b84cb380ea01c435a4cb181ce32be50d8cad8bae1852655c0ef0c2932a61918806994f13c42fa4ca58f0e1c0a651c5d70be932863e98724993f1ba43bf8702993b0f245034c9b881e21ea64ccc931435325e34986c2992b175c2fc4bb18a322ec2649c5d70cf217e2648c093012201cc03884c3191f21242494c8d869a0e3a645c259100d32262e2880c990f117423984c1086e282a642c4ef0e01320e27385110a7532062f088a098ff1e1c4374c7d88be0e3a63dca2318f319e44344c77910e21f263ac77d10f531ce0e28c7188c61272637c67b18db176c2ee8b3e98d71ba43c484f30e0131a63c3886a98cf0d344224c659092281a631c34518c311a41c648a392c6228a62fc5c518bb1f5c4024c5b83862d365a6806e98b303bc1c84c578b8a201262ac345071d314e3b487650ae21532628c3d70519313e05d836e989b02fc5e64c4b8fca28aa624c7e50e4d311e208849c916722cc0284c45841a2e42621c5d7168b02fc2fc48a191422d12620c5190c2530fe212886c987b02fc1b74c3b89e21c02497c291052e193c3268147029a152c2a28b3e8a132584497445589ba160c284445388aa016c2294c29911230a25f9c5cf17e52ede2258bb6987316242c38712986b30d461bc7c310e530d65e1887298671d0c56e4c31961618a457a4c21984230c452f873f15ad30c63a1873d14d130be3988af49843308458b4c2790e61f0c3e28c26985b30ac3978c2901260254509883d0e821ee45134c2b8e5e00bc018898b0e821c5c4cf4c2990e61f043df8c2780c23096225887698470ecc022812698432b6c3a08a6c983f1ccc39a8a5e983b16b42d1883a9837111c1bf4c018d5a1b6a5fec30d05152fee181883297f31df43894bed84620e325dfc9a9177e2fb45fd872f109225f45fc8979074a2ff44ba4bfb874230044b888471836218a5f6cbbf13522fb4424897d07462614448888f17f626625f6c9a9180225c44bc884710a22fb44c84c1b983626425dfc9a917fe2fe45df897897f32fe4600897118362fb660c8bec983718cc5f64c1981b218125dac72f0e8e2ed213bc32304ed305e0db813e980330044d44c15844a304e3a48714982314643924c0f92fa212c4c84c0d844a1d243d38714981710541fa4c09879e2f5a5dec3cf1779301e014802517813016218837c91930f3c19d84ba915b01bc45688c89807106c1fa4bfb934a2fec4c44c0197f203bc5ffc84912f92ff63a58bb497f700a401185c50e6e14fa5fcc84713212fde3dd806097eb111c43b4bf38f7620f25f2c7bf17c92fc63ed8bef8dce1c925f6cbcf13192fae37387db0e621c9a5f4c30b01052f9e34686690d892f963e0806097c71f9439648dd92c223725f0c0250046049a5efc1b30921237e4b188de97bb10dc2034bdb8e622e3a5ecc40f06e92f5e19d84c297ab10f42034bd38a322f463738728979f00a40128bcd8bae17ea5e5c41510d92f2635885610cc52f1e353865c978b13ec3014bc38f8a01825e0c6790bfd2efe0138025068a0dc25dec33b09892eee1ee8bb986760a2a5dbc44900c12ed65d7899c97671bbc5d8c7e50e492ebe3738029004e1c125d6c66910d92eae28b87249753118c24d48f792be23da5d3c027004a0dc25d2c7af10e92e8e28e86130b3e1c92495c95f12552e8637788448bef17dc4c64b9f888e13125cec51d0dde1f9c3924b9b91c624064ae890097330d1c20d836c972f1bc45cac5e110892e4e1a283a506e12e462788704971f1b9c3814b8d8f2e1e640284b8b8a0218041c184451713110c0304b878bb221125c2c34506de127408c838e97070bb414c4b81899615b42a684f716ff24bc4b0892096fb1c5c38a858b0f7a01825bdc7170e2a162c2814b7985621dea5bbc6e90f0e1d8a5bac6e90ed12dce2c282db00c12dc62c2866096df185452580ef15312db62c2887296d703d40798b698482090c598cb3100152d9e05985f896cb080438c4b6381660dc25b0c40716bf06cc32e4b5d82ca19725adc0ef071d2d6611d838c96af1c64389874b04512cf6005820f16792d562208b3896a71dd43bd82e70b0a01825a8c30b03fd2d3e2ad8060969b23045a5c051114b229445a4b498faa1c9a5a3c8a101722d1644f800a9687158c3bc4b4181822cfe0058b3d80a2227c4b088b29677258444f4b398f6e1ed40304b378862101a59ac791166710944354b3180de228c4b188c0965f23040374b2d89ba1dca595c0d90c0d2ca658c87311645) (q (ReplayFast.packedGroup 6 0x84a07bc03501ed091601b82448a3f00e428f44f7805213da5c0c029170113d601484f489f300a427c45c7811a171a023c023008d172604685c8818700940614da387a630126c6c0931b4535861e78d8c973f22145cf4ceb812a3582292c62d19d5010602085248a4f010429345238082148a283c0310a0d012e01d804a8bab02542ea45d1812a17422e9c0950ba5037601680dc81c300b407040df805a037a071c02d01c50cfe049833e867b024c19e434381260d0a0efc09103bd012601d804897070afc5c141e181220782086c03d0219043e01e810e822700f40894111807a0442129c03f04a5045601e81148a0700c428140e5805a03921a0c093068108be017822e83c702440f14251807e094212ac03f04a9093e01f824e8a0b00c4282450b8062142a116c02f045908ae017822a845300bc1144d89812236226cfc02d1b3d353e2c18d4e88ab00c422a489f8dce1bc4379800b0426227c4b088ec9b470b541a04bf1838a0ec424e411f823e2bb2492c8891bd512c62b08658823f047c4eb8a1708fe1204041847d131e0f74258833b111e1d3460e8de510c61df46f38deb15de2494572863500920a2c14681f904a9249643486691b8112c62588ae51122047c575884715c20f7423e8a9313ae285c23f84810106163c22e8a15131a27544928a7b068a2e5c68383a7148a18d456788630e6e14643a58bf115cd24961ee8d8d180a2b9c10087310dce368c38144b195d612c44928aee89632bac2588dea924b12c408f847d15261f6c4238ae1092a095c50a898d124a2b9c3a58acf0e6e14646dc44b1823e11f454987db07ba275c23f849504ae28544c684b1110a213c577892515ce2b3c39b85c51bc537b637086db03ba18ea6f5c43710ed37a60eb84c49bcf16cc2d2883a9bcb20d42d3883c9bc720143be87130e2a138c10c853f04aa010c1454d77874e2d6a492c7db0e6235dc3738791171e2fc412188050e0221ac16685c51249047e08f8ace9bc31a4c364411f823e1cbc50b898f0e6e1ccc5758aed15ce0cec1ee888f097a10d421980610f9230e441e4dc78ede1982460c181097d22d66e587eb00de23044b188b51b8e1e3c3c680509bbf0a841884ddd8f621dcc2c187129bb706b42034dd98b9e1b826ebc7ab0f5a01826eacb3910e9374e1548404917f22fc0374dd18aaa1dca6e7c2db0569339628c8ce49b9b14f429f84c909f1372e33f8dc9885a21b26e3c86b10d210b4215867d00a1371605d842d06dd370e0be836e9b83196457148bb80a2253445d4dbb8d3636d62ef8612823f047c5764d8b8f0221aa6c1c66915c5047e6c18a93142e263c1ee8847023e36d46dd8aeb067612f42078431086a10cc53d8061067636f43e9834515c20f7456785190e5635e411883891b1536fe36c883c9b7b20d42c4883a9b77211c57083dd023e1f6c6c18a931b6a218c56785191b722b9431a8a4501de35e26dcc5c518ae1df46d18ae70e26138c29a4db7834e130a6dac84715c22b3c3a5874d15ce2bac5c6c51917e1047e6c18a93108e2b841ee8acf04ae28544c689d5111e22144488aeb15de2b942e286931b6a2014361877d0f2219fc4338ae7171a36343a587150e2622d453d820109c6258c1a283730a7e22bc1b6811f008d36d644787db15d536ce1a280ef074e0e426d8c791100936be0ed84c09b5b1b9c573492589922492451c8a3001524964038805064a15cc48584f5129a2492452c32500a22294483492392be248a6d5c2f105de0e326d4c40f0809369e059836e9b4b210c6554da38efa1e445778da1886e21d26cfc0ad0306038a6cec1fd08092036360880c9b3719a44344d9981de29126cbc2310509365616b84049b27090437987269b230ac42024d8f89c61c126c6c2251809362e1b68201050936260d0818103c1361e0ea81630369361628c87289b0721245764d818a322b3a6bccd790e4935fe207886a9afb157c2704d7b8bbe2b8a6bcc83f0c2d2fde2068405030a2d4a3e4c7bd17ed1f1e3e3805f0f9135de37387db0e4d35d639f8ca89ae70d3423983f49ae3017402d87ca9adf21dc246c65d0cb20b9c0c28b6d00c1122e246807d091535b607786169ad721043924ba994ce2c3c557832317511a4634886c90b26184a6b4c05d00be11426b3c5c50faa1cdc3c088049acb0e041be818b01bd358e5598415158d2dee5bd80310e2d35862c485d09abf1b9c61d4d5d84321c525f4c03f17d1356e01680310c0d35665548aa7155a17646534d5785be11426aac347068a2a326a9c6250c0935460c28660917f258445f4d4f89ba159a6a6c02d03162f926a5c02d006218226a4c06f01ee23144ae88da9a8f0d1c1b64d458f0e21a26a1c3231019350639b8a129a7f1cc43804d3d999e286a69dc7d50ec534e639987049a6f071424e4d358b8a13c429a4d33841a2e4a66dc6e70e6a336a698c6ef0fca334a697c6e70f2230ea696c7d30ee932f60e286ca993b1cbc3a68cbc990f024c048845d190e32742614d2b8a3234a64238a1a9897025404987d310721ea46254c87812602446434d27868a34962ef8d238dce2112690c73117e1347e02282729a3b22445194d1b909228ca68cc5df1881345e3468cd09a2b1cdc6084cbd997a1c9a689c5190b8a14d2688ca331a1f1ee404a8093110234363a3883c973f024c04883d3173d) (ReplayFast.packedGroup 6 0xbe45938afb15123a04744ce85160d3a1e23b847516993a161a38e838bbe2112740ca6f1c8a2b2c3748e7f935628cc73ece4f163d0be62f58e4305f2264c57e8a631322286c50c89d915e229f45798e45041a0d1c55f8e4f15ee1ba442285e70bca212454a8473074a0e341c78d4706e208cc20c8417114e228445b88cb0cce031473dc1190d890be62f582f9132a27744cb8a65143e29fc5848e45041a0d1c5608e4f16061ba442285e10bc6212454b8473074a0e341c78d4706e208cc07784191cf3031445488d0901b21dc439840f0efa1ea4543873f0646203424f42f98bbe39c452b8a8b05f221141a68e749cef11cc73ac84914e50be6501897b0bbe210437586ed0dd22a147278a7708c60be4309459d829a2cfa17cca01138225e443b8873081e1df43d483f507e62a1c0a5814d1aea229c2ce82f9118539ce45188d701ed39c61a38d249cdf233c45b4e6d811a02243644e6b8dd22112734ca1f002e004c00a89449ccf184c730ce610d85399627b800b124d398626985f90bea02e429485731cc139262f983729ab30d1c42244cd9c9213345578aa915622ab43328d589cc7229c47044cd9c86133453d8a5715022a0c4bc89c1140229fc53e86650bb217d4327864d09e613ac0a3814d0c26165c373884506a6229c49988b70e6a153c3c589ce899b0d1c2668ae714c22b845778e45157a2b8c2ef898f142e21143748e5f95d2393e439887708962ce2266c3471c86393c4ce89e516162bd458086650bbe21142fa8c950c9a133405c856d1cbe398627b89210de6228272fc6131caf14a43614e4f9cae393a72ecb6d09c2162c4394e5b838e396645588ea9caf176472ac3471a45394e005892c9c9f2bfc5328af11c9e0e94728c849152d393e2eb820d143a27744ca8e4d868e21141b88d470dd61bb406080b9082e22844598e4b8cee13cc2fa4e499c862bb44d48b1114de27c458c8b07156e2a2433285d9068e391442285f90dd61bb432786c5013605bc05f88a10296239c0e34e4791be2cba722c41113d5390e7218aff0d362bca721c68d0d262bc2720c34d071938fe5888669160d38f61588bf69c7726a458889f114622c8c52986c50d8607040dd8e398b8616f45a64e3781b611141bf4e3581de1862719c4dd0cc138c654e8787153538be0d381e09c5b1f240308e2b8a021c62714c309061a07fa713c2b11bae1dd2712cdd70ee5388e04085ab0ef6278c15945af8b5e16ac2704e2194a2359c5214e1f8362044a70ec1c50d8d31263778c489c372c343348b029c33118c2398a8e9c2f06b40b34e158dce1e1c3804e1392c62554708c6e90e0137ee6fd8b1d0f0e2c5a707c5b30ff6383603e86b49c1700bc01683809c1301ec03b86b49c0f205c41087729c0b06c408a4e038e7e2c62700c08f009537fe02581409bfb37f452c83ab147137f61da83a9147937ee3c08791162937e65378ab71512363458c4df795e219a457949d393a621a4435841b150219a453f4df5867e0b846f9c2d50ee9378e26e84fb1bc52f7600c8bdc9be301740b34def8c220e426f1c77313c61f426e0c71913bf07ec4ef4db994760f345394d8d841a2e6261aca9b079a29325eec0d313ef0e041bf82e3045527ce2e28cd10a3219f433f86190d9222cc0c988be93df158c2ad85050c05274e4e9886893d70d1c1d78cca93cf158c27049e38ee60b6c3bd49df85ae08a24edc34d08be0ea45ac49d7965a14042b2877293a72abc3348aac939f082c5c749c7911630d200fc9a7003d270e4c989c6937f263c4e149bb930e26fa4dbc97f137526be4d789b6936b266c4da49679356259a4b1c9a312c525864c5896092bf25ec4af495d92e625724aac99f12a925464bb8950929b260c4a64945932e25124e5c47d17b9250e4b78942928325b44a0403b805600ea48fc021123d020e17e8d8c809700ac025404980560122023c0870066011a00bc0170105005600a80828027004c041401f93de007a4e3c9db003d270e4eb801e937f273c00f49bb938e007a4dbc9f7003d26d64f1801e92cf27cc00f496393d6007a4b0c9d3003d257e4e1801e92bb26ec00f495593ce007a4a8c9bf003d25364e5801e928b277c00f4943936e007a4a0c9b5003d01e603c801e80ef01dc00f403f807e007a01dc03b003d247e4b3801e80f701ec00f403d807a007a028c91f00a1002e48f800a9237247c48d48f9923e23e2469c91f11a501be4a6806e927b253449e4935929a24d2472c94d11c922e64ae88b89157257445548a992ba22a2484c95d121122f64af88bc914f257c453493192be254248ac95f122923be4af88ee91b3257c46c48cf92be233a458c95f116124464b18954921f258c49848fd92c623f2466c963119924364b0890c918b258446248fb92c223ea479c96111e523564b088d48bd3250c2f4490d928217a2463c9450bd10d5e4888356918b24341ab48bd921e0d5a037c8c700dd22e6462806e80a322f402848b7916e0142455c8b900a1002e455800a915322a400548a7914e002a5c5c03117152e161d38b849abf1ccc6af4c2d911230b25b5c03516d52da601b8b689a5f1cdc697489f804e227a5f1c6ef17c5337639a8cdc81f300d407c432781160c9a0e3c089038d072e04481ca839302240e440c5804a0312063c025018d0c9604583248423009c1084213804e))) (q (q (ReplayFast.packedGroup 6 0x351a78ec34708323c6e060836e9e3326f44ba89fd068e190478b8a5d08c61044701836f07ea0fcc03680b903d2054447088e311de2404455821318d60a6a78bc9bd12ee25d44ff89fd184e30a45348a6d040e3c3c4598eeb108a1ba4723ce4f14d5380e1a3846308220fd41f9836f0936026c0a882ed1c8d35be17c8d6f1c062c9a78ac017002600fa789c7650ae21da246fc8df11fa0a6c1fc809b02a13c463d987189cbf011429f4e039c06397a787c7930b86201277fc1c70d8d380e6a58a6f1dfe0ebc5198acb1cfe309c6148b19164608347018c9e9dff3bfc5374f0d8f5e353a77fc877081e352c3208a1f1596351c5198c27041a2c62757c44b176e2db42c586611dfe18226b7c2f91ade3aba785c84715f9287e1a38463143d3c26028894b0d0d3c164248aa29adf35bc72fce5f14c13a4e2318411068e0dbc1fa849b17e2127404d816d062e031446788c2891b21dc24688729cbf263c50b83470c82397c5738c271d262af272fc98f142e08347228abd18522bac39f8c9f1cbd35be1a383ed1aa2211c7824d5190ee21cc1738d4b1ade35443d787c300c206140c586610c123c1e2d58d4e9e0b21dc43982e7081e0fb40298cb308a23c0e32e8c871e03050c1fa4d5190ee21cc1738d4b1ade35440c5806116da198477fc0ad1c2d35461738d4b0c12162c282806109ba354277ec4f114f13bee3798b309df32b0c4ed8a989def1d1c3ed8b0e9deb103c43b4e4d841a3932779c6650bb22d12778c67b0cee2d2a761c3471d853bbe1b8883f0be21c12776c203041231b218ac4d7125e1bdc2a285490eba228c45088b3165e105c104831505a515ae26b8e450dd21bb4451800b11d224dc0e386c70ad616442a74eeb8bb617744504ee98cee3b3a773cea9151d2cee59d81c69dc717643328ca69d1f041409d42f985f23a3c4238a889d8b3b644228ebf8bce229a747cebf05f23a3c7628ee29dbf1e84028895a9d8b3b7c7548ec510962a8a762ce45108e3b12771cee305f13b9614d890111a13a3e17c8e8f1dc7211c5374e8f9d7e0be47478847164d3b863bf8c5e9d1f3a3c4238b190e822b72747cedf041a327c7228847135628cc7478aca9dbf211c58c4edd841a337e3828cdf06e13b4605986069d7f3afc5888ed11d7e3b6e3468b069db31bd42f288448fd30d1c37788450bce179476b87270fd2230c4538297040607da76bc239046a2cc276ac6270c053b4675f8b111d7e2c9c5448a6f160e3b54565846308223b441d7849b04d2351a76aca3113e226a41a38e7f17422b742f285e70dde1f941a3873b18921c9411c82350a2e229c75e88a1118611dc1fa8419082e22cc769c6671d9d3b46208846314de3ad41d78b1f0936351c12c8c489d9f16fc3614ecd84021c52765c2010e353b2638b871305ca08a2763cc390ba13b1673f8aca9d87105c760c20906d93afe42382f89d7b179c2f2814b1661399e58e85c515b1265e422864d0c9e2e84378856b0b22051c2a788d38a1222ca17cce4305f21be44cb88d315de2c245898a8b13ea26b457e8665068e39862eb8e671089234e4698afb11a62a2472188d3160e2c441a386f90bbe2114309803915da26a43328e6091a7390c4698ae114c6264450c89d915e229f457985d9068e199475e8eb515ee21142fc85f50dea1bdc497864d0c9e1b1406080bf0172138c45488a10a8a1d740a5871711d622cc10081c7082e0c741694ebd8e8e3aee57c8d1999a22b42469c6f91c863ad468c8a8514f62a0453f85d70cca17e42fa86130c2a193432786c30d8a02642648545028e14a408c84f70186234c4934d199d6a34641a38ae316063ae62eb8ba09d6f138c10087169a330d1c75a8e430bbe2e8468c8ad89d6b1ebc4394eb38bae184a758cae319762b4a744cc4115a9265e17c8e89132e2a2c757ca711d5b21247548aa29d5710445f88a549d5311cc1d28ea784763902751cc4115bd265e4cb8a5714fe29f42ef8ea314ee118c4248a7304760d341d4838c9d4b146453c4ea3940625ec7278a85109229cc1a68ba09d3b310453c499787da0d1c4cb8a6715fe2bcc2ef8e9d158610441d78d471d432ea410087b91d3f1d1c38a4e9d9446266c7278ba116193a6e19183af09353a5e1ef8862932f390c4cb8e9714c53a664248a949d2f0d1c4248a9508e63a161d28b58932f0d1c2f58e8514ca265c5608e9388c60ebc50fc41106de0fd45f8849d02da026c0c88151018a233c4704997943e265c7278b03174220fc53287e51d261c9439d8ad29d2714645694e85868e17ac2ef8e8512ea26f47498a5d08c6104442286130c2a0fcc1fa8bf109a607d40a58147029a228445488cb11b6031407b83a306dd3a4e4bb89ff1c9e2e845354e858bbe0d1c2f58e8508c60ebc20888451a8e0dbc309861507ea2fc40138203013200e426981471cf13a1674986ef1d093a4e2ef86130a322aec56c898b1426393a744cb2715122bec5378e8916222c1c1a385eb135227c47498463075e10445f8836f07ea0fcc6a3849b028e05340f48209062e03144658e9591f6228437a829a9d272b2c3778e7e9d23035c3054e8f98522c8a745c5d110790be617c8b1b14d22a0c57a8b01068e177c58c88451d162b1423183af0822351c24d8259071a3a364248a9a9d17267c5138e4f1d031bbc58a44cd8632202a17cc3ed099a) (ReplayFast.packedGroup 6 0x1cd46508f5114ed3286501897b10e630a4727877d150e2a143eb8f4704ca201a406cf550bae3d4c7ab8efd14ee28044e0897919423a84102820b1eba2a1c19187e30fae126c2508a85082606f44068e390d853d764398a011382280c4bc897b0efa1ea45f28a8502d61ba46358701108a22cc2758f5a9d433a847ac4ca18bae29dc6508a871d420814105887314022704501897912f61df43d48be5150a05ac3748c6b0ec622cc380884509963d6e1aa88a099430c8c6508d749d4321cc3be87a91d413bf6501897b10e6393c3be8a850dd23bf43804f598fb62a1a7abc6931eab211c53e4f538e8229e27a7ca0312f6309c53b8f4f1ea30ea473a4f4f940625ec6138877081e29dc24d8323150e3d363dc88729e9737942e84f49916613a44514f47940625ec6138a8310e6393c3be8ea19a162a126b7c693195901360268b1314ce0fb46b78ac308220ebc5888e451a8e3a845854f458fca2c326b7ca231336309c585820d185221cc7278b0f0efa2c3439f8d0a809b01346b74f3b88c6019279bcef1168a3cce2ed85dd11453c7e3498f018bae32aa73ec1fd056535be5388ead164d17c62398f04809b35bc02682f880cb10445f8404d809a29bc032804d074a0ebc2f88aca99631a4c648c84b15f517c61a38aa1192228cc4d5884b15f6175c42286e91cf90196026806514de32c42f84d0f828619722f8cc91146227c44d483471c9a17c41b84cb1841a32464d58a33184e2c622f8c83f0be21c1c3be887290f321e432e8c2d881e3c02032c04d0c8224040324c258bba02e42fc44e98bb613a42fa49098bea138c38c490195961c267618f1d068e2e9c23184110e3a126c1fa83f31a8e0dbc18b81e9017205444f8831d91c2238c45389011e5a0a6a032c90914b901360268065074a0ebc12e83a107da32441a3804d0e123094439831d1e6530961d28f3a8e130ecc1d288730e121a4c6128f37041a0c72612ca0713f6149450d4709874a0ecc439877d074221dc2078c2506e602cc384808f0122281c4fd81370a4a32c2612c3a5041a09b413288071e6e289c6878a2e8e133cdc18ec77d184a30b4384870309e21ba44c58b3915b10196032804d063a3c7a5cdc15117360a6a7a1c84715f13d0656287471e7b1f6c564431d841a3d0418e84770d323cf27a0c8731e673d047998a2718961ebc51787d714553d064cf87af0f72268c3eb89a69e6730946138c2916722c5c3eb8b149e07175c30980391cc10c76320831d1dcf212477340659e3e0134104820d004e019434b86990d120d1c78e8f4110e63d0c6128f3310ee103c7814f438efa25a44b6899f0f72269c6158f309e67309c6148c211e653d067a084631e853d0678e820d0c8221cc7a08f43930e283c2464f418822127424d80890646380c4f287b913d909764248a8e80cb0134761825d00ca3c7a79fc8471325019623b806900ca018c7618f1d068e2e9c1018877081e0dbc1fa83f3017206443628e958cee17bc4598e9510893cf6101820d0e3a01940318ec31e3a0d1c5d38ac51e7a1ebc3dc8877158e2b242078f2d06de0fd405c8191114e22dc33b85c30d8d3cf638e834710ea21242078a8f07ea06541c7425d809a09742398f39190e3c7c79dc20d1e6f212479b4f399092386212ec641009a0c7478e8347174e21dc2078d4706de0fd41068203017202fc0a888e111c6237447381c71e76112c12e89b3144e229c4398f2d0f5e28aa12ec20d1e3a0d1c5d3825d1e7a3ce4439425d841a080478e8347174e00c44b6899f115619dc12e87189e7b3ccc4394f3b941a22ac33b86c49e732f946138c20985b1be46168c209e6b39b472d86c484bb3c741a38ba7041a3cd412e88491c823cde54d897f184d3cd6799899f0f72269c668898a9e671df45f28c2713ca289458b8f31900e201418c8e38863b3c741a38ba708c6104424d8d4706de0fd41f98317063a096410180b902a2390447088e312020a6c79688a71e5f21244e24f2d8bb63cae37a8844809b013478cc6931e2f211c5314e47854e1dd2026c04d1c8e297479189098822118c4de897513fa19046a3871d1212150a723c97713fe30a453687d71c8d01364bb89ff068e013423b8f17082e24241f98d4705223c8c5358e4f14b93c5e4bb89ff1e323c8c52e8c27185229a4536873113fe25dc02684771e323c8c52e8c2914da309c534806912ea27f41a38f0f1dea0fd41f98145032a3c5c45988b706e6327c47d8915017e0a6c1dc81ef07293c66026847712ee27fc38e8a5d184e30a46108f1d068e3c5c78f471d882206f424e404d868e190438e804d082e21cc4848d4706e602e405f8f2b05223c6453587af0f523082795c3f907e60544239846311c224541dc4f198efa0afc148880714d61ea45364909882e25dc4ff8347041e0b0453483f3184e118c52e471d868e3c644238a630bae211438e86128a873c741a384630822380c24d83f507e6351c1b7806d013607a40a888e111c623bc45389091156084c27583270cee150c3c985c30afd3c664bb89ff1e3219ec7928a5d185229b4794ccd114bd3c9e2eb88449e4b070c3624f1992ee27fc3208f191e4a29746138c2914d229b464f8e469e4b25d44fe834708c610441fa83730136054447188ab1dd2297a78ccf19068e3c5c52e8f2387463c864248a589e333c7478c8f1f9dea)) (q (ReplayFast.packedGroup 6 0x6dc7e5884914e60d347e6c3ad16b53f2e22e8473097e0f245394fc9940225e4424884714e629f41a6847304760e5407a8fc78d8a1b0c0e385771cb1273e3ce89ce9f8b118c7d24fab916a2a2208cca5702322a247d583ad1ce93eae5448119150219e4500897914ae3eac53983a910da21a420e841f108e29f434985d719461854362857b01ea396a7d5c84915113e9620a8d3682332a0452b8a891cee19e450089c112f221b4434841d083e3e947d586c50d8615dc459884914e60d341c78e41023208cc77585f89f77280c0098017002a257a7d5ca8114ae2a247d2867910da107c20e8e77140227044bc86990d2e2124539834d071e39040748233046e0be27d2c67910da107c20e8bcb10d228044bc884714fa1a4c2eb8ca30c2a1b142bd88ab11d6064c0e348b5916a01347dd8fab074a3e947d583a5116a01347e28fb91ca13f1602688b51f81360e33c8d829f8338fc6764fab916a01347d58fbb94ce3ee45324fab916a01347dd8fab16223f0457283470836351c761836f040602cc7e1caff144226644f0834708360fb44e98ced0afa19d445b8d5315e6177c42283f5029a1bc44534fc195fe3efe3378cec9f7722d40268fbf1f722c1c7dc8fbb0bd63e7a7dfcfbd1f7211cc7284fbd9f722c1a7ddc80d15c63ee63348cec9f6f065405081509f6b1b9c39a87049f67065c7b64f538136027c1fc884505ee3e0245acf530c82013445a8a671f563ecc1d28fa49f6728844cc8fb1868e106c676886b0afa3b0c7d7ce3302e60fd27d5c4731f4b2a644248b109f3b0d1c20d8ced10d615f47618dc51c671a144558948916b3d4c3208347009a106c45a8f9d14c23e941fa83f302860a3c5378e3314720e9c7904e338c6618143018849108e38cc05980cd0cba19844a88fab06e53eb600a89509f4b25d44fe83470836372c6a3836f19da0fd41f982c103d2026c33e88b7117622ac477890311c6084c0a88c6900d20a6a7cec34708363e747d283a507663abc1fa83f3051e050c3208347083633b46e5886b0cfa0b147cc8f2f1f3621243028603108e38cc51e80b3019a19743308373136e3eae2d582010d6a07fc03e82529f3718cc7c28e6d12e23e6a7ccc641154226a44f88a31116e22ac46788e310963e6457d4fa9802a259a757c6931d5e3e9e6588aa09f4b3e743208dcb1f423e7e6e58347083633b4435867d1d863e8c5d38d4706de0fd41f98203013639b45a588b711763e7a7d1c34708361a4c5d38f971432369c6a94f979b963e5a7d0c641068e106c676886b0cfa3b0c5188fa31f413e7e7b6893b119e240c7cf4fa393523e5a7d0cba71a8e0dbc1fa83f3169622cc455820301363db449d88fb11a23e7e034806b032a0644062829b0f021b2409280450b913e765768f8f9f1e0e947be4f9b916622ac45b88dd11a23e667b880c502a20dcc0ca82030c32185426888a69f1f28544c68641068e106c7c78dcb19da0fd433e8f6d032a06440928045159d3e5e34c8347083633b433e8f6d07e93e3e50a898d068e106c7c186931d860dbc6768dcb1f2219f4737ce6f01893e0e4238ae0916b11cc45a8f7794b221245374ecf8cfa3b3a45acf53009a3e0c7bb8f8f08e60ecc79783a1109228f43198eaf116a218a7cac0b306e522d63978473076628f43198a0512fa11d423b8347083633b46e5886b0cfa1df43018605016622d41b9820904b62d2c395851d165d22d6502897d0fa622d43ed8a9d153e1dcc59687470ab614127c9cb4b1f153e4604c85e30c293e3e2398f7c8d23235c4748b2f038e1b2434885930bc603dc30c4f77809a3d4c7c1826b88e62a84658846308ea11dc1a3841b19da372c33e83b3146227c44d4826b15ba3e2c4668b4b1eee3e3610483729f1723a459781c71f1316e4364426b95da28c44f889a91ef602cc3018add06e6138c136820904d62d2c29f85b9165d3e0e7bc84731f063e1e4248a049f0711cc3208f831e5e106c1a3836f016a37140598ec31a8e2e9c23a847308ee33b4435867d1eda3dd41fc8ba71b8a19f445988bf0d2e23ec1018f810536211445a87610bc213442d085b9159e354c74c4f838c823e0a7c2c6250c66291a7c1c41b1a8e080c1a3836f1d862e9c23a847719da372c435867d1eda22cc45588fb11a2031404f884507f23e063af829a9eff16042e84f7d90922a4a7bccced1b9619f47bc4f7b8c0a2bb27bcca31068e2e9c76188ab11a2106c1b780b3169611d423b8aed13e22cbc34b86050c12138c56e85b91eee02d40228f750a1e14da7bbcaed018a294c04f80990c4e185457d4f759a8e3b0c7b9c203167d3dc62f180a10c293dbe27f86029edb0d1c761836f1156026c7b3c8e302a13d9600280090bd13d4e1a3804d08363d4c406899914422c447b380691ec93dae0cc83f49ecf2c4453386411ece3da61d28f509ecf28844cc8f629ecb211c57985d7108a33b443583f30d021a0c3af81f5058a22ec481829a9ec70d1c20d8f1d1d8633b41fa86811ebe23744594f6181820dca7afc3471e3a0dbc7aec0b902a13d4e02684731d4220347a8c84915313d3e28a8f469e931e6418f88069e8f1a8c3094efd909228f2757c8471d313a86588880d8cf233b217cc8bf1e922cba026c3ed05f201345018a8b101a354453d4ca190e621dc757848c901b2a2c5408a57151239dc7a78a83101a) (ReplayFast.packedGroup 6 0x9ae12f834704d63a4c4248e8515453a4e135864104be17ac1a3804d110a220476d8ff715923a4c7768a410c6618140598849151e0e941c6837106de09642078c75100d3bb67498a0d130a19042f5834707da0ecc45a8ec31dda189455f8abb0d2617146688f0910093bb61d981170c0a180c7ed80b31fc60dc41b78661041a103c2d58ac51e1a21ea76dc04d04be22044428f3d0c8217ac7fb426b84be0134239826b1db63c12772ccd115bd3b6e1d9846308ee0d1c4428881130a28344e68a4115923a4c319860501661f6c46f8edb06e6103c20c8fdc9db709944058ea18b8a2aea46fc347082e3e32135c04d04be118c2398ea1159a2a8c447826b164a3b9446f869310962bf246fc463159a28d44fa8ec3068e2e9c23a847708ba19042f58edb1dda3de446f841906de05d436385c515bd237e7618347174e38e477f8f3110161b1c4748313036e2d2c25d8783081e0dbc6a3820311bd3de67618347174e370c7848f309ddb28d44fa846308ea11dc3f08fcf117e239c56f8ff51fc13b6e51a89f51d860d1c5d3847508ee17ac45a8e391db63cc478486c29dcb2c943a18ade9db728d44fa847508ee38e43f08fcf16962b7c3a18fe69d43221479c4e938e862aea726c5a90acd32c67f5865884d70f244428aa284bf097c1358ea115d909ae12f826b1f810c563d3871284d729bc12f8315074a2c441d98fa70bd6106c1a38ced1b9619f41358fd31f320fd2135c25f14de0c5458885eb04d50c565888315101a2bb218acb1114de0c547de4b3b901a298218acdcb0bd63de47d0425f9622097c5378315074a2a846588aed10962bec2eb86130a322b72384c7190ad7277c3bc431584be2bb451889f113522c9c53783471e3a1c2476d8b070bb2199477988450c9a193c2a0814d02960c542b58b1f16321ebc3bc89df12111c26026825f14de2c9c57687090d262bec51889f113520be4480c84b15410be634b86991e3a3b0c1a38473071a08cc11b8b2f1de2309417c470994de2bb4320890111122c8c7548aa110962bec1a38f1d16761c247618a3113e226a42eb8613195a39345d0851d1c762c6458f86771de23f5c4598fcf081e2374619cfb707e92cee51889f1135202fc1b78371081e08341348b19132e2e847eb8b1e932f3bb42f685c30d8509a62ff85fb0cee3bb212fc347009a0fb42f5825f0d121a345378b27160e3fdc5658fdf0cba222408b8fe3164618242718add0b8a3fba12fc347009a097c5378b27160e30cc7548aa104d20ebc56588891646265c39c87db063e202c2e28adc84d33aa45508a3113e22c9c2f583471d86265c4448acb08c6104438e8e9307ea0fcc24d8d4706de01b40a3814d040609a412c80c518923b924cbca3113e226a4593889d1646125439c87db16762e844228fc7132e2c7c37386f30de2199c58c88b311763f5c45089590f46103c0a68f3108ee0fd259dc5df1921265e4228fc70c9e265c37986f1029a052c59d86c69f8f19ac7f84e59963e1ba458c4e3b8d8a1b0c0c981c70b863962619c04d1e762b2c4448b2314de0ecc76188b5160e28c44d4834718662b74660c3b30bd601142e28ed31cbe22dc27189230c1237340598cb484bf2c9c537825f1d522a8212fc04d0bd619045378ff7159622245918e3b10962bec39c87db19822b742e285191016097c3954cc18e7228c44f889a90c8217ac56e85c50a323b0c6608fc70d92064c30c4ff7875e287a7fac5c519a205e43644fc79e623f1c784c57d1e1133061a384191b8633041b74e3b809a29bc32085eb0766287c5658889164629bc6a586410e721f6c59183b31d8622d408b8a3113e228cc4d485eb068e38ec7fa8f310efa21ec2078bb707ea15a47b64e3b9646045c51889a900d206ec71d86c90b863c227facb23146227c451989a90bd611dc23a8e3b1e1215a42bc857d176e3cc4662887b0fae2c643d78b1e9fe717043c188049fe3051c3274fef8e86397a7f6c0450a753fae0d686609dff38e477f4fe9838e22e447545758d9215d43624fe79cbe15e43614fe589a6184a7f1c183015a03727f0cb4b038e16fc3644fdf8d1a2c1c3498afb0d123e9c52983a50c4e3f6a7eec87b0efa3cc27edcd4b0c06181432e86590166060c056816709ba160c1b7807f00e2103c2b38b3910f5370e1a38dc29fb32a7c4258af89faf1ebc43d4dc38832370a7eac1c71c721b227e8cb2f11fa0a6a7e4c41107e93eae3d78718916b0d1c20c8c4e82330a3c3ba404d809a22d452b8a81023229fc3348fc91511046645a804d023229ec50089c112f22a0452b86411f563f2433e867f1eae2124539834d08e63f4c5a588b311ba23ec7e883ad071e390407580e91f6e08cc11b83f507f62284597886705361bd43f585470ec53f461a684731fa628ec31988471fa229f27e9c41d10d60b141f94fd1947611cc1a6867f0cfa28044bc88b311ba3f4c11d839501ea3f427e9c34d07420f7c1c78a771f6e302a7e8c67d12f2280433f88b311f623745a5893b11d211cc1a689c110c61cbc11d838d072a31241d48fb7038e0fd41fd86c910ce3f540368fd31fa217227eacb2f05361fbc6c94fd38e5e3f4c54385c5099b1f8c2664fd38e5e1d1c54185190fe22fba7e8c7e31e613f3e23b8475165d3f2e28a853c9f9321b44348bcb081e107420f8a771eae3f244238a7d0d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x20120e3c25f000611cc7a8410594ce0fb44428881158610441d78ba8800704140018b3b0006041412f804d0d763ee44978a6d111e29742f581c6925f3ee4532897513fa106c1a38ced1b9621ac1fa83f31fa619f43be87810f22050c14788b7115622ec53588ef11c6240c3ba865d0cc216b44978151000a026c1098372925f063c03486b50536354c0f48f948d77000c12f84731e41000e082825f00061aec4068fb91f1e2b8a495c5030e3123ae1d98c3c8d7711cc67686791ef909be5cc8fb304dd000e082825f000617ac79c8fb91fee3e7c2a1c3a504b909ae3f78baa84d31784309400384be04140268003111e09a413585430d7633b246fc0050136237c14d46bb8d263e1439c841b068e1aec30280b30fb60dbc1b982651015150e349868d134a28b47ec83a51f2d09ae3498f8508e6150c1358cec8d23009401383728a87271442589d884d711cc349867f0a861a5c1358fce8a8728144258a1884d31a341d98fa319da11cc1d986970cfa1af45f08f871e5e3bb47e74003892a041420d825f068e0fb4001854304d233b46e589d30cfa19a43cc8995143a22cc46e869107ea3edc42488eb152d1a4633e8669143a26545a588e913ba11dc23a8fd484d3013412f81050006223c134454388360d1c1d98dcb06de2e9c67680b3016a19f43348d5313ba28746fb8f750bc23f9442242699f722c12001c25f009a223c24a85eb020a106c1348ced1b9621ac33e85430f321e44348803912ca26c40018033116e248c4e884f90b8a1d0c29c4691883621ac3cc8ced0cfa372c32085eb068e1a447cf83f51f3618140598373004e09b412d826504061f6c395872710161bc404685bd0b8a22dc49588a71ee2147a348c41b10d61e64676867d1b960d1c23b847308ea1a447c28c0f0c0a24bc059836f06e609b413289968d2311d4239847708360d1c348860501660dbc1b9802704ca24bc13689978fb6202a497c08d1c711a463198e6d0d2225c45a54543868e2944319860501660dbc18ec3a505f3212454f426f87f2080c14d426b8cfa181460780b311be2d2a134c64104be013444785eb020a106c1a383b31b962e645d3836f1d8633b47cf886b040602cc05a867d08ee11d46a98e6d1eda22cc1fc88fb1f020a6c422878113da2be42f08f74820b097c026810514e209a45308f19110a2204536826b14ca1994794426b94ba26f44ba89fd0c823c8c1a3841108c60fcc6a3871d0582150a134c5eb020a013412f8a71110a29744de89751e7609a45328f21068e104423183f5029a051c1f983a318c2351c1b782f503de0b0476d42698bd619040e3cf23143d041612f804d04d609bc4fa8a3515de041456683af038e1a3434c86971e3a380a0e3c3af08c610444d68a3513ea0d1c7228ec31e3a351c1b783f507e6126c101809b062e3a547308f0a820b223c592810516121a343328ee4820b223c59289ad146a27d4082884915460e9417c4105892a26b451a89f5068e09a452a83df038e380456f85c50e863344774880b0d9219ec18c831f036e2d2c7c58477032632b457e862d027e04144758aa2838f29544d68a3513ea0d1c3e987e10fc61f5c59081c71c022b7c2e28cd11dd21b2433d81b71fd2064c0c88cad07ea0fec57e8417051e18b445d877b027e240c2b180ff053607944d741c78fc61f8451a89f508ee22fc47381c715bd09a64d68a3513ea0d1c1d980bf116a0dc4100820d04d22c6c27187190e2e1df43978cf715bd09be442888104de0c747868abd15821a343328cd115750c761a38aeb160a27b44d28a2d15921a342ec866508c610447228b1707e624bc326828f163a15043d7877884df19044cb831d1e1a2af41378693108e2afa475c3a5071d09be1a38cc111d60e841d28a8f1d262aec2e2874319a2202c402826f04ca1df443d853f081e3922494c9290a3d3a4e52089cd141a1f843f18e011576171466886c90cf606dc7f48193195a2afc674c1050c5a04fa475c9cd141a26141a38ec31e3a23ac55d85c50e863344364880b100a3bc418c877d1f1621ec0c8840f07e923ae52089cd141a26143f087e311d6380455d85c50d9206dc0c98cad071e2afc54781050c5a33a2660c47708ea1f6c75089cd141a261455d874319a2202c33d831f1de23e2a475cb2f11723bc44758efe863b0d1c57589ed134a2b242318411075e1c7424d836f1a8e0fd41f98ec3062e026c101831d1ebd071e2e286c91fea071a4cbc3470766330476188b5174e3cec55e8a0d139a02fc1b882031e6e265c34c8697165e1f8c18c8abb0b8a1d0c4054997817e0ecc5d389cd141a0dc4134820d158a0dbc20789971fae2e845634cc19e762b22135c3470bd609ac74989f5135a2c246608acd08c610441d78d4706de3b0c1f983f51e76126c1018147029a0c5c76d4cc184d63a4c584868d04be01344478b251982295431983df1c022b7c2e28f0b0bbe185436480e7182d33064478b250d1a26b451a8347076622d47618cc115bd3bb61d988b51d862d2a749c5eb04be013444288811d263bb47848f0d88c63a6e2088e9a9e1322147734eed868e2c144f689a51592118c20883af093a126c1b78d4707ea0fcc76181c3062e026c1018edb818a232c47d88a11db20a6a749c04d04be22044428f3b15821a345648a0d07663b0c45a8347174e2aec660c7431981) (ReplayFast.packedGroup 6 0x3a3a786cf0d198728cc025cafb0096330a786c47508360d1c5d3836f1d8602cc676886b1462370c3cb878104de19bc7bd4e39809a0b4c591841b068e1ae478683b3074a26a44f88a311c7233b44358e9507e60fd43be87970f020a3c0b98b4b11662c7c46b88fb1f1a38cc3ba85d70ef216b442281f51f2f0a6c17587fa9f1b177c0a5814d108a03dc0fa861b09a6228271cc47508ee3c341d98a3113e226a41d2841b068e3e3457685d719da21ac74a8f950d061a043c087e1115622ec47188db120638e43378f9706e538e62eb80b91c713e5e1a3826d0406099414d880b07f2164c7db861a9f2b33b474a8f938d061a047434f8d88360d1c7c64f8f8ce619d47434f8d8c0a02cc1b98201041a2c64435877d0eaa1c52786c41b068e2e9c1b78ec31e1a3c5c67683f514622bb434186810bde19bc459861511ba3eda78bcf1719da3c8e3378aec9e2f11d47618347174e106c676886b14622bb434186810f0209ba786c41b068e3c261b78ee781661812747c14d028e0312650c3c71d1d0b4e0268f0905a632845384ead83ba1b7a650c347194229742088ead0c6a18bc51c8a611d7b0ec461e4ead994229747918f17194229742088463068e0fd41f989bd06de351c24e80b301360b040db8ead14c2175c44f88449d5b220c30586e50dbe16942c385d299430d1c1f68f17110625dc4ff8e4f14d62e842eb85df14c235445324c9f8bae2982611c2e708a12d1e2668b2e839702fc1d98f1d0396308a4e3c73f193d0b4e78482d3168e271a5d2c6df0dca16942e94b479e1a3b9a4e3cac908c610441d78d470936096472082f885a73c2402689c71d5a0b4c6108b4710922e946508c9f841a327a5d2c8491f192d1e4488347168e3af47274b47868e262c4cf820d168e18d43178973131e0ecc66a4b47841a25b44b4802110923d544bf8ba517220e945a342d391220d1c1698ebd9e6e18d431789fb142e3bd447542d391220d1c1f682d3184e35444d1887710e630ac4c787d7081e1df4475880512e616dc0ee86350dc90b4e7c782d28fd317645d042d3868e21247c687d705a63aa439c8ba10dde312411a89c5152225f45028a9704d63b1411c8ff30fd222dc75e847708320fd27c7c8911d693e367548a9c99433aa454d49c7964a3d0c44889a7145e393c58e834707da32844e38e6b162d271e1f688911942269c51789c71ebf2e8458e4f0994de3a847848b231ebe2c9a7c5c08d0116202a5e1c7c317853e060ee83c7097d268e7ab89a3184d330e1d983a514a6330c5504f79830e1b927b0c6f710893d7e56e87431ebe2c641068c9f1cfd3d7e51989ab184d3d5e4e387af005e00c438c4f55805a00c4305898e9e6f024404a86e4968f1bac3768b46998707743158cc29e6300e401a86169e53171c20bc051127d0b4e20b8209063e0a443c282d2998b0d1c20c8f60968f0d1c7618f1d06e22d1c4594ba589e61e4c66249c7974a112c4e34f218dd23c663bf87009943269c51785d70bbe2bac6508b049e1301347848ea19dca2c8c56584631d413c264458b269dff18c432c86dd0ac2156c2e94ee5875e2b2a750c411199137de7228b00969f02fc65a4997817e17ea131c80b081e0c4c25d404d809a000c54089971bee098c7ab888f14ee10545408a57179621ac33c86690efa29ec53f8a791cee28ec31986030c0a033406b8b4f1d423d5476dc5190e4a20fc3094ea1940625ec397874115061c5427f850112be08740304b4f947618cc30280d7019a180c501897b0fa61f945428b2d12be1dd43b982a7169d39de1da8fc484c7265c0018a01138225e45408a57150e098c34c869714f21d0c2e284cd1cbf22fc674ce9513e622cc33e879710d127ce33f84f9883e21b2131c04d132e219444d849500062a1c6fb8a0112f22a0452b8a790e8617147008e5f1d2a3d64405880506321e5c3c884f914760f7c4f98a7d140227044bc86c304c619fc0358f9293e725e450087970f2213e418c89c11fea2d2c7c5806b13e5098e51d862d1402270436186c90cfe19e40db8fe914f633a40c98a730c060d341c7839509c6098c29f4e5f800639dc6fb44f98b8a1d0c0228e5f19a214f4264867f0cf213e449188b69d2b1074749c79910d5322e5f5879119162e3a73dcc951cf632b2724c78f10d5265e001804d151637dc4428881150e29dc4cb8a809c7303dc30a499794ae0c8c53c87430b8a265a701c3b5038a12826fbc003151108d637982350e4d33063018c0f89ba2f862c1850497573f8c3044ba98a3214d2458c8b1116d2d8e2e1857b10092cee5968502943f17642fa49658a2209a212fc1c302fa1b120e3c20116c5041631386048007013412f80031332288453381051626071c4478ac308c6259457283af08360d1c78e8ced07ea1274337868103223db24b2c5eb075e118c20d8a2113320d1c1b78b991d863ec405982030c823f0a0e3c003009a097c0828b13161e071c4b28ae5083628844cc834719da21ac1fa83f31fa619bc34086830efa1e043c8828f15fe22ac45d8b0d1616274e471890316861de42ad892b04020dcc05c85ef02a2211403489b183ea3e02321cced068e190c1fa49658bd6106c510899913c20d1c676886b1fa60fd41f9879702e638cc459814d0c8e21140fa86f1114124be20d834711d509be45d890308360d1c13746bb8f2e)) (q (ReplayFast.packedGroup 6 0x3bb620382d908193b1617a81ef05313b0e203840b060e373a754c2250e293a863818e8f90820db271cc6051fc627bc3304dff834e077a6fcc56d09e9330e11287b30f620df41c0818b00c1322e5118015002626d259ec2071679321e2158c018f3a21aa5ffc6ed069221120cec03903392e263ed87310dce1e445c78701175e2fac645886910d63e2c40382cd03ce15e4177817f169622ec48388f1064a2ccc108419d969606725a4c6230c052d1e20d836e93a70f44602492f835204320cec59b033a2cba288c5e10a22185a473c0b506960dba348ce37171117c63778b4889a71c34387858c85f3134c0f6804d0d2217c417c48df876636322f8c3ed10ca114c449847308ba26ac5198aa10be2294c315863103ba0f1c7008aed09860b7c1998459031604dc08080fd19da19bc58388b50b9a1aa46f648b5802a005c01e45f188360d1c47588b485f307b402683ed09a62194348845311263cdc239845d0be22a8417c8a528d3f07740a045f189a6106c1a388eb0be11a46231847308ba07b4026869f1596224c348469f8d3e24bc269469f89a607b4026869f08c62b2c239845d11261a4445acaed0c462b7457d83b308360d1c45a836f016a33b420d86b910d63b0c51889f1135215f47198f751d0e177c2878f468d3f118c56581ed009a224c239845d0be21a465508f8114a5190e2e68c008be30ecc269841b068e0dbc0598f7a89a707b402684d30be2118c1a381f5081e190c34886350d3e23ac520469f8c6a103c4468c870d3e23ac4b9469f889622345f288728c8711cc3218f551e72223479b8c288d233ce44468f3708e621244bf8c288c8718bc7be44d383da2c9c2318acb146626ac614431d8d362bd217cc1dd078e130c16f8459031637fa169c5cf0dc909be2ec864e84cb0ce441c41f5910e21da0f6c04d05a6012c53681ed03ea17ac4ba89fd08360d1c676886b1d2a0fcc1fa866f0d021a0c3be87910f020a3c53288ab117629a44e98a6a83eb25d44fe86b914de09940fa426d83d20b0414d41f594c226f44ba89fd08360d1c676886b1d2a0fcc1fa81730f2e1e4471988ab117622dc323814d11a223c442281f50426229c5cc837309a602cc7478d530236186453141ed88e63dda033c1ed0425012e169804d00ce012a132c41b068e33b44358e950c860fd43cb81731c65019e20d83470d720be4132869119da21ac74a83f307ea1e5c3c0817304de22ac45d8b4b1166019c471890312760e94797826d0cde0c7434f829b1dd601a43f182f502a202e439c872b168e171c29485fa8d3f080c0fa83730bde211218ec06b00da237c0a8426d874a3cbc0b9826f11660d1c35c8e330e721f6c11a826c84df3aa47c34067868e106c1b7809b1732080c0b986911176240c14d806900ce3db47ba86470639099617c847508e6106c1a38ced10d63a543cb87811e5e2ffc7c382650cea3e3c45d88b30fc2240c39c823505360fe4136c14d0c8e0c74450426588e6106c4358f8717fe3cbc3c087971d2a33b4137847508ee09b43418f93115622ec47189030fc20d1c39c823505360fe40a880b906e6096c132869e84db3e1c5ff8f2f068e1ae4719817d02e61ce43ed8373046a0fe47e8826504b609b43f0869f9016164c395426f88e63e1c20d886b0f021e5c6768e9508e62ffc7978475068e370c45b88bb12062e641b7826f04063d4c45384cd8bca0c76378884485f3106c1a386b913da269451682f919da21ac7e983f307ea0c740b9857d1176256445b841b068e36345cc836f0f3e080c04d875f114e3b147968e3285f311cc17c41cb85be0cfa025c2d3009a133459189a91462012c0e588e70d3e0ecc529862b0c622b7457d8aed0bae106c1a38ced1d2a1a0c34088ab11c60fd47db85190c2d239e0e586428d3f072c51889a908360d1c35c8fb111d63d8c52986a50c562bea0e5ca3113e226a40e58cc30766294c315863115f62bb43518f948397118c23a8477146227c435c869f0d3622fc57d88e70c56188c56e8a5303962bb2661ca3113e226a420d834719863e543518e38998728c44d486b915da18c47ce8a52809728cc6618ea11dca37e434d804a9bf32c8c1d28aa10d12212c57d86a50d462c1c77283b314a6077451889f11352106c1a38ced10d63a543cb87810dba2c7c2db8df90d0622ac5a588e3168e09b41b98f5d07e93a866618ea10c87106c3214ea1946226a420d83470d723ec47b58f6299872c8c51889f11352106c676886b1d2a1e0458f8ea108c62b2c2398aa1146227c44d486891bf2330c7c94ea1960e1a7c7c74df995da3dec32e8fe303ba3bfa661c6a319211336169841b068e013435c8ea119862c8c4d489f1146237e4676886b1d2a0fcc1fa877d0f2e1e040b98b4b1166235c46e84cd07660e94529862b0c622bec5768f8d1f6e32b26fcca3113e226a46fc83b314a618ac3188add15f62bb42eb86130a2a3e526fccf170c4618c456e8afb14a61d0c0228df90b763f2a6fcca3113e237e47e74e3991d62bec3158a529bf328c44d4841b0c62294c776879710d532860ee8ca099870b4c20d8347009a1ae45918e391e1a33b44358e9507e60fd43be87970f02330c266c173068e106c34883ed17320dbc1008203146237e45a588b3115624ec47d88d10e2a0a6c397806900da0c6426682f51eda171c13a866f008a) (ReplayFast.packedGroup 6 0x8dc1a888c31906229a090c69f130e25fc2348011001a003c015897b005a00bc1c083d912ba0e0c2078059188e12740e2899b0c5218bc4c98f01131d0166006800f002200ac4bd897f02420d344a68fcb135e00b4017805907063bd465b4059801a003c008802b12f625fc090834d129a3f2c4d7802d005e0e0c2078059003e3e4c4354059805625ec016802f0706103c4bf800d001e0044090834d129a3f2c4d7886d005625ec016802f07021a7c4c3897f08d20034007801102420d344a68fcb135e311c6ad898f0cde25144d583d707b222344a8895d047601643538e0b13250166008800d001e25fc1a6894d0d3e016436f81df200b058c32e4fcb805a00bc760c43d0705382e077839282431a7c4c3897f08d20484623c02b12f60e8470549838cde21b2090c97f02420e324b9c5d90cde17e2090c011001e00344b3802b12f625fc0168011001e0034017838107ae08ec4a8402b8d3e261c4bf8469200a25fc1a28fcb024225cc34f89872036260c23483a300b200b4015838f01ce04dc0db8c4703c5260e80e81a5024225cc015802d035e04e409b818f0d3e261c7e59007132625fc234899b0d260d141d1896d12d200440078021001a262c4c1863307c2263c4a885d71d823c6c1c68f4f1dd208dc5a6501d8d3e3f2c803812112e60164016802b001a078c08a8139026e406e42c898299fb146467e50198fb61caa80bc323202b1714405500592fe3f2c0908973068a1a7c4c383a300b200b4015838f01ce401409c4ec188423b02809c42106da0b1c24d5011881e101a802c1b703c60694623c1a10d3e261c4bf83a30022003c006849d188e103c80250078022003c0069006a01f189c303500d8cf230fa805c2af081922c64588046a01323bc1094fcb801a00440078fcb1386401e4238966a00b101c4a65003861e12427ecc42508d20d141d1836d071a09647ec4fff8cde30fa7e5c9830d3e261c4bf84690022003c006812112e6183431a8fcb07c225447fec34507462d627fac23707193f66212849a9fab0d141d1846701ea0e3a7b9c2091ee53c6e2118f1a988f0e8c22f8c469f9700b4015800d027a05046a5c1a302290486008800f001a04844b3496f884a30f2090c00d0022003c7ff896f13360044007800d0242352a7aac5df0d1632aa090c97f01de1a7c4c381c5074602fc090496f92fe0d1434f898707463d5461e869f130e0044007800d081e10944d7888310ed1a7e008800f001a25bc4d5869f135e25de21b888510ed1a7e007800d0022352c007800d002200bc4b789ab1b46257c4bf8977133e1a7c4ae80310022003c006802f108e1c5c4c9874b12a2269e11d8db28d3f25dc007800d002200bc4b789ab1b46257c4bf834512d2008434f899b0cf2269c31689931f4f1a4c73049a79f4e26aa34fc6350d3d25de007800d002200bc4b789ab1b46257c5c489a71faa25dc1ee874d1f953f563738011001e003410687351fa93e663f588be9d2710ac7494f3f88f603ac1c74ef59fb2266a4b7c96f13070044007800d12cd25be006800f00223e644d7897f1fea257c77a899b12de260c1d38ffd13863bcc4df86251ab5260e4bf896f13060d344b98f3f1f4e177c802496f92fe003400780111f3226bc7fa895f110a260c1a6896f128a35444c79003074e25cc79f90071f4d400e006800f00223e644d7888512fe25bc4a28d51131e260c1a690031e7e401e2eb9005806200bc42a87171a46267a801c00f001a00444bf8fa712ba3ff47ffc84713853ff64c18ff188e60d345ad4fa7805a00ac00683df108e050409e81d102293bd6007800d00223fd44af898308e60d347ff8fa7001e00340088ff512be3d547ff88850d3e257405f8ef506dd1a7e1ef869e9eab0044007800d137e18bc7aa4f99930625fc7fe8f991fe225ea800c68110d13e66008800f001a259c7ff8473069a0044007800d1f323e9e314863513262d6c4ae4f9991223ffc239834d1f320044007800d07be25747ff834d108e2d6c4c94f998836218c7cc83590022003c0068fa7003d1a7e016802b0d3d3ffe016802b07420e9c4b989ab0c6a1a7a7fec9830022003c006899b1fe2257c7ec8cec9fe30044007800d1fe2259a7fdc381094a0e0a7fcc4cb0a99247607a8614885f22ac48e842e9fef02fc5a34ff1805a00bc7f84ff5805a00bc22383829fe30f4c1c04fef886210127f5c303067d1c76230871c9fcf36ac4054fe5840e3cca7f0c68b19a13f7e44588769fbb092c241839e9f2700c40178f929fb70abc3ba4fd98022003c00686791a97352c4df46fb8df621a27eacb9112c11bee42286fb0be93f2e015802f1f953f460d981ad08113f2e19d828c9f8b0eb47534fc39dd623b41084e038646380a7e0c6eb0dda22827dec3231f671f6c4034fb1884a332a7ccc7471f32267a7d3c1ed0e962e244cf4fa38a32339a7d0c69b19753e7e28c869b0c253e765c4801e9f3719e45e54f998022003c006874d199625427cac4f309d62cfa7c9c77d0f221c644cf4f8f8cf221b27c6c5410c993e1e2d586609f03069c0f14f778c461812685c20f1a153dd63d987b100c13db606c837e9ed7017402d87ce9ec714647aec73b0e513d4e28c8d6c9e73146c28e8b30889b113422780609e5f354443b8f1790e610fc220858b00c13c360ae86609dff101c20682d908b5))) (q (q (ReplayFast.packedGroup 6 0x430639a8cd29287422c4298942a11714942b18c998cb2211c65949438a4a288c4a18bdd13ee285c42380b31931071e5038093011e01cc8458a2f14661d340e38a0307ae0a2c85f8254838f11a40e350bf8126023c14681f9051542f6146828b03f208b2029c07100a642f400c82b102cd42f603980551286059415950bb89be148a84ec7a910e5071e049808f07460d1481c909d217608c450b8a1b050e071c6a950bb8126023c1d1834520722d6c11889fb07c20a2a84ec093011e0e8c1a2903904620a1c145820107c233544fd508b8a4a288c3ed8a33108e286c3498731211514962928a129a83340c4fd4525a13a149450b8095012228cc317888d108e1b745178a1b0d1235043ed8edaa173109485bc34506dd378e27f8de29af314646bc4f37856634f63fd87749a3b00640b345259a7a149431a8a328a4b14945078d1d1e6d42b621490a58d0621b2292c525146541fe34084ed0be932be423884920fd14960488d3d0c6a023c8528a370bd6025436e8689215a0f6409f80e70a4a32ba856c07300e201d47dd90ad079a0f8485aca071fb227fa856c091011e014c0a0813f0156038a292c091012a34f431a86dd0d12429451b849500e601c403a85250d4e1244734866f13062f2c137840f1416050c2034f2f86363cba83dc64d10d215043be87729a7b34f483d85d7012a02443708a130d12310283dcd3d0bae27ec8528a370bd601cc038805300ea42b43378e69146622444468a0f145e346c50384912162280c83d840f082a282c203816501be42ce429837ea0f711a41d5886b0efa1e44513907b1d5233244ff507ba0f6284a858c3ab068a428a857c21f070542b65098d3d0bae429451b8ca71466289c83d8bf884ef1d0c02283b504ed41ee42d907b18812fe65fc85f4a157080413950a9882a21aa853c0df0705429684e88831465428e2348b5aa143158c32c509d94663cdc3178a170c52286c2eb809501221b84344909ca13f0c8c1da849aa13b284c6208a1aa13706ec36250998596126a84bc165081542563cd886881cb04d40724417882e1722849c93b0b9142463378d04a11f19bc434508d8efa357a845cedb1425414e39e9052a1131cdc62b50878efa31e2842c1650cc1420e27890818cde17d283fc091011e01c483e435791520d5a83ec141027e02ac08a4bf989c62fe4434507b812a024434486930dba288a83cc70510820dc283bca37171228ba83ac47d20e6060c59b5073877a0dfa838c33b106941be2258b38a0db10f4202506b8efe1d8a6f7c8431bdd2f865968be0a0d32a346988ab2a0cf0ac43bc505f87020df40c5905ea0cb0df4831c43908760182830c38106fa1c5438b818b0b16417e173806096a31dac1728b5117ed416e82d86590cba15840b1904320bb0abc202830f0ee9416e82c82af20b6195c2b084070366410a82dc7730cc216cc0b19042a0b3102c32b8778a0af21a44368797083e22ca82ac34b167d414e3bf8c3aa0a31acc0b0865ca09f18943014ebf8bca3afa826c87710e611045f2504b9672113c43b50498c121c441c150479d1e1c12642c79b1909411676786c30d8a16e40bb8b4ca087281c00a8013002e26da820c02b069e229a81fc05112b61e7a81ec0d301b605a27c3cf870cb925764fd8015002e004c4ae503b868a348a81cc34507460e3281bc5c30cee325a81ac1c30cf61b12819c18b01b940c653c8c4114f940be52b8a7314ee276c53a502d9d4e2aaa797c321169909a62648268801b00347974f17801a3c5a348c00d0d211136006844c916b003445a4bc3801a2f0a7bac00d1ee937560068dd499870034661448d801a123278ac00d1e2938b60068e2c9c9f00347274e27801a389a71ec00d1c7901e600680789c1300347044e25801a389203bc00d00ed00f6006803c80f7003403d403f801a00fa3e4c00d0f912fde0068bf69baf00346eb4d65801a35925f2c00d17c9309e0068c26976f00345db4c29801a30a25b9c00d16e52df60068b7c96af00345ab4061801a01825a9c00d16a52ce60068b3896ab00345aa502b8a323482814c58b0a093e8e39b8fa2a04f141430450258b061592811c2df068140860c28166a03f221c439501d85ae0aca80dc1870981401e1bf838307ae08aa7e5c5d71ea534de0068d369f270efc1154b3d89e613ac59e4ef583be1b826adc0ed0d4a185269bc88b1c9d082e1058205167d320e103834906e1311e1e2839e930f02fc4c34c2b8e9a218a4d5c79d084e21aa4cfc1a9021d266e40986e0930f1d044c349938a3225b2230c5df1f3d067e0a58461033d263e39a851909e23fb24c5c4bf097620bc44a497f8bbe25fa4c3c20d196a21045c8497f8d3618524bdc68d0d8925b62ef868b0c2525a633c8ca28d3f175c30b45958cb20bee2d98772846f0c8c39c8806824308c4624400d9356212400640598efa2cca018c3bf070100b617d802c805f07c40f3836c805b0bbc24d402b86a2177442240218d9616542e4401181322cfa007c4e5167d0036008800f001a259c34f898712fe11a4008800d001e00ac4bd802d005e0e041ec895d0706103c02c8c470042270c3148d3713350086090869f130e25fc2348011001a003c015897b005a00bc1c083d912ba0f5c4a8805910c2311c4b689690062008407786a30d4a262c61580450e2e267c1c9838f0466) (ReplayFast.packedGroup 6 0x146469fc73317dd34d653a834d14e531f61d18c7c9a5f2ac41068a5a9a570e8c1d78a589a5302bc0b34d1b8756117c7d24d118e7a34d2686c7330e622b6a685ca8714f634bc53c48b580a6004c45a4d038dce34fa671c73114d932ce6c18ae50cde2bfa5a0c5db040e2d0264cc18b08b531960298015002e004c4d74c5f861a023e029808e85f30d6417c404b84ae012a001c359000531461d590a297d31e2c68547f980a6060c03047f78fee02043fc4b479cda38ea59ec84120810be612b82f8946f1cf462b420b804e082a519c0271679289e01c8f3894470d1c5a341ed86b207b250bc0371dad284e0448fe8941f1ba4835496f876225ba503c5b31c45273e39a89ce94071ba482949ff878a3f72265c4cb1bf126c616289b093f70c1473e45a98b5242ea4cfc1fb203924be057892e8a4b014c00a8013002e26ea130c0af133d025606680b08127014c5f4408f802a3c5203ac20109c61c6a039c4731c81014e0298a1280e3006410f8d6480a728cc0298c6480af19e402ac5d717f1014e51980571f4e015451387470e2a080462f8a3700a6283c039807100ea023c7dd8425195d023e2928a17011e28cc62889ff00ae3e9c5018093012a01545138747106e1f4c13084e30bea20fc669452580a6283c5198c5113fe0ea42928a231a0627ec0e280452189023e0298a0f146631444ff83a908d214945118c5f146e023c4338679093a285c0e28d409407015c7d38055144e28cc3a387150402317c51b808f00a6283c64c88671a36281c5018caf8746338a64cca3300a6283c62f8a37187e280e5018c510e7627fa62fc055144e344402b4a2f88d23ff24ebc68d0cd2334202bca2f0e6e0984292805313ae015c439889d144617142718d2a80af015c5178a3700a614945118a0f0b8a28cc62f8525144601cc03880750d9207144fd8d03195e212485a8fba98bf149451186931a51015e13080570a0613742928a23142e28bc2e2807300e201d462d8e69193228ca62dc68d0cca1b0a515c1bd18b5275e62f8a2b0efa149451190d1145d014e2928a2321ae28cc02a8a27012a024c0298747111e20f2029ca33145e014c51589d721b228da4ebc781011d014e1308a331a1a015c281807500e61fec02a8a270a4a01d4423877513ae32cc02950d9910a21ca686cd0d0a4a288c86bc77d1f4e317c5178a2b21a317148684d0d84c228cc03980751a1a223c4428a2f146e023c3c08a2b0ff62cb2686c525144628cc6868a2f0b8a098427187371a5734ac29a4d0d80aa289c04a80931a1943564f98e86a1a71a3433486c284c3098451950d18e6e3174517426184c234a2667c0bf074e0dc250dc9df080909861308055144e1c4c7d38c5f145e3e8c515426180aa289c3978ccf143628cc3a3874b145e27fc28c8525144617143ed880b0a7a09843954c5f80aa289c3be87af18bd42fe4208c609f4f0154513877d0f72317e0478a368e871d0c62f4c7b868a3e9a505c0bf074e0dba047c08f142e149463d408f80aa289c5198a0b195e27ec039874b0126023c868828b217e212412a50d180ea01cc0388c511f760f741e58a0f140e433e21284691709314602a8a270e96024c0478c50a19b036431e4c51844a3142865c41b10d5350e11283cf06f932be31983e1195d282e4ff8d431415432623490389a871cec5094a0b946614945118a1313fe350c4fd8847143621243498519141543160938125016603bc6a98a1a9a870154513807300e201d468186331f76350c517874721162ccc507508b911e3a5a6a1c6331426149451185c51a86283c1ef8caea0ef07ec1154f89887a21ea678c0b30709327606c8608991f0ac43ba42f1893a128c178832698970d141c8405380a61972600c6ed03ce1c0a5cfc7e110092d3e20e8c0080ab28cc5098b4f142e1494511884714361a4c28c80550c6627ec4248a0b9c6a281a048c3451aed015637c8055141e2d3c50b8b9f108e286c292807500e21ad43738093012201cc02b8849140e180c28284dd0cb239a42ef903b108a280c1a683d3141610c42624b9f80aa283c442888f20ed2d3e02a8a0f00e601c403a8c4b146e2e7c7dd8c8f07420f241ee83df169d323e039807100aa283c6258a37110a024c04884c3098a10dc6474c4b80aa283c2928a2300e601c403a8b890cf228bc4478cf107420f4c1e483dd07be3eec5a7ca0713fe27ec1a28b4e98771a4c75949b385960b44251496b8afa15dc36542c985920c9a39fc6971f11071e373872680ab28cc4248054810b1e1c3748c690e06103c100837c80ab281c0e389ff2186015451987db145e22046254055940e071c4ff83a90a4a125404a8093146e015439f8791145e431441b88390e5e226442d885d14261b9c11d8c9d0fde1fc423489b30122023c042896b18c20e4c394834f06a2039c289813f114e27ec07588c292871f5c6ba473f8a4a288c5038a37038e27fc1d48469128628bc39f832310d2350c36084a09287149450381c713fe015424a80950126431441b8839109e226202aca370df2015402b87d10f9e28cc50381c713fe1df45998a030a4a288c862807100e601d46cd8e69092a124437c80950126015c4a1883b0e5e284c3738c3b142e422c28290c790aa180a4a1c07100e601d42928a230efa366c734894310d6103c20a8d91141543163e990c38dce)) (q (ReplayFast.packedGroup 6 0x469c00e84e30e5e468c282805f0b06161c83386590d6247a48f8c2011d021c148f351e98cb21ac42d990670e9a3e1c1ff887b0e5e47a48f7cda323db47048f5d1e323cd47a6740874d01021cbc19e883910ba0df48f391e315be2bf45d88b20a3c73a048f151e7962a2bd456b91e58a322eca8f1c7051c2a2a141068a6aa3473e1c1ff887b09c61cbc8d185ab20ce4772255c4ad095620e28f0c3d11ed9477e58f8b19194a2c9a8eecb1f1632385459351db8fca2c7a8ecc7e51629475e0ff91d58462312458f51d3867a473e44c8838873b07fc1ce884ca34f02048d38f870806473c38791d18e9646ba8e7cf8707fe21ec27191a30d6216ac833872f2397472c8db51cd87ae44928dbcadf236e2c928e5ce81239337ec71dce3b0e02471e58a91c595ea3e8c56b51c387ae0df271dcb1d162e2be48d88e3aa34700748d18658a3832c6c5388cdb151546fe11d81c6a37b2bf43498b12a33b467457a51bb95f21a4c58751b98a322bda8dbcafd236b3e8c59051b3a362184a8cbcc491639464e56f8c4115f9388622e91970c2a184c8d891b308fa464c0778a4b1c42293a8d9c51915aa2aec52f8e03148546c628c8adaa35f212412981fea35b2c945908f1916353a063738e80a35307fc1ce8252a34f01fc3a7870f234e3e1c280840307fe05740ff8061222e461417483350ea9469e3a7870f234e1ac42d591a90cc146ae5769195162146a64268403073a07fa8d3c01d0cb246962a98502a347154c28251a195f61a4c588519f90f621cc21b889ca33b1a4c585519b8cf22c2a8ccc37d07060f5406f519795e62b848cac6790be9464e5488a9f153a359c54c519182ba062c205518f96d20e328c6c15d108e1974359918b80263ea27cecf9d12a94626030855b1c49461e3ba87ab1bae42d683190b4835306bc0d4840ca30b0c2c24840af835202bc08a506b80ba017c22c4471912641aa237c46f08e22cba8c1c22523030f3c1c242d391260b4a8bfc48309852d065c88c250bfe2d042fa517d9f0e353c330517b9f0e19846a78608a2f320e441982fd05aa1d2419e51779c4a375c5f05175994617d42ec8af0a2e701848979134a2e308645bd516f8c4e30628b6c221070922c60e181c5116145ae06c900e8b3b051c2ce5169916623740a75167878e0e7a8b2c41b1b15458e3678602a2c3158c3b9515f88fa101a8aec5d30dc9456e1808838a24321cc89081f4a2b320ec41982e10679455e47788b6a2ab103c5d651538ac6439a8a8c017002600544e1514f8f02201a8a6cd0f07e90d06145828905ba0d028a5c0612293140430151478ba61b728a2d0290c11450e16e833ea28318c4302513f844e417c38c50db8d56436a89ec7f5066220da89dc3db03ba04ea89cc6610cb206b435a513785b610127ccc7ed1f3144d606a837ea26710f47c4837f01aa2f92898c66f0ca544be222844300c144b66a9904f0316162c030512b8cba19640ae855b00c1004623486f10021341e42286f11a0d44a621f8dd29bff1b946ff86da802310941d18345071a0e3c61f8b3320260dbc017817d0afa0042893c3fb07ee0d4c1aa841f083a2cfa892c21706f9448e43b887322431efc226511f881e31ca88ec77d18ad446e65b837ca2330ab400a511784921d5288acbc310f5444e41686dea223102c0d58168a21f10d42198060a21b21ec885c441221310fc030510790ee21cc2208bc2a20b15145a64e2b978638aa1f2c37d07ca0e0a881c8872099440628c869b15a54266168909884670ea41a7823318c143fe1528404a0df1fcc3fa801280a7014c8374b5180a62d4282fc05320bd41960299064a09b014c826506180a6418269bc0531a6d0036029800c9e2f014c78b469180a61a42226c05308992f0e0298bc29347014c4d14f7580a63dd26eac0531ba93d5e0298f569987014c661448d80a612326a8c0531aa138b60298e2c9c9f014c7274e2780a6389a71ec0531c7938960298e24802b014c00a401380a6004a00bc053002d1f2602987c897ef014c5fb4dd780a6375a6a6c0531a992f960298be4984f014c6134bb780a62eda614c05318512e2e0298b8a96e7014c5b94b7d80a62df2024c05300910186029806096a7014c5a94b3980a62ce25aac05316a943f6168842ea1f71ea43bb50f983123db287bc8b7028a230a652c6e9194943d6171822ca1e7014c0248282a1e30ec44734fa980a6005c7d450ef80a6089475487170b16417a876c469159143ae11d8a98a0c7014c83150e98cf235124cdc81113353eb602980171f590436055810c9bb706cc6ed50e78ef21dcc18482b2a1cb014c00a8013002e2532871c8cd11ad438618382b2a097014c8258872a1bf014c4428e4ea1bb1a4c6204f5d84763d72615c3dd111e30aa2afc01d0abe0ad286dc0530ab6018486bc1570cb9043e00d810e9a5306a469448278dbe209c36e50d1830e077a862c781150942ee0d981ab0cb942d60ae840aa1470aa43ba506b83ba1b8a829cec511f622ca820c231038d40760d986e08213042403b4fe98efa16dc41944178cf21a4c65d85d719463254309886910da325c279817b0a3a1e7420b4f7f8b463dfa7eec473069a0e527d3cb89150d3ce602986d503b6375c41c4f15814e053a76bc28f0ec939f63f28a849c771f945f74e23a15229d26fcc7e52185360e28c8bee9a83) (ReplayFast.packedGroup 6 0x353c90987470e96211c33092471ff6491293ed2030bae49f2952d28f253e4a8e59092a1954634c4538529f90da19e45748d8b15d5491694f924514f94a7e6aa81ed253b2acc8fa8ba0a48b29d45398a85248a29ea909d23d252e124c0408d4f24ee396438786590cc2491c7fd9213109a1a9c94c529b8d4e49d294cc72f246549ee58f927b164d484e3a492110d4e484a834d06914b54a5e3978849252b212c93a51ab8d5246aa949c4830d62462a948c58309ba140a8b2cb2322ca2a22919d233164d40b654a902d14c54a3e5878b0d153249445335289a25e0e0a93bd23d1cb21c3c245848f0102353c93b928910e621ec3308185248e059c00d884b0d6a0e5c36783810c0a35a4281528d956e2a241a383f4a51348f424780811a9e0e74180830709163964387928909fe140403c928f072e19841c0815b25194a3e06980d1251b114c945c2e900c14a2691e848f0102353c2458e590e1e212442583970cc2491c1c09212a50f2ae40f68a8aa50b2aac0f68a7ca5072bbc940cafd24ff32ec56f527d8f022bda93dcadd1622359c59152798a323fb293bd23d24ae123a93acb1f15ba479457d5273a3ea2aac5469271954e3d4c51f526f95d22b845678fa315d5498e8fa8aab195628fa92ccabf15763e8c564523d80fe353c9074fc9868e3f22909caed156e2c7c57d8a89068e3ae28e4d213239207b45598aa7156a359c55751c9950e29e45408d67150939661ce84e30e5e396485d91c922fa05941ff815d10f6477432c923d08fe496491b926f0d52498a937c4e30e5e1ad470485b30b4a13ec030884f04ca472a92cc6b124c548f672c91c9073a45f40b283ff10f6057420190bb09c61cbc92c8491060201e427d806105d248349378751044248f2937c2010e5e1d349374f6384763d8a937ce810e0a487a933c89910721d3a931c01724cd49664249236a3bb353c26e807aa393396485d91c910f645f443992470952181460786590d9e123c92c848aa393396485d91dd2392124c92b92632472497e317925ea4c742ec8e4849301021ad43a792691aa534be6978a74a393138c3978e81109647248db52618e02479a92ed25d0cb5477672c90bb24c6124c187925723ba0c04930526d954649ae5458afd01222952931d1dd24c642ec1ce84e30e5e120c93286a9002e004c933cc6512aa38544b151dd9cb242ec933849301020c3c18091dd2176497a934d24722f9499e2718849241949966078658a4c7122c93188490e9d49660409258a4c7396485d848f061e0c0492b848b01024964930d25b24bf45f492ed2470c09496e36686cf1071496642586b4a4af02046a78658a4ab432c54451dd89c61cbc927883910b64772929c7e51641493e2c385d0a44310dc43d4e59a49e11549108e58a1d332ec57d4e599cb2115490784e30e5e43a49298507002e1aa48d450e9873a493c72c90e908aa483c91d84e30e5e1d34283850b002e017c32c86b10b6608ac427883923de0cf2874c455241e43a4929c4550cb1494611d85f09cb3493c22a830f08fe0c0424386610cb20ffc43d8e58a3e32a841d18aca9e3331545504e59a476138c397925124a639643978751247a47c48e14e599cb23c62929c6a7235149463978839109e4772927c455241e37c422a8660a49b0d1c79350e9a1d2005c28350e98d522bb458c8b1f164e43a4588524ba04221ea78ccb19163e3c645915249830a34a2923c0ad234549161a68eb8a3572bb45938afb0bae46aa8d4ce81235a37ec8d452439bf621aa920cb89164537c6283850b003637c291dc5870a1548ae2c38838a3bf017402f8456873b0e7485d8015245648ec90d91dea4771c3c91451dfa4560e7485d801522fa0ffc43d848708fe0c0418784e323be48ec91ece810e5e48f43a691ad1bf61c04435923f958a1094541523da382478c90f523b803a213c91d91cd0ea148ee41c85870a0948e6397923789c647728efd22b073a42ec00a922922fa0ffc43d91dea4570e7485d8015060e024c915870f03fd48d65368a9f14a2269c57c523396462b7458f8b11246317143c08c5ca457486c915522f83b60182915c07d003a0064282805d245548b65588ac5161629a473b8a4ca457059c8be52239bf6488c58d51df84021cbc8ef52298616489e15581fea44b3a0490f87011bf6488e590877f1649488643d83ff0cc1487e5348b151a622a6a90ecae915262b9c5758a610fae430a90dc30f060e1dd290cca6f156e012c5445217912620e2907c1b30356196a8d2cab117122ad28d1c18302cd0e7603f91a30102124c24791a50032483c387850123f2485c35885ab0d5216cc3b992151f0e0e740b3805b056d4856397874b2429485e258807f0102124c00c8f8702ce2124425805b056e0e7290ac04d154e2aac8f28ab2a3e747cc5435213809a2ae2908c04d156d483e03f91a3003a0064282805d02ce3e1a906c72f23b9482e1a38c02a3e729f45428fa314f1469600e91a523e5482619187d5229d481e09e813f030e038a902c6ef0e4d480e57585d715f148063778ae8a3ff43ac53351fd954e2aac8fa8c40a3f72edc43d51f9a25e47de1de837ca3eb2aac2eb8aa8a3e701fc8d1801d0032140c02e81670cc147a656c8c4115ed46a638088692337466c57351a790f612a443951a38102469c7c3840323461c3c3a491a8a347))))) (q (q (q (ReplayFast.packedGroup 6 0x103c3ab89a914622adc56e8b2716222c8c55085c50fb611cc402879919d223ec6c983f310160bb414d5353a692148c42692498d4e188c9244167a522140c71087730ef24c4c02e801902ce01fc3fd532fa2820faa96cd1df13f64b54387850308a6477c207884d26224cbc06986050c3a19740a192d8a65f40847c3932ea69b01e47d452498cba4924310531180fe4c2c359865c93f74c4496a870f05764d543aa83c5269a41ac4fd884b26a615843b993579c1e19624fdc07f00fa4c2c3fd865d0eea06c416c89fb073d4d5698892d50e1e1d549a6906b26924d3c9a9d32f26a30f14009824b13fe0cbc07e90f2a69f4d24355930b0cb94d3689780310b064b8a9a5c94d03da257a9a4c5610d521962997d29322320b6499752938eea317c94987faa623114c8ef92d50e1e140c3aa803125c6062c069856108ae0b649888d3ca3732b6473391b90a694d1e1f9819702a14d1602483e705054d0e40582cb10094d061fc83f505ee0a6a99fc15700c14cf6555932719d94cee2128aa4a66b2a4454c8a950b8a4cd2460c18511814ce65558a95157e117c816533798822a4299acba915214cce5708c41159d406e0c5901aa663016c0ad932f80f20aca996ce6d14414cae55b8a6f15964ca64ed8aa0a64f2bcc33c8ae0a64b12f426083db1b114c8e8ab8210a6374c6c5495321869a2a8298fc243263b03cc5135263a4c62a3296ad2d50e9d02ae055803ca637117c55e5319879e0e020b3c167223216cc32f531795ce4bd697a8aeea62b4c4c2ad92eb0eea0a8c97253138ee60c243bc4f9d8026319400a8f9ca6230a8c98780789e6f005479b530f848e07fa986c21503fd4c2e03e87fb25c14c2603e87faa60f058403b53058f22432a981c22106f94c0644b86e10342077a97fca9b17122a7a97ecb8915914bee19784bca5f347c454452f7a1962a0297acb8915d54bce5858b89161d4bc6552846915194b5696a87532582017402f858324ca198470b801921cd4bbe20d83f8a5db1814971856125d64b94151925ca5d744643ba52e9843607fc1c0839904a54b860ab816125c20182973d0c320854b9603082b301a201e2971c65925b61982970ce4700ed34d66aa8d34a5bf11cc54952dda2fa181496dc1ad248d4b5691c92650576303c282866100ba21ec61481431c2e34a42078d69015a4b5496ccab725af35cc55052d58ea60efc0188279073d352e55c847315452f760a08bdd1a9604f2969c01302cd3aae55c8b13159a3aac54552d1a5a24b3e3ed92cea5a3202c56d8af919ca2c72967c7e516394b361e9837ea5971aa42da52c98e8e1412963c30706020ba2962c78115914b0e3589274a48313743bc921b165a100c33181b324814b063a48504a57f2c7c5378d31154124be4978620a57b486c15487750ef215843fd52bb8ef24ae62018662a56f06bc45a52b5963e29bc591925115414ace54e8781153d4ac602689a7951a296c53a8aab134e28fa689c84b15ba2c8c57d8d1316214abe55b8ced15114ab64428c26a5571cbc93a52a995a22bcc57b8d6715f14a9e5438d051509123e03f848ea52f2aac0778a3ea52707fc03c5279955207b453d527787820e02920c5b3002d48f620d841514ed3a9e55b8a6f1d4e2a828adc30f22b512a64478264891f0204249439d95722a8c56689db14e10aee1ce82bb091e12a4387921b247a13fc85d850124823fec03d925d0e8e174c3fd877505520184427918d10aa1ad47bc8604a483486c5ae912b0cba01ec15483ff0eea0ba440d87faa47b46ac0d982bb0952486c1ce92910ee616cc00b923d24b946ae948865897c3418c1c144a9891e0aec607866108061de2247cbe1235613fc1ce90bb0576486c3878501091e281c249884924b9123e90d845d0cba196472c814302ce15844a6818510f626bc24784930952482c7dd523d8e8e1fea8d5c2bb24360e748d581b3140e005c71051ab85760e748508e209cb312c40094e21a52239642814be19c420aec85d92652356004c2d98be0a3570e7415d90bb181e19840b3805b21cd2f865f087729c430aec1878be11c41469e58c9241164d396602f90e69c430c3c3b942bb8576388443d83ff22f938861ce8e5905761cbc71084ff22fa05944b387470e96212492f4e21873a396438782bb234e48f4271872f23561d1c3a58e012522421442484911b46497c00b8ce10cc21aa434486b11c0a367c8db885710aa04f49478e2124de25a433c8d192405497e4db8963003e49444a851ab873a396438782bb234e48f4271925f19c23fec4b391ab002d497e67086b1002e49760098966a34f020418383011a9e4214330807907fe057427e928a9ff7004c2d5908499c32d748ee8658857749dc8d39277247a3964387839d1ff613fc28082bb1092124c04080791a9e338492e884724be1ad292ed25d242b211c3179214857739647fd850109fe49dc91e870f073a0aec92b849300f233848b2cab7163e459459352578e5e4a5215dce591ff6140427f9277247a1c3c1ce872f0e920aec249807924ae338494d921099c344bc6705257a47a495c24942bba4ee48f439782bb252649d2254c3bd0d220df215dc39d24ee120c15d8e591ff61404387865922fa353c2d685a323ba056c0308265067212a4174521395b229ac57b9279149d3fee93b923d1cb21c3c94b84930102) (q (ReplayFast.packedGroup 6 0x1154831870f080a101c5f081650ff20aa415291dc9c1b35fc25d40dd8102383201fc03f242a0374607933b90aa4c569718604a61701e403d80771f39494658d8b2514e22a8c922c7db2185485628380dd81ba00fc904c84f10e546e694791b91766312490491b115f1482699a925104761464531502f83da295c51d8a7319fb08ec1d689a788e60e320b3d285009a2a9c52d8ab519fa2a3206ec1670a0200fc3a587470e1e1cbc92289a701ba48549a6860481bb212406e86330c4a4cea06ec8490c0a211c06e4ab394ae334c53940dd8b2a4c2c32e8e0101ba1ad40d381b125620f7c09f40dd8b2a4c2c32e86890166174c448934f0dca076c0ee806101ba004c98a8d130fa6103c69a9285156607b41b78a5b074a2a32559cedb14f1269e92281670a0200fc3a587470e1e1cbc4d39209254640bc559534da5c645f46a7934b80fe491a904c849007d2ace52d8ab5154a482455949a7908e21244d38633267718bc958502f83da295c53b89db14e5269e2ca86052616197442485d31c02213c42b933b205e1ad40d381b1027e07b44d3533b8b2a4d3c372818703be0334623934aa48b059c280803f0e1e4914993c3d3225e0df2922c167007e1d1c9228cf5264d4cc65638a9d13b629aa993ccb1264d33d6989859519e9491601f870f0e8e059c28092451a9e01fc993d17d248e215430252458ac2174c42a8847109e215c3028c1906fa036c98584571bfe197416c8e0f0ee9059e01f87470e1e24ac0b392910e961d1c3879327248a4a4438783d325c60e02993c74b0e8e477c9939245908e21249225327a5c60e0a91ad235150d494656c925114bd4c069938afca5db0e0c1be83d901bd4b565e58acaa4d321b491e8a75187e2a92924d23d267629d201fd24925aa00fc43d840f0e5e2adc9348b11260214048be844d176e050c5448acb068e4bb2980cb1f09c61cbc94893010e9229bc93a93199a622402980cadd156e103c3978b230b8a2ea457d866102864b5e42592d6a4d349d495f8d4f252201fc93452ed88c60fd2974d0dd15754afe3538658a4934b5401f887310f6103c39792bf04ae1d240b385010b2a11345db8523113a49244f88ab715ba2c8c5448acb15f61f6c1a384630a32304494683f3107e050c32e86890d9e186c30280a101660dcc160889ea57f21cc43d840f0eaa30a440b8e070eea160c147844d156e2a245658463218b0d1c1f9445397662c7a01fc72f007e4b542298749218a4afa972c83109854b4e3188c18a5334684945cadd21d343a4576445388a600fc96a92ab25164a64934d2691eed4a2e955870f0e5e4a44281928b0eaa48cc353865b248e4c648b2528b8b0e0174948927b2233225c353865b0db618ac98050e5881e02cc1c150c590964312868d0d10dbd431601f92aa9e6f2ad40f68a869c43431454349fb95722abc33c8aa888a700fc229481b95321a4c54a445380fe353c658403fa5aa1c3c15d803f1c4214042ca845310364ba43ba92eb251619744fd85950d6a4ba43ba861d25d927ee44992e49037114c96a8e210b2a00fc38792d3249e3cda229c45325aa38842ca8501007e1d2438782bb1c5e493c872881b25c21974359884c903738bc658881b102e27ec32e81a7223213024fdc9fb223344bc90850e58e9201f41298e2f19621cbc44c91190fa61dc4872865d0d121acc9aa50e582c207fc03b4453a5aa38842ca8501007e1d2438782bb08a64cc49278f3723f2013497490e50eea4bac98a807925161974058861f0d693cde79b889922314cc62ca92d311264ba43ba92eb25161974972d2e504ca0b6419c86d509814b9615992e50666496c30252e98fea41bc00a8966a5a7165479b877525d64a2c32e92930c0a4c5492e52938d9e1b3488c528ba66238b415192d29e6f1fd48378fa888a74b5471085950a0200fc3a4870f109638bc927845323f24842229ce2f19621d24397889922321f4c40d845313f63cda88cd1790ee9114e65887d30ee2114c79bc65d0d124d52229c45300fa06140b08e2d00ee4ba406c8ab714de2c9c5888acb1cee294a717c6ab0cba4b840d0881710321b82710c03f252238843b987790fe632c488c49fba5c2055c3b8928a93171aac32f81a10dc100fe01f89fb25aa1c3c15d875502ce14042ca92931e6e4d3444a898b109a4d4432e861d0c0a061c0308e2f066a0f6c25e5351a48e04146c4498b931609fc260534d9e6e4d349a8865ca6ab2b7476d8afaa69b491c7bb884ca5273cdc9499355269a1ad29acc0d70c094d369a6861d0026181498980d1262a01843b8830305d14d5679b865d269a004c0ad935aa69b311c9a65293a692174c94993518d4e2132988c0d722814a4e44b93590c621b6a79bd311109916562b085949a270a8c19582e8988f4464949403f93f64b5438782bb0eaa059c68983c50a0200fc44a898b097a0cbc19a8061118207347c38f36807f1d549a4934f26a200fc88b911903fd00fe01e803f188d344e9aa84e30e5e344a17dc56105f54c2e9859246a6ab225c4fd92d50e1e0aec3aa81670a024d249a785d326aa180431893590da24d7400a925ca6bb4c4c32b818d26b70184151832905d14d6644b865d0dc2060498053558c0a1b94868812f019a04a41cf9117007d4d4e1df837ca5b30b7c22c49fba5b227ec96a872f02ce14049a9912f1a6a) (ReplayFast.packedGroup 6 0x46b287fc2fd21fd311e01f84dd19621cbc3308455188e48da8d6c5a50b6620e287fc2a1061248ac0304c4782ba1cbc38784ff0e9213f4030928b002e0a8419682e920c610cc94d86b5109620be5938a8914de2b2c7ec8aa088ab32c42ca9313002d00fe417803f188e43fc22a86590cba33849b58d4f08020b8c04091d124c91156417920908a9466656c8af71a7b4b3c6084455807e20bc87f8c471e0e19842078d3d0802138c397845523323a0492191aca3331cbc38781ff108e08c48cc518d9b16445e54e8af71e02293a22acc47007e115441790ff1a7a3c1c330815d1962138c39787470e9a4b2402f858708b608bc8c6888f24bd34f678391171a7943fe623882f007e115415d887b2526338487f936aa5273c1c65884e30e5e4a4c69e84050556005435886a92373472c709c4e30e5e1d2c42491b89a7b3c1c84284e30e5e258c4d7801f0f02384c842872f0e9634f2949cf071962138c39787470e9a445c20282ab002a463635891eca22f1d34842872f12c634f64a888491a6226da623c82f007e445c8c68b5d0cb21974895816308020b8c2c192c90ac2311c2c192c90ac201e469e518d905e482488b82bb007e20bc22a91d52522160c32b910f10aa3bfc0c58604a22f00fc15d91171ba644aa88bd117057600fc9498cf4a22f0aec01f8d91105e1d1c01f8c0f210a25543a6895109c6115466d895e905f20bc01f82bb222e4d8c4178595231a0aec01f92c3222d463615d803f105e445c8c690670cae262a8c6d18d2582160c9b0518d8ea6445c417803f057616548c6874925864d8e8ea8583239f475432b898b081a0aa415780610316259c8e78ffaa31b1c3c88b882f007e0aec8c69363056236740ff5363a5264d82961d1dd2527195c203518da22e20bc01f82bb0eaa47542c186572522262c8ea8657081a463415481b100ee01848ebc18b016146368ea86570b2a103415482af0ee201847fd8435231a062c70492930c09475633084010ef1473e0d880b0a22f20bc01f912b055219740b186590ac20aec2028b5d05c6259c71e8e29002920be8e79363007e0aec39791d51e0e1984658911723ae21ec78b8401102e20bc91c924fa586005291cc2470621445e88b9238a3af445c3a951d5a22e49928e7c74f222f00fc397870f26c6445c8e7887b087e110471692910cc210048eb51cf8e1e4d8c88b8749007e0aec39793691e0e198465891d5054a101416f8433249e213412685a50b661aa48e7524fa57e1ac4927889924bd47560ae8e2d25164754853528b8d124a2a9b4c65926d6353c9ad8081252a094a88bc03f26c61c3c15d9117233e21ec21f936b0d521a9c355824d1099445e387875526d24dac3448f070cc232c40ae80610a02445c853928b8d624a2a88bd117048e2134358808ea6d7196432e858302ba01829b4c2a5080a4d962079364a6cf2a742348ac6a6cb2c7c5918d8b164d4d8e01f8ce11e0e4d868428966a6bf2d744b34c59874a31629aec7d7100d4d6e15281fea6a32a7c4e38a58a69f0d145d052a195b24374586427984f20c42918c7d7195143b68768a9e9bdb224c6f64e3b884a362a6cad3371529262e158840c8a0f418c6ca8be088ab141c42a84550c0a034c918803f0a0e262c93288471c12141c271803f08aa3e244c58c19181e419c71d874d0e5e212490f92131c2a4a8271dce810e5e488c4238e3aa38f471c58b523188aa141c317860501a6036c15d92d3007e262c7c48c0f0a0a4994658805f0b0e1aa4918930b0e9a22341158da31bfd48c600a82ab080a10c44278dfe93171c3c280885720c9141e01f8f8908aa138c28386011316303c8429230a3c310c48f05231a69e48327d4cac50f0e2b1a4c5c70f0a022f82283c4550c0a034c4b3803f08aa0aec7c48c190c0a036c0698fa90a0e262c2c1865900921d4c658923126b6419c35892aa8a0f48c438785011c5a418c28352318e9e1cbc280906300c2101415482a512c226bc4da801f2462258a7d4c455007e0aec3028fa901a630649a88c0f0ea601249328cb10d52259c9adc217002a0aac1238331080a0de414153518e9e3ea606980db0a02262e83180610a0f1014152896688ab00fc15d845513163ea428388550c6d3ea630e86588a0f262c283870f007e0aec22a90851f52218431a8d649f530aec01f84550e5e3ea49a85355870604d41be5351a57e49d27d4cf81210a419c03d8fa89317262c283525f802a429c71482ff1071093600a824d214d489e5318af71bf22a528e9ca6115d237e45494f8182c61aac32d498b807e0aec22a90850e1e262c3a3874b1256368c700805d25da474c42486591962211c42b8f8120fa35928e9d085257e4854424866108021cbc8e9823103fe497a8e9c72f23334b3c6248ad915ee446628c872aa14f489c00a4fa9a6263ea24c5c70f007e0aec22a90851f1244643a4850300ba017c2c390a713164d4494c86590d6246643fe8e2900f1466644c917923a620e48cc8078a6a342149a7d06712cd262e01f82bb08aa4464281805d0b0e017c4c592bf2555262e84291891c0e4c4c3f9898b1f51429e21889d3214d466617f81fea23300fc7c4870f05761154842872f0eaa140c6b0805d0b0e4664207911924664856833807b23b9446644b91190db61aa48ee91b71646362c58f51dd8ee64c4c3fd44558b06))) (q (q (ReplayFast.packedGroup 6 0x37043ba4fd18e1600fa412c377104a1ec47ba936d1fa14dc6887915ea6db057493dd0631b8e102a7e8c377104a3dd43d987b102ba1df45938a8924f6443c89586610ede15847098fd108fe462a93dcb33159544de2199136904b20941bb877d0e5e2c7c3778b230faa49ec93a9369a57e15043b1529598ae2c4a927d1b7105f489459991f2904b0ddc386872f0f4e1d243de87bb0f922084412815d105e443c9b4915f252a2cdc9658ddb08fe493a94ad10f02ba4a540d9847f0cc23e1c00b8566a6d3057432e5295897a13040eb83e8905f1cbc4178be120ca035494a83ea905f4a54417535fa1d22b7a961c51918821ca42eb91c8a39f159c84250e9959e19e456a4ffb9ff62d72269c34514f23d8c52b4377807e0ddc26987191f1221cc8749369239e3f5c22080610ab6421490a51cf85c63f5a874c749102e277c3ba44d3a5560ddc01f8719239e08641118add10e6467c43d844100c2134c4b38b5d22c61b4e34486a721d1134e9b585570da6134a8e7d2ab0ea9311e206831102c600521bbc03f06ee311c9af92c305f64db48e7536fa0c6101a9b6d21b0366462a9afd06705624d8c2ad85610eea087403087fb02ba486c4c552c3a6d24d7a8e7c2fb23ba158c2ad91cf25854da62b184e10ee616c48ee5363a0ce0ac40ff85610eea0c343fd4c4786ee1cbc6239363007e4da438c821916ba259c9b5c65d0cb205742ab8060a6d34d8c01f82230e314d962a08658a6c70ddc3aa52a5851e10121bbd2ab1fb64b543a4803f26c6462c0b181b303621acc4c5824f254a101c1bb8718a54b06cc38c89df254a08a21bbc377073e21328b9c3d122e54d8e9558fdb25aa4d86802918a9fb71fd47ed44718c5611c296ac5610fe61dca8b3c47d22cd43fe23f90fea5574b549554e498856392299dc42b10d9433630190cd0c114c9e1138718a6331fc439252d58e921cbc5379319163d4b2e203840b060e0ad2132c26500c14b16171845aa54b0b8c204529b802e058c331528f95961094544528b94c62bdc54a823b2409482659392d5156d472e83192eca37346dc4368869254e46e421292c4a393298411d8a92a3732a1461f8ac6a353173496551978672443c174506994da2a7c11d91969c2f0ecc5cc4e13a21e10226f8cad919762ba215cc4c110ba12ea13ccaa714be2a444ed8aba807f00fc26e827924120ae432c4d6395722bf45518aef179b0d3479348318c6630621a1c62f06510aee6ba8a70857346e4418803f09ba115413c82bb1c26020403e91cb05721ad41a184e30e5e46a21a1c72f0e1e1d2c27e8343264e212c951928f20d24a946b184151592359c55d43438e96472215cd1cb1c26137415c807d17990ae670984dd003a006c27e80810ba61d2c6f887f70cc2385c02d82b906860c4442482509be319844488e171be2060443086e49c27138c397925923964a2c70991a8a5171ac43598016a397137427f84e30e5e4b8c6a991caa4b31aa43558016a44b496456351b9a44a00fc26e8cb11062115413c91b90102211c35a5261953219e454951b989c61cbc00b86b12371492e5758af9153e3c0452851ed88620f4c8f65225807e137422a82bb04f21a9c41884e30e5e48943a591caa4673a04930522589ba32c435480170cc20574271872f246621249125233803a13f442487f704a20184150831123df0b7c20251ed880a0bf425e51d18542018287fc333098120c601f801b09ba09e441887472676142c02e8e170cc137c64608e16906309e441889f7910221ca418c2790e8e27dc285805f007e137465888311be2211c3a686b50102213c8e84df184f21d1c01f84dd08aa27dc3a6801d0a16017c11584e30e5e368c42391ec93ef00fc26e866102ba13ec03082791962115441882bb09c6211c3a687470e5e1ad48f69063109e101416a91ac906309e44468873007e09e441884dd0d561d1c4fb8bcd9be219824fbc62f262920c601f86ab0d52005c13c888d09ba19840ae90ff05764c4c3a386a70e9a0074271872f106248cc285805f045647bc0ef924b10920f644fb80b3243e474c5e69226a497116c202523389c613ec03082a11bbe077c96991ec9bbf443c202483189ba19840ae86ab0d52005c4468747106248ec42a86e4906322343a6801d0c5e13ec42486e500c2094441888191bbd48363c390a8a2270cec1e284ba84f309e401f84dd0cb10ca688986dc84f300fc26e801b04f20ca43308cb12495408657685d715f50ca627182bb007e09e426e8455241a0ca43978c47a53648ca194c4ff003a006c26e86611c2e016c15c818119624084397928b002e0ca493a92bf156e2c9c5768acb1f362c42194c7490666130425d881706220e64128427984f200fc26e866102ba311c194874ea59329dc2348a72a58329ec1068a60a21321ec27d9108865300fc26e866102ba09e46238f8908aa32c434484c70e5e3a04194856909f61d4c12b92c1086e4a2c00b82eb220626a44f88a31163e2c6456e8aed15122b2c5888c4917222fa481a8207116e23dc453802b04894b0643d8278865300fc26e866102ba0ca413c4c4789fa0ca6884887a84f3311c3a7803f09ba115462387f70cc2057465882bb09fe13f43aa928b00c2005c194936504f14a4e55084691595497e7808a40a46f2b5c915caf519762b9a13cc2a104f20ba28e8c017067a) (ReplayFast.packedGroup 6 0xaf43d683371c5e088401f8b11234245ac024909513e61a6434b8a3113e226a445988bf0fe2071c118824305060efc550459fa6f244aa13ecb2702922c6456e872f15da09f42cf8a89190e2adc20d84f10dce21b43408705146242944d488b3068e1b9c4f882071dd621122cfc27d156e2bb4593939115ba052458c8a3113e226a434482570e5e19041ac859f1622435c320872f2722095c0a489a913e228c458c8add164e2bb413e8ab706b2167c58886890c7e21fe8a9887e8b3f1b9c95a86791abe1e7427886e71722167c2fa487f807e370231fc27d15da2c9c344939100b6088443f8b11234219e432e86591a5216a4310863f196e4d5243fd39102922c64373868902c1167e7e185db03ce07a40e3887f0b3e449c0cc88b882c30af41ac8ab715ba2bb42788a311352095c39790a11a262b2c0b090a9215a259c3cd88bb03ca23c4108870484fb2bb45938add02922c6451889f113521a24397827d15124394588908d21af208441190d71bad4236846912aa1cb1b9c95a86790dce321c5a0c4f1168142369ce8a8927220cdc7b384331596423461f4c6d8bfe17d40608c6ca11b4e7433c8b5d1622259c72393a7102e20640b186e1034a3bb213ecaed15ba052458c908d27222b740a48b1915da13c459386e70d121cbc13e8b110cf22e442ff886d040243929bcc7ad27353d9e15490971cb2259a6e0d37900c23d9c6e08966a76310e498153af8d121f9489f53ad981e182286bc6e1030219727b3d0d7274d22e642185dd1f86079c0f481c710fe1fc41fd83f3117205c47b353ab990e22ca9d3d2d5274e0052678c20119e1454e00e9152a74f1fd4975506f91262ef2286c56309c214347124e2f80be19748508e2f248e409a72cc215054e0ba2689c221066e016c02f83cf112644bc9d393a91a260e1472c80de82c319749a48161002641bc151c2a30ee94ea61ed81dd09894e9e44981d517794e960c486e0a747156c83353a1937e19e44da539fa16a156c3bc539d8ac64b547ed929aa61b057433150b5a16a0182820ce47261a1f4c820427d807e09f49bcc5cf26f109f69ce827d04fe41929cdc439066e4e6a9ced06322564e6e154822105d14d8658f87e5146226a44698452a5734ae45ae91610fe61fd49b051619c7a45844b352b98912121c8c585610fe64ae43bb539982ca2d745e4840d0d660abc00953978fde1474392539588fe12048c553938912121c8c5539182921d4a9c7cea700c14e36831937aa717022404584a0a347197485083770c124b848d14fad80263eb29c4c44d10f513e634184f8a70f1fd4199847f1e7213029bdc407080a05749bd53858f5600fc9bc53838d2e1a645978b4b0cfe4e06214886ca6ff08e43f881c6a6fb15f4380537b855201829bcc7ab26c94dd601c80370e514da6443909ca6cb156c2c650a5885a429284ac67d2129336639784e319b200fa83bc2d720ed4ad6279879b0e014486443912091a735146528e1518d22ddc2bc82cd02fe165c4698ff8a55706840c081dea54b3b143b4525788fa10128fdc47d254944fe9b28b769f2f017c89f4901a1962a1a369c55b23f50dde069860884b73e5c7eb414984b63f44480837702921ebc38c92570432088c56e90e70ab63f5c43991fb00c222740c581850c121b4c32e5257956e29bc92b8d372422013292bcab716461ebc565887b08c63e5c74d8a88a423111c7eb4f9785c61ebc10f844d0ab6439a0a4d2570291324658e8b0d1cce20120a4c901259e0ddc12d8fd10e5e2c8c55b92b5163e2a8423982570dde2b7493a84530e4e364c7f985130a2e0524648877d100a1d8c2e28541257e2c42648c2250e3105261218ab7146227c44d48a8919222b2c613888b162217144059343064a241448388bf11422d2c0a48419251932461a68fc918fa06540508b68978f1aac32e437784b60ddc5e1844102ba24043d7877d0e5e21dc9678b2315ba2f1c7ef8c5716212f1e44e8bc724e9240612d8fd10f720ddc64889010e32089c10f90e71fae156c226490184b61ee41bb8c290e921cbc55b8a6f159649d44ed89009923096c41287b906ee1d2490848258f72407a34fc6830d0222ca12dcfd126d23244955825b077e4dd212dcadd26d2096c59187db104a2adc5938fd10e5e2a2434f937915f61464608872b0de608c47cb845d073e039c6bc469f87421a7a9bcc84b26d132469b4825b16462c7c56e8fa319214da612d8b230fb6209455b8b271fa21cbc55084731b264aac7cb822526d21c643be90a915964dde1e79374a6d32b743ed8b27163e49d46b386ef0f024da45884f97956e2c9c5918a311352459454492af1d2a1d5c865920b218a15f43be8173051e1dd43bc88bb0ac2240c7cb5375844a330c38c537381fa00f2955c25b0ea91c3638687b120bd2d9637887248d3f432c5cc877d16c9096e95587a70e9220947e8825b0e32089c10f90e70ab6158c0308ea715da29bc56e8ab712ce056c06780b101ce4dcc4258afb0a321a7a9b9c0e7154221341a6823b01fe294c9b6c3ad07213a9e06d86089b83056c32e425b904a4aac3d387490ffe3f443978b2715ba2a2455b8a6f0eae1be417c8ea710962bec28c936d1b822a2455b8347083628c44d4872b04b60dcc9578fd310d605f42be903ea6db2d945cc4ea794de2a841d28ea6a18b106c8624dc18fa6)) (q (ReplayFast.packedGroup 6 0x21cc21e844d0b1616147f2d2e30c11394e729851e96ab2d5443b4f678c0a180c7adcfe322f93ce618281fd04a93c360d886b49ddf2ce443d4dc782ba371c85a4e2f8ede07fa0a4c2b103fd016602c81490e9d322e0c3818906fd31be57c8b8915f931ae21b847f264a101a601cd4d10e52f261e2847d073d2d2604f80c496831eac9d14967845607ec9cf427f84fe1c12476c823274a2f9243cc307080d20862a988210b1920b619987f51e71208640785b48f430a84202445390ee42744398be51a9a06148bd4377802e322a151d10f08fe1302108ceef1089025600c80de80b305243978059012a3a0456e8b1f0fca08441518c1115f6114c1bb861d25b9114e8268821007e0dde30e860285470164108809502921cbc32e8659091a050c607882110f6103c1518ab725ae49d2151c65d0c12180c7c48fe30c4e49d2108c095163e1f949c88add02922c6451889f113523a0402c82570e5e190457684f1054631241358c6b172238442298c1103ce1df43c5851315f61a9c588837704222ada1bbca3113e226a41f68f89151231b433d88b311f6142405542a38e5e05249c88059012a2b7458c8aed09e22c7c51889f113523a0412b82a3156e0ddc5888c6b172238442298c4903ce1e2c289821184fe08447e188ed1eb621121bbcadd15da13c458f8a3113e226a4443912115120d1c1bb8e1108a61df428b8fcf10f10a8e397814900b2025456e8b1915da13c458f87e5146227c44d48e8107da0a8c5888c4918d62e4470881e70efa1e2c7c48a890cb231b42a0867b20a61da2286c8fb1d890a8e881805884ff0d1c1038b4118de2112055cec518a5025602c88650ffe052439787570f5200fc1518b1915ba1b9c13f8b49156e20b454487a115da30a443d8acb1ad221cc30484631f92205c443818b02862c44030850d1e76391c4b38a53015602523d0c4f117221e84380482d8f5200fc9c4904b105a4d923d0c2cf13e226a41a38207108a3bac2eb895315f61e843538ee916212d263d4803f11a64d94416887291a71ea4886427fa72201643d4827f156e197432c81430ab64e2484e8a8911122b2c45cc4631f9109fe13f912a90ff42144df42a380b21a243d490a10cba19642ad8561213a205c97093a72316259c0ad82a300c10dde4228fe50e0909fe19b87a9273a10fc7b3427d95560d1c53e419595a21a4c56a405982921cbc320805916324d84593416195ee264450c87e511a62eca02cc27d02921cbc0b089a913e228c458c8add164e1b9c135827f1622016455b837715f6146443f8cd9190a3b6c30c8b4f13e643343f88b4b15122cbc0ca920a86ef016455b827f16221cbc9c88add164e052458c86e704d628c44f889a902c217ac3ab86410c1a21fc66c8c85169e27cc45d88ab120622e4544860906ee036c971850d0ab601846eb8967054e410245cc8e3068e482c8628845015205442f4806900120a6a43fcc851171016613f8b110e5e2b7413e8b2702922c64373826b146227c44d4816119b23214807805915f6433476d8c4112ca2a243f885e31b96321c45b88b3114e22fc0f2818f12ce3fec06e8b5c80b31cbc0a48b190dce336480780592732259c86a8b4880b301643f987f5231606cc8024059a72205240b08b270e5e2c643738cd9201e09fc846896702ca41448428bc924ba156c2e89395066221fc565926700b22a225a4ce3d22c2259c6eb85631e1909fe397939115ba09f4593814916321b9c1358a31135205842f586410d720af45a48afb0a3209fc55b8cd9190a2f4460882310fa62d3c86b8c4112ca186454492af1086039c5b58e331542370c0b983a1180611741cf427fa7222b740a4816116922bec28c93490e5e09f458c86e704d628c44d48e2f17a2304480782310fa6259430c80e716d62a849c98e3d0c060e7c4b3827f16ba42145fb876f24b5435e301860901b6375c03091a3066e496a5a4d2bf181e2d2286ac98b101e058c9d3508d85622de471387750ac2016c3be912b171e1acc1008093214d403e2b18f0d0a1914f604680871432146429e4f198a3238d2717c03f181e3c346eb487fa6f221fa6e0d10f26f521fe9c690b500c2100c753927b007d05863ab827d02924e443978641135227c45188b1915ba2c9c57686e704d60584544855189e21b9c5c892b5190e429410388b3116e14247758551108a0d2c453851309b105865938aed1b822bb43738ab70e5e2b742788b910e0208043be8cbb15f605845888679179621b42ff8acb081e02cc8c041618d4e058443f4dc1964e4de41f683590e5e2b7437384f1146226a45c892b50e02080465d8afb1b822c4433c886d0d8a17fc2078177016643f41c281c507aa294a6e0c6a72255344e1b285fa91732d3c86a460f86760f3c449912f09790af62e7938484fb052458c8b2704fa0af22cfd0cb156d0af69d78b1e84fb2c9c0a48b190dce1a249c8827d0b3e2a243078ab7057a197485086590ab601840ab815b12ce4e9c31fc77d21950af60a48689057a1eb47178b110d2e2a2455b8347146227c44d48689255e19f432e90d50286300a307ca890d1244ac3d68337007e4ae49ce8f671542103c21982e3068a2b2c94991f11e322114307836f20722bec0598231201e4d122cfc27d0d1205242cf865924ca156c9c7459fa7221a2413e859f156e2c9c0a48b190e5e) (ReplayFast.packedGroup 6 0x4fc60a18d72a7df31bc5c48d3f95b646c469f53eda34a2e245738ad715362bd49f385d708e648b628c8a9b144a27944ce8f4f24594fae1858254a7d31f6c59253e78fb62c5a984c07f26112e365928b1b15be2e3457e4d0b9a162a0a9d2d3a52515044e9f48fd127ce044a9f4c11324ca4f9e8638058a79b18bc3014ef99df2299a089c059108e044a872d12f191612fa089c113068646dc089805921ca1d2c1a1872f10924f349f2c84f10aa19642d1c6db0b4616042e953d5956a2c743779266a79b4f2c8cc86ef0f0243a46b393cea333466457b883f25414f2e57c9203236746ec8d9411380b2211c089470d8a3233ea089d0e506860164424874b1c023f4442b885521423e5c3868719043e439c2b0855b2796018403e80791916033c0ad907d022602c2874d0e910d14f2e3fd917aa77f2b9457092f58d263b6a872c059108e439457e8b1b06862c9439787db1b062b7a872d0e515ce2bd42eb8ab1144a0d0c58b89e5133a016439787db15ae14647a78849153611cc1a6922d9a0e185c1c4872aa303212402c50e58686469402c88491f9b2e2437392669a5f156c32c4c9f802643922a8c5510d234f2c56b455198de4bd45c489a5145a105c587434380b21d343a3834315be211c57e851916361b9c53888491eba2a8a1a1c0590e9a38043a385510686211c3488c9f15620134916884917b9327e3a687470dce327c5558a5b1a5e2a9a64fce01009a21245ee8fcd193e297c55d8ad51cee290a7e6caf314c62afc73b8a46993f386464f8a5914ba28e41a68dfd16b5327e70c8c9f0be63f345478e7715312f7606c83d90c662f72348c0590aa2211c1a1874d0e8e1a445588a6915ea0134424883115364f54526469180b2154442383430e9a1a4452f8aa715a20134424883115224f54521504781de0eb41c946918dce01643a68691208e2aaa697c5191a5d411e28c8a5b1a5f21247ae8a8c8d23016444793bf0aa20d0c3a68747009a0f4c418865d230219646c481ab0ab61a4425f45f390860d3486e8a988aa301649e688470e8e1544558874715ce2bd42eb8ad70a321d345348849153635b452681af13b62b122a8c059277e4f3442387470e9a1cbc2a885f327ca296c5548aa7154a29d469784f1075e109482353e58e9a361491e86e713d64f7e2eb884925cb34d442249eb94c62afc4f58a7c9b0b298453d8e45157917ce02c86e7108e1d3439788490be62a345558a5b154e08ec6c245f380b21d349df93cd108e21242a8872f04f217cc5318abf2583276c54a45f38dce223428c939d27be30443e985f319e229646b68a3899e3263c64fca4113b628f22f9c3d90c6a327c22b81d90dbd15463738059108e0af43ab872f0c8217cc4c08a0915562aa48fa89c9154e14647a388df0aa229d246fc3d3225e33c22f9c6e700b2211c15e874d0e5e4f8c46f8a5f159e29e41a3841b041a33b42f9837298b3298454991c914f6316452241af911a1d3470083df03ba18d409f86e320fa06bc97248df8e9a4f949608a63148e237c53e52c18dce1d343978e1709e24b044c78c4d14ad4b0651d8c451471385e5308a7b2582385c52253e583ba18d419453e3911a38041e9912f10924f849f18a4314be2b4454893d581de4f529f1cc9f14c62a547e28a46a7c3077431a813f20fa06bc25f4c9f8dce14649f18c9f0bae4f829f1c6e719e229849f0cf5d152533c62788b9119e217ea9e3d3c706f94f7e2eb939ca7bb2aec8748bcaa7b74f6420a90dd1f1e2b829eccabd278a2afa9e6c059279a4f249eb884903254f5e55593d395522a9c9e28aae83271ffc0c9898914222b54567841715a1064e3a686e703264f3e5338af31ec62a62961c6932585064e39793d3176a321464f819326023d8c930419393e62d3c0c94c9f993e298a0c9c6e7279e1a6436292c303262a549eac23b1fb94f3e373937526fe4f3c28c851714322d329e9c845069a2a4c9308ca6a7a327ec93453cfa6ea3d743928a050fde2d329e6c0590e8e2b5c9e493cba33a48aa9e4c84700b14f1e1008b909f8b11cc7e253c58d2632ea9e1cae1159e4ebc9da53bf80b221249df53c197662c52906caef157a2aa4574920d15cd4efe02c87470e9a1cbc42393baa7372af49cd8aa8a7774eec92d51e389e2478a92dd3b725150d0e32e862f0686496c30252dfa5be2aa29ddce81277630449deca5f15b234c454853bba7661f9428c8a6b1eba2a729dcc4f124654ede3f28af6a76b3a0460853b38fca2b629d7c7e515d14e966088278a73b2af49cdca9313b629829cccb6b17a14e561d28a88a6db03bc9b6539384460ba29c8c0f3071d4e167938afaa6fb2c340e28a4e80630894018536595ea2be450787d515f14d867eb865d17370b8c0c280608323126c24e82ed03222e6a9a2c57926f94c963738a82a5bb08849a952d78de213da95cd33d14f934ee3778d3aa4f715844f152758a3a146c5b5445796a60b6422b5267a406319c54f525d866a12ea8c0d2652301496e0d09246a3472aa48e48e411525460632e92470c1145ee3ba899f0e3145866eb92d48233105485483f30efa046229ec53d1421449e07a8a26a1cb005400b8954a1af2b846c18ace8be717cc38250d583b61b82846c3db0985414e91e886a88ab158c22a505195fa4c0455f8bcb155503fe07f803ca0832d1c656500f90ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c7fb8a4c931f34d461a943514fa332c53143cd908e18a45cd8bb907860f2c1e6898f156230d653a8a5b147e261c553498f8c522ee41e1923d070e2e6c4c78ac5186a2a0c4f5c3471d79263e3148bb9078648f41e589eb0c522ee41e5855107860f345cd83a1111a044ca0d8a3b14f2263c52b4bb98c520e845dc8ab123ea2a945468cf107b20f8453a8d351f62296a678d27115552ee63148bb9158a2a6c22f834d19e20f844ed8a6899e30e8457a8b5b14992ee63148b9b17722afc20a8cf107b20f844f54cf1952a0d3455f8415148e3af47e28a7d07ae298a5dcc6e71736175c5dc83d925c92ee6a1a8d35069a0f5c5488cf114b12e6e5cd83c907a60f741ef8d3518b23e0a5cdc84715522b9c5cd8aa926362b9c55483d907c236125cdc3c307963612314c551111a044c4318629173647d44468863154e18a45558635147e3d4c4248a8c930f0ecc4c34b9b973621245dc4c3186760a2c14681f921ea08b426282e51b7d2ee60898551111a218c31a86b9177230c45734bb98226154444688630c6a012436c8629183e4eec5dc9413286e50d469a8d2f27c550de54a8fc514c51b6619d828b051a07e412a830d061620ec36c84c2a86b1b9c7934bb9809229145498ae125be0d34077839504622ee48e44b9b90922e6aa0dd23d068e506a5cdc5510226223443186350c521ae498d8b9b186330c454d8a4d28633f2c56b4b9b8aa2044c44688630c5218d45cd931aa81b117ca064b9b911a218c31a943117361972a18c6e7111a218c31a86291a6a50c45398bcd14f950c691e9431286628f475e8a8ea8670e8c1d38a40a86348f4a0dcc3d2827290c7f48a46a6372af4522931b15262b84a06c34d07562d6a7d7cfd31f5d4f0e39b8ad696ef2b9c5bb8ae8a5e74bcc58945f3a49a2bf22a8c847278617cc2a8535f9532276c53351df98ce2a622f9c84723be2c2c3738ae515e6175c56a8aaf108a21242f952698cf249a28efc84726bd2e6e06f837f0702477c5cd53d985c601829afd35f27872ae45778b1b15fa1b9c2eb8845069a3c129afd3c30c824f644fd919b0cf219fc33e8abd082a42a43ce8c32981719740a18c0a9867263450a88b311ba2af4980869308c64c049af93330a32210c6198618a7b34f0c9ec93d6981719e49308abd26360d3460553c3a85a211c9e18b0b15ca2abc5408af30dce49327f4c6e709e21ccc6c18ba90e021f4c7f453c3908e044c447942d10921964a0693c328355036a0d9413281a33b49eb5413a86229ea9e1d35f233619e4399941327860cec2ad85610ba220f43b5883aa8632bbc6768aa8a85b223c08983d3108e218c32e86590c7250b4897855b0b0a16042a98833107a0c0c3fe40df815a060c06f542f87a632dca16c37f0262491c0d584bea84f210ca13542b944e184aa14ca8b179629daa13cb6706fd4f6e9ed93dca84b506455453d9a8324f64a11cafd284346f493f541f954629c47e28a54a83b26145068416a8372c6c3738d62a7b34f747cd93d8a8332bbc5e58abca82f2a449e28a94a82b2c2c5338b0d1bf22a62665c41b1995504e0268aa8a8231cec53453cf96162b5437393cea81f46f48c9411380b2044c4768d5110b6181432e8603030600fc59c934c80cb2aac5798abf00ca291aa05c5191a214fee5418a571aea29da476c059022623b49fd888310ee21cc5e181850cb94fee089805911da405e95687470e961cbc9fd8f370fb6013452d8aa7155e405c55253fb909e46029e4d2cf23321bbc9d2518190ee30dc22648ed80b2044c9e49181110621dc43988ed05ce4fec6b484510f96197e0c281890cbe1b842b085d2a7f721dc5db8b6d0cb1460602c884723024f2402c872f27f61d3469a940304fe1a42a01caeb162e1b9ca0154078ffe43644428e4f0efa4b3c51b427f8dce1f6c86b9409281a502ca0387950f2613c42e28ba91556264450c89d904fd503653e93c514f1502ea0590d6a813502456a540b8dce501c51b94099b062bcaa03caa7249a2b42a01cf2715f14fee08980590ea222049fd81f511da21ca9fdd3c9009a4f5a9e4c11300b21cbca02918128064fec9e4927584ae0d649ba9274a807460402c811306862ad458b86e72792500aa02c88310ee21cc22685850cb149d693a91e6a6eb50141ac904b11061a4493ac7db032a2aac6c18aa6832b1f6c373853d26ea435c3928727175e501c0ca8ad1152249d4656540789e22e4499a8701059e079c1a68fc3108950161a18ab5162e1b9ca01c34324cd50064428bf4a7f7016408983430ea1250e3bf8942a48b2c2c533924515314fe64ed8a9aa45b08ec1d48c60868722048914167874a0ecc51e4113a7920164916874b1fa2044c1a1872f27f24f344248166a7f30164916874b02260d0c943811300b248b43a583430e5e4fe48c0940127fe4e6c79b92850fb64fec0f68a5b151a1c345535401a80207b493954019a6a40bc53a53ff912218d475653fd8e9607b29fdc5d714ea3d6452b8a7714f225e44e08a01247a118c8548bcb0a3235ac3cc87970d06211445b8617046a1bc41fa80a1114d4fe602693d3250948b602c884724594a5656f93e925294fd61038190a45b0d0c91693e7964a2c6c56f902b15f948b608991811a6a0d0c8d2872f27ea2b5c54d8af527ce11cc91693f7907e30429facb89153e2a1c9f9c41b0cba) (ReplayFast.packedGroup 6 0x4f0c9ea4d0f9a6a4a7424683cd110a38647af8abf14fa343c7e44f5f891a0f3444194391a6a3d7ca0c85d717424a827afd2031ebd51166208aa6a88708948e153c3a8861cc49e15443a4ea4f22a20c2270e2915465618551153109fe617827f15e9500e55a8347280550fe39c8c48891b12341e6543d9a1a09fa9fccac527f229a2a1dc88121393d364408f4ca87350e41e64f4b9e9620f2a1cc881091901960328a7ca86f2b1455f8fe915754f4e46e81509b33366457043cd908e0f326bbcb3314e931c6638873b0e6e29b2638cadb0e72297a4f5c29718a5263e0e283b118e10f361e68113131e27ac1e98d7717724f4c89786592522161438953d386fe037c32e4e7b95522b845228a93239203bc7ee4d77a4e2044c1e6898f13d60f4c73d90611aee4c0457c8e9922a71f6c4ec8a1913222aac436841d083e34144348af70efa1e5c7548715116e298c113873919a608d48a986f11386025c4534d77909235da9dfc845208332dca134d77a7a6044c1e6898f13d60f4c73d9425277e35dc08b84950fb641040898ad521de1cdc28c91ff0e5550b61129352a84b2baca0cd39d159d32062f18c80a0c3087c83050419d2a19e43498c0713e641026bbc5d71aee2abc5468a3f0d2632aa6bbd419069a28f454c92611aed50662eb884517f2015c9308a4b08e603bc30b93f38e460e529dfc057161d4e763ed8737277d39ee4c7942d13d721244f54d778d2639ea4f5c98f079a044c4f58bb91aee48be55c8afd15162a8c52a8eb7874e3fc26bbc113177234d475b939d02262ee46bb9391245e2a3451f8fcb154d4fb651d8f5314f148be0898bb9112234d48178d2f21424d245bd85d3044648bc370539d82262ee469a8e731aee3ade5708aab152a29f4523841b141535de69a929d02262ee49c885d71a6a35dc5d08a849aef044c5dc841b1aee28f405f83731d6e31326bbc5d702262ee42398d77277527ae4f59270a4e746f475149eb879a044c4f58aa9155e015c55549eba4e60f344f581130c824e742eb80571332288454c8b0f15024e96239841b286d4e7653d93f3152527ae1e681131ce627aa9c8ca7b15264b7c0488a4493d734d44f5929ca4e74c046768a7c93d7044c1e6898f111e27ac1ef8f0506760132782c6590cba4a4460e87131d8e1f2441d88c1061e1ff24f5c04d111e0cec1ee86590cba30746c48d4f098a1c4c0c287c8931f0f34089898f15722bf456689eb1e0a302ea0689db14aa29c41ec90ee93d7263c57e89eb10922b3455c8a8b08220d1c57785d713ea2a8c22f83a32722012c4228d472026227a4f5c849181622344c78a8b15de044c4f54e739ce615aa4f5cacd157210444f58a55073a3cf631a93ec931f21241e68c0b131e49cc0898f3d154a2ad454687db08d243d452d873904760ea4684cd0919a53cf608983cd1816263c93986b9273a2b2455e8985141a273455f8a8f1e7a175c1a688450de21bcc87a8a5d0e7208ec7ee872b01ea03cc28c851d144e228c5fc831912761a042e3880aa73b044c1e68c0b131e49cc87a939b273a21041a6835306aa499c4be8a05138a29643ed873921522f2c6b587970f321a0c45988a10a362a529cece19229b10548a65273822622344248fcd247a49cc998c84926622af455f8a8f14823f2c55d5331909243d46fe9339273a175ca0c8d85281a4cc413c884114b21f9439d93a4a83328f44ed8a38a73b4e74854877d182948f631a83d910c547d6212836e931f21244c78d35247a260450489c923ea2a9453a9419151948f6320923d284a2b2455e8985141a2afc5478a770bae3864a1bc86d0d061a0474990cb1166237447d8b9aa86b08046575425a47a34d4231914ca83728f44b889b913f250660088844931f302c1e68849131d504e28c873b176515ae3d387130e2a4a442b5498f822622344c78d3515c22aac54a8abf14fa48f422f8ebd0746291c31a902d27db0f84431498f9a6a4fb432e8d9f015e504c4c78aa5157a29045478a77247a282aa09c88d0c6a218c1f08e01027207648d5c7c923561c4a9f6c7a71ce634bc38987150a06277c5a153e3a8660eac51d498f9a6a263c53a8a8d216228fa4c7d23d131e4f8c5398ebd14794f8e2eb940d27772e84527498f94f62a4c52280ef131d302e6059271a8462bba7d8d0dd15bd302e9eb81131f6221241e68c0b1df243d61eb90ee9817044c1e68849186a302a7fbcbcb157d30ce5728ae1157a2b3c20a84630d264374421942513e63b3c7e98c329f9b1e9c38987152522089c10f90e6986b19e461a4fb190924f4469a8c0b24d226644f08a2115e62b0c5408a9915aa175c23183a31e9e341a74bd23d15ca2af453d942508c619fc33e8c3321520b148624e738f4e1c4c38a9291044608648734dbfa5221c4a0cdc5190bae21141b98cbb0c2e1bc437980b9033639ca6c2c8450dde4cc2678c21f16f5332e9488c7da626267c3bc4c359796015633c8055157d302e5728c0b28311546a068a4a879b211c1e68aef163615440898c35164a1cc45c64c3595fa2c6c4468fe915bd0f3642383cc931f0d3463e43cd879a263c4248ad7162e1cdc5588a9b069a4fb25dcc8910c6a3a5a5cdc34d1ae621141f98fb71362090c7ee498f879a469442483cd1f9918a65c49202879b18a41d08b9b079a0f241e983dd07be211c69a898f1562)) (q (ReplayFast.packedGroup 6 0x3d7c57a4c3180223182314c0430d1247f4021819b0d520d1c3148c31255a437c614926f1e4e2b4457c8af514062bda618c88310e621dc173840f06b235a422881891862385c2e986e50c6a4934744c347157e3af452343e390c621241f14e1795c22bac3ed8d15159d30c6441887706b221cc173845102d6103c3be83471e9a1ea46188f2715a22bd42788733246530c61a38abd15c226344ea8ae708c62124549884507462d6c476c5e10bc63132314c3470086066c35486ab06b223b44fd86291e4e2bf2314c3590d561aa447689fb186218a470b924d15ea1d2c9424e1791222ee40f683dd10c61b44024924d22a20cbc2618093051518a61a38629108930c620d835911da27ec1a380fd1e4e0d1c523884914162a5207ec891177207741ef86350e9a380483e8141027e03f445a80e30666120c80d49fb84fe2bbc57089fb262e49e43a58849186127ee57089fb15ce21243a38c3197724e424fdc333112227ec5dc81dd07be18d43a684c31c02120c83e49fb8df2012470b874d13930f746188c2a91db0d1c35c86410be6493450c899113b22afc57e8bcb08c610443408683108a17742ed85ef1fa60fcc1b988b703d2229a29dc3310a7517ce1a38abd142a263457784111796118c854857d1f5d066e021819b10821a2437388ed19d617cc4e48aab13022aa455789fb1cc117ce2f9883f0dce0d640268fc90d1248dc3a58ff300ae3a227f9c83f1d453f2634493329b6f223c1ee833b1bce1ad40d98db691db20fc34488ed1ca7511455548ed81ba1bbc37383591ca6383c02688ed0c7e2bd457b8afd0e961ebc9ba8d2f933e1dd2476c3591ca6013441f86ef0dce23b4697874b19964a82697cfc9162d23b641f8d2f0d123a2441f88ed1f61394e37786e7107e394c7a6943b1d01394e1ac8d2f009a1d347298e73164220345864e5396364f6c5854d2f95c22b9486e8ace99d74ab486f8e8091db0d649344499907633ac41a419b80860d640cd849911da2aac4c889d915c22bcc57c87db1ab217742ed92b915fa4ab486c8af5185e1df4a038beb1a42201460085931ca523b69eb924d284a126634491fd06b212641ef888f009a0cec3a68de70d6a06cc9e4449986b230a424c924d0be74cf457e449995c221249c8427f8026005c697419b80861a248fe804311da50941a3819b0d120d642f9924d15a22be450c899113b22bcc55f87370b8a1f6c13f8d59287a104480b85db1996466496887271fe64d0c81a86c9093200bca1c4ff78026005c00a89609d2f32ec56d4e7987460ec451e4d2f802a26fa626c3a3195e0dbc1038e7891db010c34491fd008623b40cd835901ba01343a685f311023d344248e19287650dc439887708222f940c286610b561ff4675883b0626126c1d18a9515223fa454d48ed83362bbc7a68ae115ce2b3ca1d93af1a81066e432835903364f4231fc86526023fda29dc74d1069066e4329051249a21941ac86411d2d010e08988ed280a4d849f18c4d16462adc32086e716321bbc4d18b27163e2bec57685d7146226a41ac9219274a2a84697863f0836045c32085d7146226a49d28aa1078a1f6c1a389f115ba1cdc28c819b0e560804118871b0512138c021853a9a5f0d6490c8d2f21424d2432e826113fe1fec8c592e102ae3dd2626c6e716321bbca238b1e80eb02fc626807506e54d8608988ed06b251249f186e70dde2c6458f93751fae35a49b0544982264f8c5938acb02261bbc58f86e7156e2bb44f88a311352512459190ad0de61bc4373944b0f3242a2a25c411068e30fc3409438a893044c58c88ed288f0d647395439916622dc45088ef01720dbc1b983af042550ae4718fb6a80b044c5768ab711da4f8c37386ef163e463ca01cb11101a2c9a9f1c11327ab2bb49e18ab6a797030433d85f8a793074426153c3a49a2bea9cec795041e2e3a32fcab706b2197a8c7cccb16312e6e2398b9aa0af3a5482b48b1811222c2898c5d9226141d621d9074986f222c7ef8c37176d41161c780f501e6463a35fc0890d7d39b673690449b071cf46c14c31912630c26e3cdc700c1004601b801098d70cbc63544d39082134a94ec05b22553d1e28e8f46835f06bc5dc4fc3804e3f0a7cec0171f3922c601188b096a30ac45a8404b86b2012a416c6f325391b5e36b882ca3db11fc8f6537f8e6a4dfa8cbc05f232d141e02f8506a4fb17ac93e52ef868e4bba896c2e7225932863158ca09347222c4d14ff9892a4f8a60dc3bd1835157e040855e8adb15b47fc4f5791163d5a812c4dd20494dd63d787148cbf190432f46bf837a1afca155335837a1b1294ec7df047e1c9a731c7df005a1c9a32fc9a913e22bb45888afb15122b2c8d085d7068e104423188451ade1bc4379928d206a3edc7b88e62891b1e9c96a43cd81364d02089c3cd2872123432f88470225480e2088ebc9a1f2b5455d8a791e76290a32fd0df1106501443b88731ad2197c59c4113a8720f3424681131996343c42490df27964f5c3ed8359032a1cdc9ce927526ea4fe437384f119a64cd20cac7db15222b5c8618d0d0329343e6878fc984fe50f4573919d1ebf32ec56b4d0fa8062a1a665c7af0e26332c38a425b8f5e096c38a448d908e21247af8113079a50e424688851106343c7e4822518e24f227e4c65925221c5a7afc3cd2872123444288831a1e) (ReplayFast.packedGroup 6 0x44c354940107a6224435586410da62bf457a915115a21ccc0b083330fea1b5c262912f057a36f2369c1130d121b4c3738f5e85ff21245738acf15c21a2417f48e58c6a41f217fca930a321ccc373898d142a319c13585e117a22dac30c406382261a248fe819505fe018c08cc8832301018e4248b9b0dde358c08988410d521aac70c899f00c628644c88abf15fa45445e590a9082a42b47e982eb0d023ebc1f940638d121bbc3548cbb15b223940318acd18162a8a031ce190d1221047e98063023123963a5827882331bcc3788985139a28345478ac9023203cc45088a720ae1a0434188b6823320fc30d87231fb9018e4208fd3107e1a243208bcb2152105485681190d021df41f983f50ff611548ee871502860bac2ad8227043e26c40308079120623ec06780970162239407381510c36018c39188b31fba25f26b1c88d0e8e48f47e6933116412e6e42481130d12267c3698abf15fa2a5485489db0efa298c3a58ea8933f4c6c9cd83d90e9643ba17fc19502261a2417f899f0686220c439904b0efa3a0496788490da6276455f8af515f22bdc54a87311aea0d345d0935d171e364c1908fc2933f044c35486ab133e2afc57e8af522a242a4637877d0f0e223457b87f50a7621249608a62933f0bfc32085d7133e21043738ac5163628944ce8415179642a423186810d063f4c45988dd11f62e6c74649a3a5fa2b124cfc2ff02261a2442486d28c7f1d3453845f399762a4217fcae115ce0bfc1a18aeb1b02348217fc1130d561aa413f8abd15de483498b90a9111a1fd43be853b10924e6a02ac05525310a26112906103270a3414482ff04a9015602a8043032633ac08986890be63fcc57e45f3808601540c985f30226383c67580dd0dde20fc31f89a326022bdc434877d05f647748bd8b2d0eea156c4cf892a934750940898689134630d665d8ad49347044c70780dd0d123104950805721d23f443be917a8c7f044c3448e728be7010c02a8193032a17cc37786e719d620fc31f874713464c045fc49a38e8e3f3495045f38dce48042f98ae68327044c344819523fa2124a0092710226064c707940101ba268c50c899113b22b8457c9301152a31bc4368869069a2bd420e841f0efa1e5c3c088b315ee2114775917b03ca00fc8a949a38226064c34494250da7175c620865f98ce2a420c9d3d71092044c36986b50b66169432f888f01ba50042498c3313462bcc57e8af50326421c41949a3a802268c6b14c338e8e223c1e988330f7643943e449a38da6044c35a85b30b4a223c1e989a30e8e218c6f3883306721eec8b986389347197c2eb89a30e9a4f3c63394169347197c36981130d6a16ac44783d31b6e218c31c93cf0cf250bc33046d38cbe223ca0083d3022606cc0d38849097e103c3698afd260221b2369cd630bae3e3c8ef465fa802044c32f86b51092044c344933302264b7c549834d15c21b4c5738747091a36dc57491c917c618441ca46d395de4b7c549834d15c2064c6db8a6123921cd41ca86110e51197e5728ae1111e0f4c0d981a71092130c19d8a61159e1cec961419582261a2453e8a7b0bae3a7202ac195107e044c34480551ca517ce3a38fcc80ab065437786e7108220fc02180550cbe17cc31f901704b621246198d848c7f2bd458590dd15ad17ce0898e0f107e1a242f9863f10921b4c5618acd21ba4f72369c6ef108238643698b0d02322c4a369cf9b1fe5197e53d865f264a2a1480b8cca80ab1b4c1a185f30c7e212402a463f8c7e2bf202ac6e713461d1c61a8ac300aa2b3261ac6e713461d1c3778841107e36fc754935f1c321d1c61a89ad146a27d45518a711e8e0ea46834dbf8efa1e9c8548b2093472c6c5628f9b16151b4e53d865f1e9a4c920cac19502261a248fe419590920652314ca8121ba29e20cac0430c52268c369819514fa2afc57c8a9513b6298c6198c2f24e906560ca8ef9032a18a42eb89fba1ba09e20cac0430c52268c4fd86d3032a30ce1eb811301ba405c112906104aa0a14811837c832b010c31489a313f61b4c93392750e6e06524fdc5d725c9268e4d1834327be29f24d1c8490da7508c31f8f27069a2a3c9308bca8cbf2a045458679285118a60218a7b0be60d0ca1245f38c8230cc57740438c82010c344819b15da2bec4d48a31156e175c2f986ab0d52462c02c862927861b9c3778b19163e268c593865f16464e940f68aa113fe039c30a465f91260ccc3d387f5106918a60cd8059156e2bb457d85d71ab21b9c37786f10de62c7c8c78acb08c610441a389f1146226a459390a9179615f43418fd3287117ce0cd8ab715da010c31486e70dde2c6458f85f328061ebc61482fb0da64772314c19b27a917ce32f819b80861a240cd862923fa1aa435586890be633ac1ac86e70dde27ec70b8e732502106c0f6874b10922ee488b886b0efa36fc8ee4e738dce20fc8cc8af49c2f0d6407e8e1710921d1c73991168be71aa434483590be6220c43b8873081e0b9c6b4845103124364441883f0dce1bbc82885d30dca18d474491e90f5e3f228f4c6e7107e46666208ad6a1b33d3484e8e80a0a348043d78ae69f5f22ec48189b08be7190434486b90be620fc35483590dce1bbc7d781ed1c2e1d2c940835920a61df4389929123ba47a27e4cc4115b13ebe70b87471ce62bdc65d8ad89c2f))) (q (q (ReplayFast.packedGroup 6 0xc2c1868bf692cf01548e1843908762d4c707912a8437015412e887f16e23e6c1588217043621244b390b50efa16145bc8e0f0cb6058c8018d91081e21ac9284f9b8562006421e906d239a102c0ae8b3925da4af44b34b7180aa09744248f411f5e2dc41be838307b2037c2058407055e42ec2484b71a0c610e42ad8f9b261605945b8866305f647727d7c0551f5e08ac83b82e505c64af42024faf80aa08847cd930b02ca2dc489582fb0d6a47746ed855b20c52dc65b887d09f37158c7cd87d10b1642846588fa78b5e1ad27cdc56319e93d0621e904b1e823df6429837c9e833d0411582e5257a44a27a0c2211f121ed46e34d11964a46d456f499f843e052243fc05504ba318c4cf8d110e8e2124705887f003a087c5be805d0876057485a84070556124403f8567241d21fe705887f1bb9382e02d822716f93776831806102ba4b2a43fc7bb0e2621fc3dd8ddc90ff160c27e887e9bbb175c389858309fa42144d793a117f134464cf805504ba318c4248e751a222af45758ae914c22bbc3c08739246134467a08e751a222b0c54c84691bfa382a688cf411bba34427a0c3d9236e49bc9678f41161e2c3456a8f5f8dde34527a0c5d71e8219e458e86ef277d3d0634986791a0a37c24cfc05504ba21244cf874718621e9c7ed8715043e3d049c69063248212446ed8b5d00ed3d062ad84fd210a26fc4da93c512c1267e12e80551cea21246888ef1271a117477b899f0742382c6ee8abd15d629847018a449c1747fc7058a4a933f418c9c6906506fe089c06f90b500c20abc0678491133e198277bc3d91b093bc63d88e998ab633d273ac74b21e937762eb8693195632ec5214d85a0c641941bf822701aa0182688ca931532175c349933698db1ec485a4c6393aa212421e8f8917861f0c3e2815d216a2f5476182ab16be12424eac7af1f1114f638c803f0e29097629e8a7d157e097457e9301187d097629e825d15c229f455f89d91432264402a83ed13aa318c2348345074631b457b86ef1e5a00ac78d90392026090c12088a711fe22dc14c8f1298db1ebc7eb84551f4e442a631c53d1d312cee39b90148d230d24732453d84ba015429e86910fa61f6c77b87e5161e2c343d3848d0e2a3f6c3b9877506ee0b5c0b1899f231240146ed81b123ad1a4602a825d0a7a27543488b3b159a1be47a0805696771a4412e853d167619e42eb900d1eb231163a38bf89677015412e853d13aa1f4c9f4874724a6377461887a7167527563e98f4d259e1ebc3b9877525220aa41588b568e433bb415a431b88ca0c6c250453d8d2214f456185d725d118a66208aba8a7b1a442eb862913aa14f439b8ad50d22275429e87371f36175c1a283a30d26318439086128a7b1a4429e8a2113322d942eb8ad51e9e3c9c7a84b658a362d9229ec691278a21243488a910bae2f3c1a28d930a7a1a4c2348e5298631d1c18a49d58d22175c314825d0d22175c4ea899914422c3c7a68b131ea228061a283a3186233324eac5d713aa3d348d949d58bae4034a07469184ba506434846d394c20ebc54991c918c51a4653d8abd15d63d3457784250e8e1a449d787a70e2a08044ea469195ca1b4c53086910e762b3a369caeb1e9a2bbc61f867d1b962ccc37c86910da6109416789d5995e3df2369c2570d26275450a898d169622ec459894f12b21d143cf851918822f8c64082411ef91a463498edb159d0976369825d14fa29ec5408a83150e175c34986130a3614744bc8a011ade2fac5b58e7484bb09743484793917622cc4ac88a10f460d2c5d0425d8f262afc3698ac91ebe2b0c34985d70c26146c28e825c974719ec0e086c484bb28344c28d6f17d62dac12e47939ebe1b4c6c28ba3132228644ec8af315f21b9c39887db1f5e28dc3be87930f2a311427885c50e621b9c5c88d110a7e081c2898c6d0cf63bc443d88b3115e103c45090f1008d3ebe5d18ad09f4f156c9d1908513853a5e2078c749a4306f43644ba39d2e2e8c39887db28112e8e7af8e970e621b9c2eb8baf0a7a2e8ca058d6f1a422fac28d8b6b1f3721245484e978da63d7c8dd8e969ebf1b4c5738aeb0e621f6c86b4f27868a11a41d190449d130c6c4034d858da636146dfca831f4e2a2a6c2c6d325e6361457e8aef159a26b44fa8a351b7e2c6a70bc563253536fe59285d7237a40d4309851b0e621b9c5ff8845273a392c82a4d85a5e64c5c33c8d85187e2b126c2cb891b0a31ba6b1c3451faa21142f085e3144e229c39287dd11851b4e02a86d31817220482648ed961a1f946a08ad48da71ffc74488490da62c6c3738c0a8da7385c3ff86d31ac6175c6df46d395ce1b9c4248abd084a2b944ea898d15261b4c1a28469199a2e1433f88ec9d1328044bc8a7d14f62a0454184171515394e1d18fd520720e3c98f86129c2f4c0461f8abe9b7f1b9c6c28ccd1ea13616806941c8d7f1afc3624d818ac24c348b04d63958a466c61f4c3395c22b9c9d78acf0e664ed2605cafd15de2a8c5cdc3451e4d2736632801304fe005c00a837722a2255448f8941082d267e2b182b100ed1b4e55e8c3f15dd1b4608986ab0d5221241e988910e8e218c7e686d10d9a1b4c19984c3061e20ea369c7fd092630ca0b0c11310921a240b094010da61b5e6378af48da70bfc98b85d71ce6319a17fd2ff15450586089884905fe) (ReplayFast.packedGroup 6 0x3ec4bb80548467015c07d90df25e64c5c43f884925fe08cc58b8a2d134a105a119c6930cf22e244ce89e504662a0a43fc05728424c5a02bc0fb00aa4ab402b8da30862087c11389f50e8e212444791ed10fe4b2c6ee81650f7630e4389883309fa01ec3fe487f844e087c2468c310f4e138c43f8b3d168e25a44df8e1f04fd2d1e4da8e1f06ed2cf64d78e1f18c927d607d805707a60154218837f1b46089c95689f524de03ec956805500ae35846d1822707a610c41bf89f5167a02cc6498b0f161a299c42490eb287d2cf6a108aee93eb02cc2188ef126f61fe4240847f043631941bb8c9304fd086e2b0866080af03ec10d8849255a23644ea805714f62ba45308a9323920d141d28ba11bde2f8a02bc8490bae015c5408b0d269e2a6202bd4210e8e015a4eac0fb111e1d1c19d83dd1b6e3c1246cc747091a1e9c2b5888f0e8e0cec258cec71079086e10d80fb00aa12c408f8aeb15d2298439c8c4910924722258c0fb255a086c2588a81161a3d442eb934e8963175c37c8693179e3cc46208adf0cf24a7c9538c9506c6398210dc05501f6212410d898d142a047c53d8aeb14c22a4c8e487db074a1ce41a2838d08f611e46258235263a1caa119c3451cc1086e02a80fb1de2443c9bd805501f611fc240845d0466175c424821b150226644f08a211532299c1bb8345074a163c683421b81f6125410d86930cf2175c86e8bcf192a35bc63c8a7915b6030405f8799168d0f0e0ae8f748467086c11980fb00aa30d43448ef1221e4dec240847f09620dda119c74b00ad086e2eb80fb255a49ca07dc0fb15c2086c57b83c315fa08cc57a825d8f0e2cf2119c0fb15c20f0c57e930104362bdc3778abf15e6276450c899104ba212454a802b18f221b4856878d0f1e103c45b88b32886298c11d823317c6229c77584c90be90f0e07d821b15ee1bbc02a825d068610f46318af915ea30bc3bf83c3244e34048e143c38efe10f437783c31a020df210dc0fb157e2b844ec8a191322097402a821b26022bf44ea8af518de1b9c5a08849152a23645318735139e0ea411d92b518c242b442189f5116d236654a8af515c21d5c4ec8a1913220fb41eb937911b22cf66af8ad093eb21144fa85f491b31b9c3cd879d005621b4856840f116e22cc803837d11f602cc10088d90bfa21144fac4eb1679236646c84691086176c4538241072a31840fb83ab053a01a407c49d581f6015412e8abf109239d454a8a63075211a41ab8747091a30c43d38b411f5e382c38a89cda2a221fc70f89c290ff13f4920938c86af08ec57c87db0e7233e41c6421b868627547a089d506863e6a07dc25d10fe03ec10d8343139a0d5c5738ae915de298439a91d3078602121abc9cd10fe097410d83430ffe03ec02a83ed0c820d5c5bb941513ea0f645b8867910d21e1c4d08a29082d2dde9298fcc96e32a6c8ce8f0114990d5e12e821b068603ec4e6887f00aa0fb41e18d11070e19041ab8b0d1626299c39a8084939b21fc12e821b068603ec74089cd131a28545728abd15ce4ebc5748aef0f0e351433e867f1a8221ac4d58b77081e22dc8e189230402132c38349cd84ba086c1a180fb1efa175c1eb887f0ffe3a0402a83ed0c8227d44cc89e114422b0c5858b0d15322c4c3f2878717420d441a7886910d642b44d587630d02103c45b8541210a473445384c7139927d62eb8e811a2238245b885d7135a46f44fa8b211546494c7a38ba11c96184c3b1851b0a9a2cf44994e099a22175c7408e0916e2175c56689ad237a28d44fa8b2117421e2c3c48613206a146c59e88b69efb097443f80fb04360d0c1eb8d1111da190402a83ed04ba21fc07d821b06860f5c1c383579c12175c740835916e2175c4d691bd13ea2c849298ba11ade184c3b280a30a3607cc1ab4e099a22382458687871625382668885d71d020d645b885d7159a26b48de8a351642494c7a38ba10f161e246b78613206a028c28d88b7116622f428481f318a534462eb8e8116162c6c5b8c679277d0aee1a888a6843703ec43f825d04364bcc98b8d1124464b3c63c8acd16360aec592421b90fe086c12e8055087a47344248e090d2603ec90e8b7900323a047c4877d1ae24bb41008b70843703ec43f825d0436488c97993171a22212463c92509a234c5c7408d1107ae175c9df940e9a234c5c97986791a212dc62eb86130e061cc48d8421b80aa097421e80fb0436059484b92cb1d860b5c7be88748437015412e843d01f621fc10d8b7102ba4bb411582e51f1138269228b0e96f32c5c5348739243d2dc6965840b00be016c83b91ca8437015421e91c3044237749658f890b1616140b186591f4e382207dc05504ba086c07d8b4185623ebc8c387f3002a058c2058b4120c503ee12e821b10fe01544248faf1f922de40b28ffb12ce03ec7ea8b7116c13f56832855b21093f3658d8a7121862a8a7e4c05504ba086c7d7884907ae4de45bc8ffb1c3e470c83287ab0ab6475270fc16501f6387c1bd8ddb2255387e0b280b11c3e2d7207dc0cb01f602c25bcc05504ba086c7d78849068621fc3ff8b7913993ebe3fa82af230d2de62b1825d0436015465880170922458402e938c939b01e403d807713992dc60b2906306f2156c0588e1f0cc5259e83b822b05c6425a10dc87f00aa09745b882b1043607fc4b3884904a6)) (q (ReplayFast.packedGroup 6 0xdfc03081870989015e0bc83c31de2443c02a86ab0d52015c6e092910cae11fc205801505522d5a3fbc89107be4f8222dc40f10f109ee1548f750ef105e602a83c30d52149c355868907da19040bc88491a163a04967827b1f3a4c5c91182ff236e1b5c175882f18c621a42eb840f0d02211443c834f195637c4912815d02ca195c4af87630eca109c97683d905320804481893508b64c2c10b8c71010a2de222dce81098e13842a684e30b2e1c1c46c427b87861a2468587f7109205e402a86a90a4e1aac441887710e6110421e910b0b0a421470280e31aea18d472e866107fe100413d845b243909ee1f08863027a0a0413d8c470075116e3fb8d11002a36a4638845a9b530f8491c8863050204f26bad1c724de445c9258a0315a22a447808a429a1721240bc805507861aac354868919c63e7498b82ff055e4f9c36b8d0b0bae32ac4af83d91aea418c85a906505ca41626bac05f0ab64e7c3bd877d200636a46314d0b85fe4c5c36b85d71a160d14739884499c7220c07d417987861a2402a86f90b46212467191b7259e05e473a8c7120d248949458df10f0232a45308cbb14bd05e68db91b9105e4acc2be8e2110ce0d146ba84691fb240e41d18caf03ce12749c58ba72132084c0bc915699c7212402a85a307861aac3448ef100ae4a4432b8ce30922486c43c877d081e318e4359282923f463492545a39106441a1e1c05518c6168c98b93e70786247c42482ff27fe1b5c4af92cf27de50c22d1c055123e22442d14db780920a322d1c65d0cb205749488d8110aa168a6c0ccd50e2616140304b51a3ca2a724e1cb5113853386022812296a34b3c63891f314162b849008c11159d282e1a28ba115ee2b647e58a4e93872a5454f894195223e8c54e43c380aa318c1e1865d02c625024ddc3451415257e5288b8914990f0e02a891f11223bc48508503078615842e986e10db6076c42a8cd500c10f0e8508b5d242a0f0c32d491f80aa318c802891f27ce25049118e81259e19642a08763163a2e2458a494196ba19649a4912b1b0200545a8905d05c64d8a48fcb5d00aa318c8028849123e19644a0895f003a087c9f28b7a92bf4a448db91b9249e1df495988670e3235d41008caf23e5250602a8c631092401448f8d1119c24dac9f28cd4923f247c248921b12571ecc895491f9de22d749bd938d2142247c4c5815d1eea4b14495491f92be26fc4d789b712c2007c48f89c31376250439b87db0a32175c66680110e553606850930a9aeb2b246c58ac69a23258c4b0801f1f46270a671c98b271a3bb42068b578ede2d5a66ac71705ca1c4a63dc163178d31be637816316ba262c03b4c6f80fa01fc70b4c63910621dc4398deb0882442c2c48b6d0dc21b6c7c0863503bd3156a0f8ab8987302fc1b940e582ca004c05888790316039261ac96112a2258c4ea89b693d326844f48a2916992ebe698896284970cc4125828a96ef08ec52e4b719df22aba43cc87908152d565458acd14e228bc5514b47907a20cc181833c94672b5c9d98a5f21862a424fac73b1891275639d8d30939b2bbc52a8a8b163629c44c38ade937b2bbc58d8adf09e247024dac7871509259e55e8a9308d2259a4b7c22d0325259e5228aef14f610945c248ed868a25ba458c7311f162ebc78786e70b8a2cec66884f117224d0c29f86c905de19ec12c88b11149237e6398a3a85131d2c1eb82888683023c1a04055908e015246ccb1715ae1cdc9e0445b96f2116c119887f16f24b3c22d88d92186338a46ccb79259e116c74088d9005611a49c590690efe4fec6ba87031c220d1478d89bd146523668618a6a90ff0e8c1d48a5688b729cc9a88a9c86af0e8c62a425d94e6335451e423394ba34c4563421585ce116a07dcb5510e5015e67a83c30cc1015602b8ae101f6015410a8af5046630a457e835714fa09746d18b4113ea259c4e1907704561eb45a1435780ae03ec1198c2915fa085457a8ae106ae097612e8af686af015c07d8233042a2bd43738ae100aa212454a834513ea298c1068735074a0842119c057042a2bd457980fb15f231bca038ad0842b015c07d8055042a368c218821f044e08cc3a38849111e47b41ab92cb1bba05943dd89c3091b13f43894357844e087c2468c310f4e2732119c05701f6015410a92ad15fa4aa46b08a6310923bc454a938d1dee117452383ad06ad085602b80fb255a2b849808055042a212446c89d514c6496c39d8ad0842b4ab457e8af9042a341457b4215a55a2bf47788af31b82120423f91510ac231e43be82fb2575015e43f80fb00aa10c46d18057042a047c5738a6120ee1b9c202847d136a2a4a10ac057168e2c2c37388ed00ae2c2c02a85d701f621fc6d18233168208541158c1f15aa017c46f4b4790fe03ec1e9805508620dfc059823300ae30a46498b1b15be2cf63738733278d27d6447833b0e9a36dc6c0912b00be1eb4745487f9092015c07d805510fe047c5738a6115261b9c4dacf63159d21fe42480570bae21fc5408b0b20762a6210ac74d1b6e2d7485089b522560ac410a87ad232d21fe119884900ae03ec614942110fe1a4c65d87ff1422262420b487f8cf226744f28a8318f62a6a119c05701f608cca00931725e60f4c02a843106fe02cc64980fb0466500443f423380ae08cc4fa922325e64c5c63c887e93eb) (ReplayFast.packedGroup 6 0x440c12e82150a6a121c180830b060e26f4071872f045e1b4c3ba850b8a0e28ca117c72f0102149c3be886b081e48fc84b822f1466478c619422f857a142c11740e380aa440c4de8e01111a20ec41a86d50d9a1df41f180e31afe425a29ac2150512091c700805700aa440c12e888d0be61b542e786cd0a6a02041f1884913ce038c00d91ce81c7381409c8d9f01c6062c43c49e7855e2fda2f9c289048e015c02a910304ba22342f985358e5e14d44e1c2af05561dd22f9c83b10660bf41558f6b0be50aae6eb815d08190856144824700ae0154881825d111a085439782ab090e26f44e1923b1046282c040852700fa4bac4f38b5d00f11b4e55e86d314f5270e243915b0a76282a155c2150e5e0a240408527048e015c02a910304ba2d744b0923b055614d64248a0b1379141e8f191e6842b0a24123805700aa440c12e888d109226f44b085b7042a0c0441a85070a7628cc6198e8112ce307c4e1422f80fa02044f387ad00f208bc853421580aa25842e78849220622345bc865d02ba01841968835062208546ce8250855738f44f380788513015402b8289109214d4155872f12c2173c2e68c7b0922004c00b801522a23fdc9c691e512c52dce17291ca85130154424828918f612424b3caf517362a0a144c05500ae097429a82ab0e5e0a244b34b5785aa1012505ca331866487c4e1c4f123d5259e02a89670b6e173464f91511fee09fc2788ba892cf015429a8961911a247e62386350db523666e78b73003a00543d0c041235114ee94e8dd68513015c02a91030a6a21245ae82ab02c60a2402a863503a60ca229ac6890d521aac1e142ab848e097402b8055111a14ec42488d916ba1e8415587d308b6247c29a493592ba3eb464f8ff704fe261c7dd453b848e015c02a825d111a18d4424853b11b34014248453b8a761e86631833c8a772d7415587d308b614d42e686da8a6b3eb49738c9e88b701fc63787fc8557456441a85cd0cba058c0ae8fad002e005464f90431bae1cd45d7424780ae0154446874d1e7a012412386890d521aac1e1833105560f5c431828b0d9a0c3441d42ab80ae0154881888d10921d3479e82470d121aa435583c30662012412e853508ba400c29d883b0efa16dc1558abd15de2ccc53d42ab8a0e49ac22d85d705561e8455d8fe915891e862eb8f01283628ea29ad103111a14d2116c2e5045914d6198874d11b214ec6de87a11dfe10341578f6a848f015402b888d0e9a3cf40248535066224d41eb828b051a091c1108b5d16ad24d602b8535066201f402a888d0e9a3cf4024884904ba440c49a9003230a14ec6de828705ca44ac3e7493580ae14d402a888d0e9a3cf4024910306621d3446c853b1b7a19743d0c15d00c208543d048d980fa02041848c5f081a1014143815d258914d602a8057111a1d3479e825d0a6a0f5c8028b5d1aca088410b936b12aa26fc4b08a0b167914d602a8057111a1d3479e88490a6a236448fc5cd188d17ce10a84048a6b31ec02a4507952a2a4c5488a9b0a3213c4399853488b72afc53e88ed148d0aae1a293ec851304440da81cf1dfd097602a8057111a1d1c42489350d521aac12e82ab13860a2422d900306020c1c5f988350f7a42d222dc45b02ba037c3e4850700c2173c5fd8bf288b7101c206906305fa2fca144c6ab0e8e22341f186cd0512400c180883a8557097402a89350d561aa4344884900ae1d1c446923d0ad60f0c144900306022fcc41a87c902ba19849488567003a3b22144d103051205745be92c514350a2620682ab0cc24a44764425d80aa24d435586a91092015c3a3888d1e7a012414488d906622fcc48f815d08b6015c02a9103109224d435586a9111a1d1c79e80490512236468583310d1217cc8c2828b04ba0a1a2f9c05700aa440c42489350d1222343a38f3d00920a2435586a911b2342c1988bf3123e0574330840d25220c1438b828b04bb08041d0825d1082210c2f98a93199a29ea2f9c5f3068a28ec7808a7c8be717cc54a425d92ce09746888a7d187a291a688c5d71e024eea685c7a71fb5318e16a91ee988f1b84955865c926b24d402b4b7996ba0aac1508b57a6d601e2505d0630876173c77a49c3a2a23fdc13f90431f96257249ac7470cba05748d5491f86621d1c3e480610a76088c62f828691b314948a8904312ba1d468588fba878709fc8a88cbb1fed05e657e8adf1642504c538405780aa015c0cd8063032a21240bc816128022ac455a8b89157105e602a819b00c606541e9889102261aac354868911ca0124038828918e239ec0bc92cf2516175c6f89337195634c451c417982f20f0c3a88301243613140ed8f748ea312fc25e81db06060bf47ba87748787124c3fd8df5097905e689784430ab61ec4873405780aa0f0c35486ab02f2212444886891bd6015c7ce931705fe11fc9f386d70bae1d44655895e8ea322445dc83df03ba18d483e87510502130a02bc05502f222446f583c30d5621243448057123e47b423f88e524de4b3c44891b711b224d463891f32516175c5059336926b0f7497d491f8d561aa492c8013002a45447fb801f1f46258a472cbb907be077431a907d0e96380246cc40f11b2047c3a58bb9123d2366700882f24de270c93e886a905f0f7c0ee88e480af01540bc88911de2443c02b8da307a635848f682272286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2afa77ac66f17f13bc6566866f15793ab6040833c8fbb08ec28b87dd0e5532667768c99080d3a2e1b7842508362a9273dd10b080d39ce54c8a73147a2a3c79d8a8c9cbb2a045618a991c4311a41ab4e1fa6060182285c6330a15385e11d8c4a9c2b089c0304e0b8e26216c43e4e0984020dd2702c5130a2e2cc26facb8f100e30041638259264537ce5738b010cca2c2a6f8ccb316122c4c3328aee9bdf0d145c34deb9f821bd43cf4dc197fe0d247b0879e9b53103c4c14d8795562a3453a8db3147d35e65c48b049aeb2c8c2f88b1e9a9335946a485f89acb17642eb8af09a9332cc3328b089a2344bc8b680608037006c08a4ca5994a081c5f486e91a8a31a49a28361085a211445b8ebf1c65342e2d385b30dc52cfe04e817b167d33861e98e369993036c1ec863321f2050263dc4b101020c0c7638832896337942584c6f910621ca233c73708cd318e1bf906501b60b940304c59884a3322623c18b178530f639b8adc986728cc5764c238756294a60fc7ad1be620d25fdc78d0f1e22da4b1c017002600544b14bf78f2e40020e4c1c9094102ae47f893301552ebe0e8908c8aa31544579469f9d2a1a7c82b4ba98fbe2d6a5cdc1f904a92dfe0a883f896f30b5c15a4b73844a0f541be4b5b8486071a519cadd09e22c6248ecb7d0446018234ac6951239286e01a8d488f4312f4261910f225e0b9c0c484588a2b171428a8c890f421b2236ac8770daa21ca505cae515aa273665d8af29393130409784bc93874cfc32e49bd84460a124b3c21f0e3125862658b7f0ad915ce2bc85730d85257e0cd912a926b2a9c5588d411555247e1138f1091cb2eac32e48d999022112411c84307e9208660785050eee161c17e88368a2318c475644678a3203bc6b685111af220fc42185e30fba1ca45ad846716d11fde02482868faf087438a47cf9786018443d82e30e291e860de8f2e8e432bdc56c8f6314d51b6625f92d909851b566b88c228da73c5c43b46d1964a29c46548acc8d9b4bdc557432b88660cac25d45f3963e2c643c38b268ad7070c24e4507964a141c56441e3a0fa078c0c386048a771b9c7ae45358dce3d8a285c0cd0c0d141e5288a9f161e346c55a44a9981e1dea006c00d0c05116e8078877001a40cc30442ab8166048a144cf630a3220fc6b6427f96f63b24114805f0a05018e0318abc848f2db4842422fa0ee102a10acacd08d22a8a0d7c7210819066e15487ad0ee906563eb8a0e82f3443c25f4161911a1d3479e4113a5fa48fa088c847008103f64af8a5481cb1bbc3b240e3959a2a8c5458a7110fe015a031cabf24be2a3a02bc34516b1010602a80570082066c0898063032a1a24368816123f9010602a8057111a038c0208da308620f4c1bf80e508fa03f4088804901be102c83b874d02f104465dc87f70e9a380207ec88d07a6039423e84810862368c472821f044e037c9658661252230c2072c431166e12fc0ee80de8083038c02b805522062234072845d090211f423f80fd021a38044de81af126a0854123822f0fe614ec0208110845f0af41448e7d0fca2bdc54e8091149d03f602a888d0e8e2394024817901fa1aa4117811081fb03f413f41118b9a1aa441d84af0dc103f64ae91511fee3eec8218fad01de02fc1d38ce081cb015c02a910301c60444040807d01fa039408689cd1092091c15587d30fea0a2415ecc1f28222b5a155c05701c604440728055021a020403e80fd2206212412389cd13860aaa144d3bd1d02478c6088af481cb0ccc02a888d0e8e03945f983091bbd091e5498a7b068a0a22088c05700aa440c08880e3048e04344248e01035e085422d89350fe626f43e98e8104ba307c86b82ab9d02097460f850a84bb2bd456b8a9b1ec629a2123c05510921d1c5dc804902f215ac3fe86a9045f16b432c411180ae015488180e301ca0434700822f109209740d7821516ba04446c3893500823dac46c82471bbd0a2662c8ae0848f017c12340418b9a2234254803f26d61b8402081db104201820d7c1af0d5620ba12ec2bd1b8108be02a80e5021a440c4468bb9109208545ae822f0222361c49a85cd107620cc19c87cf048f4dac2a987a0845f085463789350b9a14ec41942158d521aac49a410d911a1d344e48f3d0091039602a888d10921d1c5dc804902f203942e7910f021a286c74f410d8b9e443c3e4882b03b6057480d818c81cb20cc3dd87c9221e076c0ae818d0dc21b9425f8bc701c2043435480e482f322341ee86d91855038e02b80552206223412e82470512038c42482150fea0c24187840520c6173c48f868902f21cbc1554179911a48f40bc421580aa015c446825d048e038c4248289220608541808307045e1cbc7d785070b9e208c83190b5258e0804740921f14662e44619450780ae0154881828901c60974123888d109208541838301045e3ebc397915b0efa487c51993b9186508be6de883520c642d484b805b16e5085602a822f20c6173c4b08689042a1cbc4e182aba506487c5198c3309e2489c70a8df0842b015411790630b9e223491e8214845f101c202815d02ca41dc976421580aa223441d883305fa0aac0bcc179146630cc10a8c1f2821085690f84f11c2a484a071c289048e015c02a910304ba038c3fa8e81109226f45198c330a0e307c4b38a9a81c70a24123805700aa) (q (ReplayFast.packedGroup 6 0x23e04084908107023c440888302d210f47c4877d01060d04292837d06fe02cc42481110402211c1c58af917b62bd21c5ce431af62dbc1c58ae3152636644bf438b87162a5c3e2c66519290e2e78f8a4d149229445f586e71d060e2c4bf452590a6023a1a0c3411f121f143d7843d0106023c0b480df25960074038821f10ba2dea1a0c43d2166023a041cf89011e10f40418bc30f86036c6318ec110be0c16388860a81070d047c485250106023c7c48881060a1f2c3a8c58b0c050c161bb8b388107023c4408885010605a421e885f10b60df4631804903f641dc3da82b5060a0a2a292c08f06823e2421e852518c6162c384c8510c0515ce68687268a4b102c42f83c98c0618142c587f886833e24047843d00be214c6314169887a21dc21e83d906fe03547b6811101960d041be81fb05ae2214424816900fa0ad459c8f8882d305a443c8491080d0d0621e834086ef036c3024341a22241b208cd07706f9023e21e887680771e34434401f8ae617d200bc7af0e1100568c58013802e0054009811912aa1d441bb8525135e220c45a8fbb1092410c1e4808f003e00ec4b187db218625441eb83411fee253460c89be82331d441bb8015002e004c29289af116a04647dd452587921494424904308d200540098017011e007c43289451f5a26de1d487db0c5b1ce4316495d9082334a4a2c8b51f760f240478017002a004c01d83d706821d2c98548b5908e45441e485250ea20ddc00b8015002600ec45a8945110631944db884920860d1480b8c51016625741f08635027926de3a88377128a220c63283c90a4a005400980171f5a3f644db4945802a004c00b8945136f21244db4945879214944a28fad075e0d141e4852508d22d647d6494586b21d441bb884722a200540098017011e00ec45a88492086258c5dd895d07c23cf47fb92070e9611847ce800d12892eee1e4852508d2211c0489150943f1ebc63743c992c61d441bb8891108e454450f8bb910c625741ee83c91f5a410c1448ff6943f211c3a88377112200540098017007621244178ff7137f1d441bb884722a200540098017011e2534230894508b64004985494d908e454400a8013002e26fc08885d71299258e4239151002a005c009875106ee18bc4df85d71fee04444a6cf9f1cd11d467fb884722a200540098017011e403c00f462d847634221e1c3a903c708ec85f8cd2811f3fdc0478849002e0054009803b0786211c316895d0c661d444a8816103c51d4642391510a322124821808f0a4a3d7411d83a9217d18b642391511092410c31682891f5918b63a683c3011e149442490431f160ddc446862f10c60f5c3a841e387c2078a1e1c015002e004c4df862d022239a41e189551092410c3a68fad011e14944b189af110241344ed894c92c71764841462d802a005c00989bf0786255427889631102223463293a1143e18b24b1c017002a004c1e18955137e3fa44b1462d822225121e1c74707863eec87a862d1862212400b8015002630d2316c015002e004c4df81111cd2023c1e18fbb0e8e43d43168c650cde176465f462d8e8e22043dc87130a06161c02f8b468787005400b8013022239a44df83c30cde3d344d743c3802a005c00989bf022239a42ec8747078626bc3dc85f509c61c4a1e1c0171092410c3a3808f0a4a1094a1a8b7a811f023c00b8015002600ec29d8fad1092410c1e187471fee25543168963908e4542316c72f04762f4a1e1c08f002e0054009803b0a760f0c7dd83d3111e2124431884722a23fdc316833912c604443178e370d6a018432c855b1869258e7fb84611cd118b60478017002a004c01d853b108e45444478fad1092410c39d851904762f44698872b193e258c3e987a7106914ee3a68bba878714ec0888e690c5a454434d83c2930f19942fa462d9fee005400b80130a7626fc7d68359007622d48118955130e25741ef862d240d408e00a80170e8e09fa29dcfad108e45447fb88492086223c28c828912ba0f7c31988630a761d1c64f5017874642e2795cbb911223f8c1e98862946b1ecc85149ad8bc23caa31fc38716262b7c4238afd237a464c28c883f135a3d7431f49ad95fa2b3455190170c662b7c30285e1108628d44d680b301ae036454583a31e4e0dc43f782011a822df458d4b9b97360a3280bc6b91f373e6c57e4efb81e62dac39587290fbe3bea6f5c6311edd370605e85f88fcf036c82446fb8a921f9c3b140078bb2260c43485f505a205ec2bd88b311560144468892712b6405c00380c306c637046f58844800f001c04e86fb09ed405e2ec85f50af613c4272879f1b82030c04e809b108a1d748984dc18bea15ec6128dc111411666003809b226209bc2cc854ea02b1a34361500f8fb61cdc97a50058c0621cc43b858b176d400e2308a96a0033f449e64ffb836204fa7eacc410e6e1f6c9fb4fcd8c5e18127e5c29507e53f2614b83fa9f3729545668f9b15453ebe5798afd0cd22bc27d3d26115453e6e8de8da49f171a4c6d2cda518a13e0652a8aa319562bf22a8c551155d3df634d8eb29e0b38647824f6b881610140d590029ea311742028e189e832a4c5708f119b3225fc5714d7b9af635945704e199c324bc2718ce3115453c16720929707253c065808b090f0e2c0a77fca9708d22b026bdcd651af53be65238af319ae) (ReplayFast.packedGroup 6 0x20c1a18f6726fa189457b8e671bc134fe4238d4d06863b8c58b8af9259e34fa771cee30c663d36301860501ae116a771c083048e21447b34d4d848e214430184e322fa057422d8847238a345e3bf8d0288b714045e1910c848f044400688770c66442c123845a86170c2c1294c658d72013479b8aa71a2e2ab20f1ca7714ae3d640f14acd868a0e1c695846901c60e3421291c904764162259d06b096645724d1c9a31599302e3cc8fb293ef28ec0f68a3e92df055420646bf9ff250cc53b44538a9244121a1c8491852114c4b7874d1e9a38041a188470d7d273634d8a6488a7114c4b7874d1e9a2b9c5678a6115261b9c7b18f828d7f2f744fb43438686302c35f48819ea628e23dfcf6314f91afe35f86e71a6a423442246bf92de1d347a68a6915ae2a6c526884705122bd2229c453110221cc3df8bb710ed114e4b789cd0e9a3d34229910322423532229c96f08a627345698f4d0e9a423456a8c650cca302c55d8ad515ae1b9c52f8989154e211c56888450d864dfc1aa83530d7d27368468453216a2734423912115e2437457f49cd8bd642d485c8453108e44847218ee3139942e67a68453108e0c7491550b5909227da859c3ad1a3d428e4238d7aa11b212484650a198922bda846cc291816114c4b7874d209a211c55f8a9514c6276c555504d907e177c5698a651ec62a5a722ca950bbe2a5a4fbc84712de1d346058279181625bc3a68f4d13ee4fe455849f7981625bc3a689f7181625bc3a6904d151e29cc52c8e45151941364b7874d08a614643738f5d14ca349c52b4d4d9a9a2b5a229c88108a60442601c87718061812032ce1900c9261e2ec89869d8301fc03e87fc9a9b29e45538a5f1c8a2aea4fbca7d14c62aac7228abe91bf2a0453a88df14ed25be4b789f7110221dc6a69123209a1ea43be8f4d108e3b0430482bd09c648ca760c8491a6a3b024b7c9f70f5222048269123109234d47a687c110ee35344b78ec19d02211c0208ec092df181430488590c660124814801d12dd421e0588076820f3a04972403d820e00f2842c20d0e05420e63e8380863b0c74580433d89620cf438a507d83ba224c2624a6b94d61e1c534506d89fe1c625abc4bb16ae41a619f82fd080941664c18a64a0af0ccc8bf505597220dae1b585faa0a31bcc42281f10e51410e1d68b58a047222c43e501d8b5a40926b8c44f1ae1402e2b180769e7b220c79e468b8d1632ea7fbcb5914c933c600e8cf09fd31c4c27e80609fb306cc35a433d98f60b7419e4fbb81aa0f041bf4fad819e01da785c0df06fd3a7e2d986b49aef38541be4cdd87b244d2659c7a71d3d2ace25f84c506020cfa40ad10b1fad0496389871518fa277c81285ad0ee9031e09281270132031a408c7f30fea0052407d0db19611fde5288a9f17ae2be2047c07f011d18fe53f908f14f512965998ac089171e9c3d58dd70f521df43e987f50eda1fcc4078811102a1dac00a81ab034a129431f8ab3163632cc5458d770916366412a822d19ba29c414287f7164d35de5458b1b034a131466e8a7107ba2c9a659c6e71546102c2458bbd218229c2559c7a91bae1e9c3b587f50fe600543d584a50c7e06ac3b68ab319651fde1f087f69567069440a88110efa12042628d771e161df455990cb15052ace3be8ab307ba4952559c7d30efa3eb439a8ab29f5b1df48658a5695671b9c66e8ab29e172ac453a8ab707ba337452d4d778efa21a40d281b303560634907899b01b637c2659c40b091518fe31f8f0b091212143be8aa5196635da785c4850efa414c659c1a5036606ac3be8869031a483c4cd80db196518fe4248b26894b06940d988151022203c3be840f241e266c25288491f5912962078fbb1e163f6431f910f094a218c7f488470c662e6c958463f8c7e3fa66f8886c9fb310ec222848a9e172c2458d8aa30dce3c2c422834d068a2ae421d8a8a9e17177c7854fbb881e3eb64358b268c7f21ac31f8aa29cc71dd42d687789beb06cc00a47cf890e402a09ec63307b2036409e479599ea160c3e78c0e86bb07c439886e70cda19c43ca88b71f2a23dc382932306c20d723cac731273a1e546fa435d83e24c8c1a2835d1cc609127cecb1715ae3e8c58a4d839b062c027bccadb15be2e2456b4f1f881610140d584909ae335c443a4ec19af62112737c62f229618147b78e6981a201da72fd10f080d387e21b8404999f0d146674df78d32397a5aed0a116ba01da089c425022535266cf8c9883c335ec5058d49266502de64581e0801f17644b985f520fe02f405b800e9b330ac42054d0d91264352684c1a30db9327e38a8713044e14040304c8385ca08aa632c68d15a9318e240840498b743841838c4b8902005261acb090d362bf25edcafb12fe2c1a03cc88b03aa407425f407780ee01e203dc3cf1c6e44bc70f407980f601e400a4bd78d3633fa5e9c7ab0b9e20ca5ddd10f090213025cdc74d0c6621240248b9b05152dbe576866f160d271631d86de937f21b459349af85aa0cfa4b1caab069a2a524aac0db00c125467bc8dfe929b1ee460a4945840e0014641836d02f639ba45ad08f15791d76334883f10d21d74326485f806a00dc62589c490bb0f6c5eb438b87162a4a42dc0bf12e514962e28c5a87172a442f58111152e17644238f9f15290d061e9889110c505a65608df714c9))) (q (q (ReplayFast.packedGroup 6 0x202439c849714b9073e37088510db90346424884710d6103c66e92632152018a02ace751092211c3d780431eea1e9c3be83a107b20f4c42c885710a6386402a8377019e0e7405885b70db61b946788a07039e1ada067c7f7160902c63ed91a3100a423c39c8a6480ab1ebc3d38e190a0e40b45b8900f04f1010e7ba80430162033c02a8ea701b61c4430288590701033e63680b1008603447ba87b10efa2adc5888c7915da3a9c06d871125120bea058c7af0f4e03443be80b1164a240455a40b181a21ebc3d380430162211c06791bd27d22bf456f8ff31a29033e06880430efa033c0adcaa7155e403c55540cf8fb6432c366908914f102c63be821a80871ebc068877d01c2086c06880430b3e1cf407080591eea1ec475380db0e2202c403b9061070621340c283991c5e1982058c0db02b6417c058839b1099010e07087a71646033c1d0873d01c201643d786b901a23dd40b5877d164e26a45188ab715da2bec02187db151230f48778a6f04723a5440285d71e8e2fe43408f2884732bec2eb87db13e214646208d5504721caa067c73d01c22bb457d877d0f4e1ebc7ba816b01a2038439e80cf006e2c8c35c87b10bae2c9c4d48a31156e010c3ed8a8921522b2c69f8d5519762fdc74a8b4b120e24ec6cb8f470b8d365e40288090e720c926aaca3113521a9435188bf0d3d34fe11c824314de2a8411291f88e7b3dd495f86a70e7a19742b18bdd82b601da067c0e101a22adc3be87af01a203845938f7517ba0164854886b21962b2c2078a89077a41841bf80cf20164b8a69ed0611f5a0dfa5eecab700e62a8239ec0e100b21ecc06887b10f4e1a9c32e87f91eee1cf2495c219261d1cf600e8cf122e248622cfc56309fe3f9210dc21b164d0bee8548aca8437167c54440e18f66038400c8e6f022103867ba821b01c2044406d8fcc84371ecc3d887f91f9a0442070cf750cba1a9c424811126223f347ba818701664d2406887b10f5e1e9c3be80e10c5e174c372889104361cf4545421b9aaa386435f8e8b24d903463d98f7502ba0bec10d811117ba4c447e68e6f01a240cc6cc421b98da24ac7ba877d10d6057420790110366086c43c801499b31df43b78d7f08152f764958f7502ba2f72636c7af164d2f763308f870ede10348c881b30c0a187435a42fb9eea05743d98bdd0ede198c3d98f7502ba1ec483188791bb60bec00a4bdd98da4e7a17dc2fb0f62371a58ec87b0e36103c704489b8d1a193a180c301228520be59181a3834604443cacb05105e2b6a0d1c1a317ba2c143ca8fd1162e1b9c66c47958c66212454f8831150e2c745648bdd160a34f48768795113640e4431823b07c229b23cac63317ba2c149ac81a3048e2ce43ca4d3d8c0a02cc80b8b25110600325eec831150e212454f8b1d15920e8c1a28a2d134a2f7469e8b0f108e2be42ef8d3f14da3cf45008b249a7b2b6c4c98f429993177c5d04bdd963a20c44248ac9153e2a1c1d18345108e2be42ef8d3f14da1d2c6918b16963b2b6c4238af917ba2ee45878e7d034618cc1ef8bdd1a7a13fc280884715b62be428c883126b2018466482e505c23dd458e92cf0dde30446388d9717c5332629e87d705c6088c16b8077212e3cda5eec84715f22f740d18adb19922c1401f8fd1162e1f1c6f18ee38fa63502664c84715f220c45438849153e0d143198adb0bbe21143738b170e9638042858993161d142e42383df0a152f761ef863315b622144238e4f10c62be458e92cf0e5e3392417c84708c22be2285c1dd105e3fec9ff41a38c66180a09ec0d907b23804664813d108e2f742808f6d27b20e0209ec13d07b218cc67981a30a1645ac08a4e7d93262c12733c0d924ed34f669e8b170dce2b6c3998633108e2be460883cb0fa6180c711cc0f1c4534f658b86e715b61ccc44288471c9e34f457c4de3807e378c8144e239bc640a43b94de1868a1b9c1d287351db937760a58b4c9a9b1b9c741834f06a20e4c8938bd09a7f2a7c8768b58972b18cc123860501ae3bba563c42506d9268642393b723b24ecc39989a09453044c3a681110c5e2234431811107c20f5c68b44998e9a0f74615888f06762e6c040849893d3070c36449a1a766091c8ec925302261d3474081110fca1fbc3f88a29134234fc73e89e9149e18cc8458ac710922a749b3834507462e548224d3f8fca1f4c08981111062293c3a68849153a3e2c563807b111e0cec6de49e98a321a4c6e58c87190a186407689e88227044412387c702261cbc01f82470796413c36b43cb9d024b3c6088f788227044408983e107ae0f2c68bcfcd1eb64f321e5c24702260f2c1eb8dbf07c20f7491188471f362ccc4d141138226211c12386d725e64b3c7bc900f1a822c5a089cd3f022218bc7e693cd10c64d348be80ad02264c0c8e68ddd09f601da089c111279a091c44884e3244636fc68b811310d5345e5908b1b1a2e2c9269fc247108e1b5c69f8b1b24a635047bc4d3f848e103c911886a947b292c1d38a988d7f1afc51e8a7307622a3a39ece2314ed091e123811088b7062c171837b08a1091e1238d5108b64d34384c8510c09116e12387091aa1091e123870912ee34fc56383431592138c8be815d08b62b14790873d157534fe4238d3f1a9a18cc301860501ae116c58a8343163a2bdc8158ad89a9b091c4418d3f161a) (ReplayFast.packedGroup 6 0x2ab20adc847155620845538849151a26045048ab502b62abc4488723154a119c51f415b8c1a056c55a48218e7a2124546874b10c6211c73a862f0c662aac5578a3f00923e2c6c38aa50462056c29d8ab48fef18bc6158e010a151cf64248a8d108e2aac39e87f710422abc317888d10c21d34615816110c62a9451f83d7216229d2430ca5b15622124546884715561b9c7b18aa690432a9c4238aab0d2621245468ab10dce260450487330a3209ac30c896527312026441862f20091fde423811115522ab45558fa1154d1db64238aaa82b71ae40ad473d956a1f6c42389348e471b345568161156a1f6c3918ab91e7a211c3a589348e4721940b08ab9154a260450491a510922a344238e75155629d42ef8a008d9b04442ea86330d9a1b4453a8ab9154a212454686fb9dce405a368c63326b2091c5ca86030c0a4c5459c845b007e4dd460746cd8c66034c6158ab9156a46943a588471772056a2eac8310221171e4208723072116962e9807f0b4a4342108c20704222ffa2dac1dd078e130a2b9c18b1671149e34c909a800f001c4b94507869602e41b84211907e210c10844e19eea327a237c34d114e228c461846f1f95054e01e8153210d136e318860509673dbc06644a58a5217d224bc0f51df5119e1d58466882f2e2420b439b804a2cfa19fc6930c310c163fa882085f71b9c2b942398dde1bea0e6c731273905963988ba881a7437c123407781a601da0acc15900ed054e0a9807682bf057c03b410b821601da064c0c900ed033606680768197032c03b411582ca01da056c0ad00ed025e04b80768033006408a4137948a29244c18a548163199499a405580863dd43d787a70efa015400980b1108e073409b818196122bbc57e869b24fd04de3a581371772060209bc8491af63d0411c88910c7e04dc55f8a47219e2a5211cc23905f6423c57842fb88ba35ec09b83dd03b635fc25f42398c7e08e452382b9948609fe7d08a488473423c5788091152d07360e6830515dd08563ed9088830318fc59984968163211c7ba80b10c664d62058c05500861ecc7ba87b10f5e1e9c3be8215073618bc737860507922124059818b1b321afc0588d351d1608e40c085df14f9085602187af0f4e1df405881cd839a366c0c441cd95fe2b542308af283132c14569900f15e1060609b8a7d16662afa09bc1cf0d36129453f40e383462942009c8490026038c3d7804300aa3dd43d887a70efa04dc0c0839b0c7e0e6c448839905f618d40b38057071504de00987af00aa04dc0c0ca8b1546138453841378f4e31c4009804300aa1df409b8a811532138453341379b362c1467b8ad28027038c3d7804300aa1ecc7ba87b10f4e117410a8189026e171c8878d9120d23b2413f929109b6004c15c88530975004e2ea8df10efa06040e68e13055e1db400985b50d1221a45928adf19a22c4a09bc189026e085422e80e300aa010c7ba87af0f4e224442381db0a0e0ae63d987b10f4e443c6c884c11d920cfc7f582fd25221dea0c4c137042a1174071805500861ecc7ba87b10f5e1e9c3be8189221e41a415c8181080d062622e86cd0312171c0ed8ab30572218419f808122b90626366840f0312149c2618861096637c44368c54896712cc37285a50dbd149e63883131f663cda09bc7a718e2085422e80e300aa010c3d98f750f621ebc3be81a303ae0f7c09b85270d9a1e841898fb28d9b22442e3cdf1009a3194557452787be443c4278ab2826f038c1ef8f7503ae380410a845d0f5e010c02a87b30f621e9c5dc88471be235ec293910f026e12ec6cf833f05fa384a293d2df17f24a1a283d2df1a9634d481789f7250a29d4556839d8cde310a10ac7a70f623dd4071839b008605ac3d7877d04290e6e448862f0733076c5d2421598e2085494a8b24842b0e645338a6d042a297a1cccc7107322c146cd8b0e87330e6457f89e11332288454c8ad508f211ec434867307362d2c3ee8b2e87370c7c7d94399842a366c569421590d219a4807884715e1038e3d7877d0f4e010c02a8c710732038c10a8e1921da117477f87db073629745478abb0476366c561839d22322afa1cec7b3225a364473740e381c60e7453b8a5d151e13861a28e84873b0e745438a6d1ffa2a7a1cec39d1f7a29621cec87f1666078a1cccc7107320e74071849709c229cc52c8d2b18b1138624b887f159a078a24bcac11de221a21cec2151dfe22d41cdc7db08d208dc52c4399964a068c5438a51153e2b244768aea86230abc188430596122c4c57e868b15bd08e653f8a231559073e99b8615188203bc5214137831a02bc09b40d19bfa290452e83ad151d033e10f81fe80ab21240e780551cea1ec477b80431eea1ebc3d3877d108e034411c80ce86031a6c54a8469157d033e06787db05f61ce411b86d1116a2b0217dca7114c2423c532423981b618bc1828be08437149c27040d1839e1ec402a8ef70f5e418c4238f9b00863dd43be87e701a1073e02a8e750f62418c3d780431eea1e9c67083d31b46322c1bf81cf016622444238e4303c102c657e8b0908c22b7a02ac0430f663dd43d887af0f4e1df402a905f0e223a9c6458e751092211c6bd80b1225e45cc0e788911c8603447c041cf898a0c0425f40d19be221a2058c849108e38641ce80d10d12390c0e785b70f2a02c43ed886b100a)) (q (ReplayFast.packedGroup 6 0x30fc2be8089241605cc1d28ba7117625643cf8b99218a1d7c47881e90426095c028894b075f30fc231920b02e62ccc2be83470006211435c86470d090e961d28c3f16661df404583af07620e8c1a3841b1dfa05844248a9315362a643198fb9152e372430243af87620e8c43285eb074a3bf40b088491f4d0e964248d2a811730fc231920b02e62ccc2be90c5068e3f4c044841b0116009404d88bb116e22cc4788903119e23741d288d9166a0ebc6a383b1018a2acc2f7815100d226c442243af83d20ebc10948d995d63af407143af88c60d641f682571d363cda1d2cb33187e15f4231920b02e60d1c7e98089083643140458025116e233c45d88f11166026c05985eb1aa603141d88b9903d2012c10980670f2227b446c8af881170dbc1b983af0762009c0f480e311762cd46d14089874a283404580890836118c24f43a59b8e285451883a51bf62e641008a2d13fa083451287471092211c3918a0514323fc44fc4a2d98561d341ee833b0c6636da1d2c3a5016628c44248a05145a371c50a8a3121961df43c88a251bfe2e6410093fd0e2937fe1d389f90c6618121d2cdc7142a28c420d834706de0dcc1008dfb145a212450283a513fa2e2451290cb0e9637f63be87149bf737f40018849185628143198dfa9bfb212450287f71bf70e9c4fc4de38c8e21126e4c0b306e6080429e4dc799da17ac3378a1d022228c2033c6fd00cd15e62bd857910dd345608a840a8d1f345429e40b18d1e02c22cdc5970b3619326d1c8f10425365e2ad87b523a935e6171818b00c1345610c822300c22f7432e4063957e3454031431d863a1a6c6bc8b08979f038c5758b05073a2be2528ca5115922a7ca068af886030c0477f469199462f3c81b8269184a1a447304d878c0a180c06b8b39221135562e78dfe9a9703343024d3f83aa2eea690c7750ef216b42b24d158d362b0266ece290ff50036006811099171014243c489090e0052636cddb00293196040807d0d6d1b561c392c916b2295a369c88310124f3436986d498b3220c9e6887718de162c2264c558106056a61ecca715e930662ec8ef4833f038c5828b0f15f23d5454f40ed81da067a5d8ca9f19ce2a725d4c41b13752d865b088790cba19842d5801496c3058c5b043cb98420f2a1e6c0c5000a0f325d2c54f0c992e5628c8aba96ef2ddc227cbc301b6113c8244b7796ee2cfc301871906f6382c5654b778c122cfe28093889657441c7c487b911392a1e334933a83c7295c543873903c52c9639a823b26fe353243fc3b106dd078e53b8a7310fe078a58ac391071e11a45bb4b0d80c21b6c2c38602959b0c3c95b47bf94e629e43df8a569573075400a427d94fa09f49014ab38cde2f2a0b3c16714760eb4539400f8cde003a555c28f08152a960f68a7691fb23f44834a75911a18bc4314a6b8e6a2962490c921099528ae5488a9b153a1ba4399884717622a52504c66f000d18963128a08936b4a945f1462590ca18942f949a187823db24c0c0eb0725240601f93cc8c4b2aac3128fa91d02219428c88491c6226047808f5d14d628a453a8f8b134224046a08aa4930321944248e310a323a044c08f5d14d526064c98a750bbe21944248e310a3237ec0b08d6d120124d64218c408c4b21942f989b5141221942f98a2b1566189452d86330092240449a89811bf60a246d98a6b156b08c429d4ab390ca17cc55588650be637ec4248e31185629ac5048e811ec524d649a8a0895532124391874d027924d66fd88650be628ac4238a5b15521df462089350bbe240478087230c6600fc595493590ca17cc4238a5b0a322aa449a8e351c6124d64328934945721942f98ab314560f4c0888f010bb219bc74093be9567260443285f302223c045158e810bb219bc436884506c625ca554c8650be62aa40888f010d362aaa554c8651bf617cc7408ab314ea21243178e3118562aa45354ab390ca17cc3498aaa956319d46e4481f83aa224c40f85cf17752abe35686af00292ab60888a2909311ff641a8de50ff92aae4238a5a9553211c52d8f6314112a9608b8a25133a27946fd87ff10ca2124554816107c22a9451581112336001c7804aa990ca38c47408a6b23b20af46694aa59bf618cc4248aa5111a0584431872f243d2a964238a5b10ca21247188117162a1e3c4ce89e514ea4674504851908c20cfc5f18f0101ea090c5528e6d10d92a9e026815a954b21944808dfb0efa466c31986030c0a306401f80b313021c8c562901713692a361a78f6094eb2c2c3c38b0c94b72bdc3c38af4947f18d42854a2b95d21e1c5734a0995b21e1c56b49f78906121400a49b5909238c24c0c9b5150524d642485f29203293c3c38a4c91db224c89784bf097a076c19c8060916b1b0c3628577145521860ad8ab690bb081c382482183ba224c42e476d8efa366a39ec715044e087c73746cd8d3234820adcaa7108e2aac28c815b155204447be8aac82b721240ad8a5b0d9a2ad439c8a8d04762a9c4238aab0fb64462366c6cd14ea056c52d8a8d108e2aac553813d051228fa366c73d0e8e056c52d8a8d04761b344238aab0e4628fc1448aa68e4718cc84546cd951a2a9470c903882b71db4424815b07ae34d41f08a3f07ba2a946288a8c82b721245468aa71042211c555815b111e22345528aaf1f16437451f85df0d9a) (ReplayFast.packedGroup 6 0x946a3803f011218943ab80b50bde027c0b480c5074e0ec408d83b313e22c645768aa1159629bc64388bb12060bdc1fa92ef26823a1c00481ef079a190471f8f7717b50f363f788b3107e243428e872c85ef22ac47181430c8e38cc0a88b070d72063c22a865d1f0e4e9c35a8015021627fa0b4c41b10da432c2be8089068e232c46888dd11560b147e983f908ee191c0a840b5868e106c1b9886d02fa432c2be8025007e02244228169016a27c458c8fc1275505a61a390cb0c4a1d5c20d8373007e2c6420d886d02fa432c2be802501120d1c6438bff115622ec47188d112060f349a0866f02d1019e025803f1645012e01f808908360d1c865886d1b163a4c2be89b10bd6281432086750096351c1b98025016622ac45d88d112060f3408d8e3f13fa25fc57d404b940a106c3ff8d8b1d2621b4865857d011219d401388bb12060bdc32388f1068e21140258066941b1ae47194a0587da0d64432803f0ffe432c3be8791083621b44d885eb0afa3a4c6c58089068e26a458391651632486422a80590e2a1c4c6e482010a023dec1b9868f02fa22ac45d8e3311a2240c35c83cd022e187431e49b1811200fc4d487ff15da1a7c47d88dd214a281420d886d21960d1c0258a0d13620dca506c02721961e4420d886d0afa3a4c6c58089068e22ac45d808b11c623c4481884504260bdc05481e9268d05a6852841b10da432c1a385ef017221140a8819702d126c62f780b9108a05a423a847713622dfa0b4d0c5241605a44d84a05883600fc791886c860b106c4368675219615f40448347060a2812136c26d21890bde20d834707ea4bbc17b826c940b022c42249fd9eee2dba0b3c0890836432c436867517f615f4044841b068e059c182884482cf1bdc3c7816693f32b9c3378b00934b269458f88450f4e1b9c58c49a5960e332457d446f93e226a4598423993e226a45838aa11db2052c0a6859d08de1e3411c494b8e9241c246cc03f135227c404490c524160a540a38ddc8a871d2419d83c50519059e76c875f02cd0c163238ebf03d24bba0b3c59d07f1022e167915700cd01962808f4a807f106c1a3808b007e18bc784803f00ca2244045884902ce18bc20d88650742218c18282ff08e6431414790cb24861df43bc8775279a240480e43058c5e22441d0886310921d2c700850b026d01960b3808b007e18bc03283591592432c3c8877d158a3dbc18281ed0e96212438a86bf0432352a182c3591732080438a874b1549059e045803f0c5e019420d8347111a0c142a18ac50e8e218c1d081668a8700fc0458065060a106c1a388d914ba150c6c648d98c5e0d640b088490d7e3c22182c03f011618bc20d8347109230ac3fb813702cf0dbc0598fcc826f0d640b38a59074e28e201fc08b00ca106c09b803f15860c1458583a51a8e3da4533874d10921c8c51e43a5840208345168a66860b04dc032803f1586022c3a388490e46211c54c8a4b1d6e2bca01fc13721961df401f87471d9a04dc01f841b21961df404583471a8e0dcc05983590c1218142808633060a212435f43058e8e223c7a5833b000500fe20d886d219615f46e581370ffe02241a386250eae00fc4ce903f1fa611cc746403fa19618943ab841b10da15f46e58bad026e022c0328089190e00fc4ca8ac1117622ac48188d1060a08041068a2d14c90c162f5841b068e351c1b983cd074e394201fd0cb0c4a106c3be813701160d1c1f68455074a0dcc05986091aa600fc2828c0f060a499402e805f2272198465885b31a3a0acc25443a5a196106c436808b190e1d5c2be8dcb175a019404483470402009c10682070dfa22ec455890311c64d041d2884911b10e962398c67218a02a41d248d9951e28b452c480d874e323209bc0890836432c436857d026e4c146438c69161e038c4d28bad0cfe22ec45588491206238c54f8d7308e60e9c8628b9911ce0e96136816980d2054209bc41b10da432c2be877d011617ac0448347026e26645858b0f1d26000c56a874b108e1c54579820106e605f42308e32826f106c865877d01160d1c1f68bad026e000c3a5884703123724304850109fe05a434787151c1e037469741698116106c5d68849108e06241a390cb0efa372430492b31ae6050c8be4137883621b433f8bad0112267458b8d8b1d2633a446e88fb1092106c54d8d7308e63edc8628fdd0482090c14d408b82220194044808b026e2b8c5808ac102d20e945248ba91ca10e964ca8ae310922ee44238a970e8e35ec9d28b0482d321946f88cec826f022c032841b068e0d641f68fbf157a2b9c09b874710922a4c7dc8ae51772211c5228d7b074e2e845cc8ae9040232ca09bc86510da49e46f8874b1092211c5dc8f4081170d1c37390a3108901961a38463187e482c04583a50df204dc03281110dce378c571406588c62ccc1d286f90c4a05a41a3914d2416050c330877d218a0a3c04586f9092a0d6442488470eea1f4c40886ab13de0fb43198d0f1a8201920b4c34716661df423190c5051e022c1d286f90c4a106c42487750ef21fcc81286030c1218cc0598e7906dd04de24a841b068e17ac4068ebd1306044420d886502d22bfc0b08136874b022c3ff8c3f08c6482c0b98b330afa0d1c7e9808908360e945d3836f117625643cf88d90bde2e8246ccb3301161ffc1a384631fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x17348128772806b021c3348d9b10da193432782d10ae205c481f40338b3e27c430f803700721a1401989ed0fb600d4395400d822218bc441800c806b1cdc4e84033822229d41d0884900664b4c42f89c08067044453a83a11f9a02cc0198035024626e2342c9e10d2600d401c86188c3f00dc01c872f0c3e27c43a389ed0e5e00dc01c90188c3f2f444f2459f93ba177c79842bb869e0aea2bccbdd210d150e3f28bb3099e1d8a29cc2b10552057c0aa855900c114de03e807f19163c7a28ec8891c9d145e2238874879b056c01f922e811b24dc2a74023810e008c0198b4c810f284428b8a1d1462044428e93cd09c60f3450c8087011a146429b451d879a147450c4517879a145c50c451d94421a4c996451788c228421e6c84714610ebe3dc8bb718ed0c163048501089a0e0a17cc15900c10bde318914101ae452a167c22504d90b063a48bf284db111c8fb4239a6ea1ebc3898c7d0b064e22104c7911911080e9b99086832f4c1c5e3402180421b120b4c3cf1809059e0ae8b608237027c38a40a98e0621ac100840f2385027e10c82231cdd022607d8d5080974c443e4403d807e027c865841b10da15f401e82cf004e012c044834713e22b2c23190c5241607a40b988bb115622cc4ac8949023621143238eeb0152095c1d7411b859e1bf43af879e821718c43159020813f00fc02589f1013e00f401380890836432c43682cf0afa042c08d90c503d205a412b820d207e1d7c01e80272196106c436857d059e0224459834706b2059c422804d1dd628320b4d0cb083621b42be803d059e009c04488b7007e27c41a3808b060a02a4422411b807a009c865841b10da15f41678089013e042c455891711a200fc08b8495068e11cc17c808b07720dbc42285ef1691042e01f804b1646106c432834706b20fb40b5867f02e6370c58883f50742224c0ee845d0db102a601e90cb059e106c436857d0112009c45d8903116e23bc45588e3068e084c634934101520544034819704d9027e025803f164600fc04f841b10da00f41008a531c7e2c4432080591b96042c537833b02d2046c5504169807a009c865841b10da15f416780891156238c6b98fb71019042e1ac82570099027e01e804b007e022420d834702d2027c5298201041a2c644758aed07660dbc0598add11ce37140858dfd10de19cc7bb8b0715f6080ca098b1e84071e9c29e410b95da083410489f10d72009c7b984cd1c663ddc4378afb135a40fa04fc03f14a605a40858a6f013e2a841d38202813f224c1e2809e840700fc529841b068e0dbc05f88e71b8a27c40b4810b0d7200f40138089154235cc23990c503d20b04101886f047222dc71988ef114e191c10986eb108908e620d8347011200fc01e810b02d2294c6e288e706de02fc5768aa11ae611cc86281e90582080c43780b30ad219cc11c88e11e7e054211cc9f1004e23bc4538213098e1be4813420394de0cec4f8889304021df48388049050e317c0c782030f361c5458c4203804e22ac45b808b11c6229c42285e502a105a6397803d004e00fc044841b068e27c45298059160e05a4537874916322b741078207099a1b9c4228c851d7e167447f88b7268219d463f4169807e00f402c8b070e5e022420d834707663714473816915ba15e4339804510de15dc10185170a71080e01f803d00b20d1c20d8b0701120ecc6e288e702d219cc437878d0412009c4f88203099a229c47f93410296228c56e80450e5e3f3c50b846f218a0bb413a416993e2009c2668f728217224c2e6810b007e27c42c7807f007a009c02580890836432c436877d0afa0b3c02c8b070cea3a1c46c8b1f207e20441068839067629ba085c03d040200fc20d834714a6042c57680bf11d60dbc53783a1067636da085c03f14a61734449803d0402022420d834702d22a846b98473074e050c86281e905820bdc0858b191b1a29bc19d8c1d10761fcc58f865b04710bde52986890d521ab45838cff15f505a62e68893040205a4537820d1632042c35485b30d5a2c1c4198afb0bbe2692085c5cd1126042c6f2871b06721404686806082d30cec08dc3c51b6d042e68687c8816b0774033409f867627dc26181d5002a012412540678b9a379441d8de7133500f6044804b083621b4865857d068e0dcc01280b50df205f401e903f013e2e8201ec34708360dcc436817d2196351c01f82c51fa60fe40cb809b007a19bc61c815111c22454239846300cd00f61a3841b06e6432c16283f901363f4c436817d1a8e00fc576847308c600f406288cd1226019e17c83b8807b019c865877d016a00fc1a38fd308c62b2c2398aa108ea106c1b982c507f2026c0a18197013e02cc6a383a10112045c1d9804914de150c3a482190e26092c27f88450de61bc423790870b1e00f400a409f816a0d1c20d837310da05f4865857d0efa019c0598d47009600fc04483ed0bde027c085878f058a3f4c1fc81970286191c0a888e111ba233c4a380c50d0a045c1d986b9163e2bb45838a6f0b3e3dec29e865d043218f430f90868217027c2f786f902fa15f43be80b3004a0e84455903f11a21d5c0628117074e0ec41d98aed15422b2c537833b0e92182430284ff0a020124125828d0ffa088c10c889300c238fc31e8bdd0216421a05ac34708360dcc436817d219615f43be80670166) (ReplayFast.packedGroup 6 0x21642391e702ce056c3128e81108e0104069886b2466103c39084e316c2182430188590c6602147f142339fc62d820b3c84723ce189474080d3009a42a411983d3010a1c82089c089108e1b5c0b381130795059e04492f3108e1b5c7bc804101a6059c31980fd01de146419f41678112211c02086031c46303c9ab4089908e01041a18247011221443018c0f19ea19843db83c881a7211c42482ff1546059c1c58041048e0034044884f10a24c54069825b13dd034e06986d11ce50e2e4248847152a0bfc5518343153e1f6c1c58a9911062a4428c87371a822ec475a8a9a87172124423848b1529059e42482ff1546211c54a838b00ba016c2548a99091611040b344a9868631bc67185a30f950e2e42482ff1546211c54a838b19c63bbc54c910b1b2e122e3bd8a968717212417f8aa306862a7c423894115290bfe424884709522a6440d88d9152e39143348f8d010e21242548a9911b22a5c33488471c8a1c243478a9b0dce0bfc54f8a2b103625f4473815b09160aa41578015031e0e2c030856910da21146cd864f0f3a029c0b8916887171c24424838b05fe2a7c3478a2b11ce056c24582af002a0ac415484a91532236454b866902aa21b4207840718b62a3c2128a7301b6401a3bdc9931521122e3bc877b1bae122c4b7881091cf21242548a9911b22a5c334868f07160bfc54f8a2b17962a3c4a3804d11ce33846eb8778928f126461583dd06761fd45cd48e7809a41dc1e9911a91b321243478a9b108e2a5446c87d31a822a4246cc94710921a3c1c58a2b0eea1dcc2ad856311ce018472382a9275a056c03b88d891cf021c019884907160bfc54f868f1456251c3b985630eea1c2454d86e70952211c54a897d02d625540ad88e70f361e74459895f03ca32049d680db25c9257e02d82b317ba037432e495592be0ac47868e690af1251e38488490d1e0bfc54f8a2b0952211c3be8dd722721dac473815b02ba3362473c84909520bfc54f838b21522a3c24c8ce100991c26424838b05fe2a7c3478a2b0fe61c2496a916124f615843d586610cb21fe40ae86091027281c00e90288e13212417f8a9f0d1e28ac3f984a915322a5c334870919de1dca384c84909522a6454b8669108e391440d8f8c8d1f212442382ff153e2a545488813153a015434792d520051a3e4248813153a015417f8a9f07162a443a384a9108e2a5476390030d1e39d448b944101b633843848b468d1f21241c582ff153e204c54e8c3109fe140402a8cb30952211c89c8657009a277c0ad877520b6204488790bb11cd195e347822304323c3432b80611cd2421a409c087109212a454c8847152a2a4428c881b12fa1bbc3f28c110e7629644c989650e5a3b3c73a8a9714e600fc6e58e491176014448189371d8a1da462985410b1e44e2254c84905fe2a7c1c588470c5e22344aa894709521f2402a804b153a345c30286ef1c8a062c0c388270dca211463285cd18da34d2254c94712aa212417f8a9f111a0e2c31788471456375c3d686030c0a035c0c58187104e1b942e68813205238e435b84a9003a31946ed82b2928f2694424895505fe2a7c1c58847152a2a444a387130e2a046c28084ff13be296439d819716a121be389850109fe065c38a888d0c5e211c760880f229618148c8818710dd203e42482e305ba3dac202847f0ff9065e69087751022065c3eb880e928f212454889a505fe2a7c446838b145626bc4a38bd3183e01824a3c84915361ccc4238a950a32251a4d7c62f108e017402d86030c0a1414607818b0306061c00e8455165a439c203886f03661b7a4d2c8490716211c54a890115222a5c7228f9e824b21240928810933745dc9e6495590920bfc54f838b0c5e211c54a8377122e28ac6eb89551202400c548495590920bfc54f838b0c5e0ddc48b8a2b153622349698847152a29d41a083d71aaa29ac54880610a32307c4a3c7d317dd245e3a3890d8f92327a17fc38b10ca21244238a950ffe0bfc548900f153218bc4868a7306ee452c1138461152e3f349e690010a7a3dbc270834105ce0b6c48ac077269a212478f92290809243642488650ffe0bfc1c58847152a2a448078a99121a2a5c9e685011f9a1cdc28c803f1762056c070853d1af2416a486c849108e2a542308a90871721241c548f18e763042473c84914b2211c54a88650fa62a4439d88e71036304441f8d9491cf18bc9e686051ede140464c80ad0ff20a9410e8e29235d233669a8e1902b623345ac88d9807e29ca466c03f14ad21be68586b70dbd1b5636a885f94e22d6455146d587422e6436a8db8824b18d4700888d108e0d0c3e98ec103a621bc42f83a110ae049436f427995062b1461f8b1a836329dc6998a5c824b213431a8e010a16074c35581b3036206b409c8c9902b64ce413c88cd00260492466cd4127f1217e0e9888d0c6a04fc42f886290df074c446863507b248f409f885f903206c4371483b8862318a406c62510d11e7e4aa90268dfb038c5eb8b048db34c8455b4685956e2c64550861f8dce319a2cfcb2916462c645378aa10fb646fa09dc1d1020604ea17ec0cb01fe04ea096c0cb06fd048e17e89ae822306cc35b4039844a0f3c19d874920c20a34142803923064d4c9f58049025a232201cc749044a11145be403393e200cc42389d8806f223402a8c311066)) (q (ReplayFast.packedGroup 6 0x218c3a58f79108e1b5c28c872f171a034c42482ff18221cac96981a303ba142c41f93250502186c74984c501e60e2420780851d1d00ce01982ba810f021c237408b810e022a42cc087207d21460438e5a8d2300cc348484f8066021c504481b8066021c45a4813810e2c92229c0870066114a003c033010e001a3fdc0871a990d76019808706b91fe604389448fa300cc0438df68f27021c0198f728ef700cc0438e04801f00cc043800e873700cc043839a892f021c01984968ee300cc0438f948ed7021c0198ca488cf021c233473d810e4c8a28ac0870066145234fc0870d3d1c860438bfa8e13021c82246d1810e286a349c03319011a3e0438e528caf00cc04394388bab00cc626459d806639922cac087114915e60438ede8acf021c01987928a7b021c79344b18066021c6b144a9810e4e92249c0871401122e01980871e5d10be043842e88ab00cc7e14417810e00cc9c14011810e00421f0c033010e16721e6c033010e3e621e5c033010e341a19ec087006643da172c087082d0b8604390fc85bf00cc75f42db806639b2105c033010e082a16bc087144d0676043819c856f00cc799425b80663baa123c033010e3f3a119c0871c6507fe0198a12801700cc00541ed806622a20d9c033114506be01988a6834f00cc45041978066021c59741838066021c4614167810e00cc45f41138066021c456406f8066021c03740e1810e22aa06ec087117501460438050815b021c45b40a9810e2d2a044c08711650216019889e8087021c5b54041810e2da2006c847008221240218fcd279a18bc042917d269a058c006877d07920b9c17282db080a02248008f6f1e5602b48c281fe81134f342718a29057a48ca006c8470082010c9e6808522fa138c3178fcd001a2124480808914520af49518625246502260c18f6f22961f5c0564085908e010402193cd010a02240548c0f19e902a60448043010a211c9a480410c5e4f34006858b0fa20b9c05487fb0ed60c3c9bd93148153010c042800d0112211c0208e23279902260218085108e4d24020862f279a3f3442480e12002140408d853d0e7a38044ef8d790eea1fec82e815b1a6a07b4817850b03c5021642380410c5e4f3404280e120023dbc2808cb302361cf44ef8196810b211c020862f010a05843a68a7507ae38e2042c847008218bc9e6808526b204948bb4085908e01049e6862f1c72303c1bb8cb110223892021c847008202140218247015202243be87bd05ce0b6c17282e1236e03741be838310ae0f4c66a84ff1229037642391f301ba102c01fc03f02b5037642391f301ba432c0ad40dd908e47cc202845d1666489406e8fe31b12181442888590989037642392cf01a60d1431981a30c0a3dbc056935b04620e5406e85f117422f8c39b861115a10376648873715b1022605480850a7a087416e82270446010c4238041109202247e8917d09fe02b408a860502b634d44288633096240ba054c043010a211c02088490152037429e80891fa245f428084ff00c21fe45ee815d02ae181410c815b1a6a214442c8633205e31ec19e84931181037604280430152211c02080dd22fa140427f87110792018442888590c662f740ae81131a9e44e2089c0d302b611cc4248d350102123c15b88c103fe1afc5f640dd810a010c05488470082091c42486090c0602cc428885510b218cc38b88e51fc603743308f87002a16142b381b3034e35e400e81af097e056c70c8eab0d7e492451188de8153211c02080a9022619848be8585271d044e42380410792215442c906102263a9c3048d81015a44e42d7865882271404388905e8153211c020853d043e02247e8917d09fe2f7464f4089a18e1c4a021c085108e0104021853d011211542ca91390ab6018405480db043e15e45ee8f0d0cb902a64238041010a010c04485952272156c22a853d0cae01841148aa7225605747ec898a81130214021853d0446089c16b821d05c62d0c68a8aa6810b211c089808501521fcc89c8113010a02a440887710112058c5af840c811302140548c0f02261fcc044805f0ba21eb4423804102b6180c428885510b220f419b82dd05be0df402640898226021405488110fa60224423804101a62124658855b181e1dc49d6806113863a9c06b91910d120f3453e82ff14f102a60428113108e01040548167227219643b988131fc9059e042811302ce4624423804101a602a40ad847301123dfc60793ad0c063a9c06b885110aa013441989470efa414c75541678f5a278c3ba8f7f05aa20e442788368153211c020819b231205743308b6103164eb2042c0a9010a2b545858f451a8102a64238af515a21ccc0448afd14b64edc57b8e81022601040698849214208ec531913f02ce02a463480e501ba103c924828f1e3d0216044808516362b7c9298b210e663392042c08700663a0408988470082034c4248625010a1cbc15e825702ce096c11985d507c2414c434886b02b619fc33e840f247e180c2718c0f0e0e44e41008027059a02044598f1f1e720a1419b82b503ca4c8c6408ccc87172aec7c58a4285ff3c646a08a4c84b718cc119c23314861ccc52642338d263e2c5ca8e34810b18947408113108e01048f3808502ce48cc05484e310d6103c30486030c6608cc92441678e9a30ac55683dd06761c8c5cd804917f9) (ReplayFast.packedGroup 6 0x299452f8fa114c1004e423800d002235ec06983430026060402586e70036333453c401b803629f453f8fa114f5012e4fc827880370d146bd8d2280333a0c7d08dac802722341a18e010c6a004400688490e8e218c1d0801316f62df465987150efa006c70c80191a6a217a00dc1d9068618d4008800d108e212400d81391a92209c0478110803700744238849003601f46e781a8803300fc31f40138c6a22343a38863074200341a180111092277c009877d0f7600646bc80b31b3e3d442058d3510be49241b7863e80271d1c44680110e26004c16e8b470452173c00e85028033277c1008635111a1d1c43183a10686380408b884710921f243de81d9045204e400c81a902b634d470c86d4802722343a38bf313be18d443183a1068600444248713106a140c092801d04520b8c4078f511a6a233442f40118c5e004406887470026012c17b87130fae13fc6a54013802603f400880d10e8e29d41d0888d0c5e00340698847109201241f1811b0f92181404f818b030e1b9441385cd10561adc1438ddb04623c12009c0fd002218bc00680d3108e21243fb8c2b002629f451d8a79209a3d4a009c84701a6034407e884900221fdc3178c2b00260a043a38a750742015a140ca6314ae024451c41a5914629c2009c62f002230ac069847302b6004c42480fd108e069454286ef0f7d06963178011185621243fb80d10e8e29d41d080d3108e06945688a4314be03bc70b41a58c5e004461580d308e6056c009845d109222343fb80d10e8e29d41d0800d108e04dc5238a63008a08ec39d827304ea08041898fcd20362df209bd04d0a3222041448f5d0dde293a009c0fd002203443a3800d006e004c65989df10dd03f606880110c5e0ddc48b40d1802203f409b888d25a6003431780d301a20d041e9872f050208ec1c992cd06fa080483b82bd14860eb41388313097a131422e81a51c8240f4205815a857b004407e813701a20f4c1c9837d0402034c140823b0c5e0d0439792d3108e0af48598a46872718bc1bb8011111a0034423912f08860b4c58682ab03aa12dc8d686b6857b034c0068849209a3d4c7cf8a488503004407e8137001a211c4248a63139a297c8268c40826f1d341eb8a7481a303f4969800d01a6211c0688a6314ca2f5c51c40d181fa4b4c069884701a22bd409b8a4c81a3034c11d82bd109203f496980d1001a0e4c29a8abb15a6262414043938022212407e862f06ee034c42390c3244e1f4c4cd428188d24dfc3fd41b18362290c5268535147106c61a28d2314d204de1448ad681fb0044006862f01a6211c301860509c602cc07e813715ea2afc53e8c2b19b6298a09bc849108e034c00680110c5e181405980fd026e05843fb81b1158904de424884701a60034008862f0c0a02cc07e8fe3026e29dc35f83dd148104de31786051fc6211c069800d002202cc07e82810bbe30ac09b89791476295c07783ad04760e441c9834f06a211ec23c82d70c2d0f7607783dc826f212409b80d3068a0f740778a39196a29321eec0d3068a0dbc1c78c8d081e1174203815a85030044317800d01a62c045608a7f1856378453240fd868604f407e8c350d36405c53f413d95fa405c53e40fd81fa388453f85df1d4a186a07ec0ef068603f480b8a7f264a28ec741816109a503f658d8b091a4e2a2a008c62f001a034c4238281002204f436b89a301fa36fc1a283a30c0a02cc8fa83dc81fb0a0409e8847001a004415d80d313461b5c4188da501f90f7658d8d2516110aae3a88060827b004431786051106316443988770ae61b4a008c62f002218144418877188e21ca008c281108e00443a58e7502361df402a924e80230a04069884718e2004457c8abf14c61f6c1e1401198e20a0431780d310920f7409e81e316aa0aac0d187db1b260f7c121823b14ba25d400884b087bf43245ca872a855731c400680d3108e212418e889f055504f6140862f01a621241bb813d0c0a452c068805f1f2e089c27f906506fa01dc0ad8e1905b2033c1a68bec87bb31c4140800d0c5e034c423884910a6215c1ee8377247a138418e92cf113e11ba1eec85710a60e84638800d01a621240f183e316aa0d140d187db174e2d941ee84691576297458a85190fba125a1eec3451fee2d641c68e8300222972140c80905020e8442b83d307ba0f7c2858847001a0c7406987170fb62be4071828915b5228e57e8adf0512295238bc847001a0c74069823b18e22124237889f15a2291c9428a7d008a0d141c6845d21561c5c38a850100aa44dc3e6450b85020f74404850b14d229b45c48a708a170a0440483d31b7e0e8406988470dae0f7c07e80ef1c2e034a18eca5f14c6118453242818502095c448862f10923804285825710c61cbc00680d3108e212411d82ab113e26445788af915a2291c35087db075a228c3938d9310820c741c648a399f6034a450c501221d227e82686fd8d3644042e3cd6d14910aae0698847109211bc3ed8af901c62b6c07783ad008a0aac302446f84761c9c6c9872b107e21040e7899115a2291c1d6838d1e7e0c762e3847901d21dea140c62f001a034c42388490502298c4e68e0114be3c642858a38850318bc4488863001a2024423874b05020aee18e86d6850318bc448880910c61d2c42386d7001a034c14087db0df90a0631788911012))) (q (q (ReplayFast.packedGroup 6 0x20c42a8803f0686020c0ad8849108e20c45288011001a390c06987db010a1cdc62b8edb0efa291c43d83ab223d02161c58ad0807f0034423809f157d006e42483430026211c00680111c862194069801b108a00fc4c88af315e22afc57c8a7d099a1bcc37387db08d243241d1871f202600dc5688c570ace15c4333864c807f2124423800d0022390c069801b007e11a4314403f9092211c00680111c86034c00d88450bd600fc4cc8a81158639740868091074628bc07988cb2026021465783710846031201fc0d301a200fc5df8e21130900fe4228011108e003472180d3007e043637986f1034e03cc083d3f30c350346423800d0022390c74e403f807e0e8c04f403f812217ac1c780f3007e027e5608993157500fe4659013006e031401f8370809707b4471403f96b2021200dc01b007e177c2f185e115fe26545608eff160a43241ab83a30a7a1f6c1208611202600dc2de81a70112325c2b785a0807f26445798af1157e2be426685e708d243241ab83a30482404c0d381ed11b600dc04485c30cce1b1c70e81bd01f100de211856a80270d0c423800d0022034c42488850026359486f8c27259e067c01b899115e62bc457a8c2f15ee13342f38d931e421dfc9b281a718ae248201bc19f259e359441f8f9d0bbe2c0c81587310efe3844507939712c1006e53e85df14fd004e67588448023004c00d8c371a6e2244423800d002235ec424897717ea041a00dc847001a00446bd80d3009600fc12b801b1c0203440d2809f021a1cec01b866f033a2bc2086cad115a60e74521409fa7da29f201bc849108e034c006804b007e095c70080d10022006c0d2810d013e08ec6bd811b148e290c0d88519026e1d1c39587d3006d046e423800d1af62d12086cd7b0dfa2bc453e8a470cde2d1204fc25718e2049491a401b807e095c00d403f8096004c008809f15de29ec530811f007d027e0258013108e00340088d7b01a6027c5788b0914ca2b4c28c810d0e962ee42e3410d94fe2c040868b89179d027e0258847013e29f47d08a78813f012c0098847013e2bf4531811b0e962ee442d8a468237043436b409f80263e8456f8a5f0cde310c5218bb902c21d2c7bc404b908e00340088d7b1092027c70080d1027a073c08d809f1c020344025800d108e034c4c88af115a2291c57e8a630cde0eb4022873b047604e49db90ab030104e639d8138827b046c008809f1c020344025800d108e35ec0698c350dfa2b44531873b027906767a98a48827b211c70080d1027a298a0c0c847001a00446bd8cb3187904f64238ad1148e0034578899100260f4c00881390fa64edc423800d15e219bc568886910da1df42078773167a4a446188af48273034c11d8045075a09cc13a8d93058e003a08dc011013e3804068804b001a211c6bd80d3109231c418e811b186a08ec44f899115e22b4457c8a470fb60eb4022897320fe09d4316872b017a0c7c18c819c8237211c006809f1c02034418e8c7101a6212408d8af9024b1f6c237411b908e003404f80111c0203446bd80fd9092073a068c013109228fa04fce750096004c0068847013e30ac36b8f79057632ea04fce750022004c00688471af6212442a86350092027c36b82bb039d027e1e98891067614ec14681f927d60954307830d1b79012e0088013001a211c6bd80d3003639d408f8ae70c3e056a00dc0110026211c0068d7b01a621247008a3f013d00660d380888027004c423801101a60064025823b00362b4455d8a4308d2411a025c847001a012a00dc84701a600440068d7b0026006404f873b01a22bc455f846900362be41a18afd0cde30f4423800d15e20d0c57e866f002235ec62240d19ea609fa04fca4515c23d4c56740198026211c006801101a60064788800d057200440698847001a35ec5eb8f5315a5006612b8013108e003400880d315c2291c55f8ad100322bd473a8a7d017e04f42d1827d02b500665788ae11af613c400c834321022bf200cc6e7157e2bc457089911af62be43ed8845005645d41ae8bea8027211c00680111af621240098161034600645708ad1013e1b5c57a888314061b9c57b884501f6258a04fc0d3108e006455f8013001a26440088d7b0e9639d479e8a7d0926060200cc01302c2068c3ed8847001a00446bd80d3013e263455e8ae3159e1cdc28c8bb31ad62ba400c8a1f1cea06042498a7a813f004c0b08847001a00446bd80d31092027c55d8ad301a21d2c73a8f3d14f23ffc0c040d19ef22b5c3738ccd0cbe315453c409f8026003406988471092034428c816103461f6c006809f1efa360a04fc51902c2068c39b87db108e00340088d7b01a639d47a38fa11ad626545608a7f07460f2a009c63500220034069884700260f6404f888d10c600340698847109203f42348301157e2aec65d8abc81fb211c0068343030203f455f8ac115763e8455e40fd81a6211c006804b04761d1c39780fd15c22b4457a86e7256a2f44289802b172242b410540fd81a6211c006804b07521d1c42480fd160214d4569411182ce022207ec747176a2d64409884104b9027e0d18c710fb6027c234801a813f2afc52e870d1575006e3ed801b0786298a00dc9b70035004e008800d01a6211c424801303c60d14068809f1d0a2972068c4691dfe2afc2308aba813f28bc025ca630037) (ReplayFast.packedGroup 6 0xf3c2cf405980a6111c43d4053a1be07f469b8c2900a62c445918add0fb644748cf40538eae30a486f8e4f1a6e07f402c8053009221944d48b1116462b74583868d0b8a1f6c668866b0cce315c9a1880b0efa0374189887b12b2112425a87a30df21d3c85e921880a7437c0fe8d371852014c43d877d16222c8c67b8adc80a7014c5db8c291d310166614882f1852062486f825d15ba437c57d8b1908c2095402c8b0684bb437c56e90df20562bea0fed0df185209720c4c627031234dc86f919f03fa09d6026886083fb0f6c72790df10f6180c30284b9176e13ec2808583019a1de463e81fd0e9e0a12139c5211af909763978b2904ab1ebc3898501176e3f5a114c2551e721fd43ba420ba42e17342e78d3f0029078e3f0819683c31df46814183830623dc12241d9a6ee140403d41cf976e408a0d8c2950522114a087c10f00ed06a6344865b1c85069603f807d0a46007412a41a38cfe1b120cfc0dd12b21e8a0cec0770c0906269ac8b3883031824280912e82c3111c7ef415b81b20f541128380827b2d1c7a58ead0ba1041e280810682731d2409bc3bf21dd049670a91f8823f036c99380608237116c38c41198a021632086c0d70319042637787db0e4a165c69d41078f761c6a07ec21702d1038e831887881a705fc11940d1964e31a458c409f8fbe3a22042c109210d020e3c7878d0111018e32a865105be19ac0564055926e107c028401b94de4e545504013802a024c18380ce8023087c4e9400d838606f49e98088800f003400880130036001c5898b090bbe3ec2003c01b000e004400680d300aa266457f8ac30bbe018c04184931501018e423800d0022390c50580558036001c006809f0036018c04180550cd230fc4c98a7880ab020c02a8633001a034c37d8a7e810720c402a4063803601540088013001a37c45e5886910da30fc20784270852018c53f8ae307b232e41bf40638022004c003800d1be221b4207815b108e35ec02a81171c862124327864d028615c420388790922063c031814f11c2238c46780e1018600a42fb4063802200340098df1108e35ec00d80d306a203cc07e405580aa0044003801b001a034c5248a4b0bbe43741c5405580360044003800d01a62f5c57f8f8b1581006e0088013000e00344238e431f5e3be4423801315fa00340038abf00223ebc61f8a7d1062211c0098afd001a001c55f80111f5e390c61f8a7d07b221b4207837f01660782003c00d0026211c0088e4300362bcc7d78055022e001c68c80e2800f015408b88470026006c57e8011001a3ebc57887ff000e2aa40318a7c800f26440038ae080c7015408b88470036034c7c2872318561d1c5318de115e9015600d8055108e004c0088af3001a3ebc7218eba80ab018c423801b00aa29f41e9801315fa00440068faf1c86034c4248ad10c72338448b8af510d221b4399877d14b6103c4a3837d14c641dc696846e80c7223c423801b00aa29f41e9801315fa00440068faf1c86034c4248c2b10c6298c3978747047611bc85087d310d221b43be840f02321dd202ac847001a006c578801115e6004c57e80d3148e3ebc4c88e4315a200fe1d383451e7e2a1c43682db08f2090c1c6401b8022004c00d803f15be264c589401b807e006c24a800d108e004472180d300c6021402a86331486292c4b8808280ab003401f85df01a6006c1a288470022390c5d0805501a22efc0798845099a1bcc434886d0c9a06bc216842b0ae202b2068c01b108e00340088e4301a60d1401f85df1742015406885df01a60d147dc815b01fb21142ef800d108e004472180d310da193c2078143080e117408340d195aa023628c861a80ab0214031801b007e003400980111c3619a430286031496035c271808d161601547b785011a4203341538060811b1be49798c2b074a3ed45334085807e034c00688470022390c67f40838cd2177c34a8dcb150e3b4c79a4063803600fc069800d0026211c0088df11c86177c9998a0b068a3a0c603811a807f003442380111c863ac4006801115fe006c42380d315a6062401f8b010e8e1c8c5248049051236cc55a8a64807f0034569801115fe211c0c4801b01a621243738733207630443e984992099006e423800d0022390c069801b14fe00fc0318ad31552146471a8a4880c7003400d8011108e390c6bd810c807f00340088aff108e062200dc01b0022004c2ef800d108e390c751800d0026004401f88471c86177c069897f195636ec5df80e300c620c46f88d0510d221b4327864d0f321e5c0b884cf0b2e01440464063908e00340088e4301f900fe00688470022390c069803f15aa3c645058aa9149500fe3ff85df001a004c42380111c86034c6208f5515be26245218aa9109e2b3a00dc5df01a1004e423800d0022390c069801310860d141a6815b010640c2009c343108e00340088e4301a62124009801b1af6211401f80850c2a2efc08f80ef00c628ec23486f30d1d047e7218d7b010a18545df884503464ccc505810d0cca3f8453c811b8dce3c0a086cc4115a502167218084807f0d0c423800d0022390c01f808595e62bc457086651d7500fe1a18083002200344248795108e35ec06986f30de21b9c01f8e7513f62dc201fcb0b1be62b9c4ce8b010d1635bc81b8ca301e6167200dc8490026211c008801b0106)) (q (ReplayFast.packedGroup 6 0x19ac05481970296195442183fa87df1d1c231874d0d1a1c8c3c587890dd21d2c32487690baa0a5c335806307e20fbc26c86d48c931d1c231874d0d1a1c8c3c586e90e961d8444e8fc70c9e19241fd835506a6159a327c74d0d1a1d1c231889d07da193c44c8844913b210c32583fa8bab1da432682970bca17520a3c7eb0fda1d64328814b028e0442411c49f052a0c9a287cfc7028e208a26cc7890f1602b405486e907e60fd43b08295052e052c1f082df032e139c28784d8913321841a9814c912f225c2a5864c912f2114137835307c1225639187170efe19b2448c7230f021c5a447c1c30041223633785d920f50ea638f83a90e9d1ca631887928da31ca498c8183000a1b42443c21904b91f761578c8a80030d24000419990860662330c67f1e49190623e87dc81db06e407642f9991e0be213dc05b04f51596320856487a719841e946598cb20f4a32ec65d07a5221698383d2822b04541e947f997ba0f4a2aec55d07a5055e0ab83d282bb05741e9416382c60f4a2abc55707a51ace35983d28d571aac1e946a98d520f4a353c6a707a515862b083d28d631ac41e945538aa60f4a2b1c56307a5156e2ad83d2800300043fc488388f23fd23eec3c716ad166633785988d3b19a45e540ed8d3a03b205ac89301690e6602e83988f27221c60143218e92247205cc5d90641009601280b88a6f318c29b475d8d1a1d72013c0270f251dc639c87dc805300a43b8473d804e1cf22cec0290b390f8e1e883e28117009c0454881879e3442195c47f065521be3d9944090c7212c42646638cc60f4a124c249073d217e38b874d16761b5242bc0db228918a607f862890ab10441f94853807a1aea003c00723b50e2e003838a8933001c24c43a3800e0e8a426c00725f1006e003801a9093001c8d040d1800e03422cfc0070b3d1b6600386d8810f001c043410b800e042a342c0070d09211e0038b2a9063001c904482f800e2712415c007137d20a60038c329027001c51945f3800e17ca407c0072651202600393848ff7001c94947f7800e4a3a3f0c00721991f7e0038dec8fb3001c8f847d1800e469a3dfc00725191ef600391648f77001c95747b5800e4caa1f2c00707c91e8e00392188f2b001c8cf4777800e3b923aac0071cfd18de003863687d7001c1f54753800e225a3a7c00714dd1d360038b108e97001c4d44747800e2b2a398c00711391c8e0038b1e87cf001c1f343e9800e0fa238fc00715411c5e0038b228e23001c44a46fd800e226236bc007164d1b560038adc8c7b001c31e46d3800e2bea31dc0070c751afe0038aec8d77001c54446b7800e294a356c00710991a3e00387548d17001c3a7466d800e2c6232fc0070ea5196e0038b2889e3085c9874341800e2c4459384f1000e2c4434683d30d122c9c5768679187e2f2c544834110c113c60038aed0cf23c944d487570ffe30fc434886d19ae1b0c213857710b213c437c8c328333193432981991e2918fe3cd8d9a8c73177c7b8864e8ae715cc0a741ed81ee146c0f688da8c6b001c5508c23159518ce0038aa118ce2ada317c0071ae918b61a5856685f31dd417c87728c530324843461f846205220a6c00713522adc58f814d028e159a13fc007112e09fa30dc00719562bea0e5c1cb098517de34b87d08bab0f84031c0630cce19420d8c76503621d8a16dc79b0f3a08cc0b98823188107ee29382da826307ec5bc40b7826202da2e8c3450ba9135e26b81ae8b8f438c07c45a78bb2348a2d2c5b30b4e1b722d1c9610e0d15ce46e80888ae3374403042bd837a0af22b5c0c506e5159e2a585450031157e1008faa8aa30cdc174453d8fb23a2229dcf0f011114e62ba86c5011205f4211836e860b182418285010e224e2229ac0a92125144e3d387750ee63dfc8bc450b848a07bc0048c52854f02741534503878211347dd8d7689e317d42ff883f0bba030c46880e1059a0b4438342bb85761532276c207035d13761a581ae89a7170c35d422b88620e0c1bf83cf0455131602381b3115d12e683185010e320dec30444b58c46452a258c05d0c62035c3058d870a0912661c1837f044a4cba24bc8931bb2073a160c33b05810be615782a90a7200542aa855f05f1124623f8c4a88df0cec1e784bc88cb1e6c05442ab80be0aac30185830ef1114e5e2819c88930dec30243e383ba18c41698cf3225e41bc70043df8e060d9c43543dd867641f21eccc01069e0e321ebc17b085d0f4e0038b0687971bcc0d743c3860a180438c4123824610221d5c501221e36421d2c50119390e8e3f48aec873b090c232838c872702b40f390088717208431d43438c1202cc58e434196822d72190c5450cda193218ec3db1bd10c2e1de85cf0b9a27dc476430786764ea2180c4bb105212fa16ec34b029d00ee33e803a858f06e415ec46d09390aee0d7893285730c8460542a781320e3a0e9c1d3020204fa140c0150b9a1ab423842518af617d20b7c25104a60c2c1868e3c8137026c0b7814e84ff25442c385a484fb1e0c33684ed0b8215142bf42798a961514148801882bf057c203425d84920522127c1b3125107e60fc824e8397072c25f425589ba1c4a05cc0b9018200620fecf7f0eed01661c48bd080a730a486f8053088e01643d78b390f6a036c60d80db03fa1824282801d00f6320a0fec0db070a) (ReplayFast.packedGroup 6 0xd241a288430e96185407b88d703661fa64b286d48f8b15f42bd8ca288db1e143c1808883830d1442480110e8e1b4c3a6903506960d24002874b034e070421082cb0f8a11b40de849e8f8b235407b8d6e83830d1c43086d70e961df40e087890afa13a23c4c05112b61e920e0c7ff0f29060642486d300221d1c3a687230e961e3c3c6866101c2234480686790cc2045c35d81810e3e0d440618c94830319e4096c3c10f110046002866d0382060400888610db204b436b86bf0e9a19e41a386bb078e4102096c6d910c20d1c35d83c70d7e1d342238c1b04da140c059821f025a212c36987c50aae1d62008c7e90e3e0d1435d80050cda07041e884311ac21df4008812d1b0a13f4389874f0fd61c8a3f4c1810d7e07043a6877d24421b5c33c83c70f13210c42093bf0bf221b41b186ba8b5719a44154181800a19b40e085ab10c21b641a383c70d763db406c81808b5707043a6877d23c21aec1a2834906961c7c757884b0b56488436b45ab8da61d34391874b1b96020c36a8965034d1326836807683831324002866d0f121b6438f83450d7635843a7843106a20d3c35b84950e9a1c8c3a5877d1f121b5c44887e91132070433f8083034e131c44d840707a619742d584909137057408a821f1c5a0a948cb48998d1219743f5815d193d0706391878d068a0d343a6874b10da0b840e081a28fd31c8c24a87890e3e1b641a286bb0efa3e2436b874d0cd21e341a6874b0fd221b40b882e08fd71cbc69844c98f121c7c1a286bb0db200143368d6109921d3a3f4c0ab0e99132635f874d068a1aec3be8f890dae19e41a787230f1e1e341cdc23b108617e42fa8be310da13241cd478b88c21b523c4c84b0da62124374c9350da90fbe1de8e37024a1404301884b0c790f362a08658828b41b408a40ab9086226a002c77d0df217cc44a814510c208f40558843028a001439186f90be61e2c3c486e90e9a1d2c3be87470fd6228c1a4834b0fd20d8c1af80c1004a0af424d849d01ba02241e6890317061da42a384cf07de00b45f147e98e9a1fa444c48a38efa1be42f98145113f215443048998df22262098c40b10f204c244cc8130bf901f603e81310a6d1fae43087230fd621567c486ba8fd71d1c421874d0e960d241a5846d08d61fac0b393cb01111fae3f593cb01ba022448181a70532151c5ba47e98cf600a42fd40ab81561c7c002851710a902ae0028855000e051439186f9112a17cc3c587890efa02ac44c874d0d2e176c2ee800710c21c8c3a5823b04821d3c12d81af011223fc33d8ec516ea165c2c88bb30e5e1fa43a381c30d8d1fa6444833b18d61ff2055c5db0bba1ba43f4878b0e96226412081af0155226616b81c690ab39ac39142939bf21c7a11ec8891b4107de3748293040e08f40fb482387f61da40a185410cc51fb63a58197010e02a41038cc48eff0a5414b80868dff1acc3588014883317643328ca70da90de638f847310aa1d1a0a3cc9b07e505163be87230efe1e243c586f90be6225400283790dd21d343a580070fda1c7c2398845028a0d640a387472186106437f82b704b6241c04484130386208c1f946ff852e226220cc6ff1b2611520a2c71f0dd200ac23988450f161e243a586bb113e096c0448419198a35cc1f986ff028a0a545f7877b0da9227e3748297113b081c44cc24103ed1fb637c85f30e461e2c002877d0f1222541bc85d48eb70ecc35b46478e960adc12d891301122e8c1dc8f1c8bab2e8428bc5d70a910de61a386bb028e0d4c1f686d906aa0de426cc84b10910fe633d8dc086f31d1c00cc84b00310b5e39986d480331d343a586d3187640d428d8018828f222428b40058df222542f98c290009018e031864b0c8e1752031c3f90ec20a5c03140058df217cc35f87230f161e243be800510f6103c0a3886105ae182460786510ae61c7a16bc74710c2118c39180070dd21d642a0866b0ed2180c14a829705ae197430e84d885af062c430840f0e96050c9238d291ae60fd43df818f03561c7c1aa8379073e08c44258be305ae1b4a3acc65925b60f4a335cf071a9e4d2c32e4651a7e20f4a0a3c87b081e1c8c7c481470d6e18b426c464f8d761c7c42690b68c93001c6a0462d8e8e1ba437c874d0e96189c30186d5181e196435886b3002a0bac399884b04d61fec42683ef0939051e3a381470ff615ce42584d98da607a6003814b9a821b520a3c6bb17e21d32002c6f90be61c8c3c587890e9a1df40a38007000a052c3a6868d0e8e11ac43086e903d2136436a8d410a93212c36944d99f12000638f87470e961aec4268ccd000200dc16ec2df015907a63a38cd70e99052e34688610e461d2c3358f8901c202b435d88e30cd61ba40a5864517fe18b4422414b80d21da414982df00c60b744224005800e1be42f9814710c21d343a387230f161e24374874b0efa052c2a4876909b219ac43d8f8901c2037420786bb11a2240c14c8005069207a41b683730762031226cc7230d1a1524035874b0c9a194426c85e7038615ca26cc68d0d8e0fc62dc86d48297051c430874d0d1a1d1c37c85f30e461e2c3c4877f0e961df40a5881a87df070c0de811082971d1c3a5866b10f63e2406e80a9081e1aec485819708da06f415e849f0eee0c9a0a3c74708c61d34391878b0f121d2c1f7868d0fd61fb43ad8759028e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c336877d018e0e1c757817b10c21b5443d910b0a023b543698c110e5e1c4a0bdc74708c61b5c3a6874b0efa21ec439840f0e620fd41f987ff052a0b1436a817b0aee16e43c48173103505ee4f486c30afa1e22063c6d70e8e19b43a6874b0efa1c7c3fd80c710c2276c3a7815b0d76213445c903906ae00dc208839d21321c74050824109360fcc3b088730e621ffc3c483270daa15dc482877b02ce1a5c2d040c78ff61b5c3a3866d0e9a1d2c3be8847220e1aec4268731006e42643ff87890ad2443205ec6d50e9a1d2c36989651da60f82010c09d0dae0014336874d0efa02f435d884710e62184398866d00421d1c23181c5093a104c4b580c6817b1d1c3a681c5013a1b5c3918011000a19b43a583b102f607c443089b3017a2fc422e80070dde080c6278788840715a41db8f12817b027436b81f110c21c8c002866d02f61d1c3a580bd059507c63a381c19e761d320bdc7470e9a1ffc39891071e762182063c7ff0e96031c1688788818f1d1c336802118e502763a380050cda17ac008874d0e461d2c3be88910f1e1e3406388670cd219fc05688cf11de05ec0e281c10d76008424e87fb02721d3c04e86d48383045c3a3874d038a0ec40f880b30c0a18f40e0849c83e321fc3a3417b8e8e17ac391866d0d6e05ec35d86ef108a00f44308b49202e0dcc1b7871f04021ddc836821303ca033408a8202818f1d1c002866d018e1adc0bd8c3f0d7505ee36a872302b61d3c003873b0dde30448b786d281ef1fec1d48b58818f1c8c4488747000a19b42f5874d0e961df40e281f106b2008443684290daa027405dcc150e9d02763c7878d015a233c02280c68043045c3a38635076a04e43a74011800a1c8c00880f70d6e05ec3a7809d01760bc43a3874d038a19b43a5802108c611ac4308847017a1b5c3c784170d8900861ac85eb0e8e0ed43a681c50cda1d2c18b8861108e02f436b87810f1e21b421480ad00a2233c49f80c7008a008218bc74d038a1d2c4b5831685e303dc35b80110e8e05ec3a780050e9a1d2c2be82f110c2118c18bc3b5038a26cc7018fa5093a104c3c442f1800a19b407b857d01761adc008874702f61d3c1da874d0e461d2c42386d70f1e219c33f80890e8e071424e82c708d6059c34b83f10d9102ee0bd874f00221d1c3a680f70d6e071442087230e961df435d804d06920d2c43080bd0176099e207842510f61b5a05dc3b50fca1274163846b1366128c13380bb015a02240d788fb02ce0a642a3876884cf049c133837485971084211878883e31aec0c0cc3f0e8d02f63be85690f1a443436b409d81ee1adc008874702f61d3c1da874d038a001435f809d0d7602fc4d980bd0afa15ec2ff40bd8e9a1d1c8068180813b00443be809d11221cc443986d6813b1ffc07b86bf0d6e00443a3817b0e9e0ed43a681c5108600143a5809d093a0b444b584a1062e02f41fc8788817b19e420b8cd6813b00141ac80f70d7e05ec3a780110e8e1d3435b87230e961df423188611f121b5c234846310861e3433c91950bf202f404e80830e422314491800903e227d427b417b80221d1c42180050cda1d343be817b11221d2416586bf201a19e435d8225197e1c6a165c0050cda05ec448877d182a0014336817b11221d2400882570e8e03dc35b87230efa1aec3fb83b11826088c16580610a021c4a165c78d0f1e1e043a686b7038a1d2c0b580dd12160bc20bdc0f700220014336877d0dae05ec16588610db20d1c35d822526a60f0c8a4844c85971d1c88388470e621adc35d83b10e9221ec8858501068505ee00286d700221d1c07b86b70cda1df435f817b0d760d1c1d880bf10c20b2c1008bd910f50b2e609879484a304541e9417b81ee1afc00286d700221d1c3a686b7038a210c336874b0efa08947c488610db2118c01893530166103c226849f0ad217e4165867b10e61e243ff873081ef03dc42586d30e9a03dc1c38eaf0dd104f662086d4825b0e9428140f781ee1afc0088747000a19b4391877d0e3e1b641a2834f06a21aec0ad80d9108e1b5c448878f0f1a1b5437e813d22d604b209ec50117c21c3c113813c825b1d343a586d3109219840568965035d03de0088841000a1d34391874b0efa03dc09686d702f615f4332867b10f621cc39880070ffe1e240e082c5081e1d1c3b490990a820f4c0a183f710c210f4431417b800a04b436b80f700221d1c128817b0382210c2fc909907420d7c35d9427087a0f0642586d884a3210c12843b7851e442c202417b8dae045c3a3874d0efa07040c084a510861d2c3d2878912b2256c4ab8911038624f448d85f90bea40d4010817b0d321a5c272849d093e065c0198317076d060636b88430e9a1d2c3be834707361ffc0c0439b8f2a21820e0c84b0ff506069e58788825b00443a380050e9a1c8c3c7878d0cf230fc3a686790cda1c8c35d812d030221b43a7840f16e5060638f834f073503de08b818101ee1aec00280110dae212436988430efa18547c480e70e9a1b4c3e286d7109217ac3a3877d10c21b6423183c1206a0704252c7ff0e6221ca0e0c6d70e8e19b43a587170f12253416582d10c6e380460b849e81ef001442486d300221d1c421874d0e461d2c81a81c11272254c23687c50f4a03dc30985930b9214a425285fb0d820d7c4d940f790921b4c3a686cd0696) (ReplayFast.packedGroup 6 0xb160178656842702ec35d886104260ad601e86d6842700143be901e82db304c33640bb800a02ec2f99121112902ee430877d02da03dc05d419d828619720b6c71f10c21d1c22f86d9004e1afc00287230efa224436b86ef07462024353887b185a197207bc80f0e8d009e109816d004e019436a871f000a1df407b86d9182a1d3c15a821f25a61adc14486d30c463dbc0ce42b5982a0f9421c843b1c5903de109877d00ca009c07b816c852b203c3a740f78e8e1c7c60a80f70e9d084e391877d000a0194013816d203e1b5c3a386bb0fee213438f83450f1e1be43a584692192405c56381e7093a2d640ba821311de1c820b6c0270e8e019438f80050efa224436b87fb052a180c280938900ca1df401388910dae001439187170ff61c7c3a382950c0614043c187850df21aec42690c90c0a02cc43d86bb0e96103c885849d09361efc1ba832302da0e4a14ac6230c621b4c35b940d0122227a013c065000a009c143c891186e1b5a013c065004e4524013877d00ca0ad400282870e3235e4305428791261c7c14386b707c60c1c38c86bb0e9e08047688b92850f181c059811f0d760d141d3871904020dc2013c77d00ca0ad436a871f000a1c8c31186310da61adc14a8c770dae1e347a982c518ee1b5c42185e10bc618240598027023e1aea013c3a71b8a0dc41008027050d0a56449830910e61b5c14a82c5907e188c36988931ec60b12184c6310d6e188c7a986d2858b0b043a741b383661b5a143c2870e9d0ad603280050efa0ad436a871f0e460c24162828791260c1c3a4833b129601243fe830d050d0c2628088930e1e0c2419d894b06421ff41878dae86131c7c39182c593aa1d3a15ac00500ca14041d786d7052b443c89781b390a62182032c0050efa17cc80f8894809f3a0c36940218e920cec032871280230dfc1c1822507d500363a6874b0da62124781400580421afc00880050cda1d34391877d000e0f0c1f8800d009e0bc408986d70dfa224433c81b3066232dc0a841b38e9a1afc003872305e219b41f881130dae0a543a486790dfa1ff419b82b5196e06ca14ac66d048f1d246ae41b390da19b43fb822526a63c7a0a8c7490ffa20d418783090809044e37791070e621d246ae81130dfe0cc40a3887b07a6442c2a085810ed220dc147830f0819051e08a887b091a442a089c7491aba197408a82550cb1013e3be800d24420014336801100420f0c39186bf05e200346b086bb092a095c003874d0dae0b2c33c878d0f1e1e043a58ba1214a020c390825b126209043a58d9317c61d14296852b0bfe1b0c36580bf0d322142006c0050cda004401083c307e21afc3a6872310c2044c38f800d028e1bbc3be802b108a3cb4239874d0e9621cc44487170f0a1e0c74b8d7307e60a5414b825b035e11b419e867b02da0542006c8610e3e11cc12b86ef0e9a1d2c3be8747048e2194796884500560fdc64d84731ae60fcc0278295058a0a5c3c181af001a0cf40a8c6970b7a1b1a089c861000a19b4008802107860fc412b87230dde1afc3a6874b070e044c3a384631e5a21142ee824710ca05441f983f5009e0a5416282970f0606cc00688f5093e09144018c4882a3103c208942d0d75013e2ee83f307ea0a54162829704b606bc482895311c20c9c3d2849f009e06f40a843f790ca1df42be867b10e621ec398840f0ffe0fcc1628788848f1b5c33c883082272184002866d002200841e183f10e46001c35f874d0226051e36b88910cf200e43dd41138d7e1df424a838704ae1bbc3a6887311121c5c3c28783174217742ed8247059e1aec32382970ed2051c23b84750226165c5d9880310bd044e0898087126e27aa123c6ef0d121a6434b82470efe208a123c6970d321bbc23a8247010e243c4f543f187461c8a031c74f0e3e1fec11d806287871c8c01086bf0022175404e42f19d721b4a04ec74f0e3e0d7c39140638e3e1d1c1d4838c80430044002866d0e461df401080630dae224404e8861000e0bc436a872f0e9208fc3a786d3076f34c416543738e3e0d7e698873b0da90bc636b82f10e9e013464f8e3707420d7c1de871e86bf11cc5ac42f18072214a11fc6ef18221cec01e874f00721aea04ec0630dae224401080050cda00443a68723000e027417886d3109208fc8f08d610d6e1d3c1af83ef0e3d0d7e11d936c847f1e043a586bb1b962e84041872111e61424349893106861d3c11f87450a322f8c30c82310482039c5e4871e847f1bbc6248d93272e08fc28543438dde0c5e47886d485e31b5c30683170e9e0bc436a43178dde0fb42f5874b0efa00e43a486bb0406357404b88450dde1e343c78dcb0106038447d85e909aa13444da42f18e761bbc178409d8dde1b5c3a68ba1099a177c2f386d3013a1d3c36a873b05e3334c165c84b0e3d0276334886d081e19b43a5877d00721d2435d8dcb0106069c0f282030daa027435b86271a95080e27f8712813b19a4346874b007e1b1438f81b708fa444a031c0210efa488401080050cda1c8c3be806310e6222443d8717088e2edc28086090c06027435b8ed503e31b540bdcfa30da5027608b8fe3013a1972031c74d0d1a1c8c3f286ef10c20084008874b0efa30a443d8717081e1e143c180631741031e23086d2813b187431e4021800a1c8c008809d0042001c3a686ef0d6e)) (q (ReplayFast.packedGroup 6 0x43e03a80050be60a940ea81010d7e04c44498511006621840098081056a1aec1de91f708de41cc0fc821f021e0e7a03ac7230efa001415286ef02021afc09888930daa12dc03a86db107a485c311872f0fa630443694075800a004c2e6884b00e90a9608086bf02620014449803300261df437086df092e173431185f300ea224c37085cd13ee173c260833301e10406080877d000a04c4009803310c217ac15286bb0616212c3ef42a5912621f415a41018026212c08041cf8092092c3fe41018bd604c400280750b9a1f7a03ac0750da604c4002889300261afc0198101088e0c2c89785f30a021b5437081d50c121184923865c82031aec01988610efa001408081cf0569040680f906a80eb17ac0988013000a01d435d830b0fbd01d603a803310c101d61ac86d3081e004c4fb8131000a224c3be83ed068e0a942f980750d6e07741e385b520ae0ce400a8459020223040da407580ea23ac3a4874e854b17ac2078893176e173c37086db03ba0e2c35b88eb0e9d04c600288930efa04c443985f28263001461b801302621d243a7884b000e0a8e36a87230dde08f647886d28263004c3be8005112608f436b8131002a0ccc41e830b0d7600cc150c03d10c108f62e685b3106504c635586af004d03c6449887d0dae2184078813113ed03c6430889310fa1b5c078801502631734686812510a503c644981d5097e0ef44294033800a224c009877d08fa08f42f98007006604c4085915f080a0574078806106720a8410580150b6616b432c40f181e21c8a098c723221e03c604e874f109602ee1a186d2813b224c16040338026212c013c78b0da5004e38f80bb002600cc00380271ac21d3c11d87230daa1cec9024083892212fa013c71f0d7603c40098005017600cc61b86d7000e1c8c44880270d7e027422e8083026226ec35b42598e920cf20e4c1630d561972098c89303ba03a409880150d56042c37085cf221d04c636a81dd11260ccc15182d317e618ac3978ce50da503a62e686a90dc1020e078871f013a11ec23c845d0d76004c00280bb006630dc36b889111261c8c3a5877d081e10b404181670b1e03a40ee90ff002a042e0b1840681d3224c0748015061a07541f484be81d30ccc25e815107d102763be80050176004c01980f1186e1b5c448812f0e3e1aec1a28723004e1afc3a5810b081e10b41c680831e5a0e3c04e86b7199e03a40f381a6813b224c183809c825f1aec449871f00360e9c3a4833b0d6e3794248882082170d144498c370dae1e343c789bb06de1adc0ee812f199a175c08586d30d4e1b7a097c6f5061100ce00980bb0efa17cc11e8894802702ec00280130be6440c44a40138e3e004c35d8345109a1fec3a387230176009c35f80050e961df437c80330dae440c13387170f0a1e0c1c68f2d1e360b12019c6bb068a1d1c3a5878f0f1a1fdc86490171e5a00bc060865680271df400280bb01e23e242f986d70e8e1c8c01386bf0e3e1d2c00985d70da61a9c32e8659000e42b4041825b03ca364c08a872f04a9004e3be8005017603c47c486d7112217cc019801301660e0c857822704b204c2019c7230efa001405d80f11f121b5c3c788910be60fb401386bf0e3e1d2c20790630b9e04bc0e489670b1a00cc2ab8ba110da04541a78683081a19740418bdf053323ec109c2eb05310726391858309fa0f4c08a80cf19e208c43978c48825f418c2e7828f080200cc2c183d280671c8c2c680070a821bbc3b440138efa001405d80f11f121b5c44885f30e46009c35f871f0e960724341872100260a3c00386ef174200cc263812f0ed215041e9412f8806057408a8163043e42bc04a8d9d054a429c1be9355025e01842e586a90db9004e38f874b080a14dc205808f002604542638033174107263be8005017603c47c486d7112217cc10981c9080a14dc205808f002609660ae811500c2155c2e784fd0b1907263be80bb1f120a3c07886d70e8e1c8c01386bf0e3e1d2c0e442138efa02ec0788f890dae22442f987470e46009c35f871f0e960b5411382e9051e072600386ef174221b41a783510852020c2fe87690a12069c2a3856c81e302ec01386bf0e3e001435c87230e961df410986d708261d1c19687170ff621542ec8a8d0f061e141a287d921920d5c4228ed91e36009423680a906e2069c474808b04b203c407481c8865b02ec10986d72206001216ac2d5065a3c7a209c0bb04261b5c002877d086e408a1fcc89307ef18ac36f4213842602721afc35f0e9d0fc600786b68787333435d430d8e92224c19d81d517e62eea109c8910c4a009c35f87230e3e1df43778def182a1aea05dc723061a1b5c3c6878f0db2218401386bf0e3e1d2c239821301761c8c1d7c6d917410cc6698874e850f410c3a740bb800a009c35f85d70da61a9c430871f08e60c3436b85f3050e02ec36c87230e961df432c865d02860ebc198816b01063f2412d433190c234a419843af8b9e160c23887130d6e1d2467e874e866311cc19883210c421d3c3158393a0861ada19ec7eb0e9d0cde1d386b68663137c726430d8efa001405d8287112621ca143c0bb112a0a1c00243098dee0092109c5d91e5a211437b875f07c20fea05dc6d910c2009c35f871f0e461d2c3a3845f01761aec42684110426225438b86f90f0a1e0c1c68f2d1e3a) (ReplayFast.packedGroup 6 0x4c4c00a86ab0cb1011e36b86d50e2e1aec03c810b109a006c3a685c503461b4c02381b70d121a340f1803d10c21b2c38b86d50b8a19e435f81f70e5e048432d43099a0a1c8a104cdcb0151078e34c868d0d121c5c3e992cf03c61dcc2b0855b041233b443082f90922397a104c74b0cfe19f432e80a905f21e648658860836f1c5c36a874d0b8a1b5c36386790d7e1c5c36a874d0b8a1b5c01e8861036e1f6c0fbc627100a36c440580130cda0c4c7b78ed5020a140406b80cd00c2443c72c41e38fc6078a023c6d30e9a1b5c6e5874d0dae1c5c3a58117092a011c35e869910d21e5c3cc8850808f1b5c38b84951d261c5c36a874d0b8a1d2c08b8257008e06de38b86d50e9a1714397865b0d8619e435f8627040618146ae80cc83471c5c0ced00f0da9011e6688ecf015202b433c8851115e241c4918069008e0c941048dcc83131dcc0cd855b00c104861018d5d054902d60ce8d7280f302d403c866d0daa1df437380f58e661c0205ac01b021601e405a884d09c620a407a889303ba18c409082d31d22018207ac84d0036042c03c80b50d7620a436a866d09c6062436b877d01ea189c7488dd71d020c0207ac8490da6213400d810b00f202d438f86bb068a1d3436a866d09ce13bc0c486d70e961df407a81b703ae068c3648dd70a5e1c8c7408be9108a02b42f184ed0e0503d6426810b00f219b405a801b03121aec36a86d70e9a1c7c1a2884906121b4c27384ef0e961df408b849510d636ec19f842b085a104c07a80f3015a02246eb8851035e1c8c39f81f702cd0c263be852b0a52434c36481b70826375c74083de86031ccc1ef418986762f94444831c82171c7c19b86ba816b0c0403c865b0cda1df44268309107e0cbc05a818910521c0205ac6d50e2e213400d807906020cbc05a874d0cb61df49678c56816b077431580b502150cbe184883f00f2196c35d866d0efa0f7c36b430980f21f44426830100f2196c36a871f0d760d14336877d108a3a040c486bf10520c2205ac7b701690c261b58cc6810f03d4079808686031b4c38b87db00f2052c336418d8b762e7a085c1dd02161f1a0aacc79108a321c43590951b9617840288367124e13d4383410b911604843e58589061103260ae8d99031a03242b183d2816b222c18483990b120182041c7c903ae10d41804079816a1c7c00d884d07421aec1d380790f721f2436b86b70846075c19d877d1c1901e638f86bb074e1adc05a877d003621341d0807902161c4404181d103ae00547ba832f0dae21ac3de840f092212f2041c07902161c4436b86bb016a1df442683a1007a21ac430840f0105042e03c86d70e3e1aec1d386b7016a1df400d884d074207740858015065e043601e886b10c2103c23f84ba821701e436b877d1afe213400d871f016a1aec1d386b700f21b5c21181dd0efa0e8492e810d1eea01842c587bd0216423c22f86be821b213435d80b500f21b5c211877d0e3e1aec1d386b7109a077401e886102aa042c086841a8847124415040798e3e1aec1d386b7016a006c42683a117861f0c225842311164ea419780150ba601e2211c7af259e1c5c3be874d05cf422436a4121866a0b9c9d440b58daa1aec090877d016a3dd43d784230dad07fe0ff86c68847366c2b0803d060e218205ac121016a4b3c211446b98f21afa211c7170efa4222090c0b50e3e006c42683a10e2e1aec3a683a70d6e108c5e18f750dae1c8c96781210d7e11ac377877d10d21d8c33783cc82431c5c31886d50e6e452c090870b0c05048619a8121137911ae84886a888bf18c430144238e9a213405a877d00ba016c61b8422882f1d2c23084a90d52158420b408d8d36177c046431d88960c72211c7cd08461b5a22cc2f70d7d108e02d8422884b158432c44238e3e1aec1d386b7073e0bdc20dd08f0d7d02d63be871f0036213419d87490f721f243d3841b0d761d341d380b50d6d106e391884d0e3e1aec36b83a70d6e075c6cd84130d62001c3778763007a150420bc66302ba2182209c6d310d6103c1b4841b1926218435f815d0219100e0ae865c873f15841c5c6a90cb10dc68a580d71eed0cf6219843522950cb62ad8658861b224c5db844b086e2f942e7848f22b637d424b430991161b92183c15d07a50bae39c874e85ab1244203429f955e148c2e980151a121882067c07706ee033c14f914a80eb146c0d34013802601d4162c71705831b4c15ac6d502733e8c39140bb932e1ada032cfed0d6d004e009884b0efa0014009803300ca02ec16086bf0da61b5428c8689203e1b5c39186ef000e23c4672874f0e5e04e46ae82b50406218423086190d52045407384871932421a160c6d301761a2412accbb0da902ee391877d000a00cc032901f000e095405d874e84ab1df436b82b510c21d2436b8d5d182a1fdc160820304aa1afc4c1865885831b54369846105490ad63a4803d1d521aea152c1150cb9046608c86d2843f08f436a41f99ffe1afa05cc5d90172225a098c5d90e96225c13788610286102a08ccfa10da904066ac886081e320a42fa40759096004a019c1010d7e04c400280130efa00cc1528075090627dc25384af0b9a31dc90b85f30b5a04640784075800a1df480f8074821f188c06340758026212c03a8005054a0754449803310c2004c0878015066612f415a83bd0d75))) (q (q (ReplayFast.packedGroup 6 0x10f424e82bd10c2070c0d8865085f3448417c43058e821b52180ccd70d6d0be617c86d305ee07a60f4866c85f31d1c17b80af0e9a1c7c23480130e4619b48b786b7038a1274207887b17ca036c30486d509c61ccc70842f785de1c7c3a382f725a61adc17c86d318a21b6421e8f890fce2f0a17ccf770c46036c3018bc3167d0bde3a380af0e9a211c398886110ee103c2268c73074a1ada177c7b927120c1443d805d00be0dec71642dd902243ea142c877035b2f9439840af815e0a1436940af8daa02bc3a382dd08c206b216ec12d0d6e0ed43a78031044a50b406d8e2b08990a9e2ab8076850b212c05741ad8c1a19b43a383a1035a036c06c86b7076a1d3c14291210e2e0a9c3ac8541032a1c8c777855b08990a9e06d843d27623e2443b810b00c2161427d91630cb10a1606c863d0fc2303c3ac83d327620f247c441ad8c1a1b5433683a106fe1814304844d181e162c1e9865910e606b43678e9f0ee61922057c635050a03648b78609181e1b4c16e82a712fe02bc1e942dd81ce0a9e1d08635054e0a6c06c871f10c23db4207844d1ae6050c30484fb0702085c84342a7887a3db214dc3a90e8d0a1631a8b7702b60ea213cc1dd0c620b4a0dfc1bf0915098e1218fe307a619742c191628487181430486cf0b061962062c2a7018908be0308605031621ea109c75700261d2c3b182790ec906965c386be817302e414880e482e31afc6af86d481e303c435f413b8d0e03844a4412188620e0c1bf83cf045d04368b9863b0dc9042e892807680f331f43ac838480b30be459b404782ba07dc71381148037006c3e986d5034a043409d88490da6011c38f401b8daa0694086813b10921b4c38f801b000e011e28c81710c31006e09d884d008e1b5408688490da601e4085871f00361464090872f0e9219b402c8618834b04ec36a883f021a212462086d28277213402383a10036042c1ee81dd009e208418686d70d7604ec0d2417187121cb209dc89320d603a4248404f821a2134023804f0dae147439186ef0da6177c097c3c30e3d013e086884d008e1ffc38f86bb0216045c24a885310c2013c097874d0cd21b4c34d85df0e961a543ae8d9b1b962a1c01a879b1e6904be02380790216006c42683a107ba208409783fd0922398c740404f8e3e1aec1a2804f021b006c426804706761aec03c810b0742043428e86d702e20f7409d92170b9e069688782a0827718ac41083dd067620443f98acd0d5e120409d862108e241ac6bc81a510320a120b8c3a1109a006c0858079008e043428e87570daa0cec35d871f0e9a05c4090872f0e9219b40da807903ee2134023851d0dae1aec085803d10c2323c07f8115210e02cc06686bf10522f020fbc5630ee507963f88b5a836b1b5c3a58ab10dce42540da879d041e1c0a0dac3450dce21147dc80dd015a06d448182df0fe2074614e889c836b06d46cd41218676048441b41b58dce1ccc3cd88451b260b720b8c51d0e9a1b5c40887f3007a07440818861092212ec2078171036a16ac0b141718e9a1b5c2d586b28243147436b833b0d763dfc090805d0b960a8419d84911c4a204440e8bae82433dfc7a5881d0ee5043635d812110c200f4023884d0dae22240864121808e213409089250dad04860038047109a00cc39186d50d7601e438f801b02e219b43a48121025e1d32090c1710cda0fb4377860d068a1d2c6cd88451c92372c01d886918f21d9407080dd02423d9448182130dfd048633c81210d7d05c63778300829f211496b85fc8143103c3284047808e1c5c03c884d029e222c3a680a1073505962b0849081831f6c39b85c526862cec10a8171184a364c060816516c613a4262853e82e31f6c39b8c250bf220fc668869900d1028636a85c50fb61cdc432871f0d760d143a5801b04ae213424a8473100a004c3ab80531b262cec9a180a10d7e0fec1f9817106d2059433b8b630bfd05962ca8165033d053e023810d80f221ca050c80510164d0c00982ed064a1d5c47e829a80d3364c393872504861dea023c7170fb61b5438b87370142011c36b86d50e2e1aec3e88e930216213436b86bb00f2006c1d0803d10c201a44028013036e078c337845880d31b5c35d803d10c2042c42681dd00f21c7c00d83a10b6e16ec2e081f704c619bc35f86311bd61b74034801303c60bda034c6890c621d2c07088e3015a00f40ee834504ae125440383130b2a0434034847905de2abc1ca86d301ce177c0798e832276053c066865503ca135a131c74b00a224dc35c86d70e3e1aec1a280790216006c12b884d092a0e840db82330e46004c796914f0a9a1654176876683ef10b433a886b036e004a050c0470daa028436b871703ee200443441f78e2e07dc2e085bb0dae1c7c35d83450e96098c682882b085610b405680511b26133449b82df1749098e38b81f70b6e042c42681dd0d121a6c369862b0db907de35d86d719da2184085884d00f2006c1d081b70611028638f86bb0dae042c42680470daa1c5c03c801b07421cdc676886103ba095c4028013036e0284131886c8143201467688610f021e643cb83450e96125422e849110da163c21680ad00a2202c49b859505de0e5441684cd05be06bc2a780a10ca5078e19a843305524e4a0dbc1dd073e12440db843324b906de0ee81a30ab6443c06480608347) (ReplayFast.packedGroup 6 0xd1c00386ef11721d8c42281430a82192c1e940378e461b5400e80af0002441c39887b9000e03ec0898133009e007400091070e62001c00987230dde1d3436a87b902261d8c07d80af0d761d241018d5d012e212c3a3874b0ff61c7c81c8037068a0904809856682270074000800701f61c8c08981338e9e1cec1db40fb8e461bbc00986d3109231042ef8c1111e21d8c397874f0a82080c6ae825081330d2426e409182ba101a02bc0fb0e621ea443d80f3221500060008057015e024404c804f9096013a04cc5eb015e183400e874d10961a343a3886108c61aec208871f0c9e3cec710850f0132031438e85c68123000402b80af003a024435b87470d7607044304091820a3b54047cc0f0eb1000602b884b00ae02bc04781330cda02443138117003a1d3435d86d501f61cc43d4801b0e3e1fec1a280010ad2442c11782a90dce1ccc76e8cdf0e9e08042a8400180361d1c35d871f068a404c2f586e70001024600e874d015e1aec04886d48267023c02b80af003a17ac36a866d00261c8c740874d0266045c42586bb0e8e006c38f87fb068a404c00084ef0a8a16fc333857e8267023c00e874d015e1aec36a805701231adc4258747038a0ec4346874b0e3e1fec1a28e2101d62e14210873f0a7212846d58166811f007402b80af011e1acc37f81330d1221943a587470daa1aec33680130e463a043a6813501221ada09ac0af0d76041476a80d709c606b4383840f2216083c2b4862c812317ac1d881c50d9204d409380b304be182404884e3041e1c1a09ac5330a623842099c0fb055e1cc416e87a90ab64432048c6c50aea04ea047c0910cba1964313827680af015c0b580af0d761b4c3368e7110c1015e0d8816b011e0074057909d0f5221ec02b84511aae0b64171822d0c12180c31e8133026a2d4c40b828d04e905ae04781b10f5221ec88580f30da600743a689930da903ce2ad83d3008f011c0b18810811f196c00e8731011e21dc439877d167205ac02b818b030a182460781a90e961d1c36a87170da61d342e28dbb0d86199c28a408f803a196c36a87170cda1c8c770874c803b023c31187930039023e00e8729003a2094057801d22064da43a386bb0da621847408347082203cc7418609181e440c05783d303ea407c0c287c108a1007600e884b011d03ce35d80b310fe1ada047c0af0e8e023c36986d508c2218423186bb08221b4c38b86d50f7e050c32e86891fa9023e36986d5029a03cc230808e829b1b4c096c7170daa40ac33640f38c623d32047d107037e3f5c43d826302ba2f0a02bc18b030a00be3048c0f07a500760178729003900be05786bb0e8e00743fd801b0c621c7c01780570d76218420883451b4e450202bc6311b0e015c36981051daa3d3406b80cd011e141202bc71f0e8e18c4057801b00ae3f5c8a4910a80af03ec3188d870d760d143a581170bd619b42588eef1672103c88580571d06388437580f30ba20dbc0ba849c805f0d1438b872300260e34809818d025a218420888b9005e053469d418d8e46004c0c68ed51e9a138c32d82859c2219b20c6c723071e004c36989ad1e9a0632121cca90e9d063638b86d50cb619b40c6853d07b2021a116cc0f0ef1064e353809199821962047c2b10555015e2ad824320ce033200ec0af003a015c3a3871f0d6e1aec85886d280af188c3c9401d815e1fec0488f770c463f8c00e80570d761adc38f8b850e8d015e05786bb0e8e103c208808f10c1007630180af0d761adc38f874707ce007443d840f1709007635d871f0092006c814801d045a1a2c02b81930e9d024605786bb0e3e1adc04886d2811f188c30185011ede39ec0478879053d09de7f193ac84c719740ef9162837f442c1318b6d1e2e2eac1e941b9837206fa096c12d0c09077e1e98f070cb906b643b81ad10f5070e1428f88825b1d643358602817b15741c540af815e1d1c05e812d2096070c207843d089a077c438904b04ee212c36986d508c2156c3ac824284ef21843a68c730d6e399c06c8609181e31f20e1c0bd13421adc09687470daa070c38b8eef01b60e0c1bf8201077e09dc3a741c38f5221ea096c747017a04b40e181df057f15cc33641df889a10f43e185010237046c30441c383be3a04336871700261c8c32d8943038507a6229806083bf4b3c38b8013285a064611b874e825b448405e819101b204b408281b183d21b4a0c8c74d0e8e02bc35b81b103221cc443b41c38e9e34049a941918e9a1d1c35b80af032206c6207843d18e621820c8c2ef017a21ec3e08be501b6215c1c1837f003a3e4a05ec19125a61adc0d8904b032202f417b871f0386036c7778b39087a113422d81df0da603bc4bf855b0eb1077e311860308a6303c3b98cdd2612077c2d241c39eee1b4c077897f0c0a18243678c0f0cb1064605e81b10e62412a05ec1b10eae1d1c05793690f521fec17c80d90e9a1c7c7c4887b020a1b64430840f0da6212464680f3071a35cc1f9849d093607bc0e182bf017a064217cc1b126d21d343d48747015e1adc7c4887b223e21820d8c72305ee19b43a382f90e2e06540d892d30a821c7c35b830d0da63144421861b0d121a6c32c430d80261c8c33683098c46180c271865b1c2106c617c92cf05ee19b438b87230e3e1d1c0ca854100263a04057873110ee1d34234874b081e)) (q (ReplayFast.packedGroup 6 0x19b43a387ff0022000437384d9015615a442586bf0e9a1d2c36988090bae30ec86e8f4706aa0d4c28d800b127e172436686c9038a1afc3a6874b0da620242eb8c3b0c2a0d541a981ec815700dc0558004803319b400086bf0e8e00143ab87fb0e3e006435d801b068a0284430841106f21b9c6578f1b202635cc01593f4814300dc00287a901e60014469803680331c7c01b80050f52006443080ab0ab6028443d40ab8f524e22031c7a9008e03cc3e7910b080e102c24482a9002a01842b0830680331ea47c440058e46004400080050d7e1d343a3874b00321a3433285d900c61aec00380b9174202c409740638d7e17643a686650d1a1c8c00386ef01722e840558861028610f455587648033004400080050e8e03e403188610e461afc00386ef0eca0a5c14880191086175200cc4d90d7e1d3442283550032007e33b801e80c703e439180110002001435f874d0e96018c37c816b0d76001c42586ef0da6212417885d718823d1c30987630a362e0404c8ca3126619dc2a640f98e8e00dc03187b90df2004407c88610db2051c35d801b009a10441b6820102d9051e07c886100c600dc3a387b9182a0a5207cc063006e1c8c38f82590e8e05ac35d90c901f208ec3a740f98f7235740a380f910f505ae03180370f723e22097c5d90c9a026c2a5809911c1026e2ec809a81f3103c65781df1d95018e03180bb800200443a680a38d7e106433640638e46004400080051d02001c35f80a310860bc4336884b00021afc2ee85d7108600443a687470e9600dc3ff87fb0e3e018c86180e50176045c09786bb00360d5c81c839d04820adc46b890701f206f4021412f8bba1d2c3ff835902d62184148829708aa0adc5c7870712761ccc27985ed111e00a205dc71f10861d1c3a586b70c6a07141c6839d0086090415b89068147001c3368e810e46004400080050d7e028c097800100221afc00287231d0219b400380a31096211436c80e5087a0a3c205815d0175028e3a6874b0da621241788cad1e8e028c7258eb301ca1d8c28d81f30575032e0658380825f212c097416b87aa44ca04dc5f9013609ba01bc0110e6200dc75a81850cda05ac00086bf0e2e00443a68beb11621b520c2c65b0cda05ac00086bf0e2e00443a68747006e1cc4344868d0d2e1a6482586bb030a21841968403221600dc00887311ba906163738463068e104442285db0bba07345f583f31e1e0bd43f6416b8fb61c5a04fc273002900de00887470e9a1c5c0098723259e0b0430680e51a7605ac1c38183046e315c08485f1013e339c0f784cf006d05ae009871700224b3c39180010d7e0b0430686ef0e9a1d2c38f802b02d6060e39b86d482d71bbc62b810919ce150c6c9824e826b10f443a40bb802210f40e1401180224da405d4133841e15e205dc0110026000435f86d51abe209433640b98bb21c8c37780130e9602e4422867106a60d54109404389420b2424e40378a3e091447c892c80230004008874702661ebc02186d3006e218423180bb0d760d1c20883f3051e212c3bc871f2522157c65740bb8e8e00dc4308463026600040088ccb0d1e010c36982251f564a447eb87af0ef20a3c430840f07820fca01bc00100221d1c09980430da61ebc7c486bb0d7e00dc2ec87af1fae099c885816b09c604d405d416b9f56080465782ca80871c5c3ed86d50e6e1ebc35f874b0bae118428c803710f6332c430840f1e9e310434784630d4a095c6b58c1120a21bc430b872b07e6010c17a81828267053433680010d7e204c32d87170daa1d1c3a5801102661aec0c286a70cba050c45c886103c205aa0c2c6e70fb617644228b9105f60d2c1b2820d06ba17f20b5c09102361a9c32e84250ac610fc1548163002a0454202830f25d504ce33686e70e2e053400086bf102600440b58d030efa04cc2ec8175878221120b5c1e11f1104ee4228d13172104d6315929109fa1dcc98991dd20ce03fc55785b10c4104ce04881278ab64e2208dc6a7012219742ad811382ba018207dc7cf002902be3558014812f1fe432e40578562057a01bc7af073e21ec0d1855b22150046391803700221c5c000884b00261b641d18d3b0a82024201bc1f10e2d004600082c500261c8c38b92cf006e015c008872310961aec38f83450745004636a8737087a1d1c0008011285a090a008c6bf0bb21b543a3874b04fa20144038ca90b761d3c5b986350d6e00440dc80b3024e14c42fd40958e46004c32d881305090246353865880af1a9c02b865d07fe057488a4057a20e015c43d86590cba442c22084012522058c2a98557002a0a94495868f1b01015e5e188710121013e15a8716806f000433687230daa1c5c50186be803b025406f8ec28003007405786bb0e8e000401b87af1d6a1cc40278861068e1044231805707e60a3c3bc87751cc6205c10187130a02159202bc0af0e8e013c430801d000200dc75a87310f5e3f5c6b4811b09fe015c04b884b01ef03dc3a740978f5e1d2419093751aba1fe463e865d1efe44f437f405790c2118c35d84110f5e1b543a686d30a32263c19f86b701ce01343df87490642050c6ae80d7210d013e00e8001006e3ad439887af015e1aec3a3804f10961c7c1a2922d0e9e1d2438985011029013e00e874d006e015c36a89930da500de05786bb0e8e004c391803710c2) (ReplayFast.packedGroup 6 0xfb40b081c10e46001c0c541c19b36058a0b0c18d0f361e743c3801307da1b9c3a58dcb011223ec0b0871f068a079414e8845113a1a4a0b0cdcb0f361e741f685eb02be19a44c9816110d905b60d4866d05ae05b20ddc03d031901ae03581bb0a6a1b1a0b6c01902da19b20dfc2a1031900060008340837b000413f40d1800203420dcc001106106d6000882a8367000464c41af80021e820d6c00108ad06a600087d0834b00043a9419f80021c420cac0010df9063600086d682db00043a686bb0dae1d2c0b680130e46001c01e818b97d21b9c84a8dcb030b0374481817d98923b143b2416d80021d3435d86d70bd605ac0a18d9b00021b5c3cd879d0e9a19a41f687570e96372c4368161036a0b2a0b0c0e111c602b449186e702c2133442284f510ba0b7a0b0c19906c60d8426590788287058400e84910d62050a0b5c001036505963ce846482771964047855b0275058e00e816102ca0f4a098c893026105860a3801d1cbd057e0a3801d26e105361a286e7015a037416f890303a1051e3d580f282871584331413b855e377a09ac79d10d60b3438141338c46375c0ed84350242209a098c6230d4e14444258062825f197c058c893102220cc41a85cd016104b64198f7f0ee504a60948328824f057c00a412191264e1c557410182fa05fc1ba40f983b6004205cc17f0e064d14166823281630ccc00a40ab8bb20012043c0010e9a3e3c36b4053a2763284073838f0e3d013e1a282ca803319b437386bf0d761b5441487330032006c28b90548033000439986e70dae1d2c00c85dd0bb6014c5c88207035e021c107804f0d0202b2043c6830bfd014e00086d70032176c3998d5f0f3a1e6c108802480331ccc00c404f8bba00a42ff40478856083c750401d82ba375c02340198dce04ea00bc6590ac60a92008c43500310006000801d186e00740088001003a222c00b874f0d7619b43aa80530161012e248801503aa12fa00ec087003a0004614804f0156005c2cf401d8002021c223801d1fae02e200ec04f0cda007402586d91a46000428e801718421c5c3a7871f107e1f6c669404b803a012c04386bf0e9a19942ec8b6700021a3435f8665024202860a1826e803b3a0439180130cda1afc3a680170e9e013c38f874b010e014c38b8c21259e028400e86d918ba06542de85c30e063cb401582050575007600b8c210002111c381820113a60df41c180df17aa12b46b8801d0269028602987170d7e1d3400b874f0002021c22386650d1a4d74790831f09e63b5c0984087802e000404380b90a3a1ebc05087a28173013c38f8723002e0d7a043c6bb009e1c7c1a280170e9e006c000866d01f2147405c87a30da6012c2ef8883199a1bac37686d30bbe1b547a7808681f31aec74080130cda005c3a78305210902c64e38716809f014c00b87170e9e1d3407c80b1009e484400040f9802603e439140b181621c8c009874d002e1d3c38b80f98e861b52058c0170f46013c3d780a1a4420002027c04f002e000413682010cda3084000844718ea2e3a027c66d002e1d3c38b86bb025a1b4c05c89c70e45005e02980f9002e1b4c02786bf0bae028439180b100021bbc38f8633174235841a286ba8163000407c82cf0d76028496787230026013c35f86f9002e1b4c37780b10202222c8838861068e0692080c69b0e2e1d3484486650d2102c600080f9059e1aec00b86d3009e1afc2eb8c3701620402050c0f900023d5c00b8849009e1afc12a86d2809f005c36980a1009d03e600b814c810f021c4bf40d58fc63f9a00bc0011852005a04ac1d5090a130a029cc290001006624884c0802f025400b8053259e004c33680190e9a1c5c51b86d480a7000402980950d7e19b43738001088e196c1e793c70da900660008019186e035200cc6230031035604a80011116412c060c66d002605c204ac001018230dc06080011a6e19b406080130e46025418486be818302e496780130e9a0b9c38b40b981721e8c05086bf0e9a1c5c06a804a8173212c05086bf04ae1d5c3a686bb0e2e006c38f80f90df2035402588611e3a02e408b86d50e6e1c5c3ed874b0002125443285c50182315c9a18677033d02e635f80b90d6d03e638b87db068a1d343a5866d0cb61b9c2d3804b10c211cc1c68241108a073478e825b0a75035629286d481770f440eb80d5028102c600080b1139502e64dd840f1fad02c60ae8bc30f2902ae0008447089e21ea050c0530001026e37f808f884a19740b1801480c7196432e85a9125d012e000843710f63bbc18385610ede124470f4037811e181200cc0011116401200bc001088e350a008c1610001001626683cb1089000e65d82690b3900060008011006e001400180190e8e1d3435f86650d1a012c33685d90f5217d432684e30a821c4c3a480168097176435d874d0e96012c72a88608097199434683ed016230942ec85f509d62ffc025809a8033001400c8003006e1ea4008800120961d3435f868d0cca176432685411c0e1c4c2718986803302ec001400b82a61ad2001c005001600dc00880010142006435d886100061d2466540198f52412c11c81271c0d002e0028757006e1ffc008800110ca1d2c3a3874d0d7e19b400586bb00321b9c36a88131dd21ccc81a870502661c0200cc01109b20062005c037000a00640318861070e)))) (q (q (q (ReplayFast.packedGroup 6 0xf443080510e46004c003886b01ca103c8fd403b8d76000c1d88747031a006c336803b0c9200f4096403b8cda1b9c1d887470e96063401e8861024e1c8c009815506b60342005c0470d760634001812900761ddc3a387f7032a1d3c042800a807704a402386d30e9a000c00d86d501061d3c026873b00761c8c0038ce4807700ec43040838a321d340c680fb0e46001c61d823f0d7e020c43040fb8a321d3407d8c3b0d7d04a608b804710921b4c3a686bb0e96063400c866d0bd61b9c36a87330a3242543248129027a1d1c3fb8661026a31045e880e10112210c2f1869303ce23442b5413d8e9a000c00d8387092a0ee412b804d025b21844c9815e8253062c48941278dce057c33485df10da0d6c42240fb81061d2419d87a7062a080c38a82470a024dcc0668223064227fc1598153102207f43d38811106d011e00180119096006a001c01100061aec0238747004e06340fc818d0c46212c37d871e81f307040c640478022009c00186bb031a05ac008804701f21afc07d885b0d6d03ee02783a30e461e9c7ed80fb050103e6023800302d6188c19e80f311263ddc3218603002a12442808333139203e48e8813c81f71abc0ea83f881e71abc0ea88930c461b7a008c003008e05ac0c686bb00221d1c0e080338f4e0e7c7ed81c9002900460b58003008e00d4391800700221bbc3a7821f006a00cc39180b18d4e02963778095879a1d8a01ac7a7073e124401a81c91021023e353889303ba0fda006c8930e920cec04a800c810f021c07d86ac810f212c3118f770d4e018c0438659011e0dc42d487d702521882031c84b0c461a9c031408f8f92061c41340878c461a9c26d806280230cec04e8893221e05443e481db01d20042006c7a70161002e04386be8007011c0058003009a063435d874d0d7e19e40c086bf0e9a0634006874d031a19e4430874b0df2429463c886d081e10ac0474003801606343a686bf0cf2000c3a380010043004c43440038d7e1d340c686bb008e0294001800d806631e2001c33b0e9a063433c874b0df2000c38f834501e6008400640f38ffe3bcc42740218f4e0084079910e804300740108d990d621bfc11484910fea0c42001c74d031a19e43a586f910961b4c42485d71e060d241a58969003e000a052c74d031a19e43dd408f8ffe1d5c42c85770af61b0c2fa86890bb2008201fc66f1886213a01ac01d13161dd43b9818903ee0abc2b08435024d008600e86630ac20b52005c047031a1aec010874f009a218401a8747032a28bc38f884b03821b4c3a685130daa1fcc3fa8519090e25b400e898b001500d602386bb00420134430874f0e9a00d4369803b0e46001c1a1403b8daa264c0b1403590c21d3c3a686bb0e96063436a873b006a1c8c01980070dde4814724814d0a1a1d9201ac74f008e1b5439d84950d761d2c0c686f90ffe1d5c0a1884b0d1a19a438f8345007e366c5ac8dcb150e00d423d847910b220fc2bb826b03fd00860c680210e8e06540dd8861007602160e0812d0d5900ee0ca8747031a07043a487a7062a080c28080848043095c3a6874b031a1be43ff81bf07da008436980510e4600cc00386ef1b9600ec724814d0eca02a447d894f1d8a05f45f185190e89014604786ac804306fc1f6874d0e9606342f5860d10961c7c01083450e4600cc00386ef1b3621146e5803b1c9205343b2876300a223ec26a8ec5118e02941c8414d9b9600ec0a6412d8e921e9c18a8715025a35741018501044620440308e6902a502163a487a7025a0c846ae881102b239a4042402186761d243d383150042357410185010452443c19081590c52101c02484ad051505367248088810711f41e28749010635741019373019a421c38981590a020c82047c7490f4e0c546ae82030a020c840ac937080431e9c010404782da1aec336818d008e1d1c0a6808e82f3347c35b414d808e1d1c35d866d031a1d2c37381790da6053438f87fb068a124c2f093970e1106ce0cd8570829b1aec0c6802d007a21840bc814d03271b4c3c580fa829b063401686b90d7619b43a580190bd6053207dc1c9003a0e7c07d41798d76011c016801910961d1c0c6871f0c461bea0b0c47d03ba09e41e38178827b10247f18f76810302043f9820a808f00b435c86bb0cda06343a580190bd6053402381a90da6058434d86d30bbe04f20b0c18d0d76058c1504047805a1ae435d866d031a1d2c00c85eb008e05363b58722808f011c0d440c58c46064a023c14d003200b435d81310cda06ec0c6804710961c7c4348757031a1d2c33986750189053600c802d031a19b43c8871702621e6c3ce86bb029a0584425871f07da1d5c336818d0e962ac4062c1e5068a1b9c06241618f7606320a6c66d0dce06343cd879d0eae1d2c33a803d10961c7c1a281e5018b0534422402d8cda05840168747031a1aec047cb350e2d00b60b6802c8017051c00e81b31dda018404783d30ac61584005402d82c206343fb87470e9a1aec336874b018a1b4c373939703160af40cb87f1005a071a062c1610e9a06343a386bb0cda00640b580c50383004c59940c5831a1fdc3a386bb0e9617ac64390951b9630fc070866911a2026c00e87cf0e3e1fec3278bf10189062e6439095041105860b0816d85ae19b20b0c1a902da1b4c3a6866d00321aec0c6874b02d6) (ReplayFast.packedGroup 6 0x1c8c4308b8504021afc35b814909b5001600187170306212c00280190d7d001635d800b0e8e00141d886b70eee1d3c00187170fb606a4006884b0da61b540b5873719ca1c8c44384da800b000c38b81a90d76003400286bf03762184008818300330634005874700061c5c15c86d30fb62e243fb86bb0e9642b45fb80ad16ca026440486f30cad004635f818d00161fdc3a386bb000621ac7ff88910d4e00442b18658800b000c38b81a9001a212c369816b030617ac00587470d76063435c8003166630fc3be8891000a2ac4080839f007608040e4824d028a1f3a002c18d00061c5c00587470d762ccc3cb8c3f05721f6c3fb874b046602b434d85df16ca02641b78f9100090046353811b01360a9451a821d1c510036005818d0e961aec3a387f700221c7c3fd8493202e21b405985ef170a1afc35b810500190046425800d80061c5c041874c801700d4019801900061c5c35d818d0036002c3a780110da6013436a8461007a218400681388037000c01a80330032006c38b818d03ba1b5439b80110da600fc3a787a300a61904207910f010a2244435403f8022000c38b81170066006400d83870d761d2c0c6849504ae01341dc86bf007e244a01ac003035100ce00187170e9a020c008c011003100b647d93408033000c38b86bb0e96063401686bf006a1b4c2eb81bb10c20064848869b0cde1c8c84781b50efa1e5c3cc842d0c9a013c04485410e3e14248ee83450b1e13342a740198d76000c38b802d006a06ec43086d30352006436a81390da61b5438b85190e6e1f6c006874f010a018c67d871e801b1b5438b86bf0da6175c6208689031a00cc028863b010a0034030871f03b6105c8a340858f62156c1cf81a280c7443c00682a924ad00d601686bf00061c5c0d480190d7605ac01a874f0daa018c165818d068a08ec44190a5071a11ec0c6866f0e9606d4847842b0f2e02243b8816680c7000c38b87db031a1a9c03180478d4e046c13d85630ac21244023404f831a19bc0da840f0142457a01ac16b005a1afc00187170fb606a400c86bb031a00d402788910e461bbc84786a70129013e35f86b7017e06340288973023500d612b816b005a1afc00187170fb606a400c86bb031a013c01a86a70066018e44880a50e4500d60c6866f0bb242943a581b5211e10ac3cb8845015a022c28380aa805b000c38b87db0352006401686d302d601343a782eb006a018c033c3430e45018e35b816b00061c5c3ed86d50512118476d871f0d1211f409d4035800600d2029c7db0a32023439580e7046208ec8b3871e809b1b4c0b5800303521c5c3ed86d50e6e01342308edb0d1219740ae8fe31f461824391850100a20182026c7370da61f6c0268ce50e45013631885190e6e1f6c019808d01ce37ac89d80cd0e56086430f402d800606a400c87170c4605ac19e802d0e9e0bac029804d00c608ec3174063800600640d4816b00a61c7c311833d1eee3f8c8af405380061c5c01682eb0e9e00640d4862302d60cf435d804f10960dc438f823b071a11746e9862e805b00640b583ed000606a438b86bb0e96063442586d50e3e1cdc1a2802d00c6014c44887231a0a1bbc3ed86750ce63ddc059836f08560612029c623067a0132028c7b303c501363118f771ede3f8c6cc840b1cd20aa48a5402d90961c7c311833d03ba0f6c1b8804d066a088c195845d09222abc1c682310506014c095862126b61484066402580e6218200cc74d00061c5c041800300a21e8c3a7819f0e9a1aec0c68019004a1afc33c82cb070e0d1411d83e910da0e34207845d097e12f46c48122804b006400180510f461d3c38b819f005a1d3435d818d10961c7c1f4834504760e3422e86d50d1e359c3918025039636244c5840711423b22012c9e7055e0c0c2068d890985006600180510f461c5c175874f0fb600b437c874d0d761d2c0c6804f10961c7c11d8883071a117423d80190d7e19e4852802519a21a5c7a484d3022100963ed823519a63a4c5fb86f1004a019a00cc0030e2e063436a8d670e46189c76a83ab0031014600187170e9a0144041c19d0da5019e33c87db09a61f6c04480ad1246053c6c9825a80a31aec02780030e2e095c3ed849510961c7c38b86d50e6e1d342e2874b031a03546e58e9310be134c2ca404d8c4607741ed925d06e1011e2198d91054900fe7498bf7214a02a201dc1c9073e005201ac63103ba0cf432086ac80670f6c0ee81b71eea10d4064401989660412006c11326e1002e3ad86ba8007000c00d83a100161aec00c86b707660ec43a787470676224c01a800d013a1d240e788930f9206bc0ed806713ed006602386d30d760634005800300321ddc3a3874f006a00ec0e086bf0e9606343ff803d007e00cc430403b81f21d243d38203048e03348a04035808e1b4c33686d50c92011c001801b00161aec0c6803d0326218200cc0470da6000c1d0801b0016006401d8e01009a1d3c36a873b0a3200d45d98722806b1afc35d874b031a1ffc01e803f006a2182026c89303ba415c318827903a6050400a80d70b9a342c3e482648033002c44986bb031a000c00d801902c20a8201dc8930676000c00d882103ba27dc03385cd0e92006431886e48017011c001801b031a1aec3a686d300161adc1d983b10e9e1d1c01d804d0d7e02fc649404d831a)) (q (ReplayFast.packedGroup 6 0x19b436a8649025a02941cf89f7005a068a019c74b031a19b43a6803300e61afc33c82e50da6050c4064073806619b401b871f00e61d3c39a807d1a621c8a03ec12f037901ce01980370e3e05842f581230cda1b9c08880fd02d201ec0948201028e075c08587230026001c03e80b7010a04ec34484910ec6163c35886d305fe168a01bc161024611f48af81e7038500ce3a68861006e1c7c019818d0e961afc33c866d0dce1b5441487331abe09ac84a8ca71f1e07943ce85dd083e02a40568197119e17fc29380c2806700dc36c871f10c219b4019874f0e6a08ec67e86b700a21b4c3428fdd0c222f42019c18d0e9600dc36c871f10c21d3424a866d04ae00cc3698b970d0a178c84a8b4f13e6022406e81a7123209040398fdd01de04aa019c18d0e96095c2f5866d0dce183436a87330066004c07088688067044403d87ab006500de01b86bf0daa212c3698849197500de08d884b006d046e33686d50e661b9c028819d02d608046c7407f82a6049403f4047808e046c09382a91ed628d2042c5570cb100ee0428153007507463d38fdb0135062e31181930969041e089874903c2041c3e480db02bd045600e80e3028e0654289818b09122042072c62303261814072811f0969037e02986ac8103224c09a81230222020205ec0fd01bd0066091801901fa074c08a80bd092106960cd81c703a2036c6eb401990f2006432e40b3834a02ca01dc39f0fba00ea0e3c19b00b2323c24881d101b606ca0dec1c30d5904ce0b281968107051c00e81530816101c83b815d072e020a097c147003a054c43c809a81e704cc0794057824606f4240805681e703cc09741c38246495c83b81be8273075c03082a90459020609c833b0096076c6eb8080826b11fc15781c681f3041407c81c30252005c06d810b00c213ec2ac85af04350386435817f0e0604d49a2800d01c23d940f5884483cf362409d41cf81b207640e7410d8b32030a001c10d0005078e4b3800283c33054001405980b2000a0efd42d0005042e0858002816f02dc00141dd981a000a0ecc4b90005075e229800283a711bc00141d18456000a0e7c49900050736185800283970f8c00140fd81fa000a0adc15b0005072648f8002838f3fbc00141c3a5ba000a0e0cd3d000500e601c800282d305a400141bfa3ee000a0dec83b000506ee59b8002836f21bc00141af9342000a0d1c8ed0005067e2708002833b399c0014137826e000a0c9c3770005062e9b78002801b003439e40318062000a0c3c99f0005060e006842e83034de4001416da762000a0b5c7e1000505868f0800282bf2f84001415d87ca000a0acd1f90005055e897800280e301c40014155801a0b820a9d0630005054683a8002829f4194001414da0c2000a0a4ccc30005051675480028283003445e413f9c6e000a09ecd61000504ee464800282732ef4001412d877a000a06dc0db0005036606c8002825700341dd412986fe000a061c00d0185049e21c8002824b10ec00141238862000a08fc2270005044e112800282230f3c0014105877e000a080c3d10005038e001801d01c503ee2c8853481c70f4c01d855b01c503e6001821704b903ae0a186ac81cb132400140bb8006077443790610c5602ec17e8f751fd1016e001812500b645ca065c0030c5608940ee80e50f621c642c384fd0dba032c55782ad09e10396072800281d3000c02f80e5a25e350a06fc00308a601ee03d800281af20446eb8838815f000c04980a511260ccc19c801900c220bc06684b7002a154c78586628127000c185889303ba415c37080198d5202ba008c00301a60cec449862306ee006400890f3091e024c0ea82d300f5034e001862b03ba0f74169912e8157000c06c800301a60dfc22280aa80f3000c3d3809d088a0dfc03c8fac805b000c6eb802c806f000c31e80370fc1022e001917300b6022a06ac0e12855034e00186090c0a1c3c5c540d18006047c304404d8006188c8b78f77037a180a002c6750ce602240268004819f000c32e865901be055c2ad8880819b224c0ea86ab105d0326969800280830d34720838f01d6010205fc00325a6089401887190c0206f2059d2ab0dc1025e04b80608143000c1de8e3700fe049204cc00303ba0f44315813e80a70284029809880ff14043d880b280bf017402f40798006158c03c405f80be156c03f8f7523b901fe03f86a91a3a198a059c003193e1c64112868e8157243400140a58006224c1de805d03b623b407489f68143000c18583bd1c6e1f24092850112ce16341538608813b000c02f81248133000c1de8e37024a14043f0408d8ac61fe202fc05f1eea156c873408b800644bc6bb408386fa000a03bc0030c460ddc8a5805f024a110c11388930f920ce483682e91e724a240678aaf16fa190c55c832880c70764001405380060fbc028d16f0005013e00186590ac6156c3cf90270f5a391c03b404d86aa069a01fc57d10b100f634487de806b034c4354033800600b62ad87592105006e006898307ae25ca00cc0030442085c0f4401180060cec1f183cf0c46183c2378c090b9e1d4422481d50c86485c62f90f2801b0d64001400b8cf21d32002c6730cea02241f0802c8007000c005800d031a1d2c35d87470fee1c5c0d48005109a1c7c3fd83450926405c8648e3b007a21b456385ef0462) (ReplayFast.packedGroup 6 0x1b9c2f5800d0d6e00543a780830e6a273c9bf83b50e46004c0038029003a0b1c05c807c803b05f44818b9d00dd00560c6874b0bd6001400887470cda1b9c00a86b901c61c8c009800710d21d8c2b789ab006900560c68011000a0024369800d0d6e1d1c336874d109207147c586610e3e007400a807c803b06343a586d30dce1ffc33e80150e46004c00386490d9226ac07d8762802b051c0a980f8801b19b406c802f0daa00743244009831a1d2c00283ed00221d1c33686e7001a1adc01080370e9e1cd44e7937f076a005435f85d90cde4ad4015800908d208ec01980a91302065a004c74b031a1b9c39a85d90cde00ac95a937f139e00cc0548089015a065c46e85090d4221141378199014e05040048d450a9d00ae3f7859b0e49005633680370e9e0054002884b0e3e430c3e98007033600aa01bc18d0e96008400a800500221d1c33686e7006e212c38f80410e46004c00388690ec619d43228845151a0d444d58566808306040154033a7020632015c6230326180c6eb80610b06419c09c4021804200560c680110e8e1d3400a86690d1a00341804015831a00543a7866d139e1cd43a6800507da04bc014c18d000e004c391866d0dce20340c6874b0cfe19f40c24015831a00443a3800d0d6e1d340e28be704ae00443a3800d0d6e1d340e280050cda1b9c3ff884b0c6a1fec097818d0e961c8c0098007093a21a40bf84270cfa0374485876509420bb4021400d8e96063400887470cda1b9c006874f0e6a273c9bf80510d7e4ad400a884b0e3e430c3e980070fde00a43508197215a02a2014c88d0319005600a8021800a19b43738018801b005400280110e8e19b437380c90032063435f866f0bb2212c38f82570dce21a43ce879b108a00ac1a790ad001a00a469c86d480331a9c07187230026001c04a4015831a1d34008874700a21afc0008679004100160c6874b00221d1c33686e710c200143a78735139e4dfc02486b700821b4c00a90a917961e6c33a80ed01524e5c0cb4015808200143a7801900221d1c430801b0cda005401986be809300143a7801910c2004433680f71096032435f80158e8e21840dc818d0e961cd437392b50da64dfc4e78683015201cc35286a3032d0016430866d0dce001435f80150e3e01045e686d2802b19b40088005009e01b435f80190e8e218400d884b00e61a24024863b020a0e7c32c865d0ac64aac130832900ea092c00a4075820a06ac124888480e706343a586d30dce42a45e5879d0f361a0c40480891d660d541a9807480db063435f874715662182027c0050d7e010436985d70d0a175c08b82570cda0e1c36a87330a323d1c65d86a50cda1b9c36886168083063400286bf003200443a38861082a212c4c186a7031a1c7c3a38861082a02d2002c74b031a00443a3886100361d5c20a866d0dce013c02086d30d363a0c8548bcb06a61e743f480048083013c008801901921adc42586350daa1d2c33687330e3e1d1c43084630dce1a1413585e70bca0102027c0110e8e218400d80190067031436985eb0d7219b436a80330d123b8c0274033831a1d2c231841521520b6c5e54019831a00443a3886100361d3400080190e9e00cc035ce770d6d00ce0c6874f10c2006c06c90a90efa18244078c0f18fa067200dc18d002642a200cc74b031a095c43087470e9a065423184150cda1b9c3ff80190d6e071400d884b0da621248548bcb0cc21df42be879d0152241c49d86c9093e16dc1898327107a01b4179872f1822172200dc18d0d6e1d1c4308d1b0e3d00660c6874b10c21d1c3a6869d08c6105433686d5212a014436988490a3243748548661067e210c3ce80d507e9004600c80370cda006400d80110066009c336874f0e6a03cc42580730e4500ce040801302e200cc05e40118032004401bc18d0d7e176433780f08023006400880268067043c36a40118036072c35b886110961c7c36c8473050e212c0888010803706343a58019092a19b43a6866900fa00cc1f680370d7e31e484a879d003500de3a6866d0dce00dc38f806b0e9e1cd466987d3038e1db40c6406b824603f40d28811090206ec0d0813a806700643a680a310c200643ff80330e9e01ac38f86d90d0a33f42ef86b700a21b4a035c18d0e9e1d3403586b722aa06ba035c18d0e9619b439a88610d1a19a4373807b1b3621b43ce879b081e107c0df80ad26fe08d4392820105be166c7da8e5700d501ee3a5818d10c21a34334866d0fde1fc403d879d00d607ec5d6407b9b360632035c18d0e9619b43ce879b13e601ac0994033831a1d2c430866d00321d34334849504ae00cc38f86d90d0a11cc2f385e51b3642544f98b4f02ca022448981a7048239041ca812b023a25ea019c8610ffe212c03d8569006501f60c68d450e4500ce0c6874b0e9a1a34334866d0dce1b4c2ef8f47108a36d431c8c4106a6146c0d389390b92405200cc033003201f407180c080fb006435f80330cda1b9c430807d0e3e1b64042874f1012023c7e286b6810b021400980190cda1b9c36a882901e9021603e86d900321afc019866d0dce202408880d30d4e197419680cf248e055c094407d803200cc15f802d825a024c0e680a51126212c06680af01ad006601988930cda00b407180190e461d3c0e1829280e734c438f402d806604c435681310da6))) (q (q (ReplayFast.packedGroup 6 0xc0c589d70e990026001818d0e961c7c39b87db027a044403188610d7e19bc2928fa110da1d34369841d1b26032c1f8400780061b543ed80070e46212c7af86d2800f000400281a9000e1a3c0048001031a1afc33785d90d1e2fe2004c12d027e067a003c18d00c6077c6d486be800b000c36a87370fb6001439186ef000e1d3c0048cd30e3d002600180050e461b54425817a800f0004001818d0e961b54002872311221cdc08486ef0fb606a409e886118ba17042a187630a9a362c74a8054800b00243568001000e1d3c004871f04761a3c700800d0d7e002c0008003031a1d2c38f823b0daa1f6c0d48861000a0e841d686b70176217c3a683190cf217dc668400d8e3e014435b83ad000a002e09a809a801300040d480070d1e1b54096884b029a1b4c05086bf0bae310434480170cba1964046809c800f06343a58003000206a409e86d50226018c35f800710c21c7c3ed87371b261a7c12d800901d21d32004c18d0cf231e43be8908800f000400181a9022604f436a884b02b21b4c02f900f0e99001638f88610db2269a001c7170003002400386bf0232063400480070d7e00343a580010006001c00580050f4e07747ed884b0e9e094c38f87fb0536061c11d86d50e7600443b987d310220e340c7884106a201a2008c74f0daa1cec38f823b053616a49488719040205e4557862b0c42040c04f80fe800306340018747000e1afc0048001001b004c84740038012009c0018723000a00e401240038016048c0038009000a04d400688930022000c40887f303aa207c6ed804b0dc6040431d4003912604d43d38773033601641058491095e17342aa800280230014004800b000e003444987a702460484008881103aa207c3704011912604d402c820b092212bc2e686e0801b06343a584950d7e19bc2ec83ed0e9a1a3400f8c7913061b140bb8154800f002c00281070e9e004439180070dde1b5411e818d000a002400880131b361d34006800b020e062c093811f10960572008c0090daa031c0058005020e1d3c3d386d50e7600343a3884b0e3e05bc0c380e5003248b43e9895c801b06340028009001a004c6cd874d00ee009a006c009004e002c00281070e9e058435b87a70daa011439d807710961c7c11d83ad001a204402b90ab20d900363b980591efe1244255813f0365002e0c6800900161afc33781b900120034369800b00210036004800b0d7e176400687230dde05d2006c00500721d3c004800b10c200340c6874b0eae1afc33786f90ffe1d343468d9b036a0b4436a841f1da62162006c84b0e3e1b64700823b08e60e4c04c80e71fb9002e4308005001a002c3a38463003600a4369801d0e8d003600486d5018e001c0058747000a07743a787d310c20034311818b0326047c42581ad02b900360c6874d00a201aa005c009004e218442580510e3e003435b4009800a0024369800b00421afc2eb802b0e8e00543918013000e1bbc01686d5005e23c43a7402f8e9204da016c18d0e961bbc3a386bf07da1c7c4348ba10d021a0c1a7886b0eca103c213828f01120a6478f402b8012001401c874f00560a8c0b1800a8057002c00287d3000e03ac3d381510311008600580090da60014083874f0042019c002800b0012037c08a86ac80430014005800901be1f4c00380870031002e3a5818d00121b4c00286f90ffe21840058747082a118c01086bf00361d5c0ee874f00561f4c43690a90d021a0c42c8fd310820c5a015c86100161d1c010801b000a1e9c00486bf0da61dcc0fb855b0daa4a4465d81c903c61a2404b402190c2002c3a3846300121b4c0028021003600a60c6874b082a1be43ff875703ba1d3c36a88f110822f2c8548fd307ea05cc01f40218016002436980050fa6001c3d381dd0ee61d3c2ad86d501a21cec28c84e3003203240324019832a144a005c0090da6006435f85d700161c8c00980210e9a0ebc00486d30d7e175c0e686d5007a310200cc00500721d3c43080530e3e1b64239823b071a0e841d680ab0d6d002e00c87d30016001401c874f00121b4c014802d0daa1c7c39d870c80531b4c35f884904a9006600580050f4e00243b986ad0ab604b403c805b00e1002e00280df00130634002800903a21c8c00986ef00521afc4348019001500a6002800903a21c8c0838025804a1d3a004c0090e8e218400d80090e8e218400ec00503ba212c14a4009801200740a187230026001c01080b10e99007600280390e9e0074391802590960dca010c46b031900760c6874b10c2002435f800500721d3c37c87ff0eae212c38f86d9047611cc1c683ad0d6e13e47e9808f0e9a31e442c85690202022a004c13100a21d3400486b6801b001401c8fc50e9d00260c6800500a6002407587230026001c434818d0e961bbc1f684950cfe19f443587650586060a004c00500721d3c38f83ad04760092002c00d00121b4c00280118d36095435f400d80120014008866d0da61d1c3ff800d0192052c0c689ab0da6177c3f787f1003a21a44368429004100760c6874b0cea19cc05486b70da6177c00e4021831a1d2c35b86d302ca00766ad8196801b06343a586d30d36177c3a6863f0cd23d1c330886d21ba109c29a8c96800b00443a38005001a005400481b0802b038c000400d831a1d2c00280090da60fb400887470cda) (ReplayFast.packedGroup 4 0x2c000874b00061b5435b801180121c7c002874708ce003602686d28017001c3be81130e32138c0a2872f0daa0014004815b0c6a1adc3a68003031a00143a381c50b8a1e5c3cc80090e3e14fc65e86cd0e7e0c6c33f8022801300040c6800700122244005874f1afe077a005c18d0002000c00488910fb6001411b8746801300243a6800b0daa001c425800d0da5002600180090da9002e001818d0e9600143a386d50e6e002c15c86bf0fb621840dc841508c61a04341884b01121b4c65d85190d461a946b5872b02ce0bd41f9400b8002063400187db000a1d1c0058861002222440c8818d0006000400386d50016218400887231ace1d3406487db0e6e001408281130062077c0b6814f01b6062c8a586d303b2043c76d85890b0a1a2405986628023000c36a800710961b4c807874d001b118401d400b831a001c0028747082a118c00d800b01921adc008874f020a052400640118006427c3a3400d800202fa005c0030daa1d34004d00f0a91001e00081a8800b0004001818d03521b5439b8005000e1c7c00488910e46002c09e83308017000c0c686ef0fb61b645d088690c8a1d8a004c0010006001c38f80050daa1cdc3ed81a900121d3c11d800b22321b4a005c001031a06a436a8005000e002434781b70016306435f400b831a)) (q (ReplayFast.packedGroup 3 0x1bbc448800b0d7e00240028747003621a43b188610cf219bc2a0874d012200b442188088023000c004871f0e9e08ec002829b05d61d1c3ed8cf918c100360c6800700161afc00480050e8e21a485486790cde21843a680470d59002e001818d0002002c39186d51ace1d3439b800517661464006400b8002000c00380090e3e00143a3800b0e9e1ed4175829b064608ec347819f00ba036c0af820104e1002e001874b0002002c003815b0d6e004c00886d480271b543a682150005002e0008007001200143be800b0f6a004c0e7807f0d1e0fac0cf82030381004e0018001000a1d1c3a783230fb6217a005c00702b6) (ReplayFast.packedGroup 2 0x26003400880030e960634003877d02261c6427187970f321e0436a873700161afc004871f000a1d1c3ed8d93215a0224056850904b6233c000866f001e04342fe40018002063400580070efa2244089871925221dcc8ee85b300164a4432c40138002000c0c687230faa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h51 h58 h59 h60 h61 h63 h64 h100 h110 h122 h123 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2871,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3983,Z845,Z845⟩,Z1462,Z2158⟩,⟨⟨(R u71 Z313 71),Z3301,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,Z4055,Z996,Z996⟩,Z1563,Z2346⟩,⟨⟨Z506,Z3522,Z506,Z506⟩,⟨(R u71 Z1144 71),Z4133,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3911,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1935 70),Z2755⟩⟩,⟨⟨⟨Z35,Z2896,Z35,Z35⟩,⟨Z882,Z3999,Z882,Z882⟩,Z1492,(R Z2218 u105 105)⟩,⟨⟨(R u1 Z379 1),Z3318,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,(R Z4074 u60 60),Z1032,Z1032⟩,(R (R Z1612 u64 64) u160 160),(R u63 Z2398 63)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3632,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1178,Z4160,Z1178,Z1178⟩,Z1783,(R u51 Z2604 51)⟩,⟨⟨(R u71 Z714 71),Z3929,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1375,(R Z1979 u167 167),Z2777⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z913 51),Z4019,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1517,Z2276⟩,⟨⟨Z440,Z3384,Z440,Z440⟩,⟨(R u6 Z1063 6),Z4093,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1637,Z2450⟩,⟨⟨Z579,Z3697,Z579,Z579⟩,Z1213,Z1852,Z2663⟩,⟨⟨Z752,Z3947,Z752,Z752⟩,Z1404,Z2023,Z2794⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3098,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z957,Z4037,Z957,Z957⟩,Z1537,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z471,Z3445,Z471,Z471⟩,⟨(R u70 Z1099 70),Z4113,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1687 u105 105) u113 113),(R Z2485 u110 110)⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,Z1274,Z1892,Z2710⟩,⟨⟨Z787,Z3963,Z787,Z787⟩,Z1421,(R u57 Z2078 57),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2883 u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3987,Z856,Z856⟩,(R Z1478 u125 125),(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3305,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,(R Z4060 u60 60),Z1001,Z1001⟩,Z1572,Z2382⟩,⟨⟨Z513,Z3548,Z513,Z513⟩,⟨(R u71 Z1152 71),Z4138,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1744,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),(R Z3915 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1330,(R u70 Z1947 70),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2900,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z4005,Z892,Z892⟩,Z1497,Z2255⟩,⟨⟨(R u1 Z386 1),Z3323,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1039,Z4079,Z1039,Z1039⟩,Z1617,Z2410⟩,⟨⟨Z554,Z3644,Z554,Z554⟩,Z1190,Z1800,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),(R Z3933 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1380,(R u71 Z1997 71),Z2781⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u123 (R u121 Z3029 121) 123),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z926,Z4023,Z926,Z926⟩,Z1522,Z2285⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u6 Z1071 6),Z4098,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z592,Z3746,Z592,Z592⟩,(R u57 Z1225 57),Z1866,Z2686⟩,⟨⟨Z761,Z3951,Z761,Z761⟩,Z1408,Z2034,Z2801⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z964,Z4041,Z964,Z964⟩,(R u63 Z1541 63),Z2332⟩,⟨⟨Z477,Z3470,Z477,Z477⟩,⟨Z1105,Z4118,Z1105,Z1105⟩,Z1698,(R u57 Z2493 57)⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1281,Z1905,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z798 1),Z3969,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1425,Z2086,(R u51 Z2819 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2887,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,(R Z3991 u100 100),Z866,Z866⟩,Z1482,Z2185⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3309,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,(R Z4065 u100 100),Z1013,Z1013⟩,(R Z1585 u127 127),Z2387⟩,⟨⟨Z524,Z3559,Z524,Z524⟩,⟨Z1158,(R Z4144 u60 60),Z1158,Z1158⟩,Z1748,Z2586⟩,⟨⟨(R u7 Z688 7),Z3919,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1962 7),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2904,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,(R Z4009 u60 60),Z898,Z898⟩,Z1508,Z2262⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3353,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1048,Z4083,Z1048,Z1048⟩,Z1622,Z2419⟩,⟨⟨Z566,Z3663,Z566,Z566⟩,Z1196,Z1812,(R u51 Z2648 51)⟩,⟨⟨(R u71 Z730 71),Z3939,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1387,(R u71 Z2003 71),Z2785⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 Z3084 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z948 u115 115),Z4028,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1528,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z454,Z3417,Z454,Z454⟩,⟨(R u6 Z1077 6),(R Z4103 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),Z2468⟩,⟨⟨(R Z602 u5 5),Z3795,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1232 57),(R Z1876 u5 5),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z771,(R Z3955 u100 100),Z771,Z771⟩,Z1413,(R Z2059 u100 100),Z2805⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3199,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z973 u148 148),Z4046,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1546,Z2336⟩,⟨⟨Z486,Z3495,Z486,Z486⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z641 6),Z3903,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1915 6),Z2742⟩,⟨⟨(R u1 Z806 1),(R Z3973 u60 60),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1445,Z2126,(R u63 (R u51 Z2824 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3995,Z875,Z875⟩,Z1487,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),(R Z3313 u127 127),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z4069,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1604,(R u63 Z2392 63)⟩,⟨⟨Z528,Z3586,Z528,Z528⟩,⟨Z1170,(R Z4150 u60 60),Z1170,Z1170⟩,(R u51 Z1754 51),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3923,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u123 Z1357 123),(R u7 Z1973 7),Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z905 51),Z4015,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1512,(R Z2271 u100 100)⟩,⟨⟨Z431,Z3376,Z431,Z431⟩,⟨(R Z1055 u69 69),Z4088,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1628,Z2435⟩,⟨⟨Z575,Z3689,Z575,Z575⟩,Z1204,(R Z1822 u164 164),(R u51 Z2654 51)⟩,⟨⟨Z745,Z3943,Z745,Z745⟩,(R Z1400 u60 60),Z2016,Z2790⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u123 Z3088 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z4033,Z952,Z952⟩,Z1532,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z463,Z3425,Z463,Z463⟩,⟨(R u70 Z1091 70),(R Z4108 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1661 u161 161),Z2479⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,Z1269,Z1884,Z2703⟩,⟨⟨Z778,Z3959,Z778,Z778⟩,Z1417,(R u57 Z2070 57),Z2810⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3208 u110 110) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z981,(R Z4051 u100 100),Z981,Z981⟩,(R u63 Z1552 63),Z2341⟩,⟨⟨Z496,Z3506,Z496,Z496⟩,⟨(R u7 Z1126 7),Z4128,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1718,Z2541⟩,⟨⟨(R u6 Z648 6),Z3907,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1307,(R u6 Z1923 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3979,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2854 u115 115) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2872,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3984,Z847,Z847⟩,Z1468,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3302,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z4056,Z998,Z998⟩,Z1565,Z2348⟩,⟨⟨Z507,Z3524,Z507,Z507⟩,⟨(R u71 Z1146 71),Z4135,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1741 u100 100),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1938 70),Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2897,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z4000,Z884,Z884⟩,Z1493,Z2250⟩,⟨⟨(R u1 Z382 1),Z3319,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1034,Z4075,Z1034,Z1034⟩,(R (R Z1613 u64 64) u160 160),(R u63 Z2399 63)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3635,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1181,(R Z4162 u60 60),Z1181,Z1181⟩,(R (R Z1795 u100 100) u115 115),(R u51 Z2610 51)⟩,⟨⟨(R u71 Z717 71),Z3930,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1376,(R u71 Z1988 71),Z2778⟩⟩,⟨⟨⟨Z141,(R u57 Z2928 57),Z141,Z141⟩,⟨(R u51 Z916 51),(R Z4020 u100 100),(R u51 Z916 51),(R u51 Z916 51)⟩,Z1518,Z2280⟩,⟨⟨Z442,Z3385,Z442,Z442⟩,⟨(R u6 Z1065 6),Z4094,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1638,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z580,Z3703,Z580,Z580⟩,Z1215,Z1853,Z2666⟩,⟨⟨Z755,Z3948,Z755,Z755⟩,Z1405,Z2025,Z2796⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3104 u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z959,Z4038,Z959,Z959⟩,(R u63 Z1538 63),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,⟨(R u70 Z1100 70),Z4114,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,Z2486⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,Z1275,Z1895,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z789,Z3964,Z789,Z789⟩,Z1422,(R u57 Z2080 57),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2884 u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3988,Z858,Z858⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3306,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z4061,Z1002,Z1002⟩,(R Z1582 u127 127),Z2383⟩,⟨⟨Z516,Z3550,Z516,Z516⟩,⟨(R u71 Z1153 71),Z4140,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1745 u100 100),Z2579⟩,⟨⟨(R u70 Z676 70),(R Z3916 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1336,(R u70 Z1950 70),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2901,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z4006,Z894,Z894⟩,Z1499,Z2256⟩,⟨⟨(R u65 Z396 65),Z3327,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z4080,Z1041,Z1041⟩,Z1618,Z2412⟩,⟨⟨Z555,Z3645,Z555,Z555⟩,Z1191,Z1802,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),(R Z3934 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1381,(R u71 Z1999 71),Z2782⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u123 (R u121 Z3041 121) 123),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z929,Z4024,Z929,Z929⟩,Z1523,Z2294⟩,⟨⟨Z450,Z3412,Z450,Z450⟩,⟨(R u6 Z1073 6),(R Z4099 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z596,Z3749,Z596,Z596⟩,(R u57 Z1226 57),Z1869,Z2688⟩,⟨⟨Z763,Z3952,Z763,Z763⟩,Z1410,Z2040,Z2802⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z965,Z4043,Z965,Z965⟩,(R u63 Z1543 63),Z2333⟩,⟨⟨Z480,Z3472,Z480,Z480⟩,⟨Z1110,Z4119,Z1110,Z1110⟩,Z1701,(R u57 Z2496 57)⟩,⟨⟨Z633,Z3900,Z633,Z633⟩,Z1283,(R u6 Z1909 6),Z2729⟩,⟨⟨(R u1 Z800 1),Z3970,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1426,Z2117,(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2888,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R Z3992 u100 100),Z868,Z868⟩,Z1484,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3310,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1017,Z4066,Z1017,Z1017⟩,(R Z1586 u127 127),(R u63 Z2388 63)⟩,⟨⟨Z525,Z3582,Z525,Z525⟩,⟨Z1163,Z4145,Z1163,Z1163⟩,(R u51 Z1749 51),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3920,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1965 7),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,(R Z4010 u60 60),Z900,Z900⟩,Z1509,Z2265⟩,⟨⟨Z421,Z3372,Z421,Z421⟩,⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,Z2421⟩,⟨⟨Z568,Z3665,Z568,Z568⟩,Z1198,Z1818,(R u51 Z2650 51)⟩,⟨⟨(R u71 Z732 71),Z3940,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1389,(R u71 Z2004 71),Z2786⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 Z3085 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z949 u115 115),(R Z4029 u60 60),(R Z949 u115 115),(R Z949 u115 115)⟩,Z1529,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z457,Z3420,Z457,Z457⟩,⟨(R Z1079 u150 150),(R Z4104 u100 100),(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u1 Z1656 1),Z2469⟩,⟨⟨Z607,Z3810,Z607,Z607⟩,(R u57 Z1234 57),Z1880,(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z772,(R Z3956 u100 100),Z772,Z772⟩,Z1414,(R Z2060 u100 100),Z2806⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z975 u148 148),Z4048,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u63 Z1547 63),Z2337⟩,⟨⟨Z490,Z3498,Z490,Z490⟩,⟨(R u7 Z1120 7),Z4124,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z642 6),Z3904,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1918 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z809 1),(R Z3974 u60 60),(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1450 u61 61) u157 157),Z2135,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2892,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3996,Z876,Z876⟩,Z1488,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R Z3314 u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z4070,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1609 u64 64) u160 160),(R u63 Z2394 63)⟩,⟨⟨Z530,Z3587,Z530,Z530⟩,⟨Z1172,Z4151,Z1172,Z1172⟩,(R u51 Z1760 51),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3924,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u123 Z1358 123),(R u7 Z1976 7),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z907 51),Z4016,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1513,(R Z2273 u100 100)⟩,⟨⟨Z433,Z3378,Z433,Z433⟩,⟨(R Z1056 u69 69),(R Z4090 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1634,Z2437⟩,⟨⟨Z576,Z3690,Z576,Z576⟩,Z1207,(R (R Z1823 u44 44) u164 164),(R u51 Z2657 51)⟩,⟨⟨Z746,Z3944,Z746,Z746⟩,(R Z1401 u60 60),Z2017,Z2791⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3095,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z953,Z4034,Z953,Z953⟩,Z1533,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z466,Z3427,Z466,Z466⟩,⟨(R u70 Z1093 70),(R Z4109 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),(R Z2482 u110 110)⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,Z1270,Z1886,Z2704⟩,⟨⟨Z781,Z3960,Z781,Z781⟩,Z1418,(R u57 Z2072 57),(R u63 (R u51 Z2811 51) 63)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z4052,Z987,Z987⟩,(R u63 Z1553 63),Z2342⟩,⟨⟨Z501,Z3517,Z501,Z501⟩,⟨(R u7 Z1127 7),(R Z4129 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1724,Z2547⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1312,(R u6 Z1924 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3980,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2857 u115 115) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2880 u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3985,Z849,Z849⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨Z315,Z3303,Z315,Z315⟩,⟨Z999,Z4058,Z999,Z999⟩,Z1566,Z2351⟩,⟨⟨Z510,Z3545,Z510,Z510⟩,⟨(R u71 Z1148 71),Z4136,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1742 u100 100),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1321 u122 122),(R u70 Z1941 70),Z2757⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2898,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z4001,Z886,Z886⟩,Z1494,Z2252⟩,⟨⟨(R u1 Z383 1),Z3320,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,Z4077,Z1035,Z1035⟩,Z1614,(R u63 Z2401 63)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3639,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1184,Z4163,Z1184,Z1184⟩,(R (R Z1796 u100 100) u115 115),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3931,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1377,(R u71 Z1993 71),Z2779⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z161,Z161⟩,⟨Z919,Z4021,Z919,Z919⟩,Z1519,Z2281⟩,⟨⟨Z443,Z3386,Z443,Z443⟩,⟨(R u6 Z1067 6),Z4095,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1639,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z583,Z3706,Z583,Z583⟩,(R u57 Z1220 57),Z1860,(R Z2673 u60 60)⟩,⟨⟨Z758,Z3949,Z758,Z758⟩,Z1406,Z2028,Z2797⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3158,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z962,Z4039,Z962,Z962⟩,Z1539,Z2330⟩,⟨⟨Z473,Z3447,Z473,Z473⟩,⟨(R u70 Z1102 70),Z4115,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1695,(R Z2487 u110 110)⟩,⟨⟨Z625,Z3895,Z625,Z625⟩,Z1277,(R Z1900 u69 69),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z792,Z3965,Z792,Z792⟩,Z1423,(R u57 Z2081 57),(R u63 (R u51 Z2817 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2885 u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3989,Z860,Z860⟩,(R (R Z1480 u89 89) u125 125),Z2170⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3307,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z4063,Z1003,Z1003⟩,(R Z1583 u127 127),(R u63 Z2385 63)⟩,⟨⟨Z521,Z3553,Z521,Z521⟩,⟨(R u71 Z1155 71),Z4142,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,Z2580⟩,⟨⟨(R Z682 u110 110),Z3917,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1344 u59 59) u155 155),(R Z1952 u110 110),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2902,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z4007,Z896,Z896⟩,Z1500,Z2259⟩,⟨⟨(R u65 Z399 65),Z3328,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z4081,Z1043,Z1043⟩,Z1620,Z2413⟩,⟨⟨Z564,Z3651,Z564,Z564⟩,Z1193,Z1805,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3935,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1383,(R u71 Z2000 71),Z2783⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R u123 (R Z3050 u115 115) 123) u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z935,Z4025,Z935,Z935⟩,Z1525,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z451,Z3413,Z451,Z451⟩,⟨(R u6 Z1074 6),Z4100,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),Z2466⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,(R u57 Z1229 57),(R Z1874 u5 5),Z2691⟩,⟨⟨Z768,Z3953,Z768,Z768⟩,Z1411,Z2045,Z2803⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z966,Z4044,Z966,Z966⟩,(R u63 Z1544 63),Z2334⟩,⟨⟨Z481,Z3488,Z481,Z481⟩,⟨(R u7 Z1113 7),(R Z4120 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1704,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z635 6),Z3901,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1912 6),Z2730⟩,⟨⟨(R u1 Z802 1),Z3971,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1428,Z2122,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2889,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3993,Z872,Z872⟩,Z1485,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3311 u127 127),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z4067,Z1019,Z1019⟩,Z1587,Z2389⟩,⟨⟨Z526,Z3583,Z526,Z526⟩,⟨Z1164,Z4148,Z1164,Z1164⟩,Z1751,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3921,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1967 7),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z902 51),Z4011,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1510,Z2268⟩,⟨⟨Z424,Z3373,Z424,Z424⟩,⟨(R Z1053 u69 69),Z4086,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1626,(R Z2433 u127 127)⟩,⟨⟨Z569,Z3668,Z569,Z569⟩,Z1200,(R (R Z1820 u44 44) u164 164),(R u51 Z2651 51)⟩,⟨⟨Z735,Z3941,Z735,Z735⟩,Z1392,Z2005,Z2787⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3086 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z950 u115 115),Z4030,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1530,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z459,Z3422,Z459,Z459⟩,⟨(R u70 Z1086 70),(R Z4105 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1658 1),Z2470⟩,⟨⟨Z609,Z3811,Z609,Z609⟩,(R u57 Z1235 57),Z1881,(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z775,Z3957,Z775,Z775⟩,Z1415,(R Z2063 u100 100),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3206 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z976 u148 148),Z4049,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u63 Z1549 63),Z2339⟩,⟨⟨Z493,Z3500,Z493,Z493⟩,⟨(R u7 Z1122 7),Z4125,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1715,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1920 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3975,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2893,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3997,Z878,Z878⟩,Z1490,(R u123 Z2202 123)⟩,⟨⟨(R u1 Z376 1),(R Z3315 u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1028 u5 5),Z4072,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1610 u64 64) u160 160),Z2395⟩,⟨⟨Z533,Z3602,Z533,Z533⟩,⟨Z1174,Z4158,Z1174,Z1174⟩,(R u51 Z1763 51),(R u51 Z2597 51)⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u123 Z1366 123),(R u7 Z1977 7),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z4017,Z909,Z909⟩,Z1514,(R Z2274 u100 100)⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨Z1057,Z4091,Z1057,Z1057⟩,Z1635,Z2439⟩,⟨⟨Z577,Z3694,Z577,Z577⟩,Z1210,(R (R Z1824 u44 44) u164 164),Z2659⟩,⟨⟨Z749,Z3945,Z749,Z749⟩,Z1402,Z2019,Z2792⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3096,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z955,Z4035,Z955,Z955⟩,Z1534,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z468,Z3441,Z468,Z468⟩,⟨(R u70 Z1095 70),(R (R Z4110 u60 60) u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),(R Z2483 u110 110)⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,Z1271,Z1889,Z2706⟩,⟨⟨Z784,Z3961,Z784,Z784⟩,Z1419,(R u57 Z2074 57),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3210 u110 110) u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z4053,Z990,Z990⟩,Z1561,Z2343⟩,⟨⟨Z503,Z3519,Z503,Z503⟩,⟨(R u71 Z1139 71),Z4130,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,Z2548⟩,⟨⟨(R u6 Z651 6),Z3909,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1925 6),Z2753⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1456,(R (R Z2142 u58 58) u170 170),(R (R Z2858 u115 115) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2881 u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3986,Z854,Z854⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3304,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z4059,Z1000,Z1000⟩,Z1571,Z2354⟩,⟨⟨Z512,Z3546,Z512,Z512⟩,⟨(R u71 Z1150 71),(R Z4137 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1743 u100 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3914,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1322,(R u70 Z1944 70),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2899,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z4002,Z889,Z889⟩,Z1496,Z2253⟩,⟨⟨(R u1 Z385 1),Z3321,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1037,(R Z4078 u100 100),Z1037,Z1037⟩,Z1616,Z2409⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3641,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1186,(R Z4165 u60 60),Z1186,Z1186⟩,(R (R Z1797 u100 100) u115 115),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3932,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1378,(R u71 Z1994 71),Z2780⟩⟩,⟨⟨⟨Z162,(R u123 (R u121 Z3028 121) 123),Z162,Z162⟩,⟨Z925,Z4022,Z925,Z925⟩,Z1520,Z2283⟩,⟨⟨Z446,Z3388,Z446,Z446⟩,⟨(R u6 Z1069 6),Z4097,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z590,Z3742,Z590,Z590⟩,(R u57 Z1223 57),Z1864,Z2684⟩,⟨⟨Z760,Z3950,Z760,Z760⟩,Z1407,Z2033,Z2800⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3178,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z963,Z4040,Z963,Z963⟩,Z1540,Z2331⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨(R u70 Z1103 70),Z4116,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1696,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1280,(R Z1901 u69 69),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z795 1),Z3966,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1424,(R u57 Z2083 57),(R u51 Z2818 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3990,Z863,Z863⟩,Z1481,Z2183⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3308,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z4064,Z1004,Z1004⟩,(R Z1584 u127 127),Z2386⟩,⟨⟨Z522,Z3557,Z522,Z522⟩,⟨(R u71 Z1156 71),Z4143,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1747,Z2583⟩,⟨⟨Z686,Z3918,Z686,Z686⟩,(R (R Z1345 u59 59) u155 155),Z1958,Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2903,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z4008,Z897,Z897⟩,Z1502,Z2261⟩,⟨⟨(R u65 Z405 65),Z3352,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z4082,Z1045,Z1045⟩,Z1621,Z2415⟩,⟨⟨Z565,Z3661,Z565,Z565⟩,Z1194,Z1811,Z2647⟩,⟨⟨(R u71 Z729 71),Z3936,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1386,(R u71 Z2002 71),Z2784⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3083 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z947 u115 115),Z4027,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1526,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u6 Z1076 6),(R Z4102 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),Z2467⟩,⟨⟨(R Z601 u5 5),Z3794,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1231 57),(R Z1875 u5 5),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨Z769,Z3954,Z769,Z769⟩,Z1412,Z2051,Z2804⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z968,(R Z4045 u60 60),Z968,Z968⟩,Z1545,Z2335⟩,⟨⟨Z484,Z3491,Z484,Z484⟩,⟨(R u7 Z1116 7),Z4121,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1914 6),Z2736⟩,⟨⟨(R u1 Z804 1),Z3972,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1436,Z2124,(R u63 (R u51 Z2823 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2890,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3994,Z873,Z873⟩,Z1486,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z368,(R Z3312 u127 127),Z368,Z368⟩,⟨Z1022,Z4068,Z1022,Z1022⟩,Z1598,(R u63 Z2390 63)⟩,⟨⟨Z527,Z3585,Z527,Z527⟩,⟨Z1168,Z4149,Z1168,Z1168⟩,(R u51 Z1752 51),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3922,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u123 Z1355 123),(R u7 Z1971 7),Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z4012,Z903,Z903⟩,Z1511,(R Z2270 u100 100)⟩,⟨⟨Z425,Z3375,Z425,Z425⟩,⟨(R Z1054 u69 69),(R Z4087 u60 60),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1627,(R Z2434 u127 127)⟩,⟨⟨Z574,Z3670,Z574,Z574⟩,Z1202,(R (R Z1821 u44 44) u164 164),(R u51 Z2653 51)⟩,⟨⟨Z739,Z3942,Z739,Z739⟩,(R Z1399 u60 60),Z2011,Z2788⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3087 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z4032,Z951,Z951⟩,Z1531,Z2317⟩,⟨⟨Z460,Z3424,Z460,Z460⟩,⟨(R u70 Z1089 70),(R Z4106 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),Z2471⟩,⟨⟨Z610,Z3813,Z610,Z610⟩,Z1237,Z1883,Z2700⟩,⟨⟨Z777,Z3958,Z777,Z777⟩,Z1416,(R u57 Z2067 57),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z977 u148 148),Z4050,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u63 Z1550 63),Z2340⟩,⟨⟨Z495,Z3501,Z495,Z495⟩,⟨(R u7 Z1124 7),Z4127,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1716,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1306,(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨(R Z814 u145 145),Z3976,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2139 u44 44) u170 170),(R (R Z2853 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3998,Z880,Z880⟩,Z1491,(R u123 Z2215 123)⟩,⟨⟨(R u1 Z377 1),Z3317,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1031,Z4073,Z1031,Z1031⟩,(R (R Z1611 u64 64) u160 160),(R u63 Z2396 63)⟩,⟨⟨Z541,Z3613,Z541,Z541⟩,⟨Z1176,(R Z4159 u60 60),Z1176,Z1176⟩,Z1768,(R u51 Z2598 51)⟩,⟨⟨(R Z709 u143 143),Z3926,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1369 u89 89),(R u7 Z1978 7),Z2776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z911 51),Z4018,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1516,(R Z2275 u100 100)⟩,⟨⟨Z437,Z3382,Z437,Z437⟩,⟨(R u6 Z1060 6),Z4092,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,Z2444⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,Z1212,(R (R Z1825 u44 44) u164 164),Z2660⟩,⟨⟨Z751,Z3946,Z751,Z751⟩,Z1403,Z2022,Z2793⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3097,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z956,(R Z4036 u100 100),Z956,Z956⟩,Z1535,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z469,Z3443,Z469,Z469⟩,⟨(R u70 Z1097 70),(R Z4111 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),(R Z2484 u110 110)⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1272,Z1890,Z2707⟩,⟨⟨Z786,Z3962,Z786,Z786⟩,Z1420,(R u57 Z2076 57),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u63 Z3231 63),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z4054,Z995,Z995⟩,Z1562,Z2345⟩,⟨⟨Z504,Z3521,Z504,Z504⟩,⟨(R u71 Z1142 71),Z4132,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,Z2554⟩,⟨⟨(R u6 Z653 6),Z3910,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1318 u89 89) u122 122),(R Z1926 u166 166),Z2754⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3982,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1457,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
